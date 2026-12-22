module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multi-Qubit Clifford Group, Quarter-Turn Pauli Rotations, and Stabilizer States

This module develops the general $n$-qubit Clifford group $\mathrm{Cl}_n \le \mathrm{U}(2^n)$ as the
normalizer of the $n$-qubit Pauli group `pauliQubitGroup n` (Gottesman, *Phys. Rev. A* 57 (1998),
127–137), proves the exact scalar commutant theorem for the sitewise Pauli generators and the
finiteness of the projective Clifford group via the conjugation automorphism homomorphism
`cliffordConjAut`, constructs multi-qubit quarter-turn Pauli rotations
$\exp(-i\frac{\pi}{4} P_{q_x, q_z})$ with computable symplectic Heisenberg conjugation codes, and
establishes the canonical stabilizer subgroup and pure stabilizer state predicates
(`pauliStabilizer`, `IsStabilizerState`) on `QubitSpace n` along with phase/Clifford invariance and
stabilizer sign and commutativity laws.

## Main declarations

- `QuantumInformation.IsCliffordUnitary`, `QuantumInformation.isCliffordUnitary_of_pauliSite`,
  `QuantumInformation.cliffordGroup`, `QuantumInformation.mem_cliffordGroup_iff`,
  `QuantumInformation.pauliQubitGroup_le_cliffordGroup`, `QuantumInformation.phaseUnitary`,
  `QuantumInformation.phaseUnitary_mem_cliffordGroup`: the $n$-qubit Clifford group and global
  phase unitaries.
- `QuantumInformation.commutes_pauliSite_iff_exists_smul_one`,
  `QuantumInformation.commutes_pauliNMat_iff_exists_smul_one`,
  `QuantumInformation.commutes_pauliSite_unitary_iff`, `QuantumInformation.cliffordConjAut`,
  `QuantumInformation.mem_ker_cliffordConjAut_iff`,
  `QuantumInformation.exists_pow_eq_phaseUnitary_of_mem_cliffordGroup`: Pauli commutant theorem,
  conjugation action into `MulAut ↥(pauliQubitGroup n)`, kernel identification with global phases,
  and finite projective order of Clifford unitaries.
- `QuantumInformation.pauliSymplectic`, `QuantumInformation.pauliNMat_zero_comm_iff`,
  `QuantumInformation.pauliNMat_zero_comm_or_anticomm`,
  `QuantumInformation.pauliPiQuarterUnitary`, `QuantumInformation.pauliPiQuarterConjCode`,
  `QuantumInformation.pauliPiQuarterUnitary_conj_eq_code`,
  `QuantumInformation.pauliPiQuarterUnitary_mem_cliffordGroup`: symplectic commutation dichotomy,
  quarter-turn and half-turn Pauli rotations, and computable Heisenberg tracking.
- `QuantumInformation.pauliStabilizer`, `QuantumInformation.IsStabilizerState`,
  `QuantumInformation.unitaryAct`, `QuantumInformation.isStabilizerState_smul_iff`,
  `QuantumInformation.isStabilizerState_unitaryAct_iff_of_mem_cliffordGroup`,
  `QuantumInformation.isStabilizerState_ket`, `QuantumInformation.plusProductState`,
  `QuantumInformation.isStabilizerState_plusProductState`,
  `QuantumInformation.IsNormalizedState.pauliStabilizer_mem_iff_sign`,
  `QuantumInformation.IsNormalizedState.isMulCommutative_pauliStabilizer`: Pauli stabilizer
  subgroups, unitary action, invariance, canonical examples, and stabilizer sign/commutativity laws.

## References

* Amit Anand, Dinesh Valluri, Shohini Ghose, *Cyclotomic Structure and Exact Recurrences in
  Floquet Many-Body Quantum Dynamics*, arXiv:2610.17137 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace QuantumInformation

section CliffordNormalizer

/-- The $n$-qubit Pauli group `pauliQubitGroup n` is finite for every $n \in \mathbb{N}$. -/
theorem finite_pauliQubitGroup (n : ℕ) : Finite ↥(pauliQubitGroup n) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_pauliQubitGroup]; positivity)

local instance instFinitePauliQubitGroup (n : ℕ) : Finite ↥(pauliQubitGroup n) :=
  finite_pauliQubitGroup n

/-- Every element of the $n$-qubit Pauli group `pauliQubitGroup n` has order dividing $4$. -/
theorem pow_four_eq_one_of_mem_pauliQubitGroup {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hP : P ∈ pauliQubitGroup n) : P ^ 4 = 1 := by
  obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
  have hsq : ∀ m : ZMod 4, ∀ x' z' : Fin n → Bool,
      pauliNUnitary m x' z' ^ 2 = pauliNUnitary (m + m) (fun _ ↦ false) (fun _ ↦ false) := by
    intro m x' z'; rw [sq, pauliNUnitary_mul]
    simp_rw [pauliMulPhase_self, Finset.sum_const_zero, add_zero, Bool.xor_self]
  have h4 : (k + k) + (k + k) = (0 : ZMod 4) := by
    match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, hsq, h4, pauliNUnitary_zero_false_false]

/-- A unitary matrix $U \in \mathrm{U}(2^n)$ is a *Clifford unitary* if conjugation by $U$
normalizes `pauliQubitGroup n`. -/
@[expose] def IsCliffordUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n

/-- Definitional expansion of `IsCliffordUnitary`. -/
lemma isCliffordUnitary_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U = ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n := rfl

/-- Logical equivalence characterization of `IsCliffordUnitary`. -/
lemma isCliffordUnitary_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsCliffordUnitary U ↔ ∀ P ∈ pauliQubitGroup n, U * P * U⁻¹ ∈ pauliQubitGroup n := Iff.rfl

/-- Sitewise generator criterion for Clifford unitaries via conjugation of $X_i$ and $Z_i$. -/
theorem isCliffordUnitary_of_pauliSite {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hX : ∀ i : Fin n, U * pauliSiteX i * U⁻¹ ∈ pauliQubitGroup n)
    (hZ : ∀ i : Fin n, U * pauliSiteZ i * U⁻¹ ∈ pauliQubitGroup n) : IsCliffordUnitary U := by
  have hscalar : ∀ m : ZMod 4,
      U * pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) * U⁻¹ ∈ pauliQubitGroup n := fun m ↦ by
    have hmat : pauliNMat (n := n) m (fun _ ↦ false) (fun _ ↦ false) =
        pauliPhase m • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      rw [← pauliNMat_zero_false_false]
      ext a b
      rw [pauliNMat_def, Matrix.smul_apply, pauliNMat_def, pauliPhase_zero, one_mul, smul_eq_mul]
    have hcomm : U * pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) * U⁻¹ =
        pauliNUnitary m (fun _ ↦ false) (fun _ ↦ false) := Subtype.ext (by
      change (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliNMat m _ _ *
        ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat m _ _
      rw [hmat, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        show (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 from
          congrArg Subtype.val (mul_inv_cancel U)])
    rw [hcomm]
    exact pauliNUnitary_mem_pauliQubitGroup _ _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro P hP; obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hP
    rw [show x = fun _ ↦ false from funext fun i ↦ i.elim0,
      show z = fun _ ↦ false from funext fun i ↦ i.elim0]
    exact hscalar k
  · change pauliQubitGroup n ≤ (pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom
    conv_lhs => rw [pauliQubitGroup_eq_closure_sites hn]
    rw [Subgroup.closure_le]
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hX i
    · have hY : pauliSiteY i =
          pauliNUnitary 3 (fun _ ↦ false) (fun _ ↦ false) * pauliSiteZ i * pauliSiteX i := by
        simp only [pauliSiteY_def, pauliSiteZ_def, pauliSiteX_def, pauliNUnitary_mul,
          pauliMulPhase_false_false_left, Finset.sum_const_zero, add_zero, Bool.false_xor]
        have hph : ∀ j : Fin n,
            pauliMulPhase false (Function.update (fun _ ↦ false) i true j)
              (Function.update (fun _ ↦ false) i true j) false =
              if j = i then (1 : ZMod 4) else 0 := fun j ↦ by by_cases hj : j = i <;> simp [hj]
        simp_rw [hph, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [show (3 : ZMod 4) + 1 = 0 from rfl]
        congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      rw [hY]
      exact ((pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom).mul_mem
        (((pauliQubitGroup n).comap (MulAut.conj U).toMonoidHom).mul_mem (hscalar 3) (hZ i)) (hX i)
    · exact hZ i

/-- The $n$-qubit Clifford group $\mathrm{Cl}_n = N_{\mathrm{U}(2^n)}(P_n) \le \mathrm{U}(2^n)$. -/
@[expose] def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {U | IsCliffordUnitary U}
  one_mem' P hP := by simpa using hP
  mul_mem' {U V} hU hV P hP := by simpa [mul_assoc] using hU (V * P * V⁻¹) (hV P hP)
  inv_mem' {U} hU P hP := by
    let f : ↥(pauliQubitGroup n) → ↥(pauliQubitGroup n) :=
        fun Q ↦ ⟨U * Q.val * U⁻¹, hU Q.val Q.property⟩
    have hinj : Function.Injective f := fun Q₁ Q₂ h ↦ Subtype.ext (by
      have hval : U * Q₁.val * U⁻¹ = U * Q₂.val * U⁻¹ := congrArg Subtype.val h
      calc Q₁.val = U⁻¹ * (U * Q₁.val * U⁻¹) * U := by group
        _ = U⁻¹ * (U * Q₂.val * U⁻¹) * U := by rw [hval]
        _ = Q₂.val := by group)
    obtain ⟨Q, hQ⟩ := Finite.surjective_of_injective hinj ⟨P, hP⟩
    have hUP : U * Q.val * U⁻¹ = P := congrArg Subtype.val hQ
    have hinv : U⁻¹ * P * (U⁻¹)⁻¹ = Q.val := by rw [← hUP]; group
    exact hinv ▸ Q.property

/-- Forward conjugation criterion for membership in `cliffordGroup n`. -/
@[grind =]
theorem mem_cliffordGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ cliffordGroup n ↔ ∀ g ∈ pauliQubitGroup n, U * g * U⁻¹ ∈ pauliQubitGroup n :=
  Iff.rfl

/-- Because `pauliQubitGroup n` is finite and conjugation on `Matrix.unitaryGroup` is injective,
`cliffordGroup n` coincides with the subgroup normalizer of `pauliQubitGroup n`. -/
theorem cliffordGroup_eq_normalizer (n : ℕ) :
    cliffordGroup n =
      Subgroup.normalizer (pauliQubitGroup n : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) := by
  ext U
  rw [mem_cliffordGroup_iff, Subgroup.mem_normalizer_iff]
  refine ⟨fun hfwd ↦ ?_, fun h g hg ↦ (h g).mp hg⟩
  let f : ↥(pauliQubitGroup n) → ↥(pauliQubitGroup n) :=
      fun g ↦ ⟨U * g.val * U⁻¹, hfwd g.val g.property⟩
  have hfinj : Function.Injective f := fun g₁ g₂ hfg ↦ Subtype.ext <| by
    have hval : U * g₁.val * U⁻¹ = U * g₂.val * U⁻¹ := congrArg Subtype.val hfg
    calc g₁.val = U⁻¹ * (U * g₁.val * U⁻¹) * U := by group
      _ = U⁻¹ * (U * g₂.val * U⁻¹) * U := by rw [hval]
      _ = g₂.val := by group
  intro h
  refine ⟨hfwd h, fun hh ↦ ?_⟩
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective hfinj ⟨U * h * U⁻¹, hh⟩
  have hval : U * g.val * U⁻¹ = U * h * U⁻¹ := congrArg Subtype.val hg
  have heq : h = g.val := by
    calc h = U⁻¹ * (U * h * U⁻¹) * U := by group
      _ = U⁻¹ * (U * g.val * U⁻¹) * U := by rw [hval]
      _ = g.val := by group
  exact heq ▸ g.property

/-- Forward conjugation closure of `pauliQubitGroup n` under elements of `cliffordGroup n`. -/
lemma conj_mem_pauliQubitGroup_of_mem_cliffordGroup {n : ℕ}
    {U g : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) (hg : g ∈ pauliQubitGroup n) :
    U * g * U⁻¹ ∈ pauliQubitGroup n :=
  mem_cliffordGroup_iff.mp hU g hg

/-- Inverse conjugation closure of `pauliQubitGroup n` under elements of `cliffordGroup n`. -/
lemma inv_conj_mem_pauliQubitGroup_of_mem_cliffordGroup {n : ℕ}
    {U g : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) (hg : g ∈ pauliQubitGroup n) :
    U⁻¹ * g * U ∈ pauliQubitGroup n := by
  simpa using mem_cliffordGroup_iff.mp ((cliffordGroup n).inv_mem hU) g hg

/-- Every $n$-qubit Pauli unitary belongs to the $n$-qubit Clifford group. -/
lemma pauliQubitGroup_le_cliffordGroup (n : ℕ) : pauliQubitGroup n ≤ cliffordGroup n :=
  fun _ hU _ hP ↦ (pauliQubitGroup n).mul_mem ((pauliQubitGroup n).mul_mem hU hP)
    ((pauliQubitGroup n).inv_mem hU)

private lemma smul_one_mem_unitaryGroup (n : ℕ) (τ : unitary ℂ) :
    ((τ : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∈
      Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_one, smul_smul, (Unitary.mem_iff.mp τ.property).2, one_smul]

/-- The global scalar phase unitary $\tau \cdot I_{2^n} \in \mathrm{U}(2^n)$ associated with a unit
complex number $\tau \in \mathrm{U}(1)$. -/
noncomputable def phaseUnitary (n : ℕ) (τ : unitary ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨(τ : ℂ) • 1, smul_one_mem_unitaryGroup n τ⟩

/-- Matrix-level definitional expansion of `phaseUnitary n τ`. -/
lemma phaseUnitary_def (n : ℕ) (τ : unitary ℂ) :
    (phaseUnitary n τ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (τ : ℂ) • 1 := by
  rfl

@[simp, grind =]
lemma coe_phaseUnitary (n : ℕ) (τ : unitary ℂ) :
    (phaseUnitary n τ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (τ : ℂ) • 1 := by
  rfl

@[simp]
lemma phaseUnitary_one (n : ℕ) : phaseUnitary n 1 = 1 :=
  Subtype.ext (by simp [coe_phaseUnitary])

@[simp]
lemma phaseUnitary_mul (n : ℕ) (τ₁ τ₂ : unitary ℂ) :
    phaseUnitary n (τ₁ * τ₂) = phaseUnitary n τ₁ * phaseUnitary n τ₂ :=
  Subtype.ext (by ext a b; simp [Submonoid.coe_mul, coe_phaseUnitary]; ring)

@[simp]
lemma phaseUnitary_inv (n : ℕ) (τ : unitary ℂ) :
    phaseUnitary n τ⁻¹ = (phaseUnitary n τ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phaseUnitary_mul, inv_mul_cancel, phaseUnitary_one]

/-- The global phase embedding `phaseUnitary n` is injective for every $n \in \mathbb{N}$. -/
lemma phaseUnitary_injective (n : ℕ) : Function.Injective (phaseUnitary n) := by
  intro τ₁ τ₂ h
  have hentry := congrFun (congrFun (congrArg Subtype.val h) (fun _ ↦ false)) (fun _ ↦ false)
  exact Subtype.ext (by simpa [coe_phaseUnitary] using hentry)

/-- Every global phase unitary is central in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma phaseUnitary_comm (n : ℕ) (τ : unitary ℂ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    phaseUnitary n τ * U = U * phaseUnitary n τ :=
  Subtype.ext (by simp [Submonoid.coe_mul, coe_phaseUnitary])

/-- Every global phase unitary belongs to the $n$-qubit Clifford group. -/
lemma phaseUnitary_mem_cliffordGroup (n : ℕ) (τ : unitary ℂ) :
    phaseUnitary n τ ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]
  intro g hg
  rw [phaseUnitary_comm, mul_assoc, mul_inv_cancel, mul_one]
  exact hg

end CliffordNormalizer

section PauliCommutant

private lemma coe_pauliSiteZ_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    (pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b =
      if a = b then (bitSpin (a i) : ℂ) else 0 := by
  classical
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul]
  split_ifs with hab
  · subst hab
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat false (Function.update (fun _ ↦ false) i true j)
          (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (a j))) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest, mul_one, Function.update_self]
    cases a i <;> simp [finTwoEquiv]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
      cases ha : a j <;> cases hb : b j <;> simp_all [finTwoEquiv]
    · simp [hji, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hj)]

private lemma coe_pauliSiteX_apply {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b =
      if b = bitFlip i a then 1 else 0 := by
  classical
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliNMat_def, pauliPhase_zero, one_mul]
  split_ifs with hba
  · subst hba
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (Function.update (fun _ ↦ false) i true j) false
          (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (bitFlip i a j))) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hji := (Finset.mem_erase.mp hj).1
        simp [hji, bitFlip_ne a hji]
    rw [hrest, mul_one, Function.update_self, bitFlip_same]
    cases a i <;> simp [finTwoEquiv]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hba
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; rw [bitFlip_same] at hj
      cases ha : a j <;> cases hb : b j <;> simp_all [finTwoEquiv]
    · rw [Function.update_of_ne hji, pauliBitMat_false_false]
      rw [bitFlip_ne a hji] at hj
      exact Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hj.symm)

/-- **Scalar Commutant Theorem for Sitewise Pauli Generators**: an $n$-qubit matrix
$M \in \mathrm{Mat}_{2^n \times 2^n}(\mathbb{C})$ commutes with every sitewise Pauli-$X$ and
Pauli-$Z$ matrix if and only if $M = c \cdot I_{2^n}$ for some scalar $c \in \mathbb{C}$. -/
theorem commutes_pauliSite_iff_exists_smul_one {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∀ i : Fin n,
      M * (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (pauliSiteX i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * M ∧
      M * (pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (pauliSiteZ i : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * M) ↔
      ∃ c : ℂ, M = c • 1 := by
  classical
  refine ⟨fun hcomm ↦ ?_, fun ⟨c, hc⟩ i ↦ by subst hc; exact ⟨by simp, by simp⟩⟩
  have hoff : ∀ a b : Fin n → Bool, a ≠ b → M a b = 0 := by
    intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hZ := congrFun (congrFun (hcomm i).2 a) b
    simp only [Matrix.mul_apply, coe_pauliSiteZ_apply] at hZ
    rw [Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb]) (by simp),
      Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa]) (by simp),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hZ
    have hbnot : b i = !(a i) := by cases ha : a i <;> cases hb : b i <;> simp_all
    rw [hbnot, bitSpin_not] at hZ
    have hsum : ((2 : ℂ) * (bitSpin (a i) : ℂ)) * M a b = 0 := by
      push_cast at hZ; linear_combination -hZ
    exact (mul_eq_zero.mp hsum).resolve_left
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (bitSpin_ne_zero (a i))))
  have hflip : ∀ (i : Fin n) (a : Fin n → Bool), M a a = M (bitFlip i a) (bitFlip i a) := by
    intro i a
    have hX := congrFun (congrFun (hcomm i).1 a) (bitFlip i a)
    simp only [Matrix.mul_apply, coe_pauliSiteX_apply] at hX
    have h1 : ∀ x : Fin n → Bool, (bitFlip i a = bitFlip i x) ↔ x = a :=
      fun x ↦ ⟨fun h ↦ by simpa using (congrArg (bitFlip i) h).symm, fun h ↦ h ▸ rfl⟩
    simp_rw [h1] at hX
    simpa using hX
  have hsupp : ∀ (s : Finset (Fin n)) (a : Fin n → Bool),
      (∀ j ∉ s, a j = false) → M a a = M (fun _ ↦ false) (fun _ ↦ false) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      rw [show a = fun _ ↦ false from funext fun j ↦ ha j (Finset.notMem_empty j)]
    | insert i s' _ ih =>
      intro a ha
      by_cases hai : a i = false
      · exact ih a fun j hj ↦ if hji : j = i then hji ▸ hai else ha j (by simp [hji, hj])
      · have hait : a i = true := by cases h : a i <;> simp_all
        rw [hflip i a]
        refine ih (bitFlip i a) fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hait]
        · rw [bitFlip_ne a hji]; exact ha j (by simp [hji, hj])
  refine ⟨M (fun _ ↦ false) (fun _ ↦ false), ?_⟩
  ext a b
  by_cases hab : a = b
  · subst hab; simpa using hsupp Finset.univ a (fun _ hj ↦ (hj (Finset.mem_univ _)).elim)
  · simp [hab, hoff a b hab]

/-- An $n$-qubit matrix $M$ commutes with every unsigned Pauli string `pauliNMat 0 x z` if and only
if $M = c \cdot I_{2^n}$ for some scalar $c \in \mathbb{C}$. -/
theorem commutes_pauliNMat_iff_exists_smul_one {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∀ x z : Fin n → Bool, M * pauliNMat 0 x z = pauliNMat 0 x z * M) ↔ ∃ c : ℂ, M = c • 1 :=
  ⟨fun h ↦ (commutes_pauliSite_iff_exists_smul_one M).mp fun _ ↦ ⟨h _ _, h _ _⟩,
    fun ⟨c, hc⟩ _ _ ↦ by subst hc; simp⟩

/-- Unitary commutant corollary: a unitary matrix $U \in \mathrm{U}(2^n)$ fixes every sitewise
Pauli-$X$ and Pauli-$Z$ generator under conjugation if and only if $U$ is a global phase unitary
`phaseUnitary n τ` for some $\tau \in \mathrm{U}(1)$. -/
theorem commutes_pauliSite_unitary_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (∀ i : Fin n,
      U * pauliSiteX i * U⁻¹ = pauliSiteX i ∧ U * pauliSiteZ i * U⁻¹ = pauliSiteZ i) ↔
      ∃ τ : unitary ℂ, U = phaseUnitary n τ := by
  refine ⟨fun h ↦ ?_, fun ⟨τ, hτ⟩ i ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (commutes_pauliSite_iff_exists_smul_one
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).mp fun i ↦
      ⟨congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp (h i).1),
       congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp (h i).2)⟩
    have hU := Matrix.mem_unitaryGroup_iff.mp U.property
    rw [hc, star_smul, star_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
      smul_smul] at hU
    have hc1 : c * star c = 1 := by
      simpa using congrFun (congrFun hU (fun _ ↦ false)) (fun _ ↦ false)
    exact ⟨⟨c, Unitary.mem_iff.mpr ⟨mul_comm c (star c) ▸ hc1, hc1⟩⟩, Subtype.ext hc⟩
  · subst hτ
    refine ⟨?_, ?_⟩ <;> rw [phaseUnitary_comm, mul_assoc, mul_inv_cancel, mul_one]

/-- The conjugation action homomorphism $\mathrm{Cl}_n \to \mathrm{Aut}(P_n)$ sending a Clifford
unitary $U \in \mathrm{Cl}_n$ to the group automorphism $g \mapsto U g U^{-1}$ of
`pauliQubitGroup n`. -/
noncomputable def cliffordConjAut (n : ℕ) :
    cliffordGroup n →* MulAut ↥(pauliQubitGroup n) where
  toFun U :=
    { toFun := fun g ↦ ⟨U.val * g.val * U.val⁻¹, conj_mem_pauliQubitGroup_of_mem_cliffordGroup
        U.property g.property⟩
      invFun := fun g ↦
        ⟨U.val⁻¹ * g.val * U.val, inv_conj_mem_pauliQubitGroup_of_mem_cliffordGroup U.property
            g.property⟩
      left_inv := fun g ↦ Subtype.ext (by group)
      right_inv := fun g ↦ Subtype.ext (by group)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
        change U.val * (g₁.val * g₂.val) * U.val⁻¹ =
            (U.val * g₁.val * U.val⁻¹) * (U.val * g₂.val * U.val⁻¹); group) }
  map_one' := MulEquiv.ext fun g ↦ Subtype.ext (by simp)
  map_mul' U V := MulEquiv.ext fun g ↦ Subtype.ext (by
    change (U.val * V.val) * g.val * (U.val * V.val)⁻¹ =
        U.val * (V.val * g.val * V.val⁻¹) * U.val⁻¹; group)

@[simp, grind =]
lemma cliffordConjAut_apply_coe {n : ℕ} (U : cliffordGroup n) (g : pauliQubitGroup n) :
    ((cliffordConjAut n U g : pauliQubitGroup n) :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) = U.val * g.val * U.val⁻¹ := by
  rfl

@[simp, grind =]
lemma cliffordConjAut_symm_apply_coe {n : ℕ} (U : cliffordGroup n) (g : pauliQubitGroup n) :
    (((cliffordConjAut n U).symm g : pauliQubitGroup n) :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) = U.val⁻¹ * g.val * U.val := by
  rfl

/-- The kernel of the Clifford conjugation action `cliffordConjAut n` consists precisely of the
global phase unitaries `phaseUnitary n τ`. -/
@[grind =]
theorem mem_ker_cliffordConjAut_iff {n : ℕ} (U : cliffordGroup n) :
    U ∈ (cliffordConjAut n).ker ↔ ∃ τ : unitary ℂ, U.val = phaseUnitary n τ := by
  rw [MonoidHom.mem_ker, MulEquiv.ext_iff]
  refine ⟨fun h ↦ (commutes_pauliSite_unitary_iff U.val).mp fun i ↦
    ⟨congrArg Subtype.val (h ⟨pauliSiteX i, pauliSiteX_mem_pauliQubitGroup i⟩),
     congrArg Subtype.val (h ⟨pauliSiteZ i, pauliSiteZ_mem_pauliQubitGroup i⟩)⟩, ?_⟩
  rintro ⟨τ, hτ⟩ g
  apply Subtype.ext
  rw [cliffordConjAut_apply_coe, MulAut.one_apply, hτ, phaseUnitary_comm, mul_assoc,
    mul_inv_cancel, mul_one]

/-- **Finiteness of Projective Clifford Order**: every $n$-qubit Clifford unitary $U \in
\mathrm{Cl}_n$ has a positive power $1 \le k \le |\mathrm{Aut}(P_n)|$ equal to a global phase
unitary `phaseUnitary n τ`. -/
theorem exists_pow_eq_phaseUnitary_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card (MulAut ↥(pauliQubitGroup n)) ∧
      ∃ τ : unitary ℂ, U ^ k = phaseUnitary n τ := by
  have : Finite ↥(pauliQubitGroup n) := Finite.of_equiv _ (equivPauliQubitGroup n)
  have : Finite (MulAut ↥(pauliQubitGroup n)) :=
    Finite.of_injective MulEquiv.toEquiv MulEquiv.toEquiv_injective
  let φ : MulAut ↥(pauliQubitGroup n) := cliffordConjAut n ⟨U, hU⟩
  have hker : (⟨U, hU⟩ : cliffordGroup n) ^ orderOf φ ∈ (cliffordConjAut n).ker := by
    rw [MonoidHom.mem_ker, map_pow]; exact pow_orderOf_eq_one φ
  obtain ⟨τ, hτ⟩ := (mem_ker_cliffordConjAut_iff _).mp hker
  exact ⟨orderOf φ, Nat.succ_le_of_lt (orderOf_pos φ), orderOf_le_card, τ, hτ⟩

/-- Matrix-level corollary of `exists_pow_eq_phaseUnitary_of_mem_cliffordGroup`: every Clifford
unitary satisfies $U^k = \tau \cdot I_{2^n}$ for some $1 \le k \le |\mathrm{Aut}(P_n)|$ and
$\tau \in \mathrm{U}(1)$. -/
theorem exists_pow_coe_eq_smul_one_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card (MulAut ↥(pauliQubitGroup n)) ∧
      ∃ τ : unitary ℂ,
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ^ k = (τ : ℂ) • 1 := by
  obtain ⟨k, hk1, hk2, τ, hτ⟩ := exists_pow_eq_phaseUnitary_of_mem_cliffordGroup hU
  have hval := congrArg Subtype.val hτ
  exact ⟨k, hk1, hk2, τ, by simpa [SubmonoidClass.coe_pow, coe_phaseUnitary] using hval⟩

end PauliCommutant

section QuarterTurnPauliRotations

lemma pauliNMat_zero_conjTranspose {n : ℕ} (x z : Fin n → Bool) :
    (pauliNMat 0 x z)ᴴ = pauliNMat 0 x z := by
  simp

/-- Every unsigned $n$-qubit Pauli string `pauliNMat 0 x z` is Hermitian. -/
lemma isHermitian_pauliNMat_zero {n : ℕ} (x z : Fin n → Bool) :
    (pauliNMat 0 x z).IsHermitian :=
  pauliNMat_zero_conjTranspose x z

/-- Every unsigned $n$-qubit Pauli string `pauliNMat 0 x z` squares to the identity matrix. -/
@[simp]
lemma pauliNMat_zero_mul_self {n : ℕ} (x z : Fin n → Bool) :
    pauliNMat 0 x z * pauliNMat 0 x z = 1 := by
  rw [pauliNMat_mul]
  simp_rw [fun i ↦ pauliMulPhase_self (x i) (z i), Finset.sum_const_zero, add_zero,
    Bool.xor_self, pauliNMat_zero_false_false]

@[simp]
lemma pauliNUnitary_zero_mul_self {n : ℕ} (x z : Fin n → Bool) :
    pauliNUnitary 0 x z * pauliNUnitary 0 x z = 1 :=
  Subtype.ext (pauliNMat_zero_mul_self x z)

/-- The binary symplectic inner product
$\omega((x_1, z_1), (x_2, z_2)) = \sum_{i=0}^{n-1} ((x_{1,i} \wedge z_{2,i}) \oplus
(z_{1,i} \wedge x_{2,i})) \in \mathbb{Z}/2\mathbb{Z}$ governing commutation of $n$-qubit Pauli
strings. -/
def pauliSymplectic {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, if xor (x₁ i && z₂ i) (z₁ i && x₂ i) then 1 else 0

/-- Definitional expansion of `pauliSymplectic`. -/
lemma pauliSymplectic_def {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliSymplectic x₁ z₁ x₂ z₂ =
      ∑ i : Fin n, if xor (x₁ i && z₂ i) (z₁ i && x₂ i) then 1 else 0 := by
  rfl

lemma pauliSymplectic_comm {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliSymplectic x₁ z₁ x₂ z₂ = pauliSymplectic x₂ z₂ x₁ z₁ := by
  rw [pauliSymplectic_def, pauliSymplectic_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x₁ i <;> cases z₁ i <;> cases x₂ i <;> cases z₂ i <;> rfl

@[simp]
lemma pauliSymplectic_self {n : ℕ} (x z : Fin n → Bool) :
    pauliSymplectic x z x z = 0 := by
  rw [pauliSymplectic_def]
  exact Finset.sum_eq_zero fun i _ ↦ by cases x i <;> cases z i <;> rfl

private lemma pauliMulPhase_swap (x₁ z₁ x₂ z₂ : Bool) :
    pauliMulPhase x₂ z₂ x₁ z₁ =
      pauliMulPhase x₁ z₁ x₂ z₂ + if xor (x₁ && z₂) (z₁ && x₂) then (2 : ZMod 4) else 0 := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

private def zmodTwoToFour : ZMod 2 →+ ZMod 4 where
  toFun s := if s = 0 then 0 else 2
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

private lemma sum_pauliMulPhase_swap {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    (∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
      (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) +
        if pauliSymplectic x₁ z₁ x₂ z₂ = 0 then 0 else 2 := by
  have h1 : (∑ i : Fin n, pauliMulPhase (x₂ i) (z₂ i) (x₁ i) (z₁ i)) =
      ∑ i : Fin n, (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i) +
        if xor (x₁ i && z₂ i) (z₁ i && x₂ i) then (2 : ZMod 4) else 0) :=
    Finset.sum_congr rfl fun i _ ↦ pauliMulPhase_swap (x₁ i) (z₁ i) (x₂ i) (z₂ i)
  rw [h1, Finset.sum_add_distrib]
  congr 1
  have hhom : ∀ i : Fin n,
      (if xor (x₁ i && z₂ i) (z₁ i && x₂ i) then (2 : ZMod 4) else 0) =
        zmodTwoToFour (if xor (x₁ i && z₂ i) (z₁ i && x₂ i) then 1 else 0) :=
    fun i ↦ by cases xor (x₁ i && z₂ i) (z₁ i && x₂ i) <;> rfl
  simp_rw [hhom, ← map_sum]
  rfl

/-- Factoring a `ZMod 4` phase out of `pauliNMat k x z`. -/
lemma pauliNMat_smul_zero {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b; simp [pauliNMat_def]

/-- Two unsigned $n$-qubit Pauli strings commute if and only if their binary symplectic inner
product `pauliSymplectic x₁ z₁ x₂ z₂` vanishes. -/
theorem pauliNMat_zero_comm_iff {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁ ↔
      pauliSymplectic x₁ z₁ x₂ z₂ = 0 := by
  rw [pauliNMat_mul, pauliNMat_mul,
    show (fun i ↦ xor (x₂ i) (x₁ i)) = fun i ↦ xor (x₁ i) (x₂ i) from
      funext fun _ ↦ Bool.xor_comm _ _,
    show (fun i ↦ xor (z₂ i) (z₁ i)) = fun i ↦ xor (z₁ i) (z₂ i) from
      funext fun _ ↦ Bool.xor_comm _ _]
  simp only [zero_add]
  rw [sum_pauliMulPhase_swap x₁ z₁ x₂ z₂]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [ite_eq_left_iff.mpr fun hne ↦ (hne h).elim, add_zero]⟩
  have heq : pauliNUnitary (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
      (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) =
    pauliNUnitary ((∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) +
      if pauliSymplectic x₁ z₁ x₂ z₂ = 0 then 0 else 2)
      (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := Subtype.ext h
  have hphase : (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) =
      (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) +
        if pauliSymplectic x₁ z₁ x₂ z₂ = 0 then 0 else 2 :=
    congrArg Prod.fst (@pauliNUnitary_injective n (_, _, _) (_, _, _) heq)
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim] at hphase
  have h02 : (0 : ZMod 4) = 2 :=
    add_left_cancel (a := ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
      (by rw [add_zero]; exact hphase)
  revert h02; decide

/-- When `pauliSymplectic x₁ z₁ x₂ z₂ ≠ 0`, the unsigned Pauli strings `pauliNMat 0 x₁ z₁` and
`pauliNMat 0 x₂ z₂` anticommute. -/
theorem pauliNMat_zero_anticomm_of_pauliSymplectic_ne_zero {n : ℕ}
    {x₁ z₁ x₂ z₂ : Fin n → Bool} (h : pauliSymplectic x₁ z₁ x₂ z₂ ≠ 0) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = -(pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁) := by
  rw [pauliNMat_mul, pauliNMat_mul,
    show (fun i ↦ xor (x₂ i) (x₁ i)) = fun i ↦ xor (x₁ i) (x₂ i) from
      funext fun _ ↦ Bool.xor_comm _ _,
    show (fun i ↦ xor (z₂ i) (z₁ i)) = fun i ↦ xor (z₁ i) (z₂ i) from
      funext fun _ ↦ Bool.xor_comm _ _]
  simp only [zero_add]
  rw [sum_pauliMulPhase_swap x₁ z₁ x₂ z₂, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim,
    pauliNMat_smul_zero (∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)),
    pauliNMat_smul_zero ((∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) + 2),
    pauliPhase_add, pauliPhase_two]
  simp

/-- Universal commutation/anticommutation dichotomy for unsigned $n$-qubit Pauli strings. -/
theorem pauliNMat_zero_comm_or_anticomm {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁ ∨
      pauliNMat 0 x₁ z₁ * pauliNMat 0 x₂ z₂ = -(pauliNMat 0 x₂ z₂ * pauliNMat 0 x₁ z₁) := by
  by_cases h : pauliSymplectic x₁ z₁ x₂ z₂ = 0
  · exact Or.inl ((pauliNMat_zero_comm_iff x₁ z₁ x₂ z₂).mpr h)
  · exact Or.inr (pauliNMat_zero_anticomm_of_pauliSymplectic_ne_zero h)

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl

private lemma pauliPiQuarter_mul_conj {n : ℕ} (qx qz : Fin n → Bool) :
    ((Real.sqrt 2 : ℂ)⁻¹ •
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - Complex.I • pauliNMat 0 qx qz)) *
      ((Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • pauliNMat 0 qx qz)) = 1 := by
  let Q := pauliNMat 0 qx qz
  have hQsq : Q * Q = 1 := pauliNMat_zero_mul_self qx qz
  have hprod : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - Complex.I • Q) *
      (1 + Complex.I • Q) = (2 : ℂ) • 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, hQsq]
    ext a b; simp; ring
  change ((Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • Q)) *
      ((Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • Q)) = 1
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hprod, smul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex]
  norm_num

private lemma pauliPiQuarter_conj_mul {n : ℕ} (qx qz : Fin n → Bool) :
    ((Real.sqrt 2 : ℂ)⁻¹ •
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + Complex.I • pauliNMat 0 qx qz)) *
      ((Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • pauliNMat 0 qx qz)) = 1 := by
  let Q := pauliNMat 0 qx qz
  have hQsq : Q * Q = 1 := pauliNMat_zero_mul_self qx qz
  have hprod : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + Complex.I • Q) *
      (1 - Complex.I • Q) = (2 : ℂ) • 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, hQsq]
    ext a b; simp; ring
  change ((Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • Q)) *
      ((Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • Q)) = 1
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hprod, smul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex]
  norm_num

private lemma pauliPiQuarter_mem_unitaryGroup {n : ℕ} (qx qz : Fin n → Bool) :
    ((Real.sqrt 2 : ℂ)⁻¹ •
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - Complex.I • pauliNMat 0 qx qz)) ∈
      Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hQstar : star (pauliNMat 0 qx qz) = pauliNMat 0 qx qz := by
    rw [Matrix.star_eq_conjTranspose, pauliNMat_zero_conjTranspose]
  have hstar :
      star ((Real.sqrt 2 : ℂ)⁻¹ •
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - Complex.I • pauliNMat 0 qx qz)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • pauliNMat 0 qx qz) := by
    simp [star_smul, hQstar, sub_eq_add_neg]
  rw [hstar]
  exact pauliPiQuarter_mul_conj qx qz

/-- The multi-qubit quarter-turn Pauli rotation unitary
$\exp(-i\frac{\pi}{4} P_{q_x, q_z}) = \frac{1}{\sqrt{2}}(I_{2^n} - i\,P_{q_x, q_z}) \in
\mathrm{U}(2^n)$. -/
noncomputable def pauliPiQuarterUnitary {n : ℕ} (qx qz : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨(Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • pauliNMat 0 qx qz),
    pauliPiQuarter_mem_unitaryGroup qx qz⟩

/-- Matrix-level definitional expansion of `pauliPiQuarterUnitary qx qz`. -/
lemma pauliPiQuarterUnitary_def {n : ℕ} (qx qz : Fin n → Bool) :
    (pauliPiQuarterUnitary qx qz : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • pauliNMat 0 qx qz) := by
  rfl

@[simp, grind =]
lemma coe_pauliPiQuarterUnitary {n : ℕ} (qx qz : Fin n → Bool) :
    (pauliPiQuarterUnitary qx qz : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • pauliNMat 0 qx qz) := by
  rfl

/-- Matrix-level expansion of `(pauliPiQuarterUnitary qx qz)⁻¹`. -/
lemma coe_pauliPiQuarterUnitary_inv {n : ℕ} (qx qz : Fin n → Bool) :
    (((pauliPiQuarterUnitary qx qz)⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • pauliNMat 0 qx qz) := by
  have hvmem :
      ((Real.sqrt 2 : ℂ)⁻¹ •
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + Complex.I • pauliNMat 0 qx qz)) ∈
        Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hQstar : star (pauliNMat 0 qx qz) = pauliNMat 0 qx qz := by
      rw [Matrix.star_eq_conjTranspose, pauliNMat_zero_conjTranspose]
    have hstar :
        star ((Real.sqrt 2 : ℂ)⁻¹ •
          ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + Complex.I • pauliNMat 0 qx qz)) =
          (Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • pauliNMat 0 qx qz) := by
      simp [star_smul, hQstar, sub_eq_add_neg]
    rw [hstar]
    exact pauliPiQuarter_conj_mul qx qz
  let V : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨(Real.sqrt 2 : ℂ)⁻¹ • (1 + Complex.I • pauliNMat 0 qx qz), hvmem⟩
  have hinv : (pauliPiQuarterUnitary qx qz)⁻¹ = V :=
    inv_eq_of_mul_eq_one_right (Subtype.ext (pauliPiQuarter_mul_conj qx qz))
  exact congrArg Subtype.val hinv

/-- Squaring a quarter-turn Pauli rotation yields the half-turn Pauli rotation
$\exp(-i\frac{\pi}{2} P_{q_x, q_z}) = -i\,P_{q_x, q_z} = \mathrm{pauliNUnitary}\ 3\ q_x\ q_z$. -/
theorem pauliPiQuarterUnitary_sq {n : ℕ} (qx qz : Fin n → Bool) :
    pauliPiQuarterUnitary qx qz ^ 2 = pauliNUnitary 3 qx qz := by
  apply Subtype.ext
  rw [sq, Submonoid.coe_mul, coe_pauliPiQuarterUnitary, coe_pauliNUnitary,
    pauliNMat_smul_zero 3 qx qz, pauliPhase_three]
  let Q := pauliNMat 0 qx qz
  have hQsq : Q * Q = 1 := pauliNMat_zero_mul_self qx qz
  have hsq : ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - Complex.I • Q) *
      (1 - Complex.I • Q) = ((-2 : ℂ) * Complex.I) • Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, hQsq]
    ext a b; simp; ring
  change ((Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • Q)) *
      ((Real.sqrt 2 : ℂ)⁻¹ • (1 - Complex.I • Q)) = (-Complex.I) • Q
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq, smul_smul, smul_smul,
    inv_sqrt_two_mul_self_complex]
  congr 1; ring

/-- Computable Heisenberg conjugation code for `pauliPiQuarterUnitary qx qz` acting on the
parameter tuple `(k, x, z)` of `pauliNUnitary k x z`. -/
def pauliPiQuarterConjCode {n : ℕ} (qx qz : Fin n → Bool)
    (p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool)) :
    ZMod 4 × (Fin n → Bool) × (Fin n → Bool) :=
  if pauliSymplectic qx qz p.2.1 p.2.2 = 0 then p
  else
    (3 + p.1 + ∑ i : Fin n, pauliMulPhase (qx i) (qz i) (p.2.1 i) (p.2.2 i),
      fun i ↦ xor (qx i) (p.2.1 i), fun i ↦ xor (qz i) (p.2.2 i))

/-- Definitional expansion of `pauliPiQuarterConjCode`. -/
lemma pauliPiQuarterConjCode_def {n : ℕ} (qx qz : Fin n → Bool)
    (p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool)) :
    pauliPiQuarterConjCode qx qz p =
      if pauliSymplectic qx qz p.2.1 p.2.2 = 0 then p
      else
        (3 + p.1 + ∑ i : Fin n, pauliMulPhase (qx i) (qz i) (p.2.1 i) (p.2.2 i),
          fun i ↦ xor (qx i) (p.2.1 i), fun i ↦ xor (qz i) (p.2.2 i)) := by
  rfl

/-- When `pauliSymplectic qx qz x z = 0`, conjugation by `pauliPiQuarterUnitary qx qz` fixes
`pauliNUnitary k x z`. -/
theorem pauliPiQuarterUnitary_conj_of_comm {n : ℕ} {qx qz x z : Fin n → Bool}
    (k : ZMod 4) (hcomm : pauliSymplectic qx qz x z = 0) :
    pauliPiQuarterUnitary qx qz * pauliNUnitary k x z * (pauliPiQuarterUnitary qx qz)⁻¹ =
      pauliNUnitary k x z := by
  have hQP : pauliNMat 0 qx qz * pauliNMat 0 x z = pauliNMat 0 x z * pauliNMat 0 qx qz :=
    (pauliNMat_zero_comm_iff qx qz x z).mpr hcomm
  have hUk : pauliPiQuarterUnitary qx qz * pauliNUnitary k x z =
      pauliNUnitary k x z * pauliPiQuarterUnitary qx qz := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliPiQuarterUnitary, coe_pauliNUnitary,
      pauliNMat_smul_zero k x z]
    simp [sub_mul, mul_sub, smul_sub, hQP, smul_smul, mul_comm, mul_left_comm]
  rw [hUk, mul_assoc, mul_inv_cancel, mul_one]

/-- When `pauliSymplectic qx qz x z ≠ 0`, conjugation by `pauliPiQuarterUnitary qx qz` maps
`pauliNUnitary k x z` to $(-i) P_{q_x, q_z} P_{k, x, z}$. -/
theorem pauliPiQuarterUnitary_conj_of_anticomm {n : ℕ} {qx qz x z : Fin n → Bool}
    (k : ZMod 4) (hanti : pauliSymplectic qx qz x z ≠ 0) :
    pauliPiQuarterUnitary qx qz * pauliNUnitary k x z * (pauliPiQuarterUnitary qx qz)⁻¹ =
      pauliNUnitary 3 (fun _ ↦ false) (fun _ ↦ false) *
        pauliNUnitary 0 qx qz * pauliNUnitary k x z := by
  have hPQ : pauliNMat 0 x z * pauliNMat 0 qx qz = -(pauliNMat 0 qx qz * pauliNMat 0 x z) := by
    rw [pauliNMat_zero_anticomm_of_pauliSymplectic_ne_zero hanti, neg_neg]
  have hinv_comm : pauliNUnitary k x z * (pauliPiQuarterUnitary qx qz)⁻¹ =
      pauliPiQuarterUnitary qx qz * pauliNUnitary k x z := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliPiQuarterUnitary_inv,
      coe_pauliPiQuarterUnitary, coe_pauliNUnitary, pauliNMat_smul_zero k x z,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_add, mul_one, sub_mul, one_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hPQ]
    ext a b; simp; ring
  calc pauliPiQuarterUnitary qx qz * pauliNUnitary k x z * (pauliPiQuarterUnitary qx qz)⁻¹
      = (pauliPiQuarterUnitary qx qz ^ 2) * pauliNUnitary k x z := by
        rw [mul_assoc, hinv_comm, ← mul_assoc, ← sq]
    _ = pauliNUnitary 3 (fun _ ↦ false) (fun _ ↦ false) *
          pauliNUnitary 0 qx qz * pauliNUnitary k x z := by
        rw [pauliPiQuarterUnitary_sq]
        congr 1; rw [pauliNUnitary_mul]; simp [pauliMulPhase_false_false_left]

/-- Exact Heisenberg conjugation formula identifying conjugation by `pauliPiQuarterUnitary qx qz`
with the computable code `pauliPiQuarterConjCode qx qz p`. -/
theorem pauliPiQuarterUnitary_conj_eq_code {n : ℕ} (qx qz : Fin n → Bool)
    (p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool)) :
    pauliPiQuarterUnitary qx qz * pauliNUnitary p.1 p.2.1 p.2.2 *
        (pauliPiQuarterUnitary qx qz)⁻¹ =
      pauliNUnitary (pauliPiQuarterConjCode qx qz p).1
        (pauliPiQuarterConjCode qx qz p).2.1 (pauliPiQuarterConjCode qx qz p).2.2 := by
  by_cases h : pauliSymplectic qx qz p.2.1 p.2.2 = 0
  · have hcode : pauliPiQuarterConjCode qx qz p = p := by
      rw [pauliPiQuarterConjCode_def, ite_eq_left_iff.mpr fun hne ↦ (hne h).elim]
    rw [pauliPiQuarterUnitary_conj_of_comm p.1 h, hcode]
  · have hcode : pauliPiQuarterConjCode qx qz p =
        (3 + p.1 + ∑ i : Fin n, pauliMulPhase (qx i) (qz i) (p.2.1 i) (p.2.2 i),
          fun i ↦ xor (qx i) (p.2.1 i), fun i ↦ xor (qz i) (p.2.2 i)) := by
      rw [pauliPiQuarterConjCode_def, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
    rw [pauliPiQuarterUnitary_conj_of_anticomm p.1 h, hcode, pauliNUnitary_mul, pauliNUnitary_mul]
    simp [pauliMulPhase_false_false_left]

/-- Every multi-qubit quarter-turn Pauli rotation `pauliPiQuarterUnitary qx qz` belongs to the
$n$-qubit Clifford group `cliffordGroup n`. -/
theorem pauliPiQuarterUnitary_mem_cliffordGroup {n : ℕ} (qx qz : Fin n → Bool) :
    pauliPiQuarterUnitary qx qz ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]
  intro g hg
  obtain ⟨k, x, z, rfl⟩ := mem_pauliQubitGroup_iff.mp hg
  rw [pauliPiQuarterUnitary_conj_eq_code qx qz (k, x, z)]
  exact pauliNUnitary_mem_pauliQubitGroup _ _ _

end QuarterTurnPauliRotations

section StabilizerStates

/-- Hilbert-space linear action of an $n$-qubit unitary matrix $U \in \mathrm{U}(2^n)$ on
`QubitSpace n`. -/
noncomputable def unitaryAct {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- Definitional identification of `unitaryAct U` with `Matrix.toEuclideanLin U`. -/
lemma unitaryAct_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryAct U = Matrix.toEuclideanLin (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rfl

lemma unitaryAct_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    unitaryAct U ψ = Matrix.toEuclideanLin (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ψ := by
  rfl

private lemma unitaryAct_eq_toLinearIsometryEquiv {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    unitaryAct U ψ = Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U ψ).symm

@[simp, grind =]
lemma unitaryAct_one {n : ℕ} :
    unitaryAct (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) = LinearMap.id := by
  ext ψ x
  rw [unitaryAct_eq_toLinearIsometryEquiv, map_one]
  rfl

@[simp, grind =]
lemma unitaryAct_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryAct (U * V) = unitaryAct U ∘ₗ unitaryAct V := by
  ext ψ x
  rw [LinearMap.comp_apply, unitaryAct_eq_toLinearIsometryEquiv,
    unitaryAct_eq_toLinearIsometryEquiv, unitaryAct_eq_toLinearIsometryEquiv,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]

lemma unitaryAct_mul_apply {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) :
    unitaryAct (U * V) ψ = unitaryAct U (unitaryAct V ψ) := by
  rw [unitaryAct_mul, LinearMap.comp_apply]

@[simp]
lemma unitaryAct_inv_apply_unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) :
    unitaryAct U⁻¹ (unitaryAct U ψ) = ψ := by
  rw [← unitaryAct_mul_apply, inv_mul_cancel, unitaryAct_one, LinearMap.id_apply]

@[simp]
lemma unitaryAct_apply_inv_unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) :
    unitaryAct U (unitaryAct U⁻¹ ψ) = ψ := by
  rw [← unitaryAct_mul_apply, mul_inv_cancel, unitaryAct_one, LinearMap.id_apply]

@[simp]
lemma inner_unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ φ : QubitSpace n) :
    ⟪unitaryAct U ψ, unitaryAct U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [unitaryAct_eq_toLinearIsometryEquiv, unitaryAct_eq_toLinearIsometryEquiv,
    LinearIsometryEquiv.inner_map_map]

lemma inner_unitaryAct_left {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (ψ φ : QubitSpace n) :
    ⟪unitaryAct U ψ, φ⟫_ℂ = ⟪ψ, unitaryAct U⁻¹ φ⟫_ℂ := by
  conv_lhs => rw [← unitaryAct_apply_inv_unitaryAct U φ, inner_unitaryAct]

@[simp, grind =]
lemma norm_unitaryAct {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    ‖unitaryAct U ψ‖ = ‖ψ‖ := by
  rw [unitaryAct_eq_toLinearIsometryEquiv, LinearIsometryEquiv.norm_map]

@[grind =]
lemma isNormalizedState_unitaryAct_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    IsNormalizedState (unitaryAct U ψ) ↔ IsNormalizedState ψ := by
  simp [isNormalizedState_iff]

@[simp]
lemma unitaryAct_phaseUnitary {n : ℕ} (τ : unitary ℂ) (ψ : QubitSpace n) :
    unitaryAct (phaseUnitary n τ) ψ = (τ : ℂ) • ψ := by
  ext x
  change ((phaseUnitary n τ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp) x =
    (τ : ℂ) * ψ.ofLp x
  simp [coe_phaseUnitary, Matrix.smul_mulVec, Matrix.one_mulVec]

@[simp]
lemma unitaryAct_pauliSiteX {n : ℕ} (i : Fin n) : unitaryAct (pauliSiteX i) = pauliXOp i :=
  toEuclideanLin_pauliSiteX i

@[simp]
lemma unitaryAct_pauliSiteY {n : ℕ} (i : Fin n) : unitaryAct (pauliSiteY i) = pauliYOp i :=
  toEuclideanLin_pauliSiteY i

@[simp]
lemma unitaryAct_pauliSiteZ {n : ℕ} (i : Fin n) : unitaryAct (pauliSiteZ i) = pauliZOp i :=
  toEuclideanLin_pauliSiteZ i

/-- The Pauli stabilizer subgroup $\{g \in P_n \mid g\psi = \psi\} \le P_n$ of $\psi$. -/
@[expose] noncomputable def pauliStabilizer {n : ℕ} (ψ : QubitSpace n) :
    Subgroup (pauliQubitGroup n) where
  carrier := {g : pauliQubitGroup n | Matrix.toEuclideanLin g.val.val ψ = ψ}
  one_mem' := by ext a; exact congrFun (Matrix.one_mulVec ψ.ofLp) a
  mul_mem' {g h} hg hh := by
    change unitaryAct (g.val * h.val) ψ = ψ
    rw [unitaryAct_mul_apply]
    exact congrArg (unitaryAct g.val) (by simpa [unitaryAct_def] using hh) |>.trans hg
  inv_mem' {g} hg := by
    change unitaryAct (g⁻¹).val ψ = ψ
    have h1 : unitaryAct g.val ψ = ψ := by simpa [unitaryAct_def] using hg
    calc unitaryAct (g⁻¹).val ψ = unitaryAct g.val⁻¹ (unitaryAct g.val ψ) := by
          rw [show (g⁻¹).val = g.val⁻¹ from rfl, h1]
      _ = ψ := unitaryAct_inv_apply_unitaryAct g.val ψ

/-- Membership characterization of `pauliStabilizer ψ`. -/
@[simp, grind =] theorem mem_pauliStabilizer_iff {n : ℕ} {ψ : QubitSpace n}
    {g : pauliQubitGroup n} : g ∈ pauliStabilizer ψ ↔ Matrix.toEuclideanLin g.val.val ψ = ψ :=
  Iff.rfl

/-- An $n$-qubit state $\psi$ is a *stabilizer state* if $\|\psi\| = 1$ and $\psi$ is fixed by a
commutative subgroup $S \le P_n$ of cardinality $2^n$. -/
@[expose] def IsStabilizerState {n : ℕ} (ψ : QubitSpace n) : Prop :=
  IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
    IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧ ∀ g ∈ S, Matrix.toEuclideanLin g.val.val ψ = ψ

/-- Definitional expansion of `IsStabilizerState`. -/
lemma isStabilizerState_def {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ = (IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
      IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧
          ∀ g ∈ S, Matrix.toEuclideanLin g.val.val ψ = ψ) := rfl

/-- Logical equivalence characterization of `IsStabilizerState`. -/
lemma isStabilizerState_iff {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔ IsNormalizedState ψ ∧ ∃ S : Subgroup (pauliQubitGroup n),
      IsMulCommutative S ∧ Nat.card S = 2 ^ n ∧ ∀ g ∈ S, Matrix.toEuclideanLin g.val.val ψ = ψ :=
  Iff.rfl

/-- Characterization of `IsStabilizerState` in terms of `unitaryAct` and pointwise commutation. -/
lemma isStabilizerState_iff_unitaryAct {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔
      IsNormalizedState ψ ∧
        ∃ S : Subgroup ↥(pauliQubitGroup n),
          (∀ a ∈ S, ∀ b ∈ S, a * b = b * a) ∧
          Nat.card ↥S = 2 ^ n ∧
          ∀ g : ↥(pauliQubitGroup n), g ∈ S → unitaryAct g.val ψ = ψ := by
  rw [isStabilizerState_iff]
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ ?_
  refine and_congr_left fun _ ↦ ?_
  exact ⟨fun h a ha b hb ↦ congrArg Subtype.val (h.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩),
    fun h ↦ ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (h a ha b hb)⟩⟩⟩

/-- Every pure stabilizer state is normalized. -/
lemma IsStabilizerState.isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : IsNormalizedState ψ :=
  hψ.1

/-- Global phase invariance of pure $n$-qubit stabilizer states: for $c \in \mathbb{C}$ with
$\|c\| = 1$, $c \cdot \psi$ is a stabilizer state if and only if $\psi$ is a stabilizer state. -/
theorem isStabilizerState_smul_iff {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (ψ : QubitSpace n) :
    IsStabilizerState (c • ψ) ↔ IsStabilizerState ψ := by
  have hcne : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hnorm : IsNormalizedState (c • ψ) ↔ IsNormalizedState ψ := by
    simp [isNormalizedState_iff, norm_smul, hc]
  have hfix : ∀ g : ↥(pauliQubitGroup n),
      unitaryAct g.val (c • ψ) = c • ψ ↔ unitaryAct g.val ψ = ψ := fun g ↦ by
    rw [map_smul]
    exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hcne] using congrArg (c⁻¹ • ·) h,
      fun h ↦ by rw [h]⟩
  simp only [isStabilizerState_iff_unitaryAct, hnorm, hfix]

/-- Forward Clifford invariance of pure $n$-qubit stabilizer states. -/
theorem IsStabilizerState.unitaryAct_of_mem_cliffordGroup {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) :
    IsStabilizerState (unitaryAct U ψ) := by
  rcases (isStabilizerState_iff_unitaryAct ψ).mp hψ with ⟨hnorm, S, hab, hcard, hfix⟩
  let φ : MulAut ↥(pauliQubitGroup n) := cliffordConjAut n ⟨U, hU⟩
  let S' : Subgroup ↥(pauliQubitGroup n) := S.map φ.toMonoidHom
  rw [isStabilizerState_iff_unitaryAct]
  refine ⟨(isNormalizedState_unitaryAct_iff U ψ).mpr hnorm, S', ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change φ a * φ b = φ b * φ a; rw [← map_mul, hab a ha b hb, map_mul]
  · let e : ↥S ≃ ↥S' :=
      { toFun := fun x ↦ ⟨φ x.val, x.val, x.property, rfl⟩
        invFun := fun y ↦ ⟨φ.symm y.val, by
          rcases y.property with ⟨x, hx, hxy⟩
          exact (φ.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
    rw [← Nat.card_congr e, hcard]
  · rintro _ ⟨g, hg, rfl⟩
    change unitaryAct (U * g.val * U⁻¹) (unitaryAct U ψ) = unitaryAct U ψ
    rw [← unitaryAct_mul_apply, mul_assoc, inv_mul_cancel, mul_one, unitaryAct_mul_apply,
      hfix g hg]

/-- Equivalence form of Clifford invariance: for $U \in \mathrm{Cl}_n$, `unitaryAct U ψ` is a
stabilizer state if and only if `ψ` is a stabilizer state. -/
theorem isStabilizerState_unitaryAct_iff_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n) (ψ : QubitSpace n) :
    IsStabilizerState (unitaryAct U ψ) ↔ IsStabilizerState ψ :=
  ⟨fun h ↦ by simpa using h.unitaryAct_of_mem_cliffordGroup ((cliffordGroup n).inv_mem hU),
   fun h ↦ h.unitaryAct_of_mem_cliffordGroup hU⟩

private lemma pauliNMat_diagZ_apply {n : ℕ} (k : ZMod 4) (z a b : Fin n → Bool) :
    pauliNMat k (fun _ ↦ false) z a b =
      if a = b then
        pauliPhase (k + ∑ i : Fin n, if a i && z i then (2 : ZMod 4) else 0)
      else 0 := by
  classical
  rw [pauliNMat_def]
  split_ifs with hab
  · subst hab
    rw [pauliPhase_add]
    congr 1; rw [← prod_pauliPhase]
    exact Finset.prod_congr rfl fun i _ ↦ by cases a i <;> cases z i <;> simp [finTwoEquiv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hzero : (∏ j : Fin n,
        pauliBitMat false (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) <| by
        cases hz : z i <;> cases ha : a i <;> cases hb : b i <;> simp_all [finTwoEquiv]
    rw [hzero, mul_zero]

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is a pure stabilizer
state, stabilized by the $2^n$-element diagonal Pauli-$Z$ subgroup
$\{(-1)^{x \cdot z} P_{0, z} : z \in \{0, 1\}^n\}$. -/
theorem isStabilizerState_ket {n : ℕ} (x : Fin n → Bool) : IsStabilizerState (ket x) := by
  classical
  let kx : (Fin n → Bool) → ZMod 4 := fun z ↦ ∑ i : Fin n, if x i && z i then 2 else 0
  have hbit : ∀ a b c : Bool,
      (if a && xor b c then (2 : ZMod 4) else 0) =
        (if a && b then 2 else 0) + (if a && c then 2 else 0) := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have hkx_add : ∀ z₁ z₂ : Fin n → Bool, kx (fun i ↦ xor (z₁ i) (z₂ i)) = kx z₁ + kx z₂ := by
    intro z₁ z₂
    simp only [kx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hbit (x i) (z₁ i) (z₂ i)
  have hkx_self : ∀ z : Fin n → Bool, kx z + kx z = 0 := fun z ↦ by
    have h := (hkx_add z z).symm
    simp_rw [Bool.xor_self] at h
    simpa [kx] using h
  let f : (Fin n → Bool) → ↥(pauliQubitGroup n) :=
    fun z ↦ ⟨pauliNUnitary (kx z) (fun _ ↦ false) z, pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
  have hf_mul : ∀ z₁ z₂ : Fin n → Bool, f z₁ * f z₂ = f (fun i ↦ xor (z₁ i) (z₂ i)) := by
    intro z₁ z₂; apply Subtype.ext
    change pauliNUnitary (kx z₁) (fun _ ↦ false) z₁ * pauliNUnitary (kx z₂) (fun _ ↦ false) z₂ =
      pauliNUnitary (kx (fun i ↦ xor (z₁ i) (z₂ i))) (fun _ ↦ false) (fun i ↦ xor (z₁ i) (z₂ i))
    rw [pauliNUnitary_mul, hkx_add]
    simp_rw [show ∀ i : Fin n, pauliMulPhase false (z₁ i) false (z₂ i) = 0 from
      fun i ↦ by cases z₁ i <;> cases z₂ i <;> decide,
      Finset.sum_const_zero, add_zero, Bool.false_xor]
  let S : Subgroup ↥(pauliQubitGroup n) :=
    { carrier := Set.range f
      one_mem' := ⟨fun _ ↦ false, Subtype.ext (by simp [f, kx])⟩
      mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨_, (hf_mul z₁ z₂).symm⟩
      inv_mem' := by
        rintro _ ⟨z, rfl⟩; refine ⟨z, eq_inv_of_mul_eq_one_left ?_⟩
        rw [hf_mul]; exact Subtype.ext (by simp [f, kx]) }
  rw [isStabilizerState_iff_unitaryAct]
  refine ⟨isNormalizedState_ket x, S, ?_, ?_, ?_⟩
  · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    rw [hf_mul, hf_mul]; congr 1; funext i; exact Bool.xor_comm _ _
  · have hfinj : Function.Injective f := fun z₁ z₂ hfz ↦
      congrArg (fun p ↦ p.2.2) (@pauliNUnitary_injective n (_, _, z₁) (_, _, z₂)
        (congrArg Subtype.val hfz))
    change Nat.card ↥(Set.range f) = 2 ^ n
    rw [← Nat.card_congr (Equiv.ofInjective f hfinj), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rintro _ ⟨z, rfl⟩
    ext a
    change (pauliNMat (kx z) (fun _ ↦ false) z *ᵥ (ket x).ofLp) a = (ket x).ofLp a
    rw [Matrix.mulVec, dotProduct]
    simp_rw [pauliNMat_diagZ_apply, ket_apply]
    rw [Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx]) (by simp)]
    by_cases hax : a = x
    · subst hax
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      change pauliPhase (kx z + kx z) * 1 = 1
      rw [hkx_self, pauliPhase_zero, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hax h).elim, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ (hax h).elim).symm

/-- The uniform product state $|+\rangle^{\otimes n} \in \mathrm{QubitSpace}(n)$, with constant
computational-basis amplitude $2^{-n/2}$ at every bitstring $x \in \{0, 1\}^n$. -/
noncomputable def plusProductState (n : ℕ) : QubitSpace n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((Real.sqrt 2 : ℂ)⁻¹) ^ n)

/-- Definitional expansion of `plusProductState n`. -/
lemma plusProductState_def (n : ℕ) :
    plusProductState n = WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((Real.sqrt 2 : ℂ)⁻¹) ^ n) := by
  rfl

@[simp, grind =]
lemma plusProductState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusProductState n).ofLp x = ((Real.sqrt 2 : ℂ)⁻¹) ^ n := by
  rfl

/-- The uniform product state `plusProductState n` is normalized for every $n \in \mathbb{N}$. -/
theorem isNormalizedState_plusProductState (n : ℕ) : IsNormalizedState (plusProductState n) := by
  rw [isNormalizedState_iff]
  have hsq : ‖plusProductState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool, ‖(plusProductState n).ofLp x‖ ^ 2 = ((2 : ℝ)⁻¹) ^ n := by
      intro x
      rw [plusProductState_apply, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm n 2, pow_mul, inv_pow,
        Real.sq_sqrt (by positivity)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  nlinarith [norm_nonneg (plusProductState n)]

/-- Every sitewise Pauli-$X$ operator fixes `plusProductState n`. -/
@[simp]
theorem pauliXOp_plusProductState {n : ℕ} (i : Fin n) :
    pauliXOp i (plusProductState n) = plusProductState n := by
  ext x; simp

private lemma pauliNMat_pureX_apply {n : ℕ} (x a b : Fin n → Bool) :
    pauliNMat 0 x (fun _ ↦ false) a b = if b = (fun i ↦ xor (x i) (a i)) then 1 else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  split_ifs with hb
  · subst hb
    exact Finset.prod_eq_one fun i _ ↦ by
      cases hx : x i <;> cases ha : a i <;> simp [hx, ha, finTwoEquiv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases ha : a i <;> cases hbi : b i <;> simp_all [finTwoEquiv]

/-- The uniform product state $|+\rangle^{\otimes n}$ is a pure $n$-qubit stabilizer state,
stabilized by the $2^n$-element Pauli-$X$ subgroup $\{P_{x, 0} : x \in \{0, 1\}^n\}$. -/
theorem isStabilizerState_plusProductState (n : ℕ) : IsStabilizerState (plusProductState n) := by
  classical
  let f : (Fin n → Bool) → ↥(pauliQubitGroup n) :=
    fun x ↦ ⟨pauliNUnitary 0 x (fun _ ↦ false), pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
  have hf_mul : ∀ x₁ x₂ : Fin n → Bool, f x₁ * f x₂ = f (fun i ↦ xor (x₁ i) (x₂ i)) := by
    intro x₁ x₂; apply Subtype.ext
    change pauliNUnitary 0 x₁ (fun _ ↦ false) * pauliNUnitary 0 x₂ (fun _ ↦ false) =
      pauliNUnitary 0 (fun i ↦ xor (x₁ i) (x₂ i)) (fun _ ↦ false)
    rw [pauliNUnitary_mul]
    simp_rw [show ∀ i : Fin n, pauliMulPhase (x₁ i) false (x₂ i) false = 0 from
      fun i ↦ by cases x₁ i <;> cases x₂ i <;> decide,
      Finset.sum_const_zero, add_zero, Bool.false_xor]
  let S : Subgroup ↥(pauliQubitGroup n) :=
    { carrier := Set.range f
      one_mem' := ⟨fun _ ↦ false, Subtype.ext (by simp [f])⟩
      mul_mem' := by rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨_, (hf_mul x₁ x₂).symm⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩; refine ⟨x, eq_inv_of_mul_eq_one_left ?_⟩
        rw [hf_mul]; exact Subtype.ext (by simp [f]) }
  rw [isStabilizerState_iff_unitaryAct]
  refine ⟨isNormalizedState_plusProductState n, S, ?_, ?_, ?_⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    rw [hf_mul, hf_mul]; congr 1; funext i; exact Bool.xor_comm _ _
  · have hfinj : Function.Injective f := fun x₁ x₂ hfx ↦
      congrArg (fun p ↦ p.2.1) (@pauliNUnitary_injective n (0, x₁, _) (0, x₂, _)
        (congrArg Subtype.val hfx))
    change Nat.card ↥(Set.range f) = 2 ^ n
    rw [← Nat.card_congr (Equiv.ofInjective f hfinj), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rintro _ ⟨x, rfl⟩
    ext a
    change (pauliNMat 0 x (fun _ ↦ false) *ᵥ (plusProductState n).ofLp) a =
      (plusProductState n).ofLp a
    rw [Matrix.mulVec, dotProduct]
    simp_rw [pauliNMat_pureX_apply, plusProductState_apply]
    rw [Finset.sum_eq_single (fun i ↦ xor (x i) (a i)) (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp

private lemma smul_eq_self_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {c : ℂ} (hc : c • ψ = ψ) : c = 1 := by
  rcases smul_eq_zero.mp (by rw [sub_smul, one_smul, hc, sub_self] : (c - 1) • ψ = 0) with
    h0 | hψ0
  · exact sub_eq_zero.mp h0
  · have hn : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
    rw [hψ0, norm_zero] at hn; exact absurd hn zero_ne_one

private lemma IsNormalizedState.pauliStabilizer_mem_iff_k {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {g : pauliQubitGroup n} (hg : g ∈ pauliStabilizer ψ) :
    ∃ (k : ZMod 4) (x z : Fin n → Bool), (k = 0 ∨ k = 2) ∧ g.val = pauliNUnitary k x z := by
  obtain ⟨k, x, z, hgk⟩ := mem_pauliQubitGroup_iff.mp g.property
  have hg2 : unitaryAct (g.val * g.val) ψ = ψ := (pauliStabilizer ψ).mul_mem hg hg
  have hsq : g.val * g.val = pauliNUnitary (k + k) (fun _ ↦ false) (fun _ ↦ false) := by
    rw [hgk, pauliNUnitary_mul]
    simp_rw [pauliMulPhase_self, Finset.sum_const_zero, add_zero, Bool.xor_self]
  have hact : unitaryAct (pauliNUnitary (k + k) (fun _ ↦ false) (fun _ ↦ false)) ψ =
      pauliPhase (k + k) • ψ := by
    ext a; change (pauliNMat (k + k) _ _ *ᵥ ψ.ofLp) a = pauliPhase (k + k) * ψ.ofLp a
    rw [pauliNMat_smul_zero, pauliNMat_zero_false_false, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  rw [hsq, hact] at hg2
  have hph1 : pauliPhase (k + k) = 1 := smul_eq_self_of_isNormalizedState hψ hg2
  refine ⟨k, x, z, ?_, hgk⟩
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ =>
    exfalso
    have h2 : pauliPhase (2 : ZMod 4) = 1 := hph1
    rw [pauliPhase_two] at h2; norm_num at h2
  | ⟨2, _⟩ => exact Or.inr rfl
  | ⟨3, _⟩ =>
    exfalso
    have h2 : pauliPhase (2 : ZMod 4) = 1 := hph1
    rw [pauliPhase_two] at h2; norm_num at h2

/-- Every element of `pauliStabilizer ψ` for a normalized pure state $\psi$ has real sign
$s \in \{1, -1\}$ (no $\pm i$ phase appears). -/
theorem IsNormalizedState.pauliStabilizer_mem_iff_sign {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {g : pauliQubitGroup n} (hg : g ∈ pauliStabilizer ψ) :
    ∃ (s : ℤ) (x z : Fin n → Bool), (s = 1 ∨ s = -1) ∧
      (g.val : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = (s : ℂ) • pauliNMat 0 x z := by
  obtain ⟨k, x, z, hk | hk, hgk⟩ := hψ.pauliStabilizer_mem_iff_k hg <;> subst hk
  · exact ⟨1, x, z, Or.inl rfl, by
      rw [hgk, coe_pauliNUnitary, pauliNMat_smul_zero, pauliPhase_zero]; simp⟩
  · exact ⟨-1, x, z, Or.inr rfl, by
      rw [hgk, coe_pauliNUnitary, pauliNMat_smul_zero, pauliPhase_two]; simp⟩

/-- For every normalized pure state $\psi$, `pauliStabilizer ψ` is commutative. -/
theorem IsNormalizedState.isMulCommutative_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : IsMulCommutative (pauliStabilizer ψ) where
  is_comm := ⟨fun g h ↦ by
    obtain ⟨s₁, x₁, z₁, _, hg⟩ := hψ.pauliStabilizer_mem_iff_sign g.property
    obtain ⟨s₂, x₂, z₂, _, hh⟩ := hψ.pauliStabilizer_mem_iff_sign h.property
    rcases pauliNMat_zero_comm_or_anticomm x₁ z₁ x₂ z₂ with hcomm | hanti
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change g.val.val.val * h.val.val.val = h.val.val.val * g.val.val.val
      rw [hg, hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
    · exfalso
      have hgh : unitaryAct (g.val.val * h.val.val) ψ = ψ :=
          (pauliStabilizer ψ).mul_mem g.property h.property
      have hhg : unitaryAct (h.val.val * g.val.val) ψ = ψ :=
          (pauliStabilizer ψ).mul_mem h.property g.property
      have hneg : unitaryAct (g.val.val * h.val.val) ψ = -unitaryAct (h.val.val * g.val.val) ψ := by
        ext a; change ((g.val.val.val * h.val.val.val) *ᵥ ψ.ofLp) a =
            -((h.val.val.val * g.val.val.val) *ᵥ ψ.ofLp) a
        rw [hg, hh, Matrix.smul_mul, Matrix.mul_smul, hanti]
        simp [Matrix.neg_mulVec, Matrix.smul_mulVec]
      rw [hgh, hhg] at hneg
      have hneg1 : (-1 : ℂ) • ψ = ψ := by
        ext a; simpa using congrArg (fun φ : QubitSpace n ↦ φ.ofLp a) hneg.symm
      have hc := smul_eq_self_of_isNormalizedState hψ hneg1; norm_num at hc⟩

end StabilizerStates

end QuantumInformation
