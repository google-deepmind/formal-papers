module
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectivePauli
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
# The Clifford Group, Stabilizer States, and Stabilizer Divisibility

This module develops the $n$-qubit Clifford group
$\mathcal{C}_n = N_{\mathrm{U}(2^n)}(\hat{\mathcal{P}}_n)$, stabilizer states
$\mathcal{C}_n |0\rangle^{\otimes n}$, Pauli stabilizer subgroups
$\mathrm{Stab}(\psi) \le \hat{\mathcal{P}}_n$, standard Clifford generators,
non-Cliffordness of the $T$ gate, and the $2^n$ divisibility theorem for arbitrary normalized pure
states under standard Lean axioms.

## Main definitions

- `PaperLib.QuantumInformation.cliffordGroup`, `PaperLib.QuantumInformation.IsStabilizerState`,
  `PaperLib.QuantumInformation.pauliStabilizer`.
- `PaperLib.QuantumInformation.qubitPermMat`, `PaperLib.QuantumInformation.pauliAxisPhaseMat`.

## Main results

- `PaperLib.QuantumInformation.mem_cliffordGroup_iff`,
  `PaperLib.QuantumInformation.mem_cliffordGroup_iff_conj_set_eq`,
  `PaperLib.QuantumInformation.mem_cliffordGroup_iff_projective_normalizer`,
  `PaperLib.QuantumInformation.mem_cliffordGroup_iff_projective_conj_mem`.
- `PaperLib.QuantumInformation.pauliGroup_le_cliffordGroup`,
  `PaperLib.QuantumInformation.tensorMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.qubitEmbedMat_phaseSMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.cnotMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.czMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.qubitPermMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.pauliAxisPhaseMat_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.qubitEmbedMat_tGateMat_not_mem_cliffordGroup`.
- `PaperLib.QuantumInformation.pauliStabilizer_ketZero`,
  `PaperLib.QuantumInformation.natCard_pauliStabilizer_ketZero`,
  `PaperLib.QuantumInformation.isStabilizerState_ketZero`,
  `PaperLib.QuantumInformation.isStabilizerState_ketPlus`,
  `PaperLib.QuantumInformation.IsStabilizerState.natCard_pauliStabilizer`,
  `PaperLib.QuantumInformation.IsNormalizedState.isMulCommutative_pauliStabilizer`,
  `PaperLib.QuantumInformation.IsNormalizedState.natCard_pauliStabilizer_dvd`.

## References

- D. Gottesman, *The Heisenberg Representation of Quantum Computers*, in Group22: Proceedings of
  the XXII International Colloquium on Group Theoretical Methods in Physics, International Press,
  1999, 32--43 (`arXiv:quant-ph/9807006`).
- S. Aaronson and D. Gottesman, *Improved simulation of stabilizer circuits*, Physical Review A 70
  (2004), 052328, doi:10.1103/PhysRevA.70.052328.
- M. Beverland, E. Campbell, M. Howard, and V. Kliuchnikov, *Lower bounds on the non-Clifford
  resources for quantum computations*, Quantum Science and Technology 5 (2020), 035009,
  doi:10.1088/2058-9565/ab8963.
-/
public section
open scoped ComplexOrder Kronecker Matrix
namespace PaperLib
namespace QuantumInformation
section CliffordGroupAndStabilizerStates
/-- The $n$-qubit Clifford group $\mathcal{C}_n = N_{\mathrm{U}(2^n)}(\hat{\mathcal{P}}_n)$,
defined as the normalizer of `pauliGroup n` in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose] noncomputable def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n →
  Bool) ℂ) :=
  Subgroup.normalizer (pauliGroup n)
/-- Definitional expansion of `cliffordGroup`. -/
lemma cliffordGroup_def (n : ℕ) : cliffordGroup n = Subgroup.normalizer (pauliGroup n) := by rfl
private noncomputable instance fintype_pauliGroup (n : ℕ) : Fintype (pauliGroup n) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [natCard_pauliGroup]; positivity))
private noncomputable instance fintype_quotientPauliGroup (n : ℕ) :
    Fintype (quotientPauliGroup n) :=
  @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [natCard_quotientPauliGroup]; positivity))

private lemma conj_surj_of_fintype_subgroup {G : Type*} [Group G] (H : Subgroup G)
    [Finite H] (g : G) (h : ∀ x ∈ H, g * x * g⁻¹ ∈ H) {y : G} (hy : g * y * g⁻¹ ∈ H) : y ∈ H := by
  let _ : Fintype H := Fintype.ofFinite H
  let f : H → H := fun x ↦ ⟨g * x.val * g⁻¹, h x.val x.property⟩
  have hinj : Function.Injective f := fun x₁ x₂ hx ↦ by
    have heq : g * x₁.val * g⁻¹ = g * x₂.val * g⁻¹ := congrArg Subtype.val hx
    rw [mul_assoc, mul_assoc] at heq; exact Subtype.ext (mul_right_cancel (mul_left_cancel heq))
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2
    ⟨g * y * g⁻¹, hy⟩
  have heq : g * x.val * g⁻¹ = g * y * g⁻¹ := congrArg Subtype.val hx
  rw [mul_assoc, mul_assoc] at heq; exact (mul_right_cancel (mul_left_cancel heq)) ▸ x.property

/-- A unitary $U \in \mathrm{U}(2^n)$ lies in `cliffordGroup n` if and only if conjugation by $U$
maps `pauliGroup n` into `pauliGroup n`. -/
theorem mem_cliffordGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGroup n ↔ ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ pauliGroup n := by
  rw [cliffordGroup_def, Subgroup.mem_normalizer_iff]
  exact ⟨fun h P hP ↦ (h P).mp hP, fun h P ↦ ⟨h P, conj_surj_of_fintype_subgroup _ U h⟩⟩

/-- Conjugating a Pauli element by a Clifford unitary yields a Pauli element. -/
lemma conj_mem_pauliGroup_of_mem_cliffordGroup {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : U ∈ cliffordGroup n)
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hP : P ∈ pauliGroup n) :
    U * P * U⁻¹ ∈ pauliGroup n := (mem_cliffordGroup_iff U).mp hU P hP

/-- An $n$-qubit state vector $\psi \in \mathrm{QubitSpace}(n)$ is a *stabilizer state* if it
lies in the Clifford orbit of the computational zero state $|0\rangle^{\otimes n}$. -/
@[expose]
def IsStabilizerState {n : ℕ} (ψ : QubitSpace n) : Prop :=
  ∃ C ∈ cliffordGroup n, ψ = matAction C.val (ketZero n)

/-- Definitional expansion of `IsStabilizerState`. -/
lemma isStabilizerState_def {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔ ∃ C ∈ cliffordGroup n, ψ = matAction C.val (ketZero n) := by rfl

/-- Characterization of stabilizer states as the Clifford orbit of `ketZero n`. -/
@[grind =]
lemma isStabilizerState_iff {n : ℕ} (ψ : QubitSpace n) :
    IsStabilizerState ψ ↔ ∃ C ∈ cliffordGroup n, ψ = matAction C.val (ketZero n) := by rfl

/-- Clifford unitaries map stabilizer states to stabilizer states. -/
theorem IsStabilizerState.matAction_mem_cliffordGroup {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    {ψ : QubitSpace n} (hψ : IsStabilizerState ψ) : IsStabilizerState (matAction C.val ψ) := by
  obtain ⟨D, hD, rfl⟩ := hψ; refine ⟨C * D, (cliffordGroup n).mul_mem hC hD, ?_⟩
  change matAction C.val (matAction D.val (ketZero n)) = matAction (C.val * D.val) (ketZero n)
  rw [matAction_mul, LinearMap.comp_apply]

/-- The Pauli stabilizer subgroup $\mathrm{Stab}(\psi) = \{P \in \hat{\mathcal{P}}_n :
P\psi = \psi\}$ of an $n$-qubit state vector $\psi \in \mathrm{QubitSpace}(n)$. -/
@[expose] noncomputable def pauliStabilizer {n : ℕ} (ψ : QubitSpace n)
  : Subgroup (pauliGroup n) where
  carrier := {P : pauliGroup n | matAction P.val.val ψ = ψ}
  one_mem' := by simp
  mul_mem' {P Q} hP hQ := by
    change matAction (P.val.val * Q.val.val) ψ = ψ; rw [matAction_mul, LinearMap.comp_apply, hQ, hP]
  inv_mem' {P} hP := by
    have hinv : (P⁻¹).val.val * P.val.val = 1 :=
      congrArg (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ ↦ U.val) (inv_mul_cancel P.val)
    calc matAction (P⁻¹).val.val ψ = matAction (P⁻¹).val.val (matAction P.val.val ψ) := by rw [hP]
      _ = matAction ((P⁻¹).val.val * P.val.val) ψ := by rw [← LinearMap.comp_apply, ← matAction_mul]
      _ = ψ := by rw [hinv, matAction_one, LinearMap.id_apply]

/-- Membership characterization for `pauliStabilizer ψ`. -/
@[simp, grind =]
lemma mem_pauliStabilizer_iff {n : ℕ} (ψ : QubitSpace n) (P : pauliGroup n) :
    P ∈ pauliStabilizer ψ ↔ matAction P.val.val ψ = ψ := by rfl

end CliffordGroupAndStabilizerStates
section NormalizerEquivalences

/-- $U \in \mathcal{C}_n$ if and only if conjugation by $U$ maps $\hat{\mathcal{P}}_n$ onto
$\hat{\mathcal{P}}_n$. -/
theorem mem_cliffordGroup_iff_conj_set_eq {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGroup n ↔
      (fun P ↦ U * P * U⁻¹) '' (pauliGroup n : Set _) = (pauliGroup n : Set _) := by
  rw [mem_cliffordGroup_iff]; refine ⟨fun h ↦ ?_, fun heq P hP ↦ ?_⟩
  · ext Q; simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ h P hP, fun hQ ↦ ⟨U⁻¹ * Q * U, ?_, by group⟩⟩
    apply conj_surj_of_fintype_subgroup (pauliGroup n) U h
    have heq : U * (U⁻¹ * Q * U) * U⁻¹ = Q := by group
    rwa [heq]
  · change U * P * U⁻¹ ∈ (pauliGroup n : Set _); rw [← heq]; exact ⟨P, hP, rfl⟩

private lemma fourth_root_of_one_mem_pauliPhaseSet {ζ : ℂ} (hζ : ζ ^ 4 = 1) :
    ζ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  have hfac : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
    calc (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I)
        = (ζ ^ 2 - 1) * (ζ ^ 2 - Complex.I ^ 2) := by ring
      _ = ζ ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := sub_eq_zero.mpr hζ
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hfac ⊢; tauto

private lemma pauliGroup_elem_pow_four {n : ℕ} {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) : P ^ 4 = 1 := by
  obtain ⟨c, u, hc, hPu⟩ := hP
  have hc4 : c ^ 4 = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [pow_succ, Complex.I_mul_I]
  ext x y; change (P.val ^ 4) x y = (1 : Matrix _ _ ℂ) x y
  rw [hPu, smul_pow, hc4, one_smul, pow_succ, pow_succ, pow_succ, pow_one,
    pauliStringMat_mul_self, one_mul, pauliStringMat_mul_self]

/-- $U \in \mathcal{C}_n$ if and only if its projective image $\pi(U) \in \mathrm{PU}(2^n)$
conjugates $\mathcal{P}_n$ into $\mathcal{P}_n$. -/
theorem mem_cliffordGroup_iff_projective_conj_mem {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGroup n ↔
      ∀ q ∈ quotientPauliGroup n,
        projectiveUnitaryMk n U * q * (projectiveUnitaryMk n U)⁻¹ ∈ quotientPauliGroup n := by
  rw [mem_cliffordGroup_iff]; constructor
  · intro h q hq; rw [quotientPauliGroup_def, Subgroup.mem_map] at hq ⊢
    obtain ⟨P, hP, rfl⟩ := hq; exact ⟨U * P * U⁻¹, h P hP, by simp [map_mul, map_inv]⟩
  · intro h P hP
    have hq : projectiveUnitaryMk n (U * P * U⁻¹) ∈ quotientPauliGroup n := by
      rw [map_mul, map_mul, map_inv]
      exact h (projectiveUnitaryMk n P) (Subgroup.mem_map_of_mem _ hP)
    obtain ⟨u, hu⟩ := (quotientPauliEquiv n).surjective ⟨projectiveUnitaryMk n (U * P * U⁻¹), hq⟩
    have hmk : projectiveUnitaryMk n (pauliStringUnitary u) =
        projectiveUnitaryMk n (U * P * U⁻¹) := congrArg Subtype.val hu
    rw [projectiveUnitaryMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq] at hmk
    obtain ⟨ζ, _, hζ_eq⟩ := (mem_center_unitaryGroup_iff_norm _).mp hmk
    have hinv : ((pauliStringUnitary u)⁻¹).val = pauliStringMat u := by
      change star (pauliStringUnitary u).val = pauliStringMat u
      rw [Matrix.star_eq_conjTranspose, coe_pauliStringUnitary, pauliStringMat_conjTranspose]
    have hmul : pauliStringMat u * (U * P * U⁻¹).val = ζ • 1 := by
      calc pauliStringMat u * (U * P * U⁻¹).val
          = ((pauliStringUnitary u)⁻¹ * (U * P * U⁻¹)).val := by rw [← hinv]; rfl
        _ = ζ • 1 := hζ_eq
    have hconj : (U * P * U⁻¹).val = ζ • pauliStringMat u := by
      calc (U * P * U⁻¹).val = pauliStringMat u * (pauliStringMat u * (U * P * U⁻¹).val) := by
            rw [← mul_assoc, pauliStringMat_mul_self, one_mul]
        _ = ζ • pauliStringMat u := by rw [hmul, Matrix.mul_smul, Matrix.mul_one]
    have hpow1 : ((U * P * U⁻¹) ^ 4).val = 1 := by
      rw [conj_pow, pauliGroup_elem_pow_four hP, mul_one, mul_inv_cancel]; rfl
    have hM4 : pauliStringMat u ^ 4 = 1 := by
      rw [pow_succ, pow_succ, pow_succ, pow_one, pauliStringMat_mul_self, one_mul,
        pauliStringMat_mul_self]
    have hpow2 : ((U * P * U⁻¹) ^ 4).val =
        ζ ^ 4 • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      change ((U * P * U⁻¹).val) ^ 4 = _; rw [hconj, smul_pow, hM4]
    have hζ4 : ζ ^ 4 = 1 := by
      have h00 := congrFun₂ (hpow2.symm.trans hpow1) (fun _ ↦ false) (fun _ ↦ false)
      simpa [Matrix.one_apply] using h00
    exact ⟨ζ, u, fourth_root_of_one_mem_pauliPhaseSet hζ4, hconj⟩

/-- $U \in \mathcal{C}_n$ if and only if its projective image $\pi(U)$ belongs to the normalizer
of $\mathcal{P}_n$ in $\mathrm{PU}(2^n)$. -/
theorem mem_cliffordGroup_iff_projective_normalizer {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGroup n ↔
      projectiveUnitaryMk n U ∈ Subgroup.normalizer (quotientPauliGroup n) := by
  rw [mem_cliffordGroup_iff_projective_conj_mem, Subgroup.mem_normalizer_iff]
  exact ⟨fun h q ↦ ⟨h q, conj_surj_of_fintype_subgroup (quotientPauliGroup n) _ h⟩,
    fun h q hq ↦ (h q).mp hq⟩

end NormalizerEquivalences

section CliffordClosureAndGenerators

/-- The $n$-qubit Pauli group $\hat{\mathcal{P}}_n$ is a subgroup of the Clifford group
$\mathcal{C}_n$. -/
theorem pauliGroup_le_cliffordGroup (n : ℕ) : pauliGroup n ≤ cliffordGroup n :=
  Subgroup.le_normalizer

/-- Every Pauli string unitary belongs to `cliffordGroup n`. -/
theorem pauliStringUnitary_mem_cliffordGroup {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringUnitary u ∈ cliffordGroup n :=
  pauliGroup_le_cliffordGroup n (pauliStringUnitary_mem_pauliGroup u)

private lemma mul_mem_pauliPhaseSet_local {c₁ c₂ : ℂ}
    (hc₁ : c₁ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
    (hc₂ : c₂ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    c₁ * c₂ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂ ⊢
  rcases hc₁ with rfl | rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl | rfl <;> simp

private noncomputable def pauliPhaseScalarUnitary {n : ℕ} {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp⟩

private lemma pauliPhaseScalarUnitary_mem_pauliGroup {n : ℕ} {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    pauliPhaseScalarUnitary (n := n) hc ∈ pauliGroup n :=
  ⟨c, 0, hc, by simp [pauliPhaseScalarUnitary]⟩

/-- Tensor product of two Clifford unitaries belongs to `cliffordGroup (n + m)`. -/
theorem tensorMat_mem_cliffordGroup {n m : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} {V : Matrix.unitaryGroup (Fin m → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) (hV : V ∈ cliffordGroup m) :
    (⟨tensorMat U.val V.val, tensorMat_mem_unitaryGroup U.property V.property⟩ :
      Matrix.unitaryGroup (Fin (n + m) → Bool) ℂ) ∈ cliffordGroup (n + m) := by
  rw [mem_cliffordGroup_iff]; rintro P ⟨c, w, hc, hP⟩
  let u : Fin n → Fin 4 := fun i ↦ w (Fin.castAdd m i)
  let v : Fin m → Fin 4 := fun j ↦ w (Fin.natAdd n j)
  have hw : w = Fin.append u v := by
    ext k; exact Fin.addCases (fun i ↦ by simp [u]) (fun j ↦ by simp [v]) k
  obtain ⟨c₁, u', hc₁, hU'⟩ :=
    conj_mem_pauliGroup_of_mem_cliffordGroup hU (pauliStringUnitary_mem_pauliGroup u)
  obtain ⟨c₂, v', hc₂, hV'⟩ :=
    conj_mem_pauliGroup_of_mem_cliffordGroup hV (pauliStringUnitary_mem_pauliGroup v)
  refine ⟨c * c₁ * c₂, Fin.append u' v',
    mul_mem_pauliPhaseSet_local (mul_mem_pauliPhaseSet_local hc hc₁) hc₂, ?_⟩
  let W : Matrix.unitaryGroup (Fin (n + m) → Bool) ℂ :=
    ⟨tensorMat U.val V.val, tensorMat_mem_unitaryGroup U.property V.property⟩
  have hWinv : (W⁻¹).val = tensorMat (U⁻¹).val (V⁻¹).val := by
    have h1 : (W⁻¹).val = W.valᴴ := by change star W.val = W.valᴴ; rw [Matrix.star_eq_conjTranspose]
    have h2 : (U⁻¹).val = U.valᴴ := by change star U.val = U.valᴴ; rw [Matrix.star_eq_conjTranspose]
    have h3 : (V⁻¹).val = V.valᴴ := by change star V.val = V.valᴴ; rw [Matrix.star_eq_conjTranspose]
    rw [h1, h2, h3, tensorMat_conjTranspose]
  change W.val * P.val * (W⁻¹).val = (c * c₁ * c₂) • pauliStringMat (Fin.append u' v')
  rw [hP, hw, pauliStringMat_append, hWinv, Matrix.mul_smul, Matrix.smul_mul, tensorMat_mul,
    tensorMat_mul]
  change c • tensorMat (U * pauliStringUnitary u * U⁻¹).val (V * pauliStringUnitary v * V⁻¹).val = _
  rw [hU', hV', pauliStringMat_append]
  ext x y; simp only [Matrix.smul_apply, tensorMat_apply, smul_eq_mul]; ring

/-- Canonical equivalence `(Fin 1 → Bool) ≃ Bool` evaluating at `0`. -/
@[expose]
def finOneBoolEquiv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool

/-- Reindex a single-qubit unitary `C : Matrix.unitaryGroup Bool ℂ` to
`Matrix.unitaryGroup (Fin 1 → Bool) ℂ` via `finOneBoolEquiv`. -/
@[expose]
def boolUnitaryToFinOne (C : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨C.val.submatrix finOneBoolEquiv finOneBoolEquiv,
    Matrix.submatrix_equiv_mem_unitary.mpr C.property⟩

private lemma boolUnitaryToFinOne_mem_cliffordGroup_iff (C : Matrix.unitaryGroup Bool ℂ) :
    boolUnitaryToFinOne C ∈ cliffordGroup 1 ↔
      ∀ a : Fin 4, ∃ (c : ℂ) (b : Fin 4),
        c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧
          C.val * pauliSingleMat a * C.valᴴ = c • pauliSingleMat b := by
  have hinv : ((boolUnitaryToFinOne C)⁻¹).val =
    C.valᴴ.submatrix finOneBoolEquiv finOneBoolEquiv := by
    change star (boolUnitaryToFinOne C).val = _; rw [Matrix.star_eq_conjTranspose]; rfl
  rw [mem_cliffordGroup_iff]; constructor
  · intro h a; obtain ⟨c, u, hc, hconj⟩ := h (pauliStringUnitary fun _ : Fin 1 ↦ a)
      (pauliStringUnitary_mem_pauliGroup _)
    refine ⟨c, u 0, hc, ?_⟩; ext x y
    have hxy := congrFun₂ hconj (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y)
    change ((boolUnitaryToFinOne C).val * pauliStringMat (fun _ : Fin 1 ↦ a) *
        ((boolUnitaryToFinOne C)⁻¹).val) (fun _ ↦ x) (fun _ ↦ y) =
      (c • pauliStringMat u) (fun _ ↦ x) (fun _ ↦ y) at hxy
    rw [hinv] at hxy
    simp only [boolUnitaryToFinOne, finOneBoolEquiv, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.funUnique_apply, pauliStringMat_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Matrix.smul_apply, smul_eq_mul] at hxy
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm] at hxy
    simp_rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm] at hxy; exact hxy
  · intro h; rintro P ⟨c₀, u, hc₀, hP⟩; obtain ⟨c₁, b, hc₁, hconj⟩ := h (u 0)
    refine ⟨c₀ * c₁, fun _ ↦ b, mul_mem_pauliPhaseSet_local hc₀ hc₁, ?_⟩
    change (boolUnitaryToFinOne C).val * P.val * ((boolUnitaryToFinOne C)⁻¹).val =
      (c₀ * c₁) • pauliStringMat fun _ : Fin 1 ↦ b
    rw [hP, hinv, Matrix.mul_smul, Matrix.smul_mul]; ext x y
    have h00 := congrArg (c₀ * ·) (congrFun₂ hconj (x 0) (y 0))
    simp only [boolUnitaryToFinOne, finOneBoolEquiv, Matrix.mul_apply, Matrix.submatrix_apply,
      Equiv.funUnique_apply, pauliStringMat_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Matrix.smul_apply, smul_eq_mul, mul_assoc] at h00 ⊢
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
    change c₀ * ∑ j : Bool, C.val (x 0) j *
      ∑ j₁ : Fin 1 → Bool, pauliSingleMat (u 0) j (j₁ 0) * C.valᴴ (j₁ 0) (y 0) = _
    have hinner : ∀ j : Bool,
        (∑ j₁ : Fin 1 → Bool, pauliSingleMat (u 0) j (j₁ 0) * C.valᴴ (j₁ 0) (y 0)) =
          ∑ j₁ : Bool, pauliSingleMat (u 0) j j₁ * C.valᴴ j₁ (y 0) :=
      fun j ↦ Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool)
        (fun j₁ : Bool ↦ pauliSingleMat (u 0) j j₁ * C.valᴴ j₁ (y 0))
    simp only [hinner, Finset.mul_sum]; rw [Finset.sum_comm]; rw [← mul_assoc] at h00
    simp only [← Finset.mul_sum]; simp only [← Finset.sum_mul, ← mul_assoc]; exact h00

private lemma sum_qubitEmbedMat_mul_local {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ)
    (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (qubitEmbedMat j A * N) x y = ∑ b : Bool, A (x j) b * N (Function.update x j b) y := by
  let g : Bool → Fin n → Bool := fun b ↦ Function.update x j b
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
  · rw [Finset.sum_image (fun _ _ _ _ hb ↦ by simpa [g] using congrFun hb j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [qubitEmbedMat_apply, eq_true fun k hk ↦ (Function.update_of_ne hk b x).symm,
      ↓reduceIte, g, Function.update_self]
  · intro z _ hz
    have hnot : ¬ ∀ k, k ≠ j → x k = z k := fun h ↦ hz (Finset.mem_image.mpr ⟨z j,
      Finset.mem_univ _, funext fun k ↦ if hk : k = j then by subst hk; simp [g]
        else by simp [g, hk, h k hk]⟩)
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, zero_mul]

private lemma sum_mul_qubitEmbedMat_local {n : ℕ} (j : Fin n) (B : Matrix Bool Bool ℂ)
    (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (N * qubitEmbedMat j B) x y = ∑ c : Bool, N x (Function.update y j c) * B c (y j) := by
  let g : Bool → Fin n → Bool := fun c ↦ Function.update y j c
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
  · rw [Finset.sum_image (fun _ _ _ _ hc ↦ by simpa [g] using congrFun hc j)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [qubitEmbedMat_apply, eq_true fun k hk ↦ Function.update_of_ne hk c y,
      ↓reduceIte, g, Function.update_self]
  · intro w _ hw
    have hnot : ¬ ∀ k, k ≠ j → w k = y k := fun h ↦ hw (Finset.mem_image.mpr ⟨w j,
      Finset.mem_univ _, funext fun k ↦ if hk : k = j then by subst hk; simp [g]
        else by simp [g, hk, h k hk]⟩)
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, mul_zero]

private lemma qubitEmbedMat_mul_pauliStringMat_mul_conjTranspose {n : ℕ} (i : Fin n)
    (A : Matrix Bool Bool ℂ) (u : Fin n → Fin 4) :
    qubitEmbedMat i A * pauliStringMat u * (qubitEmbedMat i A)ᴴ =
      piKronecker
        (Function.update (fun j ↦ pauliSingleMat (u j)) i (A * pauliSingleMat (u i) * Aᴴ)) := by
  ext x y; rw [← qubitEmbedMat_conjTranspose, sum_mul_qubitEmbedMat_local]
  simp_rw [sum_qubitEmbedMat_mul_local, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  have hterm : ∀ b c : Bool,
      A (x i) b * (pauliStringMat u (Function.update x i b) (Function.update y i c) * Aᴴ c (y i)) =
        (A (x i) b * pauliSingleMat (u i) b c * Aᴴ c (y i)) *
          ∏ j : {j : Fin n // j ≠ i}, pauliSingleMat (u j.val) (x j.val) (y j.val) := by
    intro b c; rw [pauliStringMat_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Function.update_self, Function.update_self]
    have hrest : (∏ j : {j : Fin n // j ≠ i},
        pauliSingleMat (u j.val) (Function.update x i b j.val) (Function.update y i c j.val)) =
        ∏ j : {j : Fin n // j ≠ i}, pauliSingleMat (u j.val) (x j.val) (y j.val) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [Function.update_of_ne j.property, Function.update_of_ne j.property]
    rw [hrest]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [piKronecker_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
  congr 1
  · simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.property]

/-- Single-qubit site embedding of a single-qubit Clifford gate belongs to `cliffordGroup n`. -/
theorem qubitEmbedMat_mem_cliffordGroup {n : ℕ} (i : Fin n)
    {C : Matrix.unitaryGroup Bool ℂ} (hC : boolUnitaryToFinOne C ∈ cliffordGroup 1) :
    (⟨qubitEmbedMat i C.val, qubitEmbedMat_mem_unitaryGroup i C.property⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]; rintro P ⟨c₀, u, hc₀, hP⟩
  obtain ⟨c₁, b, hc₁, hconj⟩ := (boolUnitaryToFinOne_mem_cliffordGroup_iff C).mp hC (u i)
  refine ⟨c₀ * c₁, Function.update u i b, mul_mem_pauliPhaseSet_local hc₀ hc₁, ?_⟩
  let W : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨qubitEmbedMat i C.val, qubitEmbedMat_mem_unitaryGroup i C.property⟩
  have hWinv : (W⁻¹).val = (qubitEmbedMat i C.val)ᴴ := by
    change star W.val = (qubitEmbedMat i C.val)ᴴ; rw [Matrix.star_eq_conjTranspose]
  change W.val * P.val * (W⁻¹).val = (c₀ * c₁) • pauliStringMat (Function.update u i b)
  rw [hP, hWinv, Matrix.mul_smul, Matrix.smul_mul,
    qubitEmbedMat_mul_pauliStringMat_mul_conjTranspose, hconj]
  ext x y
  simp only [Matrix.smul_apply, piKronecker_apply, pauliStringMat_apply, smul_eq_mul]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne _ i,
    Function.update_self, Function.update_self]
  have hrest : (∏ j : {j : Fin n // j ≠ i},
      Function.update (fun k ↦ pauliSingleMat (u k)) i (c₁ • pauliSingleMat b) j.val
        (x j.val) (y j.val)) =
      ∏ j : {j : Fin n // j ≠ i},
        pauliSingleMat (Function.update u i b j.val) (x j.val) (y j.val) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Function.update_of_ne j.property, Function.update_of_ne j.property]
  rw [hrest, Matrix.smul_apply, smul_eq_mul]; ring

private lemma bool_mat_mul_conjTranspose_apply (A B : Matrix Bool Bool ℂ) (x y : Bool) :
    (A * B * Aᴴ) x y =
      (A x true * B true true + A x false * B false true) * star (A y true) +
        (A x true * B true false + A x false * B false false) * star (A y false) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma hadamardBoolMat_conj_pauliSingleMat (a : Fin 4) :
    ∃ (c : ℂ) (b : Fin 4),
      c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧
        hadamardBoolMat * pauliSingleMat a * hadamardBoolMatᴴ = c • pauliSingleMat b := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hcheck : ∀ (k b : Fin 4) (c : ℂ),
      (∀ x y : Bool, (hadamardBoolMat * pauliSingleMat k * hadamardBoolMatᴴ) x y =
        (c • pauliSingleMat b) x y) →
      hadamardBoolMat * pauliSingleMat k * hadamardBoolMatᴴ = c • pauliSingleMat b :=
    fun _ _ _ h ↦ Matrix.ext h
  rcases a with ⟨_ | _ | _ | _ | _, ha⟩
  · exact ⟨1, 0, by simp, by
      rw [show (⟨0, ha⟩ : Fin 4) = 0 from rfl, pauliSingleMat_zero, Matrix.mul_one,
        hadamardBoolMat_conjTranspose, hadamardBoolMat_mul_self, one_smul]⟩
  · exact ⟨1, 3, by simp, hcheck 1 3 1 fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;>
        simp [hadamardBoolMat_apply, hstar] <;> ring_nf <;> rw [inv_sqrt2_sq] <;> ring⟩
  · exact ⟨-1, 2, by simp, hcheck 2 2 (-1) fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;>
        simp [hadamardBoolMat_apply, hstar] <;> ring_nf <;> rw [inv_sqrt2_sq] <;> ring⟩
  · exact ⟨1, 1, by simp, hcheck 3 1 1 fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;>
        simp [hadamardBoolMat_apply, hstar] <;> ring_nf <;> rw [inv_sqrt2_sq] <;> ring⟩
  · omega

/-- The single-qubit Hadamard gate belongs to `cliffordGroup 1`. -/
theorem hadamardBoolMat_mem_cliffordGroup_one :
    boolUnitaryToFinOne ⟨hadamardBoolMat, hadamardBoolMat_mem_unitaryGroup⟩ ∈ cliffordGroup 1 :=
  (boolUnitaryToFinOne_mem_cliffordGroup_iff _).mpr hadamardBoolMat_conj_pauliSingleMat

/-- Every single-qubit embedding $H^{(i)}$ belongs to `cliffordGroup n`. -/
theorem qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup (n : ℕ) (i : Fin n) :
    (⟨qubitEmbedMat i hadamardBoolMat,
      qubitEmbedMat_mem_unitaryGroup i hadamardBoolMat_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n :=
  qubitEmbedMat_mem_cliffordGroup (C := ⟨hadamardBoolMat, hadamardBoolMat_mem_unitaryGroup⟩) i
    hadamardBoolMat_mem_cliffordGroup_one

private lemma phaseSMat_conj_pauliSingleMat (a : Fin 4) :
    ∃ (c : ℂ) (b : Fin 4),
      c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧
        phaseSMat * pauliSingleMat a * phaseSMatᴴ = c • pauliSingleMat b := by
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  have hcheck : ∀ (k b : Fin 4) (c : ℂ),
      (∀ x y : Bool, (phaseSMat * pauliSingleMat k * phaseSMatᴴ) x y =
        (c • pauliSingleMat b) x y) →
      phaseSMat * pauliSingleMat k * phaseSMatᴴ = c • pauliSingleMat b := fun _ _ _ h ↦ Matrix.ext h
  rcases a with ⟨_ | _ | _ | _ | _, ha⟩
  · exact ⟨1, 0, by simp, hcheck 0 0 1 fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;> simp [phaseSMat_apply, hstarI]⟩
  · exact ⟨1, 2, by simp, hcheck 1 2 1 fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;> simp [phaseSMat_apply, hstarI]⟩
  · exact ⟨-1, 1, by simp, hcheck 2 1 (-1) fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;> simp [phaseSMat_apply, hstarI]⟩
  · exact ⟨1, 3, by simp, hcheck 3 3 1 fun x y ↦ by
      rw [bool_mat_mul_conjTranspose_apply]; cases x <;> cases y <;> simp [phaseSMat_apply, hstarI]⟩
  · omega

/-- The single-qubit phase gate $S$ belongs to `cliffordGroup 1`. -/
theorem phaseSMat_mem_cliffordGroup_one :
    boolUnitaryToFinOne ⟨phaseSMat, phaseSMat_mem_unitaryGroup⟩ ∈ cliffordGroup 1 :=
  (boolUnitaryToFinOne_mem_cliffordGroup_iff _).mpr phaseSMat_conj_pauliSingleMat

/-- Every single-qubit embedding $S^{(i)}$ belongs to `cliffordGroup n`. -/
theorem qubitEmbedMat_phaseSMat_mem_cliffordGroup (n : ℕ) (i : Fin n) :
    (⟨qubitEmbedMat i phaseSMat,
      qubitEmbedMat_mem_unitaryGroup i phaseSMat_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n :=
  qubitEmbedMat_mem_cliffordGroup (C := ⟨phaseSMat, phaseSMat_mem_unitaryGroup⟩) i
    phaseSMat_mem_cliffordGroup_one

private def cnotBitMapLocal {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  if y ctrl then bitFlip tgt y else y

private lemma cnotBitMapLocal_involutive {n : ℕ} {ctrl tgt : Fin n} (hct : ctrl ≠ tgt) :
    Function.Involutive (cnotBitMapLocal ctrl tgt) := by
  intro y
  by_cases hc : y ctrl
  · have hflip : bitFlip tgt y ctrl = true := by rw [bitFlip_ne y hct, hc]
    simp [cnotBitMapLocal, hc, hflip]
  · simp [cnotBitMapLocal, hc]

private lemma cnotBitMapLocal_ne {n : ℕ} {i j s : Fin n} (hsj : s ≠ j) (x : Fin n → Bool) :
    cnotBitMapLocal i j x s = x s := by
  by_cases hxi : x i <;> simp [cnotBitMapLocal, hxi, bitFlip_ne _ hsj]

private lemma cnotMat_apply_eq_cnotBitMapLocal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a b : Fin n → Bool) :
    cnotMat i j hij a b = if a = cnotBitMapLocal i j b then 1 else 0 := by
  simp only [cnotMat_apply, cnotBitMapLocal]; rfl

private lemma cnotMat_conj_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (cnotMat i j hij * M * (cnotMat i j hij)ᴴ) x y =
      M (cnotBitMapLocal i j x) (cnotBitMapLocal i j y) := by
  rw [cnotMat_conjTranspose]
  have h1 : (cnotMat i j hij * M) x (cnotBitMapLocal i j y) =
      M (cnotBitMapLocal i j x) (cnotBitMapLocal i j y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (cnotBitMapLocal i j x)]
    · rw [cnotMat_apply_eq_cnotBitMapLocal, ite_eq_left_iff.mpr fun h ↦
        absurd (cnotBitMapLocal_involutive hij x).symm h, one_mul]
    · intro z _ hz; rw [cnotMat_apply_eq_cnotBitMapLocal]
      have hne : x ≠ cnotBitMapLocal i j z := fun h ↦ hz <| by
        calc z = cnotBitMapLocal i j (cnotBitMapLocal i j z) :=
              (cnotBitMapLocal_involutive hij z).symm
          _ = cnotBitMapLocal i j x := congrArg (cnotBitMapLocal i j) h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotBitMapLocal i j y)]
  · rw [h1, cnotMat_apply_eq_cnotBitMapLocal, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  · intro w _ hw
    rw [cnotMat_apply_eq_cnotBitMapLocal, ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma cnotBitMapLocal_forall_ne_iff {n : ℕ} {i j r : Fin n} (hij : i ≠ j)
    (hri : r ≠ i) (hrj : r ≠ j) (x y : Fin n → Bool) :
    (∀ s, s ≠ r → cnotBitMapLocal i j x s = cnotBitMapLocal i j y s) ↔
      ∀ s, s ≠ r → x s = y s := by
  have hir : i ≠ r := Ne.symm hri
  refine ⟨fun h s hsr ↦ ?_, fun h s hsr ↦ ?_⟩
  · have hxi : x i = y i := by
      have hi := h i hir; rwa [cnotBitMapLocal_ne hij, cnotBitMapLocal_ne hij] at hi
    have hs := h s hsr
    by_cases hsj : s = j
    · subst hsj; by_cases hyi : y i <;> cases hxs : x s <;> cases hys : y s <;>
        simp [hxi, hyi, hxs, hys, cnotBitMapLocal] at hs ⊢
    · rwa [cnotBitMapLocal_ne hsj, cnotBitMapLocal_ne hsj] at hs
  · have hxi : x i = y i := h i hir
    by_cases hyi : y i <;> by_cases hsj : s = j <;>
      simp [hxi, hyi, hsj, cnotBitMapLocal, bitFlip_apply, h s hsr, h j (Ne.symm hrj)]

private lemma cnotMat_conj_single_mem {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) (a : Fin 4) :
    (⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) * pauliStringUnitary (Function.update 0 k a) *
      (⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ)⁻¹ ∈ pauliGroup n := by
  let C : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩
  change C * pauliStringUnitary (Function.update 0 k a) * C⁻¹ ∈ pauliGroup n
  have mkConj (u v : Fin n → Fin 4)
      (h : ∀ x y, pauliStringMat u (cnotBitMapLocal i j x) (cnotBitMapLocal i j y) =
        pauliStringMat v x y) : C * pauliStringUnitary u * C⁻¹ ∈ pauliGroup n :=
    ⟨1, v, by simp, Matrix.ext fun x y ↦ by
      change (cnotMat i j hij * pauliStringMat u * (cnotMat i j hij)ᴴ) x y =
        ((1 : ℂ) • pauliStringMat v) x y
      rw [cnotMat_conj_apply, one_smul]; exact h x y⟩
  have hX (r : Fin n) : C * pauliStringUnitary (Function.update 0 r 1) * C⁻¹ ∈ pauliGroup n := by
    by_cases hri : r = i
    · subst hri; refine mkConj _ (Function.update (Function.update 0 r 1) j 1) fun x y ↦ ?_
      rw [pauliStringMat_single, qubitEmbedMat_apply, pauliStringMat_apply,
        cnotBitMapLocal_ne hij, cnotBitMapLocal_ne hij]
      by_cases hxryr : x r = y r
      · have h0 : pauliSingleMat 1 (x r) (y r) = 0 := by rw [hxryr]; cases y r <;> simp
        rw [h0, ite_self]; symm
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Function.update_of_ne hij, h0])
      · have h1 : pauliSingleMat 1 (x r) (y r) = 1 := by
          cases hxr : x r <;> cases hyr : y r <;> simp [hxr, hyr] at hxryr ⊢
        rw [h1]
        by_cases hother : ∀ s, s ≠ r → cnotBitMapLocal r j x s = cnotBitMapLocal r j y s
        · simp only [eq_true hother, ↓reduceIte]; symm
          rw [Fintype.prod_eq_mul_prod_subtype_ne _ r, Function.update_of_ne hij,
            Function.update_self, h1, one_mul, Fintype.prod_eq_mul_prod_subtype_ne _ ⟨j, hij.symm⟩]
          have hxj_eq : x j = !y j := by
            have hj := hother j hij.symm
            cases hxr : x r <;> cases hyr : y r <;>
              simp [hxr, hyr, cnotBitMapLocal] at hxryr hj ⊢ <;>
              cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj ⊢
          have hj_term : pauliSingleMat 1 (x j) (y j) = 1 := by rw [hxj_eq]; cases y j <;> simp
          have hrest_one : (∏ s : {s : {s : Fin n // s ≠ r} // s ≠ ⟨j, hij.symm⟩},
              pauliSingleMat
                (Function.update (Function.update (0 : Fin n → Fin 4) r 1) j 1 s.val.val)
                (x s.val.val) (y s.val.val)) = 1 :=
            Finset.prod_eq_one fun s _ ↦ by
              have hsr : s.val.val ≠ r := s.val.property
              have hsj : s.val.val ≠ j := fun h ↦ s.property (Subtype.ext h)
              have hsxy : x s.val.val = y s.val.val := by
                have hs := hother s.val.val hsr
                rwa [cnotBitMapLocal_ne hsj, cnotBitMapLocal_ne hsj] at hs
              simp [Function.update_of_ne hsj, Function.update_of_ne hsr, hsxy]
          simp [Function.update_self, hj_term, hrest_one]
        · simp only [eq_false hother, ↓reduceIte]; symm; push Not at hother
          obtain ⟨s, hsr, hsne⟩ := hother; refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          by_cases hsj : s = j
          · subst hsj; simp only [Function.update_self]
            have hxj_ne : x s ≠ !y s := fun heq ↦ hsne <| by
              cases hxr : x r <;> cases hyr : y r <;>
                simp [hxr, hyr, heq, cnotBitMapLocal] at hxryr ⊢
            cases hxs : x s <;> cases hys : y s <;> simp [hxs, hys] at hxj_ne ⊢
          · have hsxy : x s ≠ y s := fun heq ↦ hsne <| by
              rw [cnotBitMapLocal_ne hsj, cnotBitMapLocal_ne hsj, heq]
            simp [Function.update_of_ne hsj, Function.update_of_ne hsr, hsxy]
    · by_cases hrj : r = j
      · subst hrj; refine mkConj _ (Function.update 0 r 1) fun x y ↦ ?_
        rw [pauliStringMat_single, qubitEmbedMat_apply, qubitEmbedMat_apply]
        have hiff : (∀ s, s ≠ r → cnotBitMapLocal i r x s = cnotBitMapLocal i r y s) ↔
            ∀ s, s ≠ r → x s = y s :=
          ⟨fun h s hsr ↦ by simpa [cnotBitMapLocal_ne hsr] using h s hsr,
           fun h s hsr ↦ by simp [cnotBitMapLocal_ne hsr, h s hsr]⟩
        by_cases hother : ∀ s, s ≠ r → x s = y s
        · have hxi : x i = y i := hother i hij
          simp only [eq_true (hiff.mpr hother), eq_true hother, ↓reduceIte]
          by_cases hyi : y i <;> simp [hxi, hyi, cnotBitMapLocal];
            cases x r <;> cases y r <;> simp
        · simp only [eq_false (mt hiff.mp hother), eq_false hother, ↓reduceIte]
      · refine mkConj _ (Function.update 0 r 1) fun x y ↦ ?_
        rw [pauliStringMat_single, qubitEmbedMat_apply, qubitEmbedMat_apply,
          cnotBitMapLocal_ne hrj, cnotBitMapLocal_ne hrj]
        have hiff := cnotBitMapLocal_forall_ne_iff hij hri hrj x y
        by_cases hother : ∀ s, s ≠ r → x s = y s
        · simp only [eq_true (hiff.mpr hother), eq_true hother, ↓reduceIte]
        · simp only [eq_false (mt hiff.mp hother), eq_false hother, ↓reduceIte]
  have hZ (r : Fin n) : C * pauliStringUnitary (Function.update 0 r 3) * C⁻¹ ∈ pauliGroup n := by
    by_cases hrj : r = j
    · subst hrj; refine mkConj _ (Function.update (Function.update 0 i 3) r 3) fun x y ↦ ?_
      rw [pauliStringMat_single, qubitEmbedMat_apply, pauliStringMat_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [ne_eq, implies_true, ↓reduceIte]; symm
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_of_ne hij,
          Function.update_self, Fintype.prod_eq_mul_prod_subtype_ne _ ⟨r, hij.symm⟩,
          Function.update_self]
        have hrest_one : (∏ s : {s : {s : Fin n // s ≠ i} // s ≠ ⟨r, hij.symm⟩},
            pauliSingleMat (Function.update (Function.update (0 : Fin n → Fin 4) i 3) r 3 s.val.val)
              (x s.val.val) (x s.val.val)) = 1 := Finset.prod_eq_one fun s _ ↦ by
          have hsr : s.val.val ≠ r := fun h ↦ s.property (Subtype.ext h)
          cases x s.val.val <;> simp [Function.update_of_ne hsr,
            Function.update_of_ne s.val.property]
        rw [hrest_one, mul_one]
        cases hxi : x i <;> cases hxr : x r <;> simp [hxi, hxr, cnotBitMapLocal]
      · have hrhs : (∏ s : Fin n,
            pauliSingleMat (Function.update (Function.update (0 : Fin n → Fin 4) i 3) r 3 s)
              (x s) (y s)) = 0 := by
          obtain ⟨s, _⟩ := Function.ne_iff.mp hxy; refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
          by_cases hsr : s = r
          · subst hsr; cases hxs : x s <;> cases hys : y s <;> simp_all
          · by_cases hsi : s = i <;> [subst hsi; skip] <;>
              cases hxs : x s <;> cases hys : y s <;> simp_all
        rw [hrhs]
        by_cases hother : ∀ s, s ≠ r → cnotBitMapLocal i r x s = cnotBitMapLocal i r y s
        · simp only [eq_true hother, ↓reduceIte]
          have hne_r : cnotBitMapLocal i r x r ≠ cnotBitMapLocal i r y r := fun heq ↦ hxy <|
            (cnotBitMapLocal_involutive hij).injective (funext fun s ↦
              if hsr : s = r then hsr ▸ heq else hother s hsr)
          cases hx' : cnotBitMapLocal i r x r <;> cases hy' : cnotBitMapLocal i r y r <;>
            simp [hx', hy'] at hne_r ⊢
        · simp only [eq_false hother, ↓reduceIte]
    · by_cases hri : r = i
      · subst hri; refine mkConj _ (Function.update 0 r 3) fun x y ↦ ?_
        rw [pauliStringMat_single, qubitEmbedMat_apply, qubitEmbedMat_apply,
          cnotBitMapLocal_ne hij, cnotBitMapLocal_ne hij]
        by_cases hxryr : x r = y r
        · have hiff : (∀ s, s ≠ r → cnotBitMapLocal r j x s = cnotBitMapLocal r j y s) ↔
              ∀ s, s ≠ r → x s = y s := ⟨fun h s hsr ↦ by
              have hs := h s hsr
              by_cases hsj : s = j
              · subst hsj; by_cases hyr : y r
                · cases hxs : x s <;> cases hys : y s <;>
                    simp [cnotBitMapLocal, hxryr, hyr, hxs, hys] at hs ⊢
                · simpa only [cnotBitMapLocal, hxryr, hyr, Bool.false_eq_true, ↓reduceIte] using hs
              · rwa [cnotBitMapLocal_ne hsj, cnotBitMapLocal_ne hsj] at hs,
            fun h s hsr ↦ by
              by_cases hsj : s = j
              · subst hsj; by_cases hyr : y r <;> simp [cnotBitMapLocal, hxryr, hyr, h s hsr]
              · rw [cnotBitMapLocal_ne hsj, cnotBitMapLocal_ne hsj]; exact h s hsr⟩
          by_cases hother : ∀ s, s ≠ r → x s = y s
          · simp only [eq_true (hiff.mpr hother), eq_true hother, ↓reduceIte]
          · simp only [eq_false (mt hiff.mp hother), eq_false hother, ↓reduceIte]
        · have h0 : pauliSingleMat 3 (x r) (y r) = 0 := by
            cases hxr : x r <;> cases hyr : y r <;> simp [hxr, hyr] at hxryr ⊢
          simp [h0]
      · refine mkConj _ (Function.update 0 r 3) fun x y ↦ ?_
        rw [pauliStringMat_single, qubitEmbedMat_apply, qubitEmbedMat_apply,
          cnotBitMapLocal_ne hrj, cnotBitMapLocal_ne hrj]
        have hiff := cnotBitMapLocal_forall_ne_iff hij hri hrj x y
        by_cases hother : ∀ s, s ≠ r → x s = y s
        · simp only [eq_true (hiff.mpr hother), eq_true hother, ↓reduceIte]
        · simp only [eq_false (mt hiff.mp hother), eq_false hother, ↓reduceIte]
  rcases a with ⟨_ | _ | _ | _ | _, ha⟩
  · rw [show (⟨0, ha⟩ : Fin 4) = 0 from rfl,
      show Function.update (0 : Fin n → Fin 4) k 0 = 0 from funext fun r ↦ by
        by_cases hr : r = k <;> simp [hr]]
    refine ⟨1, 0, by simp, ?_⟩
    change (cnotMat i j hij * pauliStringMat 0 * (cnotMat i j hij)ᴴ) = (1 : ℂ) • pauliStringMat 0
    rw [pauliStringMat_zero, Matrix.mul_one, cnotMat_conjTranspose, cnotMat_mul_self, one_smul]
  · rw [show (⟨1, ha⟩ : Fin 4) = 1 from rfl]; exact hX k
  · rw [show (⟨2, ha⟩ : Fin 4) = 2 from rfl]
    let Z_I := pauliPhaseScalarUnitary (n := n) (c := Complex.I) (by simp)
    have hY : pauliStringUnitary (Function.update (0 : Fin n → Fin 4) k 2) =
        Z_I * (pauliStringUnitary (Function.update (0 : Fin n → Fin 4) k 1) *
          pauliStringUnitary (Function.update (0 : Fin n → Fin 4) k 3)) := by
      ext x y; change pauliStringMat (Function.update (0 : Fin n → Fin 4) k 2) x y =
        ((Complex.I • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          (pauliStringMat (Function.update (0 : Fin n → Fin 4) k 1) *
            pauliStringMat (Function.update (0 : Fin n → Fin 4) k 3))) x y
      rw [pauliStringMat_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        show (fun r ↦ pauliXor (Function.update (0 : Fin n → Fin 4) k 1 r)
          (Function.update (0 : Fin n → Fin 4) k 3 r)) = Function.update (0 : Fin n → Fin 4) k 2
          from funext fun r ↦ by by_cases hr : r = k <;> simp [hr]]
      have hcoc : (∏ r, pauliCocycle (Function.update (0 : Fin n → Fin 4) k 1 r)
          (Function.update (0 : Fin n → Fin 4) k 3 r)) = -Complex.I := by
        rw [Finset.prod_eq_single k]; · simp
        · intro r _ hr; simp [Function.update_of_ne hr]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [hcoc]; simp
    have hcomm : C * Z_I * C⁻¹ = Z_I := by
      ext x y; change (cnotMat i j hij * (Complex.I • 1) * (cnotMat i j hij)ᴴ) x y =
        (Complex.I • (1 : Matrix _ _ ℂ)) x y
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cnotMat_conjTranspose, cnotMat_mul_self]
    have hconj_mul : ∀ A B : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        C * (A * B) * C⁻¹ = (C * A * C⁻¹) * (C * B * C⁻¹) := fun _ _ ↦ by group
    rw [hY, hconj_mul, hconj_mul, hcomm]
    exact (pauliGroup n).mul_mem (pauliPhaseScalarUnitary_mem_pauliGroup _)
      ((pauliGroup n).mul_mem (hX k) (hZ k))
  · rw [show (⟨3, ha⟩ : Fin 4) = 3 from rfl]; exact hZ k
  · omega

/-- Every controlled-NOT gate `cnotMat i j hij` belongs to `cliffordGroup n`. -/
theorem cnotMat_mem_cliffordGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  let C : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩
  have hconj_mul : ∀ A B : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      C * (A * B) * C⁻¹ = (C * A * C⁻¹) * (C * B * C⁻¹) := fun _ _ ↦ by group
  rw [mem_cliffordGroup_iff]; rintro P ⟨c, u, hc, hP⟩
  have hu_mem : ∀ s : Finset (Fin n),
      C * pauliStringUnitary (fun r ↦ if r ∈ s then u r else 0) * C⁻¹ ∈ pauliGroup n := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h1 : pauliStringUnitary (fun _ : Fin n ↦ (0 : Fin 4)) = 1 := by
        ext x y; change pauliStringMat 0 x y = (1 : Matrix _ _ ℂ) x y; rw [pauliStringMat_zero]
      change C * pauliStringUnitary (fun _ : Fin n ↦ (0 : Fin 4)) * C⁻¹ ∈ pauliGroup n
      rw [h1, mul_one, mul_inv_cancel]; exact (pauliGroup n).one_mem
    | @insert k s hk ih =>
      have hfac : pauliStringUnitary (fun r ↦ if r ∈ insert k s then u r else 0) =
          pauliStringUnitary (Function.update 0 k (u k)) *
            pauliStringUnitary (fun r ↦ if r ∈ s then u r else 0) := by
        ext x y; change pauliStringMat (fun r ↦ if r ∈ insert k s then u r else 0) x y =
          (pauliStringMat (Function.update 0 k (u k)) *
            pauliStringMat (fun r ↦ if r ∈ s then u r else 0)) x y
        rw [pauliStringMat_mul]
        have hxor : (fun r ↦ pauliXor (Function.update (0 : Fin n → Fin 4) k (u k) r)
            (if r ∈ s then u r else 0)) = fun r ↦ if r ∈ insert k s then u r else 0 := by
          ext r; by_cases hrk : r = k <;> simp [hrk, hk]
        have hcoc : (∏ r, pauliCocycle (Function.update (0 : Fin n → Fin 4) k (u k) r)
            (if r ∈ s then u r else 0)) = 1 := Finset.prod_eq_one fun r _ ↦ by
          by_cases hrk : r = k <;> simp [hrk, hk]
        rw [hxor, hcoc, one_smul]
      rw [hfac, hconj_mul]
      exact (pauliGroup n).mul_mem (cnotMat_conj_single_mem i j hij k (u k)) ih
  have huniv : pauliStringUnitary u =
      pauliStringUnitary (fun r ↦ if r ∈ Finset.univ then u r else 0) := by congr 1; ext r; simp
  let Z_c := pauliPhaseScalarUnitary (n := n) hc
  have hPu : P = Z_c * pauliStringUnitary u := by
    ext x y; change P.val x y = ((c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
      pauliStringMat u) x y; rw [hP, Matrix.smul_mul, Matrix.one_mul]
  have hZc_comm : C * Z_c * C⁻¹ = Z_c := by
    ext x y; change (cnotMat i j hij * (c • 1) * (cnotMat i j hij)ᴴ) x y =
      (c • (1 : Matrix _ _ ℂ)) x y
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cnotMat_conjTranspose, cnotMat_mul_self]
  rw [hPu, hconj_mul, hZc_comm, huniv]
  exact (pauliGroup n).mul_mem (pauliPhaseScalarUnitary_mem_pauliGroup hc) (hu_mem Finset.univ)

/-- Every controlled-$Z$ gate `czMat i j hij` belongs to `cliffordGroup n`. -/
theorem czMat_mem_cliffordGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (⟨czMat i j hij, czMat_mem_unitaryGroup i j hij⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  let H_j : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨qubitEmbedMat j hadamardBoolMat,
      qubitEmbedMat_mem_unitaryGroup j hadamardBoolMat_mem_unitaryGroup⟩
  have heq : (⟨czMat i j hij, czMat_mem_unitaryGroup i j hij⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) =
      H_j * ⟨cnotMat i j hij, cnotMat_mem_unitaryGroup i j hij⟩ * H_j := by
    ext x y; exact (congrFun₂ (hadamardBoolMat_mul_cnotMat_mul_hadamardBoolMat i j hij) x y).symm
  rw [heq]; exact (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem
    (qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup n j) (cnotMat_mem_cliffordGroup i j hij))
    (qubitEmbedMat_hadamardBoolMat_mem_cliffordGroup n j)

/-- Qubit-permutation matrix $U_\tau$ associated with $\tau \in \mathfrak{S}_n$, defined entrywise
by $(U_\tau)_{x, y} = \delta_{x \circ \tau, y}$ so that
$U_\tau |x\rangle = |x \circ \tau^{-1}\rangle$. -/
def qubitPermMat {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x ∘ τ = y then 1 else 0

/-- Definitional expansion of `qubitPermMat`. -/
lemma qubitPermMat_def {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    qubitPermMat τ = Matrix.of fun x y ↦ if x ∘ τ = y then 1 else 0 := by rfl

/-- Entrywise evaluation of `qubitPermMat τ`. -/
@[simp, grind =]
lemma qubitPermMat_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (x y : Fin n → Bool) :
    qubitPermMat τ x y = if x ∘ τ = y then 1 else 0 := by rfl

/-- Conjugate transpose of `qubitPermMat τ` equals `qubitPermMat τ⁻¹`. -/
@[simp]
lemma qubitPermMat_conjTranspose {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (qubitPermMat τ)ᴴ = qubitPermMat τ⁻¹ := by
  ext x y; rw [Matrix.conjTranspose_apply, qubitPermMat_apply, qubitPermMat_apply]
  have hiff : y ∘ τ = x ↔ x ∘ (τ⁻¹ : Equiv.Perm (Fin n)) = y :=
    ⟨fun h ↦ by subst h; ext i; simp, fun h ↦ by subst h; ext i; simp⟩
  by_cases h : y ∘ τ = x <;>
    [have h' := hiff.mp h; have h' : ¬ x ∘ (τ⁻¹ : Equiv.Perm (Fin n)) = y := mt hiff.mpr h] <;>
    split_ifs <;> simp_all

/-- Left multiplication by `qubitPermMat τ` precomposes row indices by `τ`. -/
lemma qubitPermMat_mul_apply {n : ℕ} (τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (qubitPermMat τ * M) x y = M (x ∘ τ) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ τ)]; · simp [qubitPermMat_apply]
  · intro z _ hz; rw [qubitPermMat_apply]; simp [Ne.symm hz]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right multiplication by `qubitPermMat τ⁻¹` precomposes column indices by `τ`. -/
lemma mul_qubitPermMat_inv_apply {n : ℕ} (τ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (M * qubitPermMat τ⁻¹) x y = M x (y ∘ τ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ τ)]
  · have heq : (y ∘ τ) ∘ (τ⁻¹ : Equiv.Perm (Fin n)) = y := by ext i; simp
    rw [qubitPermMat_apply]; split_ifs; simp_all
  · intro z _ hz; have h0 : qubitPermMat τ⁻¹ z y = 0 := by
      rw [qubitPermMat_apply]; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hz
      calc z = (z ∘ (τ⁻¹ : Equiv.Perm (Fin n))) ∘ τ := by ext i; simp
        _ = y ∘ τ := congrArg (fun f ↦ f ∘ τ) h
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every qubit-permutation matrix `qubitPermMat τ` belongs to
`Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem qubitPermMat_mem_unitaryGroup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    qubitPermMat τ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitPermMat_conjTranspose]
  ext x y; rw [qubitPermMat_mul_apply, qubitPermMat_apply, Matrix.one_apply]
  have hiff : (x ∘ τ) ∘ (τ⁻¹ : Equiv.Perm (Fin n)) = y ↔ x = y :=
    ⟨fun h ↦ by ext i; simpa using congrFun h i, fun h ↦ by subst h; ext i; simp⟩
  by_cases h : x = y
  · have h' := hiff.mpr h; split_ifs; simp_all
  · have h' : ¬ (x ∘ τ) ∘ (τ⁻¹ : Equiv.Perm (Fin n)) = y := mt hiff.mp h; split_ifs; simp_all

/-- Conjugating a Pauli string `pauliStringMat u` by `qubitPermMat τ` permutes the string
indices to `u ∘ τ⁻¹`. -/
theorem qubitPermMat_mul_pauliStringMat_mul_conjTranspose {n : ℕ} (τ : Equiv.Perm (Fin n))
    (u : Fin n → Fin 4) :
    qubitPermMat τ * pauliStringMat u * (qubitPermMat τ)ᴴ =
      pauliStringMat (u ∘ (τ⁻¹ : Equiv.Perm (Fin n))) := by
  ext x y; rw [qubitPermMat_conjTranspose, mul_qubitPermMat_inv_apply, qubitPermMat_mul_apply,
    pauliStringMat_apply, pauliStringMat_apply]
  refine (Equiv.prod_comp (τ⁻¹ : Equiv.Perm (Fin n))
    (fun j ↦ pauliSingleMat (u j) (x (τ j)) (y (τ j)))).symm.trans ?_
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Every qubit-permutation unitary `qubitPermMat τ` belongs to `cliffordGroup n`. -/
theorem qubitPermMat_mem_cliffordGroup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (⟨qubitPermMat τ, qubitPermMat_mem_unitaryGroup τ⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]; rintro P ⟨c, u, hc, hP⟩
  refine ⟨c, u ∘ (τ⁻¹ : Equiv.Perm (Fin n)), hc, ?_⟩
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨qubitPermMat τ, qubitPermMat_mem_unitaryGroup τ⟩
  have hinv : (U⁻¹).val = (qubitPermMat τ)ᴴ := by
    change star U.val = (qubitPermMat τ)ᴴ; rw [Matrix.star_eq_conjTranspose]
  change U.val * P.val * (U⁻¹).val = c • pauliStringMat (u ∘ (τ⁻¹ : Equiv.Perm (Fin n)))
  rw [hP, hinv, Matrix.mul_smul, Matrix.smul_mul, qubitPermMat_mul_pauliStringMat_mul_conjTranspose]

/-- Pauli-axis phase gate $S_P = \frac{1+i}{2} I_{2^n} + \frac{1-i}{2} P$ associated with a
matrix $P$. -/
noncomputable def pauliAxisPhaseMat {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 + Complex.I) / 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
    ((1 - Complex.I) / 2) • P

/-- Definitional expansion of `pauliAxisPhaseMat`. -/
lemma pauliAxisPhaseMat_def {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliAxisPhaseMat P =
      ((1 + Complex.I) / 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        ((1 - Complex.I) / 2) • P := by rfl

private lemma mem_pauliGroup_isHermitian_exists_sign {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) (hH : P.val.IsHermitian) :
    ∃ (s : ℤ) (u : Fin n → Fin 4), (s = 1 ∨ s = -1) ∧ P.val = (s : ℂ) • pauliStringMat u := by
  obtain ⟨c, u, hc, hPu⟩ := hP
  have hstar : star c = c := by
    have h1 : (P.val)ᴴ = star c • pauliStringMat u := by
      rw [hPu, Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]
    have h2 : (star c - c) • pauliStringMat u = 0 := by
      rw [sub_smul, ← h1, hH.eq, ← hPu, sub_self]
    have hnz : pauliStringMat u ≠ 0 := fun hz ↦ by
      have h00 := congrFun₂ (pauliStringMat_mul_self u) (fun _ ↦ false) (fun _ ↦ false)
      rw [hz, Matrix.zero_mul] at h00; simp at h00
    rw [smul_eq_zero] at h2; exact sub_eq_zero.mp (h2.resolve_right hnz)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, u, Or.inl rfl, by simpa using hPu⟩
  · exact ⟨-1, u, Or.inr rfl, by simpa using hPu⟩
  · simp only [Complex.star_def, Complex.conj_I] at hstar
    exact absurd (by linear_combination -hstar : (2 : ℂ) * Complex.I = 0)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · simp only [Complex.star_def, star_neg, Complex.conj_I, neg_neg] at hstar
    exact absurd (by linear_combination hstar : (2 : ℂ) * Complex.I = 0)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)

private lemma pauli_isHermitian_mul_self {n : ℕ} {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) (hH : P.val.IsHermitian) : P.val * P.val = 1 := by
  obtain ⟨s, u, hs, hPu⟩ := mem_pauliGroup_isHermitian_exists_sign hP hH
  rw [hPu, smul_mul_smul_comm, pauliStringMat_mul_self]; rcases hs with rfl | rfl <;> simp

private lemma pauli_linear_comb_mul {n : ℕ}
    {P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hP2 : P * P = 1) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + b • P) *
      (c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + d • P) =
      (a * c + b * d) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (a * d + b * c) • P := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP2]; module

private lemma pauliAxisPhase_star_coeffs :
    star ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 ∧
      star ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 :=
  ⟨by simp [Complex.conj_I, sub_eq_add_neg], by simp [Complex.conj_I]⟩

private lemma pauliAxisPhase_coeff_id :
    (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) + (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 ∧
      (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) +
        (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = 0 :=
  ⟨by ring_nf; rw [Complex.I_sq]; norm_num, by ring_nf; rw [Complex.I_sq]; norm_num⟩

/-- For any Hermitian Pauli element $P \in \hat{\mathcal{P}}_n$, the Pauli-axis phase gate
$S_P$ belongs to $\mathrm{U}(2^n)$. -/
theorem pauliAxisPhaseMat_mem_unitaryGroup {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) (hH : P.val.IsHermitian) :
    pauliAxisPhaseMat P.val ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliAxisPhaseMat_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hH.eq, pauliAxisPhase_star_coeffs.1, pauliAxisPhase_star_coeffs.2,
    pauli_linear_comb_mul (pauli_isHermitian_mul_self hP hH), pauliAxisPhase_coeff_id.1,
    pauliAxisPhase_coeff_id.2, one_smul, zero_smul, add_zero]

/-- For any Hermitian Pauli element $P \in \hat{\mathcal{P}}_n$, $S_P^2 = P$. -/
theorem pauliAxisPhaseMat_mul_self {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) (hH : P.val.IsHermitian) :
    pauliAxisPhaseMat P.val * pauliAxisPhaseMat P.val = P.val := by
  rw [pauliAxisPhaseMat_def, pauli_linear_comb_mul (pauli_isHermitian_mul_self hP hH),
    pauliAxisPhase_coeff_id.2, pauliAxisPhase_coeff_id.1, zero_smul, one_smul, zero_add]

/-- For any Hermitian Pauli element $P \in \hat{\mathcal{P}}_n$, the Pauli-axis phase gate
$S_P$ belongs to `cliffordGroup n`. -/
theorem pauliAxisPhaseMat_mem_cliffordGroup {n : ℕ}
    {P : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hP : P ∈ pauliGroup n) (hH : P.val.IsHermitian) :
    (⟨pauliAxisPhaseMat P.val, pauliAxisPhaseMat_mem_unitaryGroup hP hH⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈ cliffordGroup n := by
  obtain ⟨s, u, _, hPu⟩ := mem_pauliGroup_isHermitian_exists_sign hP hH
  have hP2 : P.val * P.val = 1 := pauli_isHermitian_mul_self hP hH
  let SP : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨pauliAxisPhaseMat P.val, pauliAxisPhaseMat_mem_unitaryGroup hP hH⟩
  have hSP_inv : (SP⁻¹).val =
      ((1 - Complex.I) / 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        ((1 + Complex.I) / 2) • P.val := by
    have h1 : (SP⁻¹).val = SP.valᴴ := by
      change star SP.val = SP.valᴴ; rw [Matrix.star_eq_conjTranspose]
    rw [h1]; change (pauliAxisPhaseMat P.val)ᴴ = _
    rw [pauliAxisPhaseMat_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH.eq, pauliAxisPhase_star_coeffs.1,
      pauliAxisPhase_star_coeffs.2]
  rw [mem_cliffordGroup_iff]; intro Q hQ; have ⟨c, v, hc, hQv⟩ := hQ
  rcases pauliStringMat_mul_comm_or_anticomm u v with hcomm | hanticomm
  · have hPQ : P.val * Q.val = Q.val * P.val := by
      rw [hPu, hQv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
    have hconj : SP * Q * SP⁻¹ = Q := by
      ext x y; change (SP.val * Q.val * (SP⁻¹).val) x y = Q.val x y
      have hcommSP : SP.val * Q.val = Q.val * SP.val := by
        change pauliAxisPhaseMat P.val * Q.val = Q.val * pauliAxisPhaseMat P.val
        rw [pauliAxisPhaseMat_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hPQ]
      have hSP_unit : SP.val * (SP⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel SP)
      rw [hcommSP, mul_assoc, hSP_unit, Matrix.mul_one]
    rw [hconj]; exact ⟨c, v, hc, hQv⟩
  · have hPQ : P.val * Q.val = -(Q.val * P.val) := by
      rw [hPu, hQv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hanticomm,
        smul_neg, smul_neg]
    have hconj_mat : SP.val * Q.val * (SP⁻¹).val = (-Complex.I) • (P * Q).val := by
      change pauliAxisPhaseMat P.val * Q.val * (SP⁻¹).val = (-Complex.I) • (P.val * Q.val)
      have hQ_inv : Q.val * (SP⁻¹).val =
          (((1 - Complex.I) / 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
            (-((1 + Complex.I) / 2)) • P.val) * Q.val := by
        rw [hSP_inv, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hPQ, smul_neg, neg_smul, neg_neg]
      rw [mul_assoc, hQ_inv, ← mul_assoc, pauliAxisPhaseMat_def, pauli_linear_comb_mul hP2]
      have hc0 : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) +
          (1 - Complex.I) / 2 * (-((1 + Complex.I) / 2)) = 0 := by ring
      have hcI : (1 + Complex.I) / 2 * (-((1 + Complex.I) / 2)) +
          (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -Complex.I := by ring
      rw [hc0, hcI, zero_smul, zero_add, Matrix.smul_mul]
    obtain ⟨c', w, hc', hPQw⟩ := (pauliGroup n).mul_mem hP hQ
    refine ⟨(-Complex.I) * c', w, mul_mem_pauliPhaseSet_local (by simp) hc', ?_⟩
    change SP.val * Q.val * (SP⁻¹).val = ((-Complex.I) * c') • pauliStringMat w
    rw [hconj_mat, hPQw, smul_smul]

private lemma tGateMat_conj_pauliSingleMat_one :
    tGateMat * pauliSingleMat 1 * tGateMatᴴ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pauliSingleMat 1 + pauliSingleMat 2) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) / 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [div_eq_iff (by norm_num)]
    calc ((Real.sqrt 2 : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 := by rw [← mul_assoc, ← sq, hsq, mul_comm]
  have hexp : Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; rw [h2]; ring
  have hexp_neg : Complex.exp (-Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) := by
    rw [show -Complex.I * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; rw [h2]
    ring
  ext b c; simp only [Matrix.mul_apply, Fintype.sum_bool, tGateAdjointMat_eq_diagonal,
    Matrix.diagonal_apply, pauliSingleMat_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte, Matrix.of_apply]
  cases b <;> cases c <;>
    simp only [tGateMat_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  all_goals (try rw [hexp]); (try rw [hexp_neg]); ring

/-- For every $n$ and every site $j : \mathrm{Fin}\ n$, the embedded $T$ gate $T^{(j)}$ does not
belong to `cliffordGroup n`. -/
theorem qubitEmbedMat_tGateMat_not_mem_cliffordGroup {n : ℕ} (j : Fin n) :
    (⟨qubitEmbedMat j tGateMat,
      qubitEmbedMat_mem_unitaryGroup j tGateMat_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Fin n → Bool) ℂ) ∉ cliffordGroup n := by
  intro hT
  let T_j : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨qubitEmbedMat j tGateMat, qubitEmbedMat_mem_unitaryGroup j tGateMat_mem_unitaryGroup⟩
  obtain ⟨c, u, hc, hconj⟩ := conj_mem_pauliGroup_of_mem_cliffordGroup hT
    (pauliStringUnitary_mem_pauliGroup (Function.update (0 : Fin n → Fin 4) j 1))
  have hinv : (T_j⁻¹).val = (qubitEmbedMat j tGateMat)ᴴ := by
    change star T_j.val = (qubitEmbedMat j tGateMat)ᴴ; rw [Matrix.star_eq_conjTranspose]
  have hmat : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (pauliStringMat (Function.update (0 : Fin n → Fin 4) j 1) +
        pauliStringMat (Function.update (0 : Fin n → Fin 4) j 2)) = c • pauliStringMat u := by
    have h1 : T_j.val * pauliStringMat (Function.update (0 : Fin n → Fin 4) j 1) * (T_j⁻¹).val =
        c • pauliStringMat u := hconj
    rw [hinv] at h1
    change qubitEmbedMat j tGateMat * pauliStringMat (Function.update 0 j 1) *
        (qubitEmbedMat j tGateMat)ᴴ = c • pauliStringMat u at h1
    rw [qubitEmbedMat_mul_pauliStringMat_mul_conjTranspose, Function.update_self,
      tGateMat_conj_pauliSingleMat_one] at h1
    rw [← h1]; ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, pauliStringMat_apply, piKronecker_apply,
      smul_eq_mul]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, Fintype.prod_eq_mul_prod_subtype_ne _ j,
      Fintype.prod_eq_mul_prod_subtype_ne _ j, Function.update_self, Function.update_self,
      Function.update_self]
    have hp1 : (∏ k : {k : Fin n // k ≠ j},
        Function.update (fun r ↦ pauliSingleMat (Function.update (0 : Fin n → Fin 4) j 1 r)) j
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pauliSingleMat 1 + pauliSingleMat 2)) k.val
          (x k.val) (y k.val)) =
        ∏ k : {k : Fin n // k ≠ j}, pauliSingleMat 0 (x k.val) (y k.val) :=
      Finset.prod_congr rfl fun k _ ↦ by
        rw [Function.update_of_ne k.property, Function.update_of_ne k.property]; rfl
    have hp2 : (∏ k : {k : Fin n // k ≠ j},
        pauliSingleMat (Function.update (0 : Fin n → Fin 4) j 1 k.val) (x k.val) (y k.val)) =
        ∏ k : {k : Fin n // k ≠ j}, pauliSingleMat 0 (x k.val) (y k.val) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne k.property]; rfl
    have hp3 : (∏ k : {k : Fin n // k ≠ j},
        pauliSingleMat (Function.update (0 : Fin n → Fin 4) j 2 k.val) (x k.val) (y k.val)) =
        ∏ k : {k : Fin n // k ≠ j}, pauliSingleMat 0 (x k.val) (y k.val) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne k.property]; rfl
    rw [hp1, hp2, hp3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    generalize (∏ k : {k : Fin n // k ≠ j}, pauliSingleMat 0 (x k.val) (y k.val)) = P0; ring
  have htr := congrArg
    (fun M ↦ (pauliStringMat (Function.update (0 : Fin n → Fin 4) j 1) * M).trace) hmat
  have hne12 : Function.update (0 : Fin n → Fin 4) j 1 ≠ Function.update (0 : Fin n → Fin 4) j 2 :=
    fun h ↦ by have hj := congrFun h j; simp at hj
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    trace_pauliStringMat_mul, ↓reduceIte, (ite_eq_right_iff.mpr fun h ↦ absurd h hne12),
    smul_eq_mul] at htr
  have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hscalar : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      c * if Function.update (0 : Fin n → Fin 4) j 1 = u then 1 else 0 := by
    apply mul_right_cancel₀ h2pow
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) ^ n
        = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((2 : ℂ) ^ n + 0) := by rw [add_zero]
      _ = c * if Function.update (0 : Fin n → Fin 4) j 1 = u then (2 : ℂ) ^ n else 0 := htr
      _ = (c * if Function.update (0 : Fin n → Fin 4) j 1 = u then 1 else 0) * (2 : ℂ) ^ n := by
          split_ifs <;> ring
  have hnorm_c : ‖c‖ = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  have hnorm := congrArg norm hscalar
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, hnorm_c,
    one_mul] at hnorm
  split_ifs at hnorm with hu
  · simp only [norm_one] at hnorm; have hsq : Real.sqrt 2 = 1 := inv_eq_one.mp hnorm
    have h2eq : (2 : ℝ) = 1 := by
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
        _ = 1 := by rw [hsq]; norm_num
    norm_num at h2eq
  · simp only [norm_zero, inv_eq_zero, Real.sqrt_eq_zero'] at hnorm; norm_num at hnorm

end CliffordClosureAndGenerators

section StabilizerGroupsAndDivisibility

/-- The Pauli stabilizer subgroup of the computational zero state $|0\rangle^{\otimes n}$ is
the $Z$-type Pauli subgroup $\hat{\mathcal{P}}_Z$. -/
theorem pauliStabilizer_ketZero (n : ℕ) :
    pauliStabilizer (ketZero n) = pauliZSubgroup n := by
  ext P; rw [mem_pauliStabilizer_iff]; constructor
  · intro hP; obtain ⟨c, u, _, hPu⟩ := P.property
    have h0 := congrFun (congrArg WithLp.ofLp hP) (fun _ : Fin n ↦ false)
    rw [matAction_apply, Finset.sum_eq_single (fun _ : Fin n ↦ false)] at h0
    · simp only [ketZero_apply, ↓reduceIte, mul_one, hPu, Matrix.smul_apply,
        pauliStringMat_apply, smul_eq_mul] at h0
      have hu03 : ∀ j : Fin n, u j = 0 ∨ u j = 3 := fun j ↦ by
        rcases hu : u j with ⟨_ | _ | _ | _ | _, ha⟩
        · exact Or.inl rfl
        · rw [show (⟨1, ha⟩ : Fin 4) = 1 from rfl] at hu
          have hz : (∏ k : Fin n, pauliSingleMat (u k) false false) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
          rw [hz, mul_zero] at h0; exact absurd h0.symm one_ne_zero
        · rw [show (⟨2, ha⟩ : Fin 4) = 2 from rfl] at hu
          have hz : (∏ k : Fin n, pauliSingleMat (u k) false false) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
          rw [hz, mul_zero] at h0; exact absurd h0.symm one_ne_zero
        · exact Or.inr rfl
        · omega
      let z : Fin n → ZMod 2 := fun j ↦ if u j = 0 then 0 else 1
      have huz : u = pauliZString z := funext fun j ↦ by
        change u j = if z j = 0 then 0 else 3
        rcases hu03 j with hj | hj <;> simp [z, hj]
      have hprod : (∏ j : Fin n, pauliSingleMat (u j) false false) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rcases hu03 j with hj | hj <;> simp [hj]
      rw [hprod, mul_one] at h0; refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
      change P.val.val = pauliStringMat (pauliZString z); rw [hPu, h0, one_smul, huz]
    · intro y _ hy; simp [ketZero_apply, hy]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨z, rfl⟩; ext x; rw [matAction_apply, Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · simp only [ketZero_apply, ↓reduceIte, mul_one]
      change pauliStringMat (pauliZString z) x (fun _ ↦ false) = if x = fun _ ↦ false then 1 else 0
      rw [pauliStringMat_apply]; by_cases hx : x = fun _ ↦ false
      · subst hx; simp only [↓reduceIte]
        exact Finset.prod_eq_one fun j _ ↦ by
          change pauliSingleMat (if z j = 0 then 0 else 3) false false = 1
          by_cases hzj : z j = 0 <;> simp [hzj]
      · simp only [eq_false hx, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        change pauliSingleMat (if z j = 0 then 0 else 3) (x j) false = 0
        by_cases hzj : z j = 0 <;> cases hxj : x j <;> simp [hzj, hxj] at hj ⊢
    · intro y _ hy; simp [ketZero_apply, hy]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private noncomputable def pauliZSubgroupEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ pauliZSubgroup n where
  toFun z := ⟨pauliZUnitary z, ⟨z, rfl⟩⟩
  invFun P := Classical.choose P.property
  left_inv z := by
    have hspec := Classical.choose_spec
      (⟨z, rfl⟩ : ∃ z' : Fin n → ZMod 2, pauliZUnitary z = pauliZUnitary z')
    set z' := Classical.choose
      (⟨z, rfl⟩ : ∃ z' : Fin n → ZMod 2, pauliZUnitary z = pauliZUnitary z')
    have htr : (pauliStringMat (pauliZString z) * pauliStringMat (pauliZString z)).trace =
        (pauliStringMat (pauliZString z) * pauliStringMat (pauliZString z')).trace :=
      congrArg (fun M ↦ (pauliStringMat (pauliZString z) * M).trace)
        (congrArg (fun P : pauliGroup n ↦ P.val.val) hspec)
    rw [trace_pauliStringMat_mul, trace_pauliStringMat_mul] at htr; simp only [↓reduceIte] at htr
    by_cases heq : pauliZString z = pauliZString z'
    · ext j; have hj : (if z j = 0 then (0 : Fin 4) else 3) = if z' j = 0 then 0 else 3 :=
        congrFun heq j
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      change z' j = z j
      by_cases hz1 : z j = 0 <;> by_cases hz2 : z' j = 0 <;> simp [hz1, hz2] at hj
      · rw [hz1, hz2]
      · rw [(h2 (z j)).resolve_left hz1, (h2 (z' j)).resolve_left hz2]
    · simp only [eq_false heq, ↓reduceIte, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq,
        false_and] at htr
  right_inv P := Subtype.ext (Classical.choose_spec P.property).symm

/-- The Pauli stabilizer subgroup of `ketZero n` has cardinality $2^n$. -/
theorem natCard_pauliStabilizer_ketZero (n : ℕ) :
    Nat.card (pauliStabilizer (ketZero n)) = 2 ^ n := by
  rw [pauliStabilizer_ketZero, ← Nat.card_congr (pauliZSubgroupEquiv n),
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The computational zero state `ketZero n` is a stabilizer state for every `n`. -/
theorem isStabilizerState_ketZero (n : ℕ) : IsStabilizerState (ketZero n) :=
  ⟨1, (cliffordGroup n).one_mem, by simp⟩

private noncomputable def piKroneckerUnitary {n : ℕ}
    (C : Fin n → Matrix.unitaryGroup Bool ℂ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨piKronecker fun i ↦ (C i).val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      piKronecker_conjTranspose, piKronecker_mul,
      show (fun i ↦ (C i).val * (C i).valᴴ) = fun _ ↦ 1 from funext fun i ↦ by
        have hi :=
          (C i).property; rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hi
        exact hi]
    exact piKronecker_one⟩

private lemma piKronecker_mem_cliffordGroup {n : ℕ} {C : Fin n → Matrix.unitaryGroup Bool ℂ}
    (hC : ∀ i, boolUnitaryToFinOne (C i) ∈ cliffordGroup 1) :
    piKroneckerUnitary C ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]; rintro P ⟨c, u, hc, hP⟩
  choose c_i v_i hc_i hconj_i using fun i ↦ (boolUnitaryToFinOne_mem_cliffordGroup_iff (C i)).mp
    (hC i) (u i)
  have hprod_mem : (∏ i : Fin n, c_i i) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    classical
    exact Finset.prod_induction c_i (fun z ↦ z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
      (fun _ _ ha hb ↦ mul_mem_pauliPhaseSet_local ha hb) (by simp) fun i _ ↦ hc_i i
  refine ⟨c * ∏ i, c_i i, v_i, mul_mem_pauliPhaseSet_local hc hprod_mem, ?_⟩
  have hWinv : ((piKroneckerUnitary C)⁻¹).val = piKronecker fun i ↦ (C i).valᴴ := by
    change star (piKroneckerUnitary C).val = _; rw [Matrix.star_eq_conjTranspose]
    exact piKronecker_conjTranspose _
  change (piKroneckerUnitary C).val * P.val * ((piKroneckerUnitary C)⁻¹).val =
    (c * ∏ i, c_i i) • pauliStringMat v_i
  rw [hP, hWinv, Matrix.mul_smul, Matrix.smul_mul]
  change c • (piKronecker (fun i ↦ (C i).val) * pauliStringMat u *
    piKronecker (fun i ↦ (C i).valᴴ)) = _
  rw [pauliStringMat_def u, piKronecker_mul, piKronecker_mul]
  ext x y; simp only [Matrix.smul_apply, piKronecker_apply, smul_eq_mul, pauliStringMat_def]
  simp_rw [hconj_i, Matrix.smul_apply, smul_eq_mul]; rw [Finset.prod_mul_distrib]; ring

/-- The uniform superposition state `ketPlus n` is a stabilizer state for every `n`. -/
theorem isStabilizerState_ketPlus (n : ℕ) : IsStabilizerState (ketPlus n) :=
  ⟨piKroneckerUnitary fun _ ↦ ⟨hadamardBoolMat, hadamardBoolMat_mem_unitaryGroup⟩,
    piKronecker_mem_cliffordGroup fun _ ↦ hadamardBoolMat_mem_cliffordGroup_one, ketPlus_def n⟩

/-- Every stabilizer state is normalized. -/
theorem IsStabilizerState.isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : IsNormalizedState ψ := by
  obtain ⟨C, _, rfl⟩ := hψ
  exact isNormalizedState_matAction_of_mem_unitaryGroup C.property (isNormalizedState_ketZero n)

private lemma matAction_conj_ketZero_iff {n : ℕ} (C P : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    matAction P.val (matAction C.val (ketZero n)) = matAction C.val (ketZero n) ↔
      matAction ((C⁻¹ * P * C : Matrix.unitaryGroup (Fin n → Bool) ℂ).val) (ketZero n) =
        ketZero n := by
  have hinv1 : (C⁻¹).val * C.val = 1 := congrArg Subtype.val (inv_mul_cancel C)
  have hinv2 : C.val * (C⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel C)
  have hlhs : matAction P.val (matAction C.val (ketZero n)) =
      matAction C.val (matAction ((C⁻¹).val * P.val * C.val) (ketZero n)) := by
    rw [← LinearMap.comp_apply, ← matAction_mul, ← LinearMap.comp_apply, ← matAction_mul,
      ← mul_assoc, ← mul_assoc, hinv2, one_mul]
  change matAction P.val (matAction C.val (ketZero n)) = matAction C.val (ketZero n) ↔
    matAction ((C⁻¹).val * P.val * C.val) (ketZero n) = ketZero n
  rw [hlhs]; refine ⟨fun h ↦ ?_, fun h ↦ congrArg (matAction C.val) h⟩
  calc matAction ((C⁻¹).val * P.val * C.val) (ketZero n)
      = matAction ((C⁻¹).val * C.val) (matAction ((C⁻¹).val * P.val * C.val) (ketZero n)) := by
        rw [hinv1, matAction_one, LinearMap.id_apply]
    _ = matAction (C⁻¹).val (matAction C.val (ketZero n)) := by
        rw [matAction_mul, LinearMap.comp_apply, h]
    _ = ketZero n := by rw [← LinearMap.comp_apply, ← matAction_mul, hinv1, matAction_one]; rfl

/-- Every stabilizer state has a Pauli stabilizer subgroup of cardinality $2^n$. -/
theorem IsStabilizerState.natCard_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsStabilizerState ψ) : Nat.card (pauliStabilizer ψ) = 2 ^ n := by
  obtain ⟨C, hC, rfl⟩ := hψ; have hCinv : C⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hC
  let e : pauliStabilizer (matAction C.val (ketZero n)) ≃ pauliStabilizer (ketZero n) :=
    { toFun := fun P ↦ ⟨⟨C⁻¹ * P.val.val * C,
        by simpa using conj_mem_pauliGroup_of_mem_cliffordGroup hCinv P.val.property⟩,
        (matAction_conj_ketZero_iff C P.val.val).mp P.property⟩
      invFun := fun Q ↦
        ⟨⟨C * Q.val.val * C⁻¹, conj_mem_pauliGroup_of_mem_cliffordGroup hC Q.val.property⟩, by
        rw [mem_pauliStabilizer_iff, matAction_conj_ketZero_iff]
        have hconj : C⁻¹ * (C * Q.val.val * C⁻¹) * C = Q.val.val := by group
        rw [hconj]; exact Q.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (by group))
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (by group)) }
  rw [Nat.card_congr e, natCard_pauliStabilizer_ketZero]

private lemma smul_eq_self_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {c : ℂ} (hc : c • ψ = ψ) : c = 1 := by
  have hsub : (c - 1) • ψ = 0 := by rw [sub_smul, one_smul, hc, sub_self]
  rw [smul_eq_zero] at hsub; rcases hsub with h0 | hψ0
  · exact sub_eq_zero.mp h0
  · have hn : ‖ψ‖ = 1 := by rwa [isNormalizedState_iff] at hψ
    rw [hψ0, norm_zero] at hn; exact absurd hn zero_ne_one

/-- Every element of `pauliStabilizer ψ` for a normalized pure state $\psi$ has real sign
$s \in \{1, -1\}$ (no $\pm i$ phase appears). -/
theorem IsNormalizedState.pauliStabilizer_mem_iff_sign {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {P : pauliGroup n} (hP : P ∈ pauliStabilizer ψ) :
    ∃ (s : ℤ) (u : Fin n → Fin 4), (s = 1 ∨ s = -1) ∧ P.val.val = (s : ℂ) • pauliStringMat u := by
  obtain ⟨c, u, hc, hPu⟩ := P.property
  have hP2 : P * P ∈ pauliStabilizer ψ := (pauliStabilizer ψ).mul_mem hP hP
  rw [mem_pauliStabilizer_iff] at hP2
  have hP2_mat : (P * P).val.val = (c ^ 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    change P.val.val * P.val.val = _; rw [hPu, smul_mul_smul_comm, pauliStringMat_mul_self, sq]
  have hact : matAction ((c ^ 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ψ =
      (c ^ 2) • ψ := by ext x; simp [Matrix.one_apply, mul_comm]
  rw [hP2_mat, hact] at hP2; have hc2 : c ^ 2 = 1 := smul_eq_self_of_isNormalizedState hψ hP2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, u, Or.inl rfl, by simpa using hPu⟩
  · exact ⟨-1, u, Or.inr rfl, by simpa using hPu⟩
  · rw [Complex.I_sq] at hc2; norm_num at hc2
  · rw [neg_sq, Complex.I_sq] at hc2; norm_num at hc2

/-- For every normalized pure state $\psi$, `pauliStabilizer ψ` is commutative. -/
theorem IsNormalizedState.isMulCommutative_pauliStabilizer {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : IsMulCommutative (pauliStabilizer ψ) where
  is_comm := ⟨fun P Q ↦ by
    obtain ⟨s₁, u, _, hPu⟩ := hψ.pauliStabilizer_mem_iff_sign P.property
    obtain ⟨s₂, v, _, hQv⟩ := hψ.pauliStabilizer_mem_iff_sign Q.property
    rcases pauliStringMat_mul_comm_or_anticomm u v with hcomm | hanticomm
    · ext x y; change (P.val.val.val * Q.val.val.val) x y = (Q.val.val.val * P.val.val.val) x y
      rw [hPu, hQv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
    · exfalso
      have hPQ : matAction (P.val.val.val * Q.val.val.val) ψ = ψ :=
        (pauliStabilizer ψ).mul_mem P.property Q.property
      have hQP : matAction (Q.val.val.val * P.val.val.val) ψ = ψ :=
        (pauliStabilizer ψ).mul_mem Q.property P.property
      have hneg : matAction (P.val.val.val * Q.val.val.val) ψ =
        -matAction (Q.val.val.val * P.val.val.val) ψ := by
        ext x; simp only [matAction_apply, hPu, hQv, Matrix.smul_mul, Matrix.mul_smul, hanticomm,
          Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, PiLp.neg_apply,
          ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hPQ, hQP] at hneg
      have hneg1 : (-1 : ℂ) • ψ = ψ := by
        ext x; have hx := congrFun (congrArg WithLp.ofLp hneg.symm) x; simpa using hx
      have hcontra := smul_eq_self_of_isNormalizedState hψ hneg1; norm_num at hcontra⟩

private lemma IsNormalizedState.pauliStabilizer_trivial_center {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) {P : pauliGroup n} (hP : P ∈ pauliStabilizer ψ)
    (hZ : P.val ∈ Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ)) : P = 1 := by
  obtain ⟨ζ, _, hζ⟩ := (mem_center_unitaryGroup_iff_norm _).mp hZ
  have hsmul : matAction (ζ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ψ = ζ • ψ := by
    ext x; simp [Matrix.one_apply, mul_comm]
  have hact : ζ • ψ = ψ := by rw [← hsmul, ← hζ]; exact hP
  have hζ1 : ζ = 1 := smul_eq_self_of_isNormalizedState hψ hact
  ext x y; change P.val.val x y = (1 : Matrix _ _ ℂ) x y; rw [hζ, hζ1, one_smul]

private noncomputable instance fintypePauliStabilizer {n : ℕ} (ψ : QubitSpace n) :
    Fintype (pauliStabilizer ψ) := Fintype.ofFinite _

private noncomputable def pauliStabilizerAvgMat {n : ℕ} (ψ : QubitSpace n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Nat.card (pauliStabilizer ψ) : ℂ)⁻¹) • ∑ P : pauliStabilizer ψ, P.val.val.val

private lemma pauliStabilizerAvgMat_mul_self {n : ℕ} {ψ : QubitSpace n} :
    pauliStabilizerAvgMat ψ * pauliStabilizerAvgMat ψ = pauliStabilizerAvgMat ψ := by
  simp only [pauliStabilizerAvgMat, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum]
  have hcard_ne : (Nat.card (pauliStabilizer ψ) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]; exact Fintype.card_ne_zero
  have hsum : (∑ P : pauliStabilizer ψ, ∑ Q : pauliStabilizer ψ, P.val.val.val * Q.val.val.val) =
      (Nat.card (pauliStabilizer ψ) : ℂ) • ∑ R : pauliStabilizer ψ, R.val.val.val := by
    have hinner : ∀ P : pauliStabilizer ψ,
        (∑ Q : pauliStabilizer ψ, P.val.val.val * Q.val.val.val) = ∑ R : pauliStabilizer ψ,
          R.val.val.val :=
      fun P ↦ Equiv.sum_comp (Equiv.mulLeft P) fun R : pauliStabilizer ψ ↦ R.val.val.val
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← Finset.smul_sum, Finset.sum_comm, hsum, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hcard_ne, mul_one]

private lemma trace_pauliStabilizerAvgMat {n : ℕ} {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    (pauliStabilizerAvgMat ψ).trace = (2 : ℂ) ^ n / (Nat.card (pauliStabilizer ψ) : ℂ) := by
  simp only [pauliStabilizerAvgMat, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [Finset.sum_eq_single (1 : pauliStabilizer ψ)]
  · change (Nat.card (pauliStabilizer ψ) : ℂ)⁻¹ * (1 : Matrix (Fin n → Bool) _ ℂ).trace = _
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
  · intro P _ hP1; obtain ⟨s, u, hs, hPu⟩ := hψ.pauliStabilizer_mem_iff_sign P.property
    have hu0 : u ≠ 0 := fun hu0 ↦ by
      have hZ : P.val.val ∈ Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ) := by
        rw [mem_center_unitaryGroup_iff_norm]; refine ⟨(s : ℂ), ?_, ?_⟩
        · rcases hs with rfl | rfl <;> simp
        · rw [hPu, hu0, pauliStringMat_zero]
      exact hP1 (Subtype.ext (hψ.pauliStabilizer_trivial_center P.property hZ))
    rw [hPu, Matrix.trace_smul, trace_pauliStringMat, ite_eq_right_iff.mpr fun h ↦ absurd h hu0,
      smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma trace_eq_finrank_range_of_mul_self {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M * M = M) :
    M.trace = (Module.finrank ℂ (LinearMap.range (matAction M)) : ℂ) := by
  let f : QubitSpace n →ₗ[ℂ] QubitSpace n := matAction M
  have hf2 : f ∘ₗ f = f := by rw [← matAction_mul, hM]
  have hff : ∀ x : QubitSpace n, f (f x) = f x := LinearMap.congr_fun hf2
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    rw [isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyker⟩
      change f (f x) = 0 at hyker; change f x = 0; rw [← hff x, hyker]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      rw [(add_sub_cancel (f x) x).symm]; refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change f (x - f x) = 0; rw [map_sub, hff x, sub_self]
  let b1 := Module.finBasis ℂ (LinearMap.range f); let b2 := Module.finBasis ℂ (LinearMap.ker f)
  let b := (b1.prod b2).map
    (Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl)
  have htr_std : LinearMap.trace ℂ (QubitSpace n) f = M.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis]
    congr 1; ext x y; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    have hket_eq : (EuclideanSpace.basisFun (Fin n → Bool) ℂ) y = ket y := by
      ext z; simp only [EuclideanSpace.basisFun_apply, ket_apply, eq_comm]
    have hrepr : ((EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis.repr
        (matAction M (ket y))) x = (matAction M (ket y)).ofLp x := by
      simp [OrthonormalBasis.toBasis, EuclideanSpace.basisFun]
    dsimp only [f]; rw [hket_eq, hrepr]; exact matAction_ket_apply M y x
  have htr_b : LinearMap.trace ℂ (QubitSpace n) f = (Module.finrank ℂ (LinearMap.range f) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_sum_type]
    have hleft : (∑ i : Fin (Module.finrank ℂ (LinearMap.range f)),
        LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i)) =
        (Module.finrank ℂ (LinearMap.range f) : ℂ) := by
      have hterm : ∀ i : Fin (Module.finrank ℂ (LinearMap.range f)),
          LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := fun i ↦ by
        rw [LinearMap.toMatrix_apply]; obtain ⟨x, hx⟩ := (b1 i).property
        have hb_inl : b (Sum.inl i) = (b1 i : QubitSpace n) := by
          simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
            Submodule.prodEquivOfIsCompl, Sum.elim_inl, Function.comp_apply]; exact add_zero _
        have hfix : f (b (Sum.inl i)) = b (Sum.inl i) := by rw [hb_inl, ← hx]; exact hff x
        rw [hfix, Module.Basis.repr_self, Finsupp.single_eq_same]
      simp [hterm]
    have hright : (∑ j : Fin (Module.finrank ℂ (LinearMap.ker f)),
        LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [LinearMap.toMatrix_apply]
      have hb_inr : b (Sum.inr j) = (b2 j : QubitSpace n) := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Submodule.prodEquivOfIsCompl,
          Sum.elim_inr, Function.comp_apply]; exact zero_add _
      have hker : f (b (Sum.inr j)) = 0 := by rw [hb_inr]; exact (b2 j).property
      rw [hker, map_zero, zero_apply]
    change (∑ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i)) +
      (∑ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j)) = _
    rw [hleft, hright, add_zero]
  exact htr_std.symm.trans htr_b

/-- For every normalized pure state $\psi \in \mathrm{QubitSpace}(n)$, the cardinality of its
Pauli stabilizer subgroup divides $2^n$: `Nat.card (pauliStabilizer ψ) ∣ 2 ^ n`. -/
theorem IsNormalizedState.natCard_pauliStabilizer_dvd {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : Nat.card (pauliStabilizer ψ) ∣ 2 ^ n := by
  let r := Module.finrank ℂ (LinearMap.range (matAction (pauliStabilizerAvgMat ψ)))
  have heq : (Nat.card (pauliStabilizer ψ) : ℂ) * (r : ℂ) = (2 : ℂ) ^ n := by
    rw [← trace_eq_finrank_range_of_mul_self (pauliStabilizerAvgMat_mul_self (ψ := ψ)),
      trace_pauliStabilizerAvgMat hψ, mul_div_cancel₀ _ (by
        rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]; exact Fintype.card_ne_zero)]
  exact ⟨r, (by exact_mod_cast heq : Nat.card (pauliStabilizer ψ) * r = 2 ^ n).symm⟩
end StabilizerGroupsAndDivisibility
end QuantumInformation
end PaperLib
