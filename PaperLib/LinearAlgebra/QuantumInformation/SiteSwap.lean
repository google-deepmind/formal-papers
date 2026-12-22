module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.GroupTheory.Perm.Support

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Site Permutation Operators, Swap Gates, and Heisenberg Spin-Exchange Identities

This module formalizes site permutation operators `sitePermOp`, qubit-pair swap operators
`siteSwapOp`, and the Heisenberg spin-exchange Hamiltonian `heisenbergSpinOp` on the $n$-qubit
Hilbert space `QubitSpace n = EuclideanSpace ℂ (Fin n → Bool)`:
1. The symmetric-group unitary representation `sitePermOp` and bundled group homomorphism
   `sitePermHom : Equiv.Perm (Fin n) →* (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ`, together with
   unitarity (`inner_sitePermOp`, `norm_sitePermOp`), computational basis action (`sitePermOp_ket`),
   faithfulness (`sitePermOp_injective`, `sitePermHom_injective`), disjoint commutation
   (`sitePermOp_comm_of_disjoint`), and sitewise Pauli intertwining relations.
2. The transposition swap operator `siteSwapOp a b = sitePermOp (Equiv.swap a b)`, involution and
   symmetry laws (`siteSwapOp_comp_self`, `isSymmetric_siteSwapOp`), disjoint commutation
   (`siteSwapOp_comm_of_disjoint`), braid and Yang–Baxter relations (`siteSwapOp_braid`,
   `siteSwapOp_braid_left`, `siteSwapOp_yangBaxter`), and nontriviality (`siteSwapOp_ne_id`).
3. The Heisenberg spin-exchange operator
   `heisenbergSpinOp a b = X_a X_b + Y_a Y_b + Z_a Z_b`, the Pauli permutation identity
   `siteSwapOp a b = (1 / 2 : ℂ) • (LinearMap.id + heisenbergSpinOp a b)` for $a \ne b$
   (`siteSwapOp_eq_pauli`), the quadratic identity
   `heisenbergSpinOp a b * heisenbergSpinOp a b = 3 • id - 2 • heisenbergSpinOp a b`
   (`heisenbergSpinOp_mul_self`), sharpness witnesses at $a = b$, and two-qubit triplet ($+1$)
   and singlet ($-3$) eigenstates (`twoQubitTripletState`, `twoQubitSingletState`).

## Main declarations

- `QuantumInformation.sitePermOp`, `QuantumInformation.sitePermOp_def`,
  `QuantumInformation.sitePermOp_apply`, `QuantumInformation.sitePermOp_one`,
  `QuantumInformation.sitePermOp_mul`, `QuantumInformation.sitePermOp_ket`,
  `QuantumInformation.sitePermOp_injective`, `QuantumInformation.sitePermHom`,
  `QuantumInformation.coe_sitePermHom_apply`, `QuantumInformation.sitePermHom_injective`,
  `QuantumInformation.inner_sitePermOp`, `QuantumInformation.norm_sitePermOp`,
  `QuantumInformation.sitePermLinearIsometryEquiv`,
  `QuantumInformation.sitePermOp_comm_of_disjoint`: symmetric-group representation on
  `QubitSpace n`.
- `QuantumInformation.siteSwapOp`, `QuantumInformation.siteSwapOp_def`,
  `QuantumInformation.siteSwapOp_apply`, `QuantumInformation.siteSwapOp_self`,
  `QuantumInformation.siteSwapOp_symm`, `QuantumInformation.siteSwapOp_comp_self`,
  `QuantumInformation.siteSwapOp_ket`, `QuantumInformation.siteSwapOp_comm_of_disjoint`,
  `QuantumInformation.siteSwapOp_braid`, `QuantumInformation.siteSwapOp_braid_left`,
  `QuantumInformation.siteSwapOp_yangBaxter`, `QuantumInformation.siteSwapOp_ne_id`:
  site-swap operators, symmetric-group relations, and nontriviality.
- `QuantumInformation.heisenbergSpinOp`, `QuantumInformation.heisenbergSpinOp_def`,
  `QuantumInformation.heisenbergSpinOp_apply`, `QuantumInformation.heisenbergSpinOp_symm`,
  `QuantumInformation.heisenbergSpinOp_self`, `QuantumInformation.siteSwapOp_eq_pauli`,
  `QuantumInformation.heisenbergSpinOp_eq_siteSwapOp`,
  `QuantumInformation.heisenbergSpinOp_mul_self`, `QuantumInformation.twoQubitTripletState`,
  `QuantumInformation.twoQubitSingletState`: Heisenberg spin-exchange operator, Pauli permutation
  identity, quadratic eigenvalue polynomial, and triplet/singlet spectral decomposition.

## References

* Parameshwar R. Pasnoori, *Beyond Integrability Preserving Renormalization-Group Protocol in
  Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*, arXiv:2608.19519 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

section SitePermutations

private def bitPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n → Bool) where
  toFun x k := x (σ k)
  invFun x k := x (σ.symm k)
  left_inv x := funext fun k ↦ by simp
  right_inv x := funext fun k ↦ by simp

/-- The $\mathbb{C}$-linear site-permutation operator on `QubitSpace n` induced by a qubit
index permutation $\sigma \in S_n$, acting by precomposition $(P_\sigma \psi)(x) = \psi(x \circ
\sigma)$. -/
def sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ x (σ k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional action of `sitePermOp σ` on a state vector $\psi$. -/
lemma sitePermOp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    sitePermOp σ ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ x (σ k))) := by
  rfl

/-- Coordinate evaluation of `sitePermOp σ`. -/
@[simp, grind =]
lemma sitePermOp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (sitePermOp σ ψ).ofLp x = ψ.ofLp (fun k ↦ x (σ k)) := by
  rfl

/-- The identity permutation induces the identity linear map on `QubitSpace n`. -/
@[simp]
lemma sitePermOp_one {n : ℕ} :
    sitePermOp (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  ext ψ x
  simp

/-- Multiplicativity of the site-permutation representation:
$P_{\sigma \tau} = P_\sigma \circ P_\tau$. -/
lemma sitePermOp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sitePermOp (σ * τ) = sitePermOp σ ∘ₗ sitePermOp τ := by
  ext ψ x
  simp [Equiv.Perm.mul_apply]

/-- Replacing `σ.symm` by `σ⁻¹` in `sitePermOp`. -/
lemma sitePermOp_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sitePermOp σ.symm = sitePermOp σ⁻¹ := by
  rfl

/-- Right-inverse composition law: $P_\sigma \circ P_{\sigma^{-1}} = \mathrm{id}$. -/
@[simp]
lemma sitePermOp_comp_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sitePermOp σ ∘ₗ sitePermOp σ⁻¹ = LinearMap.id := by
  rw [← sitePermOp_mul, mul_inv_cancel, sitePermOp_one]

/-- Left-inverse composition law: $P_{\sigma^{-1}} \circ P_\sigma = \mathrm{id}$. -/
@[simp]
lemma sitePermOp_inv_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sitePermOp σ⁻¹ ∘ₗ sitePermOp σ = LinearMap.id := by
  rw [← sitePermOp_mul, inv_mul_cancel, sitePermOp_one]

/-- Action of `sitePermOp σ` on a computational basis ket:
$P_\sigma |x\rangle = |x \circ \sigma^{-1}\rangle$. -/
lemma sitePermOp_ket {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    sitePermOp σ (ket x) = ket (fun k ↦ x (σ.symm k)) := by
  ext y
  have heq : (fun k ↦ y (σ k)) = x ↔ y = fun k ↦ x (σ.symm k) := by
    constructor <;> intro h <;> funext k
    · have hk := congrFun h (σ.symm k)
      simpa using hk
    · have hk := congrFun h (σ k)
      simpa using hk
  simp [ket_apply, heq]

/-- Faithfulness of the site-permutation representation on `QubitSpace n`. -/
theorem sitePermOp_injective {n : ℕ} : Function.Injective (sitePermOp (n := n)) := by
  intro σ τ hστ
  have hsymm : ∀ i : Fin n, τ.symm i = σ.symm i := by
    intro i
    let x : Fin n → Bool := fun j ↦ decide (j = σ.symm i)
    have hket : sitePermOp σ (ket x) = sitePermOp τ (ket x) := congrArg (· (ket x)) hστ
    rw [sitePermOp_ket, sitePermOp_ket, ket_inj] at hket
    have hi := congrFun hket i
    have hlhs : x (σ.symm i) = true := by simp [x]
    rw [hlhs] at hi
    simpa [x] using hi.symm
  exact Equiv.ext fun i ↦ by
    calc
      σ i = τ (τ.symm (σ i)) := (τ.apply_symm_apply _).symm
      _ = τ (σ.symm (σ i)) := congrArg τ (hsymm (σ i))
      _ = τ i := by simp

/-- Bundled group homomorphism from $S_n$ into the group of invertible $\mathbb{C}$-linear
endomorphisms of `QubitSpace n`. -/
def sitePermHom (n : ℕ) : Equiv.Perm (Fin n) →* (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ where
  toFun σ :=
    { val := sitePermOp σ
      inv := sitePermOp σ⁻¹
      val_inv := sitePermOp_comp_inv σ
      inv_val := sitePermOp_inv_comp σ }
  map_one' := Units.ext sitePermOp_one
  map_mul' σ τ := Units.ext (sitePermOp_mul σ τ)

/-- Coercion of `sitePermHom n σ` to `Module.End ℂ (QubitSpace n)` is `sitePermOp σ`. -/
@[simp]
lemma coe_sitePermHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (sitePermHom n σ : Module.End ℂ (QubitSpace n)) = sitePermOp σ := by
  rfl

/-- The group homomorphism `sitePermHom n` is injective for every $n \in \mathbb{N}$. -/
theorem sitePermHom_injective (n : ℕ) : Function.Injective (sitePermHom n) := by
  intro σ τ h
  exact sitePermOp_injective (congrArg (fun u : (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ ↦
    (u : Module.End ℂ (QubitSpace n))) h)

/-- Every site permutation `sitePermOp σ` preserves inner products on `QubitSpace n`. -/
@[simp]
lemma inner_sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ φ : QubitSpace n) :
    ⟪sitePermOp σ ψ, sitePermOp σ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, sitePermOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitPermEquiv σ) (fun _ ↦ by simp) fun _ _ ↦ rfl

/-- Adjoint relation on the left: $\langle P_\sigma \psi, \varphi \rangle =
\langle \psi, P_{\sigma^{-1}} \varphi \rangle$. -/
lemma inner_sitePermOp_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ φ : QubitSpace n) :
    ⟪sitePermOp σ ψ, φ⟫_ℂ = ⟪ψ, sitePermOp σ⁻¹ φ⟫_ℂ := by
  have h : φ = sitePermOp σ (sitePermOp σ⁻¹ φ) := by
    rw [← LinearMap.comp_apply, sitePermOp_comp_inv, LinearMap.id_apply]
  conv_lhs => rw [h]
  exact inner_sitePermOp σ ψ (sitePermOp σ⁻¹ φ)

/-- Adjoint relation on the right: $\langle \psi, P_\sigma \varphi \rangle =
\langle P_{\sigma^{-1}} \psi, \varphi \rangle$. -/
lemma inner_sitePermOp_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ φ : QubitSpace n) :
    ⟪ψ, sitePermOp σ φ⟫_ℂ = ⟪sitePermOp σ⁻¹ ψ, φ⟫_ℂ := by
  have h : ψ = sitePermOp σ (sitePermOp σ⁻¹ ψ) := by
    rw [← LinearMap.comp_apply, sitePermOp_comp_inv, LinearMap.id_apply]
  conv_lhs => rw [h]
  exact inner_sitePermOp σ (sitePermOp σ⁻¹ ψ) φ

/-- Every site permutation `sitePermOp σ` preserves the $\ell^2$ norm on `QubitSpace n`. -/
@[simp]
lemma norm_sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    ‖sitePermOp σ ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sitePermOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- `sitePermOp σ` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_sitePermOp_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : QubitSpace n) :
    IsNormalizedState (sitePermOp σ ψ) ↔ IsNormalizedState ψ := by
  simp only [isNormalizedState_iff, norm_sitePermOp]

/-- `sitePermOp σ` bundled as a unitary $\mathbb{C}$-linear isometric equivalence on
`QubitSpace n`. -/
noncomputable def sitePermLinearIsometryEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toFun := sitePermOp σ
  invFun := sitePermOp σ⁻¹
  map_add' := (sitePermOp σ).map_add
  map_smul' := (sitePermOp σ).map_smul
  left_inv ψ := by
    rw [← LinearMap.comp_apply, sitePermOp_inv_comp, LinearMap.id_apply]
  right_inv ψ := by
    rw [← LinearMap.comp_apply, sitePermOp_comp_inv, LinearMap.id_apply]
  norm_map' := norm_sitePermOp σ

/-- Evaluation of `sitePermLinearIsometryEquiv σ` agrees with `sitePermOp σ`. -/
@[simp, grind =]
lemma sitePermLinearIsometryEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ψ : QubitSpace n) :
    sitePermLinearIsometryEquiv σ ψ = sitePermOp σ ψ := by
  rfl

/-- The inverse of `sitePermLinearIsometryEquiv σ` is `sitePermLinearIsometryEquiv σ⁻¹`. -/
@[simp]
lemma sitePermLinearIsometryEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (sitePermLinearIsometryEquiv σ).symm = sitePermLinearIsometryEquiv σ⁻¹ := by
  rfl

/-- Disjoint site permutations commute as operators on `QubitSpace n`. -/
theorem sitePermOp_comm_of_disjoint {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ.Disjoint τ) :
    Commute (sitePermOp σ) (sitePermOp τ) := by
  change sitePermOp σ ∘ₗ sitePermOp τ = sitePermOp τ ∘ₗ sitePermOp σ
  rw [← sitePermOp_mul, ← sitePermOp_mul, h.commute]

/-- Site permutations conjugate sitewise Pauli-$Z$ operators:
$P_\sigma Z_i = Z_{\sigma(i)} P_\sigma$. -/
lemma sitePermOp_comp_pauliZOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    sitePermOp σ ∘ₗ pauliZOp i = pauliZOp (σ i) ∘ₗ sitePermOp σ := by
  ext ψ x
  simp

/-- Site permutations conjugate sitewise Pauli-$X$ operators:
$P_\sigma X_i = X_{\sigma(i)} P_\sigma$. -/
lemma sitePermOp_comp_pauliXOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    sitePermOp σ ∘ₗ pauliXOp i = pauliXOp (σ i) ∘ₗ sitePermOp σ := by
  ext ψ x
  simp only [LinearMap.comp_apply, sitePermOp_apply, pauliXOp_apply]
  have hbit : bitFlip i (fun k ↦ x (σ k)) = fun k ↦ bitFlip (σ i) x (σ k) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · have hσ : σ k ≠ σ i := σ.injective.ne hk
      simp [bitFlip_ne _ hk, bitFlip_ne _ hσ]
  rw [hbit]

/-- Site permutations conjugate sitewise Pauli-$Y$ operators:
$P_\sigma Y_i = Y_{\sigma(i)} P_\sigma$. -/
lemma sitePermOp_comp_pauliYOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    sitePermOp σ ∘ₗ pauliYOp i = pauliYOp (σ i) ∘ₗ sitePermOp σ := by
  ext ψ x
  simp only [LinearMap.comp_apply, sitePermOp_apply, pauliYOp_apply]
  have hbit : (fun k ↦ bitFlip (σ i) x (σ k)) = bitFlip i (fun k ↦ x (σ k)) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · have hσ : σ k ≠ σ i := σ.injective.ne hk
      simp [bitFlip_ne _ hk, bitFlip_ne _ hσ]
  rw [hbit]

end SitePermutations

section SiteSwap

/-- The qubit-pair swap operator $\mathrm{SWAP}_{a,b}$ on `QubitSpace n` induced by the
transposition `Equiv.swap a b`. -/
def siteSwapOp {n : ℕ} (a b : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  sitePermOp (Equiv.swap a b)

/-- Definitional expansion of `siteSwapOp a b` as `sitePermOp (Equiv.swap a b)`. -/
lemma siteSwapOp_def {n : ℕ} (a b : Fin n) :
    siteSwapOp a b = sitePermOp (Equiv.swap a b) := by
  rfl

/-- Coordinate evaluation of `siteSwapOp a b`. -/
@[simp, grind =]
lemma siteSwapOp_apply {n : ℕ} (a b : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (siteSwapOp a b ψ).ofLp x = ψ.ofLp (fun k ↦ x (Equiv.swap a b k)) := by
  rfl

/-- Swapping a qubit site with itself is the identity operator. -/
@[simp]
lemma siteSwapOp_self {n : ℕ} (a : Fin n) :
    siteSwapOp a a = LinearMap.id := by
  rw [siteSwapOp_def, Equiv.swap_self]
  exact sitePermOp_one

/-- Symmetry of the site-swap operator in its two qubit indices:
$\mathrm{SWAP}_{a,b} = \mathrm{SWAP}_{b,a}$. -/
lemma siteSwapOp_symm {n : ℕ} (a b : Fin n) :
    siteSwapOp a b = siteSwapOp b a := by
  rw [siteSwapOp_def, Equiv.swap_comm, ← siteSwapOp_def]

/-- Every site-swap operator is an involution under linear-map composition:
$\mathrm{SWAP}_{a,b} \circ \mathrm{SWAP}_{a,b} = \mathrm{id}$. -/
@[simp]
lemma siteSwapOp_comp_self {n : ℕ} (a b : Fin n) :
    siteSwapOp a b ∘ₗ siteSwapOp a b = LinearMap.id := by
  rw [siteSwapOp_def, ← sitePermOp_mul, Equiv.swap_mul_self, sitePermOp_one]

/-- Every site-swap operator squares to $1$ in `Module.End ℂ (QubitSpace n)`. -/
@[simp]
lemma siteSwapOp_mul_self {n : ℕ} (a b : Fin n) :
    siteSwapOp a b * siteSwapOp a b = 1 :=
  siteSwapOp_comp_self a b

/-- Applying `siteSwapOp a b` twice to any state $\psi \in \mathrm{QubitSpace}(n)$ returns
$\psi$. -/
@[simp]
lemma siteSwapOp_apply_siteSwapOp {n : ℕ} (a b : Fin n) (ψ : QubitSpace n) :
    siteSwapOp a b (siteSwapOp a b ψ) = ψ :=
  DFunLike.congr_fun (siteSwapOp_comp_self a b) ψ

/-- Every site-swap operator `siteSwapOp a b` is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_siteSwapOp {n : ℕ} (a b : Fin n) : (siteSwapOp a b).IsSymmetric := by
  intro ψ φ
  rw [siteSwapOp_def, inner_sitePermOp_left, Equiv.swap_inv]

/-- Every site-swap operator preserves inner products on `QubitSpace n`. -/
@[simp]
lemma inner_siteSwapOp {n : ℕ} (a b : Fin n) (ψ φ : QubitSpace n) :
    ⟪siteSwapOp a b ψ, siteSwapOp a b φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [siteSwapOp_def, inner_sitePermOp]

/-- Every site-swap operator preserves the $\ell^2$ norm on `QubitSpace n`. -/
@[simp]
lemma norm_siteSwapOp {n : ℕ} (a b : Fin n) (ψ : QubitSpace n) :
    ‖siteSwapOp a b ψ‖ = ‖ψ‖ := by
  rw [siteSwapOp_def, norm_sitePermOp]

/-- `siteSwapOp a b` preserves and reflects normalized quantum states. -/
lemma isNormalizedState_siteSwapOp_iff {n : ℕ} (a b : Fin n) (ψ : QubitSpace n) :
    IsNormalizedState (siteSwapOp a b ψ) ↔ IsNormalizedState ψ := by
  rw [siteSwapOp_def, isNormalizedState_sitePermOp_iff]

/-- Action of `siteSwapOp a b` on a computational basis ket $|x\rangle$. -/
lemma siteSwapOp_ket {n : ℕ} (a b : Fin n) (x : Fin n → Bool) :
    siteSwapOp a b (ket x) = ket (fun k ↦ x (Equiv.swap a b k)) := by
  rw [siteSwapOp_def, sitePermOp_ket, Equiv.symm_swap]

/-- Disjoint site swaps commute: if $\{a, b\} \cap \{c, d\} = \emptyset$, then
$\mathrm{SWAP}_{a,b}$ and $\mathrm{SWAP}_{c,d}$ commute. -/
theorem siteSwapOp_comm_of_disjoint {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (siteSwapOp a b) (siteSwapOp c d) := by
  change siteSwapOp a b ∘ₗ siteSwapOp c d = siteSwapOp c d ∘ₗ siteSwapOp a b
  rw [siteSwapOp_def, siteSwapOp_def, ← sitePermOp_mul, ← sitePermOp_mul]
  congr 1
  have hmul := Equiv.swap_mul_eq_mul_swap (Equiv.swap c d) a b
  have ha : (Equiv.swap c d)⁻¹ a = a := by
    rw [Equiv.swap_inv]
    exact Equiv.swap_apply_of_ne_of_ne hac had
  have hb : (Equiv.swap c d)⁻¹ b = b := by
    rw [Equiv.swap_inv]
    exact Equiv.swap_apply_of_ne_of_ne hbc hbd
  rw [ha, hb] at hmul
  exact hmul

/-- Lie commutator vanishing for disjoint site swaps. -/
lemma commutatorOp_siteSwapOp_of_disjoint {n : ℕ} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    commutatorOp (siteSwapOp a b) (siteSwapOp c d) = 0 :=
  (commutatorOp_eq_zero_iff_commute _ _).mpr (siteSwapOp_comm_of_disjoint hac had hbc hbd)

/-- Symmetric-group braid identity pushing a swap past an overlapping swap:
$\mathrm{SWAP}_{a,b} \circ \mathrm{SWAP}_{b,c} = \mathrm{SWAP}_{a,c} \circ \mathrm{SWAP}_{a,b}$
for $c \notin \{a, b\}$. -/
theorem siteSwapOp_braid {n : ℕ} {a b c : Fin n} (hac : a ≠ c) (hbc : b ≠ c) :
    siteSwapOp a b ∘ₗ siteSwapOp b c = siteSwapOp a c ∘ₗ siteSwapOp a b := by
  rw [siteSwapOp_def, siteSwapOp_def, siteSwapOp_def, ← sitePermOp_mul, ← sitePermOp_mul]
  congr 1
  have hmul := Equiv.swap_mul_eq_mul_swap (Equiv.swap a b) a c
  have hc : (Equiv.swap a b)⁻¹ c = c := by
    rw [Equiv.swap_inv]
    exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have ha : (Equiv.swap a b)⁻¹ a = b := by
    rw [Equiv.swap_inv, Equiv.swap_apply_left]
  rw [ha, hc] at hmul
  exact hmul.symm

/-- Symmetric partner of the braid identity:
$\mathrm{SWAP}_{a,b} \circ \mathrm{SWAP}_{a,c} = \mathrm{SWAP}_{b,c} \circ \mathrm{SWAP}_{a,b}$
for $c \notin \{a, b\}$. -/
theorem siteSwapOp_braid_left {n : ℕ} {a b c : Fin n} (hac : a ≠ c) (hbc : b ≠ c) :
    siteSwapOp a b ∘ₗ siteSwapOp a c = siteSwapOp b c ∘ₗ siteSwapOp a b := by
  rw [siteSwapOp_symm a b, siteSwapOp_braid hbc hac]

/-- Conjugating $\mathrm{SWAP}_{b,c}$ by $\mathrm{SWAP}_{a,b}$ yields $\mathrm{SWAP}_{a,c}$ for
$c \notin \{a, b\}$. -/
theorem siteSwapOp_conj_siteSwapOp {n : ℕ} {a b c : Fin n} (hac : a ≠ c) (hbc : b ≠ c) :
    siteSwapOp a b ∘ₗ siteSwapOp b c ∘ₗ siteSwapOp a b = siteSwapOp a c := by
  rw [← LinearMap.comp_assoc, siteSwapOp_braid hac hbc, LinearMap.comp_assoc,
    siteSwapOp_comp_self, LinearMap.comp_id]

/-- Artin braid (Yang–Baxter) relation for pairwise distinct sites $a, b, c$:
$\mathrm{SWAP}_{a,b} \circ \mathrm{SWAP}_{b,c} \circ \mathrm{SWAP}_{a,b} =
\mathrm{SWAP}_{b,c} \circ \mathrm{SWAP}_{a,b} \circ \mathrm{SWAP}_{b,c}$. -/
theorem siteSwapOp_yangBaxter {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    siteSwapOp a b ∘ₗ siteSwapOp b c ∘ₗ siteSwapOp a b =
      siteSwapOp b c ∘ₗ siteSwapOp a b ∘ₗ siteSwapOp b c := by
  rw [siteSwapOp_conj_siteSwapOp hac hbc]
  conv_rhs =>
    rw [siteSwapOp_symm a b, ← LinearMap.comp_assoc,
      siteSwapOp_braid_left hab.symm hac.symm, LinearMap.comp_assoc,
      siteSwapOp_comp_self, LinearMap.comp_id, siteSwapOp_symm]

/-- Site permutations conjugate site swaps via $P_\sigma \circ \mathrm{SWAP}_{a,b} =
\mathrm{SWAP}_{\sigma(a),\sigma(b)} \circ P_\sigma$. -/
lemma sitePermOp_comp_siteSwapOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    sitePermOp σ ∘ₗ siteSwapOp a b = siteSwapOp (σ a) (σ b) ∘ₗ sitePermOp σ := by
  rw [siteSwapOp_def, siteSwapOp_def, ← sitePermOp_mul, ← sitePermOp_mul]
  congr 1
  rw [Equiv.swap_apply_apply, mul_assoc, inv_mul_cancel, mul_one]

/-- Non-degeneracy witness: whenever $a \ne b$, `siteSwapOp a b` is not the identity operator on
`QubitSpace n`. -/
theorem siteSwapOp_ne_id {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    siteSwapOp a b ≠ LinearMap.id := by
  intro h
  let x : Fin n → Bool := Function.update (fun _ ↦ false) a true
  have hket := congrArg (· (ket x)) h
  rw [siteSwapOp_ket, LinearMap.id_apply, ket_inj] at hket
  have hb := congrFun hket b
  rw [Equiv.swap_apply_right] at hb
  simp [x, hab.symm] at hb

end SiteSwap

section HeisenbergSpinExchange

/-- The Heisenberg spin-exchange operator
$H_{a,b} = X_a X_b + Y_a Y_b + Z_a Z_b$ on `QubitSpace n`. -/
noncomputable def heisenbergSpinOp {n : ℕ} (a b : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliXOp a ∘ₗ pauliXOp b + pauliYOp a ∘ₗ pauliYOp b + pauliZOp a ∘ₗ pauliZOp b

/-- Definitional expansion of `heisenbergSpinOp a b`. -/
lemma heisenbergSpinOp_def {n : ℕ} (a b : Fin n) :
    heisenbergSpinOp a b =
      pauliXOp a ∘ₗ pauliXOp b + pauliYOp a ∘ₗ pauliYOp b + pauliZOp a ∘ₗ pauliZOp b := by
  rfl

/-- Vector evaluation of `heisenbergSpinOp a b`. -/
@[simp, grind =]
lemma heisenbergSpinOp_apply {n : ℕ} (a b : Fin n) (ψ : QubitSpace n) :
    heisenbergSpinOp a b ψ =
      pauliXOp a (pauliXOp b ψ) + pauliYOp a (pauliYOp b ψ) + pauliZOp a (pauliZOp b ψ) := by
  rfl

/-- Symmetry of the Heisenberg spin-exchange operator: $H_{a,b} = H_{b,a}$. -/
lemma heisenbergSpinOp_symm {n : ℕ} (a b : Fin n) :
    heisenbergSpinOp a b = heisenbergSpinOp b a := by
  have hx : pauliXOp a ∘ₗ pauliXOp b = pauliXOp b ∘ₗ pauliXOp a :=
    (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp a b)
  have hy : pauliYOp a ∘ₗ pauliYOp b = pauliYOp b ∘ₗ pauliYOp a :=
    (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliYOp a b)
  have hz : pauliZOp a ∘ₗ pauliZOp b = pauliZOp b ∘ₗ pauliZOp a :=
    (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliZOp a b)
  rw [heisenbergSpinOp_def, heisenbergSpinOp_def, hx, hy, hz]

/-- Self-site Heisenberg spin-exchange operator equals $3\,\mathrm{id}$. -/
@[simp]
lemma heisenbergSpinOp_self {n : ℕ} (a : Fin n) :
    heisenbergSpinOp a a = (3 : ℂ) • LinearMap.id := by
  rw [heisenbergSpinOp_def, pauliXOp_comp_self, pauliYOp_comp_self, pauliZOp_comp_self]
  ext ψ x
  simp
  ring

private lemma isSymmetric_comm_comp {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : commutatorOp A B = 0) : (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  have hAB : A ∘ₗ B = B ∘ₗ A := (commutatorOp_eq_zero_iff A B).mp hcomm
  calc
    ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := by
      simpa [LinearMap.comp_apply] using hA (B ψ) φ
    _ = ⟪ψ, B (A φ)⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by
      rw [← LinearMap.comp_apply, ← hAB]

/-- Every Heisenberg spin-exchange operator `heisenbergSpinOp a b` is symmetric (Hermitian). -/
lemma isSymmetric_heisenbergSpinOp {n : ℕ} (a b : Fin n) :
    (heisenbergSpinOp a b).IsSymmetric := by
  rw [heisenbergSpinOp_def]
  refine (isSymmetric_comm_comp (isSymmetric_pauliXOp a) (isSymmetric_pauliXOp b)
    (commutatorOp_pauliXOp a b)).add ?_ |>.add ?_
  · exact isSymmetric_comm_comp (isSymmetric_pauliYOp a) (isSymmetric_pauliYOp b)
      (commutatorOp_pauliYOp a b)
  · exact isSymmetric_comm_comp (isSymmetric_pauliZOp a) (isSymmetric_pauliZOp b)
      (commutatorOp_pauliZOp a b)

/-- Site permutations intertwine Heisenberg spin-exchange operators:
$P_\sigma \circ H_{a,b} = H_{\sigma(a), \sigma(b)} \circ P_\sigma$. -/
lemma sitePermOp_comp_heisenbergSpinOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    sitePermOp σ ∘ₗ heisenbergSpinOp a b = heisenbergSpinOp (σ a) (σ b) ∘ₗ sitePermOp σ := by
  have hX : sitePermOp σ ∘ₗ (pauliXOp a ∘ₗ pauliXOp b) =
      (pauliXOp (σ a) ∘ₗ pauliXOp (σ b)) ∘ₗ sitePermOp σ := by
    rw [← LinearMap.comp_assoc, sitePermOp_comp_pauliXOp, LinearMap.comp_assoc,
      sitePermOp_comp_pauliXOp, ← LinearMap.comp_assoc]
  have hY : sitePermOp σ ∘ₗ (pauliYOp a ∘ₗ pauliYOp b) =
      (pauliYOp (σ a) ∘ₗ pauliYOp (σ b)) ∘ₗ sitePermOp σ := by
    rw [← LinearMap.comp_assoc, sitePermOp_comp_pauliYOp, LinearMap.comp_assoc,
      sitePermOp_comp_pauliYOp, ← LinearMap.comp_assoc]
  have hZ : sitePermOp σ ∘ₗ (pauliZOp a ∘ₗ pauliZOp b) =
      (pauliZOp (σ a) ∘ₗ pauliZOp (σ b)) ∘ₗ sitePermOp σ := by
    rw [← LinearMap.comp_assoc, sitePermOp_comp_pauliZOp, LinearMap.comp_assoc,
      sitePermOp_comp_pauliZOp, ← LinearMap.comp_assoc]
  simp only [heisenbergSpinOp_def, LinearMap.comp_add, LinearMap.add_comp, hX, hY, hZ]

private lemma swap_fun_eq_self {n : ℕ} {a b : Fin n} (x : Fin n → Bool) (h : x a = x b) :
    (fun k ↦ x (Equiv.swap a b k)) = x := by
  funext k
  by_cases hka : k = a
  · subst hka; simp [h]
  · by_cases hkb : k = b
    · subst hkb; simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hka hkb]

private lemma bool_not_eq_of_ne {u v : Bool} (h : u ≠ v) : (!u) = v := by
  cases u <;> cases v <;> simp_all

private lemma swap_fun_eq_bitFlip {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool)
    (h : x a ≠ x b) :
    (fun k ↦ x (Equiv.swap a b k)) = bitFlip b (bitFlip a x) := by
  have ha : (!x a) = x b := bool_not_eq_of_ne h
  have hb : (!x b) = x a := bool_not_eq_of_ne h.symm
  funext k
  by_cases hka : k = a
  · rw [hka, Equiv.swap_apply_left, bitFlip_ne _ hab, bitFlip_same, ha]
  · by_cases hkb : k = b
    · rw [hkb, Equiv.swap_apply_right, bitFlip_same, bitFlip_ne _ hab.symm, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, bitFlip_ne _ hkb, bitFlip_ne _ hka]

/-- **Pauli Permutation Identity**: for distinct qubit sites $a \ne b$,
$\mathrm{SWAP}_{a,b} = \frac{1}{2}(I + X_a X_b + Y_a Y_b + Z_a Z_b)$. -/
theorem siteSwapOp_eq_pauli {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    siteSwapOp a b = (1 / 2 : ℂ) • (LinearMap.id + heisenbergSpinOp a b) := by
  ext ψ x
  simp only [siteSwapOp_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    heisenbergSpinOp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, pauliXOp_apply,
    pauliYOp_apply, pauliZOp_apply, bitFlip_ne _ hab.symm]
  cases hxa : x a <;> cases hxb : x b
  · have hswap : (fun k ↦ x (Equiv.swap a b k)) = x := swap_fun_eq_self x (by rw [hxa, hxb])
    rw [hswap]
    simp only [bitSpin_false, Complex.ofReal_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hswap : (fun k ↦ x (Equiv.swap a b k)) = bitFlip b (bitFlip a x) :=
      swap_fun_eq_bitFlip hab x (by simp [hxa, hxb])
    rw [hswap]
    simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hswap : (fun k ↦ x (Equiv.swap a b k)) = bitFlip b (bitFlip a x) :=
      swap_fun_eq_bitFlip hab x (by simp [hxa, hxb])
    rw [hswap]
    simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hswap : (fun k ↦ x (Equiv.swap a b k)) = x := swap_fun_eq_self x (by rw [hxa, hxb])
    rw [hswap]
    simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Inverse Pauli permutation identity: for distinct qubit sites $a \ne b$,
$H_{a,b} = 2\,\mathrm{SWAP}_{a,b} - I$. -/
theorem heisenbergSpinOp_eq_siteSwapOp {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    heisenbergSpinOp a b = (2 : ℂ) • siteSwapOp a b - LinearMap.id := by
  rw [siteSwapOp_eq_pauli hab, smul_smul]
  ext ψ x
  simp

/-- The site swap and Heisenberg spin-exchange operators commute for all
$a, b \in \mathrm{Fin}\,n$. -/
lemma commutatorOp_siteSwapOp_heisenbergSpinOp {n : ℕ} (a b : Fin n) :
    commutatorOp (siteSwapOp a b) (heisenbergSpinOp a b) = 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [heisenbergSpinOp_eq_siteSwapOp hab, commutatorOp_sub_right, commutatorOp_smul_right,
      commutatorOp_self, commutatorOp_id_right, smul_zero, sub_zero]

/-- Minimal quadratic polynomial of the Heisenberg spin-exchange operator: for $a \ne b$,
$H_{a,b}^2 = 3 I - 2 H_{a,b}$. -/
theorem heisenbergSpinOp_mul_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    heisenbergSpinOp a b * heisenbergSpinOp a b =
      (3 : ℂ) • LinearMap.id - (2 : ℂ) • heisenbergSpinOp a b := by
  rw [heisenbergSpinOp_eq_siteSwapOp hab]
  have hmul :
      ((2 : ℂ) • siteSwapOp a b - (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n)) *
        ((2 : ℂ) • siteSwapOp a b - (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n)) =
        (4 : ℂ) • (siteSwapOp a b * siteSwapOp a b) - (4 : ℂ) • siteSwapOp a b +
          LinearMap.id := by
    ext ψ x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.add_apply, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, siteSwapOp_mul_self]
  ext ψ x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_apply_eq_self]
  ring

/-- Composition form of the quadratic identity: for $a \ne b$,
$H_{a,b} \circ H_{a,b} = 3 I - 2 H_{a,b}$. -/
theorem heisenbergSpinOp_comp_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    heisenbergSpinOp a b ∘ₗ heisenbergSpinOp a b =
      (3 : ℂ) • LinearMap.id - (2 : ℂ) • heisenbergSpinOp a b :=
  heisenbergSpinOp_mul_self hab

/-- Sharpness witness for `siteSwapOp_eq_pauli`: when $a = b = 0$ on `QubitSpace 2`,
$\mathrm{SWAP}_{0,0} \ne \frac{1}{2}(I + H_{0,0})$. -/
theorem siteSwapOp_zero_zero_ne_pauli :
    siteSwapOp (0 : Fin 2) 0 ≠
      (1 / 2 : ℂ) • (LinearMap.id + heisenbergSpinOp (0 : Fin 2) 0) := by
  intro h
  have hket := congrArg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket ![false, false])).ofLp ![false, false]) h
  simp only [siteSwapOp_self, heisenbergSpinOp_self, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply,
    ite_true] at hket
  norm_num at hket

/-- Sharpness witness for `heisenbergSpinOp_mul_self`: when $a = b = 0$ on `QubitSpace 2`,
$H_{0,0}^2 = 9 I \ne 3 I - 2 H_{0,0} = -3 I$. -/
theorem heisenbergSpinOp_zero_zero_mul_self_ne :
    heisenbergSpinOp (0 : Fin 2) 0 * heisenbergSpinOp (0 : Fin 2) 0 ≠
      (3 : ℂ) • LinearMap.id - (2 : ℂ) • heisenbergSpinOp (0 : Fin 2) 0 := by
  intro h
  have hket := congrArg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket ![false, false])).ofLp ![false, false]) h
  simp only [heisenbergSpinOp_self, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ket_apply,
    ite_true] at hket
  norm_num at hket

end HeisenbergSpinExchange

section TripletAndSingletEigenstates

/-- For any sites $a, b \in \mathrm{Fin}\,n$ and bitstring $x$,
$|x\rangle + \mathrm{SWAP}_{a,b}|x\rangle$ is a $+1$ eigenvector of `siteSwapOp a b`. -/
lemma siteSwapOp_ket_add_eq {n : ℕ} (a b : Fin n) (x : Fin n → Bool) :
    siteSwapOp a b (ket x + siteSwapOp a b (ket x)) = ket x + siteSwapOp a b (ket x) := by
  rw [map_add, siteSwapOp_apply_siteSwapOp, add_comm]

/-- For any sites $a, b \in \mathrm{Fin}\,n$ and bitstring $x$,
$|x\rangle - \mathrm{SWAP}_{a,b}|x\rangle$ is a $-1$ eigenvector of `siteSwapOp a b`. -/
lemma siteSwapOp_ket_sub_eq {n : ℕ} (a b : Fin n) (x : Fin n → Bool) :
    siteSwapOp a b (ket x - siteSwapOp a b (ket x)) = -(ket x - siteSwapOp a b (ket x)) := by
  rw [map_sub, siteSwapOp_apply_siteSwapOp, neg_sub]

/-- For distinct sites $a \ne b$ and any bitstring $x$,
$|x\rangle + \mathrm{SWAP}_{a,b}|x\rangle$ lies in the $+1$ (triplet) eigenspace of
`heisenbergSpinOp a b`. -/
theorem heisenbergSpinOp_ket_add_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    heisenbergSpinOp a b (ket x + siteSwapOp a b (ket x)) =
      ket x + siteSwapOp a b (ket x) := by
  rw [heisenbergSpinOp_eq_siteSwapOp hab, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, siteSwapOp_ket_add_eq, two_smul, add_sub_cancel_right]

/-- For distinct sites $a \ne b$ and any bitstring $x$,
$|x\rangle - \mathrm{SWAP}_{a,b}|x\rangle$ lies in the $-3$ (singlet) eigenspace of
`heisenbergSpinOp a b`. -/
theorem heisenbergSpinOp_ket_sub_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b) (x : Fin n → Bool) :
    heisenbergSpinOp a b (ket x - siteSwapOp a b (ket x)) =
      (-3 : ℂ) • (ket x - siteSwapOp a b (ket x)) := by
  rw [heisenbergSpinOp_eq_siteSwapOp hab, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, siteSwapOp_ket_sub_eq]
  ext y
  simp
  ring

private lemma swap_zero_one_false_false :
    (fun k : Fin 2 ↦ ![false, false] (Equiv.swap 0 1 k)) = ![false, false] := by
  funext k; fin_cases k <;> rfl

private lemma swap_zero_one_true_true :
    (fun k : Fin 2 ↦ ![true, true] (Equiv.swap 0 1 k)) = ![true, true] := by
  funext k; fin_cases k <;> rfl

private lemma swap_zero_one_false_true :
    (fun k : Fin 2 ↦ ![false, true] (Equiv.swap 0 1 k)) = ![true, false] := by
  funext k; fin_cases k <;> rfl

private lemma swap_zero_one_true_false :
    (fun k : Fin 2 ↦ ![true, false] (Equiv.swap 0 1 k)) = ![false, true] := by
  funext k; fin_cases k <;> rfl

/-- Two-qubit swap action on $|00\rangle$: $\mathrm{SWAP}_{0,1}|00\rangle = |00\rangle$. -/
lemma siteSwapOp_zero_one_ket_false_false :
    siteSwapOp (0 : Fin 2) 1 (ket ![false, false]) = ket ![false, false] := by
  rw [siteSwapOp_ket, swap_zero_one_false_false]

/-- Two-qubit swap action on $|11\rangle$: $\mathrm{SWAP}_{0,1}|11\rangle = |11\rangle$. -/
lemma siteSwapOp_zero_one_ket_true_true :
    siteSwapOp (0 : Fin 2) 1 (ket ![true, true]) = ket ![true, true] := by
  rw [siteSwapOp_ket, swap_zero_one_true_true]

/-- Two-qubit swap action on $|01\rangle$: $\mathrm{SWAP}_{0,1}|01\rangle = |10\rangle$. -/
lemma siteSwapOp_zero_one_ket_false_true :
    siteSwapOp (0 : Fin 2) 1 (ket ![false, true]) = ket ![true, false] := by
  rw [siteSwapOp_ket, swap_zero_one_false_true]

/-- Two-qubit swap action on $|10\rangle$: $\mathrm{SWAP}_{0,1}|10\rangle = |01\rangle$. -/
lemma siteSwapOp_zero_one_ket_true_false :
    siteSwapOp (0 : Fin 2) 1 (ket ![true, false]) = ket ![false, true] := by
  rw [siteSwapOp_ket, swap_zero_one_true_false]

/-- Two-qubit spin-triplet eigenstate $|00\rangle$ has eigenvalue $+1$ for $H_{0,1}$. -/
theorem heisenbergSpinOp_ket_false_false :
    heisenbergSpinOp (0 : Fin 2) 1 (ket ![false, false]) = ket ![false, false] := by
  rw [heisenbergSpinOp_eq_siteSwapOp (by decide : (0 : Fin 2) ≠ 1), LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, siteSwapOp_zero_one_ket_false_false, two_smul,
    add_sub_cancel_right]

/-- Two-qubit spin-triplet eigenstate $|11\rangle$ has eigenvalue $+1$ for $H_{0,1}$. -/
theorem heisenbergSpinOp_ket_true_true :
    heisenbergSpinOp (0 : Fin 2) 1 (ket ![true, true]) = ket ![true, true] := by
  rw [heisenbergSpinOp_eq_siteSwapOp (by decide : (0 : Fin 2) ≠ 1), LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, siteSwapOp_zero_one_ket_true_true, two_smul,
    add_sub_cancel_right]

/-- Two-qubit symmetric spin-triplet eigenstate $|01\rangle + |10\rangle$ has eigenvalue $+1$
for $H_{0,1}$. -/
theorem heisenbergSpinOp_triplet_add :
    heisenbergSpinOp (0 : Fin 2) 1 (ket ![false, true] + ket ![true, false]) =
      ket ![false, true] + ket ![true, false] := by
  simpa [siteSwapOp_zero_one_ket_false_true] using
    heisenbergSpinOp_ket_add_eq (by decide : (0 : Fin 2) ≠ 1) ![false, true]

/-- Two-qubit antisymmetric spin-singlet eigenstate $|01\rangle - |10\rangle$ has eigenvalue
$-3$ for $H_{0,1}$. -/
theorem heisenbergSpinOp_singlet_sub :
    heisenbergSpinOp (0 : Fin 2) 1 (ket ![false, true] - ket ![true, false]) =
      (-3 : ℂ) • (ket ![false, true] - ket ![true, false]) := by
  simpa [siteSwapOp_zero_one_ket_false_true] using
    heisenbergSpinOp_ket_sub_eq (by decide : (0 : Fin 2) ≠ 1) ![false, true]

/-- The normalized two-qubit symmetric spin-triplet Bell state
$|\Psi^+\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |10\rangle) \in \mathrm{QubitSpace}(2)$. -/
noncomputable def twoQubitTripletState : QubitSpace 2 :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false, true] + ket ![true, false])

/-- Definitional expansion of `twoQubitTripletState`. -/
lemma twoQubitTripletState_def :
    twoQubitTripletState =
      ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false, true] + ket ![true, false]) := by
  rfl

/-- The normalized two-qubit antisymmetric spin-singlet Bell state
$|\Psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle) \in \mathrm{QubitSpace}(2)$. -/
noncomputable def twoQubitSingletState : QubitSpace 2 :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false, true] - ket ![true, false])

/-- Definitional expansion of `twoQubitSingletState`. -/
lemma twoQubitSingletState_def :
    twoQubitSingletState =
      ((Real.sqrt 2)⁻¹ : ℂ) • (ket ![false, true] - ket ![true, false]) := by
  rfl

private lemma norm_ket_add_ket_of_ne {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    ‖ket x + ket y‖ = Real.sqrt 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ)]
  simp [norm_ket, inner_ket_of_ne hxy]
  norm_num

private lemma norm_ket_sub_ket_of_ne {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    ‖ket x - ket y‖ = Real.sqrt 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by norm_num), norm_sub_sq (𝕜 := ℂ)]
  simp [norm_ket, inner_ket_of_ne hxy]
  norm_num

/-- The symmetric triplet Bell state `twoQubitTripletState` is a normalized state. -/
theorem isNormalizedState_twoQubitTripletState : IsNormalizedState twoQubitTripletState := by
  rw [isNormalizedState_iff, twoQubitTripletState_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    norm_ket_add_ket_of_ne (by decide : ![false, true] ≠ ![true, false])]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- The antisymmetric singlet Bell state `twoQubitSingletState` is a normalized state. -/
theorem isNormalizedState_twoQubitSingletState : IsNormalizedState twoQubitSingletState := by
  rw [isNormalizedState_iff, twoQubitSingletState_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    norm_ket_sub_ket_of_ne (by decide : ![false, true] ≠ ![true, false])]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Non-vanishing witness for `twoQubitTripletState`. -/
lemma twoQubitTripletState_ne_zero : twoQubitTripletState ≠ 0 :=
  isNormalizedState_twoQubitTripletState.ne_zero

/-- Non-vanishing witness for `twoQubitSingletState`. -/
lemma twoQubitSingletState_ne_zero : twoQubitSingletState ≠ 0 :=
  isNormalizedState_twoQubitSingletState.ne_zero

/-- Orthogonality of the two-qubit triplet and singlet Bell states:
$\langle \Psi^+, \Psi^- \rangle_{\mathbb{C}} = 0$. -/
theorem inner_twoQubitTripletState_twoQubitSingletState :
    ⟪twoQubitTripletState, twoQubitSingletState⟫_ℂ = 0 := by
  rw [twoQubitTripletState_def, twoQubitSingletState_def, inner_smul_left, inner_smul_right]
  have hne : ![false, true] ≠ ![true, false] := by decide
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_ket_self, inner_ket_self,
    inner_ket_of_ne hne, inner_ket_of_ne hne.symm]
  ring

/-- `twoQubitTripletState` is a $+1$ eigenvector of `siteSwapOp 0 1`. -/
theorem siteSwapOp_twoQubitTripletState :
    siteSwapOp (0 : Fin 2) 1 twoQubitTripletState = twoQubitTripletState := by
  rw [twoQubitTripletState_def, map_smul, map_add, siteSwapOp_zero_one_ket_false_true,
    siteSwapOp_zero_one_ket_true_false, add_comm]

/-- `twoQubitSingletState` is a $-1$ eigenvector of `siteSwapOp 0 1`. -/
theorem siteSwapOp_twoQubitSingletState :
    siteSwapOp (0 : Fin 2) 1 twoQubitSingletState = -twoQubitSingletState := by
  rw [twoQubitSingletState_def, map_smul, map_sub, siteSwapOp_zero_one_ket_false_true,
    siteSwapOp_zero_one_ket_true_false, ← smul_neg, neg_sub]

/-- `twoQubitTripletState` is a $+1$ eigenvector of `heisenbergSpinOp 0 1`. -/
theorem heisenbergSpinOp_twoQubitTripletState :
    heisenbergSpinOp (0 : Fin 2) 1 twoQubitTripletState = twoQubitTripletState := by
  rw [twoQubitTripletState_def, map_smul, heisenbergSpinOp_triplet_add]

/-- `twoQubitSingletState` is a $-3$ eigenvector of `heisenbergSpinOp 0 1`. -/
theorem heisenbergSpinOp_twoQubitSingletState :
    heisenbergSpinOp (0 : Fin 2) 1 twoQubitSingletState = (-3 : ℂ) • twoQubitSingletState := by
  rw [twoQubitSingletState_def, map_smul, heisenbergSpinOp_singlet_sub, smul_comm]

/-- Heisenberg exchange energy expectation in the normalized triplet Bell state equals $+1$. -/
theorem expectationValue_heisenbergSpinOp_twoQubitTripletState :
    expectationValue (heisenbergSpinOp (0 : Fin 2) 1) twoQubitTripletState = 1 := by
  rw [expectationValue_apply, heisenbergSpinOp_twoQubitTripletState,
    isNormalizedState_twoQubitTripletState.inner_self_eq_one, Complex.one_re]

/-- Heisenberg exchange energy expectation in the normalized singlet Bell state equals $-3$. -/
theorem expectationValue_heisenbergSpinOp_twoQubitSingletState :
    expectationValue (heisenbergSpinOp (0 : Fin 2) 1) twoQubitSingletState = -3 := by
  rw [expectationValue_apply, heisenbergSpinOp_twoQubitSingletState, inner_smul_right,
    isNormalizedState_twoQubitSingletState.inner_self_eq_one, mul_one]
  norm_num

end TripletAndSingletEigenstates

end QuantumInformation
