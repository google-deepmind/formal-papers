module

public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Quiver.Reachable
public import TauCeti.RepresentationTheory.CharacterTable.External.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Tensor.Power

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.TensorGeneration
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor

/-!
# McKay Quivers and McKay Matrices of Finite Group Representations

For `ρ : Representation k G V`, `Representation.McKayQuiver ρ` has vertices
`TauCeti.irreducibleCharacters k G` and `ρ.mckayMultiplicity χ ψ` arrows `χ ⟶ ψ`, recording the
multiplicity of `ψ` in `ρ ⊗ σ_χ`. All results are proved under standard Lean axioms.

## Main declarations

* `Representation.trivialIrreducibleCharacter`, `Representation.mckayMultiplicity`,
  `Representation.mckayMatrix`: McKay multiplicities, matrices, and character/decomposition APIs.
* `Representation.McKayQuiver`, `Representation.McKayQuiver.quiverEquivOfEquiv`,
  `Representation.McKayQuiver.quiverEquivOfRepEquiv`,
  `Representation.McKayQuiver.quiverEquivCompMulEquiv`: McKay quiver carrier and invariances.
* `Representation.isSymm_mckayMatrix_of_conj_char_eq`,
  `Representation.mckayMultiplicity_self_eq_zero_of_mem_center_neg`: symmetry and looplessness.
* `Representation.McKayQuiver.exists_path_length_eq_iff_mckayMultiplicity_tensorPower_pos`,
  `Representation.connected_underlyingGraph_mcKayQuiver_iff`,
  `Representation.isStronglyConnected_mcKayQuiver_iff`,
  `Representation.isSStronglyConnected_mcKayQuiver_iff`: McKay's connectivity theorems.
* `Representation.externalTensorIrreducibleCharactersEquiv`,
  `Representation.mckayMultiplicity_externalTensor`,
  `Representation.mckayMatrix_externalTensor_submatrix`: external tensor and Kronecker formulas.

## References

* José Luis Cisneros-Molina, Meral Tosun, *McKay quivers of small finite subgroups of
  $GL(2,\mathbb{C})$*, arXiv:2507.23171 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct Matrix
open CategoryTheory
universe u v v' w w₁ w₂ uq

namespace Representation
section General
variable {k : Type u} {G : Type v} {H : Type v'} {V : Type w} {V' : Type w₁}
  [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

private noncomputable def chosenDegree (χ : TauCeti.irreducibleCharacters k G) : ℕ :=
  (TauCeti.mem_irreducibleCharacters_iff.mp χ.property).choose

private noncomputable def chosenRep (χ : TauCeti.irreducibleCharacters k G) :
    Representation k G (Fin (chosenDegree χ) → k) :=
  (TauCeti.mem_irreducibleCharacters_iff.mp χ.property).choose_spec.choose

private instance instIsIrreducibleChosenRep (χ : TauCeti.irreducibleCharacters k G) :
    (chosenRep χ).IsIrreducible :=
  (TauCeti.mem_irreducibleCharacters_iff.mp χ.property).choose_spec.choose_spec.1

private lemma character_chosenRep (χ : TauCeti.irreducibleCharacters k G) :
    (chosenRep χ).character = χ.val :=
  (TauCeti.mem_irreducibleCharacters_iff.mp χ.property).choose_spec.choose_spec.2

@[instance_reducible] private noncomputable def invertibleCardOfCharZero [Finite G] [CharZero k] :
    Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

variable (k G) in
/-- The trivial one-dimensional character `1 : G → k` in `TauCeti.irreducibleCharacters k G`. -/
def trivialIrreducibleCharacter : TauCeti.irreducibleCharacters k G :=
  ⟨1, (funext fun g ↦ by rw [char_trivial, Module.finrank_self, Nat.cast_one]; rfl :
      (Representation.trivial k G k).character = 1) ▸
    TauCeti.character_mem_irreducibleCharacters (Representation.trivial k G k)⟩

@[simp, grind =] theorem coe_trivialIrreducibleCharacter :
    (trivialIrreducibleCharacter k G : G → k) = 1 := by rfl

/-- The **McKay multiplicity** `ρ.mckayMultiplicity χ ψ` of `ψ` inside `ρ ⊗ σ_χ`. -/
noncomputable def mckayMultiplicity (ρ : Representation k G V)
    (χ ψ : TauCeti.irreducibleCharacters k G) : ℕ :=
  Module.finrank k (IntertwiningMap (chosenRep ψ) (ρ.tprod (chosenRep χ)))

/-- The **McKay matrix** of `ρ`, indexed by `TauCeti.irreducibleCharacters k G`. -/
noncomputable def mckayMatrix (ρ : Representation k G V) :
    Matrix (TauCeti.irreducibleCharacters k G) (TauCeti.irreducibleCharacters k G) ℕ :=
  Matrix.of fun χ ψ ↦ ρ.mckayMultiplicity χ ψ

theorem mckayMatrix_def (ρ : Representation k G V) :
    ρ.mckayMatrix = Matrix.of fun χ ψ ↦ ρ.mckayMultiplicity χ ψ := by rfl

@[simp, grind =] theorem mckayMatrix_apply (ρ : Representation k G V)
    (χ ψ : TauCeti.irreducibleCharacters k G) :
    ρ.mckayMatrix χ ψ = ρ.mckayMultiplicity χ ψ := by rfl

/-- Equivalent representations have equal McKay multiplicities. -/
theorem mckayMultiplicity_congr_equiv {ρ : Representation k G V} {ρ' : Representation k G V'}
    (e : ρ.Equiv ρ') (χ ψ : TauCeti.irreducibleCharacters k G) :
    ρ.mckayMultiplicity χ ψ = ρ'.mckayMultiplicity χ ψ :=
  let e' := e.tprod (.refl (chosenRep χ))
  LinearEquiv.finrank_eq
    { toFun f := e'.toIntertwiningMap.comp f, invFun g := e'.symm.toIntertwiningMap.comp g,
      left_inv _ := by ext; simp,
      right_inv _ := by ext; simp,
      map_add' _ _ := by ext; simp,
      map_smul' _ _ := by ext; simp }

/-- Equivalent representations have equal McKay matrices. -/
theorem mckayMatrix_congr_equiv {ρ : Representation k G V} {ρ' : Representation k G V'}
    (e : ρ.Equiv ρ') : ρ.mckayMatrix = ρ'.mckayMatrix :=
  Matrix.ext fun χ ψ ↦ mckayMultiplicity_congr_equiv e χ ψ

/-- Character-sum formula for `ρ.mckayMultiplicity χ ψ` over a `Fintype` group. -/
theorem cast_mckayMultiplicity_eq_sum [Fintype G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (χ ψ : TauCeti.irreducibleCharacters k G) :
    (ρ.mckayMultiplicity χ ψ : k) =
      (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g * χ.val g * ψ.val g⁻¹ := by
  let _ := invertibleCardOfCharZero (k := k) (G := G)
  rw [mckayMultiplicity, ← TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank
    (ρ.tprod (chosenRep χ)) (chosenRep ψ), TauCeti.ClassFunction.characterPairing_ofCharacter]
  simp [char_tensor, character_chosenRep, mul_assoc]

/-- `Fintype`-free finite-sum (`∑ᶠ`) character formula for `ρ.mckayMultiplicity χ ψ`. -/
theorem cast_mckayMultiplicity_eq_finsum [Finite G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (χ ψ : TauCeti.irreducibleCharacters k G) :
    (ρ.mckayMultiplicity χ ψ : k) =
      (Nat.card G : k)⁻¹ * ∑ᶠ g : G, ρ.character g * χ.val g * ψ.val g⁻¹ := by
  let _ := Fintype.ofFinite G; rw [finsum_eq_sum_of_fintype, cast_mckayMultiplicity_eq_sum]

/-- Universe-polymorphic intertwiner-dimension characterization of `ρ.mckayMultiplicity`. -/
theorem mckayMultiplicity_of_isIrreducible [Finite G] [CharZero k] [FiniteDimensional k V]
    {W₁ : Type w₁} {W₂ : Type w₂} [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂] (ρ : Representation k G V)
    (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂) [σ₁.IsIrreducible]
    [σ₂.IsIrreducible] :
    ρ.mckayMultiplicity ⟨σ₁.character, TauCeti.character_mem_irreducibleCharacters σ₁⟩
        ⟨σ₂.character, TauCeti.character_mem_irreducibleCharacters σ₂⟩ =
      Module.finrank k (IntertwiningMap σ₂ (ρ.tprod σ₁)) := by
  let _ := Fintype.ofFinite G; let _ := invertibleCardOfCharZero (k := k) (G := G)
  refine Nat.cast_injective (R := k) ?_; rw [cast_mckayMultiplicity_eq_sum,
    ← TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank (ρ.tprod σ₁) σ₂,
    TauCeti.ClassFunction.characterPairing_ofCharacter]; simp [char_tensor, mul_assoc]

private lemma card_inv_mul_sum_irreducibleCharacters [Fintype G] [IsAlgClosed k] [CharZero k]
    [DecidableEq (TauCeti.irreducibleCharacters k G)] (χ ψ : TauCeti.irreducibleCharacters k G) :
    (Nat.card G : k)⁻¹ * ∑ g : G, χ.val g * ψ.val g⁻¹ = if χ = ψ then 1 else 0 := by
  let _ := invertibleCardOfCharZero (k := k) (G := G)
  have hpair := TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal
    (chosenRep χ) (chosenRep ψ)
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter, character_chosenRep,
    character_chosenRep] at hpair; rw [hpair]; by_cases h : χ = ψ
  · subst h; rw [ite_eq_left ⟨.refl _⟩, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right]; rintro ⟨e⟩
    exact h (Subtype.ext (character_chosenRep χ ▸ character_chosenRep ψ ▸ (char_iso e).symm))

section
variable [Finite G] [IsAlgClosed k] [CharZero k] [FiniteDimensional k V]
private lemma cast_mckayMultiplicity_eq_sum_ite {ι : Type*} (s : Finset ι)
    [DecidableEq (TauCeti.irreducibleCharacters k G)] (ρ : Representation k G V)
    (χ ψ : TauCeti.irreducibleCharacters k G) {c : ι → TauCeti.irreducibleCharacters k G}
    {a : ι → ℕ} (hchar : ∀ g : G, ρ.character g * χ.val g = ∑ l ∈ s, (a l : k) * (c l).val g) :
    (ρ.mckayMultiplicity χ ψ : k) = ∑ l ∈ s, (a l : k) * if c l = ψ then 1 else 0 := by
  let _ := Fintype.ofFinite G; rw [cast_mckayMultiplicity_eq_sum]
  simp_rw [hchar, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← card_inv_mul_sum_irreducibleCharacters (c l) ψ, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

/-- **Character-decomposition evaluation on a `Finset`** of distinct irreducible characters. -/
theorem mckayMultiplicity_eq_of_char_mul_eq_sum {ι : Type*} (s : Finset ι)
    (ρ : Representation k G V) (χ : TauCeti.irreducibleCharacters k G)
    {c : ι → TauCeti.irreducibleCharacters k G} (hc : Set.InjOn c s) {a : ι → ℕ}
    (hchar : ∀ g : G, ρ.character g * χ.val g = ∑ l ∈ s, (a l : k) * (c l).val g) {j : ι}
    (hj : j ∈ s) : ρ.mckayMultiplicity χ (c j) = a j := by
  classical
  refine Nat.cast_injective (R := k) ?_
  rw [cast_mckayMultiplicity_eq_sum_ite s ρ χ (c j) hchar, Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, mul_one]
  · exact fun l hl hlj ↦ by rw [ite_eq_right fun hEq ↦ hlj (hc hl hj hEq), mul_zero]
  · exact fun hj' ↦ (hj' hj).elim

/-- **Vanishing outside a character-decomposition support**. -/
theorem mckayMultiplicity_eq_zero_of_char_mul_eq_sum {ι : Type*} (s : Finset ι)
    (ρ : Representation k G V) (χ ψ : TauCeti.irreducibleCharacters k G)
    {c : ι → TauCeti.irreducibleCharacters k G} {a : ι → ℕ}
    (hchar : ∀ g : G, ρ.character g * χ.val g = ∑ l ∈ s, (a l : k) * (c l).val g)
    (hψ : ∀ l ∈ s, c l ≠ ψ) : ρ.mckayMultiplicity χ ψ = 0 := by
  classical
  refine Nat.cast_injective (R := k) ?_
  rw [cast_mckayMultiplicity_eq_sum_ite s ρ χ ψ hchar, Nat.cast_zero]
  exact Finset.sum_eq_zero fun l hl ↦ by rw [ite_eq_right (hψ l hl), mul_zero]

/-- **Character-decomposition evaluation along an enumeration** of irreducible characters. -/
theorem mckayMultiplicity_eq_of_equiv {ι : Type*} [Fintype ι] (ρ : Representation k G V)
    (e : ι ≃ TauCeti.irreducibleCharacters k G) {i : ι} {a : ι → ℕ}
    (hchar : ρ.character * (e i).val = ∑ j : ι, (a j : k) • (e j).val) (j : ι) :
    ρ.mckayMultiplicity (e i) (e j) = a j :=
  mckayMultiplicity_eq_of_char_mul_eq_sum Finset.univ ρ (e i) e.injective.injOn
    (fun g ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hchar g)
    (Finset.mem_univ j)

/-- **Character-decomposition evaluation for pairwise inequivalent irreducibles**. -/
theorem mckayMultiplicity_tprod_eq_of_pairwise {ι : Type*} {W₁ : Type w₁} {U : ι → Type w₂}
    [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [∀ l, AddCommGroup (U l)] [∀ l, Module k (U l)] [∀ l, FiniteDimensional k (U l)]
    (s : Finset ι) (ρ : Representation k G V) (σ₁ : Representation k G W₁) [σ₁.IsIrreducible]
    (τ : ∀ l, Representation k G (U l)) [∀ l, (τ l).IsIrreducible]
    (hpair : Pairwise fun l₁ l₂ ↦ IsEmpty ((τ l₁).Equiv (τ l₂))) {a : ι → ℕ}
    (hchar : (ρ.tprod σ₁).character = ∑ l ∈ s, a l • (τ l).character) {j : ι} (hj : j ∈ s) :
    ρ.mckayMultiplicity ⟨σ₁.character, TauCeti.character_mem_irreducibleCharacters σ₁⟩
        ⟨(τ j).character, TauCeti.character_mem_irreducibleCharacters (τ j)⟩ = a j := by
  let c (l) : TauCeti.irreducibleCharacters k G :=
    ⟨(τ l).character, TauCeti.character_mem_irreducibleCharacters (τ l)⟩
  have hc : Function.Injective c := fun l₁ l₂ hEq ↦ by
    by_contra hne; exact (hpair hne).false
      (nonempty_equiv_of_character_eq (τ l₁) (τ l₂) (congrArg Subtype.val hEq)).some
  refine mckayMultiplicity_eq_of_char_mul_eq_sum s ρ _ hc.injOn (fun g ↦ ?_) hj
  have hg := congrFun (char_tensor ρ σ₁ ▸ hchar) g
  simp only [Pi.mul_apply, Finset.sum_apply, nsmul_eq_mul] at hg; exact hg

/-- **Full McKay matrix identification from a character table**. -/
theorem mckayMatrix_submatrix_eq_of_char_mul_eq_sum {ι : Type*} [Fintype ι]
    (ρ : Representation k G V) (e : ι ≃ TauCeti.irreducibleCharacters k G) (M : Matrix ι ι ℕ)
    (hM : ∀ (i : ι) (g : G), ρ.character g * (e i).val g = ∑ j : ι, (M i j : k) * (e j).val g) :
    ρ.mckayMatrix.submatrix e e = M :=
  Matrix.ext fun i j ↦ mckayMultiplicity_eq_of_char_mul_eq_sum Finset.univ ρ (e i)
    e.injective.injOn (hM i) (Finset.mem_univ j)
end

private lemma comp_mem_irreducibleCharacters {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (χ : TauCeti.irreducibleCharacters k G₂) :
    χ.val ∘ φ ∈ TauCeti.irreducibleCharacters k G₁ := by
  let σ' : Representation k G₁ (Fin (chosenDegree χ) → k) := (chosenRep χ).comp φ.toMonoidHom
  have : Nontrivial (Fin (chosenDegree χ) → k) := (instIsIrreducibleChosenRep χ).nontrivial
  have : σ'.IsIrreducible := ⟨fun P ↦ by
    let P' : Subrepresentation (chosenRep χ) :=
      ⟨P.toSubmodule, fun g {_} hw ↦ by simpa [σ'] using P.apply_mem_toSubmodule (φ.symm g) hw⟩
    rcases eq_bot_or_eq_top P' with h | h <;> [left; right] <;>
      exact Subrepresentation.ext (by simpa using congrArg Subrepresentation.toSubmodule h)⟩
  exact (funext fun h ↦ congrFun (character_chosenRep χ) (φ h) : σ'.character = χ.val ∘ φ) ▸
    TauCeti.character_mem_irreducibleCharacters σ'

variable (k) in
/-- Equivalence of irreducible character sets induced by a group isomorphism `φ : H ≃* G`. -/
def irreducibleCharactersCompMulEquiv (φ : H ≃* G) :
    TauCeti.irreducibleCharacters k G ≃ TauCeti.irreducibleCharacters k H :=
  ⟨fun χ ↦ ⟨χ.val ∘ φ, comp_mem_irreducibleCharacters φ χ⟩,
    fun ψ ↦ ⟨ψ.val ∘ φ.symm, comp_mem_irreducibleCharacters φ.symm ψ⟩,
    fun _ ↦ Subtype.ext (funext fun _ ↦ by simp), fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩

@[simp, grind =] theorem coe_irreducibleCharactersCompMulEquiv_apply (φ : H ≃* G)
    (χ : TauCeti.irreducibleCharacters k G) (h : H) :
    (irreducibleCharactersCompMulEquiv k φ χ).val h = χ.val (φ h) := by rfl

@[simp, grind =] theorem coe_irreducibleCharactersCompMulEquiv_symm_apply (φ : H ≃* G)
    (ψ : TauCeti.irreducibleCharacters k H) (g : G) :
    ((irreducibleCharactersCompMulEquiv k φ).symm ψ).val g = ψ.val (φ.symm g) := by rfl

/-- Restriction along a group isomorphism `φ : H ≃* G` preserves McKay multiplicities. -/
theorem mckayMultiplicity_comp_mulEquiv [Finite G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (φ : H ≃* G) (χ ψ : TauCeti.irreducibleCharacters k G) :
    mckayMultiplicity (ρ.comp φ.toMonoidHom) (irreducibleCharactersCompMulEquiv k φ χ)
        (irreducibleCharactersCompMulEquiv k φ ψ) = ρ.mckayMultiplicity χ ψ := by
  have : Finite H := Finite.of_equiv G φ.symm.toEquiv
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; refine Nat.cast_injective (R := k) ?_
  rw [cast_mckayMultiplicity_eq_sum, cast_mckayMultiplicity_eq_sum, Nat.card_congr φ.toEquiv]
  congr 1; refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
    (φ.toEquiv.sum_comp fun g ↦ ρ.character g * χ.val g * ψ.val g⁻¹)
  change ρ.character (φ h) * χ.val (φ h) * ψ.val (φ h⁻¹) = _; rw [map_inv]; rfl
end General

/-- The **McKay quiver** of `ρ : Representation k G V` on `TauCeti.irreducibleCharacters k G`. -/
@[ext] structure McKayQuiver {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Type (max u v) where
  /-- Underlying irreducible character corresponding to a McKay quiver vertex. -/
  char : TauCeti.irreducibleCharacters k G

namespace McKayQuiver
section Carrier
variable {k : Type u} {G : Type v} {H : Type v'} {V : Type w} {V' : Type w₁}
  [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- Distinguished vertex of `McKayQuiver ρ` corresponding to the trivial character `1 : G → k`. -/
def trivialVertex (ρ : Representation k G V) : McKayQuiver ρ := ⟨trivialIrreducibleCharacter k G⟩

@[simp, grind =] theorem char_trivialVertex (ρ : Representation k G V) :
    (trivialVertex ρ).char = trivialIrreducibleCharacter k G := by rfl

/-- `McKayQuiver ρ` is inhabited by `trivialVertex ρ`. -/
instance instInhabited (ρ : Representation k G V) : Inhabited (McKayQuiver ρ) := ⟨trivialVertex ρ⟩

/-- Canonical vertex equivalence from `McKayQuiver ρ` to `TauCeti.irreducibleCharacters k G`. -/
def equivIrreducibleCharacters (ρ : Representation k G V) :
    McKayQuiver ρ ≃ TauCeti.irreducibleCharacters k G := ⟨char, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivIrreducibleCharacters_apply (ρ : Representation k G V)
    (u : McKayQuiver ρ) : equivIrreducibleCharacters ρ u = u.char := by rfl

@[simp, grind =] theorem equivIrreducibleCharacters_symm_apply (ρ : Representation k G V)
    (χ : TauCeti.irreducibleCharacters k G) :
    (equivIrreducibleCharacters ρ).symm χ = ⟨χ⟩ := by rfl

/-- `McKayQuiver ρ` is finite when `G` is finite, `k` is algebraically closed, and `|G| ∈ kˣ`. -/
instance instFiniteOfInvertible [Finite G] [IsAlgClosed k] [Invertible (Nat.card G : k)]
    (ρ : Representation k G V) : Finite (McKayQuiver ρ) :=
  Finite.of_equiv _ (equivIrreducibleCharacters ρ).symm

/-- `McKayQuiver ρ` is finite over any algebraically closed field of characteristic zero. -/
instance instFinite [Finite G] [IsAlgClosed k] [CharZero k]
    (ρ : Representation k G V) : Finite (McKayQuiver ρ) := by
  let _ := invertibleCardOfCharZero (k := k) (G := G); exact inferInstance

/-- Quiver structure on `McKayQuiver ρ` with `Fin (ρ.mckayMultiplicity u.char v.char)` arrows. -/
noncomputable instance instQuiver (ρ : Representation k G V) : Quiver.{0} (McKayQuiver ρ) :=
  ⟨fun u v ↦ Fin (ρ.mckayMultiplicity u.char v.char)⟩

theorem hom_def (ρ : Representation k G V) (u v : McKayQuiver ρ) :
    (u ⟶ v) = Fin (ρ.mckayMultiplicity u.char v.char) := by rfl

@[simp, grind =] theorem nonempty_hom_iff (ρ : Representation k G V) (u v : McKayQuiver ρ) :
    Nonempty (u ⟶ v) ↔ 0 < ρ.mckayMultiplicity u.char v.char := Fin.pos_iff_nonempty.symm

@[simp, grind =] theorem card_hom (ρ : Representation k G V) (u v : McKayQuiver ρ) :
    Nat.card (u ⟶ v) = ρ.mckayMultiplicity u.char v.char := Nat.card_fin _

/-- Build `Quiver.Equiv (McKayQuiver ρ) ι` from vertex and arrow-multiplicity equivalences. -/
noncomputable def quiverEquivOfEquiv {ι : Type*} [Quiver.{uq} ι] (ρ : Representation k G V)
    (e : ι ≃ TauCeti.irreducibleCharacters k G)
    (hHom : ∀ i j : ι, (i ⟶ j) ≃ Fin (ρ.mckayMultiplicity (e i) (e j))) :
    Quiver.Equiv (McKayQuiver ρ) ι :=
  ⟨(equivIrreducibleCharacters ρ).trans e.symm,
    fun {u v} ↦ (finCongr (by simp)).trans (hHom (e.symm u.char) (e.symm v.char)).symm⟩

/-- Canonical `Quiver.Equiv (McKayQuiver ρ) (McKayQuiver ρ')` induced by `ρ.Equiv ρ'`. -/
noncomputable def quiverEquivOfRepEquiv {ρ : Representation k G V} {ρ' : Representation k G V'}
    (e : ρ.Equiv ρ') : Quiver.Equiv (McKayQuiver ρ) (McKayQuiver ρ') :=
  quiverEquivOfEquiv ρ (equivIrreducibleCharacters ρ') fun u v ↦
    finCongr (mckayMultiplicity_congr_equiv e.symm u.char v.char)

/-- Canonical `Quiver.Equiv (McKayQuiver (ρ.comp φ.toMonoidHom)) (McKayQuiver ρ)` for `H ≃* G`. -/
noncomputable def quiverEquivCompMulEquiv [Finite G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (φ : H ≃* G) :
    Quiver.Equiv (McKayQuiver (ρ.comp φ.toMonoidHom)) (McKayQuiver ρ) :=
  quiverEquivOfEquiv (ρ.comp φ.toMonoidHom)
    ((equivIrreducibleCharacters ρ).trans (irreducibleCharactersCompMulEquiv k φ))
    fun u v ↦ finCongr (mckayMultiplicity_comp_mulEquiv ρ φ u.char v.char).symm

/-- Connectedness of the underlying graph of `McKayQuiver ρ` via `WeaklyConnectedComponent`. -/
theorem connected_underlyingGraph_iff_subsingleton_weaklyConnectedComponent
    (ρ : Representation k G V) :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Connected ↔
      Subsingleton (Quiver.WeaklyConnectedComponent (McKayQuiver ρ)) :=
  ⟨fun hconn ↦ ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun u v ↦
      TauCeti.Quiver.weaklyConnectedComponent_mk_eq_mk_iff.mpr (hconn u v)⟩,
    fun hsub ↦ ⟨fun u v ↦ TauCeti.Quiver.weaklyConnectedComponent_mk_eq_mk_iff.mp
      (hsub.elim (Quiver.WeaklyConnectedComponent.mk u) (Quiver.WeaklyConnectedComponent.mk v))⟩⟩
end Carrier
end McKayQuiver

section SymmetryLooplessAndConnectivity
variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- If `ρ.character g⁻¹ = ρ.character g` for all `g`, then McKay multiplicities are symmetric. -/
theorem mckayMultiplicity_symm_of_char_inv_eq [Finite G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (hchar : ∀ g : G, ρ.character g⁻¹ = ρ.character g)
    (χ ψ : TauCeti.irreducibleCharacters k G) :
    ρ.mckayMultiplicity χ ψ = ρ.mckayMultiplicity ψ χ := by
  let _ := Fintype.ofFinite G; refine Nat.cast_injective (R := k) ?_
  rw [cast_mckayMultiplicity_eq_sum, cast_mckayMultiplicity_eq_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by
    simp only [Equiv.inv_apply, inv_inv, hchar g]; ring

/-- If `ρ.character g⁻¹ = ρ.character g` for all `g : G`, then `ρ.mckayMatrix` is symmetric. -/
theorem isSymm_mckayMatrix_of_char_inv_eq [Finite G] [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (hchar : ∀ g : G, ρ.character g⁻¹ = ρ.character g) :
    ρ.mckayMatrix.IsSymm :=
  Matrix.IsSymm.ext fun χ ψ ↦ mckayMultiplicity_symm_of_char_inv_eq ρ hchar ψ χ

/-- **Schur central-sign looplessness** when `z ∈ Subgroup.center G` acts as `-1` and `2 ≠ 0`. -/
theorem mckayMultiplicity_self_eq_zero_of_mem_center_neg [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (ρ : Representation k G V) {z : G} (hz : z ∈ Subgroup.center G)
    (hρz : ∀ v : V, ρ z v = -v) (χ : TauCeti.irreducibleCharacters k G) :
    ρ.mckayMultiplicity χ χ = 0 := by
  let σ := chosenRep χ
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul (ρ := σ) (σ z) fun g w ↦ by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
      ← Subgroup.mem_center_iff.mp hz g, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have : Nontrivial (Fin (chosenDegree χ) → k) := (instIsIrreducibleChosenRep χ).nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : Fin (chosenDegree χ) → k)
    have hzw : σ z⁻¹ (σ z w) = w := by rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, LinearMap.id_apply]
    exact hw (by simpa [hc w, h0] using hzw.symm)
  have htprod : (ρ.tprod σ) z = (-c) • LinearMap.id := TensorProduct.ext' fun v w ↦ by
    simp [tprod_apply, hρz v, hc w, neg_smul, TensorProduct.tmul_smul, TensorProduct.neg_tmul]
  have : Subsingleton (IntertwiningMap σ (ρ.tprod σ)) := ⟨fun f₁ f₂ ↦ by
    suffices ∀ f : IntertwiningMap σ (ρ.tprod σ), f = 0 by rw [this f₁, this f₂]
    intro f; refine IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
    have hfw : c • f w = (-c) • f w :=
      ((map_smul f c w).symm.trans (congrArg f (hc w).symm)).trans
        ((LinearMap.congr_fun (f.isIntertwining' z) w).trans (LinearMap.congr_fun htprod (f w)))
    have hsum : ((2 : k) * c) • f w = 0 := by
      rw [two_mul, add_smul]; conv_lhs => enter [1]; rw [hfw]
      rw [neg_smul, neg_add_cancel]
    exact (smul_eq_zero.mp hsum).resolve_left (mul_ne_zero h2 hc0)⟩
  exact Module.finrank_zero_of_subsingleton

/-- Every vertex of `McKayQuiver ρ` has no self-loops when a central element acts by `-1`. -/
theorem McKayQuiver.isEmpty_hom_self_of_mem_center_neg [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (ρ : Representation k G V) {z : G} (hz : z ∈ Subgroup.center G)
    (hρz : ∀ v : V, ρ z v = -v) (u : McKayQuiver ρ) : IsEmpty (u ⟶ u) :=
  (McKayQuiver.hom_def ρ u u).symm ▸
    mckayMultiplicity_self_eq_zero_of_mem_center_neg h2 ρ hz hρz u.char ▸ Fin.isEmpty

private lemma ker_eq_of_equiv {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂] {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e : σ₁.Equiv σ₂) : σ₁.ker = σ₂.ker := by
  ext x; have hex (v : W₁) : e (σ₁ x v) = σ₂ x (e v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' x) v
  simp only [MonoidHom.mem_ker, Module.End.one_eq_id, LinearMap.ext_iff, LinearMap.id_apply]
  refine ⟨fun h w ↦ ?_, fun h v ↦ e.injective ((hex v).trans (h (e v)))⟩
  have hw := congrArg e (h (e.symm w)); rwa [hex (e.symm w), e.apply_symm_apply] at hw

private lemma ker_le_chosenRep_of_mckayMultiplicity_pos [FiniteDimensional k V]
    (ρ : Representation k G V) {χ ψ : TauCeti.irreducibleCharacters k G}
    (hpos : 0 < ρ.mckayMultiplicity χ ψ) (hχ : ρ.ker ≤ (chosenRep χ).ker) :
    ρ.ker ≤ (chosenRep ψ).ker := by
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, f u₀ ≠ 0 := by
    by_contra! hall; exact hf (IntertwiningMap.ext (LinearMap.ext hall))
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp <|
    congrArg Subrepresentation.toSubmodule <| (eq_bot_or_eq_top f.ker).resolve_right fun htop ↦
      hu₀ (show u₀ ∈ f.ker.toSubmodule by rw [htop, Subrepresentation.toSubmodule_top]; trivial)
  let invSub : Subrepresentation (chosenRep ψ) :=
    { toSubmodule := { carrier := {w | ∀ x ∈ ρ.ker, chosenRep ψ x w = w}
                       add_mem' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
                       zero_mem' _ _ := map_zero _
                       smul_mem' c {w} hw x hx := by simp [hw x hx] }
      apply_mem_toSubmodule g {w} hw x hx := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
          show x * g = g * (g⁻¹ * x * g) by group, map_mul, Module.End.mul_eq_comp,
          LinearMap.comp_apply, hw _ (Subgroup.Normal.conj_mem' inferInstance x hx g)] }
  have hu_inv : u₀ ∈ invSub.toSubmodule := fun x hx ↦ hinj <| by
    have ht : (ρ.tprod (chosenRep χ)) x = LinearMap.id := TensorProduct.ext' fun v w ↦ by
      rw [tprod_apply, TensorProduct.map_tmul, MonoidHom.mem_ker.mp hx,
        MonoidHom.mem_ker.mp (hχ hx)]; rfl
    exact (LinearMap.congr_fun (f.isIntertwining' x) u₀).trans (LinearMap.congr_fun ht (f u₀))
  have htop := (eq_bot_or_eq_top invSub).resolve_left fun hbot ↦ hu₀ <| by
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hu_inv; simp [hu_inv]
  intro x hx; rw [MonoidHom.mem_ker, Module.End.one_eq_id]; refine LinearMap.ext fun w ↦ ?_
  have hw : w ∈ invSub.toSubmodule := by rw [htop, Subrepresentation.toSubmodule_top]; trivial
  exact hw x hx

section
variable [IsAlgClosed k] [CharZero k] [Finite G] [FiniteDimensional k V]
private lemma mckayMultiplicity_tensorPower_succ (ρ : Representation k G V)
    (χ ψ : TauCeti.irreducibleCharacters k G) (n : ℕ) :
    (ρ.tensorPower (n + 1)).mckayMultiplicity χ ψ =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (ρ.tensorPower n).mckayMultiplicity χ (TauCeti.finEquivIrreducibleCharacters k G i) *
          ρ.mckayMultiplicity (TauCeti.finEquivIrreducibleCharacters k G i) ψ := by
  let _ := Fintype.ofFinite G; let _ := invertibleCardOfCharZero (k := k) (G := G)
  let e := TauCeti.finEquivIrreducibleCharacters k G; refine Nat.cast_injective (R := k) ?_
  have hexp := TauCeti.ClassFunction.sum_characterPairing_smul_ofCharacter
    (TauCeti.irreducibleRepresentation k)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k) (Nat.card_fin _)
    (TauCeti.ClassFunction.ofCharacter ((ρ.tensorPower n).tprod (chosenRep χ)))
  have hcoeff (i) : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i))
      (TauCeti.ClassFunction.ofCharacter ((ρ.tensorPower n).tprod (chosenRep χ))) =
      ((ρ.tensorPower n).mckayMultiplicity χ (e i) : k) := by
    rw [TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofCharacter, cast_mckayMultiplicity_eq_sum]
    simp [e, char_tensor, character_chosenRep, mul_assoc]
  have hpt (g : G) : ρ.character g ^ n * χ.val g =
      ∑ i, ((ρ.tensorPower n).mckayMultiplicity χ (e i) : k) * (e i).val g := by
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, TauCeti.ClassFunction.ofCharacter_apply, char_tensor, Pi.mul_apply,
      char_tensorPower, character_chosenRep, hcoeff, TauCeti.character_irreducibleRepresentation,
      ← TauCeti.coe_finEquivIrreducibleCharacters_apply]
      using congrFun (congrArg Subtype.val hexp.symm) g
  rw [cast_mckayMultiplicity_eq_sum (ρ.tensorPower (n + 1)), Nat.cast_sum]
  simp_rw [Nat.cast_mul, cast_mckayMultiplicity_eq_sum ρ, Finset.mul_sum]
  rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [char_tensorPower, pow_succ, show (Nat.card G : k)⁻¹ *
    (ρ.character g ^ n * ρ.character g * χ.val g * ψ.val g⁻¹) =
      (Nat.card G : k)⁻¹ * (ρ.character g * (ρ.character g ^ n * χ.val g) * ψ.val g⁻¹) by ring,
    hpt g, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Tensor-power path criterion**: a path of length `n` exists iff multiplicity is positive. -/
theorem McKayQuiver.exists_path_length_eq_iff_mckayMultiplicity_tensorPower_pos
    (ρ : Representation k G V) (u v : McKayQuiver ρ) (n : ℕ) :
    (∃ p : Quiver.Path u v, p.length = n) ↔
      0 < (ρ.tensorPower n).mckayMultiplicity u.char v.char := by
  induction n generalizing v with
  | zero =>
    let _ := Fintype.ofFinite G; classical
    have h0 : ((ρ.tensorPower 0).mckayMultiplicity u.char v.char : k) =
        if u.char = v.char then 1 else 0 := by
      rw [cast_mckayMultiplicity_eq_sum]
      simpa [char_tensorPower] using card_inv_mul_sum_irreducibleCharacters u.char v.char
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hpos ↦ ?_⟩
    · obtain rfl : u = v := Quiver.Path.eq_of_length_zero p hp; rw [ite_eq_left rfl] at h0
      exact Nat.cast_injective (R := k) (h0.trans Nat.cast_one.symm) ▸ Nat.zero_lt_one
    · by_contra hne
      have huv : u.char ≠ v.char := fun hEq ↦ by
        obtain rfl : u = v := McKayQuiver.ext hEq; exact hne ⟨.nil, rfl⟩
      rw [ite_eq_right huv] at h0
      exact hpos.ne' (Nat.cast_injective (R := k) (h0.trans Nat.cast_zero.symm))
  | succ n ih =>
    rw [mckayMultiplicity_tensorPower_succ]
    let e := TauCeti.finEquivIrreducibleCharacters k G; refine ⟨?_, fun hpos ↦ ?_⟩
    · rintro ⟨p, hp⟩; cases p with
      | nil => simp at hp
      | @cons w _ q a =>
        simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hp
        have hi : e (e.symm w.char) = w.char := e.apply_symm_apply w.char
        exact lt_of_lt_of_le
          (Nat.mul_pos (hi.symm ▸ (ih w).mp ⟨q, hp⟩)
            (hi.symm ▸ (McKayQuiver.nonempty_hom_iff ρ w v).mp ⟨a⟩))
          (Finset.single_le_sum (f := fun i ↦ (ρ.tensorPower n).mckayMultiplicity u.char (e i) *
            ρ.mckayMultiplicity (e i) v.char) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (e.symm w.char)))
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      obtain ⟨q, hq⟩ := (ih ⟨e i⟩).mpr (Nat.pos_of_ne_zero (left_ne_zero_of_mul hi))
      obtain ⟨a⟩ := (McKayQuiver.nonempty_hom_iff ρ ⟨e i⟩ v).mpr
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hi))
      exact ⟨q.cons a, by simp [hq]⟩

/-- **Connectedness implies faithfulness** over any algebraically closed field of char zero. -/
theorem injective_of_connected_underlyingGraph_mcKayQuiver (ρ : Representation k G V)
    (hconn : (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Connected) :
    Function.Injective ρ := by
  let _ := Fintype.ofFinite G; let _ := invertibleCardOfCharZero (k := k) (G := G)
  let ρ' := ρ.prod ρ.dual
  have hmul (χ ψ) : ρ'.mckayMultiplicity χ ψ =
      ρ.mckayMultiplicity χ ψ + ρ.mckayMultiplicity ψ χ := by
    refine Nat.cast_injective (R := k) ?_; rw [cast_mckayMultiplicity_eq_sum, Nat.cast_add,
      cast_mckayMultiplicity_eq_sum, cast_mckayMultiplicity_eq_sum]
    have hdual : ∑ g : G, ρ.character g⁻¹ * χ.val g * ψ.val g⁻¹ =
        ∑ g : G, ρ.character g * ψ.val g * χ.val g⁻¹ :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp only [Equiv.inv_apply, inv_inv]; ring
    simp only [ρ', char_prod, char_dual, add_mul, Finset.sum_add_distrib, hdual, mul_add]
  have hker_le : ρ.ker ≤ ρ'.ker := fun x hx ↦ by
    have hx' : ρ x⁻¹ = 1 := MonoidHom.mem_ker.mp (ρ.ker.inv_mem hx)
    rw [MonoidHom.mem_ker, Module.End.one_eq_id]
    refine LinearMap.ext fun ⟨v, φ⟩ ↦ Prod.ext (by simp [ρ', MonoidHom.mem_ker.mp hx,
      Module.End.one_eq_id]) (LinearMap.ext fun w ↦ by simp [ρ', dual_apply,
      Module.Dual.transpose_apply, hx', Module.End.one_eq_id])
  have htriv : ρ'.ker ≤ (chosenRep (McKayQuiver.trivialVertex ρ).char).ker := by
    obtain ⟨e⟩ := nonempty_equiv_of_character_eq
      (chosenRep (McKayQuiver.trivialVertex ρ).char) (Representation.trivial k G k) (funext
        fun g ↦ by rw [character_chosenRep, McKayQuiver.char_trivialVertex,
          coe_trivialIrreducibleCharacter, Pi.one_apply, char_trivial, Module.finrank_self,
          Nat.cast_one])
    rw [ker_eq_of_equiv e]; intro x _; rw [MonoidHom.mem_ker]; ext; simp [Module.End.one_eq_id]
  have hwalk {u v : McKayQuiver ρ}
      (hr : (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Reachable u v) :
      ρ'.ker ≤ (chosenRep u.char).ker → ρ'.ker ≤ (chosenRep v.char).ker := by
    rcases hr with ⟨p⟩; induction p with
    | nil => exact id
    | @cons a b _ hadj _ ih =>
      intro ha; apply ih; apply ker_le_chosenRep_of_mckayMultiplicity_pos ρ' _ ha; rw [hmul]
      rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with h1 | h2
      · exact Nat.add_pos_left ((McKayQuiver.nonempty_hom_iff ρ a b).mp h1) _
      · exact Nat.add_pos_right _ ((McKayQuiver.nonempty_hom_iff ρ b a).mp h2)
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  have hcol := TauCeti.card_conjClass_mul_sum_characterTable_mul_characterTable_inv (k := k) g 1
  have htab (i : Fin (Nat.card (ConjClasses G))) :
      TauCeti.characterTable k G i (ConjClasses.mk g) = (TauCeti.characterDegree k i : k) := by
    let v : McKayQuiver ρ := ⟨TauCeti.finEquivIrreducibleCharacters k G i⟩
    have hker := hwalk (hconn (McKayQuiver.trivialVertex ρ) v) htriv (hker_le hg)
    have hv := congrArg (LinearMap.trace k _)
      ((MonoidHom.mem_ker.mp hker).trans (map_one (chosenRep v.char)).symm)
    change (chosenRep v.char).character g = (chosenRep v.char).character 1 at hv
    rw [character_chosenRep] at hv; have h1 := TauCeti.characterTable_one (k := k) (G := G) i
    rw [TauCeti.characterTable_apply] at h1 ⊢; rw [← h1]; simpa [v] using hv
  simp only [inv_one, TauCeti.characterTable_one, htab, ← sq] at hcol
  have hsq : ∑ i : Fin (Nat.card (ConjClasses G)), (TauCeti.characterDegree k i : k) ^ 2 =
      (Nat.card G : k) := by exact_mod_cast TauCeti.sum_characterDegree_sq_eq_card (G := G) k
  rw [hsq] at hcol; by_contra hg1
  have hnconj : ¬ IsConj g 1 := fun hc ↦ by
    rcases isConj_iff.mp hc with ⟨c, hc'⟩; exact hg1 (by simpa using hc')
  rw [ite_eq_right hnconj] at hcol; have hne := Invertible.ne_zero (Nat.card G : k)
  exact mul_ne_zero (ConjClasses.card_carrier_cast_ne_zero (ConjClasses.mk g) hne) hne hcol
end
end SymmetryLooplessAndConnectivity

section Complex
private lemma finrank_linHom_chosenRep_pos {G : Type v} [Group G]
    (χ ψ : TauCeti.irreducibleCharacters ℂ G) :
    0 < Module.finrank ℂ (FDRep.of (Representation.linHom (chosenRep χ) (chosenRep ψ))) := by
  change 0 < Module.finrank ℂ ((Fin (chosenDegree χ) → ℂ) →ₗ[ℂ] (Fin (chosenDegree ψ) → ℂ))
  rw [Module.finrank_linearMap]; exact Nat.mul_pos
    (instIsIrreducibleChosenRep χ).finrank_pos (instIsIrreducibleChosenRep ψ).finrank_pos
variable {G : Type v} {V : Type w} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
private lemma injective_ofShrink {ρ : Representation ℂ G V} (hρ : Function.Injective ρ) :
    Function.Injective (FDRep.ofShrink ρ).ρ := by
  rw [← MonoidHom.ker_eq_bot_iff] at hρ ⊢; rwa [ker_eq_of_equiv (FDRep.ofShrinkEquiv ρ)]

/-- Hermitian character-sum formula for `ρ.mckayMultiplicity χ ψ` over `ℂ`. -/
theorem cast_mckayMultiplicity_complex_eq_sum [Fintype G] (ρ : Representation ℂ G V)
    (χ ψ : TauCeti.irreducibleCharacters ℂ G) :
    (ρ.mckayMultiplicity χ ψ : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * χ.val g * starRingEnd ℂ (ψ.val g) := by
  rw [cast_mckayMultiplicity_eq_sum]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦ by rw [← character_chosenRep ψ, conj_char (chosenRep ψ) g]

/-- `Fintype`-free Hermitian character formula (`∑ᶠ`) for `ρ.mckayMultiplicity χ ψ` over `ℂ`. -/
theorem cast_mckayMultiplicity_complex_eq_finsum [Finite G] (ρ : Representation ℂ G V)
    (χ ψ : TauCeti.irreducibleCharacters ℂ G) :
    (ρ.mckayMultiplicity χ ψ : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, ρ.character g * χ.val g * starRingEnd ℂ (ψ.val g) := by
  let _ := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, cast_mckayMultiplicity_complex_eq_sum]

section
variable [Finite G]
/-- Over `ℂ`, if `starRingEnd ℂ (ρ.character g) = ρ.character g`, McKay multiplicities commute. -/
theorem mckayMultiplicity_symm_of_conj_char_eq (ρ : Representation ℂ G V)
    (hreal : ∀ g : G, starRingEnd ℂ (ρ.character g) = ρ.character g)
    (χ ψ : TauCeti.irreducibleCharacters ℂ G) :
    ρ.mckayMultiplicity χ ψ = ρ.mckayMultiplicity ψ χ :=
  mckayMultiplicity_symm_of_char_inv_eq ρ (fun g ↦ (conj_char ρ g).symm.trans (hreal g)) χ ψ

/-- Over `ℂ`, if `ρ` has a real-valued character, then `ρ.mckayMatrix` is symmetric. -/
theorem isSymm_mckayMatrix_of_conj_char_eq (ρ : Representation ℂ G V)
    (hreal : ∀ g : G, starRingEnd ℂ (ρ.character g) = ρ.character g) :
    ρ.mckayMatrix.IsSymm :=
  Matrix.IsSymm.ext fun χ ψ ↦ mckayMultiplicity_symm_of_conj_char_eq ρ hreal ψ χ

private lemma mckayMultiplicity_tensorPower_eq_finrank_linHom
    (ρ : Representation ℂ G V) (u v : McKayQuiver ρ) (n : ℕ) :
    (ρ.tensorPower n).mckayMultiplicity u.char v.char = Module.finrank ℂ
      (FDRep.of (Representation.linHom (chosenRep u.char) (chosenRep v.char)) ⟶
        (FDRep.ofShrink ρ).tensorPower n) := by
  let _ := Fintype.ofFinite G; let _ := invertibleCardOfCharZero (k := ℂ) (G := G)
  refine Nat.cast_injective (R := ℂ) ?_
  rw [cast_mckayMultiplicity_eq_sum, ← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank,
    TauCeti.ClassFunction.characterPairing_ofFDRep]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [char_tensorPower, FDRep.char_tensorPower, FDRep.character_of, FDRep.character_ofShrink,
    char_linHom, character_chosenRep, mul_assoc]

/-- If `ρ : Representation ℂ G V` is injective, then `McKayQuiver ρ` is strongly connected. -/
theorem isStronglyConnected_mcKayQuiver_of_injective (ρ : Representation ℂ G V)
    (hρ : Function.Injective ρ) : Quiver.IsStronglyConnected (McKayQuiver ρ) := fun u v ↦ by
  obtain ⟨n, _, hn⟩ := FDRep.exists_pos_finrank_hom_tensorPower (FDRep.ofShrink ρ)
    (FDRep.of (Representation.linHom (chosenRep u.char) (chosenRep v.char)))
    (injective_ofShrink hρ) (finrank_linHom_chosenRep_pos u.char v.char)
  rw [← mckayMultiplicity_tensorPower_eq_finrank_linHom ρ u v n] at hn
  exact ⟨((McKayQuiver.exists_path_length_eq_iff_mckayMultiplicity_tensorPower_pos ρ u v n).mpr
    hn).choose⟩

/-- Positive-length strong connectivity of `McKayQuiver ρ` when `ρ` is injective and `V ≠ 0`. -/
theorem isSStronglyConnected_mcKayQuiver_of_injective (ρ : Representation ℂ G V)
    (hρ : Function.Injective ρ) (hd : 0 < Module.finrank ℂ V) :
    Quiver.IsSStronglyConnected (McKayQuiver ρ) := fun u v ↦ by
  obtain ⟨n, hn_pos, _, hn⟩ := FDRep.exists_positive_tensorPower_le_valueCount
    (FDRep.ofShrink ρ) (FDRep.of (Representation.linHom (chosenRep u.char) (chosenRep v.char)))
    (injective_ofShrink hρ) (by simpa using hd) (finrank_linHom_chosenRep_pos u.char v.char)
  rw [← mckayMultiplicity_tensorPower_eq_finrank_linHom ρ u v n] at hn
  obtain ⟨p, hp_len⟩ :=
    (McKayQuiver.exists_path_length_eq_iff_mckayMultiplicity_tensorPower_pos ρ u v n).mpr hn
  exact ⟨p, hp_len ▸ hn_pos⟩

/-- **McKay's connectivity theorem**: the underlying McKay graph is connected iff faithful. -/
theorem connected_underlyingGraph_mcKayQuiver_iff (ρ : Representation ℂ G V) :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Connected ↔ Function.Injective ρ := by
  refine ⟨injective_of_connected_underlyingGraph_mcKayQuiver ρ, fun hρ ↦ ?_⟩
  rw [McKayQuiver.connected_underlyingGraph_iff_subsingleton_weaklyConnectedComponent]
  have hsc := (isStronglyConnected_mcKayQuiver_of_injective ρ hρ).isStronglyConnected_symmetrify
  exact ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun u v ↦
    (Quiver.WeaklyConnectedComponent.eq u v).mpr (hsc u v)⟩

/-- Weak-component formulation of McKay's connectivity theorem. -/
theorem subsingleton_weaklyConnectedComponent_mcKayQuiver_iff (ρ : Representation ℂ G V) :
    Subsingleton (Quiver.WeaklyConnectedComponent (McKayQuiver ρ)) ↔ Function.Injective ρ := by
  rw [← McKayQuiver.connected_underlyingGraph_iff_subsingleton_weaklyConnectedComponent,
    connected_underlyingGraph_mcKayQuiver_iff]

/-- Strong-connectivity formulation of McKay's theorem: `IsStronglyConnected ↔ Injective ρ`. -/
theorem isStronglyConnected_mcKayQuiver_iff (ρ : Representation ℂ G V) :
    Quiver.IsStronglyConnected (McKayQuiver ρ) ↔ Function.Injective ρ :=
  ⟨fun hsc ↦ (subsingleton_weaklyConnectedComponent_mcKayQuiver_iff ρ).mp
    ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun u v ↦
      (Quiver.WeaklyConnectedComponent.eq u v).mpr (hsc.isStronglyConnected_symmetrify u v)⟩,
    isStronglyConnected_mcKayQuiver_of_injective ρ⟩

/-- Positive-length strong connectivity characterization when `0 < Module.finrank ℂ V`. -/
theorem isSStronglyConnected_mcKayQuiver_iff (ρ : Representation ℂ G V)
    (hd : 0 < Module.finrank ℂ V) :
    Quiver.IsSStronglyConnected (McKayQuiver ρ) ↔ Function.Injective ρ :=
  ⟨fun h ↦ (isStronglyConnected_mcKayQuiver_iff ρ).mp h.isStronglyConnected,
    fun hρ ↦ isSStronglyConnected_mcKayQuiver_of_injective ρ hρ hd⟩
end
end Complex

section ExternalTensor
variable {k : Type u} {G : Type v} {H : Type v'} {V : Type w₁} {W : Type w₂}
  [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

variable (k G H) in
/-- **External tensor classification of irreducible characters** on `G × H`. -/
noncomputable def externalTensorIrreducibleCharactersEquiv :
    TauCeti.irreducibleCharacters k G × TauCeti.irreducibleCharacters k H ≃
      TauCeti.irreducibleCharacters k (G × H) :=
  Equiv.ofBijective (fun q ↦ ⟨fun p : G × H ↦ q.1.val p.1 * q.2.val p.2, by
    have := isIrreducible_externalTensor (chosenRep q.1) (chosenRep q.2)
      inferInstance inferInstance
    exact (funext fun p ↦ by rw [char_externalTensor, character_chosenRep, character_chosenRep] :
      ((chosenRep q.1).externalTensor (chosenRep q.2)).character = _) ▸
      TauCeti.character_mem_irreducibleCharacters
        ((chosenRep q.1).externalTensor (chosenRep q.2))⟩) <| by
    let _ := invertibleCardOfCharZero (k := k) (G := G)
    let _ := invertibleCardOfCharZero (k := k) (G := H)
    refine ⟨?_, fun θ ↦ ?_⟩
    · rintro ⟨χ₁, ψ₁⟩ ⟨χ₂, ψ₂⟩ hEq
      have := isIrreducible_externalTensor (chosenRep χ₁) (chosenRep ψ₁)
        inferInstance inferInstance
      have := isIrreducible_externalTensor (chosenRep χ₂) (chosenRep ψ₂)
        inferInstance inferInstance
      obtain ⟨e⟩ := nonempty_equiv_of_character_eq
        ((chosenRep χ₁).externalTensor (chosenRep ψ₁))
        ((chosenRep χ₂).externalTensor (chosenRep ψ₂)) (funext fun p ↦ by
          simpa [char_externalTensor, character_chosenRep] using
            congrFun (congrArg Subtype.val hEq) p)
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := (nonempty_equiv_externalTensor_iff
        (chosenRep χ₁) (chosenRep ψ₁) (chosenRep χ₂) (chosenRep ψ₂)).mp ⟨e⟩
      exact Prod.ext
        (Subtype.ext (character_chosenRep χ₁ ▸ character_chosenRep χ₂ ▸ char_iso e₁))
        (Subtype.ext (character_chosenRep ψ₁ ▸ character_chosenRep ψ₂ ▸ char_iso e₂))
    · obtain ⟨⟨i, j⟩, ⟨e⟩, -⟩ := existsUnique_nonempty_equiv_externalTensor (chosenRep θ)
      refine ⟨(TauCeti.finEquivIrreducibleCharacters k G i,
          TauCeti.finEquivIrreducibleCharacters k H j), Subtype.ext (funext fun p ↦ ?_)⟩
      simpa [char_externalTensor, character_chosenRep] using (congrFun (char_iso e) p).symm

@[simp, grind =] theorem coe_externalTensorIrreducibleCharactersEquiv_apply
    (q : TauCeti.irreducibleCharacters k G × TauCeti.irreducibleCharacters k H) (p : G × H) :
    (externalTensorIrreducibleCharactersEquiv k G H q).val p = q.1.val p.1 * q.2.val p.2 := by rfl

/-- **Multiplicativity of McKay multiplicities under external tensor product**. -/
theorem mckayMultiplicity_externalTensor (ρ : Representation k G V) (σ : Representation k H W)
    (χ₁ χ₂ : TauCeti.irreducibleCharacters k G) (ψ₁ ψ₂ : TauCeti.irreducibleCharacters k H) :
    (ρ.externalTensor σ).mckayMultiplicity
        (externalTensorIrreducibleCharactersEquiv k G H (χ₁, ψ₁))
        (externalTensorIrreducibleCharactersEquiv k G H (χ₂, ψ₂)) =
      ρ.mckayMultiplicity χ₁ χ₂ * σ.mckayMultiplicity ψ₁ ψ₂ := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; refine Nat.cast_injective (R := k) ?_
  rw [cast_mckayMultiplicity_eq_sum, Nat.cast_mul, cast_mckayMultiplicity_eq_sum,
    cast_mckayMultiplicity_eq_sum]
  simp only [Nat.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type, char_externalTensor,
    coe_externalTensorIrreducibleCharactersEquiv_apply, Prod.fst_inv, Prod.snd_inv]
  have hterm (g : G) (h : H) :
      ρ.character g * σ.character h * (χ₁.val g * ψ₁.val h) * (χ₂.val g⁻¹ * ψ₂.val h⁻¹) =
        (ρ.character g * χ₁.val g * χ₂.val g⁻¹) * (σ.character h * ψ₁.val h * ψ₂.val h⁻¹) := by ring
  simp_rw [hterm, ← Finset.sum_mul_sum]; ring

/-- **Kronecker product formula for McKay matrices** along external tensor classification. -/
theorem mckayMatrix_externalTensor_submatrix (ρ : Representation k G V)
    (σ : Representation k H W) :
    (ρ.externalTensor σ).mckayMatrix.submatrix
        (externalTensorIrreducibleCharactersEquiv k G H)
        (externalTensorIrreducibleCharactersEquiv k G H) =
      Matrix.kroneckerMap (· * ·) ρ.mckayMatrix σ.mckayMatrix := by
  ext ⟨χ₁, ψ₁⟩ ⟨χ₂, ψ₂⟩; simp [mckayMultiplicity_externalTensor]
end ExternalTensor

/-- Non-abelian `DihedralGroup 3` witness contrasting `ℂ[D₃]` with the trivial representation. -/
theorem dihedralThree_leftRegular_mcKayQuiver_witness :
    let ρ := Representation.leftRegular ℂ (DihedralGroup 3)
    let τ := Representation.trivial ℂ (DihedralGroup 3) ℂ
    (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Connected ∧
      Quiver.IsSStronglyConnected (McKayQuiver ρ) ∧ ρ.mckayMatrix.IsSymm ∧
      ¬ (TauCeti.Quiver.underlyingGraph (McKayQuiver τ)).Connected := by
  intro ρ τ
  have hinj : Function.Injective ρ := fun g₁ g₂ hg ↦ by
    by_contra hne
    have h1 := LinearMap.congr_fun hg (MonoidAlgebra.single (1 : DihedralGroup 3) (1 : ℂ))
    have h2 := congrArg (fun x : MonoidAlgebra ℂ (DihedralGroup 3) ↦ x.coeff g₁)
      (by simpa [ρ] using h1)
    simp [Ne.symm hne] at h2
  have hreal (g : DihedralGroup 3) : starRingEnd ℂ (ρ.character g) = ρ.character g := by
    rw [TauCeti.char_ofMulAction]; exact map_natCast _ _
  have hnot_inj : ¬ Function.Injective τ :=
    fun htriv ↦ (by decide : (DihedralGroup.r 1 : DihedralGroup 3) ≠ 1) (htriv (by ext; simp [τ]))
  exact ⟨(connected_underlyingGraph_mcKayQuiver_iff ρ).mpr hinj,
    isSStronglyConnected_mcKayQuiver_of_injective ρ hinj Module.finrank_pos,
    isSymm_mckayMatrix_of_conj_char_eq ρ hreal,
    mt (connected_underlyingGraph_mcKayQuiver_iff τ).mp hnot_inj⟩

/-- Central-sign looplessness witness on `ℤˣ` (`C₂ = {±1}`) for the sign representation. -/
theorem unitsInt_sign_mcKayQuiver_loopless_witness :
    let signHom : Representation ℂ ℤˣ ℂ :=
      ⟨⟨fun u ↦ (u : ℤ) • (1 : ℂ →ₗ[ℂ] ℂ), by simp⟩, fun _ _ ↦ by simp [mul_smul]⟩
    (TauCeti.Quiver.underlyingGraph (McKayQuiver signHom)).Connected ∧
      ∀ u : McKayQuiver signHom, IsEmpty (u ⟶ u) := by
  intro signHom
  have hz_center : (-1 : ℤˣ) ∈ Subgroup.center ℤˣ :=
    Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _
  have hz_neg (v : ℂ) : signHom (-1 : ℤˣ) v = -v := by simp [signHom, Module.End.one_eq_id]
  have hinj : Function.Injective signHom := fun u₁ u₂ hab ↦ by
    have hval := LinearMap.congr_fun hab (1 : ℂ)
    simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      Module.End.one_eq_id, LinearMap.id_apply, zsmul_one] at hval
    exact Units.ext (Int.cast_injective hval)
  exact ⟨(connected_underlyingGraph_mcKayQuiver_iff signHom).mpr hinj,
    McKayQuiver.isEmpty_hom_self_of_mem_center_neg two_ne_zero signHom hz_center hz_neg⟩

end Representation
