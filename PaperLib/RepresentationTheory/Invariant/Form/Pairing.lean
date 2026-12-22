module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.RepresentationTheory.InvariantForm

/-!
# Invariant Bilinear Pairings, Dual Intertwiners, and Schur Orthogonality

Given representations `ρ : Representation k G V` and `σ : Representation k G W` of a monoid `G`
over a commutative semiring `k`, a `k`-bilinear pairing `B : V →ₗ[k] W →ₗ[k] k` is
**`(ρ, σ)`-invariant** (`PaperLib.Representation.IsInvariantPairing ρ σ B`) when
`B (ρ g v) (σ g w) = B v w` for all `g : G`, `v : V`, and `w : W`. On the diagonal `V = W` with
`ρ = σ`, this coincides with `TauCeti.Representation.IsInvariantForm ρ B`.

This module develops asymmetric invariant bilinear pairings, functoriality, dual intertwiners over
groups, and Schur orthogonality over fields, together with nontrivial witnesses on `ℚ × ℚ` under
`ℤˣ`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Representation.IsInvariantPairing`, `PaperLib.Representation.invariantPairings`: the
  predicate of `(ρ, σ)`-invariance and the `k`-submodule of invariant bilinear pairings.
* `PaperLib.Representation.invariantPairingsFlipEquiv`: argument-flipping linear equivalence
  between `(ρ, σ)`-invariant and `(σ, ρ)`-invariant pairings.
* `PaperLib.Representation.invariantPairingsPullback`,
  `PaperLib.Representation.invariantPairingsCongr`: contravariant pullback along intertwining maps
  and induced equivalence from representation equivalences.
* `PaperLib.Representation.invariantFormsCongr`,
  `PaperLib.Representation.symmetricInvariantFormsCongr`,
  `PaperLib.Representation.alternatingInvariantFormsCongr`: congruences on submodules of invariant,
  symmetric invariant, and alternating invariant bilinear forms.
* `PaperLib.Representation.IsInvariantPairing.equivDual`,
  `PaperLib.Representation.invariantPairingsEquivIntertwiningMapDual`,
  `PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair`,
  `PaperLib.Representation.IsInvariantPairing.equivDualOfIrreducible`: dual-intertwiner
  identification and contragredient equivalences induced by perfect or irreducible invariant
  pairings.

## Main results

* `PaperLib.Representation.isInvariantPairing_iff`,
  `PaperLib.Representation.IsInvariantPairing.apply`,
  `PaperLib.Representation.isInvariantPairing_self_iff`,
  `PaperLib.Representation.mem_invariantPairings`,
  `PaperLib.Representation.invariantPairings_self_eq`,
  `PaperLib.Representation.isInvariantPairing_zero`,
  `PaperLib.Representation.IsInvariantPairing.add`,
  `PaperLib.Representation.IsInvariantPairing.smul`,
  `PaperLib.Representation.IsInvariantPairing.neg`,
  `PaperLib.Representation.isInvariantPairing_neg_iff`,
  `PaperLib.Representation.IsInvariantPairing.sub`,
  `PaperLib.Representation.isInvariantPairing_trivial`: characterizations, diagonal identification
  with `TauCeti.Representation.invariantForms`, and submodule closure properties.
* `PaperLib.Representation.IsInvariantPairing.flip`,
  `PaperLib.Representation.isInvariantPairing_flip_iff`,
  `PaperLib.Representation.IsInvariantPairing.comp`,
  `PaperLib.Representation.IsInvariantPairing.compl₁₂`,
  `PaperLib.Representation.invariantPairingsPullback_id`,
  `PaperLib.Representation.invariantPairingsPullback_comp`,
  `PaperLib.Representation.isInvariantForm_prod_iff`: functoriality under flipping, restriction,
  intertwiner pullback, and direct sums.
* `PaperLib.Representation.IsInvariantPairing.apply_left`,
  `PaperLib.Representation.IsInvariantPairing.apply_right`,
  `PaperLib.Representation.isInvariantPairing_iff_isIntertwiningMap`,
  `PaperLib.Representation.invariantPairings_eq_invariants_linHom_dual`: contragredient adjointness
  and identification with `G`-invariant dual intertwiners.
* `PaperLib.Representation.IsInvariantPairing.ker_eq_bot`,
  `PaperLib.Representation.IsInvariantPairing.separatingLeft`,
  `PaperLib.Representation.IsInvariantPairing.separatingRight`,
  `PaperLib.Representation.IsInvariantPairing.nondegenerate`,
  `PaperLib.Representation.IsInvariantPairing.isPerfPair`,
  `PaperLib.Representation.IsInvariantPairing.finiteDimensional_left`,
  `PaperLib.Representation.IsInvariantPairing.finrank_eq`,
  `PaperLib.Representation.IsInvariantPairing.eq_zero_of_isEmpty_equiv_dual`,
  `PaperLib.Representation.invariantPairings_eq_bot_of_isEmpty_equiv_dual`,
  `PaperLib.Representation.IsInvariantForm.apply_eq_zero_of_isEmpty_equiv_dual`: Schur orthogonality
  and nondegeneracy for irreducible representations.
* `PaperLib.Representation.exists_nontrivial_isInvariantPairing`,
  `PaperLib.Representation.exists_nontrivial_not_isInvariantPairing`,
  `PaperLib.Representation.exists_nontrivial_orthogonal_irreducible_subrepresentations`: nontrivial
  witnesses on `ℚ × ℚ` under `ℤˣ`.

## References

* William Fulton and Joe Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, Vol. 129, Springer, 2004, `ISBN 0-387-97495-4`, `doi:10.1007/978-1-4612-0979-9`.
* Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics,
  Vol. 42, Springer, 1977, `ISBN 978-0-387-90190-9`, `doi:10.1007/978-1-4684-9458-7`.
* Winfried Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985,
  `doi:10.1007/978-3-642-69971-9`.
* I. Martin Isaacs, *Character Theory of Finite Groups*, American Mathematical Society, 2006,
  `ISBN 9780821842294`, `doi:10.1090/chel/359`.
-/

public section

namespace PaperLib.Representation

open LinearMap (BilinForm)
open _root_.Representation
open TauCeti.Representation

/-! ### Invariant bilinear pairings and the submodule of invariant pairings -/

section Monoid

variable {k G V W : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- A `k`-bilinear map `B : V →ₗ[k] W →ₗ[k] k` is **`(ρ, σ)`-invariant** when simultaneous action by
every `g : G` leaves its values unchanged: `B (ρ g v) (σ g w) = B v w` for all `v` and `w`. -/
def IsInvariantPairing (ρ : Representation k G V) (σ : Representation k G W)
    (B : V →ₗ[k] W →ₗ[k] k) : Prop :=
  ∀ (g : G) (v : V) (w : W), B (ρ g v) (σ g w) = B v w

variable {ρ : Representation k G V} {σ : Representation k G W} {B C : V →ₗ[k] W →ₗ[k] k}

/-- Unfolding formula for `PaperLib.Representation.IsInvariantPairing`. -/
theorem isInvariantPairing_def (ρ : Representation k G V) (σ : Representation k G W)
    (B : V →ₗ[k] W →ₗ[k] k) :
    IsInvariantPairing ρ σ B = ∀ (g : G) (v : V) (w : W), B (ρ g v) (σ g w) = B v w := (rfl)

/-- A bilinear map `B` is `(ρ, σ)`-invariant if and only if `B (ρ g v) (σ g w) = B v w` for all
`g : G`, `v : V`, and `w : W`. -/
theorem isInvariantPairing_iff :
    IsInvariantPairing ρ σ B ↔ ∀ (g : G) (v : V) (w : W), B (ρ g v) (σ g w) = B v w := (Iff.rfl)

/-- A `(ρ, σ)`-invariant pairing takes the same value on `(ρ g v, σ g w)` as on `(v, w)`. -/
@[grind =]
theorem IsInvariantPairing.apply (hB : IsInvariantPairing ρ σ B) (g : G) (v : V) (w : W) :
    B (ρ g v) (σ g w) = B v w := hB g v w

/-- On a single representation `ρ`, `(ρ, ρ)`-invariance coincides with
`TauCeti.Representation.IsInvariantForm ρ`. -/
@[simp, grind =]
theorem isInvariantPairing_self_iff {B : BilinForm k V} :
    IsInvariantPairing ρ ρ B ↔ TauCeti.Representation.IsInvariantForm ρ B :=
  TauCeti.Representation.isInvariantForm_iff.symm

/-- The `k`-submodule of `(ρ, σ)`-invariant bilinear pairings `V →ₗ[k] W →ₗ[k] k`. -/
def invariantPairings (ρ : Representation k G V) (σ : Representation k G W) :
    Submodule k (V →ₗ[k] W →ₗ[k] k) where
  carrier := {B | IsInvariantPairing ρ σ B}
  add_mem' hB hC g v w := by simp only [LinearMap.add_apply, hB.apply g v w, hC.apply g v w]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hB g v w := by simp only [LinearMap.smul_apply, hB.apply g v w]

/-- Carrier set of `PaperLib.Representation.invariantPairings`. -/
theorem invariantPairings_def (ρ : Representation k G V) (σ : Representation k G W) :
    (invariantPairings ρ σ : Set (V →ₗ[k] W →ₗ[k] k)) = {B | IsInvariantPairing ρ σ B} := (rfl)

/-- Membership criterion for `PaperLib.Representation.invariantPairings`. -/
@[simp, grind =]
theorem mem_invariantPairings : B ∈ invariantPairings ρ σ ↔ IsInvariantPairing ρ σ B := (Iff.rfl)

/-- On the diagonal `ρ = σ`, `PaperLib.Representation.invariantPairings ρ ρ` equals
`TauCeti.Representation.invariantForms ρ`. -/
@[simp]
theorem invariantPairings_self_eq (ρ : Representation k G V) :
    invariantPairings ρ ρ = TauCeti.Representation.invariantForms ρ := by
  ext B; simp

/-- The zero bilinear pairing is `(ρ, σ)`-invariant. -/
@[simp]
theorem isInvariantPairing_zero : IsInvariantPairing ρ σ (0 : V →ₗ[k] W →ₗ[k] k) :=
  mem_invariantPairings.mp (invariantPairings ρ σ).zero_mem

/-- The sum of two `(ρ, σ)`-invariant pairings is `(ρ, σ)`-invariant. -/
theorem IsInvariantPairing.add (hB : IsInvariantPairing ρ σ B) (hC : IsInvariantPairing ρ σ C) :
    IsInvariantPairing ρ σ (B + C) :=
  mem_invariantPairings.mp ((invariantPairings ρ σ).add_mem hB hC)

/-- Any scalar multiple of a `(ρ, σ)`-invariant pairing is `(ρ, σ)`-invariant. -/
theorem IsInvariantPairing.smul (c : k) (hB : IsInvariantPairing ρ σ B) :
    IsInvariantPairing ρ σ (c • B) :=
  mem_invariantPairings.mp ((invariantPairings ρ σ).smul_mem c hB)

/-- Every bilinear pairing is invariant for the trivial representations on `V` and `W`. -/
@[simp]
theorem isInvariantPairing_trivial (B : V →ₗ[k] W →ₗ[k] k) :
    IsInvariantPairing (Representation.trivial k G V) (Representation.trivial k G W) B :=
  fun _ _ _ ↦ rfl

/-! ### Flipping, restriction, intertwining pullback, and congruence -/

/-- Flipping the arguments of a `(ρ, σ)`-invariant pairing yields a `(σ, ρ)`-invariant pairing. -/
theorem IsInvariantPairing.flip (hB : IsInvariantPairing ρ σ B) :
    IsInvariantPairing σ ρ B.flip := fun g w v ↦ hB.apply g v w

/-- The flipped pairing `B.flip` is `(σ, ρ)`-invariant if and only if `B` is `(ρ, σ)`-invariant. -/
@[simp]
theorem isInvariantPairing_flip_iff :
    IsInvariantPairing σ ρ B.flip ↔ IsInvariantPairing ρ σ B :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Argument flipping as a `k`-linear equivalence between `(ρ, σ)`-invariant pairings and
`(σ, ρ)`-invariant pairings. -/
def invariantPairingsFlipEquiv (ρ : Representation k G V) (σ : Representation k G W) :
    invariantPairings ρ σ ≃ₗ[k] invariantPairings σ ρ where
  toFun B := ⟨B.val.flip, mem_invariantPairings.mpr (mem_invariantPairings.mp B.property).flip⟩
  invFun C := ⟨C.val.flip, mem_invariantPairings.mpr (mem_invariantPairings.mp C.property).flip⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding formula for `invariantPairingsFlipEquiv`. -/
theorem invariantPairingsFlipEquiv_def (ρ : Representation k G V) (σ : Representation k G W)
    (B : invariantPairings ρ σ) :
    invariantPairingsFlipEquiv ρ σ B =
      ⟨B.val.flip, mem_invariantPairings.mpr (mem_invariantPairings.mp B.property).flip⟩ := (rfl)

/-- The underlying bilinear pairing of `invariantPairingsFlipEquiv ρ σ B` is `B.1.flip`. -/
@[simp, grind =]
theorem invariantPairingsFlipEquiv_apply (ρ : Representation k G V) (σ : Representation k G W)
    (B : invariantPairings ρ σ) :
    ((invariantPairingsFlipEquiv ρ σ B : invariantPairings σ ρ) : W →ₗ[k] V →ₗ[k] k) = B.val.flip :=
  (rfl)

/-- The underlying bilinear pairing of `(invariantPairingsFlipEquiv ρ σ).symm C` is `C.1.flip`. -/
@[simp, grind =]
theorem invariantPairingsFlipEquiv_symm_apply (ρ : Representation k G V) (σ : Representation k G W)
    (C : invariantPairings σ ρ) :
    (((invariantPairingsFlipEquiv ρ σ).symm C : invariantPairings ρ σ) : V →ₗ[k] W →ₗ[k] k) =
      C.val.flip := (rfl)

/-- The inverse of `invariantPairingsFlipEquiv ρ σ` is `invariantPairingsFlipEquiv σ ρ`. -/
theorem invariantPairingsFlipEquiv_symm (ρ : Representation k G V) (σ : Representation k G W) :
    (invariantPairingsFlipEquiv ρ σ).symm = invariantPairingsFlipEquiv σ ρ := (rfl)

/-- Restricting both representations along a monoid homomorphism `f : H →* G` preserves invariance
of pairings. -/
theorem IsInvariantPairing.comp {H : Type*} [Monoid H] (hB : IsInvariantPairing ρ σ B)
    (f : H →* G) : IsInvariantPairing (ρ.comp f) (σ.comp f) B :=
  fun h v w ↦ hB.apply (f h) v w

/-- Precomposing a `(ρ, σ)`-invariant pairing with intertwining maps `φ : ρ' → ρ` and `ψ : σ' → σ`
produces a `(ρ', σ')`-invariant pairing. -/
theorem IsInvariantPairing.compl₁₂ {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (hB : IsInvariantPairing ρ σ B) (φ : IntertwiningMap ρ' ρ) (ψ : IntertwiningMap σ' σ) :
    IsInvariantPairing ρ' σ' (B.compl₁₂ φ.toLinearMap ψ.toLinearMap) := by
  intro g v' w'
  simp only [LinearMap.compl₁₂_apply, IntertwiningMap.coe_toLinearMap]
  rw [IntertwiningMap.isIntertwining ρ' ρ φ g v', IntertwiningMap.isIntertwining σ' σ ψ g w']
  exact hB.apply g (φ v') (ψ w')

/-- The `k`-linear pullback map `Pair_G(ρ, σ) → Pair_G(ρ', σ')` given by precomposition with
intertwining maps `φ : ρ' → ρ` and `ψ : σ' → σ`. -/
def invariantPairingsPullback {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (φ : IntertwiningMap ρ' ρ) (ψ : IntertwiningMap σ' σ) :
    invariantPairings ρ σ →ₗ[k] invariantPairings ρ' σ' where
  toFun B :=
    ⟨B.val.compl₁₂ φ.toLinearMap ψ.toLinearMap,
      mem_invariantPairings.mpr ((mem_invariantPairings.mp B.property).compl₁₂ φ ψ)⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl

/-- Unfolding formula for `invariantPairingsPullback`. -/
theorem invariantPairingsPullback_def {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (φ : IntertwiningMap ρ' ρ) (ψ : IntertwiningMap σ' σ) (B : invariantPairings ρ σ) :
    invariantPairingsPullback φ ψ B =
      ⟨B.val.compl₁₂ φ.toLinearMap ψ.toLinearMap,
        mem_invariantPairings.mpr ((mem_invariantPairings.mp B.property).compl₁₂ φ ψ)⟩ := (rfl)

/-- The underlying bilinear pairing of `invariantPairingsPullback φ ψ B` is
`B.1.compl₁₂ φ.toLinearMap ψ.toLinearMap`. -/
@[simp, grind =]
theorem invariantPairingsPullback_apply {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (φ : IntertwiningMap ρ' ρ) (ψ : IntertwiningMap σ' σ) (B : invariantPairings ρ σ) :
    ((invariantPairingsPullback φ ψ B : invariantPairings ρ' σ') : V' →ₗ[k] W' →ₗ[k] k) =
      B.val.compl₁₂ φ.toLinearMap ψ.toLinearMap := (rfl)

/-- Pulling back invariant pairings along identity intertwining maps is the identity map. -/
@[simp]
theorem invariantPairingsPullback_id (ρ : Representation k G V) (σ : Representation k G W) :
    invariantPairingsPullback (.id ρ) (.id σ) = LinearMap.id := by ext B v w; rfl

/-- Pullback of invariant pairings is contravariantly functorial in both arguments. -/
@[simp]
theorem invariantPairingsPullback_comp {V' W' V'' W'' : Type*}
    [AddCommMonoid V'] [Module k V'] [AddCommMonoid W'] [Module k W']
    [AddCommMonoid V''] [Module k V''] [AddCommMonoid W''] [Module k W'']
    {ρ' : Representation k G V'} {σ' : Representation k G W'}
    {ρ'' : Representation k G V''} {σ'' : Representation k G W''}
    (φ : IntertwiningMap ρ' ρ) (ψ : IntertwiningMap σ' σ)
    (φ' : IntertwiningMap ρ'' ρ') (ψ' : IntertwiningMap σ'' σ') :
    invariantPairingsPullback (φ.comp φ') (ψ.comp ψ') =
      (invariantPairingsPullback φ' ψ').comp (invariantPairingsPullback φ ψ) := by ext B v w; rfl

/-- Representation equivalences `e₁ : ρ ≃ ρ'` and `e₂ : σ ≃ σ'` induce a `k`-linear equivalence
`Pair_G(ρ, σ) ≃ₗ[k] Pair_G(ρ', σ')` sending `B` to `B(e₁⁻¹ ·, e₂⁻¹ ·)`. -/
def invariantPairingsCongr {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') :
    invariantPairings ρ σ ≃ₗ[k] invariantPairings ρ' σ' :=
  LinearEquiv.ofLinearMap
    (invariantPairingsPullback e₁.symm.toIntertwiningMap e₂.symm.toIntertwiningMap)
    (invariantPairingsPullback e₁.toIntertwiningMap e₂.toIntertwiningMap)
    (by ext B v' w'; simp) (by ext B v w; simp)

/-- Unfolding formula for `invariantPairingsCongr` in terms of `invariantPairingsPullback`. -/
theorem invariantPairingsCongr_def {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') (B : invariantPairings ρ σ) :
    invariantPairingsCongr e₁ e₂ B =
      invariantPairingsPullback e₁.symm.toIntertwiningMap e₂.symm.toIntertwiningMap B := (rfl)

/-- Pointwise evaluation of `invariantPairingsCongr`. -/
@[simp, grind =]
theorem invariantPairingsCongr_apply {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') (B : invariantPairings ρ σ) (v' : V') (w' : W') :
    (invariantPairingsCongr e₁ e₂ B).val v' w' = B.val (e₁.symm v') (e₂.symm w') := (rfl)

/-- Pointwise evaluation of `(invariantPairingsCongr e₁ e₂).symm`. -/
@[simp, grind =]
theorem invariantPairingsCongr_symm_apply {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv σ') (C : invariantPairings ρ' σ') (v : V) (w : W) :
    ((invariantPairingsCongr e₁ e₂).symm C).val v w = C.val (e₁ v) (e₂ w) := (rfl)

end Monoid

section MonoidRing

variable {k G V W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} {B C : V →ₗ[k] W →ₗ[k] k}

/-- The negation of a `(ρ, σ)`-invariant pairing is `(ρ, σ)`-invariant. -/
theorem IsInvariantPairing.neg (hB : IsInvariantPairing ρ σ B) :
    IsInvariantPairing ρ σ (-B) := by
  rw [isInvariantPairing_iff]; intro g v w; simp only [LinearMap.neg_apply, hB.apply g v w]

/-- Negating a bilinear pairing preserves `(ρ, σ)`-invariance in both directions. -/
@[simp]
theorem isInvariantPairing_neg_iff :
    IsInvariantPairing ρ σ (-B) ↔ IsInvariantPairing ρ σ B :=
  ⟨fun h ↦ neg_neg B ▸ h.neg, fun h ↦ h.neg⟩

/-- The difference of two `(ρ, σ)`-invariant pairings is `(ρ, σ)`-invariant. -/
theorem IsInvariantPairing.sub (hB : IsInvariantPairing ρ σ B) (hC : IsInvariantPairing ρ σ C) :
    IsInvariantPairing ρ σ (B - C) := by
  rw [isInvariantPairing_iff]
  intro g v w
  simp only [LinearMap.sub_apply, hB.apply g v w, hC.apply g v w]

end MonoidRing

section CongruenceAndProd

variable {k G V V' W : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {ρ' : Representation k G V'} {σ : Representation k G W}

/-- An equivalence of representations `e : ρ ≃ ρ'` induces a `k`-linear equivalence between their
submodules of invariant bilinear forms. -/
def invariantFormsCongr (e : ρ.Equiv ρ') :
    invariantForms ρ ≃ₗ[k] invariantForms ρ' :=
  (LinearEquiv.ofEq _ _ (invariantPairings_self_eq ρ).symm).trans <|
    (invariantPairingsCongr e e).trans <|
      LinearEquiv.ofEq _ _ (invariantPairings_self_eq ρ')

/-- Unfolding formula for the underlying form of `invariantFormsCongr e B`. -/
theorem invariantFormsCongr_def (e : ρ.Equiv ρ') (B : invariantForms ρ) :
    (invariantFormsCongr e B).val = B.val.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap := (rfl)

/-- Pointwise evaluation of `invariantFormsCongr`. -/
@[simp, grind =]
theorem invariantFormsCongr_apply (e : ρ.Equiv ρ') (B : invariantForms ρ) (x y : V') :
    (invariantFormsCongr e B).val x y = B.val (e.symm x) (e.symm y) := (rfl)

/-- Pointwise evaluation of `(invariantFormsCongr e).symm`. -/
@[simp, grind =]
theorem invariantFormsCongr_symm_apply (e : ρ.Equiv ρ') (C : invariantForms ρ') (x y : V) :
    ((invariantFormsCongr e).symm C).val x y = C.val (e x) (e y) := (rfl)

/-- An equivalence of representations `e : ρ ≃ ρ'` induces a `k`-linear equivalence between their
submodules of symmetric invariant bilinear forms. -/
def symmetricInvariantFormsCongr (e : ρ.Equiv ρ') :
    symmetricInvariantForms ρ ≃ₗ[k] symmetricInvariantForms ρ' where
  toFun B :=
    ⟨B.val.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,
      mem_symmetricInvariantForms.mpr
        ⟨isInvariantPairing_self_iff.mp <|
          (isInvariantPairing_self_iff.mpr
            (mem_symmetricInvariantForms.mp B.property).1).compl₁₂
            e.symm.toIntertwiningMap e.symm.toIntertwiningMap,
          (mem_symmetricInvariantForms.mp B.property).2.compl₁₂ e.symm.toLinearMap⟩⟩
  invFun C :=
    ⟨C.val.compl₁₂ e.toLinearMap e.toLinearMap,
      mem_symmetricInvariantForms.mpr
        ⟨isInvariantPairing_self_iff.mp <|
          (isInvariantPairing_self_iff.mpr
            (mem_symmetricInvariantForms.mp C.property).1).compl₁₂
            e.toIntertwiningMap e.toIntertwiningMap,
          (mem_symmetricInvariantForms.mp C.property).2.compl₁₂ e.toLinearMap⟩⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl
  left_inv B := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by simp
  right_inv C := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by simp

/-- Unfolding formula for the underlying form of `symmetricInvariantFormsCongr e B`. -/
theorem symmetricInvariantFormsCongr_def (e : ρ.Equiv ρ') (B : symmetricInvariantForms ρ) :
    (symmetricInvariantFormsCongr e B).val = B.val.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `symmetricInvariantFormsCongr`. -/
@[simp, grind =]
theorem symmetricInvariantFormsCongr_apply (e : ρ.Equiv ρ') (B : symmetricInvariantForms ρ)
    (x y : V') : (symmetricInvariantFormsCongr e B).val x y = B.val (e.symm x) (e.symm y) := (rfl)

/-- Pointwise evaluation of `(symmetricInvariantFormsCongr e).symm`. -/
@[simp, grind =]
theorem symmetricInvariantFormsCongr_symm_apply (e : ρ.Equiv ρ') (C : symmetricInvariantForms ρ')
    (x y : V) : ((symmetricInvariantFormsCongr e).symm C).val x y = C.val (e x) (e y) := (rfl)

/-- An equivalence of representations `e : ρ ≃ ρ'` induces a `k`-linear equivalence between their
submodules of alternating invariant bilinear forms. -/
def alternatingInvariantFormsCongr (e : ρ.Equiv ρ') :
    alternatingInvariantForms ρ ≃ₗ[k] alternatingInvariantForms ρ' where
  toFun B :=
    ⟨B.val.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,
      mem_alternatingInvariantForms.mpr
        ⟨isInvariantPairing_self_iff.mp <|
          (isInvariantPairing_self_iff.mpr
            (mem_alternatingInvariantForms.mp B.property).1).compl₁₂
            e.symm.toIntertwiningMap e.symm.toIntertwiningMap,
          fun x ↦ (mem_alternatingInvariantForms.mp B.property).2 (e.symm x)⟩⟩
  invFun C :=
    ⟨C.val.compl₁₂ e.toLinearMap e.toLinearMap,
      mem_alternatingInvariantForms.mpr
        ⟨isInvariantPairing_self_iff.mp <|
          (isInvariantPairing_self_iff.mpr
            (mem_alternatingInvariantForms.mp C.property).1).compl₁₂
            e.toIntertwiningMap e.toIntertwiningMap,
          fun x ↦ (mem_alternatingInvariantForms.mp C.property).2 (e x)⟩⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext₂ fun _ _ ↦ rfl
  left_inv B := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by simp
  right_inv C := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by simp

/-- Unfolding formula for the underlying form of `alternatingInvariantFormsCongr e B`. -/
theorem alternatingInvariantFormsCongr_def (e : ρ.Equiv ρ') (B : alternatingInvariantForms ρ) :
    (alternatingInvariantFormsCongr e B).val =
      B.val.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `alternatingInvariantFormsCongr`. -/
@[simp, grind =]
theorem alternatingInvariantFormsCongr_apply (e : ρ.Equiv ρ') (B : alternatingInvariantForms ρ)
    (x y : V') : (alternatingInvariantFormsCongr e B).val x y = B.val (e.symm x) (e.symm y) := (rfl)

/-- Pointwise evaluation of `(alternatingInvariantFormsCongr e).symm`. -/
@[simp, grind =]
theorem alternatingInvariantFormsCongr_symm_apply (e : ρ.Equiv ρ')
    (C : alternatingInvariantForms ρ') (x y : V) :
    ((alternatingInvariantFormsCongr e).symm C).val x y = C.val (e x) (e y) := (rfl)

/-- The block-diagonal bilinear form `B₁.prod B₂` on `V × W` is invariant for `ρ.prod σ` if and
only if `B₁` is `ρ`-invariant and `B₂` is `σ`-invariant. -/
@[simp]
theorem isInvariantForm_prod_iff {B₁ : BilinForm k V} {B₂ : BilinForm k W} :
    IsInvariantForm (ρ.prod σ) (B₁.prod B₂) ↔ IsInvariantForm ρ B₁ ∧ IsInvariantForm σ B₂ := by
  simp only [isInvariantForm_iff]
  refine ⟨fun h ↦ ⟨fun g v₁ v₂ ↦ ?_, fun g w₁ w₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ g x y ↦ ?_⟩
  · simpa using h g (v₁, 0) (v₂, 0)
  · simpa using h g (0, w₁) (0, w₂)
  · simp [h₁ g x.1 y.1, h₂ g x.2 y.2]

end CongruenceAndProd

/-! ### Contragredient adjointness, dual intertwiners, and perfect pairings -/

section Group

variable {k G V W : Type*} [CommSemiring k] [Group G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} {B : V →ₗ[k] W →ₗ[k] k}

/-- Moving `ρ g` from the left argument of a `(ρ, σ)`-invariant pairing to the right argument
replaces `g` by `g⁻¹`. -/
theorem IsInvariantPairing.apply_left (hB : IsInvariantPairing ρ σ B) (g : G) (v : V) (w : W) :
    B (ρ g v) w = B v (σ g⁻¹ w) := by
  conv_lhs => rw [← Representation.self_inv_apply σ g w]
  exact hB.apply g v (σ g⁻¹ w)

/-- Moving `σ g` from the right argument of a `(ρ, σ)`-invariant pairing to the left argument
replaces `g` by `g⁻¹`. -/
theorem IsInvariantPairing.apply_right (hB : IsInvariantPairing ρ σ B) (g : G) (v : V) (w : W) :
    B v (σ g w) = B (ρ g⁻¹ v) w := hB.flip.apply_left g w v

/-- Over a group `G`, a bilinear map `B : V →ₗ[k] W →ₗ[k] k` is `(ρ, σ)`-invariant if and only if
its curried linear map `V →ₗ[k] Module.Dual k W` intertwines `ρ` with `σ.dual`. -/
theorem isInvariantPairing_iff_isIntertwiningMap (ρ : Representation k G V)
    (σ : Representation k G W) (B : V →ₗ[k] W →ₗ[k] k) :
    IsInvariantPairing ρ σ B ↔ IsIntertwiningMap ρ σ.dual B := by
  constructor
  · refine fun hB ↦ ⟨fun g v ↦ ?_⟩
    ext w
    simpa [Module.Dual.transpose_apply] using hB.apply_left g v w
  · intro hB g v w
    have h := DFunLike.congr_fun (hB.isIntertwining g v) (σ g w)
    simpa [Module.Dual.transpose_apply] using h

/-- A `(ρ, σ)`-invariant perfect pairing `B : V →ₗ[k] W →ₗ[k] k` over a commutative semiring `k`
induces a representation equivalence `ρ.Equiv σ.dual` sending `v` to `B v`. -/
noncomputable def IsInvariantPairing.equivDual (hB : IsInvariantPairing ρ σ B) [B.IsPerfPair] :
    ρ.Equiv σ.dual :=
  .mk B.toPerfPair fun g ↦ LinearMap.ext fun v ↦
    ((isInvariantPairing_iff_isIntertwiningMap ρ σ B).mp hB).isIntertwining g v

/-- The underlying `k`-linear equivalence of `hB.equivDual` is `B.toPerfPair`. -/
theorem IsInvariantPairing.equivDual_toLinearEquiv (hB : IsInvariantPairing ρ σ B)
    [B.IsPerfPair] : hB.equivDual.toLinearEquiv = B.toPerfPair := (rfl)

/-- Pointwise evaluation of `IsInvariantPairing.equivDual`. -/
@[simp, grind =]
theorem IsInvariantPairing.equivDual_apply (hB : IsInvariantPairing ρ σ B) [B.IsPerfPair]
    (v : V) (w : W) : hB.equivDual v w = B v w := (rfl)

end Group

section GroupRing

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The `k`-submodule of `(ρ, σ)`-invariant pairings equals the `G`-invariant submodule of the
internal-hom representation `Representation.linHom ρ σ.dual`. -/
theorem invariantPairings_eq_invariants_linHom_dual (ρ : Representation k G V)
    (σ : Representation k G W) :
    invariantPairings ρ σ =
      @Representation.invariants k G (V →ₗ[k] Module.Dual k W) _ _ LinearMap.addCommGroup _
        (Representation.linHom ρ σ.dual) := by
  ext B
  rw [mem_invariantPairings, isInvariantPairing_iff_isIntertwiningMap,
    ← Representation.mem_linHom_invariants_iff_isIntertwining]
  exact Iff.rfl

/-- Viewing a `(ρ, σ)`-invariant pairing as a curried map `V →ₗ[k] Module.Dual k W` gives a
canonical `k`-linear equivalence `Pair_G(ρ, σ) ≃ₗ[k] IntertwiningMap ρ σ.dual`. -/
noncomputable def invariantPairingsEquivIntertwiningMapDual (ρ : Representation k G V)
    (σ : Representation k G W) :
    invariantPairings ρ σ ≃ₗ[k] IntertwiningMap ρ σ.dual :=
  (LinearEquiv.ofEq _ _ (invariantPairings_eq_invariants_linHom_dual ρ σ)).trans
    (Representation.invariantsEquivIntertwiningMap ρ σ.dual)

/-- The underlying linear map of `invariantPairingsEquivIntertwiningMapDual ρ σ B` is `B.1`. -/
@[simp, grind =]
theorem invariantPairingsEquivIntertwiningMapDual_apply_toLinearMap (ρ : Representation k G V)
    (σ : Representation k G W) (B : invariantPairings ρ σ) :
    (invariantPairingsEquivIntertwiningMapDual ρ σ B).toLinearMap = B.val := (rfl)

/-- The underlying bilinear pairing of `(invariantPairingsEquivIntertwiningMapDual ρ σ).symm f` is
`f.toLinearMap`. -/
@[simp, grind =]
theorem invariantPairingsEquivIntertwiningMapDual_symm_apply_coe (ρ : Representation k G V)
    (σ : Representation k G W) (f : IntertwiningMap ρ σ.dual) :
    (((invariantPairingsEquivIntertwiningMapDual ρ σ).symm f : invariantPairings ρ σ) :
      V →ₗ[k] W →ₗ[k] k) = f.toLinearMap := (rfl)

end GroupRing

section PerfPair

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V}

/-- Over any commutative semiring `k` and group `G`, a `ρ`-invariant perfect bilinear form `B` on
`V` induces a self-duality equivalence `ρ.Equiv ρ.dual` without requiring a base field or finite
dimension. -/
noncomputable def IsInvariantForm.equivDualOfIsPerfPair (hB : IsInvariantForm ρ B)
    [B.IsPerfPair] : ρ.Equiv ρ.dual :=
  (isInvariantPairing_self_iff.mpr hB).equivDual

/-- The underlying `k`-linear equivalence of `IsInvariantForm.equivDualOfIsPerfPair` is
`B.toPerfPair`. -/
theorem IsInvariantForm.equivDualOfIsPerfPair_toLinearEquiv (hB : IsInvariantForm ρ B)
    [B.IsPerfPair] : (IsInvariantForm.equivDualOfIsPerfPair hB).toLinearEquiv = B.toPerfPair :=
  (rfl)

/-- Pointwise evaluation of `IsInvariantForm.equivDualOfIsPerfPair`. -/
@[simp, grind =]
theorem IsInvariantForm.equivDualOfIsPerfPair_apply (hB : IsInvariantForm ρ B) [B.IsPerfPair]
    (v w : V) : IsInvariantForm.equivDualOfIsPerfPair hB v w = B v w := (rfl)

end PerfPair

/-! ### Schur orthogonality of invariant pairings -/

section SchurOrthogonality

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} {B : V →ₗ[k] W →ₗ[k] k}

/-- A nonzero `(ρ, σ)`-invariant pairing out of an irreducible representation `ρ` has trivial left
radical `LinearMap.ker B = ⊥`. -/
theorem IsInvariantPairing.ker_eq_bot [ρ.IsIrreducible] (hB : IsInvariantPairing ρ σ B)
    (hB0 : B ≠ 0) : LinearMap.ker B = ⊥ := by
  let f : IntertwiningMap ρ σ.dual :=
    B.intertwiningMap_of_isIntertwiningMap ρ σ.dual
      ((isInvariantPairing_iff_isIntertwiningMap ρ σ B).mp hB).isIntertwining
  have hf0 : f ≠ 0 := fun h ↦ hB0 (congrArg IntertwiningMap.toLinearMap h)
  exact LinearMap.ker_eq_bot.mpr ((IsIrreducible.injective_or_eq_zero f).resolve_right hf0)

/-- A nonzero `(ρ, σ)`-invariant pairing with `ρ` irreducible is left-separating. -/
theorem IsInvariantPairing.separatingLeft [ρ.IsIrreducible] (hB : IsInvariantPairing ρ σ B)
    (hB0 : B ≠ 0) : B.SeparatingLeft :=
  LinearMap.separatingLeft_iff_ker_eq_bot.mpr (hB.ker_eq_bot hB0)

/-- A nonzero `(ρ, σ)`-invariant pairing with `σ` irreducible is right-separating. -/
theorem IsInvariantPairing.separatingRight [σ.IsIrreducible] (hB : IsInvariantPairing ρ σ B)
    (hB0 : B ≠ 0) : B.SeparatingRight := by
  rw [← LinearMap.flip_separatingLeft]
  refine hB.flip.separatingLeft fun h ↦ hB0 ?_
  calc
    B = B.flip.flip := rfl
    _ = (0 : W →ₗ[k] V →ₗ[k] k).flip := congrArg LinearMap.flip h
    _ = 0 := rfl

/-- A nonzero `(ρ, σ)`-invariant pairing between irreducible representations `ρ` and `σ` is
nondegenerate. -/
theorem IsInvariantPairing.nondegenerate [ρ.IsIrreducible] [σ.IsIrreducible]
    (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) : B.Nondegenerate :=
  ⟨hB.separatingLeft hB0, hB.separatingRight hB0⟩

/-- When `ρ` and `σ` are irreducible and `W` is finite-dimensional over `k`, any nonzero
`(ρ, σ)`-invariant pairing `B` is a perfect pairing. -/
theorem IsInvariantPairing.isPerfPair [ρ.IsIrreducible] [σ.IsIrreducible] [FiniteDimensional k W]
    (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) : B.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective'
    (LinearMap.ker_eq_bot.mp (hB.ker_eq_bot hB0))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp
      (LinearMap.flip_separatingLeft.mpr (hB.separatingRight hB0))))

/-- When `ρ` and `σ` are irreducible and `W` is finite-dimensional over `k`, the existence of a
nonzero `(ρ, σ)`-invariant pairing forces `V` to be finite-dimensional over `k`. -/
theorem IsInvariantPairing.finiteDimensional_left [ρ.IsIrreducible] [σ.IsIrreducible]
    [FiniteDimensional k W] (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) :
    FiniteDimensional k V :=
  let _ : B.IsPerfPair := hB.isPerfPair hB0
  FiniteDimensional.of_injective B B.toPerfPair.injective

/-- When `ρ` and `σ` are irreducible and `W` is finite-dimensional over `k`, the existence of a
nonzero `(ρ, σ)`-invariant pairing forces `V` to have the same finite `k`-rank as `W`. -/
theorem IsInvariantPairing.finrank_eq [ρ.IsIrreducible] [σ.IsIrreducible] [FiniteDimensional k W]
    (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) :
    Module.finrank k V = Module.finrank k W := by
  let _ : B.IsPerfPair := hB.isPerfPair hB0
  have : FiniteDimensional k V := hB.finiteDimensional_left hB0
  exact Module.finrank_of_isPerfPair B

/-- **Schur contragredient equivalence for invariant pairings**: if `ρ` and `σ` are irreducible,
`W` is finite-dimensional over `k`, and `B` is a nonzero `(ρ, σ)`-invariant pairing, then
`v ↦ B v` is an equivalence of representations `ρ.Equiv σ.dual`. -/
noncomputable def IsInvariantPairing.equivDualOfIrreducible [ρ.IsIrreducible] [σ.IsIrreducible]
    [FiniteDimensional k W] (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) :
    ρ.Equiv σ.dual :=
  let _ : B.IsPerfPair := hB.isPerfPair hB0
  hB.equivDual

/-- Pointwise evaluation of `IsInvariantPairing.equivDualOfIrreducible`. -/
@[simp, grind =]
theorem IsInvariantPairing.equivDualOfIrreducible_apply [ρ.IsIrreducible] [σ.IsIrreducible]
    [FiniteDimensional k W] (hB : IsInvariantPairing ρ σ B) (hB0 : B ≠ 0) (v : V) (w : W) :
    hB.equivDualOfIrreducible hB0 v w = B v w := (rfl)

/-- **Schur orthogonality for invariant pairings**: if `ρ` and `σ` are irreducible, `W` is
finite-dimensional over `k`, and `ρ` is not isomorphic to `σ.dual`, then every `(ρ, σ)`-invariant
pairing is zero. -/
theorem IsInvariantPairing.eq_zero_of_isEmpty_equiv_dual [ρ.IsIrreducible] [σ.IsIrreducible]
    [FiniteDimensional k W] (hB : IsInvariantPairing ρ σ B) (hne : IsEmpty (ρ.Equiv σ.dual)) :
    B = 0 := by
  by_contra hB0
  exact hne.false (hB.equivDualOfIrreducible hB0)

/-- When `ρ` and `σ` are irreducible, `W` is finite-dimensional over `k`, and `ρ` is not isomorphic
to `σ.dual`, the submodule `invariantPairings ρ σ` of `(ρ, σ)`-invariant pairings is trivial. -/
theorem invariantPairings_eq_bot_of_isEmpty_equiv_dual (ρ : Representation k G V)
    (σ : Representation k G W) [ρ.IsIrreducible] [σ.IsIrreducible] [FiniteDimensional k W]
    (hne : IsEmpty (ρ.Equiv σ.dual)) : invariantPairings ρ σ = ⊥ :=
  eq_bot_iff.mpr fun C hC ↦ (Submodule.mem_bot k).mpr
    ((mem_invariantPairings.mp hC).eq_zero_of_isEmpty_equiv_dual (B := C) hne)

end SchurOrthogonality

section SubrepresentationOrthogonality

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V}

/-- **Schur orthogonality of irreducible subrepresentations**: for a `ρ`-invariant bilinear form
`B` on `V` and irreducible subrepresentations `U, W : Subrepresentation ρ` with `W.toSubmodule`
finite-dimensional over `k` and `U.toRepresentation` not isomorphic to `W.toRepresentation.dual`,
every `u ∈ U` and `w ∈ W` satisfy `B u w = 0`. -/
theorem IsInvariantForm.apply_eq_zero_of_isEmpty_equiv_dual (hB : IsInvariantForm ρ B)
    (U W : Subrepresentation ρ) [U.toRepresentation.IsIrreducible]
    [W.toRepresentation.IsIrreducible] [FiniteDimensional k W.toSubmodule]
    (hne : IsEmpty (U.toRepresentation.Equiv W.toRepresentation.dual)) :
    ∀ u ∈ U, ∀ w ∈ W, B u w = 0 := by
  have hpair :
      IsInvariantPairing U.toRepresentation W.toRepresentation
        (B.compl₁₂ U.subtype.toLinearMap W.subtype.toLinearMap) :=
    (isInvariantPairing_self_iff.mpr hB).compl₁₂ U.subtype W.subtype
  have hzero := hpair.eq_zero_of_isEmpty_equiv_dual hne
  intro u hu w hw
  simpa using DFunLike.congr_fun (DFunLike.congr_fun hzero ⟨u, hu⟩) ⟨w, hw⟩

end SubrepresentationOrthogonality

/-! ### Nontrivial witnesses on `ℚ × ℚ` under `ℤˣ` -/

section Witnesses

private def unitsIntProdRepresentation : Representation ℚ ℤˣ (ℚ × ℚ) where
  toFun u :=
    { toFun := fun p ↦ (p.1, (u : ℤ) • p.2)
      map_add' := fun p q ↦ Prod.ext rfl (smul_add (u : ℤ) p.2 q.2)
      map_smul' := fun c p ↦ Prod.ext rfl (smul_comm (u : ℤ) c p.2) }
  map_one' := by ext <;> simp
  map_mul' u₁ u₂ := by ext <;> simp [mul_smul]

private def ratProdDiagForm : BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.BilinForm.prod (LinearMap.mul ℚ ℚ) (LinearMap.mul ℚ ℚ)

private def ratProdOffDiagForm : BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

private lemma isInvariantForm_ratProdDiagForm :
    TauCeti.Representation.IsInvariantForm unitsIntProdRepresentation ratProdDiagForm := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro u x y
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [unitsIntProdRepresentation, ratProdDiagForm]

private lemma ratProdDiagForm_ne_zero : ratProdDiagForm ≠ 0 := fun h0 ↦ by
  have h10 := DFunLike.congr_fun (DFunLike.congr_fun h0 (1, 0)) (1, 0)
  norm_num [ratProdDiagForm] at h10

private lemma unitsIntProdRepresentation_injective :
    Function.Injective unitsIntProdRepresentation := by
  intro u₁ u₂ hu
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;> rcases Int.units_eq_one_or u₂ with rfl | rfl
  · rfl
  · have h01 := LinearMap.congr_fun hu (0, 1); norm_num [unitsIntProdRepresentation] at h01
  · have h01 := LinearMap.congr_fun hu (0, 1); norm_num [unitsIntProdRepresentation] at h01
  · rfl

private lemma not_isInvariantPairing_ratProdOffDiagForm :
    ¬ IsInvariantPairing unitsIntProdRepresentation unitsIntProdRepresentation
        ratProdOffDiagForm := fun h ↦ by
  have h1 := h.apply (-1 : ℤˣ) (1, 0) (0, 1)
  norm_num [unitsIntProdRepresentation, ratProdOffDiagForm] at h1

private def fstAxisSubrep : Subrepresentation unitsIntProdRepresentation where
  toSubmodule := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  apply_mem_toSubmodule _ _ := fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ by simp [unitsIntProdRepresentation]⟩

private def sndAxisSubrep : Subrepresentation unitsIntProdRepresentation where
  toSubmodule := LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  apply_mem_toSubmodule u _ := fun ⟨y, hy⟩ ↦
    ⟨(u : ℤ) • y, hy ▸ by simp [unitsIntProdRepresentation]⟩

private lemma isIrreducible_fstAxisSubrep : fstAxisSubrep.toRepresentation.IsIrreducible := by
  apply isIrreducible_of_finrank_eq_one
  have heq : fstAxisSubrep.toSubmodule = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := rfl
  rw [heq, ← (LinearEquiv.ofInjective (LinearMap.inl ℚ ℚ ℚ) LinearMap.inl_injective).finrank_eq,
    Module.finrank_self]

private lemma isIrreducible_sndAxisSubrep : sndAxisSubrep.toRepresentation.IsIrreducible := by
  apply isIrreducible_of_finrank_eq_one
  have heq : sndAxisSubrep.toSubmodule = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := rfl
  rw [heq, ← (LinearEquiv.ofInjective (LinearMap.inr ℚ ℚ ℚ) LinearMap.inr_injective).finrank_eq,
    Module.finrank_self]

/-- Positive non-vacuity witness on a nontrivial group representation over `ℚ`: `ℚ × ℚ` under `ℤˣ`
carries a nonzero `(ρ, ρ)`-invariant bilinear pairing. -/
theorem exists_nontrivial_isInvariantPairing :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)) (B : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ),
      Function.Injective ρ ∧ B ≠ 0 ∧ IsInvariantPairing ρ ρ B :=
  ⟨unitsIntProdRepresentation, ratProdDiagForm, unitsIntProdRepresentation_injective,
    ratProdDiagForm_ne_zero, isInvariantPairing_self_iff.mpr isInvariantForm_ratProdDiagForm⟩

/-- Negative non-vacuity witness on a nontrivial group representation over `ℚ`: on `ℚ × ℚ` under
`ℤˣ`, the off-diagonal bilinear pairing `((x₁, y₁), (x₂, y₂)) ↦ x₁ * y₂` is nonzero and NOT
`(ρ, ρ)`-invariant. -/
theorem exists_nontrivial_not_isInvariantPairing :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)) (B : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ),
      Function.Injective ρ ∧ B ≠ 0 ∧ ¬ IsInvariantPairing ρ ρ B := by
  refine ⟨unitsIntProdRepresentation, ratProdOffDiagForm, unitsIntProdRepresentation_injective,
    fun h0 ↦ ?_, not_isInvariantPairing_ratProdOffDiagForm⟩
  have h10 := DFunLike.congr_fun (DFunLike.congr_fun h0 (1, 0)) (0, 1)
  norm_num [ratProdOffDiagForm] at h10

/-- Active witness for Schur orthogonality of non-contragredient irreducible subrepresentations:
inside `ℚ × ℚ` under `ℤˣ`, the trivial axis `ℚ × {0}` and the sign axis `{0} × ℚ` are 1D
irreducible subrepresentations satisfying
`IsEmpty (U.toRepresentation.Equiv W.toRepresentation.dual)`, so every `ρ`-invariant bilinear form
vanishes on `U × W`. -/
theorem exists_nontrivial_orthogonal_irreducible_subrepresentations :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)) (B : BilinForm ℚ (ℚ × ℚ))
      (U W : Subrepresentation ρ),
      B ≠ 0 ∧ TauCeti.Representation.IsInvariantForm ρ B ∧
      U.toRepresentation.IsIrreducible ∧ W.toRepresentation.IsIrreducible ∧
      IsEmpty (U.toRepresentation.Equiv W.toRepresentation.dual) ∧
      ∀ u ∈ U, ∀ w ∈ W, B u w = 0 := by
  let _ : fstAxisSubrep.toRepresentation.IsIrreducible := isIrreducible_fstAxisSubrep
  let _ : sndAxisSubrep.toRepresentation.IsIrreducible := isIrreducible_sndAxisSubrep
  have hne :
      IsEmpty (fstAxisSubrep.toRepresentation.Equiv sndAxisSubrep.toRepresentation.dual) := by
    refine ⟨fun e ↦ ?_⟩
    let u₀ : fstAxisSubrep.toSubmodule := ⟨(1, 0), 1, rfl⟩
    let w₀ : sndAxisSubrep.toSubmodule := ⟨(0, 1), 1, rfl⟩
    have hfix : fstAxisSubrep.toRepresentation (-1 : ℤˣ) u₀ = u₀ :=
      Subrepresentation.toRepresentation_apply_coe.mpr (by simp [unitsIntProdRepresentation, u₀])
    have heq := congrArg (fun f : Module.Dual ℚ sndAxisSubrep.toSubmodule ↦ f w₀)
      (IntertwiningMap.isIntertwining fstAxisSubrep.toRepresentation
        sndAxisSubrep.toRepresentation.dual e.toIntertwiningMap (-1 : ℤˣ) u₀)
    rw [hfix] at heq
    have hw : sndAxisSubrep.toRepresentation (-1 : ℤˣ)⁻¹ w₀ = -w₀ :=
      Subrepresentation.toRepresentation_apply_coe.mpr (by simp [unitsIntProdRepresentation, w₀])
    simp only [Representation.Equiv.coe_toIntertwiningMap, dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, hw, map_neg] at heq
    have hzero : e u₀ w₀ = 0 := by linarith
    have hker : e u₀ = 0 := LinearMap.ext fun z ↦ by
      obtain ⟨y, hy⟩ := z.property
      have hz : z = y • w₀ := Subtype.ext (by simp [← hy, w₀])
      rw [hz, map_smul, hzero, smul_zero, LinearMap.zero_apply]
    have hu0 : u₀ = 0 := e.toLinearEquiv.map_eq_zero_iff.mp hker
    exact one_ne_zero (congrArg (fun z : fstAxisSubrep.toSubmodule ↦ z.val.1) hu0)
  exact ⟨unitsIntProdRepresentation, ratProdDiagForm, fstAxisSubrep, sndAxisSubrep,
    ratProdDiagForm_ne_zero, isInvariantForm_ratProdDiagForm, isIrreducible_fstAxisSubrep,
    isIrreducible_sndAxisSubrep, hne,
    IsInvariantForm.apply_eq_zero_of_isEmpty_equiv_dual isInvariantForm_ratProdDiagForm
      fstAxisSubrep sndAxisSubrep hne⟩

end Witnesses

end PaperLib.Representation
