module

public import PaperLib.GroupTheory.Coxeter.DescentAlgebra
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Permutation

import Mathlib.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing

/-!
# Solomon's Character Map from the Descent Algebra to Rational Characters

For a finite Coxeter system `cs : CoxeterSystem M W` (`[Finite W]`), Solomon (1976) defined a
`ℚ`-algebra homomorphism `Φ : Σ_ℚ(W) →ₐ[ℚ] ℚ Irr(W)` sending the minimal coset sum `x_J` to the
permutation character `Ind_{W_J}^W 1_{W_J}`. This module constructs `cs.solomonHom` over any
characteristic-zero field `k` and proves its fundamental identities under standard Lean axioms:

* `Group.rationalCharacterAlgebra k G`: the `ℚ`-subalgebra `ℚ Irr(G) ≤ (G → k)` spanned by virtual
  characters, proved equal to `Algebra.adjoin ℚ (TauCeti.irreducibleCharacters k G)` when `G` is
  finite and `k` is algebraically closed of characteristic zero.
* `Group.evalGroupAlgebra k G`: the canonical `ℚ`-bilinear evaluation pairing extending `f : G → k`
  to a `ℚ`-linear functional `MonoidAlgebra ℚ G →ₗ[ℚ] k`.
* `CoxeterSystem.signCharacter`, `CoxeterSystem.signRepresentation`, `CoxeterSystem.signAlgHom`:
  the sign character `ε(w) = (-1)^{ℓ(w)}`, its one-dimensional representation, and its `R`-algebra
  homomorphism `MonoidAlgebra R W →ₐ[R] R`.
* `CoxeterSystem.cosetQuotientProdEquiv`: an explicit `W`-equivariant Mackey bijection
  `(W ⧸ W_I) × (W ⧸ W_J) ≃ Σ d : X_{J, I}, W ⧸ W_{K(J, I, d)}`, proving multiplicativity of
  `Φ` on minimal coset sums (`Ind_{W_I}^W 1 * Ind_{W_J}^W 1 = ∑_{d ∈ X_{J,I}} Ind_{W_K}^W 1`).
* `CoxeterSystem.solomonHom_longestElement`: `Φ(w_0) = ε`, proved by pairing `χ - ε` with itself
  via `TauCeti.characterPairing_ind_trivial_eq_card_doubleCosetQuotient` and double-coset Möbius
  cancellation (`∑_{I, J} (-1)^{|I|+|J|} |X_{I,J}| = 1`).
* `CoxeterSystem.solomonHom_minimalCosetSum_eq_of_isParabolicConj`: `I ∼_W J → Φ(x_I) = Φ(x_J)`.

## Main declarations

* `Group.rationalCharacterAlgebra`, `Group.rationalCharacterAlgebra_eq_adjoin`: the rational
  character algebra `ℚ Irr(G)` and its irreducible-character generation.
* `Group.evalGroupAlgebra`: linear extension of functions `G → k` to `MonoidAlgebra ℚ G →ₗ[ℚ] k`.
* `CoxeterSystem.signMap`, `CoxeterSystem.signCharacter`, `CoxeterSystem.signRepresentation`,
  `CoxeterSystem.signAlgHom`: the sign character and its algebra homomorphism.
* `CoxeterSystem.cosetQuotientProdEquiv`, `CoxeterSystem.indTrivialCharacter`,
  `CoxeterSystem.indTrivialCharacter_mul`: Mackey coset bijection and permutation character
  multiplication formula.
* `CoxeterSystem.solomonHom`, `CoxeterSystem.solomonHom_minimalCosetSum`,
  `CoxeterSystem.solomonHom_longestElement`, `CoxeterSystem.IsParabolicConj`,
  `CoxeterSystem.solomonHom_minimalCosetSum_eq_of_isParabolicConj`: Solomon's homomorphism,
  its evaluation on `w_0`, and conjugacy invariance.

## Source correspondence

* L. Solomon (1976), *A Mackey formula in the group ring of a Coxeter group*, J. Algebra 41(2),
  255–264, Theorem 3.
* J. E. Humphreys (1990), *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Proposition 1.11.

## References

* Hasan Arslan, *A New Approach to a Theorem of Eng*, arXiv:2001.04022 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace Group

/-! ### Rational character algebra and group-algebra evaluation pairing -/

section RationalCharacterAlgebra

/-- The **rational character algebra** `ℚ Irr(G) ≤ (G → k)`, defined as the `ℚ`-linear span
of the virtual character lattice `TauCeti.virtualCharacters k G`. -/
noncomputable def rationalCharacterAlgebra (k G : Type*) [Field k] [CharZero k] [Monoid G] :
    Subalgebra ℚ (G → k) where
  carrier := Submodule.span ℚ (TauCeti.virtualCharacters k G : Set (G → k))
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span TauCeti.one_mem_virtualCharacters
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (TauCeti.mul_mem_virtualCharacters hx hy)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  algebraMap_mem' r := by
    change algebraMap ℚ (G → k) r ∈
      Submodule.span ℚ (TauCeti.virtualCharacters k G : Set (G → k))
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span TauCeti.one_mem_virtualCharacters)

/-- The underlying `ℚ`-submodule of `Group.rationalCharacterAlgebra k G`. -/
theorem rationalCharacterAlgebra_toSubmodule (k G : Type*) [Field k] [CharZero k] [Monoid G] :
    (rationalCharacterAlgebra k G).toSubmodule =
      Submodule.span ℚ (TauCeti.virtualCharacters k G : Set (G → k)) := by
  ext f
  rfl

/-- Membership in `Group.rationalCharacterAlgebra k G`. -/
@[simp]
theorem mem_rationalCharacterAlgebra_iff (k G : Type*) [Field k] [CharZero k] [Monoid G]
    {f : G → k} :
    f ∈ rationalCharacterAlgebra k G ↔
      f ∈ Submodule.span ℚ (TauCeti.virtualCharacters k G : Set (G → k)) :=
  Iff.rfl

/-- Every virtual character belongs to `Group.rationalCharacterAlgebra k G`. -/
theorem mem_rationalCharacterAlgebra_of_mem_virtualCharacters {k G : Type*}
    [Field k] [CharZero k] [Monoid G] {f : G → k} (hf : f ∈ TauCeti.virtualCharacters k G) :
    f ∈ rationalCharacterAlgebra k G :=
  Submodule.subset_span hf

/-- Every character of a finite-dimensional representation belongs to
`Group.rationalCharacterAlgebra k G`. -/
theorem character_mem_rationalCharacterAlgebra {k G : Type*} [Field k] [CharZero k] [Monoid G]
    (V : FDRep k G) : V.character ∈ rationalCharacterAlgebra k G :=
  mem_rationalCharacterAlgebra_of_mem_virtualCharacters (TauCeti.character_mem_virtualCharacters V)

/-- When `G` is a finite group and `k` is an algebraically closed field of characteristic zero,
`Group.rationalCharacterAlgebra k G` coincides with the `ℚ`-subalgebra generated by the irreducible
characters of `G`. -/
theorem rationalCharacterAlgebra_eq_adjoin (k G : Type*) [Field k] [CharZero k] [Group G]
    [Finite G] [IsAlgClosed k] :
    rationalCharacterAlgebra k G = Algebra.adjoin ℚ (TauCeti.irreducibleCharacters k G) := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  refine le_antisymm ?_ ?_
  · change (rationalCharacterAlgebra k G).toSubmodule ≤
      (Algebra.adjoin ℚ (TauCeti.irreducibleCharacters k G)).toSubmodule
    rw [rationalCharacterAlgebra_toSubmodule, Submodule.span_le]
    intro f hf
    rw [TauCeti.virtualCharacters_eq_closure_irreducibleCharacters] at hf
    change f ∈ (Algebra.adjoin ℚ (TauCeti.irreducibleCharacters k G)).toSubmodule
    induction hf using AddSubgroup.closure_induction with
    | mem χ hχ => exact Algebra.subset_adjoin hχ
    | zero => exact zero_mem _
    | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
    | neg _ _ ih => exact neg_mem ih
  · refine Algebra.adjoin_le fun χ hχ ↦ ?_
    refine mem_rationalCharacterAlgebra_of_mem_virtualCharacters ?_
    rw [TauCeti.virtualCharacters_eq_closure_irreducibleCharacters]
    exact AddSubgroup.subset_closure hχ

/-- Bilinear evaluation pairing extending a function `f : G → k` to a `ℚ`-linear functional
`MonoidAlgebra ℚ G →ₗ[ℚ] k`, given on group algebra elements by `∑_g q_g • f(g)`. -/
noncomputable def evalGroupAlgebra (k G : Type*) [CommSemiring k] [Algebra ℚ k] :
    (G → k) →ₗ[ℚ] (MonoidAlgebra ℚ G →ₗ[ℚ] k) where
  toFun f :=
    { toFun := fun x ↦ x.coeff.sum fun g q ↦ q • f g
      map_add' := fun x y ↦ by
        rw [MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _)
          (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun r x ↦ by
        rw [MonoidAlgebra.coeff_smul, RingHom.id_apply]
        change (r • x.coeff).sum (fun g q ↦ q • f g) = r • x.coeff.sum fun g q ↦ q • f g
        rw [Finsupp.sum_of_support_subset (r • x.coeff) Finsupp.support_smul
            (fun g q ↦ q • f g) (fun _ _ ↦ zero_smul _ _),
          Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [smul_apply, smul_eq_mul, mul_smul] }
  map_add' f₁ f₂ := LinearMap.ext fun x ↦ by
    change x.coeff.sum (fun g q ↦ q • (f₁ g + f₂ g)) =
      x.coeff.sum (fun g q ↦ q • f₁ g) + x.coeff.sum (fun g q ↦ q • f₂ g)
    simp only [smul_add, Finsupp.sum_add]
  map_smul' r f := LinearMap.ext fun x ↦ by
    change x.coeff.sum (fun g q ↦ q • (r • f g)) = r • x.coeff.sum (fun g q ↦ q • f g)
    simp only [Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ smul_comm _ r (f g)

/-- Evaluating `Group.evalGroupAlgebra k G f` on `MonoidAlgebra.single g q` yields `q • f g`. -/
@[simp]
theorem evalGroupAlgebra_single {k G : Type*} [CommSemiring k] [Algebra ℚ k] (f : G → k)
    (g : G) (q : ℚ) :
    evalGroupAlgebra k G f (MonoidAlgebra.single g q) = q • f g := by
  change (MonoidAlgebra.single g q).coeff.sum (fun g' q' ↦ q' • f g') = q • f g
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul ℚ (f g))

/-- Evaluating `Group.evalGroupAlgebra k G f` on `MonoidAlgebra.single g 1` yields `f g`. -/
theorem evalGroupAlgebra_single_one {k G : Type*} [CommSemiring k] [Algebra ℚ k] (f : G → k)
    (g : G) :
    evalGroupAlgebra k G f (MonoidAlgebra.single g 1) = f g := by
  rw [evalGroupAlgebra_single, one_smul]

end RationalCharacterAlgebra

end Group

namespace CoxeterSystem

/-! ### Sign character, sign representation, and sign algebra homomorphism -/

section SignCharacter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma neg_one_pow_length_mul {R : Type*} [Ring R] (u v : W) :
    (-1 : R) ^ cs.length (u * v) = (-1 : R) ^ cs.length u * (-1 : R) ^ cs.length v := by
  have hmod :
      ((cs.length (u * v) : ℕ) : ZMod 2) = ((cs.length u + cs.length v : ℕ) : ZMod 2) := by
    have hp := map_mul cs.lengthParity u v
    rw [cs.lengthParity_eq_ofAdd_length, cs.lengthParity_eq_ofAdd_length,
      cs.lengthParity_eq_ofAdd_length, ← ofAdd_add] at hp
    have hp' := congrArg Multiplicative.toAdd hp
    simpa only [toAdd_ofAdd, Nat.cast_add] using hp'
  have hpar : cs.length (u * v) % 2 = (cs.length u + cs.length v) % 2 := by
    have hv := congrArg ZMod.val hmod
    simpa only [ZMod.val_natCast] using hv
  rw [← pow_add]
  rcases Nat.mod_two_eq_zero_or_one (cs.length u + cs.length v) with h0 | h1
  · have h_even₁ : Even (cs.length (u * v)) := Nat.even_iff.mpr (hpar.trans h0)
    have h_even₂ : Even (cs.length u + cs.length v) := Nat.even_iff.mpr h0
    rw [h_even₁.neg_one_pow, h_even₂.neg_one_pow]
  · have h_odd₁ : Odd (cs.length (u * v)) := Nat.odd_iff.mpr (hpar.trans h1)
    have h_odd₂ : Odd (cs.length u + cs.length v) := Nat.odd_iff.mpr h1
    rw [h_odd₁.neg_one_pow, h_odd₂.neg_one_pow]

/-- The **sign homomorphism** `ε : W →* R`, `w ↦ (-1)^{ℓ(w)}`. -/
noncomputable def signMap (R : Type*) [Ring R] : W →* R where
  toFun w := (-1 : R) ^ cs.length w
  map_one' := by simp
  map_mul' := neg_one_pow_length_mul cs

/-- Applying `cs.signMap R` to `w : W` gives `(-1 : R) ^ cs.length w`. -/
@[simp]
theorem signMap_apply (R : Type*) [Ring R] (w : W) :
    cs.signMap R w = (-1 : R) ^ cs.length w := (rfl)

/-- The **sign character** `ε : W → R`, `w ↦ (-1)^{ℓ(w)}`. -/
noncomputable def signCharacter (R : Type*) [Ring R] : W → R :=
  fun w ↦ (-1 : R) ^ cs.length w

/-- Definitional unfolding of `cs.signCharacter`. -/
theorem signCharacter_def (R : Type*) [Ring R] :
    cs.signCharacter R = fun w ↦ (-1 : R) ^ cs.length w := (rfl)

/-- Evaluation of `cs.signCharacter R` at `w : W` is `(-1 : R) ^ cs.length w`. -/
@[simp]
theorem signCharacter_apply (R : Type*) [Ring R] (w : W) :
    cs.signCharacter R w = (-1 : R) ^ cs.length w := (rfl)

/-- `cs.signCharacter R` takes value `1` at `1 : W`. -/
theorem signCharacter_one (R : Type*) [Ring R] : cs.signCharacter R 1 = 1 := by
  simp

/-- `cs.signCharacter R` is multiplicative. -/
theorem signCharacter_mul (R : Type*) [Ring R] (u v : W) :
    cs.signCharacter R (u * v) = cs.signCharacter R u * cs.signCharacter R v :=
  neg_one_pow_length_mul cs u v

/-- `cs.signCharacter R` is invariant under inversion (`ℓ(w⁻¹) = ℓ(w)`). -/
theorem signCharacter_inv (R : Type*) [Ring R] (w : W) :
    cs.signCharacter R w⁻¹ = cs.signCharacter R w := by
  simp [cs.length_inv]

/-- `cs.signCharacter R` takes value `-1` on every simple reflection `cs.simple i`. -/
theorem signCharacter_simple (R : Type*) [Ring R] (i : B) :
    cs.signCharacter R (cs.simple i) = -1 := by
  simp

/-- The one-dimensional **sign representation** of `W` over `k`, acting by `w ↦ (-1)^{ℓ(w)}`. -/
noncomputable def signRepresentation (k : Type*) [CommRing k] : Representation k W k where
  toFun w := ((-1 : k) ^ cs.length w) • LinearMap.id
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' u v := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      neg_one_pow_length_mul cs u v]

/-- The character of `cs.signRepresentation k` is `cs.signCharacter k`. -/
theorem signRepresentation_character (k : Type*) [Field k] :
    (cs.signRepresentation k).character = cs.signCharacter k := by
  ext w
  rw [Representation.character, signRepresentation]
  change LinearMap.trace k k (((-1 : k) ^ cs.length w) • LinearMap.id) = cs.signCharacter k w
  rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one,
    cs.signCharacter_apply]

/-- `cs.signCharacter k` belongs to `TauCeti.virtualCharacters k W`. -/
theorem signCharacter_mem_virtualCharacters (k : Type*) [Field k] :
    cs.signCharacter k ∈ TauCeti.virtualCharacters k W := by
  rw [← cs.signRepresentation_character k]
  have hchar : (FDRep.ofShrink (cs.signRepresentation k)).character =
      (cs.signRepresentation k).character := by
    ext g
    exact FDRep.character_ofShrink (cs.signRepresentation k) g
  rw [← hchar]
  exact TauCeti.character_mem_virtualCharacters (FDRep.ofShrink (cs.signRepresentation k))

/-- `cs.signCharacter k` belongs to `Group.rationalCharacterAlgebra k W`. -/
theorem signCharacter_mem_rationalCharacterAlgebra (k : Type*) [Field k] [CharZero k] :
    cs.signCharacter k ∈ Group.rationalCharacterAlgebra k W :=
  Group.mem_rationalCharacterAlgebra_of_mem_virtualCharacters
    (cs.signCharacter_mem_virtualCharacters k)

/-- `cs.signCharacter k` is a class function on `W`. -/
theorem signCharacter_mem_classFunction (k : Type*) [CommRing k] :
    cs.signCharacter k ∈ TauCeti.ClassFunction k W := by
  refine MonoidHom.comp_mem_classFunction cs.lengthParity (fun p ↦ (-1 : k) ^ (p.toAdd.val))
    |> fun h ↦ ?_
  convert h using 1
  ext w
  rw [cs.lengthParity_eq_ofAdd_length, toAdd_ofAdd]
  have hmod : (cs.length w : ZMod 2).val = cs.length w % 2 := ZMod.val_natCast (n := 2) _
  rw [hmod, cs.signCharacter_apply]
  rcases Nat.mod_two_eq_zero_or_one (cs.length w) with h0 | h1
  · rw [h0, pow_zero, (Nat.even_iff.mpr h0).neg_one_pow]
  · rw [h1, pow_one, (Nat.odd_iff.mpr h1).neg_one_pow]

/-- The `R`-algebra homomorphism `MonoidAlgebra R W →ₐ[R] R` extending `cs.signMap R`. -/
noncomputable def signAlgHom (R : Type*) [CommRing R] : MonoidAlgebra R W →ₐ[R] R :=
  MonoidAlgebra.lift R R W (cs.signMap R)

/-- `cs.signAlgHom R` sends `MonoidAlgebra.single w r` to `r * (-1)^{ℓ(w)}`. -/
@[simp]
theorem signAlgHom_single (R : Type*) [CommRing R] (w : W) (r : R) :
    cs.signAlgHom R (MonoidAlgebra.single w r) = r * (-1 : R) ^ cs.length w := by
  simp [signAlgHom, MonoidAlgebra.lift_single]

/-- Evaluating `Group.evalGroupAlgebra k W (cs.signCharacter k)` on `x : MonoidAlgebra ℚ W`
coincides with `algebraMap ℚ k (cs.signAlgHom ℚ x)`. -/
theorem evalGroupAlgebra_signCharacter (k : Type*) [Field k] [CharZero k]
    (x : MonoidAlgebra ℚ W) :
    Group.evalGroupAlgebra k W (cs.signCharacter k) x = algebraMap ℚ k (cs.signAlgHom ℚ x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply]
    simp only [Group.evalGroupAlgebra_single_one, signCharacter_apply, signAlgHom_single, one_mul,
      map_pow, map_neg, map_one]
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]
  | smul r x ih =>
    rw [map_smul, ih, map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def]

/-- Evaluating `Group.evalGroupAlgebra k W f` on `cs.minimalCosetSum ℚ J` sums `f` over
`cs.minimalCosetRepFinset J`. -/
theorem evalGroupAlgebra_minimalCosetSum {k : Type*} [Field k] [CharZero k] [Finite W]
    (f : W → k) (J : Set B) :
    Group.evalGroupAlgebra k W f (cs.minimalCosetSum ℚ J) =
      ∑ w ∈ cs.minimalCosetRepFinset J, f w := by
  rw [cs.minimalCosetSum_def ℚ J, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ Group.evalGroupAlgebra_single_one f w

end SignCharacter

/-! ### Mackey coset product bijection and Solomon's homomorphism -/

section SolomonHom

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def cosetQuotientProdBackward (I J : Set B)
    (q : Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
      W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val)) :
    (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J) :=
  let d := q.1.val
  let hd := q.1.property
  Quotient.liftOn q.2
    (fun g : W ↦ ((g * d : W ⧸ cs.parabolic I), (g : W ⧸ cs.parabolic J)))
    (fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ cs.parabolic (cs.kilmoyerSet J I d) := by
        simpa only [QuotientGroup.leftRel_apply] using hrel
      rw [← cs.parabolic_inf_conj_eq_parabolic_kilmoyerSet hd] at hmem
      have hJ : g₁⁻¹ * g₂ ∈ cs.parabolic J := hmem.1
      have hI : (g₁ * d)⁻¹ * (g₂ * d) ∈ cs.parabolic I := by
        have hconj : g₁⁻¹ * g₂ ∈ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic I) :=
          hmem.2
        rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hconj
        simpa only [mul_inv_rev, mul_assoc] using hconj
      exact Prod.ext (QuotientGroup.eq.mpr hI) (QuotientGroup.eq.mpr hJ))

private lemma cosetQuotientProdBackward_mk {I J : Set B}
    (d : {d : W // cs.IsMinimalDoubleCosetRep J I d}) (g : W) :
    cosetQuotientProdBackward cs I J ⟨d, QuotientGroup.mk g⟩ =
      (QuotientGroup.mk (g * d.val), QuotientGroup.mk g) := rfl

private noncomputable def cosetQuotientProdForward (I J : Set B)
    (p : (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J)) :
    Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
      W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val) :=
  let x := Quotient.out p.1
  let y := Quotient.out p.2
  let d := cs.minimalDoubleCosetRep J I (y⁻¹ * x)
  have hd : cs.IsMinimalDoubleCosetRep J I d :=
    cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep J I (y⁻¹ * x)
  have hmem : y⁻¹ * x ∈ DoubleCoset.doubleCoset d (cs.parabolic J) (cs.parabolic I) := by
    rw [DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset J I (y⁻¹ * x))]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  let k := (DoubleCoset.mem_doubleCoset.mp hmem).choose
  ⟨⟨d, hd⟩, QuotientGroup.mk (y * k)⟩

private lemma sigma_coset_eq_of_eq {I J : Set B}
    {d₁ d₂ : {d : W // cs.IsMinimalDoubleCosetRep J I d}} (hd : d₁ = d₂) {a b : W}
    (hab : a⁻¹ * b ∈ cs.parabolic (cs.kilmoyerSet J I d₂.val)) :
    (⟨d₁, (QuotientGroup.mk a : W ⧸ cs.parabolic (cs.kilmoyerSet J I d₁.val))⟩ :
      Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val)) =
      ⟨d₂, QuotientGroup.mk b⟩ := by
  subst hd
  exact congrArg
    (fun q : W ⧸ cs.parabolic (cs.kilmoyerSet J I d₁.val) ↦
      (⟨d₁, q⟩ : Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val)))
    (QuotientGroup.eq.mpr hab)

private lemma sigma_fixed_eq_of_sigma_eq {α : Type*} {β : α → Type*}
    {P : ∀ a, β a → Prop} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩) (h₁ : P a₁ b₁) (h₂ : P a₂ b₂) :
    (⟨a₁, ⟨b₁, h₁⟩⟩ : Σ a, {b : β a // P a b}) = ⟨a₂, ⟨b₂, h₂⟩⟩ := by
  cases h
  rfl

/-- **Mackey coset product bijection**:
`(W ⧸ W_I) × (W ⧸ W_J) ≃ Σ d : X_{J,I}, W ⧸ W_{K(J, I, d)}`,
which is `W`-equivariant for the diagonal left action on the left and left multiplication in each
fiber on the right. -/
noncomputable def cosetQuotientProdEquiv (I J : Set B) :
    (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J) ≃
      Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val) where
  toFun := cosetQuotientProdForward cs I J
  invFun := cosetQuotientProdBackward cs I J
  left_inv p := by
    dsimp only [cosetQuotientProdForward]
    set x := Quotient.out p.1
    set y := Quotient.out p.2
    set d := cs.minimalDoubleCosetRep J I (y⁻¹ * x)
    have hmem : y⁻¹ * x ∈ DoubleCoset.doubleCoset d (cs.parabolic J) (cs.parabolic I) := by
      rw [DoubleCoset.doubleCoset_eq_of_mem
        (cs.minimalDoubleCosetRep_mem_doubleCoset J I (y⁻¹ * x))]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    have hex := DoubleCoset.mem_doubleCoset.mp hmem
    set k := hex.choose
    obtain ⟨hkJ, h, hhI, hprod⟩ := hex.choose_spec
    rw [cosetQuotientProdBackward_mk]
    have hx_mk : (QuotientGroup.mk x : W ⧸ cs.parabolic I) = p.1 := Quotient.out_eq p.1
    have hy_mk : (QuotientGroup.mk y : W ⧸ cs.parabolic J) = p.2 := Quotient.out_eq p.2
    refine Prod.ext ?_ ?_
    · have h1 : QuotientGroup.mk (y * k * d) = (QuotientGroup.mk x : W ⧸ cs.parabolic I) := by
        refine QuotientGroup.eq.mpr ?_
        have heq : (y * k * d)⁻¹ * x = h := by
          calc (y * k * d)⁻¹ * x
              = d⁻¹ * k⁻¹ * (y⁻¹ * x) := by simp only [mul_inv_rev, mul_assoc]
            _ = d⁻¹ * k⁻¹ * (k * d * h) := by rw [hprod]
            _ = h := by group
        rw [heq]
        exact hhI
      exact h1.trans hx_mk
    · have h2 : QuotientGroup.mk (y * k) = (QuotientGroup.mk y : W ⧸ cs.parabolic J) := by
        refine QuotientGroup.eq.mpr ?_
        have heq : (y * k)⁻¹ * y = k⁻¹ := by group
        rw [heq]
        exact (cs.parabolic J).inv_mem hkJ
      exact h2.trans hy_mk
  right_inv q := by
    rcases q with ⟨⟨d, hd⟩, q₀⟩
    refine Quotient.inductionOn q₀ fun g ↦ ?_
    change cosetQuotientProdForward cs I J
        (cosetQuotientProdBackward cs I J ⟨⟨d, hd⟩, QuotientGroup.mk g⟩) =
      ⟨⟨d, hd⟩, QuotientGroup.mk g⟩
    rw [cosetQuotientProdBackward_mk]
    dsimp only [cosetQuotientProdForward]
    set x := Quotient.out (QuotientGroup.mk (g * d) : W ⧸ cs.parabolic I)
    set y := Quotient.out (QuotientGroup.mk g : W ⧸ cs.parabolic J)
    have hx_rel : x⁻¹ * (g * d) ∈ cs.parabolic I :=
      QuotientGroup.eq.mp (Quotient.out_eq _)
    have hy_rel : y⁻¹ * g ∈ cs.parabolic J :=
      QuotientGroup.eq.mp (Quotient.out_eq _)
    have hd_mem : d ∈ DoubleCoset.doubleCoset (y⁻¹ * x) (cs.parabolic J) (cs.parabolic I) := by
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(y⁻¹ * g)⁻¹, (cs.parabolic J).inv_mem hy_rel,
        x⁻¹ * (g * d), hx_rel, ?_⟩
      group
    have hd_eq : cs.minimalDoubleCosetRep J I (y⁻¹ * x) = d := by
      symm
      exact cs.eq_minimalDoubleCosetRep_iff.mpr ⟨hd, hd_mem⟩
    have hex := DoubleCoset.mem_doubleCoset.mp (by
      rw [DoubleCoset.doubleCoset_eq_of_mem
        (cs.minimalDoubleCosetRep_mem_doubleCoset J I (y⁻¹ * x))]
      exact DoubleCoset.mem_doubleCoset_self _ _ _)
    set k := hex.choose
    obtain ⟨hkJ, h, hhI, hprod⟩ := hex.choose_spec
    have hcos_eq : (y * k)⁻¹ * g ∈ cs.parabolic (cs.kilmoyerSet J I d) := by
      rw [← cs.parabolic_inf_conj_eq_parabolic_kilmoyerSet hd]
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
      · have heq : (y * k)⁻¹ * g = k⁻¹ * (y⁻¹ * g) := by group
        rw [heq]
        exact (cs.parabolic J).mul_mem ((cs.parabolic J).inv_mem hkJ) hy_rel
      · rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
        have hr : y⁻¹ * x = k * d * h := by
          calc y⁻¹ * x = k * cs.minimalDoubleCosetRep J I (y⁻¹ * x) * h := hprod
            _ = k * d * h := by rw [hd_eq]
        have heq : d⁻¹ * ((y * k)⁻¹ * g) * d = h * (x⁻¹ * (g * d)) := by
          calc d⁻¹ * ((y * k)⁻¹ * g) * d
              = (k * d)⁻¹ * (y⁻¹ * g * d) := by group
            _ = (k * d)⁻¹ * ((y⁻¹ * x) * (x⁻¹ * (g * d))) := by group
            _ = (k * d)⁻¹ * ((k * d * h) * (x⁻¹ * (g * d))) := by rw [hr]
            _ = h * (x⁻¹ * (g * d)) := by group
        rw [heq]
        exact (cs.parabolic I).mul_mem hhI hx_rel
    exact sigma_coset_eq_of_eq cs (Subtype.ext hd_eq) hcos_eq

/-- `cs.cosetQuotientProdEquiv I J` is `W`-equivariant: `g • p` maps to the same double-coset
index `d` and left-translated fiber coset `g • q`. -/
theorem cosetQuotientProdEquiv_smul (I J : Set B) (g : W)
    (p : (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J)) :
    cs.cosetQuotientProdEquiv I J (g • p) =
      ⟨(cs.cosetQuotientProdEquiv I J p).1, g • (cs.cosetQuotientProdEquiv I J p).2⟩ := by
  rcases hq : cs.cosetQuotientProdEquiv I J p with ⟨d, q⟩
  have hp : p = cosetQuotientProdBackward cs I J ⟨d, q⟩ :=
    (cs.cosetQuotientProdEquiv I J).eq_symm_apply.mpr hq
  rw [hp]
  refine Quotient.inductionOn q fun x ↦ ?_
  have hbw : g • cosetQuotientProdBackward cs I J ⟨d, QuotientGroup.mk x⟩ =
      cosetQuotientProdBackward cs I J ⟨d, g • QuotientGroup.mk x⟩ := by
    rw [cosetQuotientProdBackward_mk]
    change (QuotientGroup.mk (g * (x * d.val)), QuotientGroup.mk (g * x)) =
      cosetQuotientProdBackward cs I J ⟨d, QuotientGroup.mk (g * x)⟩
    rw [cosetQuotientProdBackward_mk, mul_assoc]
  rw [hbw]
  exact (cs.cosetQuotientProdEquiv I J).apply_symm_apply _

/-- The permutation character `Ind_{W_J}^W 1_{W_J} : W → k` of a parabolic subgroup `W_J ≤ W`.
-/
noncomputable def indTrivialCharacter (k : Type*) [Field k] (J : Set B) : W → k :=
  ((Representation.trivial k (cs.parabolic J) k).ind (cs.parabolic J).subtype).character

/-- `cs.indTrivialCharacter k J g` counts fixed cosets `{q : W ⧸ W_J // g • q = q}`. -/
theorem indTrivialCharacter_apply (k : Type*) [Field k] [Finite W] (J : Set B) (g : W) :
    cs.indTrivialCharacter k J g =
      (Nat.card {q : W ⧸ cs.parabolic J // g • q = q} : k) :=
  TauCeti.char_ind_trivial k (cs.parabolic J) g

/-- `cs.indTrivialCharacter k J` is a virtual character of `W`. -/
theorem indTrivialCharacter_mem_virtualCharacters (k : Type*) [Field k] [Finite W] (J : Set B) :
    cs.indTrivialCharacter k J ∈ TauCeti.virtualCharacters k W := by
  have hchar :
      (FDRep.ofShrink
        ((Representation.trivial k (cs.parabolic J) k).ind (cs.parabolic J).subtype)).character =
        cs.indTrivialCharacter k J := by
    ext g
    exact FDRep.character_ofShrink _ g
  rw [← hchar]
  exact TauCeti.character_mem_virtualCharacters _

/-- `cs.indTrivialCharacter k J` belongs to `Group.rationalCharacterAlgebra k W`. -/
theorem indTrivialCharacter_mem_rationalCharacterAlgebra (k : Type*) [Field k] [CharZero k]
    [Finite W] (J : Set B) :
    cs.indTrivialCharacter k J ∈ Group.rationalCharacterAlgebra k W :=
  Group.mem_rationalCharacterAlgebra_of_mem_virtualCharacters
    (cs.indTrivialCharacter_mem_virtualCharacters k J)

/-- `cs.indTrivialCharacter k J` is a class function on `W`. -/
theorem indTrivialCharacter_mem_classFunction (k : Type*) [Field k] (J : Set B) :
    cs.indTrivialCharacter k J ∈ TauCeti.ClassFunction k W := by
  have h :
      (TauCeti.ClassFunction.ofCharacter
        ((Representation.trivial k (cs.parabolic J) k).ind (cs.parabolic J).subtype) : W → k) =
        cs.indTrivialCharacter k J := by
    ext g
    exact TauCeti.ClassFunction.ofCharacter_apply _ g
  rw [← h]
  exact (TauCeti.ClassFunction.ofCharacter
    ((Representation.trivial k (cs.parabolic J) k).ind (cs.parabolic J).subtype)).property

/-- `cs.indTrivialCharacter k Set.univ` is the constant trivial character `1`. -/
@[simp]
theorem indTrivialCharacter_univ (k : Type*) [Field k] [Finite W] :
    cs.indTrivialCharacter k Set.univ = 1 := by
  ext g
  rw [cs.indTrivialCharacter_apply, Pi.one_apply]
  have hsub : Subsingleton (W ⧸ cs.parabolic Set.univ) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ QuotientGroup.eq.mpr (by
      rw [cs.parabolic_univ]
      trivial)⟩
  have huniq : Unique {q : W ⧸ cs.parabolic Set.univ // g • q = q} :=
    ⟨⟨⟨QuotientGroup.mk 1, Subsingleton.elim _ _⟩⟩,
      fun ⟨a, _⟩ ↦ Subtype.ext (Subsingleton.elim a _)⟩
  rw [Nat.card_unique, Nat.cast_one]

/-- **Mackey product identity for parabolic permutation characters**:
`Ind_{W_I}^W 1 * Ind_{W_J}^W 1 = ∑_{d ∈ X_{J,I}} Ind_{W_{K(J, I, d)}}^W 1`. -/
theorem indTrivialCharacter_mul (k : Type*) [Field k] [Finite W] (I J : Set B) :
    cs.indTrivialCharacter k I * cs.indTrivialCharacter k J =
      ∑ d ∈ cs.minimalDoubleCosetRepFinset J I,
        cs.indTrivialCharacter k (cs.kilmoyerSet J I d) := by
  classical
  let _ := Fintype.ofFinite W
  ext g
  simp only [Pi.mul_apply, Finset.sum_apply, cs.indTrivialCharacter_apply]
  have hprod :
      Nat.card {q₁ : W ⧸ cs.parabolic I // g • q₁ = q₁} *
          Nat.card {q₂ : W ⧸ cs.parabolic J // g • q₂ = q₂} =
        Nat.card {p : (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J) // g • p = p} := by
    rw [← Nat.card_prod]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨⟨q₁, h₁⟩, ⟨q₂, h₂⟩⟩ ↦ ⟨(q₁, q₂), Prod.ext h₁ h₂⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.1, congrArg Prod.fst hp⟩, ⟨p.2, congrArg Prod.snd hp⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hfix :
      {p : (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J) // g • p = p} ≃
        Σ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
          {q : W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val) // g • q = q} :=
    { toFun := fun ⟨p, hp⟩ ↦
        let q := cs.cosetQuotientProdEquiv I J p
        ⟨q.1, ⟨q.2, by
          have hsmul := cs.cosetQuotientProdEquiv_smul I J g p
          rw [hp] at hsmul
          have h2 : q = ⟨q.1, g • q.2⟩ := hsmul
          have h2' := eq_of_heq (Sigma.ext_iff.mp h2).2
          exact h2'.symm⟩⟩
      invFun := fun ⟨d, ⟨q, hq⟩⟩ ↦
        ⟨(cs.cosetQuotientProdEquiv I J).symm ⟨d, q⟩, by
          apply (cs.cosetQuotientProdEquiv I J).injective
          rw [cs.cosetQuotientProdEquiv_smul, (cs.cosetQuotientProdEquiv I J).apply_symm_apply]
          exact Sigma.ext rfl (heq_of_eq hq)⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((cs.cosetQuotientProdEquiv I J).symm_apply_apply p)
      right_inv := fun ⟨d, ⟨q, hq⟩⟩ ↦ by
        dsimp only
        exact sigma_fixed_eq_of_sigma_eq (P := fun _ q' ↦ g • q' = q')
          ((Sigma.eta _).trans ((cs.cosetQuotientProdEquiv I J).apply_symm_apply ⟨d, q⟩)) _ hq }
  have hcard :
      Nat.card {p : (W ⧸ cs.parabolic I) × (W ⧸ cs.parabolic J) // g • p = p} =
        ∑ d ∈ cs.minimalDoubleCosetRepFinset J I,
          Nat.card {q : W ⧸ cs.parabolic (cs.kilmoyerSet J I d) // g • q = q} := by
    let _ : Fintype {d : W // cs.IsMinimalDoubleCosetRep J I d} := Fintype.ofFinite _
    let _ : ∀ d : {d : W // cs.IsMinimalDoubleCosetRep J I d},
        Fintype {q : W ⧸ cs.parabolic (cs.kilmoyerSet J I d.val) // g • q = q} :=
      fun _ ↦ Fintype.ofFinite _
    rw [Nat.card_congr hfix, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    exact (Finset.sum_subtype (cs.minimalDoubleCosetRepFinset J I)
      (fun _ ↦ cs.mem_minimalDoubleCosetRepFinset)
      fun d ↦ Nat.card {q : W ⧸ cs.parabolic (cs.kilmoyerSet J I d) // g • q = q}).symm
  rw [← Nat.cast_mul, hprod, hcard, Nat.cast_sum]

private noncomputable def solomonLinearMap [Finite W] (k : Type*) [Field k] [CharZero k] :
    cs.descentAlgebra ℚ →ₗ[ℚ] Group.rationalCharacterAlgebra k W :=
  (cs.basisMinimalCosetSum ℚ).constr ℚ fun J ↦
    ⟨cs.indTrivialCharacter k J, cs.indTrivialCharacter_mem_rationalCharacterAlgebra k J⟩

private lemma solomonLinearMap_basis [Finite W] (k : Type*) [Field k] [CharZero k] (J : Set B) :
    ((solomonLinearMap cs k (cs.basisMinimalCosetSum ℚ J) :
        Group.rationalCharacterAlgebra k W) : W → k) =
      cs.indTrivialCharacter k J := by
  rw [solomonLinearMap, Module.Basis.constr_basis]

private lemma solomonLinearMap_one [Finite W] (k : Type*) [Field k] [CharZero k] :
    solomonLinearMap cs k 1 = 1 := by
  have h1 : (1 : cs.descentAlgebra ℚ) = cs.basisMinimalCosetSum ℚ Set.univ := by
    ext1
    rw [OneMemClass.coe_one, cs.coe_basisMinimalCosetSum_apply, cs.minimalCosetSum_univ]
  rw [h1]
  ext1
  rw [solomonLinearMap_basis, OneMemClass.coe_one, cs.indTrivialCharacter_univ]

private lemma solomonLinearMap_mul [Finite W] (k : Type*) [Field k] [CharZero k]
    (a b : cs.descentAlgebra ℚ) :
    solomonLinearMap cs k (a * b) = solomonLinearMap cs k a * solomonLinearMap cs k b := by
  have ha : a ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  have hb : b ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, rfl⟩ := hy
      have hmul :
          cs.basisMinimalCosetSum ℚ I * cs.basisMinimalCosetSum ℚ J =
            ∑ d ∈ cs.minimalDoubleCosetRepFinset J I,
              cs.basisMinimalCosetSum ℚ (cs.kilmoyerSet J I d) := by
        ext1
        rw [Subalgebra.coe_mul, cs.coe_basisMinimalCosetSum_apply,
          cs.coe_basisMinimalCosetSum_apply]
        conv_rhs => rw [← (cs.descentAlgebra ℚ).val_apply, map_sum]
        simp only [Subalgebra.val_apply, cs.coe_basisMinimalCosetSum_apply]
        exact cs.minimalCosetSum_mul_minimalCosetSum ℚ I J
      rw [hmul, map_sum]
      ext1
      rw [Subalgebra.coe_mul]
      conv_lhs => rw [← (Group.rationalCharacterAlgebra k W).val_apply, map_sum]
      simp only [Subalgebra.val_apply, solomonLinearMap_basis]
      exact (cs.indTrivialCharacter_mul k I J).symm
    | zero => simp only [mul_zero, map_zero]
    | add y₁ y₂ _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | smul r y _ ih => simp only [mul_smul_comm, map_smul, ih]
  | zero => simp only [zero_mul, map_zero]
  | add x₁ x₂ _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | smul r x _ ih => simp only [smul_mul_assoc, map_smul, ih]

/-- **Solomon's homomorphism** `Φ : Σ_ℚ(W) →ₐ[ℚ] ℚ Irr(W)` sending each minimal coset sum `x_J`
to the permutation character `Ind_{W_J}^W 1_{W_J}`. -/
noncomputable def solomonHom [Finite W] (k : Type*) [Field k] [CharZero k] :
    cs.descentAlgebra ℚ →ₐ[ℚ] Group.rationalCharacterAlgebra k W where
  toFun := solomonLinearMap cs k
  map_zero' := (solomonLinearMap cs k).map_zero
  map_add' := (solomonLinearMap cs k).map_add
  map_one' := solomonLinearMap_one cs k
  map_mul' := solomonLinearMap_mul cs k
  commutes' r := by
    change solomonLinearMap cs k (algebraMap ℚ (cs.descentAlgebra ℚ) r) =
      algebraMap ℚ (Group.rationalCharacterAlgebra k W) r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, solomonLinearMap_one,
      Algebra.algebraMap_eq_smul_one]

/-- On each minimal coset sum `cs.minimalCosetSum ℚ J`, `cs.solomonHom k` evaluates to
`cs.indTrivialCharacter k J`. -/
@[simp]
theorem solomonHom_minimalCosetSum [Finite W] (k : Type*) [Field k] [CharZero k] (J : Set B) :
    ((cs.solomonHom k
        ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ :
        Group.rationalCharacterAlgebra k W) : W → k) =
      cs.indTrivialCharacter k J := by
  have hmem :
      (⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ :
        cs.descentAlgebra ℚ) = cs.basisMinimalCosetSum ℚ J := by
    ext1
    exact (cs.coe_basisMinimalCosetSum_apply ℚ J).symm
  rw [hmem]
  exact solomonLinearMap_basis cs k J

private lemma sum_parabolic_signCharacter (k : Type*) [Field k] (J : Set B)
    [Fintype (cs.parabolic J)] :
    ∑ h : cs.parabolic J, cs.signCharacter k h.val = if J = ∅ then 1 else 0 := by
  classical
  by_cases hJ : J = ∅
  · subst hJ
    rw [ite_eq_left rfl]
    have hbot : cs.parabolic (∅ : Set B) = ⊥ := cs.parabolic_empty
    rw [Finset.sum_eq_single (1 : cs.parabolic ∅)]
    · simp
    · intro h _ hne
      exfalso
      apply hne
      ext1
      exact Subgroup.mem_bot.mp (hbot ▸ h.property)
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · rw [ite_eq_right hJ]
    obtain ⟨j, hj⟩ := Set.ne_empty_iff_nonempty.mp hJ
    refine Finset.sum_involution
      (fun (h : cs.parabolic J) _ ↦
        ⟨cs.simple j * h.val, mul_mem (cs.simple_mem_parabolic hj) h.property⟩)
      ?_ ?_ ?_ ?_
    · intro h _
      rw [cs.signCharacter_mul, cs.signCharacter_simple]
      ring
    · intro h _ _ heq
      have heq' := congrArg Subtype.val heq
      have h1 : cs.simple j * h.val = 1 * h.val := heq'.trans (one_mul h.val).symm
      exact cs.simple_ne_one j (mul_right_cancel h1)
    · intro h _; exact Finset.mem_univ _
    · intro h _
      ext1
      dsimp only
      rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]

private lemma characterPairing_indTrivial_signCharacter [Fintype W] (J : Set B) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter
          ((Representation.trivial ℚ (cs.parabolic J) ℚ).ind (cs.parabolic J).subtype))
        ⟨cs.signCharacter ℚ, cs.signCharacter_mem_classFunction ℚ⟩ =
      if J = ∅ then 1 else 0 := by
  classical
  let _ : Fintype (W ⧸ cs.parabolic J) := Fintype.ofFinite _
  let _ : Fintype (cs.parabolic J) := Fintype.ofFinite _
  rw [TauCeti.ClassFunction.characterPairing_apply]
  have hind_eq :
      (TauCeti.ClassFunction.ofCharacter
        ((Representation.trivial ℚ (cs.parabolic J) ℚ).ind (cs.parabolic J).subtype) : W → ℚ) =
        cs.indTrivialCharacter ℚ J := by
    ext g
    exact TauCeti.ClassFunction.ofCharacter_apply _ g
  rw [hind_eq]
  change (Nat.card W : ℚ)⁻¹ * ∑ g : W,
      cs.indTrivialCharacter ℚ J g * cs.signCharacter ℚ g⁻¹ = if J = ∅ then 1 else 0
  simp only [cs.indTrivialCharacter_apply, cs.signCharacter_inv]
  have hsum :
      ∑ g : W, ((Nat.card {q : W ⧸ cs.parabolic J // g • q = q} : ℚ) * cs.signCharacter ℚ g) =
        ∑ _q : W ⧸ cs.parabolic J, ∑ h : cs.parabolic J, cs.signCharacter ℚ h.val := by
    have hcard : ∀ g : W,
        (Nat.card {q : W ⧸ cs.parabolic J // g • q = q} : ℚ) * cs.signCharacter ℚ g =
          ∑ q : W ⧸ cs.parabolic J, if g • q = q then cs.signCharacter ℚ g else 0 := by
      intro g
      let _ : Fintype {q : W ⧸ cs.parabolic J // g • q = q} := Fintype.ofFinite _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let x := Quotient.out q
    have hq_mk : (QuotientGroup.mk x : W ⧸ cs.parabolic J) = q := Quotient.out_eq q
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (g : W) hg ↦ ⟨x⁻¹ * g * x, by
        have hg' : (QuotientGroup.mk (g * x) : W ⧸ cs.parabolic J) = QuotientGroup.mk x := by
          have hg0 : g • q = q := (Finset.mem_filter.mp hg).2
          rw [← hq_mk] at hg0
          exact hg0
        have hmem : (g * x)⁻¹ * x ∈ cs.parabolic J := QuotientGroup.eq.mp hg'
        have heq : x⁻¹ * g * x = ((g * x)⁻¹ * x)⁻¹ := by group
        rw [heq]
        exact (cs.parabolic J).inv_mem hmem⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ _ g₂ _ heq
      have hval := congrArg Subtype.val heq
      dsimp only at hval
      exact mul_left_cancel (mul_right_cancel hval)
    · intro h _
      refine ⟨x * h.val * x⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← hq_mk]
        change QuotientGroup.mk (x * h.val * x⁻¹ * x) = QuotientGroup.mk x
        refine QuotientGroup.eq.mpr ?_
        have heq : (x * h.val * x⁻¹ * x)⁻¹ * x = h.val⁻¹ := by group
        rw [heq]
        exact (cs.parabolic J).inv_mem h.property
      · ext1; group
    · intro g _
      simp only [cs.signCharacter_mul, cs.signCharacter_inv]
      have hsq : cs.signCharacter ℚ x * cs.signCharacter ℚ x = 1 := by
        rw [cs.signCharacter_apply, ← pow_add, ← two_mul]
        exact (even_two_mul _).neg_one_pow
      calc cs.signCharacter ℚ g
          = 1 * cs.signCharacter ℚ g := (one_mul _).symm
        _ = (cs.signCharacter ℚ x * cs.signCharacter ℚ x) * cs.signCharacter ℚ g := by rw [hsq]
        _ = cs.signCharacter ℚ x * cs.signCharacter ℚ g * cs.signCharacter ℚ x := by ring
  rw [hsum]
  simp_rw [sum_parabolic_signCharacter]
  by_cases hJ : J = ∅
  · simp only [hJ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_eq : Fintype.card (W ⧸ cs.parabolic ∅) = Nat.card W := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      exact
        { toFun := fun q ↦ Quotient.liftOn q id fun a b hab ↦ by
            have hmem : a⁻¹ * b ∈ cs.parabolic ∅ := by
              simpa only [QuotientGroup.leftRel_apply] using hab
            rw [cs.parabolic_empty, Subgroup.mem_bot] at hmem
            exact eq_of_inv_mul_eq_one hmem
          invFun := QuotientGroup.mk
          left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq]
    have hne : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := W)).ne'
    exact inv_mul_cancel₀ hne
  · simp only [hJ, ↓reduceIte, Finset.sum_const_zero, mul_zero]

private lemma sum_powerset_neg_one_pow_rat [DecidableEq B] (s : Finset B) :
    ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ t ∈ s.powerset.image (insert a), (-1 : ℚ) ^ t.card =
            - ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card := by
        rw [Finset.sum_image]
        · have hcongr : ∀ t ∈ s.powerset,
              (-1 : ℚ) ^ (insert a t).card = - ((-1 : ℚ) ^ t.card) := by
            intro t ht
            have hat : a ∉ t := fun h ↦ has (Finset.mem_powerset.mp ht h)
            rw [Finset.card_insert_of_notMem hat, pow_succ', neg_one_mul]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib]
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h ↦ has (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h ↦ has (Finset.mem_powerset.mp hy h)
          have h1 := congrArg (fun u ↦ Finset.erase u a) hxy
          simpa only [Finset.erase_insert hax, Finset.erase_insert hay] using h1
      rw [himg, add_neg_cancel, ite_eq_right (Finset.insert_nonempty a s).ne_empty]
    · refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      rw [Finset.mem_image] at ht₂
      obtain ⟨u, _, rfl⟩ := ht₂
      exact has (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

private lemma sum_subset_neg_one_pow_rat [Finite W] (S : Set B)
    [Decidable (S = ∅)] [DecidablePred (fun I : Set B ↦ I ⊆ S)] :
    (∑ I ∈ cs.supersetFinset ∅, if I ⊆ S then (-1 : ℚ) ^ I.ncard else 0) =
      if S = ∅ then 1 else 0 := by
  classical
  have : Finite B := Finite.of_injective cs.simple cs.simple_injective
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite (Set B)
  rw [← Finset.sum_filter]
  let T : Finset B := S.toFinset
  have hbij :
      ∑ I ∈ (cs.supersetFinset ∅).filter (fun I ↦ I ⊆ S), (-1 : ℚ) ^ I.ncard =
        ∑ t ∈ T.powerset, (-1 : ℚ) ^ t.card := by
    refine Finset.sum_bij (fun I _ ↦ I.toFinset) ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset]
      intro b hb
      simp only [Finset.mem_filter, Set.mem_toFinset, T] at hI hb ⊢
      exact hI.2 hb
    · intro I₁ _ I₂ _ heq
      ext b
      have hb := Finset.ext_iff.mp heq b
      simpa only [Set.mem_toFinset] using hb
    · intro t ht
      rw [Finset.mem_powerset] at ht
      refine ⟨(t : Set B), Finset.mem_filter.mpr ⟨cs.mem_supersetFinset.mpr (Set.empty_subset _),
        fun b hb ↦ by
          have hbt := ht hb
          simpa only [T, Set.mem_toFinset] using hbt⟩, by
        ext b
        simp only [Set.mem_toFinset, Finset.mem_coe]⟩
    · intro I _
      rw [Set.ncard_eq_toFinset_card']
  rw [hbij, sum_powerset_neg_one_pow_rat]
  have hTEq : T = ∅ ↔ S = ∅ := by
    rw [← Finset.coe_eq_empty, Set.coe_toFinset]
  split_ifs with hT hS₁ hS₂
  · rfl
  · exact absurd (hTEq.mp hT) hS₁
  · exact absurd (hTEq.mpr hS₂) hT
  · rfl

private lemma solomonHom_eval_longestElement [Finite W] (k : Type*) [Field k] [CharZero k] :
    ((cs.solomonHom k
        ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ :
        Group.rationalCharacterAlgebra k W) : W → k) =
      ∑ J ∈ cs.supersetFinset ∅, ((-1 : k) ^ J.ncard) • cs.indTrivialCharacter k J := by
  have hw0 :
      (⟨MonoidAlgebra.single cs.longestElement (1 : ℚ),
          cs.longestElement_mem_descentAlgebra ℚ⟩ : cs.descentAlgebra ℚ) =
        ∑ J ∈ cs.supersetFinset ∅,
          ((-1 : ℚ) ^ J.ncard) •
            ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ := by
    ext1
    conv_rhs => rw [← (cs.descentAlgebra ℚ).val_apply, map_sum]
    simp only [Subalgebra.val_apply, SetLike.val_smul]
    exact cs.longestElement_eq_sum_minimalCosetSum ℚ
  rw [hw0, map_sum]
  conv_lhs => rw [← (Group.rationalCharacterAlgebra k W).val_apply, map_sum]
  simp only [Subalgebra.val_apply, map_smul, cs.solomonHom_minimalCosetSum]
  ext g
  simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one]

private lemma solomonHom_longestElement_rat [Finite W] :
    ((cs.solomonHom ℚ
        ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ :
        Group.rationalCharacterAlgebra ℚ W) : W → ℚ) =
      cs.signCharacter ℚ := by
  classical
  let _ := Fintype.ofFinite W
  let indClass (J : Set B) : TauCeti.ClassFunction ℚ W :=
    TauCeti.ClassFunction.ofCharacter
      ((Representation.trivial ℚ (cs.parabolic J) ℚ).ind (cs.parabolic J).subtype)
  let χ : TauCeti.ClassFunction ℚ W :=
    ∑ J ∈ cs.supersetFinset ∅, ((-1 : ℚ) ^ J.ncard) • indClass J
  let ε : TauCeti.ClassFunction ℚ W :=
    ⟨cs.signCharacter ℚ, cs.signCharacter_mem_classFunction ℚ⟩
  have hindClass_coe (J : Set B) : (indClass J : W → ℚ) = cs.indTrivialCharacter ℚ J := by
    ext g
    exact TauCeti.ClassFunction.ofCharacter_apply _ g
  have hχ_coe : (χ : W → ℚ) =
      ((cs.solomonHom ℚ
        ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ :
        Group.rationalCharacterAlgebra ℚ W) : W → ℚ) := by
    rw [cs.solomonHom_eval_longestElement ℚ]
    ext g
    simp only [χ, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hindClass_coe]
  have hχχ : TauCeti.ClassFunction.characterPairing χ χ = 1 := by
    dsimp only [χ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hpair : ∀ I J : Set B,
        TauCeti.ClassFunction.characterPairing (indClass I) (indClass J) =
          ∑ d : W, if cs.IsMinimalDoubleCosetRep I J d then (1 : ℚ) else 0 := by
      intro I J
      have hU : IsUnit (Nat.card W : ℚ) :=
        IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := W)).ne')
      rw [TauCeti.characterPairing_ind_trivial_eq_card_doubleCosetQuotient ℚ _ _ hU,
        ← cs.card_minimalDoubleCosetRepFinset I J]
      have hfin : (cs.minimalDoubleCosetRepFinset I J).card =
          (Finset.univ.filter fun d : W ↦ cs.IsMinimalDoubleCosetRep I J d).card :=
        congrArg Finset.card (by
          ext d
          simp only [cs.mem_minimalDoubleCosetRepFinset, Finset.mem_filter, Finset.mem_univ,
            true_and])
      rw [hfin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hpair, Finset.mul_sum]
    have hswap :
        ∑ J ∈ cs.supersetFinset ∅, ∑ I ∈ cs.supersetFinset ∅, ∑ d : W,
            (-1 : ℚ) ^ J.ncard * ((-1 : ℚ) ^ I.ncard *
              if cs.IsMinimalDoubleCosetRep I J d then 1 else 0) =
          ∑ d : W,
            (∑ I ∈ cs.supersetFinset ∅,
              if I ⊆ cs.rightAscentSet d⁻¹ then (-1 : ℚ) ^ I.ncard else 0) *
            (∑ J ∈ cs.supersetFinset ∅,
              if J ⊆ cs.rightAscentSet d then (-1 : ℚ) ^ J.ncard else 0) := by
      conv_lhs =>
        arg 2
        ext J
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
      have hiff : cs.IsMinimalDoubleCosetRep J I d ↔
          J ⊆ cs.rightAscentSet d⁻¹ ∧ I ⊆ cs.rightAscentSet d := by
        rw [cs.isMinimalDoubleCosetRep_iff]
        constructor
        · rintro ⟨hL, hR⟩
          exact ⟨fun j hj ↦ by
            rw [cs.mem_rightAscentSet, cs.isRightDescent_inv_iff]
            exact hL j hj, fun i hi ↦ cs.mem_rightAscentSet.mpr (hR i hi)⟩
        · rintro ⟨hL, hR⟩
          exact ⟨fun j hj ↦ by
            have hinv := cs.mem_rightAscentSet.mp (hL hj)
            rwa [cs.isRightDescent_inv_iff] at hinv,
            fun i hi ↦ cs.mem_rightAscentSet.mp (hR hi)⟩
      by_cases hI : I ⊆ cs.rightAscentSet d <;> by_cases hJ : J ⊆ cs.rightAscentSet d⁻¹ <;>
        simp [hiff, hI, hJ, mul_comm]
    rw [hswap]
    simp_rw [sum_subset_neg_one_pow_rat]
    have hlong_inv : cs.longestElement⁻¹ = cs.longestElement := by
      rw [← PaperLib.CoxeterSystem.parabolicLongestElement_univ cs,
        PaperLib.CoxeterSystem.parabolicLongestElement_inv cs]
    have heq_long : ∀ d : W, cs.rightAscentSet d = ∅ ↔ d = cs.longestElement := by
      intro d
      rw [← cs.mem_rightAscentClass, cs.rightAscentClass_empty, Set.mem_singleton_iff]
    have hterm : ∀ d : W,
        (if cs.rightAscentSet d⁻¹ = ∅ then (1 : ℚ) else 0) *
          (if cs.rightAscentSet d = ∅ then 1 else 0) =
          if d = cs.longestElement then (1 : ℚ) else 0 := by
      intro d
      by_cases hd : d = cs.longestElement
      · subst hd
        rw [hlong_inv]
        have he := (heq_long cs.longestElement).mpr rfl
        simp [he]
      · have hne : cs.rightAscentSet d ≠ ∅ := mt (heq_long d).mp hd
        simp [hd, hne]
    simp_rw [hterm]
    simp
  have hχε : TauCeti.ClassFunction.characterPairing χ ε = 1 := by
    dsimp only [χ]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hpair_sign : ∀ J : Set B,
        TauCeti.ClassFunction.characterPairing (indClass J) ε =
          if J = ∅ then 1 else 0 :=
      fun J ↦ characterPairing_indTrivial_signCharacter cs J
    simp_rw [hpair_sign]
    have hterm : ∀ J : Set B,
        (-1 : ℚ) ^ J.ncard * (if J = ∅ then (1 : ℚ) else 0) =
          if J = ∅ then 1 else 0 := by
      intro J
      by_cases hJ : J = ∅
      · subst hJ; simp
      · simp [hJ]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (cs.self_mem_supersetFinset ∅) h]
  have hεε : TauCeti.ClassFunction.characterPairing ε ε = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    have hsq : ∀ g : W, ε.val g * ε.val g⁻¹ = 1 := by
      intro g
      change cs.signCharacter ℚ g * cs.signCharacter ℚ g⁻¹ = 1
      rw [cs.signCharacter_inv, cs.signCharacter_apply, ← pow_add, ← two_mul]
      exact (even_two_mul _).neg_one_pow
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
    have hne : (Nat.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := W)).ne'
    exact inv_mul_cancel₀ hne
  have hdiff : TauCeti.ClassFunction.characterPairing (χ - ε) (χ - ε) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, TauCeti.ClassFunction.characterPairing_symm ε χ,
      hχχ, hχε, hεε]
    ring
  have hinv_diff : ∀ g : W, (χ - ε).val g⁻¹ = (χ - ε).val g := by
    intro g
    have hχinv : χ.val g⁻¹ = χ.val g := by
      simp only [χ, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hindClass_coe, cs.indTrivialCharacter_apply]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 2
      refine Nat.card_congr ?_
      exact
        { toFun := fun ⟨q, hq⟩ ↦ ⟨q, (inv_smul_eq_iff.mp hq).symm⟩
          invFun := fun ⟨q, hq⟩ ↦ ⟨q, inv_smul_eq_iff.mpr hq.symm⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hεinv : ε.val g⁻¹ = ε.val g := cs.signCharacter_inv ℚ g
    change χ.val g⁻¹ - ε.val g⁻¹ = χ.val g - ε.val g
    rw [hχinv, hεinv]
  rw [TauCeti.ClassFunction.characterPairing_apply] at hdiff
  have hsum_sq : (Nat.card W : ℚ)⁻¹ * ∑ g : W, ((χ - ε).val g) ^ 2 = 0 := by
    simpa only [hinv_diff, sq] using hdiff
  have hinv_ne : (Nat.card W : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := W)).ne')
  have hsum0 : ∑ g : W, ((χ - ε).val g) ^ 2 = 0 :=
    (mul_eq_zero.mp hsum_sq).resolve_left hinv_ne
  have hpt : ∀ g : W, χ.val g = ε.val g := by
    intro g
    have hg :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ sq_nonneg ((χ - ε).val g))).mp hsum0
        g (Finset.mem_univ g)
    have h0 : (χ - ε).val g = 0 := sq_eq_zero_iff.mp hg
    exact sub_eq_zero.mp h0
  rw [← hχ_coe]
  ext g
  exact hpt g

/-- **Solomon's longest-element identity**: `Φ(w_0) = ε`. -/
theorem solomonHom_longestElement [Finite W] (k : Type*) [Field k] [CharZero k] :
    ((cs.solomonHom k
        ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ :
        Group.rationalCharacterAlgebra k W) : W → k) =
      cs.signCharacter k := by
  let _ := Fintype.ofFinite W
  have hrat := congrFun (solomonHom_longestElement_rat cs)
  rw [cs.solomonHom_eval_longestElement k]
  ext g
  have hval :
      (∑ J ∈ cs.supersetFinset ∅, ((-1 : k) ^ J.ncard) • cs.indTrivialCharacter k J) g =
        algebraMap ℚ k
          ((∑ J ∈ cs.supersetFinset ∅,
              ((-1 : ℚ) ^ J.ncard) • cs.indTrivialCharacter ℚ J) g) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cs.indTrivialCharacter_apply,
      map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hval, ← cs.solomonHom_eval_longestElement ℚ, hrat g, cs.signCharacter_apply]
  simp

/-- Conjugacy equivalence of subsets of simple generators `I ∼_W J`: there exists `w ∈ W` such
that `w (cs.simple '' J) w⁻¹ = cs.simple '' I`. -/
def IsParabolicConj (I J : Set B) : Prop :=
  ∃ w : W, (fun x ↦ w * x * w⁻¹) '' (cs.simple '' J) = cs.simple '' I

/-- Definitional unfolding of `cs.IsParabolicConj`. -/
theorem isParabolicConj_def (I J : Set B) :
    cs.IsParabolicConj I J =
      ∃ w : W, (fun x ↦ w * x * w⁻¹) '' (cs.simple '' J) = cs.simple '' I := (rfl)

/-- If `I ∼_W J`, then `Φ(x_I) = Φ(x_J)`. -/
theorem solomonHom_minimalCosetSum_eq_of_isParabolicConj [Finite W] (k : Type*) [Field k]
    [CharZero k] {I J : Set B} (h : cs.IsParabolicConj I J) :
    cs.solomonHom k ⟨cs.minimalCosetSum ℚ I, cs.minimalCosetSum_mem_descentAlgebra ℚ I⟩ =
      cs.solomonHom k ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ := by
  ext1
  rw [cs.solomonHom_minimalCosetSum, cs.solomonHom_minimalCosetSum]
  obtain ⟨w, hw⟩ := h
  have hsub : Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic J) = cs.parabolic I := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, cs.parabolic_le_iff]
      intro j hj
      change w * cs.simple j * w⁻¹ ∈ cs.parabolic I
      have him : w * cs.simple j * w⁻¹ ∈ cs.simple '' I := by
        rw [← hw]
        exact ⟨cs.simple j, ⟨j, hj, rfl⟩, rfl⟩
      obtain ⟨i, hi, heq⟩ := him
      rw [← heq]
      exact cs.simple_mem_parabolic hi
    · rw [cs.parabolic_le_iff]
      intro i hi
      have him : cs.simple i ∈ (fun x ↦ w * x * w⁻¹) '' (cs.simple '' J) := by
        rw [hw]
        exact ⟨i, hi, rfl⟩
      obtain ⟨_, ⟨j, hj, rfl⟩, heq⟩ := him
      refine ⟨cs.simple j, cs.simple_mem_parabolic hj, ?_⟩
      exact heq
  ext g
  simp only [cs.indTrivialCharacter_apply]
  congr 1
  refine Nat.card_congr ?_
  have heq_sub : ∀ a : W,
      a ∈ cs.parabolic J ↔ w * a * w⁻¹ ∈ cs.parabolic I := by
    intro a
    rw [← hsub, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simp [mul_assoc]
  exact
    { toFun := fun ⟨q, hq⟩ ↦
        ⟨Quotient.liftOn q (fun a ↦ QuotientGroup.mk (a * w)) (fun a b hab ↦ by
          have ha : a⁻¹ * b ∈ cs.parabolic I := by
            simpa only [QuotientGroup.leftRel_apply] using hab
          refine QuotientGroup.eq.mpr ?_
          have hconj : w * ((a * w)⁻¹ * (b * w)) * w⁻¹ ∈ cs.parabolic I := by
            have heq : w * ((a * w)⁻¹ * (b * w)) * w⁻¹ = a⁻¹ * b := by group
            rw [heq]
            exact ha
          exact (heq_sub _).mpr hconj),
        by
          refine Quotient.inductionOn q (fun a hq' ↦ ?_) hq
          have ha : a⁻¹ * (g * a) ∈ cs.parabolic I := QuotientGroup.eq.mp hq'.symm
          change QuotientGroup.mk (g * (a * w)) = QuotientGroup.mk (a * w)
          refine QuotientGroup.eq.mpr ?_
          have hconj : w * ((g * (a * w))⁻¹ * (a * w)) * w⁻¹ ∈ cs.parabolic I := by
            have heq : w * ((g * (a * w))⁻¹ * (a * w)) * w⁻¹ = (a⁻¹ * (g * a))⁻¹ := by group
            rw [heq]
            exact (cs.parabolic I).inv_mem ha
          exact (heq_sub _).mpr hconj⟩
      invFun := fun ⟨q, hq⟩ ↦
        ⟨Quotient.liftOn q (fun b ↦ QuotientGroup.mk (b * w⁻¹)) (fun b c hbc ↦ by
          have hb : b⁻¹ * c ∈ cs.parabolic J := by
            simpa only [QuotientGroup.leftRel_apply] using hbc
          refine QuotientGroup.eq.mpr ?_
          have hconj : w * (b⁻¹ * c) * w⁻¹ ∈ cs.parabolic I := (heq_sub _).mp hb
          simpa only [mul_inv_rev, inv_inv, mul_assoc] using hconj),
        by
          refine Quotient.inductionOn q (fun b hq' ↦ ?_) hq
          have hb : b⁻¹ * (g * b) ∈ cs.parabolic J := QuotientGroup.eq.mp hq'.symm
          change QuotientGroup.mk (g * (b * w⁻¹)) = QuotientGroup.mk (b * w⁻¹)
          refine QuotientGroup.eq.mpr ?_
          have hconj : (g * (b * w⁻¹))⁻¹ * (b * w⁻¹) ∈ cs.parabolic I := by
            have heq : (g * (b * w⁻¹))⁻¹ * (b * w⁻¹) = w * (b⁻¹ * (g * b))⁻¹ * w⁻¹ := by group
            rw [heq]
            exact (heq_sub _).mp ((cs.parabolic J).inv_mem hb)
          exact hconj⟩
      left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
        refine Quotient.inductionOn q (fun a _ ↦ ?_) hq
        change QuotientGroup.mk (a * w * w⁻¹) = QuotientGroup.mk a
        rw [mul_assoc, mul_inv_cancel, mul_one]
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
        refine Quotient.inductionOn q (fun b _ ↦ ?_) hq
        change QuotientGroup.mk (b * w⁻¹ * w) = QuotientGroup.mk b
        rw [mul_assoc, inv_mul_cancel, mul_one] }

/-- Concrete non-vacuity witness for Solomon's homomorphism on `TauCeti.permCoxeterSystem 3`:
`{0}` and `{1}` are `S₃`-conjugate, so `Φ(x_{0}) = Φ(x_{1})` (nontrivial kernel), and `Φ(w₀)`
evaluates to `-1` at `s₀`. -/
theorem permThree_solomonHom_witness :
    let cs := TauCeti.permCoxeterSystem 3
    cs.IsParabolicConj {0} {1} ∧
      cs.solomonHom ℚ ⟨cs.minimalCosetSum ℚ {0}, cs.minimalCosetSum_mem_descentAlgebra ℚ {0}⟩ =
        cs.solomonHom ℚ ⟨cs.minimalCosetSum ℚ {1}, cs.minimalCosetSum_mem_descentAlgebra ℚ {1}⟩ ∧
      ((cs.solomonHom ℚ
          ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ :
          Group.rationalCharacterAlgebra ℚ (Equiv.Perm (Fin 3))) :
          Equiv.Perm (Fin 3) → ℚ) (cs.simple 0) = -1 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hs0 : cs.simple 0 = Equiv.swap (0 : Fin 3) 1 := by
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  have hs1 : cs.simple 1 = Equiv.swap (1 : Fin 3) 2 := by
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  let w : Equiv.Perm (Fin 3) := cs.simple 0 * cs.simple 1 * cs.simple 0
  have hconj_el : w * cs.simple 1 * w⁻¹ = cs.simple 0 := by
    dsimp only [w]
    rw [hs0, hs1]
    decide
  have hconj : cs.IsParabolicConj {0} {1} :=
    ⟨w, by simp [Set.image_singleton, hconj_el]⟩
  refine ⟨hconj, cs.solomonHom_minimalCosetSum_eq_of_isParabolicConj ℚ hconj, ?_⟩
  rw [cs.solomonHom_longestElement ℚ, cs.signCharacter_simple]

end SolomonHom

end CoxeterSystem
