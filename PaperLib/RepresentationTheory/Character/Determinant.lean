module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.LinearAlgebra.Determinant.TensorProduct
import TauCeti.LinearAlgebra.Trace.Prod

/-!
# Determinant Characters Over Commutative Rings and Commutator Obstructions

This module develops the multiplicative determinant character of a linear representation over an
arbitrary commutative ring, building on `Representation.detChar` from
`TauCeti.RepresentationTheory.Charpoly`, together with its functoriality, exactness on finite free
modules, contragredient dual, character twist, and tensor-product formulas, top exterior power
identification, degree-`2` Adams trace formula, and commutator subgroup obstructions:

1. **Determinant endomorphism and linear character**:
   - `Representation.detEnd`: the multiplicative monoid homomorphism `G →* R` sending `g` to
     `LinearMap.det (ρ g)` for any representation `ρ: Representation R G M` of a monoid `G` over a
     commutative ring `R`.
   - `Representation.detRep`: when `G` is a group, the rank-one determinant line representation
     `Representation.ofLinearCharacter ρ.detChar: Representation R G R` built over `TauCeti`'s
     determinant character `Representation.detChar : G →* Rˣ`.
   - `FDRep.detChar` and `FDRep.detFDRep`: bundled counterparts on `FDRep R G`.
2. **Functoriality, exactness, duals, twists, and tensor products**:
   - Isomorphism invariance (`Representation.detEnd_eq_of_equiv`,
     `Representation.detChar_eq_of_equiv`, `FDRep.detChar_eq_of_iso`), pullback along homomorphisms
     (`Representation.detEnd_comp`, extending `Representation.detChar_comp`), triviality
     (`Representation.detEnd_trivial`, extending `Representation.detChar_trivial`), and rank-one
     recovery (`Representation.detEnd_ofLinearCharacter`,
     `Representation.detChar_ofLinearCharacter`).
   - Multiplicativity across direct products (`Representation.detEnd_prod`,
     `Representation.detChar_prod`) and short exact sequences `0 → M₁ → M₂ → M₃ → 0` with finite
     free outer modules (`Representation.detEnd_eq_mul_of_exact`,
     `Representation.detChar_eq_mul_of_exact`, and `Subrepresentation.detChar_mul_quotient` over
     fields).
   - Contragredient dual (`Representation.detChar_dual`), character twist
     (`Representation.detEnd_charTwist`, `Representation.detChar_charTwist`), and tensor product
     (`Representation.detEnd_tprod`, `Representation.detChar_tprod`) on finite free modules.
3. **Top exterior power equivalence and degree-`2` Adams trace formula**:
   - `Representation.exteriorPowerTopEquivDetRep`: explicit `R[G]`-equivariant linear equivalence
     between `ρ.exteriorPower m` and `ρ.detRep` induced by a `Fin m`-indexed `R`-basis `b` of `M`.
   - `Representation.char_exteriorPower_finrank`: over a field `k`, the character of the top
     exterior power `⋀^(finrank k V) ρ` equals `g ↦ (ρ.detChar g: k)`.
   - `Representation.coe_detChar_eq_of_finrank_eq_two`: when `finrank k V = 2` and `(2: k) ≠ 0`,
     `(ρ.detChar g: k) = (ρ.character g ^ 2 - ρ.character (g ^ 2)) / 2`.
4. **Commutator subgroup obstruction, regular parity sign, and nontrivial witnesses**:
   - `Representation.commutator_le_ker_detChar` and `Representation.detChar_eq_one_of_isPerfect`:
     vanishing of `ρ.detChar` on `commutator G`, and triviality on every perfect group.
   - `Representation.detChar_leftRegular`: identification of `(leftRegular k G).detChar` with the
     permutation sign character `(TauCeti.signLinearCharacter k G).comp (MulAction.toPermHom G G)`.
   - `Representation.detChar_leftRegular_zmod_two_ne_one` and
     `Representation.detChar_alternatingGroup_fin_five_eq_one`: `[Nontrivial]` separation witnesses
     contrasting `Multiplicative (ZMod 2)` over `ℚ` against `alternatingGroup (Fin 5)`.

## Main declarations

- `Representation.detEnd`, `Representation.detRep`
- `FDRep.detChar`, `FDRep.detFDRep`
- `Representation.detEnd_eq_of_equiv`, `Representation.detChar_eq_of_equiv`,
  `FDRep.detChar_eq_of_iso`
- `Representation.detEnd_comp`, `Representation.detEnd_trivial`,
  `Representation.detChar_ofLinearCharacter`
- `Representation.detChar_prod`, `Representation.detEnd_eq_mul_of_exact`,
  `Representation.detChar_eq_mul_of_exact`, `Subrepresentation.detChar_mul_quotient`
- `Representation.detChar_dual`, `Representation.detChar_charTwist`, `Representation.detChar_tprod`
- `Representation.exteriorPowerTopEquivDetRep`, `Representation.char_exteriorPower_finrank`,
  `Representation.coe_detChar_eq_of_finrank_eq_two`
- `Representation.commutator_le_ker_detChar`, `Representation.detChar_eq_one_of_isPerfect`,
  `Representation.detChar_leftRegular`, `Representation.detChar_leftRegular_zmod_two_ne_one`,
  `Representation.detChar_alternatingGroup_fin_five_eq_one`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct commutatorElement

/-! ### 1. Determinant Endomorphism Homomorphism and Determinant Linear Character -/

namespace Representation

section Monoid

universe u v w

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [Monoid G]
  [AddCommGroup M] [Module R M]

/-- The **endomorphism determinant** of an `R`-linear representation `ρ` of a monoid `G` on an
`R`-module `M`: the multiplicative monoid homomorphism `G →* R` sending `g` to
`LinearMap.det (ρ g)`. -/
noncomputable def detEnd (ρ : Representation R G M) : G →* R :=
  LinearMap.det.comp ρ

/-- Definitional expansion of `Representation.detEnd` as `LinearMap.det.comp ρ`. -/
theorem detEnd_def (ρ : Representation R G M) :
    ρ.detEnd = LinearMap.det.comp ρ :=
  (rfl)

/-- Pointwise evaluation of `Representation.detEnd` at `g : G` is `LinearMap.det (ρ g)`. -/
@[simp, grind =]
theorem detEnd_apply (ρ : Representation R G M) (g : G) :
    ρ.detEnd g = LinearMap.det (ρ g) :=
  (rfl)

end Monoid

section Group

universe u v w

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M]

/-- Characterization of `Representation.detChar` via `MonoidHom.toHomUnits` and
`Representation.detEnd`. -/
theorem detChar_def (ρ : Representation R G M) :
    ρ.detChar = ρ.detEnd.toHomUnits := by
  ext g
  rw [coe_detChar_apply, MonoidHom.coe_toHomUnits, detEnd_apply]

/-- Evaluating `ρ.detChar` at `g⁻¹` and coercing to `R` yields `LinearMap.det (ρ g⁻¹)`. -/
theorem coe_detChar_inv_apply (ρ : Representation R G M) (g : G) :
    ((ρ.detChar g⁻¹ : Rˣ) : R) = LinearMap.det (ρ g⁻¹) :=
  coe_detChar_apply ρ g⁻¹

/-- Coercing `ρ.detChar` to `R` via `Units.coeHom R` recovers `ρ.detEnd`. -/
@[simp, grind =]
theorem coeHom_comp_detChar (ρ : Representation R G M) :
    (Units.coeHom R).comp ρ.detChar = ρ.detEnd := by
  ext g
  exact coe_detChar_apply ρ g

/-- The **determinant line representation** associated to `ρ : Representation R G M`: the rank-one
representation `Representation.ofLinearCharacter ρ.detChar` on `R` in which `g` acts by scalar
multiplication by `LinearMap.det (ρ g)`. -/
noncomputable def detRep (ρ : Representation R G M) : Representation R G R :=
  ofLinearCharacter ρ.detChar

/-- Definitional expansion of `Representation.detRep` via `Representation.ofLinearCharacter`. -/
theorem detRep_def (ρ : Representation R G M) :
    ρ.detRep = ofLinearCharacter ρ.detChar :=
  (rfl)

/-- On `ρ.detRep`, a group element `g` acts on `r : R` by left multiplication by
`LinearMap.det (ρ g)`. -/
@[simp, grind =]
theorem detRep_apply (ρ : Representation R G M) (g : G) (r : R) :
    ρ.detRep g r = LinearMap.det (ρ g) * r := by
  rw [detRep_def, ofLinearCharacter_apply, coe_detChar_apply]

end Group

end Representation

namespace FDRep

universe u v

variable {R : Type u} {G : Type v} [CommRing R] [Group G]

/-- The **determinant linear character** of a bundled finitely generated representation
`V : FDRep R G`, defined as `Representation.detChar V.ρ : G →* Rˣ`. -/
noncomputable def detChar (V : FDRep R G) : G →* Rˣ :=
  Representation.detChar V.ρ

/-- Definitional expansion of `FDRep.detChar` as `Representation.detChar V.ρ`. -/
theorem detChar_def (V : FDRep R G) :
    V.detChar = Representation.detChar V.ρ :=
  (rfl)

/-- Coercing `V.detChar g : Rˣ` to `R` yields `LinearMap.det (V.ρ g)`. -/
@[simp, grind =]
theorem coe_detChar_apply (V : FDRep R G) (g : G) :
    (V.detChar g : R) = LinearMap.det (V.ρ g) :=
  Representation.coe_detChar_apply V.ρ g

/-- Evaluating `V.detChar` at `g⁻¹` and coercing to `R` yields `LinearMap.det (V.ρ g⁻¹)`. -/
theorem coe_detChar_inv_apply (V : FDRep R G) (g : G) :
    ((V.detChar g⁻¹ : Rˣ) : R) = LinearMap.det (V.ρ g⁻¹) :=
  Representation.coe_detChar_apply V.ρ g⁻¹

/-- The determinant linear character of `FDRep.of ρ` coincides with `ρ.detChar`. -/
@[simp, grind =]
theorem detChar_of {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : Representation R G M) :
    (FDRep.of ρ).detChar = ρ.detChar :=
  (rfl)

/-- The bundled rank-one **determinant representation** `FDRep.ofLinearCharacter V.detChar`
associated to `V : FDRep R G`. -/
noncomputable def detFDRep (V : FDRep R G) : FDRep R G :=
  FDRep.ofLinearCharacter V.detChar

/-- Definitional expansion of `FDRep.detFDRep` via `FDRep.ofLinearCharacter`. -/
theorem detFDRep_def (V : FDRep R G) :
    V.detFDRep = FDRep.ofLinearCharacter V.detChar :=
  (rfl)

/-- The bundled determinant representation `V.detFDRep` has `R`-rank `1`. -/
@[simp]
theorem finrank_detFDRep (V : FDRep R G) :
    Module.finrank R V.detFDRep = 1 := by
  rw [detFDRep_def, finrank_ofLinearCharacter]

/-- Over a field `k`, the trace character of `V.detFDRep` at `g : G` equals `(V.detChar g : k)`. -/
@[simp, grind =]
theorem char_detFDRep {k : Type u} [Field k] (V : FDRep k G) (g : G) :
    V.detFDRep.character g = (V.detChar g : k) := by
  rw [detFDRep_def, char_ofLinearCharacter]

end FDRep

/-! ### 2. Functoriality, Exactness, Duals, Twists, and Tensor Products -/

namespace Representation

section FunctorialityMonoid

universe u v v' w w'

variable {R : Type u} {G : Type v} {H : Type v'} {M : Type w} {N : Type w'}
  [CommRing R] [Monoid G] [Monoid H] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Isomorphic representations of a monoid have equal endomorphism determinants. -/
theorem detEnd_eq_of_equiv {ρ : Representation R G M} {σ : Representation R G N}
    (e : ρ.Equiv σ) :
    ρ.detEnd = σ.detEnd := by
  ext g
  exact e.det_apply_eq g

/-- Pulling back a representation along a monoid homomorphism `f : H →* G` precomposes its
endomorphism determinant with `f`. -/
@[simp, grind =]
theorem detEnd_comp (ρ : Representation R G M) (f : H →* G) :
    detEnd (ρ.comp f) = ρ.detEnd.comp f :=
  (rfl)

/-- The endomorphism determinant of any trivial representation is `1`. -/
@[simp, grind =]
theorem detEnd_trivial :
    (trivial R G M).detEnd = 1 := by
  ext g
  exact LinearMap.det_id

/-- The endomorphism determinant of the rank-one representation associated to a linear character
`χ : G →* Rˣ` is `(Units.coeHom R).comp χ`. -/
@[simp, grind =]
theorem detEnd_ofLinearCharacter (χ : G →* Rˣ) :
    (ofLinearCharacter χ).detEnd = (Units.coeHom R).comp χ := by
  ext g
  simp [detEnd_apply]

end FunctorialityMonoid

section FunctorialityGroup

universe u v v' w w'

variable {R : Type u} {G : Type v} {H : Type v'} {M : Type w} {N : Type w'}
  [CommRing R] [Group G] [Group H] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Isomorphic representations of a group have equal determinant linear characters. -/
theorem detChar_eq_of_equiv {ρ : Representation R G M} {σ : Representation R G N}
    (e : ρ.Equiv σ) :
    ρ.detChar = σ.detChar := by
  ext g
  rw [coe_detChar_apply, coe_detChar_apply]
  exact e.det_apply_eq g

/-- The determinant linear character of the rank-one representation associated to `χ : G →* Rˣ`
recovers `χ`. -/
@[simp, grind =]
theorem detChar_ofLinearCharacter (χ : G →* Rˣ) :
    (ofLinearCharacter χ).detChar = χ := by
  ext g
  simp [coe_detChar_apply]

/-- Taking the determinant linear character of `ρ.detRep` recovers `ρ.detChar`. -/
@[simp, grind =]
theorem detChar_detRep (ρ : Representation R G M) :
    ρ.detRep.detChar = ρ.detChar :=
  detChar_ofLinearCharacter ρ.detChar

end FunctorialityGroup

end Representation

namespace FDRep

universe u v v'

variable {R : Type u} {G : Type v} {H : Type v'} [CommRing R] [Group G] [Group H]

/-- Isomorphic objects in `FDRep R G` have equal determinant linear characters. -/
theorem detChar_eq_of_iso {V W : FDRep R G} (i : V ≅ W) :
    V.detChar = W.detChar := by
  ext g
  rw [coe_detChar_apply, coe_detChar_apply, FDRep.Iso.conj_ρ i g, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj]

/-- Restricting `V : FDRep R G` along `f : H →* G` precomposes `V.detChar` with `f`. -/
@[simp, grind =]
theorem detChar_actionRes (f : H →* G) (V : FDRep R G) :
    detChar ((Action.res (FGModuleCat R) f).obj V) = V.detChar.comp f := by
  ext h
  rw [coe_detChar_apply, MonoidHom.comp_apply, coe_detChar_apply]
  rfl

/-- Restricting `V.detFDRep` along `f : H →* G` equals taking the determinant representation of
the restricted object `(Action.res (FGModuleCat R) f).obj V`. -/
@[simp, grind =]
theorem actionRes_obj_detFDRep (f : H →* G) (V : FDRep R G) :
    (Action.res (FGModuleCat R) f).obj V.detFDRep =
      detFDRep ((Action.res (FGModuleCat R) f).obj V) := by
  rw [detFDRep_def, actionRes_obj_ofLinearCharacter, detFDRep_def, detChar_actionRes]

/-- The determinant linear character of `FDRep.ofLinearCharacter χ` recovers `χ`. -/
@[simp, grind =]
theorem detChar_ofLinearCharacter (χ : G →* Rˣ) :
    (FDRep.ofLinearCharacter χ).detChar = χ := by
  rw [ofLinearCharacter_def, detChar_of, Representation.detChar_ofLinearCharacter]

end FDRep

namespace Representation

section ProdAndExact

universe u v w₁ w₂ w₃

variable {R : Type u} {G : Type v} {M : Type w₁} {N : Type w₂}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Helper: the determinant of a block upper-triangular endomorphism on `M₁ × M₃` with finite free
summands equals the product of the determinants of its diagonal blocks. -/
private theorem det_prodMap_add_inl_comp_snd {M₁ : Type w₁} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
    [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃] [Module.Finite R M₃]
    (f₁ : M₁ →ₗ[R] M₁) (f₃ : M₃ →ₗ[R] M₃) (u : M₃ →ₗ[R] M₁) :
    LinearMap.det (LinearMap.prodMap f₁ f₃ +
      LinearMap.inl R M₁ M₃ ∘ₗ u ∘ₗ LinearMap.snd R M₁ M₃) =
      LinearMap.det f₁ * LinearMap.det f₃ := by
  classical
  let b₁ := Module.Free.chooseBasis R M₁
  let b₃ := Module.Free.chooseBasis R M₃
  let b := b₁.prod b₃
  have hmat : LinearMap.toMatrix b b (LinearMap.prodMap f₁ f₃ +
      LinearMap.inl R M₁ M₃ ∘ₗ u ∘ₗ LinearMap.snd R M₁ M₃) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ f₁) (LinearMap.toMatrix b₃ b₁ u) 0
        (LinearMap.toMatrix b₃ b₃ f₃) := by
    ext (i | i) (j | j) <;>
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix b₁, LinearMap.det_toMatrix b₃]

/-- On finite free `R`-modules `M` and `N`, the endomorphism determinant of `ρ.prod σ` is the
product `ρ.detEnd * σ.detEnd`. -/
@[simp, grind =]
theorem detEnd_prod [Monoid G] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (ρ : Representation R G M) (σ : Representation R G N) :
    (ρ.prod σ).detEnd = ρ.detEnd * σ.detEnd := by
  ext g
  exact LinearMap.det_prodMap (ρ g) (σ g)

/-- On finite free `R`-modules `M` and `N`, the determinant linear character of `ρ.prod σ` is the
product `ρ.detChar * σ.detChar`. -/
@[simp, grind =]
theorem detChar_prod [Group G] [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (ρ : Representation R G M) (σ : Representation R G N) :
    (ρ.prod σ).detChar = ρ.detChar * σ.detChar := by
  ext g
  rw [coe_detChar_apply, MonoidHom.mul_apply, Units.val_mul, coe_detChar_apply, coe_detChar_apply]
  exact LinearMap.det_prodMap (ρ g) (σ g)

/-- **Multiplicativity of endomorphism determinants across short exact sequences.** If
`0 → M₁ --i--> M₂ --π--> M₃ → 0` is a short exact sequence of `R`-linear representations of a
monoid `G` whose outer modules `M₁` and `M₃` are finite free `R`-modules, then `M₂` splits as a
finite free `R`-module and `ρ₂.detEnd = ρ₁.detEnd * ρ₃.detEnd`. -/
theorem detEnd_eq_mul_of_exact [Monoid G]
    {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃] [Module.Finite R M₃]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    (i : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    ρ₂.detEnd = ρ₁.detEnd * ρ₃.detEnd := by
  have hi' : Function.Injective i.toLinearMap := hi
  have hπ' : Function.Surjective π.toLinearMap := hπ
  have hex' : Function.Exact i.toLinearMap π.toLinearMap := hex
  obtain ⟨s, hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hπ')
  obtain ⟨E, hiE, hπE⟩ := hex'.splitSurjectiveEquiv hi' ⟨s, hs⟩
  have hi_apply (m₁ : M₁) : E.symm (m₁, 0) = i m₁ := by
    simpa using congr($hiE m₁).symm
  have hsnd (m₂ : M₂) : (E m₂).2 = π m₂ := by
    simpa using congr($hπE m₂).symm
  ext g
  set F : (M₁ × M₃) →ₗ[R] M₁ × M₃ := E.conj (ρ₂ g) with hF
  have hFapply (x : M₁ × M₃) : F x = E (ρ₂ g (E.symm x)) := by
    simp [hF, LinearEquiv.conj_apply]
  have hinl : F ∘ₗ LinearMap.inl R M₁ M₃ = LinearMap.inl R M₁ M₃ ∘ₗ ρ₁ g := by
    refine LinearMap.ext fun m₁ ↦ E.symm.injective ?_
    have hfi : ρ₂ g (i m₁) = i (ρ₁ g m₁) :=
      (IntertwiningMap.isIntertwining ρ₁ ρ₂ i g m₁).symm
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, hFapply, E.symm_apply_apply, hi_apply]
    exact hfi
  have hsnd' : LinearMap.snd R M₁ M₃ ∘ₗ F = ρ₃ g ∘ₗ LinearMap.snd R M₁ M₃ := by
    refine LinearMap.ext fun x ↦ ?_
    have h₃ : π (ρ₂ g (E.symm x)) = ρ₃ g (π (E.symm x)) :=
      IntertwiningMap.isIntertwining ρ₂ ρ₃ π g (E.symm x)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, hFapply, hsnd, h₃]
    rw [← hsnd (E.symm x), E.apply_symm_apply]
  have hconj : (E : M₂ →ₗ[R] M₁ × M₃) ∘ₗ ρ₂ g ∘ₗ (E.symm : M₁ × M₃ →ₗ[R] M₂) = F := by
    rw [hF, LinearEquiv.conj_apply, LinearMap.comp_assoc]
  rw [detEnd_apply, MonoidHom.mul_apply, detEnd_apply, detEnd_apply,
    ← LinearMap.det_conj (ρ₂ g) E, hconj,
    LinearMap.eq_prodMap_add_inl_comp_snd (fA := ρ₁ g) (fC := ρ₃ g) F hinl hsnd',
    det_prodMap_add_inl_comp_snd]

/-- **Multiplicativity of determinant linear characters across short exact sequences.** If
`0 → M₁ --i--> M₂ --π--> M₃ → 0` is a short exact sequence of `R`-linear representations of a
group `G` whose outer modules `M₁` and `M₃` are finite free `R`-modules, then
`ρ₂.detChar = ρ₁.detChar * ρ₃.detChar`. -/
theorem detChar_eq_mul_of_exact [Group G]
    {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
    [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Free R M₃] [Module.Finite R M₃]
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
    (i : IntertwiningMap ρ₁ ρ₂) (π : IntertwiningMap ρ₂ ρ₃)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    ρ₂.detChar = ρ₁.detChar * ρ₃.detChar := by
  ext g
  rw [coe_detChar_apply, MonoidHom.mul_apply, Units.val_mul, coe_detChar_apply, coe_detChar_apply]
  exact congr($(detEnd_eq_mul_of_exact i π hi hπ hex) g)

end ProdAndExact

end Representation

namespace Subrepresentation

universe u v w

/-- Over a field `k`, for any finite-dimensional representation `ρ : Representation k G V` of a
group `G` and any `G`-subrepresentation `U : Subrepresentation ρ`, the product of the determinant
linear characters on `U` and `V ⧸ U` equals `ρ.detChar`. -/
theorem detChar_mul_quotient {k : Type u} {G : Type v} {V : Type w}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} (U : Subrepresentation ρ) :
    U.toRepresentation.detChar * U.quotient.detChar = ρ.detChar := by
  let π : Representation.IntertwiningMap ρ U.quotient :=
    { toLinearMap := U.toSubmodule.mkQ
      isIntertwining' := fun g ↦ by
        ext v
        rfl }
  have hex : Function.Exact U.subtype π := fun v ↦ by
    have hmk : π v = U.toSubmodule.mkQ v := rfl
    rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    simp only [U.coe_subtype]
    exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.property⟩
  exact (Representation.detChar_eq_mul_of_exact U.subtype π
    U.subtype_injective (Submodule.mkQ_surjective U.toSubmodule) hex).symm

end Subrepresentation

namespace Representation

section Twist

universe u v w

variable {R : Type u} {G : Type v} {M : Type w}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]

/-- Twisting a representation `ρ` on a finite free `R`-module `M` by a linear character
`χ : G →* Rˣ` multiplies `ρ.detEnd` by `((Units.coeHom R).comp χ) ^ Module.finrank R M`. -/
@[simp, grind =]
theorem detEnd_charTwist [Monoid G] [Module.Finite R M] (χ : G →* Rˣ)
    (ρ : Representation R G M) :
    (charTwist χ ρ).detEnd = ((Units.coeHom R).comp χ) ^ Module.finrank R M * ρ.detEnd := by
  ext g
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · let b := Module.finBasis R M
    rw [detEnd_apply, charTwist_apply, ← LinearMap.det_toMatrix b, map_smul, Matrix.det_smul,
      Fintype.card_fin, LinearMap.det_toMatrix b]
    rfl

/-- Twisting a representation `ρ` on a finite free `R`-module `M` by a linear character
`χ : G →* Rˣ` multiplies `ρ.detChar` by `χ ^ Module.finrank R M`. -/
@[simp, grind =]
theorem detChar_charTwist [Group G] [Module.Finite R M] (χ : G →* Rˣ)
    (ρ : Representation R G M) :
    (charTwist χ ρ).detChar = χ ^ Module.finrank R M * ρ.detChar := by
  ext g
  rw [coe_detChar_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, coe_detChar_apply]
  exact congr($(detEnd_charTwist χ ρ) g)

end Twist

section DualAndTensor

universe u v w₁ w₂

variable {R : Type u} {G : Type v} {M : Type w₁} {N : Type w₂}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- On a finite free `R`-module `M`, the determinant linear character of the contragredient dual
representation `ρ.dual` is `(ρ.detChar)⁻¹`. -/
@[simp, grind =]
theorem detChar_dual [Group G] (ρ : Representation R G M) :
    ρ.dual.detChar = (ρ.detChar)⁻¹ := by
  ext g
  rw [coe_detChar_apply, MonoidHom.inv_apply, dual_apply, ← LinearMap.dualMap_def,
    LinearMap.det_dualMap, ← map_inv, coe_detChar_apply]

/-- On finite free `R`-modules `M` and `N`, the endomorphism determinant of the tensor product
`ρ.tprod σ` satisfies `(ρ.tprod σ).detEnd = ρ.detEnd ^ finrank R N * σ.detEnd ^ finrank R M`. -/
@[simp, grind =]
theorem detEnd_tprod [Monoid G] (ρ : Representation R G M) (σ : Representation R G N) :
    (ρ.tprod σ).detEnd =
      ρ.detEnd ^ Module.finrank R N * σ.detEnd ^ Module.finrank R M := by
  ext g
  exact LinearMap.det_tensorProductMap (ρ g) (σ g)

/-- On finite free `R`-modules `M` and `N`, the determinant linear character of the tensor product
`ρ.tprod σ` satisfies
`(ρ.tprod σ).detChar = ρ.detChar ^ finrank R N * σ.detChar ^ finrank R M`. -/
@[simp, grind =]
theorem detChar_tprod [Group G] (ρ : Representation R G M) (σ : Representation R G N) :
    (ρ.tprod σ).detChar =
      ρ.detChar ^ Module.finrank R N * σ.detChar ^ Module.finrank R M := by
  ext g
  simpa [coe_detChar_apply] using LinearMap.det_tensorProductMap (ρ g) (σ g)

end DualAndTensor

/-! ### 3. Top Exterior Power Equivalence and Degree-`2` Adams Trace Formula -/

section ExteriorPowerTop

universe u v w

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] {m : ℕ}

/-- Given an `R`-basis `b` of `M` indexed by `Fin m`, the top exterior power representation
`ρ.exteriorPower m` is `R[G]`-equivariantly isomorphic via `b.exteriorPowerTopEquiv` to the
rank-one determinant representation `ρ.detRep`. -/
noncomputable def exteriorPowerTopEquivDetRep (ρ : Representation R G M)
    (b : Module.Basis (Fin m) R M) :
    (ρ.exteriorPower m).Equiv ρ.detRep :=
  .mk b.exteriorPowerTopEquiv fun g ↦ by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower_apply,
      b.map_exteriorPower_top_eq_det_smul (ρ g), LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      map_smul, detRep_apply, smul_eq_mul]

/-- Definitional underlying linear equivalence of `Representation.exteriorPowerTopEquivDetRep`. -/
@[simp, grind =]
theorem exteriorPowerTopEquivDetRep_toLinearEquiv (ρ : Representation R G M)
    (b : Module.Basis (Fin m) R M) :
    (ρ.exteriorPowerTopEquivDetRep b).toLinearEquiv = b.exteriorPowerTopEquiv :=
  (rfl)

/-- Evaluating `ρ.exteriorPowerTopEquivDetRep b` on a decomposable top exterior power
`exteriorPower.ιMulti R m v` gives the basis determinant `b.det v`. -/
@[simp, grind =]
theorem exteriorPowerTopEquivDetRep_apply_ιMulti (ρ : Representation R G M)
    (b : Module.Basis (Fin m) R M) (v : Fin m → M) :
    ρ.exteriorPowerTopEquivDetRep b (_root_.exteriorPower.ιMulti R m v) = b.det v := by
  rw [← Equiv.coe_toIntertwiningMap, ← Equiv.toLinearEquiv_apply,
    exteriorPowerTopEquivDetRep_toLinearEquiv, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]

/-- Evaluating the inverse `(ρ.exteriorPowerTopEquivDetRep b).symm` at `r : R` gives the scalar
multiple `r • exteriorPower.ιMulti R m ⇑b`. -/
@[simp, grind =]
theorem exteriorPowerTopEquivDetRep_symm_apply (ρ : Representation R G M)
    (b : Module.Basis (Fin m) R M) (r : R) :
    (ρ.exteriorPowerTopEquivDetRep b).symm r = r • _root_.exteriorPower.ιMulti R m ⇑b := by
  rw [exteriorPowerTopEquivDetRep, Equiv.mk_symm, Equiv.mk_apply,
    Module.Basis.exteriorPowerTopEquiv_symm_apply]

end ExteriorPowerTop

section ExteriorPowerField

universe u v w

/-- Over a field `k`, the trace character of the top exterior power `ρ.exteriorPower (finrank k V)`
equals the determinant linear character coerced into `k`. -/
theorem char_exteriorPower_finrank {k : Type u} {G : Type v} {V : Type w}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    (ρ.exteriorPower (Module.finrank k V)).character g = (ρ.detChar g : k) := by
  let b := Module.finBasis k V
  rw [char_iso (ρ.exteriorPowerTopEquivDetRep b), detRep_def, char_ofLinearCharacter]

/-- **Degree-`2` Adams determinant formula.** For a `2`-dimensional representation `ρ` of a group
`G` over a field `k` in which `2 ≠ 0`, the determinant linear character is expressed in terms of
the trace character by `(ρ.detChar g : k) = (ρ.character g ^ 2 - ρ.character (g ^ 2)) / 2`. -/
theorem coe_detChar_eq_of_finrank_eq_two {k : Type u} {G : Type v} {V : Type w}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hdim : Module.finrank k V = 2) (h2 : (2 : k) ≠ 0) (g : G) :
    (ρ.detChar g : k) = (ρ.character g ^ 2 - ρ.character (g ^ 2)) / 2 := by
  let b : Module.Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hdim
  let A : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrix b b (ρ g)
  have hdet : (ρ.detChar g : k) = A.det := by
    rw [coe_detChar_apply, ← LinearMap.det_toMatrix b (ρ g)]
  have htr : ρ.character g = A.trace := by
    rw [character, LinearMap.trace_eq_matrix_trace k b]
  have htr2 : ρ.character (g ^ 2) = (A * A).trace := by
    rw [character, sq, map_mul, Module.End.mul_eq_comp, LinearMap.trace_eq_matrix_trace k b,
      LinearMap.toMatrix_comp b b b]
  rw [hdet, htr, htr2, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  exact eq_div_of_mul_eq h2 (by ring)

end ExteriorPowerField

/-! ### 4. Commutator Subgroup Obstruction, Regular Parity Sign, and Witnesses -/

section CommutatorAndRegular

universe u v w

/-- For every representation `ρ : Representation R G M` of a group `G` over a commutative ring `R`,
the commutator subgroup `commutator G` lies in the kernel of `ρ.detChar`. -/
theorem commutator_le_ker_detChar {R : Type u} {G : Type v} {M : Type w}
    [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) :
    commutator G ≤ ρ.detChar.ker :=
  Group.Abelianization.commutator_le_ker ρ.detChar

/-- Every commutator element `⁅g, h⁆` has unit determinant `1` under any representation `ρ` over a
commutative ring `R`. -/
@[grind =]
theorem detChar_commutatorElement {R : Type u} {G : Type v} {M : Type w}
    [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (g h : G) :
    ρ.detChar ⁅g, h⁆ = 1 :=
  MonoidHom.mem_ker.mp
    (ρ.commutator_le_ker_detChar
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)))

/-- If `G` is a perfect group (`[Group.IsPerfect G]`), then every representation of `G` over any
commutative ring `R` has trivial determinant linear character `ρ.detChar = 1`. -/
@[simp, grind =]
theorem detChar_eq_one_of_isPerfect {R : Type u} {G : Type v} {M : Type w}
    [CommRing R] [Group G] [Group.IsPerfect G] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) :
    ρ.detChar = 1 := by
  ext g
  have hg : g ∈ ρ.detChar.ker :=
    ρ.commutator_le_ker_detChar (Group.IsPerfect.commutator_eq_top (G := G) ▸ Subgroup.mem_top g)
  exact congrArg Units.val (MonoidHom.mem_ker.mp hg)

/-- On the left regular representation `Representation.leftRegular k G` of a finite group `G` over
a commutative ring `k`, the determinant linear character equals the permutation sign character of
left multiplication `(TauCeti.signLinearCharacter k G).comp (MulAction.toPermHom G G)`. -/
theorem detChar_leftRegular {k : Type u} {G : Type v}
    [CommRing k] [Group G] [Fintype G] [DecidableEq G] :
    (leftRegular k G).detChar =
      (TauCeti.signLinearCharacter k G).comp (MulAction.toPermHom G G) := by
  ext g
  let b := MonoidAlgebra.basis G k
  have hmat : LinearMap.toMatrix b b (leftRegular k G g) =
      ((MulAction.toPermHom G G g)⁻¹).permMatrix k := by
    rw [← map_inv]
    ext x y
    simp only [b, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, ofMulAction_single,
      MonoidAlgebra.basis_repr, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj,
      MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul]
    by_cases hxy : x = g * y
    · subst hxy
      simp
    · have hyx : g⁻¹ * x ≠ y := by
        intro h
        exact hxy (eq_mul_of_inv_mul_eq h)
      simp [hxy, hyx]
  rw [coe_detChar_apply, ← LinearMap.det_toMatrix b, hmat, Matrix.det_permutation, map_inv,
    Int.units_inv_eq_self, MonoidHom.comp_apply, TauCeti.coe_signLinearCharacter_apply]

/-- **Nontrivial positive witness:** on the cyclic group `Multiplicative (ZMod 2)` of order `2`
over `ℚ`, the left regular representation has nontrivial determinant linear character
`(leftRegular ℚ (Multiplicative (ZMod 2))).detChar ≠ 1`. -/
theorem detChar_leftRegular_zmod_two_ne_one :
    (leftRegular ℚ (Multiplicative (ZMod 2))).detChar ≠ 1 := by
  intro h
  have h1 : ((leftRegular ℚ (Multiplicative (ZMod 2))).detChar
      (Multiplicative.ofAdd (1 : ZMod 2)) : ℚ) = 1 := by
    rw [h]
    rfl
  rw [detChar_leftRegular, MonoidHom.comp_apply] at h1
  have hswap : MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) =
      Equiv.swap (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) := by
    ext x
    fin_cases x <;> decide
  rw [hswap, TauCeti.signLinearCharacter_swap (by decide)] at h1
  norm_num at h1

/-- **Nontrivial negative witness:** on the perfect nonabelian simple alternating group
`alternatingGroup (Fin 5)`, every representation over any commutative ring `R` has trivial
determinant linear character `ρ.detChar = 1`. -/
theorem detChar_alternatingGroup_fin_five_eq_one {R : Type u} {M : Type w}
    [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R (alternatingGroup (Fin 5)) M) :
    ρ.detChar = 1 := by
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  exact ρ.detChar_eq_one_of_isPerfect

end CommutatorAndRegular

end Representation

end
