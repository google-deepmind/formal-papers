module

public import PaperLib.Algebra.Bialgebra.Unitization
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Coalgebra.Primitive

import PaperLib.Algebra.Bialgebra.SweedlerFour

/-!
# Coderivations Along Coalgebra Homomorphisms, Lie Brackets, and Inner Coderivations

This module develops the general theory of coderivations `d : C →ₗ[R] D` along pairs of coalgebra
homomorphisms `f, g : C →ₗc[R] D` over commutative semirings and commutative rings, including
counit vanishing, group-like and skew-primitive behavior, composition laws, the Lie subalgebra of
endomorphism coderivations, homomorphism differences, and convolution inner coderivations:

1. **Coderivations and submodules (`Coalgebra.IsCoderivationAlong`, `Coalgebra.IsCoderivation`)**:
   co-Leibniz rule `Δ_D ∘ d = (f ⊗ d + d ⊗ g) ∘ Δ_C`, the `R`-submodule
   `Coalgebra.coderivationSubmodule f g`, endomorphism coderivations `Coalgebra.IsCoderivation R C`,
   and `Coalgebra.endCoderivationSubmodule R C`.
2. **Counit vanishing, group-like images, and functoriality**: idempotent counit identity
   `ε_D(d(c)) + ε_D(d(c)) = ε_D(d(c))`, vanishing `ε_D ∘ d = 0` under `[IsCancelAdd R]`,
   skew-primitivity of `d(x)` at group-like `x`, post/pre-composition with coalgebra homomorphisms,
   and preservation of `skewPrimitive R x y` when `d x = 0` and `d y = 0`.
3. **Lie bracket, homomorphism differences, and inner coderivations over commutative rings**:
   commutator closure `IsCoderivation.commutator`, bundled `Coalgebra.coderivationLieSubalgebra`,
   `(f, g)`-coderivation property of `f - g`, the linear map `Coalgebra.innerCoderivation f g` from
   `Module.Dual R C` into `C →ₗ[R] D` (with `Repr` and `WithConv` convolution formulas), proof that
   every inner coderivation is an `(f, g)`-coderivation, and vanishing of `(id, id)`-inner
   coderivations on cocommutative coalgebras.
4. **Non-vacuity witnesses on `[Nontrivial]` carriers**: explicit nonzero `(id, id)`-coderivation on
   `HopfAlgebra.SweedlerFour ℤ`, explicit non-coderivation `(r, m) ↦ (r, 0)` on
   `Coalgebra.Unitization ℤ ℤ`, and explicit nonzero inner coderivation on `Fin 2 →₀ ℤ` along `id`
   and swap.

## Main declarations

- `Coalgebra.IsCoderivationAlong`, `Coalgebra.coderivationSubmodule`, `Coalgebra.IsCoderivation`,
  `Coalgebra.endCoderivationSubmodule`: coderivation predicates and `R`-submodules.
- `Coalgebra.IsCoderivationAlong.counit_add_counit_eq_counit`,
  `Coalgebra.IsCoderivationAlong.counit_comp_eq_zero`,
  `Coalgebra.IsCoderivationAlong.isSkewPrimitiveElem_of_isGroupLikeElem`,
  `Coalgebra.IsCoderivationAlong.comp_coalgHom_left`,
  `Coalgebra.IsCoderivationAlong.comp_coalgHom_right`,
  `Coalgebra.IsCoderivation.mem_skewPrimitive_of_map_eq_zero`: counit, group-like, composition, and
  skew-primitive laws.
- `Coalgebra.IsCoderivation.commutator`, `Coalgebra.coderivationLieSubalgebra`,
  `Coalgebra.isCoderivationAlong_sub_coalgHom`, `Coalgebra.innerCoderivation`,
  `Coalgebra.isCoderivationAlong_innerCoderivation`,
  `Coalgebra.innerCoderivation_id_eq_zero_of_isCocomm`: Lie subalgebra and inner coderivations.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open WithConv

namespace Coalgebra

/-! ### 1. `(f, g)`-coderivations, endomorphism coderivations, and submodules -/

section CommSemiring

variable {R C D E : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- An `R`-linear map `d : C →ₗ[R] D` is an `(f, g)`-coderivation along `R`-coalgebra homomorphisms
`f, g : C →ₗc[R] D` if `Δ_D ∘ d = (f ⊗ d + d ⊗ g) ∘ Δ_C`. -/
def IsCoderivationAlong (f g : C →ₗc[R] D) (d : C →ₗ[R] D) : Prop :=
  comul (R := R) (A := D) ∘ₗ d =
    (_root_.TensorProduct.map f.toLinearMap d +
      _root_.TensorProduct.map d g.toLinearMap) ∘ₗ comul (R := R) (A := C)

/-- Definitional unfolding of `Coalgebra.IsCoderivationAlong`. -/
theorem isCoderivationAlong_def (f g : C →ₗc[R] D) (d : C →ₗ[R] D) :
    IsCoderivationAlong f g d ↔
      comul (R := R) (A := D) ∘ₗ d =
        (_root_.TensorProduct.map f.toLinearMap d +
          _root_.TensorProduct.map d g.toLinearMap) ∘ₗ comul (R := R) (A := C) :=
  Iff.rfl

/-- Pointwise characterization of `Coalgebra.IsCoderivationAlong`: `d` is an `(f, g)`-coderivation
if and only if `Δ_D(d c) = (f ⊗ d)(Δ_C c) + (d ⊗ g)(Δ_C c)` for all `c : C`. -/
@[simp, grind =] theorem isCoderivationAlong_iff_comul_apply (f g : C →ₗc[R] D) (d : C →ₗ[R] D) :
    IsCoderivationAlong f g d ↔
      ∀ c : C, comul (R := R) (d c) =
        _root_.TensorProduct.map f.toLinearMap d (comul (R := R) c) +
          _root_.TensorProduct.map d g.toLinearMap (comul (R := R) c) := by
  rw [isCoderivationAlong_def, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply]

/-- Pointwise co-Leibniz identity for an `(f, g)`-coderivation `d` applied to `c : C`. -/
theorem IsCoderivationAlong.comul_apply {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) (c : C) :
    comul (R := R) (d c) =
      _root_.TensorProduct.map f.toLinearMap d (comul (R := R) c) +
        _root_.TensorProduct.map d g.toLinearMap (comul (R := R) c) :=
  (isCoderivationAlong_iff_comul_apply f g d).mp hd c

/-- Sweedler-sum co-Leibniz identity for an `(f, g)`-coderivation `d` evaluated on a finite
coproduct representation `rep` of `c`. -/
theorem Repr.isCoderivationAlong_comul_apply {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) {c : C} {ι : Type*} (rep : Repr R c ι) :
    comul (R := R) (d c) =
      ∑ i ∈ rep.index, (f (rep.left i) ⊗ₜ[R] d (rep.right i) +
        d (rep.left i) ⊗ₜ[R] g (rep.right i)) := by
  rw [hd.comul_apply c, ← rep.eq, map_sum, map_sum, ← Finset.sum_add_distrib]
  rfl

/-- The zero linear map is an `(f, g)`-coderivation. -/
theorem isCoderivationAlong_zero (f g : C →ₗc[R] D) :
    IsCoderivationAlong f g (0 : C →ₗ[R] D) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  simp [_root_.TensorProduct.map_zero_right, _root_.TensorProduct.map_zero_left]

/-- `(f, g)`-coderivations are closed under addition. -/
theorem IsCoderivationAlong.add {f g : C →ₗc[R] D} {d₁ d₂ : C →ₗ[R] D}
    (h₁ : IsCoderivationAlong f g d₁) (h₂ : IsCoderivationAlong f g d₂) :
    IsCoderivationAlong f g (d₁ + d₂) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  rw [LinearMap.add_apply, map_add, h₁.comul_apply c, h₂.comul_apply c,
    _root_.TensorProduct.map_add_right, _root_.TensorProduct.map_add_left]
  simp only [LinearMap.add_apply]
  abel

/-- `(f, g)`-coderivations are closed under scalar multiplication. -/
theorem IsCoderivationAlong.smul {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) (r : R) :
    IsCoderivationAlong f g (r • d) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  rw [LinearMap.smul_apply, map_smul, hd.comul_apply c, smul_add,
    _root_.TensorProduct.map_smul_right, _root_.TensorProduct.map_smul_left]
  rfl

/-- The `R`-submodule `Coder_R(C, D; f, g) ⊆ C →ₗ[R] D` of all `(f, g)`-coderivations. -/
def coderivationSubmodule (f g : C →ₗc[R] D) : Submodule R (C →ₗ[R] D) where
  carrier := {d | IsCoderivationAlong f g d}
  zero_mem' := isCoderivationAlong_zero f g
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hd := hd.smul r

/-- Definitional carrier of `Coalgebra.coderivationSubmodule`. -/
theorem coderivationSubmodule_def (f g : C →ₗc[R] D) :
    (coderivationSubmodule f g : Set (C →ₗ[R] D)) = {d | IsCoderivationAlong f g d} := (rfl)

/-- Membership in `Coalgebra.coderivationSubmodule f g` is equivalent to
`IsCoderivationAlong f g`. -/
@[simp, grind =] theorem mem_coderivationSubmodule {f g : C →ₗc[R] D} {d : C →ₗ[R] D} :
    d ∈ coderivationSubmodule f g ↔ IsCoderivationAlong f g d :=
  Iff.rfl

variable (R C) in
/-- An endomorphism coderivation of an `R`-coalgebra `C` is an `(id_C, id_C)`-coderivation
`d : C →ₗ[R] C`. -/
def IsCoderivation (d : C →ₗ[R] C) : Prop :=
  IsCoderivationAlong (CoalgHom.id R C) (CoalgHom.id R C) d

variable (R C) in
/-- Definitional unfolding of `Coalgebra.IsCoderivation`. -/
theorem isCoderivation_def (d : C →ₗ[R] C) :
    IsCoderivation R C d ↔ IsCoderivationAlong (CoalgHom.id R C) (CoalgHom.id R C) d :=
  Iff.rfl

/-- Pointwise characterization of `Coalgebra.IsCoderivation`: `d` is an endomorphism coderivation
of `C` if and only if `Δ(d c) = (id ⊗ d)(Δ c) + (d ⊗ id)(Δ c)` for all `c : C`. -/
@[simp, grind =] theorem isCoderivation_iff_comul_apply (d : C →ₗ[R] C) :
    IsCoderivation R C d ↔
      ∀ c : C, comul (R := R) (d c) = d.lTensor C (comul (R := R) c) +
        d.rTensor C (comul (R := R) c) := by
  rw [isCoderivation_def, isCoderivationAlong_iff_comul_apply]
  rfl

/-- Pointwise co-Leibniz identity for an endomorphism coderivation `d` of `C` applied to `c`. -/
theorem IsCoderivation.comul_apply {d : C →ₗ[R] C} (hd : IsCoderivation R C d) (c : C) :
    comul (R := R) (d c) = d.lTensor C (comul (R := R) c) + d.rTensor C (comul (R := R) c) :=
  (isCoderivation_iff_comul_apply d).mp hd c

variable (R C) in
/-- The `R`-submodule `Coder_R(C) ⊆ Module.End R C` of endomorphism coderivations of `C`. -/
def endCoderivationSubmodule : Submodule R (Module.End R C) :=
  coderivationSubmodule (CoalgHom.id R C) (CoalgHom.id R C)

variable (R C) in
/-- Definitional unfolding of `Coalgebra.endCoderivationSubmodule`. -/
theorem endCoderivationSubmodule_def :
    endCoderivationSubmodule R C = coderivationSubmodule (CoalgHom.id R C) (CoalgHom.id R C) :=
  (rfl)

/-- Membership in `Coalgebra.endCoderivationSubmodule R C` is equivalent to
`IsCoderivation R C`. -/
@[simp, grind =] theorem mem_endCoderivationSubmodule {d : Module.End R C} :
    d ∈ endCoderivationSubmodule R C ↔ IsCoderivation R C d :=
  Iff.rfl

/-! ### 2. Counit vanishing, group-like images, and composition laws -/

/-- For every `(f, g)`-coderivation `d : C →ₗ[R] D` over a commutative semiring `R`, the composite
with the counit satisfies `ε_D(d(c)) + ε_D(d(c)) = ε_D(d(c))` for all `c : C`. -/
theorem IsCoderivationAlong.counit_add_counit_eq_counit {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) (c : C) :
    counit (R := R) (d c) + counit (R := R) (d c) = counit (R := R) (d c) := by
  let ε₂ : D ⊗[R] D →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
      _root_.TensorProduct.map (counit (R := R) (A := D)) (counit (R := R) (A := D))
  let rep := Coalgebra.Repr.arbitrary R c
  have hL : ε₂ (comul (R := R) (d c)) = counit (R := R) (d c) := by
    let repD := Coalgebra.Repr.arbitrary R (d c)
    calc ε₂ (comul (R := R) (d c))
        = ∑ i ∈ repD.index, counit (R := R) (repD.left i) * counit (R := R) (repD.right i) := by
          rw [← repD.eq, map_sum]; simp [ε₂]
      _ = counit (R := R) (∑ i ∈ repD.index, counit (R := R) (repD.left i) • repD.right i) := by
          simp [map_sum]
      _ = counit (R := R) (d c) := by rw [Coalgebra.sum_counit_smul repD]
  have hR : ε₂ (∑ i ∈ rep.index, (f (rep.left i) ⊗ₜ[R] d (rep.right i) +
        d (rep.left i) ⊗ₜ[R] g (rep.right i))) =
      counit (R := R) (d c) + counit (R := R) (d c) := by
    rw [map_sum, Finset.sum_congr rfl fun i _ ↦ map_add ε₂ _ _, Finset.sum_add_distrib]
    have hR1 : ∑ i ∈ rep.index, ε₂ (f (rep.left i) ⊗ₜ[R] d (rep.right i)) =
        counit (R := R) (d c) := by
      calc ∑ i ∈ rep.index, ε₂ (f (rep.left i) ⊗ₜ[R] d (rep.right i))
          = counit (R := R) (d (∑ i ∈ rep.index, counit (R := R) (rep.left i) • rep.right i)) := by
            simp [ε₂, map_sum]
        _ = counit (R := R) (d c) := by rw [Coalgebra.sum_counit_smul rep]
    have hR2 : ∑ i ∈ rep.index, ε₂ (d (rep.left i) ⊗ₜ[R] g (rep.right i)) =
        counit (R := R) (d c) := by
      have hsc : ∑ i ∈ rep.index, counit (R := R) (rep.right i) • rep.left i = c := by
        simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
          congrArg (_root_.TensorProduct.rid R C) (Coalgebra.sum_tmul_counit_eq rep)
      calc ∑ i ∈ rep.index, ε₂ (d (rep.left i) ⊗ₜ[R] g (rep.right i))
          = counit (R := R) (d (∑ i ∈ rep.index, counit (R := R) (rep.right i) • rep.left i)) := by
            simp [ε₂, map_sum, mul_comm]
        _ = counit (R := R) (d c) := by rw [hsc]
    rw [hR1, hR2]
  exact hR.symm.trans ((congrArg ε₂ (rep.isCoderivationAlong_comul_apply hd)).symm.trans hL)

/-- Over any commutative semiring `R` with cancellative addition, every `(f, g)`-coderivation
`d : C →ₗ[R] D` satisfies `ε_D(d(c)) = 0`. -/
theorem IsCoderivationAlong.counit_apply_eq_zero [IsCancelAdd R]
    {f g : C →ₗc[R] D} {d : C →ₗ[R] D} (hd : IsCoderivationAlong f g d) (c : C) :
    counit (R := R) (d c) = 0 :=
  add_right_cancel ((hd.counit_add_counit_eq_counit c).trans (zero_add _).symm)

/-- Over any commutative semiring `R` with cancellative addition, `ε_D ∘ d = 0` for every
`(f, g)`-coderivation `d`. -/
theorem IsCoderivationAlong.counit_comp_eq_zero [IsCancelAdd R]
    {f g : C →ₗc[R] D} {d : C →ₗ[R] D} (hd : IsCoderivationAlong f g d) :
    counit (R := R) (A := D) ∘ₗ d = 0 :=
  LinearMap.ext hd.counit_apply_eq_zero

/-- For any group-like element `x` of `C`, an `(f, g)`-coderivation `d` satisfies
`Δ_D(d(x)) = f(x) ⊗ₜ d(x) + d(x) ⊗ₜ g(x)`. -/
theorem IsCoderivationAlong.comul_apply_of_isGroupLikeElem
    {f g : C →ₗc[R] D} {d : C →ₗ[R] D} (hd : IsCoderivationAlong f g d)
    {x : C} (hx : IsGroupLikeElem R x) :
    comul (R := R) (d x) = f x ⊗ₜ[R] d x + d x ⊗ₜ[R] g x := by
  rw [hd.comul_apply x, hx.comul_eq_tmul_self]; rfl

/-- Over a commutative semiring `R` with cancellative addition, every `(f, g)`-coderivation `d`
sends any group-like element `x` of `C` to an `(f x, g x)`-skew-primitive element of `D`. -/
theorem IsCoderivationAlong.isSkewPrimitiveElem_of_isGroupLikeElem [IsCancelAdd R]
    {f g : C →ₗc[R] D} {d : C →ₗ[R] D} (hd : IsCoderivationAlong f g d)
    {x : C} (hx : IsGroupLikeElem R x) :
    IsSkewPrimitiveElem R (f x) (g x) (d x) :=
  ⟨hd.counit_apply_eq_zero x, hd.comul_apply_of_isGroupLikeElem hx⟩

/-- Postcomposing an `(f, g)`-coderivation `d : C →ₗ[R] D` with a coalgebra homomorphism
`h : D →ₗc[R] E` yields an `(h ∘ f, h ∘ g)`-coderivation. -/
theorem IsCoderivationAlong.comp_coalgHom_left {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) (h : D →ₗc[R] E) :
    IsCoderivationAlong (h.comp f) (h.comp g) (h.toLinearMap ∘ₗ d) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  change comul (R := R) (h (d c)) = _
  rw [← CoalgHomClass.map_comp_comul_apply h (d c), hd.comul_apply c,
    map_add, _root_.TensorProduct.map_map, _root_.TensorProduct.map_map]
  rfl

/-- Precomposing an `(f, g)`-coderivation `d : C →ₗ[R] D` with a coalgebra homomorphism
`k : E →ₗc[R] C` yields an `(f ∘ k, g ∘ k)`-coderivation. -/
theorem IsCoderivationAlong.comp_coalgHom_right {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) (k : E →ₗc[R] C) :
    IsCoderivationAlong (f.comp k) (g.comp k) (d ∘ₗ k.toLinearMap) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro e
  change comul (R := R) (d (k e)) = _
  rw [hd.comul_apply (k e), ← CoalgHomClass.map_comp_comul_apply k e,
    _root_.TensorProduct.map_map, _root_.TensorProduct.map_map]
  rfl

/-- Over a commutative semiring `R` with cancellative addition, if an endomorphism coderivation `d`
of `C` annihilates `x` and `y` (`d x = 0` and `d y = 0`), then `d` maps the `(x, y)`-skew-primitive
submodule `skewPrimitive R x y` into itself. -/
theorem IsCoderivation.mem_skewPrimitive_of_map_eq_zero [IsCancelAdd R]
    {d : C →ₗ[R] C} (hd : IsCoderivation R C d) {x y p : C}
    (hx : d x = 0) (hy : d y = 0) (hp : p ∈ skewPrimitive R x y) :
    d p ∈ skewPrimitive R x y := by
  rw [mem_skewPrimitive] at hp ⊢
  refine ⟨IsCoderivationAlong.counit_apply_eq_zero hd p, ?_⟩
  rw [hd.comul_apply p, hp.comul_eq_tmul_add_tmul, map_add, map_add,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hx, hy,
    _root_.TensorProduct.tmul_zero, _root_.TensorProduct.zero_tmul, add_zero, zero_add]

end CommSemiring

/-! ### 3. Lie bracket, homomorphism differences, and inner coderivations over rings -/

section CommRing

variable {R C D : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- `(f, g)`-coderivations over a commutative ring are closed under negation. -/
theorem IsCoderivationAlong.neg {f g : C →ₗc[R] D} {d : C →ₗ[R] D}
    (hd : IsCoderivationAlong f g d) : IsCoderivationAlong f g (-d) :=
  neg_one_smul R d ▸ hd.smul (-1)

/-- `(f, g)`-coderivations over a commutative ring are closed under subtraction. -/
theorem IsCoderivationAlong.sub {f g : C →ₗc[R] D} {d₁ d₂ : C →ₗ[R] D}
    (h₁ : IsCoderivationAlong f g d₁) (h₂ : IsCoderivationAlong f g d₂) :
    IsCoderivationAlong f g (d₁ - d₂) :=
  sub_eq_add_neg d₁ d₂ ▸ h₁.add h₂.neg

/-- For any two coalgebra homomorphisms `f, g : C →ₗc[R] D`, their difference `f - g` is an
`(f, g)`-coderivation. -/
theorem isCoderivationAlong_sub_coalgHom (f g : C →ₗc[R] D) :
    IsCoderivationAlong f g (f.toLinearMap - g.toLinearMap) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  let rep := Coalgebra.Repr.arbitrary R c
  have hf := CoalgHomClass.map_comp_comul_apply f c
  have hg := CoalgHomClass.map_comp_comul_apply g c
  change comul (R := R) (f c - g c) = _
  rw [map_sub, ← hf, ← hg, ← rep.eq, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [_root_.TensorProduct.map_tmul, LinearMap.sub_apply, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, _root_.TensorProduct.tmul_sub, _root_.TensorProduct.sub_tmul]
  abel

/-- The commutator `d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁` of two endomorphism coderivations of `C` is again an
endomorphism coderivation of `C`. -/
theorem IsCoderivation.commutator {d₁ d₂ : C →ₗ[R] C}
    (h₁ : IsCoderivation R C d₁) (h₂ : IsCoderivation R C d₂) :
    IsCoderivation R C (d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁) := by
  rw [isCoderivation_iff_comul_apply]
  intro c
  let rep := Coalgebra.Repr.arbitrary R c
  have hcomp (a b : C →ₗ[R] C) (ha : IsCoderivation R C a) (hb : IsCoderivation R C b) :
      comul (R := R) (a (b c)) =
        (a ∘ₗ b).lTensor C (comul (R := R) c) +
          _root_.TensorProduct.map b a (comul (R := R) c) +
          _root_.TensorProduct.map a b (comul (R := R) c) +
          (a ∘ₗ b).rTensor C (comul (R := R) c) := by
    rw [ha.comul_apply (b c), hb.comul_apply c, map_add, map_add, ← rep.eq]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.comp_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  change comul (R := R) (d₁ (d₂ c) - d₂ (d₁ c)) = _
  rw [map_sub, hcomp d₁ d₂ h₁ h₂, hcomp d₂ d₁ h₂ h₁,
    LinearMap.lTensor_sub, LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  abel

section LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R C) in
/-- The Lie subalgebra `Coder_R(C) ⊆ Module.End R C` of endomorphism coderivations of `C` with
respect to the commutator Lie bracket `⁅d₁, d₂⁆ = d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁`. -/
def coderivationLieSubalgebra : LieSubalgebra R (Module.End R C) :=
  { endCoderivationSubmodule R C with
    lie_mem' h₁ h₂ := IsCoderivation.commutator h₁ h₂ }

variable (R C) in
/-- Definitional underlying submodule of `Coalgebra.coderivationLieSubalgebra`. -/
theorem coderivationLieSubalgebra_def :
    (coderivationLieSubalgebra R C : Submodule R (Module.End R C)) =
      endCoderivationSubmodule R C :=
  (rfl)

/-- Membership in `Coalgebra.coderivationLieSubalgebra R C` is equivalent to
`IsCoderivation R C`. -/
@[simp, grind =] theorem mem_coderivationLieSubalgebra {d : Module.End R C} :
    d ∈ coderivationLieSubalgebra R C ↔ IsCoderivation R C d :=
  Iff.rfl

end LieSubalgebra

/-- The inner `(f, g)`-coderivation map `ad^{co}_{f, g} : Module.Dual R C →ₗ[R] (C →ₗ[R] D)`
sending a linear functional `α` to
`c ↦ ∑_{(c)} (α(c_{(1)}) • g(c_{(2)}) - α(c_{(2)}) • f(c_{(1)}))`. -/
def innerCoderivation (f g : C →ₗc[R] D) : Module.Dual R C →ₗ[R] (C →ₗ[R] D) where
  toFun α :=
    g.toLinearMap ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
        α.rTensor C ∘ₗ comul (R := R) (A := C) -
      f.toLinearMap ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
        α.lTensor C ∘ₗ comul (R := R) (A := C)
  map_add' α β := by
    ext c
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.rTensor_add, LinearMap.lTensor_add, map_add]
    abel
  map_smul' r α := by
    ext c
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.rTensor_smul, LinearMap.lTensor_smul, map_smul, RingHom.id_apply, smul_sub]

/-- Definitional unfolding of `Coalgebra.innerCoderivation`. -/
theorem innerCoderivation_def (f g : C →ₗc[R] D) (α : Module.Dual R C) :
    innerCoderivation f g α =
      g.toLinearMap ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
          α.rTensor C ∘ₗ comul (R := R) (A := C) -
        f.toLinearMap ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
          α.lTensor C ∘ₗ comul (R := R) (A := C) :=
  (rfl)

/-- Pointwise evaluation of `Coalgebra.innerCoderivation f g α` on `c : C`. -/
@[simp, grind =] theorem innerCoderivation_apply (f g : C →ₗc[R] D) (α : Module.Dual R C) (c : C) :
    innerCoderivation f g α c =
      g ((_root_.TensorProduct.lid R C) (α.rTensor C (comul (R := R) c))) -
        f ((_root_.TensorProduct.rid R C) (α.lTensor C (comul (R := R) c))) :=
  (rfl)

/-- Sweedler-sum evaluation of `Coalgebra.innerCoderivation f g α` on a finite coproduct
representation `rep` of `c`. -/
theorem Repr.innerCoderivation_apply {c : C} {ι : Type*} (rep : Repr R c ι)
    (f g : C →ₗc[R] D) (α : Module.Dual R C) :
    innerCoderivation f g α c =
      ∑ i ∈ rep.index, (α (rep.left i) • g (rep.right i) - α (rep.right i) • f (rep.left i)) := by
  rw [Coalgebra.innerCoderivation_apply, ← rep.eq, map_sum, map_sum, map_sum, map_sum,
    map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- When the target coalgebra `B` is also an `R`-algebra, `innerCoderivation f g α` coincides in
the convolution ring `WithConv (C →ₗ[R] B)` with `(algebraMap ∘ α) * g - f * (algebraMap ∘ α)`. -/
theorem toConv_innerCoderivation {B : Type*} [Ring B] [Algebra R B] [Coalgebra R B]
    (f g : C →ₗc[R] B) (α : Module.Dual R C) :
    toConv (innerCoderivation f g α) =
      toConv (Algebra.linearMap R B ∘ₗ α) * toConv g.toLinearMap -
        toConv f.toLinearMap * toConv (Algebra.linearMap R B ∘ₗ α) := by
  apply WithConv.ext
  ext c
  let rep := Coalgebra.Repr.arbitrary R c
  change innerCoderivation f g α c =
    (toConv (Algebra.linearMap R B ∘ₗ α) * toConv g.toLinearMap).ofConv c -
      (toConv f.toLinearMap * toConv (Algebra.linearMap R B ∘ₗ α)).ofConv c
  rw [rep.innerCoderivation_apply, rep.convMul_apply, rep.convMul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one, one_mul, mul_one]

/-- Every inner map `innerCoderivation f g α` associated to `α ∈ C*` is an `(f, g)`-coderivation. -/
theorem isCoderivationAlong_innerCoderivation (f g : C →ₗc[R] D) (α : Module.Dual R C) :
    IsCoderivationAlong f g (innerCoderivation f g α) := by
  rw [isCoderivationAlong_iff_comul_apply]
  intro c
  let rep := Coalgebra.Repr.arbitrary R c
  let a₁ := fun i ↦ Coalgebra.Repr.arbitrary R (rep.left i)
  let a₂ := fun i ↦ Coalgebra.Repr.arbitrary R (rep.right i)
  have hLHS : comul (R := R) (innerCoderivation f g α c) =
      (∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        (α (rep.left i) • g ((a₂ i).left j)) ⊗ₜ[R] g ((a₂ i).right j)) -
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        f ((a₁ i).left j) ⊗ₜ[R] (α (rep.right i) • f ((a₁ i).right j)) := by
    rw [rep.innerCoderivation_apply f g α, map_sum, Finset.sum_congr rfl fun i _ ↦ map_sub _ _ _,
      Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← CoalgHomClass.map_comp_comul_apply g (rep.right i), ← (a₂ i).eq,
        map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [_root_.TensorProduct.smul_tmul']
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← CoalgHomClass.map_comp_comul_apply f (rep.left i), ← (a₁ i).eq,
        map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [_root_.TensorProduct.tmul_smul]
  have hR1 : _root_.TensorProduct.map f.toLinearMap (innerCoderivation f g α) (comul (R := R) c) =
      (∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[R] (α ((a₂ i).left j) • g ((a₂ i).right j))) -
      ∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[R] (α ((a₂ i).right j) • f ((a₂ i).left j)) := by
    rw [← rep.eq, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, (a₂ i).innerCoderivation_apply f g α,
      _root_.TensorProduct.tmul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ _root_.TensorProduct.tmul_sub ..
  have hR2 : _root_.TensorProduct.map (innerCoderivation f g α) g.toLinearMap (comul (R := R) c) =
      (∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (α ((a₁ i).left j) • g ((a₁ i).right j)) ⊗ₜ[R] g (rep.right i)) -
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (α ((a₁ i).right j) • f ((a₁ i).left j)) ⊗ₜ[R] g (rep.right i) := by
    rw [← rep.eq, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, (a₁ i).innerCoderivation_apply f g α,
      _root_.TensorProduct.sum_tmul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ _root_.TensorProduct.sub_tmul ..
  have hcoassoc := Coalgebra.sum_tmul_tmul_eq rep a₁ a₂
  let φ₁ : C ⊗[R] (C ⊗[R] C) →ₗ[R] D ⊗[R] D :=
    (_root_.TensorProduct.lid R D).toLinearMap.rTensor D ∘ₗ
      (_root_.TensorProduct.assoc R R D D).symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map α (_root_.TensorProduct.map g.toLinearMap g.toLinearMap)
  have hterm1 :
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (α ((a₁ i).left j) • g ((a₁ i).right j)) ⊗ₜ[R] g (rep.right i) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        (α (rep.left i) • g ((a₂ i).left j)) ⊗ₜ[R] g ((a₂ i).right j) := by
    simpa [φ₁, map_sum] using congrArg φ₁ hcoassoc
  let φ₂ : C ⊗[R] (C ⊗[R] C) →ₗ[R] D ⊗[R] D :=
    (_root_.TensorProduct.rid R D).toLinearMap.lTensor D ∘ₗ
      _root_.TensorProduct.map f.toLinearMap (_root_.TensorProduct.map f.toLinearMap α)
  have hterm2 :
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        f ((a₁ i).left j) ⊗ₜ[R] (α (rep.right i) • f ((a₁ i).right j)) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[R] (α ((a₂ i).right j) • f ((a₂ i).left j)) := by
    have h := congrArg φ₂ hcoassoc
    simp only [φ₂, map_sum, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul] at h
    exact h
  let φ₃ : C ⊗[R] (C ⊗[R] C) →ₗ[R] D ⊗[R] D :=
    (_root_.TensorProduct.lid R D).toLinearMap.lTensor D ∘ₗ
      _root_.TensorProduct.map f.toLinearMap (_root_.TensorProduct.map α g.toLinearMap)
  have hterm3 :
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (α ((a₁ i).right j) • f ((a₁ i).left j)) ⊗ₜ[R] g (rep.right i) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[R] (α ((a₂ i).left j) • g ((a₂ i).right j)) := by
    have h := congrArg φ₃ hcoassoc
    simp only [φ₃, map_sum, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul] at h
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    rw [← _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul]
  rw [hLHS, hR1, hR2, hterm1, hterm2, hterm3]
  abel

/-- On a cocommutative `R`-coalgebra `C`, every `(id_C, id_C)`-inner coderivation vanishes
identically. -/
theorem innerCoderivation_id_eq_zero_of_isCocomm [IsCocomm R C] :
    innerCoderivation (CoalgHom.id R C) (CoalgHom.id R C) = 0 := by
  ext α c
  simp only [innerCoderivation_apply, CoalgHom.id_apply, LinearMap.zero_apply, sub_eq_zero]
  conv_lhs => rw [← comm_comul R c]
  have hswap : (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ α.rTensor C ∘ₗ
        (_root_.TensorProduct.comm R C C).toLinearMap =
      (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ α.lTensor C := by
    ext x y; rfl
  exact LinearMap.congr_fun hswap (comul (R := R) c)

end CommRing

/-! ### 4. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section NonVacuity

/-- Active `[Nontrivial]` witnesses for `IsCoderivation`, `IsCoderivationAlong`, and
`innerCoderivation`:
1. Over `ℤ`, Sweedler's coalgebra `HopfAlgebra.SweedlerFour ℤ` admits both a nonzero `(id, id)`
   coderivation and a linear endomorphism that is not a coderivation.
2. On `Coalgebra.Unitization ℤ ℤ`, `(r, m) ↦ (r, 0)` is not an `(id, id)`-coderivation, whereas
   `(r, m) ↦ (0, m)` is a nonzero `(f₀, id)`-coderivation along the coalgebra retraction
   `f₀(r, m) = (r + m, 0)`.
3. On `Fin 2 →₀ ℤ`, `innerCoderivation id swap (lapply 0)` is a nonzero `(id, swap)`
   coderivation. -/
theorem exists_isCoderivation_ne_zero_and_not_isCoderivation :
    (∃ C : Type, ∃ (_ : AddCommGroup C) (_ : Module ℤ C) (_ : Coalgebra ℤ C) (_ : Nontrivial C),
      (∃ d : Module.End ℤ C, d ≠ 0 ∧ IsCoderivation ℤ C d) ∧
      (∃ d : Module.End ℤ C, ¬ IsCoderivation ℤ C d)) ∧
    ((∃ f : Coalgebra.Unitization ℤ ℤ →ₗc[ℤ] Coalgebra.Unitization ℤ ℤ,
        ∃ d : Module.End ℤ (Coalgebra.Unitization ℤ ℤ),
          d ≠ 0 ∧ IsCoderivationAlong f (CoalgHom.id ℤ _) d) ∧
      (∃ d : Module.End ℤ (Coalgebra.Unitization ℤ ℤ),
        ¬ IsCoderivation ℤ (Coalgebra.Unitization ℤ ℤ) d)) ∧
    (∃ f g : (Fin 2 →₀ ℤ) →ₗc[ℤ] (Fin 2 →₀ ℤ), ∃ α : Module.Dual ℤ (Fin 2 →₀ ℤ),
      innerCoderivation f g α ≠ 0 ∧ IsCoderivationAlong f g (innerCoderivation f g α)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨HopfAlgebra.SweedlerFour ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
      ?_, ?_⟩
    · let d : Module.End ℤ (HopfAlgebra.SweedlerFour ℤ) :=
        innerCoderivation (CoalgHom.id ℤ _) (CoalgHom.id ℤ _) HopfAlgebra.SweedlerFour.cgHom
      refine ⟨d, ?_, isCoderivationAlong_innerCoderivation _ _ _⟩
      intro hd0
      have hx := congrArg (fun φ : Module.End ℤ (HopfAlgebra.SweedlerFour ℤ) ↦
        (φ HopfAlgebra.SweedlerFour.x).cx) hd0
      have hcomul_x : comul (R := ℤ) (HopfAlgebra.SweedlerFour.x : HopfAlgebra.SweedlerFour ℤ) =
          HopfAlgebra.SweedlerFour.g ⊗ₜ[ℤ] HopfAlgebra.SweedlerFour.x +
            HopfAlgebra.SweedlerFour.x ⊗ₜ[ℤ] 1 :=
        HopfAlgebra.SweedlerFour.comulAlgHom_x
      change (innerCoderivation (CoalgHom.id ℤ _) (CoalgHom.id ℤ _)
        HopfAlgebra.SweedlerFour.cgHom HopfAlgebra.SweedlerFour.x).cx = 0 at hx
      rw [innerCoderivation_apply, hcomul_x] at hx
      simp at hx
    · refine ⟨LinearMap.id, fun hid ↦ ?_⟩
      have h0 := IsCoderivationAlong.counit_apply_eq_zero hid (1 : HopfAlgebra.SweedlerFour ℤ)
      simp at h0
  · refine ⟨?_, ?_⟩
    · let f₀ : Coalgebra.Unitization ℤ ℤ →ₗc[ℤ] Coalgebra.Unitization ℤ ℤ :=
        (Bialgebra.unitBialgHom ℤ (Coalgebra.Unitization ℤ ℤ)).toCoalgHom.comp
          (counitCoalgHom ℤ (Coalgebra.Unitization ℤ ℤ))
      let d : Module.End ℤ (Coalgebra.Unitization ℤ ℤ) :=
        f₀.toLinearMap - (CoalgHom.id ℤ (Coalgebra.Unitization ℤ ℤ)).toLinearMap
      refine ⟨f₀, -d, ?_, (isCoderivationAlong_sub_coalgHom f₀ (CoalgHom.id ℤ _)).neg⟩
      intro hd0
      have h := congrArg (fun φ : Module.End ℤ (Coalgebra.Unitization ℤ ℤ) ↦ (φ ⟨0, 1⟩).snd) hd0
      have hu : ((Bialgebra.unitBialgHom ℤ (Coalgebra.Unitization ℤ ℤ)).toCoalgHom 1).snd = 0 := rfl
      simp [d, f₀] at h
    · let d : Module.End ℤ (Coalgebra.Unitization ℤ ℤ) :=
        LinearMap.toSpanSingleton ℤ (Coalgebra.Unitization ℤ ℤ) 1 ∘ₗ
          ⟨⟨fun x ↦ x.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      refine ⟨d, fun hd ↦ ?_⟩
      have h0 := IsCoderivationAlong.counit_apply_eq_zero hd (1 : Coalgebra.Unitization ℤ ℤ)
      simp [d] at h0
  · let swapHom : (Fin 2 →₀ ℤ) →ₗc[ℤ] (Fin 2 →₀ ℤ) :=
      { toLinearMap := Finsupp.lmapDomain ℤ ℤ (Equiv.swap (0 : Fin 2) 1)
        counit_comp := by ext i; simp
        map_comp_comul := by ext i; simp }
    refine ⟨CoalgHom.id ℤ (Fin 2 →₀ ℤ), swapHom,
      FunLike.evalLinearMap ℤ (Fin 2 →₀ ℤ) (0 : Fin 2), ?_,
      isCoderivationAlong_innerCoderivation _ _ _⟩
    intro h0
    have happ := congrArg (fun φ : (Fin 2 →₀ ℤ) →ₗ[ℤ] (Fin 2 →₀ ℤ) ↦
      φ (Finsupp.single 0 1) 1) h0
    simp only [innerCoderivation_apply, Finsupp.comul_single, CommSemiring.comul_apply,
      _root_.TensorProduct.map_tmul, Finsupp.lsingle_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, FunLike.evalLinearMap_apply, Finsupp.single_eq_same,
      _root_.TensorProduct.lid_tmul, _root_.TensorProduct.rid_tmul, one_smul,
      CoalgHom.id_apply, LinearMap.zero_apply, zero_apply] at happ
    have hswap : swapHom (Finsupp.single 0 1) 1 = 1 := by
      change Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.single 0 1) 1 = 1
      rw [Finsupp.mapDomain_single, Equiv.swap_apply_left, Finsupp.single_eq_same]
    have hid : (Finsupp.single (0 : Fin 2) (1 : ℤ)) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
    rw [sub_apply, hswap, hid, sub_zero] at happ
    exact one_ne_zero happ

end NonVacuity

end Coalgebra

end
