module

public import PaperLib.Algebra.Field.Centralizer
public import PaperLib.Algebra.OreExtension.Factorization
public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Skew Conjugacy, Centralizer Subfields, Leroy's Representation, and Wedderburn Polynomials

This module develops Lam–Leroy `(σ, δ)`-conjugacy, centralizer division subrings, Leroy's linear
endomorphism representation, similarity invariance of root-bearing conjugacy classes, algebraic
conjugacy classes, Wedderburn polynomials, and semi-invariant skew polynomials for an Ore extension
`D[X; σ, δ]` (`TauCeti.OreExtension σ δ`) over a division ring `D`:

1. **Skew conjugation, group action, and conjugacy classes (`skewConj`, `SkewConjAct`,
   `skewConjClass`, `IsSkewConj`)**: for `u : Dˣ` and `a : D`, `(σ, δ)`-conjugation
   `skewConj σ δ u a = σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹` defines a left `Dˣ`-action on `SkewConjAct σ δ`
   whose orbits `skewConjClass σ δ a` cut out the `(σ, δ)`-conjugacy equivalence relation
   `IsSkewConj σ δ`.
2. **Linear conjugation and the Lam–Leroy product evaluation formula (`X_sub_C_skewConj_mul_C`,
   `X_sub_C_skewConj_mul_mem_span`, `skewEval_mul`)**: `(X - C (skewConj σ δ u a)) * C u =
   C (σ u) * (X - C a)` transports principal left ideals `(X - C a)` along nonzero evaluations and
   yields the Lam–Leroy product evaluation formula for `skewEval a (p * q)`.
3. **Centralizer division subrings, Leroy's representation, kernel bound, and Gordon–Motzkin
   theorem (`centralizerSubfield`, `skewModEnd`, `finiteDimensional_ker_skewModEnd`,
   `finrank_ker_skewModEnd_le`, `exists_finset_card_le_natDegree_isSkewConj_root`)**: the stabilizer
   equations `σ b * a + δ b = a * b` cut out a division subring `centralizerSubfield σ δ a :
   Subfield D`, over which `D` is a right vector space via `Subfield.instModuleMulOpposite`. Leroy's
   ring homomorphism `skewModEnd a : OreExtension σ δ →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ
   D` evaluates pointwise as `P(ᵘa) * u` on `u : Dˣ`, bounds `finrank` of its kernel by
   `P.natDegree` for `P ≠ 0`, and accompanies the Gordon–Motzkin bound of at most `P.natDegree`
   root-bearing `(σ, δ)`-conjugacy classes.
4. **Similarity invariance (`IsSimilar.isUnit_map_iff`, `IsSimilar.isUnit_skewModEnd_iff`,
   `IsSimilar.exists_root_in_skewConjClass_iff`, `IsSimilar.exists_isSkewConj_root`)**: similar Ore
   polynomials have simultaneously invertible images under every unital ring homomorphism out of
   `OreExtension σ δ` and share the exact same root-bearing `(σ, δ)`-conjugacy classes.
5. **Algebraic conjugacy classes, Wedderburn polynomials, and semi-invariant polynomials
   (`IsAlgebraicConjClass`, `IsWedderburn`, `IsSemiInvariant`)**: algebraic `(σ, δ)`-conjugacy
   classes coincide with finite right codimension of `centralizerSubfield σ δ a`, force injective
   endomorphisms `skewModEnd a P` to be invertible and roots of factors to lift to products, and
   yield automatic Wedderburn factorizations `(X - C c) * (X - C b)` via the metro equation
   `σ x * c + δ x - b * x = 1`. Monic semi-invariant polynomials satisfy
   `P * C x = C (σ^[P.natDegree] x) * P` and twisted evaluation equivariance.

## Main declarations

- `Subfield.instModuleMulOpposite`, `Subfield.smul_eq_mul_unop`, `Subfield.op_smul_eq_mul`:
  canonical right vector-space structure on `D` over `S : Subfield D`.
- `TauCeti.OreExtension.skewConj`, `TauCeti.OreExtension.SkewConjAct`,
  `TauCeti.OreExtension.skewConjClass`, `TauCeti.OreExtension.IsSkewConj`,
  `TauCeti.OreExtension.isSkewConj_equivalence`: `(σ, δ)`-conjugation, `Dˣ`-action wrapper,
  conjugacy classes, and equivalence relation API.
- `TauCeti.OreExtension.X_sub_C_skewConj_mul_C`,
  `TauCeti.OreExtension.X_sub_C_eq_C_inv_sigma_mul_X_sub_C_skewConj_mul`,
  `TauCeti.OreExtension.X_sub_C_skewConj_mul_mem_span`,
  `TauCeti.OreExtension.skewEval_mul`: linear skew conjugation and Lam–Leroy product evaluation.
- `TauCeti.OreExtension.centralizerSubfield`, `TauCeti.OreExtension.skewModEnd`,
  `TauCeti.OreExtension.existsUnique_skewModEnd`,
  `TauCeti.OreExtension.skewModEnd_apply`, `TauCeti.OreExtension.ker_skewModEnd_eq_bot_iff`,
  `TauCeti.OreExtension.finiteDimensional_ker_skewModEnd`,
  `TauCeti.OreExtension.finrank_ker_skewModEnd_le`,
  `TauCeti.OreExtension.exists_finset_card_le_natDegree_isSkewConj_root`,
  `TauCeti.OreExtension.finite_orbit_skewEval_eq_zero`: centralizer division subring, Leroy's
  representation, kernel dimension bound, and Gordon–Motzkin bound.
- `TauCeti.OreExtension.IsSimilar.isUnit_map_iff`,
  `TauCeti.OreExtension.IsSimilar.isUnit_skewModEnd_iff`,
  `TauCeti.OreExtension.IsSimilar.exists_root_in_skewConjClass_iff`,
  `TauCeti.OreExtension.IsSimilar.exists_isSkewConj_root`: similarity invariance of unit images and
  root-bearing `(σ, δ)`-conjugacy classes.
- `TauCeti.OreExtension.IsAlgebraicConjClass`,
  `TauCeti.OreExtension.isAlgebraicConjClass_iff_finiteDimensional`,
  `TauCeti.OreExtension.isUnit_skewModEnd_iff_of_isAlgebraicConjClass`,
  `TauCeti.OreExtension.exists_root_in_skewConjClass_of_factor`,
  `TauCeti.OreExtension.IsWedderburn`,
  `TauCeti.OreExtension.isWedderburn_X_sub_C_mul_X_sub_C_iff`,
  `TauCeti.OreExtension.isWedderburn_X_sub_C_mul_X_sub_C_of_isAlgebraicConjClass`,
  `TauCeti.OreExtension.IsSemiInvariant`,
  `TauCeti.OreExtension.mul_C_eq_C_iterate_mul_of_monic_isSemiInvariant`,
  `TauCeti.OreExtension.skewEval_skewConj_mul_of_monic_isSemiInvariant`: algebraic conjugacy
  classes, Wedderburn polynomials, and semi-invariant skew polynomials.

## References

* Masood Aryapoor, *Skew-convex function rings and evaluation of skew rational functions*,
  arXiv:2308.12402 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

/-! ### 0. Canonical right vector-space structure over a division subring -/

namespace Subfield

section RightModule

variable {D : Type*} [DivisionRing D]

/-- Right vector-space structure on a division ring `D` over any division subring `S : Subfield D`,
represented via `MulOpposite` by `c • x = x * (c.unop : D)`. -/
@[instance_reducible]
def instModuleMulOpposite (S : Subfield D) : Module Sᵐᵒᵖ D where
  smul c x := x * (c.unop : D)
  one_smul x := mul_one x
  mul_smul c₁ c₂ x := by
    change x * ((c₂.unop * c₁.unop : S) : D) = (x * (c₂.unop : D)) * (c₁.unop : D)
    rw [Subfield.coe_mul, mul_assoc]
  zero_smul x := mul_zero x
  smul_zero c := zero_mul (c.unop : D)
  add_smul c₁ c₂ x := by
    change x * ((c₁.unop + c₂.unop : S) : D) = x * (c₁.unop : D) + x * (c₂.unop : D)
    rw [Subfield.coe_add, mul_add]
  smul_add c x₁ x₂ := add_mul x₁ x₂ (c.unop : D)

scoped[OreExtension] attribute [instance] Subfield.instModuleMulOpposite
open scoped OreExtension

/-- Right scalar multiplication of `Sᵐᵒᵖ` on `D` multiplies on the right by `(c.unop : D)`. -/
@[simp, grind =]
theorem smul_eq_mul_unop {S : Subfield D} (c : Sᵐᵒᵖ) (x : D) :
    c • x = x * (c.unop : D) :=
  rfl

/-- Right scalar multiplication by `MulOpposite.op c` (`c : S`) multiplies on the right by
`(c : D)`. -/
theorem op_smul_eq_mul {S : Subfield D} (c : S) (x : D) :
    MulOpposite.op c • x = x * (c : D) :=
  rfl

end RightModule

end Subfield

open scoped OreExtension

namespace TauCeti.OreExtension

/-! ### 1. Skew conjugation, left `Dˣ`-action, and `(σ, δ)`-conjugacy classes -/

section SkewConj

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]

/-- Lam–Leroy `(σ, δ)`-conjugation of `a : D` by a unit `u : Dˣ`:
`skewConj σ δ u a = σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹`. -/
def skewConj (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (u : Dˣ) (a : D) : D :=
  σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹

/-- Defining formula for `skewConj`. -/
theorem skewConj_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (u : Dˣ) (a : D) :
    skewConj σ δ u a = σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹ :=
  rfl

/-- For `σ = AlgHom.id k D` and `δ = 0`, `skewConj` reduces to ordinary conjugation
`u * a * ↑u⁻¹`. -/
@[simp, grind =]
theorem skewConj_id_zero (u : Dˣ) (a : D) :
    skewConj (AlgHom.id k D) 0 u a = u * a * ↑u⁻¹ := by
  simp [skewConj_def]

section FixedTwist

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Conjugating by `1 : Dˣ` acts as the identity on `D`. -/
@[simp, grind =]
theorem skewConj_one (a : D) : skewConj σ δ 1 a = a := by
  simp [skewConj_def]

/-- Linear equation characterization of `(σ, δ)`-conjugation:
`skewConj σ δ u a = b ↔ σ u * a + δ u = b * u`. -/
theorem skewConj_eq_iff (u : Dˣ) (a b : D) :
    skewConj σ δ u a = b ↔ σ u * a + δ u = b * u := by
  rw [skewConj_def, ← add_mul]
  exact ⟨fun h ↦ by rw [← h, mul_assoc, Units.inv_mul, mul_one],
    fun h ↦ by rw [h, mul_assoc, Units.mul_inv, mul_one]⟩

/-- Associativity of the left `Dˣ`-action by `(σ, δ)`-conjugation:
`skewConj σ δ (u * v) a = skewConj σ δ u (skewConj σ δ v a)`. -/
theorem skewConj_mul (u v : Dˣ) (a : D) :
    skewConj σ δ (u * v) a = skewConj σ δ u (skewConj σ δ v a) := by
  have hinv : ((u * v)⁻¹ : Dˣ) = v⁻¹ * u⁻¹ := mul_inv_rev u v
  simp only [skewConj_def, Units.val_mul, hinv, map_mul σ, δ.leibniz, mul_add, add_mul, mul_assoc]
  rw [Units.mul_inv_cancel_left]
  abel

/-- Conjugating by `u⁻¹` cancels conjugation by `u`. -/
@[simp, grind =]
theorem skewConj_inv_apply (u : Dˣ) (a : D) :
    skewConj σ δ u⁻¹ (skewConj σ δ u a) = a := by
  rw [← skewConj_mul, inv_mul_cancel, skewConj_one]

/-- Conjugating by `u` cancels conjugation by `u⁻¹`. -/
@[simp, grind =]
theorem skewConj_apply_inv (u : Dˣ) (a : D) :
    skewConj σ δ u (skewConj σ δ u⁻¹ a) = a := by
  rw [← skewConj_mul, mul_inv_cancel, skewConj_one]

end FixedTwist

/-- Type wrapper around `D` carrying the left `(σ, δ)`-conjugation action of `Dˣ`. -/
@[ext]
structure SkewConjAct (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) where
  /-- Wrap an element of `D` for the left `(σ, δ)`-conjugation action of `Dˣ`. -/
  ofVal ::
  /-- Underlying element of `D`. -/
  toVal : D

section ActAndClass

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

theorem SkewConjAct.toVal_ofVal (a : D) :
    (SkewConjAct.ofVal (σ := σ) (δ := δ) a).toVal = a :=
  rfl

@[simp, grind =]
theorem SkewConjAct.ofVal_toVal (x : SkewConjAct σ δ) :
    SkewConjAct.ofVal x.toVal = x :=
  rfl

/-- Left `Dˣ`-action on `SkewConjAct σ δ` via `(σ, δ)`-conjugation. -/
instance instMulActionSkewConjAct : MulAction Dˣ (SkewConjAct σ δ) where
  smul u x := ⟨skewConj σ δ u x.toVal⟩
  one_smul x := SkewConjAct.ext (skewConj_one x.toVal)
  mul_smul u v x := SkewConjAct.ext (skewConj_mul u v x.toVal)

/-- Underlying value of the `Dˣ`-action on `SkewConjAct σ δ`. -/
@[simp, grind =]
theorem toVal_smul (u : Dˣ) (x : SkewConjAct σ δ) :
    (u • x).toVal = skewConj σ δ u x.toVal :=
  rfl

end ActAndClass

/-- The `(σ, δ)`-conjugacy class `Δ^{σ, δ}(a)` of `a : D`, defined as the `Dˣ`-orbit
`{skewConj σ δ u a | u : Dˣ}`. -/
def skewConjClass (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) : Set D :=
  Set.range fun u : Dˣ ↦ skewConj σ δ u a

/-- Defining formula for `skewConjClass`. -/
theorem skewConjClass_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) :
    skewConjClass σ δ a = Set.range fun u : Dˣ ↦ skewConj σ δ u a :=
  rfl

/-- Two elements `a, b : D` are `(σ, δ)`-conjugate if `b` belongs to `skewConjClass σ δ a`. -/
def IsSkewConj (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a b : D) : Prop :=
  b ∈ skewConjClass σ δ a

/-- Defining characterization of `IsSkewConj`. -/
theorem isSkewConj_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a b : D) :
    IsSkewConj σ δ a b ↔ b ∈ skewConjClass σ δ a :=
  Iff.rfl

section ConjEquivalence

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Existential unit witness characterization of membership in `skewConjClass`. -/
@[grind =]
theorem mem_skewConjClass_iff {a b : D} :
    b ∈ skewConjClass σ δ a ↔ ∃ u : Dˣ, skewConj σ δ u a = b :=
  Iff.rfl

/-- Existential unit witness characterization of `IsSkewConj`. -/
theorem isSkewConj_iff {a b : D} :
    IsSkewConj σ δ a b ↔ ∃ u : Dˣ, skewConj σ δ u a = b :=
  Iff.rfl

/-- Reflexivity of `(σ, δ)`-conjugacy. -/
@[simp]
theorem IsSkewConj.refl (a : D) : IsSkewConj σ δ a a :=
  ⟨1, skewConj_one a⟩

/-- Symmetry of `(σ, δ)`-conjugacy. -/
theorem IsSkewConj.symm {a b : D} (h : IsSkewConj σ δ a b) : IsSkewConj σ δ b a := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  change skewConj σ δ u⁻¹ b = a
  change skewConj σ δ u a = b at hu
  rw [← hu, skewConj_inv_apply]

/-- Transitivity of `(σ, δ)`-conjugacy. -/
theorem IsSkewConj.trans {a b c : D} (hab : IsSkewConj σ δ a b) (hbc : IsSkewConj σ δ b c) :
    IsSkewConj σ δ a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨v * u, ?_⟩
  change skewConj σ δ (v * u) a = c
  change skewConj σ δ u a = b at hu
  change skewConj σ δ v b = c at hv
  rw [skewConj_mul, hu, hv]

/-- `(σ, δ)`-conjugacy is an equivalence relation on `D`. -/
theorem isSkewConj_equivalence : Equivalence (IsSkewConj σ δ) :=
  ⟨IsSkewConj.refl, IsSkewConj.symm, IsSkewConj.trans⟩

/-- Every element `a : D` belongs to its own `(σ, δ)`-conjugacy class. -/
@[simp]
theorem self_mem_skewConjClass (a : D) : a ∈ skewConjClass σ δ a :=
  IsSkewConj.refl a

/-- `(σ, δ)`-conjugacy classes are invariant under `skewConj σ δ u`. -/
@[simp, grind =]
theorem skewConj_mem_skewConjClass_iff (u : Dˣ) {a b : D} :
    skewConj σ δ u b ∈ skewConjClass σ δ a ↔ b ∈ skewConjClass σ δ a := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨u⁻¹ * v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨u * v, ?_⟩⟩
  · change skewConj σ δ (u⁻¹ * v) a = b
    change skewConj σ δ v a = skewConj σ δ u b at hv
    rw [skewConj_mul, hv, skewConj_inv_apply]
  · change skewConj σ δ (u * v) a = skewConj σ δ u b
    change skewConj σ δ v a = b at hv
    rw [skewConj_mul, hv]

/-- Two `(σ, δ)`-conjugacy classes coincide if and only if their basepoints are `(σ, δ)`-conjugate.
-/
theorem skewConjClass_eq_iff {a b : D} :
    skewConjClass σ δ a = skewConjClass σ δ b ↔ IsSkewConj σ δ a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ Set.ext fun c ↦ ?_⟩
  · change b ∈ skewConjClass σ δ a
    rw [h]
    exact self_mem_skewConjClass b
  · exact ⟨fun hac ↦ hab.symm.trans hac, fun hbc ↦ hab.trans hbc⟩

end ConjEquivalence

/-! ### 2. Linear conjugation and the Lam–Leroy product evaluation formula -/

section ProductFormula

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Linear skew conjugation identity `(X - C (skewConj σ δ u a)) * C u = C (σ u) * (X - C a)`. -/
theorem X_sub_C_skewConj_mul_C (u : Dˣ) (a : D) :
    (X (σ := σ) (δ := δ) - C (skewConj σ δ u a)) * C (u : D) = C (σ u) * (X - C a) := by
  have hu : skewConj σ δ u a * (u : D) = σ u * a + δ u :=
    ((skewConj_eq_iff u a _).mp rfl).symm
  rw [sub_mul, X_mul_C, ← C_mul, hu, map_add C, C_mul, mul_sub]
  abel

/-- Solved linear skew conjugation identity
`X - C a = C (σ u)⁻¹ * (X - C (skewConj σ δ u a)) * C u`. -/
theorem X_sub_C_eq_C_inv_sigma_mul_X_sub_C_skewConj_mul (u : Dˣ) (a : D) :
    X (σ := σ) (δ := δ) - C a =
      C (σ u)⁻¹ * (X - C (skewConj σ δ u a)) * C (u : D) := by
  rw [mul_assoc, X_sub_C_skewConj_mul_C, ← mul_assoc, ← C_mul, ← map_inv₀ σ,
    ← map_mul σ, inv_mul_cancel₀ u.ne_zero, map_one, C_one, one_mul]

/-- When `skewEval a q ≠ 0`, left-multiplying `q` by `X - C (skewConj σ δ (skewEval a q) a)` lands
inside the principal left ideal `Ideal.span {X - C a}`. -/
theorem X_sub_C_skewConj_mul_mem_span {a : D} {q : OreExtension σ δ}
    (hq : skewEval a q ≠ 0) :
    (X - C (skewConj σ δ (Units.mk0 (skewEval a q) hq) a)) * q ∈
      Ideal.span ({X - C a} : Set (OreExtension σ δ)) := by
  let u : Dˣ := Units.mk0 (skewEval a q) hq
  have hq_eq : q = divByXSubC a q * (X - C a) + C (u : D) :=
    (divByXSubC_mul_X_sub_C_add a q).symm
  rw [Ideal.mem_span_singleton']
  refine ⟨(X - C (skewConj σ δ u a)) * divByXSubC a q + C (σ u), ?_⟩
  rw [add_mul, mul_assoc, ← X_sub_C_skewConj_mul_C u a, ← mul_add, ← hq_eq]

/-- **Lam–Leroy Product Evaluation Formula**: evaluating a product `p * q` at `a : D` yields `0`
when `skewEval a q = 0` and `skewEval (skewConj σ δ (skewEval a q) a) p * skewEval a q` otherwise.
-/
theorem skewEval_mul (a : D) (p q : OreExtension σ δ) :
    skewEval a (p * q) =
      @dite D (skewEval a q = 0) (Classical.propDecidable _)
        (fun _ ↦ 0)
        (fun hq ↦ skewEval (skewConj σ δ (Units.mk0 (skewEval a q) hq) a) p * skewEval a q) := by
  classical
  split_ifs with hq
  · obtain ⟨s, rfl⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C a q).mp hq
    exact (skewEval_eq_zero_iff_exists_mul_X_sub_C a _).mpr ⟨p * s, (mul_assoc p s _).symm⟩
  · let u : Dˣ := Units.mk0 (skewEval a q) hq
    let b : D := skewConj σ δ u a
    have hp_eq : p = divByXSubC b p * (X - C b) + C (skewEval b p) :=
      (divByXSubC_mul_X_sub_C_add b p).symm
    have hmem : divByXSubC b p * ((X - C b) * q) ∈
        Ideal.span ({X - C a} : Set (OreExtension σ δ)) :=
      (Ideal.span ({X - C a} : Set _)).mul_mem_left _ (X_sub_C_skewConj_mul_mem_span hq)
    calc
      skewEval a (p * q)
        = skewEval a (divByXSubC b p * ((X - C b) * q) + C (skewEval b p) * q) := by
          conv_lhs => rw [hp_eq, add_mul, mul_assoc]
      _ = skewEval a (divByXSubC b p * ((X - C b) * q)) + skewEval a (C (skewEval b p) * q) :=
          map_add (skewEval a) _ _
      _ = 0 + skewEval b p * skewEval a q := by
          rw [(skewEval_eq_zero_iff_mem_span a _).mpr hmem, skewEval_C_mul]
      _ = skewEval b p * skewEval a q := zero_add _

end ProductFormula

/-! ### 3. Centralizer division subrings, Leroy's `skewModEnd`, and Gordon–Motzkin bound -/

/-- The `(σ, δ)`-centralizer division subring `C^{σ, δ}(a) = {b : D | σ b * a + δ b = a * b}` of
`a : D` inside `D`. -/
def centralizerSubfield (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) : Subfield D where
  carrier := {b : D | σ b * a + δ b = a * b}
  mul_mem' {b c} hb hc := by
    change σ (b * c) * a + δ (b * c) = a * (b * c)
    have hb' : σ b * a + δ b = a * b := hb
    have hc' : σ c * a + δ c = a * c := hc
    calc
      σ (b * c) * a + δ (b * c)
        = σ b * (σ c * a + δ c) + δ b * c := by
          rw [map_mul σ, δ.leibniz, mul_add, mul_assoc (σ b) (σ c) a, add_assoc]
      _ = (σ b * a + δ b) * c := by rw [hc', ← mul_assoc, add_mul]
      _ = a * (b * c) := by rw [hb', mul_assoc]
  one_mem' := by
    change σ 1 * a + δ 1 = a * 1
    simp
  add_mem' {b c} hb hc := by
    change σ (b + c) * a + δ (b + c) = a * (b + c)
    have hb' : σ b * a + δ b = a * b := hb
    have hc' : σ c * a + δ c = a * c := hc
    rw [map_add σ, map_add δ, add_mul, add_add_add_comm, hb', hc', ← mul_add]
  zero_mem' := by
    change σ 0 * a + δ 0 = a * 0
    simp
  neg_mem' {b} hb := by
    change σ (-b) * a + δ (-b) = a * (-b)
    have hb' : σ b * a + δ b = a * b := hb
    rw [map_neg σ, map_neg δ, neg_mul, ← neg_add, hb', mul_neg]
  inv_mem' {b} hb := by
    change σ b⁻¹ * a + δ b⁻¹ = a * b⁻¹
    by_cases hb0 : b = 0
    · rw [hb0, inv_zero]
      simp
    · let u : Dˣ := Units.mk0 b hb0
      have hu : skewConj σ δ u a = a := (skewConj_eq_iff u a a).mpr hb
      have hinv : skewConj σ δ u⁻¹ a = a := by
        calc
          skewConj σ δ u⁻¹ a = skewConj σ δ u⁻¹ (skewConj σ δ u a) := by rw [hu]
          _ = a := skewConj_inv_apply u a
      simpa [u] using (skewConj_eq_iff u⁻¹ a a).mp hinv

/-- For `σ = AlgHom.id k D` and `δ = 0`, the centralizer subfield `centralizerSubfield` contains
the center `Subfield.center D`. -/
theorem center_le_centralizerSubfield_id_zero (a : D) :
    Subfield.center D ≤ centralizerSubfield (AlgHom.id k D) 0 a := fun z hz ↦ by
  change z * a + 0 = a * z
  rw [add_zero]
  exact (Subfield.mem_center_iff.mp hz a).symm

section CentralizerAndLambda

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- Carrier set of `centralizerSubfield σ δ a`. -/
theorem coe_centralizerSubfield (a : D) :
    (centralizerSubfield σ δ a : Set D) = {b : D | σ b * a + δ b = a * b} :=
  rfl

@[simp, grind =]
theorem mem_centralizerSubfield_iff {a b : D} :
    b ∈ centralizerSubfield σ δ a ↔ σ b * a + δ b = a * b :=
  Iff.rfl

/-- A unit `u : Dˣ` lies in `centralizerSubfield σ δ a` if and only if it fixes `a` under
`skewConj σ δ`. -/
theorem units_coe_mem_centralizerSubfield_iff (u : Dˣ) {a : D} :
    (u : D) ∈ centralizerSubfield σ δ a ↔ skewConj σ δ u a = a := by
  rw [mem_centralizerSubfield_iff, skewConj_eq_iff]

/-- Stabilizer-union-zero characterization of `centralizerSubfield σ δ a`:
`b ∈ centralizerSubfield σ δ a ↔ b = 0 ∨ ∃ u : Dˣ, (u : D) = b ∧ skewConj σ δ u a = a`. -/
theorem mem_centralizerSubfield_iff_skewConj {a b : D} :
    b ∈ centralizerSubfield σ δ a ↔
      b = 0 ∨ ∃ u : Dˣ, (u : D) = b ∧ skewConj σ δ u a = a := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  · by_cases hb0 : b = 0
    · exact Or.inl hb0
    · exact Or.inr ⟨Units.mk0 b hb0, rfl,
        (units_coe_mem_centralizerSubfield_iff (Units.mk0 b hb0)).mp hb⟩
  · rintro (rfl | ⟨u, rfl, hu⟩)
    · exact (centralizerSubfield σ δ a).zero_mem
    · exact (units_coe_mem_centralizerSubfield_iff u).mpr hu

/-- Leroy's unital ring homomorphism `λ_a : D[X; σ, δ] →+* End(D_{C^{σ, δ}(a)})`, sending constants
`C c` to left multiplication `(x ↦ c * x)` and `X` to `(x ↦ σ x * a + δ x)`. -/
@[no_expose]
def skewModEnd (a : D) :
    OreExtension σ δ →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ D :=
  let leftMul : D →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ D :=
    { toFun := fun c ↦
        { toFun := fun x ↦ c * x
          map_add' := mul_add c
          map_smul' := fun b x ↦ by simp [mul_assoc] }
      map_one' := LinearMap.ext one_mul
      map_mul' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ mul_assoc c₁ c₂ x
      map_zero' := LinearMap.ext zero_mul
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_mul c₁ c₂ x }
  let shiftEnd : Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ D :=
    { toFun := fun x ↦ σ x * a + δ x
      map_add' := fun x y ↦ by rw [map_add σ, map_add δ, add_mul, add_add_add_comm]
      map_smul' := fun b x ↦ by
        simp only [RingHom.id_apply, Subfield.smul_eq_mul_unop]
        calc
          σ (x * (b.unop : D)) * a + δ (x * (b.unop : D))
            = σ x * (σ (b.unop : D) * a + δ (b.unop : D)) + δ x * (b.unop : D) := by
              rw [map_mul σ, δ.leibniz, mul_add, mul_assoc (σ x) (σ (b.unop : D)) a, add_assoc]
          _ = (σ x * a + δ x) * (b.unop : D) := by
              rw [b.unop.property, ← mul_assoc, add_mul] }
  lift leftMul shiftEnd fun c ↦ LinearMap.ext fun x ↦ by
    change σ (c * x) * a + δ (c * x) = σ c * (σ x * a + δ x) + δ c * x
    rw [map_mul σ, δ.leibniz, mul_add, mul_assoc (σ c) (σ x) a, add_assoc]

/-- Generator characterization of `skewModEnd`. -/
theorem skewModEnd_def (a : D) :
    (∀ c x : D, skewModEnd (σ := σ) (δ := δ) a (C c) x = c * x) ∧
      ∀ x : D, skewModEnd (σ := σ) (δ := δ) a X x = σ x * a + δ x :=
  ⟨fun c x ↦ by rw [skewModEnd, lift_C]; rfl, fun x ↦ by rw [skewModEnd, lift_X]; rfl⟩

@[simp, grind =]
theorem skewModEnd_C_apply (a c x : D) :
    skewModEnd (σ := σ) (δ := δ) a (C c) x = c * x :=
  (skewModEnd_def a).1 c x

@[simp, grind =]
theorem skewModEnd_X_apply (a x : D) :
    skewModEnd (σ := σ) (δ := δ) a X x = σ x * a + δ x :=
  (skewModEnd_def a).2 x

/-- Existence and uniqueness of Leroy's unital ring homomorphism
`OreExtension σ δ →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ D` sending constants `C c` to left
multiplication `(x ↦ c * x)` and `X` to `(x ↦ σ x * a + δ x)`. -/
theorem existsUnique_skewModEnd (a : D) :
    ∃! Φ : OreExtension σ δ →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ D,
      (∀ c x : D, Φ (C c) x = c * x) ∧ ∀ x : D, Φ X x = σ x * a + δ x :=
  ⟨skewModEnd a, skewModEnd_def a, fun _ ⟨hC, hX⟩ ↦
    ringHom_ext (fun c ↦ LinearMap.ext fun x ↦ (hC c x).trans (skewModEnd_C_apply a c x).symm)
      (LinearMap.ext fun x ↦ (hX x).trans (skewModEnd_X_apply a x).symm)⟩

private theorem skewModEnd_X_pow_apply_one (a : D) (n : ℕ) :
    skewModEnd (σ := σ) (δ := δ) a (X ^ n) 1 = normPower σ δ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul]
    change skewModEnd a X (skewModEnd a (X ^ n) 1) = normPower σ δ a (n + 1)
    rw [ih, skewModEnd_X_apply, normPower_succ]

/-- Evaluating `skewModEnd a P` at `1 : D` recovers `skewEval a P`. -/
@[simp, grind =]
theorem skewModEnd_apply_one (a : D) (P : OreExtension σ δ) :
    skewModEnd a P 1 = skewEval a P := by
  induction P using induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [← C_mul_X_pow_eq_monomial, map_add, map_mul, LinearMap.add_apply]
    change skewModEnd a (C r) (skewModEnd a (X ^ n) 1) + skewModEnd a p 1 =
      skewEval a (C r * X ^ n + p)
    rw [skewModEnd_C_apply, skewModEnd_X_pow_apply_one, ih, map_add (skewEval a),
      skewEval_C_mul, skewEval_X_pow]

/-- Pointwise evaluation formula for Leroy's endomorphism representation:
`skewModEnd a P x` vanishes at `x = 0` and equals `skewEval (skewConj σ δ x a) P * x` for `x ≠ 0`.
-/
theorem skewModEnd_apply (a : D) (P : OreExtension σ δ) (x : D) :
    skewModEnd a P x =
      @dite D (x = 0) (Classical.propDecidable _)
        (fun _ ↦ 0)
        (fun hx ↦ skewEval (skewConj σ δ (Units.mk0 x hx) a) P * x) := by
  classical
  have hx1 : skewModEnd (σ := σ) (δ := δ) a (C x) 1 = x := by
    rw [skewModEnd_C_apply, mul_one]
  have hmul : skewModEnd a P x = skewEval a (P * C x) := by
    rw [← skewModEnd_apply_one a (P * C x), map_mul, mul_apply_eq_comp, hx1]
  rw [hmul]
  split_ifs with hx
  · subst hx
    simp
  · have hCx : skewEval (σ := σ) (δ := δ) a (C x) ≠ 0 := by simpa using hx
    rw [skewEval_mul a P (C x), dite_eq_right (fun h ↦ absurd h hCx)]
    have hu : Units.mk0 (skewEval (σ := σ) (δ := δ) a (C x)) hCx = Units.mk0 x hx :=
      Units.ext (skewEval_C a x)
    rw [hu, skewEval_C]

/-- The kernel of `skewModEnd a P` is trivial if and only if `P` has no right root in
`skewConjClass σ δ a`. -/
theorem ker_skewModEnd_eq_bot_iff (a : D) (P : OreExtension σ δ) :
    LinearMap.ker (skewModEnd a P) = ⊥ ↔
      ∀ c ∈ skewConjClass σ δ a, skewEval c P ≠ 0 := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h c ⟨u, hu⟩ hc ↦ u.ne_zero (h (u : D) ?_), fun h x hx ↦ ?_⟩
  · rw [LinearMap.mem_ker, skewModEnd_apply, dite_eq_right (fun h0 ↦ u.ne_zero h0)]
    have hu_eq : Units.mk0 (u : D) u.ne_zero = u := Units.ext rfl
    change skewEval (skewConj σ δ (Units.mk0 (u : D) u.ne_zero) a) P * (u : D) = 0
    change skewConj σ δ u a = c at hu
    rw [hu_eq, hu, hc, zero_mul]
  · by_contra hx0
    have hx' := LinearMap.mem_ker.mp hx
    rw [skewModEnd_apply, dite_eq_right (fun h0 ↦ hx0 h0), mul_eq_zero] at hx'
    exact h _ ⟨Units.mk0 x hx0, rfl⟩ (hx'.resolve_right hx0)

private theorem ker_skewModEnd_finiteDimensional_and_finrank_le (a : D) :
    ∀ (n : ℕ) (P : OreExtension σ δ), P ≠ 0 → P.natDegree = n →
      FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ (LinearMap.ker (skewModEnd a P)) ∧
        Module.finrank (centralizerSubfield σ δ a)ᵐᵒᵖ (LinearMap.ker (skewModEnd a P)) ≤ n := by
  let F := (centralizerSubfield σ δ a)ᵐᵒᵖ
  intro n
  induction n with
  | zero =>
    intro P hP hn
    have hbot : LinearMap.ker (skewModEnd a P) = ⊥ := by
      by_contra hne
      obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have h0 := LinearMap.mem_ker.mp hx₀_ker
      rw [skewModEnd_apply, dite_eq_right (fun h ↦ hx₀_ne h), mul_eq_zero] at h0
      obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C _ P).mp (h0.resolve_right hx₀_ne)
      have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hP)
      have hdeg : P.natDegree = Q.natDegree + 1 := by
        rw [hPQ, (monic_X_sub_C _).natDegree_mul hQ_ne, natDegree_X_sub_C]
      omega
    rw [hbot]
    exact ⟨inferInstance, by simp⟩
  | succ m ih =>
    intro P hP hn
    by_cases hbot : LinearMap.ker (skewModEnd a P) = ⊥
    · rw [hbot]
      exact ⟨inferInstance, by simp⟩
    · obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let u₀ : Dˣ := Units.mk0 x₀ hx₀_ne
      let b : D := skewConj σ δ u₀ a
      have hb_eval : skewEval b P = 0 := by
        have h0 := LinearMap.mem_ker.mp hx₀_ker
        rw [skewModEnd_apply, dite_eq_right (fun h ↦ hx₀_ne h), mul_eq_zero] at h0
        exact h0.resolve_right hx₀_ne
      obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C b P).mp hb_eval
      have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hP)
      have hQ_deg : Q.natDegree = m := by
        have hdeg : P.natDegree = Q.natDegree + 1 := by
          rw [hPQ, (monic_X_sub_C b).natDegree_mul hQ_ne, natDegree_X_sub_C]
        omega
      obtain ⟨hL_fd, hL_rk⟩ := ih Q hQ_ne hQ_deg
      let K := LinearMap.ker (skewModEnd a P)
      let L := LinearMap.ker (skewModEnd a Q)
      let f := skewModEnd (σ := σ) (δ := δ) a (X - C b)
      have hg_mem : ∀ v : K, f v.val ∈ L := fun v ↦ by
        rw [LinearMap.mem_ker]
        calc
          skewModEnd a Q (f v.val) = (skewModEnd a Q * f) v.val := rfl
          _ = skewModEnd a P v.val := by rw [← map_mul, ← hPQ]
          _ = 0 := LinearMap.mem_ker.mp v.property
      let g : K →ₗ[F] L :=
        { toFun := fun v ↦ ⟨f v.val, hg_mem v⟩
          map_add' := fun v w ↦ Subtype.ext (map_add f v.val w.val)
          map_smul' := fun c v ↦ Subtype.ext (map_smul f c v.val) }
      let v₀ : K := ⟨x₀, hx₀_ker⟩
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hx₀_ne (congrArg Subtype.val h0)
      have hker_g : LinearMap.ker g = Submodule.span F {v₀} := by
        refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        · have hfv : f v.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
          by_cases hv1 : v.val = 0
          · rw [show v = 0 from Subtype.ext hv1]
            exact zero_mem _
          · let u : Dˣ := Units.mk0 v.val hv1
            dsimp only [f] at hfv
            rw [skewModEnd_apply, dite_eq_right (fun h ↦ hv1 h), map_sub, skewEval_X,
              skewEval_C, mul_eq_zero, sub_eq_zero] at hfv
            have hconj : skewConj σ δ (u₀⁻¹ * u) a = a := by
              rw [skewConj_mul, hfv.resolve_right hv1, skewConj_inv_apply]
            have hc_mem : ((u₀⁻¹ * u : Dˣ) : D) ∈ centralizerSubfield σ δ a :=
              (units_coe_mem_centralizerSubfield_iff _).mpr hconj
            let c : centralizerSubfield σ δ a := ⟨((u₀⁻¹ * u : Dˣ) : D), hc_mem⟩
            refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op c, Subtype.ext ?_⟩
            change x₀ * (↑u₀⁻¹ * v.val) = v.val
            exact Units.mul_inv_cancel_left u₀ v.val
        · rw [LinearMap.mem_ker]
          ext
          change f x₀ = 0
          dsimp only [f]
          rw [skewModEnd_apply, dite_eq_right (fun h ↦ hx₀_ne h), map_sub, skewEval_X,
            skewEval_C]
          change (b - b) * x₀ = 0
          rw [sub_self, zero_mul]
      have hker_fd : Module.Finite F (LinearMap.ker g) := by
        rw [hker_g]
        infer_instance
      have hquot_fd : Module.Finite F (K ⧸ LinearMap.ker g) :=
        Module.Finite.equiv g.quotKerEquivRange.symm
      have hK_fd : FiniteDimensional F K :=
        Module.Finite.of_submodule_quotient (LinearMap.ker g)
      refine ⟨hK_fd, ?_⟩
      have hrank : Module.finrank F (LinearMap.range g) + Module.finrank F (LinearMap.ker g) =
          Module.finrank F K := LinearMap.finrank_range_add_finrank_ker g
      have hker_rk : Module.finrank F (LinearMap.ker g) = 1 := by
        rw [hker_g]
        exact finrank_span_singleton hv₀_ne
      have hran_rk : Module.finrank F (LinearMap.range g) ≤ m :=
        (Submodule.finrank_le _).trans (hQ_deg ▸ hL_rk)
      change Module.finrank F K ≤ m + 1
      omega

/-- For every nonzero Ore polynomial `P`, the kernel `LinearMap.ker (skewModEnd a P)` is
finite-dimensional over `(centralizerSubfield σ δ a)ᵐᵒᵖ`. -/
theorem finiteDimensional_ker_skewModEnd (a : D) {P : OreExtension σ δ} (hP : P ≠ 0) :
    FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ (LinearMap.ker (skewModEnd a P)) :=
  (ker_skewModEnd_finiteDimensional_and_finrank_le a P.natDegree P hP rfl).1

/-- For every nonzero Ore polynomial `P`, the right `centralizerSubfield σ δ a`-dimension of
`LinearMap.ker (skewModEnd a P)` is at most `P.natDegree`. -/
theorem finrank_ker_skewModEnd_le (a : D) {P : OreExtension σ δ} (hP : P ≠ 0) :
    Module.finrank (centralizerSubfield σ δ a)ᵐᵒᵖ (LinearMap.ker (skewModEnd a P)) ≤
      P.natDegree :=
  (ker_skewModEnd_finiteDimensional_and_finrank_le a P.natDegree P hP rfl).2

/-- **Gordon–Motzkin Conjugacy-Class Bound**: every nonzero Ore polynomial `P` over a division ring
`D` has right roots in at most `P.natDegree` distinct `(σ, δ)`-conjugacy classes. -/
theorem exists_finset_card_le_natDegree_isSkewConj_root {P : OreExtension σ δ} (hP : P ≠ 0) :
    ∃ S : Finset D, S.card ≤ P.natDegree ∧
      ∀ c : D, skewEval c P = 0 → ∃ b ∈ S, IsSkewConj σ δ b c := by
  classical
  suffices ∀ (n : ℕ) (P : OreExtension σ δ), P ≠ 0 → P.natDegree = n →
      ∃ S : Finset D, S.card ≤ n ∧ ∀ c : D, skewEval c P = 0 → ∃ b ∈ S, IsSkewConj σ δ b c from
    this P.natDegree P hP rfl
  intro n
  induction n with
  | zero =>
    intro P hP hn
    refine ⟨∅, by simp, fun c hc ↦ ?_⟩
    obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C c P).mp hc
    have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hP)
    have hdeg : P.natDegree = Q.natDegree + 1 := by
      rw [hPQ, (monic_X_sub_C c).natDegree_mul hQ_ne, natDegree_X_sub_C]
    omega
  | succ m ih =>
    intro P hP hn
    by_cases hroot : ∃ b₀ : D, skewEval b₀ P = 0
    · obtain ⟨b₀, hb₀⟩ := hroot
      obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C b₀ P).mp hb₀
      have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hP)
      have hQ_deg : Q.natDegree = m := by
        have hdeg : P.natDegree = Q.natDegree + 1 := by
          rw [hPQ, (monic_X_sub_C b₀).natDegree_mul hQ_ne, natDegree_X_sub_C]
        omega
      obtain ⟨S', hS'_card, hS'⟩ := ih Q hQ_ne hQ_deg
      refine ⟨insert b₀ S', (Finset.card_insert_le b₀ S').trans (Nat.add_le_add_right hS'_card 1),
        fun c hc ↦ ?_⟩
      rw [hPQ, skewEval_mul] at hc
      by_cases hcb : skewEval (σ := σ) (δ := δ) c (X - C b₀) = 0
      · have hceq : c = b₀ := sub_eq_zero.mp (by simpa using hcb)
        subst hceq
        exact ⟨c, Finset.mem_insert_self c S', IsSkewConj.refl c⟩
      · rw [dite_eq_right (fun h ↦ hcb h), mul_eq_zero] at hc
        obtain ⟨b, hbS', hbc'⟩ := hS' _ (hc.resolve_right hcb)
        have hc_conj : IsSkewConj σ δ c (skewConj σ δ (Units.mk0 _ hcb) c) := ⟨_, rfl⟩
        exact ⟨b, Finset.mem_insert_of_mem hbS', hbc'.trans hc_conj.symm⟩
    · push Not at hroot
      exact ⟨∅, by simp, fun c hc ↦ absurd hc (hroot c)⟩

/-- For every nonzero Ore polynomial `P`, the set of `(σ, δ)`-conjugacy orbits in
`MulAction.orbitRel.Quotient Dˣ (SkewConjAct σ δ)` containing a right root of `P` is finite. -/
theorem finite_orbit_skewEval_eq_zero {P : OreExtension σ δ} (hP : P ≠ 0) :
    {O : MulAction.orbitRel.Quotient Dˣ (SkewConjAct σ δ) |
      ∃ c ∈ O.orbit, skewEval c.toVal P = 0}.Finite := by
  obtain ⟨S, _, hS⟩ := exists_finset_card_le_natDegree_isSkewConj_root hP
  refine (S.finite_toSet.image
    (fun b : D ↦ (Quotient.mk'' ⟨b⟩ : MulAction.orbitRel.Quotient Dˣ (SkewConjAct σ δ)))).subset ?_
  rintro O ⟨c, hcO, hc0⟩
  obtain ⟨b, hbS, u, hu⟩ := hS c.toVal hc0
  refine ⟨b, hbS, ?_⟩
  have hmk : (Quotient.mk'' ⟨b⟩ : MulAction.orbitRel.Quotient Dˣ (SkewConjAct σ δ)) =
      Quotient.mk'' c :=
    Quotient.eq''.mpr ⟨u⁻¹, SkewConjAct.ext (by simp [← hu])⟩
  exact hmk.trans (MulAction.orbitRel.Quotient.mem_orbit.mp hcO)

end CentralizerAndLambda

/-! ### 4. Similarity invariance of homomorphic units and root-bearing conjugacy classes -/

section SimilarityInvariance

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem exists_intertwiners_of_isSimilar {P Q : OreExtension σ δ}
    (h : IsSimilar P Q) (hP : P ≠ 0) :
    ∃ u v w z p : OreExtension σ δ,
      P * u = w * Q ∧ Q * v = z * P ∧ u * v + p * P = 1 ∧ w * z + P * p = 1 := by
  let ψ := (isSimilar_def.mp h).some
  let IP : Ideal (OreExtension σ δ) := Ideal.span {P}
  let IQ : Ideal (OreExtension σ δ) := Ideal.span {Q}
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective IQ (ψ (Submodule.Quotient.mk 1))
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective IP (ψ.symm (Submodule.Quotient.mk 1))
  have hP1 : P • (Submodule.Quotient.mk (p := IP) 1) = 0 := by
    change Submodule.Quotient.mk (P * 1) = 0
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self P
  have hQ1 : Q • (Submodule.Quotient.mk (p := IQ) 1) = 0 := by
    change Submodule.Quotient.mk (Q * 1) = 0
    rw [mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self Q
  have hPu_mem : P * u ∈ IQ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change P • Submodule.Quotient.mk (p := IQ) u = 0
    rw [hu, ← map_smul, hP1, map_zero]
  have hQv_mem : Q * v ∈ IP := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Q • Submodule.Quotient.mk (p := IP) v = 0
    rw [hv, ← map_smul, hQ1, map_zero]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hPu_mem
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hQv_mem
  have huv_mk : Submodule.Quotient.mk (p := IP) (1 - u * v) = 0 := by
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]
    calc
      Submodule.Quotient.mk (p := IP) 1
        = ψ.symm (ψ (Submodule.Quotient.mk 1)) := (ψ.symm_apply_apply _).symm
      _ = ψ.symm (u • Submodule.Quotient.mk (p := IQ) 1) := by
          rw [← hu]
          change ψ.symm (Submodule.Quotient.mk u) = ψ.symm (Submodule.Quotient.mk (u * 1))
          rw [mul_one]
      _ = u • Submodule.Quotient.mk (p := IP) v := by rw [map_smul, hv]
      _ = Submodule.Quotient.mk (p := IP) (u * v) := rfl
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero IP).mp huv_mk)
  have huv : u * v + p * P = 1 := by
    rw [hp, add_sub_cancel]
  have hwz : w * z + P * p = 1 := by
    apply mul_right_cancel₀ hP
    calc
      (w * z + P * p) * P
        = w * (z * P) + P * (p * P) := by rw [add_mul, mul_assoc, mul_assoc]
      _ = (w * Q) * v + P * (p * P) := by rw [hz, mul_assoc]
      _ = P * (u * v + p * P) := by rw [hw, mul_assoc, mul_add]
      _ = 1 * P := by rw [huv, mul_one, one_mul]
  exact ⟨u, v, w, z, p, hw.symm, hz.symm, huv, hwz⟩

/-- If `P` and `Q` are similar Ore polynomials over a division ring `D`, then for every unital ring
homomorphism `Φ : OreExtension σ δ →+* E`, `Φ P` is a unit in `E` if and only if `Φ Q` is a unit
in `E`. -/
theorem IsSimilar.isUnit_map_iff {P Q : OreExtension σ δ} (h : IsSimilar P Q)
    {E : Type*} [Ring E] (Φ : OreExtension σ δ →+* E) :
    IsUnit (Φ P) ↔ IsUnit (Φ Q) := by
  have aux : ∀ {A B : OreExtension σ δ}, IsSimilar A B → IsUnit (Φ B) → IsUnit (Φ A) := by
    intro A B hAB hB
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := hAB.eq_zero_iff.mp hA0
      rw [hA0]
      rw [hB0] at hB
      exact hB
    · rcases hB with ⟨y, hy⟩
      obtain ⟨u, v, w, z, p, hAu, hBv, huv, hwz⟩ := exists_intertwiners_of_isSimilar hAB hA0
      let x : E := Φ u * ↑y⁻¹ * Φ z + Φ p
      have h1 : Φ A * x = 1 := by
        calc
          Φ A * x
            = Φ (A * u) * ↑y⁻¹ * Φ z + Φ (A * p) := by
              simp only [x, mul_add, map_mul, mul_assoc]
          _ = Φ w * ((y : E) * ↑y⁻¹) * Φ z + Φ (A * p) := by
              rw [hAu, map_mul, ← hy, mul_assoc (Φ w)]
          _ = Φ (w * z + A * p) := by rw [Units.mul_inv, mul_one, ← map_mul, ← map_add]
          _ = 1 := by rw [hwz, map_one]
      have h2 : x * Φ A = 1 := by
        calc
          x * Φ A
            = Φ u * ↑y⁻¹ * Φ (z * A) + Φ (p * A) := by
              simp only [x, add_mul, map_mul, mul_assoc]
          _ = Φ u * (↑y⁻¹ * (y : E)) * Φ v + Φ (p * A) := by
              rw [← hBv, map_mul, ← hy]
              simp only [mul_assoc]
          _ = Φ (u * v + p * A) := by rw [Units.inv_mul, mul_one, ← map_mul, ← map_add]
          _ = 1 := by rw [huv, map_one]
      exact ⟨⟨Φ A, x, h1, h2⟩, rfl⟩
  exact ⟨aux h.symm, aux h⟩

/-- Similar Ore polynomials map to simultaneously invertible operators under Leroy's representation
`skewModEnd a`. -/
theorem IsSimilar.isUnit_skewModEnd_iff {P Q : OreExtension σ δ} (h : IsSimilar P Q) (a : D) :
    IsUnit (skewModEnd a P) ↔ IsUnit (skewModEnd a Q) :=
  h.isUnit_map_iff (skewModEnd a)

/-- Similar Ore polynomials over a division ring have right roots in the exact same
`(σ, δ)`-conjugacy classes. -/
theorem IsSimilar.exists_root_in_skewConjClass_iff {P Q : OreExtension σ δ}
    (h : IsSimilar P Q) (a : D) :
    (∃ c ∈ skewConjClass σ δ a, skewEval c P = 0) ↔
      (∃ c ∈ skewConjClass σ δ a, skewEval c Q = 0) := by
  have aux : ∀ {A B : OreExtension σ δ}, IsSimilar A B →
      (∃ c ∈ skewConjClass σ δ a, skewEval c A = 0) →
      (∃ c ∈ skewConjClass σ δ a, skewEval c B = 0) := by
    intro A B hAB ⟨c, hc_mem, hc0⟩
    by_cases hA0 : A = 0
    · exact ⟨a, self_mem_skewConjClass a, by simp [hAB.eq_zero_iff.mp hA0]⟩
    · have hkerA : LinearMap.ker (skewModEnd a A) ≠ ⊥ := fun hbot ↦
        (ker_skewModEnd_eq_bot_iff a A).mp hbot c hc_mem hc0
      obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerA
      obtain ⟨u, v, _, z, p, _, hBv, huv, _⟩ := exists_intertwiners_of_isSimilar hAB hA0
      let y : D := skewModEnd a v x
      have hy_ker : y ∈ LinearMap.ker (skewModEnd a B) := by
        rw [LinearMap.mem_ker]
        calc
          skewModEnd a B y = skewModEnd a (B * v) x := by
            rw [map_mul]
            rfl
          _ = skewModEnd a z (skewModEnd a A x) := by
            rw [hBv, map_mul]
            rfl
          _ = 0 := by rw [LinearMap.mem_ker.mp hx_ker, map_zero]
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hx1 : skewModEnd a u y = x := by
          calc
            skewModEnd a u y
              = skewModEnd a (u * v) x + skewModEnd a p (skewModEnd a A x) := by
                rw [LinearMap.mem_ker.mp hx_ker, map_zero, add_zero, map_mul]
                rfl
            _ = skewModEnd a (u * v + p * A) x := by
                rw [map_add, map_mul, map_mul, LinearMap.add_apply]
                rfl
            _ = x := by
                rw [huv, map_one]
                rfl
        rw [hy0, map_zero] at hx1
        exact hx_ne hx1.symm
      by_contra hno
      push Not at hno
      have hbotB := (ker_skewModEnd_eq_bot_iff a B).mpr hno
      exact hy_ne ((Submodule.mem_bot _).mp (hbotB ▸ hy_ker))
  exact ⟨aux h, aux h.symm⟩

/-- Every right root `r` of an Ore polynomial `P` is `(σ, δ)`-conjugate to a right root `s` of any
similar Ore polynomial `Q`. -/
theorem IsSimilar.exists_isSkewConj_root {P Q : OreExtension σ δ} (h : IsSimilar P Q)
    {r : D} (hr : skewEval r P = 0) :
    ∃ s : D, IsSkewConj σ δ r s ∧ skewEval s Q = 0 :=
  (h.exists_root_in_skewConjClass_iff r).mp ⟨r, self_mem_skewConjClass r, hr⟩

end SimilarityInvariance

/-! ### 5. Algebraic conjugacy classes, Wedderburn polynomials, and semi-invariant polynomials -/

/-- The `(σ, δ)`-conjugacy class of `a : D` is *algebraic* if some nonzero Ore polynomial in
`OreExtension σ δ` vanishes identically on `skewConjClass σ δ a`. -/
def IsAlgebraicConjClass (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) : Prop :=
  ∃ P : OreExtension σ δ, P ≠ 0 ∧ ∀ c ∈ skewConjClass σ δ a, skewEval c P = 0

/-- Defining formula for `IsAlgebraicConjClass`. -/
theorem isAlgebraicConjClass_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (a : D) :
    IsAlgebraicConjClass σ δ a ↔
      ∃ P : OreExtension σ δ, P ≠ 0 ∧ ∀ c ∈ skewConjClass σ δ a, skewEval c P = 0 :=
  Iff.rfl

section AlgebraicAndWedderburn

variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- The `(σ, δ)`-conjugacy class of `a : D` is algebraic if and only if `D` is finite-dimensional
as a right vector space over `centralizerSubfield σ δ a`. -/
theorem isAlgebraicConjClass_iff_finiteDimensional (a : D) :
    IsAlgebraicConjClass σ δ a ↔ FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ D := by
  let F := (centralizerSubfield σ δ a)ᵐᵒᵖ
  refine ⟨fun ⟨P, hP, hvan⟩ ↦ ?_, fun hfd ↦ ?_⟩
  · have htop : LinearMap.ker (skewModEnd a P) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [LinearMap.mem_ker, skewModEnd_apply]
      by_cases hx : x = 0
      · rw [dite_eq_left hx]
      · rw [dite_eq_right hx, hvan _ ⟨Units.mk0 x hx, rfl⟩, zero_mul]
    have hker_fd : FiniteDimensional F (LinearMap.ker (skewModEnd a P)) :=
      finiteDimensional_ker_skewModEnd a hP
    rw [htop] at hker_fd
    exact Module.Finite.equiv Submodule.topEquiv
  · obtain ⟨s, hs⟩ := hfd.fg_top
    let Θ : OreExtension σ δ →ₗ[D] (s → D) :=
      { toFun := fun P e ↦ skewModEnd a P e.val
        map_add' := fun P Q ↦ funext fun e ↦ by simp
        map_smul' := fun r P ↦ funext fun e ↦ by
          simp [smul_eq_C_mul] }
    have hnot_fin : ¬ Module.Finite D (OreExtension σ δ) := fun _ ↦
      let _ : Finite ℕ := Module.Finite.finite_basis (monomialBasis (σ := σ) (δ := δ))
      not_finite ℕ
    have hker_ne : LinearMap.ker Θ ≠ ⊥ := fun hbot ↦
      hnot_fin (Module.Finite.of_injective Θ (LinearMap.ker_eq_bot.mp hbot))
    obtain ⟨P, hP_ker, hP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hs_le : (s : Set D) ⊆ LinearMap.ker (skewModEnd a P) := fun x hx ↦
      LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hP_ker) ⟨x, hx⟩)
    have hkerP_top : LinearMap.ker (skewModEnd a P) = ⊤ :=
      top_unique (hs ▸ Submodule.span_le.mpr hs_le)
    refine ⟨P, hP_ne, fun c ⟨u, hu⟩ ↦ ?_⟩
    have hu0 : skewModEnd a P (u : D) = 0 :=
      LinearMap.mem_ker.mp (hkerP_top ▸ Submodule.mem_top)
    rw [skewModEnd_apply, dite_eq_right u.ne_zero] at hu0
    have hu_eq : Units.mk0 (u : D) u.ne_zero = u := Units.ext rfl
    change skewEval (skewConj σ δ (Units.mk0 (u : D) u.ne_zero) a) P * (u : D) = 0 at hu0
    change skewConj σ δ u a = c at hu
    rw [hu_eq, hu, mul_eq_zero] at hu0
    exact hu0.resolve_right u.ne_zero

/-- On an algebraic `(σ, δ)`-conjugacy class, `skewModEnd a P` is invertible if and only if `P` has
no right root in `skewConjClass σ δ a`. -/
theorem isUnit_skewModEnd_iff_of_isAlgebraicConjClass {a : D}
    (ha : IsAlgebraicConjClass σ δ a) (P : OreExtension σ δ) :
    IsUnit (skewModEnd a P) ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c P ≠ 0 := by
  have _ : FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ D :=
    (isAlgebraicConjClass_iff_finiteDimensional a).mp ha
  rw [← ker_skewModEnd_eq_bot_iff, LinearMap.isUnit_iff_ker_eq_bot]

/-- On an algebraic `(σ, δ)`-conjugacy class, if a factor `Q` in `P = Q₁ * Q * Q₂` has a right root
in `skewConjClass σ δ a`, then `P` also has a right root in `skewConjClass σ δ a`. -/
theorem exists_root_in_skewConjClass_of_factor {a : D} (ha : IsAlgebraicConjClass σ δ a)
    {P Q₁ Q Q₂ : OreExtension σ δ} (hfac : P = Q₁ * Q * Q₂)
    (hQ : ∃ c ∈ skewConjClass σ δ a, skewEval c Q = 0) :
    ∃ c ∈ skewConjClass σ δ a, skewEval c P = 0 := by
  have _ : FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ D :=
    (isAlgebraicConjClass_iff_finiteDimensional a).mp ha
  by_contra hno
  push Not at hno
  have huP : IsUnit (skewModEnd a P) :=
    (isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha P).mpr hno
  have hbijP : Function.Bijective (skewModEnd a P) := (Module.End.isUnit_iff _).mp huP
  have hinj₂ : Function.Injective (skewModEnd a Q₂) := fun x y hxy ↦ hbijP.1 <| by
    rw [hfac, map_mul, map_mul]
    exact congrArg (skewModEnd a Q₁) (congrArg (skewModEnd a Q) hxy)
  have hsurj₂ : Function.Surjective (skewModEnd a Q₂) :=
    LinearMap.injective_iff_surjective.mp hinj₂
  have hbotQ : LinearMap.ker (skewModEnd a Q) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    obtain ⟨z, rfl⟩ := hsurj₂ x
    have hz0 : skewModEnd a P z = 0 := by
      rw [hfac, map_mul, map_mul]
      change skewModEnd a Q₁ (skewModEnd a Q (skewModEnd a Q₂ z)) = 0
      rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [hbijP.1 (hz0.trans (map_zero _).symm), map_zero]
  obtain ⟨c, hc_mem, hc0⟩ := hQ
  exact (ker_skewModEnd_eq_bot_iff a Q).mp hbotQ c hc_mem hc0

/-- An Ore polynomial `f` is *Wedderburn* if `f` is monic and its principal left ideal equals the
intersection of `Ideal.span {X - C d}` over all right roots `d : D` of `f`. -/
def IsWedderburn (f : OreExtension σ δ) : Prop :=
  f.Monic ∧ Ideal.span ({f} : Set (OreExtension σ δ)) =
    ⨅ (d : D) (_ : skewEval d f = 0), Ideal.span {X - C d}

/-- Defining formula for `IsWedderburn`. -/
theorem isWedderburn_def {f : OreExtension σ δ} :
    IsWedderburn f ↔
      f.Monic ∧ Ideal.span ({f} : Set (OreExtension σ δ)) =
        ⨅ (d : D) (_ : skewEval d f = 0), Ideal.span {X - C d} :=
  Iff.rfl

/-- The multiplicative identity `1` is a Wedderburn polynomial. -/
theorem isWedderburn_one : IsWedderburn (1 : OreExtension σ δ) := by
  refine ⟨monic_one, ?_⟩
  rw [Ideal.span_singleton_one]
  refine (eq_top_iff.mpr (le_iInf₂ fun d hd ↦ ?_)).symm
  exfalso
  rw [skewEval_one] at hd
  exact one_ne_zero hd

/-- Every linear polynomial `X - C b` is a Wedderburn polynomial. -/
theorem isWedderburn_X_sub_C (b : D) : IsWedderburn (X (σ := σ) (δ := δ) - C b) := by
  refine ⟨monic_X_sub_C b, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun d hd ↦
      (Ideal.span_singleton_le_iff_mem _).mpr ((skewEval_eq_zero_iff_mem_span d _).mp hd)
  · exact iInf₂_le b (by simp)

private lemma exists_ne_skewEval_X_sub_C_mul_eq_zero_iff (c b : D) :
    (∃ d : D, d ≠ b ∧ skewEval d ((X (σ := σ) (δ := δ) - C c) * (X - C b)) = 0) ↔
      ∃ x : D, σ x * c + δ x - b * x = 1 := by
  have key : ∀ u : Dˣ,
      σ u * (σ (↑u⁻¹ : D) * c + δ (↑u⁻¹ : D) - b * (↑u⁻¹ : D)) * (u : D) =
        c * (u : D) - δ u - σ u * b := fun u ↦ by
    have hδ1 : σ u * δ (↑u⁻¹ : D) + δ u * (↑u⁻¹ : D) = 0 := by
      rw [← δ.leibniz, Units.mul_inv, δ.map_one]
    have hδ2 : σ u * δ (↑u⁻¹ : D) * (u : D) = -δ u := by
      rw [eq_neg_of_add_eq_zero_left hδ1, neg_mul, mul_assoc, Units.inv_mul, mul_one]
    calc
      σ u * (σ (↑u⁻¹ : D) * c + δ (↑u⁻¹ : D) - b * (↑u⁻¹ : D)) * (u : D)
        = (σ u * σ (↑u⁻¹ : D) * c + σ u * δ (↑u⁻¹ : D) - σ u * b * (↑u⁻¹ : D)) * (u : D) := by
          rw [mul_sub, mul_add, mul_assoc (σ u), mul_assoc (σ u) b]
      _ = c * (u : D) + σ u * δ (↑u⁻¹ : D) * (u : D) - σ u * b := by
          rw [← map_mul σ, Units.mul_inv, map_one, one_mul, sub_mul, add_mul,
            mul_assoc (σ u * b), Units.inv_mul, mul_one]
      _ = c * (u : D) - δ u - σ u * b := by
          rw [hδ2]
          abel
  refine ⟨fun ⟨d, hdb, hdf⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hsub : skewEval (σ := σ) (δ := δ) d (X - C b) ≠ 0 := by
      simpa [sub_eq_zero] using hdb
    let u : Dˣ := Units.mk0 (d - b) (sub_ne_zero.mpr hdb)
    have hu_eq : Units.mk0 (skewEval (σ := σ) (δ := δ) d (X - C b)) hsub = u :=
      Units.ext (by simp [u])
    rw [skewEval_mul, dite_eq_right hsub, hu_eq, map_sub, skewEval_X, skewEval_C,
      mul_eq_zero, sub_eq_zero] at hdf
    have hconj := (skewConj_eq_iff u d c).mp (hdf.resolve_right hsub)
    have hd_eq : d = b + (u : D) := by simp [u]
    rw [hd_eq, mul_add] at hconj
    have h1 : c * (u : D) - δ u - σ u * b = σ u * (u : D) := by
      rw [← hconj]
      abel
    have h2 : σ u * (σ (↑u⁻¹ : D) * c + δ (↑u⁻¹ : D) - b * (↑u⁻¹ : D)) * (u : D) =
        σ u * 1 * (u : D) := by
      rw [key u, h1, mul_one]
    have hσu_ne : σ u ≠ 0 := fun h0 ↦
      u.ne_zero (σ.toRingHom.injective (h0.trans (map_zero σ).symm))
    exact ⟨(↑u⁻¹ : D), mul_left_cancel₀ hσu_ne (mul_right_cancel₀ u.ne_zero h2)⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, zero_mul, zero_add, map_zero δ, mul_zero, sub_zero] at hx
      exact one_ne_zero hx.symm
    let vx : Dˣ := Units.mk0 x hx_ne
    let u : Dˣ := vx⁻¹
    have hu_inv : (↑u⁻¹ : D) = x := by simp [u, vx]
    have h1 := key u
    rw [hu_inv, hx, mul_one] at h1
    have hconj : σ u * (b + (u : D)) + δ u = c * (u : D) := by
      rw [mul_add, h1]
      abel
    let d : D := b + (u : D)
    have hdb : d ≠ b := fun h0 ↦ u.ne_zero (by simp [d] at h0)
    have hsub : skewEval (σ := σ) (δ := δ) d (X - C b) ≠ 0 := by
      simpa [sub_eq_zero] using hdb
    have hu_eq : Units.mk0 (skewEval (σ := σ) (δ := δ) d (X - C b)) hsub = u :=
      Units.ext (by simp [d])
    refine ⟨d, hdb, ?_⟩
    rw [skewEval_mul, dite_eq_right hsub, hu_eq, map_sub, skewEval_X, skewEval_C,
      (skewConj_eq_iff u d c).mpr hconj, sub_self, zero_mul]

/-- **Quadratic Metro-Equation Criterion**: `(X - C c) * (X - C b)` is a Wedderburn polynomial if
and only if there exists `x : D` satisfying `σ x * c + δ x - b * x = 1`. -/
theorem isWedderburn_X_sub_C_mul_X_sub_C_iff (c b : D) :
    IsWedderburn ((X (σ := σ) (δ := δ) - C c) * (X - C b)) ↔
      ∃ x : D, σ x * c + δ x - b * x = 1 := by
  let f : OreExtension σ δ := (X - C c) * (X - C b)
  have hf_monic : f.Monic := (monic_X_sub_C c).mul (monic_X_sub_C b)
  have hf_deg : f.natDegree = 2 := by
    rw [(monic_X_sub_C b).natDegree_mul (monic_X_sub_C c).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hfb : skewEval b f = 0 := by
    change skewEval b ((X - C c) * (X - C b)) = 0
    rw [skewEval_mul, dite_eq_left (by simp)]
  let J : Ideal (OreExtension σ δ) := ⨅ (d : D) (_ : skewEval d f = 0), Ideal.span {X - C d}
  have hfJ : Ideal.span ({f} : Set _) ≤ J :=
    le_iInf₂ fun d hd ↦ (Ideal.span_singleton_le_iff_mem _).mpr
      ((skewEval_eq_zero_iff_mem_span d f).mp hd)
  have hJb : J ≤ Ideal.span {X - C b} := iInf₂_le b hfb
  rw [← exists_ne_skewEval_X_sub_C_mul_eq_zero_iff (σ := σ) (δ := δ) c b, isWedderburn_def]
  refine ⟨fun ⟨_, hJ⟩ ↦ ?_, fun ⟨d, hdb, hdf⟩ ↦ ⟨hf_monic, ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hJ_eq : J = Ideal.span {X - C b} :=
      le_antisymm hJb (le_iInf₂ fun d hd ↦ by
        by_cases hdb : d = b
        · subst hdb
          exact le_rfl
        · exact absurd hd (hno d hdb))
    have hmem : X - C b ∈ Ideal.span ({f} : Set _) := by
      have hmemJ : X - C b ∈ J := by
        rw [hJ_eq]
        exact Ideal.mem_span_singleton_self _
      change Ideal.span ({f} : Set _) = J at hJ
      exact hJ ▸ hmemJ
    have hle := (rightDvd_iff_mem_span.mpr hmem).natDegree_le (monic_X_sub_C b).ne_zero
    rw [natDegree_X_sub_C, hf_deg] at hle
    omega
  · have hJ_ne : J ≠ ⊥ := fun hbot ↦
      hf_monic.ne_zero ((Submodule.mem_bot _).mp (hbot ▸ hfJ (Ideal.mem_span_singleton_self f)))
    obtain ⟨g, hg_monic, hgJ⟩ := exists_monic_span_singleton_of_ne_bot hJ_ne
    have hgf : RightDvd g f :=
      rightDvd_iff_mem_span.mpr (hgJ ▸ hfJ (Ideal.mem_span_singleton_self f))
    have hbg : RightDvd (X - C b) g :=
      rightDvd_iff_mem_span.mpr (hJb (hgJ ▸ Ideal.mem_span_singleton_self g))
    have hdeg1 := hbg.natDegree_le hg_monic.ne_zero
    have hdeg2 := hgf.natDegree_le hf_monic.ne_zero
    rw [natDegree_X_sub_C] at hdeg1
    rw [hf_deg] at hdeg2
    have hg_deg2 : g.natDegree = 2 := by
      by_contra hne2
      have hg_deg1 : g.natDegree = 1 := by omega
      have hgeq : g = X - C b := eq_of_monic_span_singleton_eq hg_monic (monic_X_sub_C b) <| by
        rcases hbg with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hg_monic.ne_zero)
        have hq_deg : q.natDegree = 0 := by
          have := (monic_X_sub_C b).natDegree_mul hq_ne
          rw [← hq, hg_deg1, natDegree_X_sub_C] at this
          omega
        have hqC := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
        have hq0 : coeff q 0 = 1 := by
          have := (monic_X_sub_C b).leadingCoeff_mul q
          rw [← hq, monic_iff.mp hg_monic, hqC, leadingCoeff_C] at this
          exact this.symm
        rw [hq, hqC, hq0, C_one, one_mul]
      have hmem_d : (X (σ := σ) (δ := δ) - C b) ∈ Ideal.span ({X - C d} : Set _) := by
        rw [← hgeq]
        refine (iInf₂_le d hdf : J ≤ Ideal.span {X - C d}) ?_
        change g ∈ J
        rw [hgJ]
        exact Ideal.mem_span_singleton_self g
      have hd0 := (skewEval_eq_zero_iff_mem_span d (X - C b)).mpr hmem_d
      exact hdb (sub_eq_zero.mp (by simpa using hd0))
    have hfg_eq : f = g := by
      rcases hgf with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hf_monic.ne_zero)
      have hq_deg : q.natDegree = 0 := by
        have := hg_monic.natDegree_mul hq_ne
        rw [← hq, hf_deg, hg_deg2] at this
        omega
      have hqC := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
      have hq0 : coeff q 0 = 1 := by
        have := hg_monic.leadingCoeff_mul q
        rw [← hq, monic_iff.mp hf_monic, hqC, leadingCoeff_C] at this
        exact this.symm
      rw [hq, hqC, hq0, C_one, one_mul]
    change Ideal.span ({f} : Set _) = J
    rw [hfg_eq, hgJ]

/-- On an algebraic `(σ, δ)`-conjugacy class `skewConjClass σ δ a`, if `c ∈ skewConjClass σ δ a` and
`b ∉ skewConjClass σ δ a`, then `(X - C c) * (X - C b)` is automatically a Wedderburn polynomial. -/
theorem isWedderburn_X_sub_C_mul_X_sub_C_of_isAlgebraicConjClass {a b c : D}
    (ha : IsAlgebraicConjClass σ δ a) (hb : b ∉ skewConjClass σ δ a)
    (hc : c ∈ skewConjClass σ δ a) :
    IsWedderburn ((X (σ := σ) (δ := δ) - C c) * (X - C b)) := by
  have hcls : skewConjClass σ δ a = skewConjClass σ δ c := skewConjClass_eq_iff.mpr hc
  have hc_alg : IsAlgebraicConjClass σ δ c := by
    obtain ⟨P, hP, hvan⟩ := ha
    exact ⟨P, hP, hcls ▸ hvan⟩
  have hno_root : ∀ d ∈ skewConjClass σ δ c, skewEval (σ := σ) (δ := δ) d (X - C b) ≠ 0 := by
    intro d hd h0
    have hdb : d = b := sub_eq_zero.mp (by simpa using h0)
    exact hb (hcls.symm ▸ hdb ▸ hd)
  have hu : IsUnit (skewModEnd c (X - C b)) :=
    (isUnit_skewModEnd_iff_of_isAlgebraicConjClass hc_alg (X - C b)).mpr hno_root
  obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp hu).2 1
  rw [isWedderburn_X_sub_C_mul_X_sub_C_iff]
  refine ⟨x, ?_⟩
  simpa [map_sub] using hx

/-- An Ore polynomial `P` is *semi-invariant* if `P * C x ∈ C(D) * P` for every `x : D`. -/
def IsSemiInvariant (P : OreExtension σ δ) : Prop :=
  ∀ x : D, ∃ y : D, P * C x = C y * P

/-- Defining formula for `IsSemiInvariant`. -/
theorem isSemiInvariant_def {P : OreExtension σ δ} :
    IsSemiInvariant P ↔ ∀ x : D, ∃ y : D, P * C x = C y * P :=
  Iff.rfl

/-- Every monic semi-invariant Ore polynomial `P` of degree `n = P.natDegree` satisfies the exact
commutation law `P * C x = C (σ^[n] x) * P` for all `x : D`. -/
theorem mul_C_eq_C_iterate_mul_of_monic_isSemiInvariant {P : OreExtension σ δ}
    (hP : P.Monic) (hsemi : IsSemiInvariant P) (x : D) :
    P * C x = C ((σ : D → D)^[P.natDegree] x) * P := by
  obtain ⟨y, hy⟩ := hsemi x
  have hcoeff := congrArg (fun q ↦ coeff q (P.natDegree + 0)) hy
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_C x).le, add_zero,
    ← leadingCoeff_def, monic_iff.mp hP, one_mul, coeff_C, ite_eq_left rfl,
    coeff_C_mul, ← leadingCoeff_def, monic_iff.mp hP, mul_one] at hcoeff
  rwa [hcoeff]

/-- Twisted evaluation equivariance for a monic semi-invariant Ore polynomial `P`:
`skewEval (skewConj σ δ u a) P * u = σ^[P.natDegree] u * skewEval a P`. -/
theorem skewEval_skewConj_mul_of_monic_isSemiInvariant {P : OreExtension σ δ}
    (hP : P.Monic) (hsemi : IsSemiInvariant P) (u : Dˣ) (a : D) :
    skewEval (skewConj σ δ u a) P * (u : D) =
      (σ : D → D)^[P.natDegree] (u : D) * skewEval a P := by
  have h := congrArg (skewEval a)
    (mul_C_eq_C_iterate_mul_of_monic_isSemiInvariant hP hsemi (u : D))
  have hCu : skewEval (σ := σ) (δ := δ) a (C (u : D)) ≠ 0 := by simp
  have hu_eq : Units.mk0 (skewEval (σ := σ) (δ := δ) a (C (u : D))) hCu = u :=
    Units.ext (skewEval_C a (u : D))
  rw [skewEval_mul, dite_eq_right hCu, hu_eq, skewEval_C, skewEval_C_mul] at h
  exact h

end AlgebraicAndWedderburn

/-! ### 6. Concrete positive and negative witnesses -/

/-- Concrete benchmark witnesses in `ℚ[X; id, 0]`: every conjugacy class is algebraic,
`(X - C 0) * (X - C 1)` is a Wedderburn polynomial, and `X ^ 2` is not a Wedderburn polynomial. -/
theorem wedderburn_and_algebraic_witnesses_rat :
    (∀ a : ℚ, IsAlgebraicConjClass (AlgHom.id ℚ ℚ) 0 a) ∧
      IsWedderburn ((X (σ := AlgHom.id ℚ ℚ) (δ := 0) - C 0) * (X - C 1)) ∧
      ¬ IsWedderburn (X (σ := AlgHom.id ℚ ℚ) (δ := 0) ^ 2) := by
  refine ⟨fun a ↦ ⟨X - C a, (monic_X_sub_C a).ne_zero, ?_⟩, ?_, ?_⟩
  · rintro c ⟨u, hu⟩
    change skewConj (AlgHom.id ℚ ℚ) 0 u a = c at hu
    rw [← hu, skewConj_id_zero, mul_comm (u : ℚ) a, mul_assoc, Units.mul_inv, mul_one]
    simp
  · rw [isWedderburn_X_sub_C_mul_X_sub_C_iff]
    exact ⟨-1, by norm_num⟩
  · have hX2 : (X (σ := AlgHom.id ℚ ℚ) (δ := 0) ^ 2) = (X - C 0) * (X - C 0) := by
      simp [sq]
    rw [hX2, isWedderburn_X_sub_C_mul_X_sub_C_iff]
    rintro ⟨x, hx⟩
    simp at hx

/-- Noncommutative witnesses in `OreExtension ratFuncSqTwist 0` over
`FractionRing (Polynomial ℚ)`: `X` is monic and semi-invariant, whereas `X + 1` is monic and not
semi-invariant. -/
theorem semiInvariant_witnesses_ratFuncSqTwist :
    IsSemiInvariant (X : OreExtension ratFuncSqTwist 0) ∧
      ¬ IsSemiInvariant (X + 1 : OreExtension ratFuncSqTwist 0) := by
  refine ⟨fun x ↦ ⟨ratFuncSqTwist x, X_mul_C_zero x⟩, fun h ↦ ?_⟩
  let t : FractionRing (Polynomial ℚ) :=
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X
  obtain ⟨y, hy⟩ := h t
  have h1 := congrArg (fun p ↦ coeff p 1) hy
  have h0 := congrArg (fun p ↦ coeff p 0) hy
  rw [add_mul, one_mul, X_mul_C_zero, coeff_add, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one,
    coeff_C, ite_eq_right one_ne_zero, add_zero, mul_add, mul_one, coeff_add, coeff_C_mul,
    coeff_X, ite_eq_left rfl, mul_one, coeff_C, ite_eq_right one_ne_zero, add_zero] at h1
  rw [add_mul, one_mul, X_mul_C_zero, coeff_add, coeff_C_mul, coeff_X, ite_eq_right zero_ne_one,
    mul_zero, zero_add, coeff_C, ite_eq_left rfl, mul_add, mul_one, coeff_add, coeff_C_mul,
    coeff_X, ite_eq_right zero_ne_one, mul_zero, zero_add, coeff_C, ite_eq_left rfl] at h0
  have ht_eq : ratFuncSqTwist t = t := h1.trans h0.symm
  rw [ratFuncSqTwist_algebraMap] at ht_eq
  change algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (Polynomial.X.comp (Polynomial.X ^ 2)) =
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X at ht_eq
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ 2 = Polynomial.X := by
    simpa [Polynomial.X_comp] using
      IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) ht_eq
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp at hdeg

end SkewConj

end TauCeti.OreExtension
