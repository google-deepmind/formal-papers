module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.RingTheory.Norm.Quadratic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Quadratic Field Involutions, Relative Trace and Norm Fibers, and Additive Characters

This module develops the theory of quadratic field involutions, their relative trace and norm maps
into the canonical fixed subfield `σ.eqLocusField (RingHom.id E)`, exact trace and norm fiber
cardinalities over finite fields via `PaperLib.FieldTheory.Finite.SubfieldLattice`, and
canonical finite-field additive characters with punctured and orthogonality character-sum
identities:

1. **Quadratic field involutions (`FiniteField.IsQuadraticInvolution`) and fixed subfield**:
   over any field `E`, an involutive ring endomorphism `σ : E →+* E` with `σ ≠ RingHom.id E` has
   a canonical fixed subfield `K := σ.eqLocusField (RingHom.id E)` over which `[E : K] = 2`
   (`RingHom.finrank_eqLocusField_eq_two`), making `E / K` a quadratic Galois extension with
   `σ` as its unique nontrivial `K`-automorphism. For finite `E`,
   `FiniteField.IsQuadraticInvolution` packages `Function.Involutive σ` and `σ ≠ RingHom.id E`
   without any redundant cardinality field, yielding `|E| = |K|²`, the Frobenius identity
   `σ x = x ^ |K|`, and the canonical Frobenius involution `iterateFrobenius E p n` whenever
   `|E| = p ^ (2 n)` (`isQuadraticInvolution_iterateFrobenius`), together with concrete witnesses
   on `GaloisField 2 2` and `ZMod 2`.
2. **Relative trace and norm into `σ.eqLocusField (RingHom.id E)` (`RingHom.relTrace`,
   `RingHom.relNorm`)**:
   for any field `E` and involutive `σ : E →+* E`, `RingHom.relTrace σ hσ : E →+ K` sends
   `x ↦ x + σ x` and `RingHom.relNorm σ hσ : E →*₀ K` sends `x ↦ x * σ x`. When `σ ≠ RingHom.id E`,
   these coincide identically with `Algebra.trace K E` and `Algebra.norm K`
   (`RingHom.relTrace_eq_algebraTrace`, `RingHom.relNorm_eq_algebraNorm`).
3. **Trace and norm surjectivity, exact fiber counts, and non-fixed norm-one elements**:
   transporting `FiniteField.trace_surjective`, `FiniteField.natCard_trace_fiber`,
   `FiniteField.natCard_norm_fiber_of_ne_zero`, and
   `FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one` from
   `PaperLib.FieldTheory.Finite.SubfieldLattice` along `relTrace_eq_algebraTrace` and
   `relNorm_eq_algebraNorm` yields surjectivity of `relTrace` and `relNorm`, trace fibers of
   cardinality `q = |K|`, norm fibers of cardinality `q + 1` on `K \ {0}` and `1` at `0`,
   Hilbert's Theorem 90 for `relNorm`, and the existence of a non-fixed element of relative norm `1`
   (`FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self`).
4. **Canonical complex additive character and punctured/orthogonality sums**:
   for any finite field `F` of prime characteristic `p = ringChar F`,
   `AddChar.FiniteField.stdAddChar` composes `ZMod.stdAddChar` with `Algebra.trace (ZMod p) F` to
   produce an explicit primitive complex additive character (`e^{2πi · Tr_{F/𝔽_p}(x) / p}`),
   alongside the general punctured character sum `AddChar.sum_erase_zero_of_ne_one`
   (`∑ a ≠ 0, ψ a = -1` over any finite additive group), pairwise character orthogonality
   (`AddChar.sum_mul_inv_eq_ite`), and subgroup character orthogonality
   (`AddChar.sum_addSubgroup_eq_ite`).

## Main declarations

* `RingHom.exists_notMem_eqLocusField`, `RingHom.finrank_eqLocusField_eq_two`: existence of a
  non-fixed element and degree-two theorem `[E : σ.eqLocusField (RingHom.id E)] = 2` for any
  involutive non-identity field endomorphism.
* `RingHom.relTrace`, `RingHom.relNorm`, `RingHom.relTrace_eq_algebraTrace`,
  `RingHom.relNorm_eq_algebraNorm`: relative trace `x ↦ x + σ x` and norm `x ↦ x * σ x` into
  `σ.eqLocusField (RingHom.id E)` and exact identification with `Algebra.trace` and `Algebra.norm`.
* `FiniteField.IsQuadraticInvolution`, `FiniteField.isQuadraticInvolution_iff`,
  `FiniteField.not_isQuadraticInvolution_id`, `FiniteField.isQuadraticInvolution_iterateFrobenius`,
  `FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq`,
  `FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField`: quadratic finite-field
  involutions, Frobenius characterization, and concrete witnesses on `GaloisField 2 2` and `ZMod 2`.
* `FiniteField.IsQuadraticInvolution.relTrace_surjective`,
  `FiniteField.IsQuadraticInvolution.natCard_relTrace_fiber`,
  `FiniteField.IsQuadraticInvolution.relNorm_surjective`,
  `FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero`,
  `FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_zero`,
  `FiniteField.IsQuadraticInvolution.relNorm_eq_one_iff`,
  `FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self`: surjectivity, exact
  fiber cardinalities, multiplicative Hilbert 90, and non-fixed norm-one witness.
* `AddChar.FiniteField.stdAddChar`, `AddChar.FiniteField.isPrimitive_stdAddChar`,
  `AddChar.FiniteField.stdAddChar_ne_one`, `AddChar.sum_erase_zero_of_ne_one`,
  `AddChar.sum_mul_inv_eq_ite`, `AddChar.sum_addSubgroup_eq_ite`: canonical complex trace additive
  character, punctured character sum, and character/subgroup orthogonality identities.
-/

@[expose] public section

/-! ### 1. Fixed Subfield, Degree-Two Theorem, and Relative Trace/Norm for Involutions -/

namespace RingHom

section FieldInvolution

variable {E : Type*} [Field E]

/-- A non-identity ring endomorphism of a field moves at least one element, which therefore lies
outside its fixed subfield `σ.eqLocusField (RingHom.id E)`. -/
theorem exists_notMem_eqLocusField {σ : E →+* E} (hne : σ ≠ RingHom.id E) :
    ∃ θ : E, θ ∉ σ.eqLocusField (RingHom.id E) := by
  by_contra hall
  push Not at hall
  exact hne (RingHom.ext fun x ↦ by simpa [RingHom.mem_eqLocusField] using hall x)

/-- Build the `K`-algebra automorphism of `E` induced by an involutive ring endomorphism
`σ : E →+* E`, where `K := σ.eqLocusField (RingHom.id E)`. -/
def eqLocusFieldAlgEquiv (σ : E →+* E) (hσ : Function.Involutive σ) :
    E ≃ₐ[σ.eqLocusField (RingHom.id E)] E where
  toFun := σ
  invFun := σ
  left_inv := hσ
  right_inv := hσ
  map_mul' := σ.map_mul
  map_add' := σ.map_add
  map_smul' k x := by
    change σ ((k : E) * x) = (k : E) * σ x
    rw [map_mul, k.property]
    rfl

/-- Evaluative characterization of `RingHom.eqLocusFieldAlgEquiv`. -/
@[simp, grind =]
theorem eqLocusFieldAlgEquiv_apply (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    σ.eqLocusFieldAlgEquiv hσ x = σ x := rfl

/-- The symmetric inverse of `RingHom.eqLocusFieldAlgEquiv` is itself. -/
@[simp]
theorem eqLocusFieldAlgEquiv_symm (σ : E →+* E) (hσ : Function.Involutive σ) :
    (σ.eqLocusFieldAlgEquiv hσ).symm = σ.eqLocusFieldAlgEquiv hσ := rfl

/-- `RingHom.eqLocusFieldAlgEquiv σ hσ` is nontrivial if and only if `σ ≠ RingHom.id E`. -/
@[simp]
theorem eqLocusFieldAlgEquiv_ne_one_iff (σ : E →+* E) (hσ : Function.Involutive σ) :
    σ.eqLocusFieldAlgEquiv hσ ≠ 1 ↔ σ ≠ RingHom.id E := by
  constructor
  · intro h heq
    apply h
    ext x
    simp [heq]
  · intro h heq
    apply h
    ext x
    simpa using DFunLike.congr_fun heq x

/-- Every involutive non-identity endomorphism `σ : E →+* E` of an arbitrary field `E` has fixed
subfield `K := σ.eqLocusField (RingHom.id E)` of index `2`, i.e. `[E : K] = 2`. -/
theorem finrank_eqLocusField_eq_two {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) :
    Module.finrank (σ.eqLocusField (RingHom.id E)) E = 2 := by
  let K := σ.eqLocusField (RingHom.id E)
  obtain ⟨θ, hθ⟩ := exists_notMem_eqLocusField hne
  have hθ_ne : θ - σ θ ≠ 0 := sub_ne_zero.mpr fun heq ↦
    hθ (RingHom.mem_eqLocusField.mpr heq.symm)
  let v : Fin 2 → E := ![1, θ]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h01 : (c 0 : E) + (c 1 : E) * θ = 0 := by
      simpa [v, Subfield.smul_def] using hc
    have hσ01 : (c 0 : E) + (c 1 : E) * σ θ = 0 := by
      have hmap := congrArg σ h01
      rw [map_add, map_mul, map_zero, (c 0).property, (c 1).property] at hmap
      exact hmap
    have hdiff : (c 1 : E) * (θ - σ θ) = 0 := by linear_combination h01 - hσ01
    have hc1 : c 1 = 0 := Subtype.ext ((mul_eq_zero.mp hdiff).resolve_right hθ_ne)
    have hc0 : c 0 = 0 := Subtype.ext (by simpa [hc1] using h01)
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    let d : E := (x - σ x) * (θ - σ θ)⁻¹
    have hd_mem : d ∈ K := by
      rw [RingHom.mem_eqLocusField]
      simp only [d, map_mul, map_sub, map_inv₀, hσ x, hσ θ, RingHom.id_apply]
      rw [← neg_sub x (σ x), ← neg_sub θ (σ θ), inv_neg, mul_neg, neg_mul, neg_neg]
    let b : E := x - d * θ
    have hb_mem : b ∈ K := by
      rw [RingHom.mem_eqLocusField]
      have hd_eq : d * (θ - σ θ) = x - σ x := inv_mul_cancel_right₀ hθ_ne (x - σ x)
      simp only [b, map_sub, map_mul, RingHom.mem_eqLocusField.mp hd_mem, RingHom.id_apply]
      linear_combination hd_eq
    have hx_eq : x = (⟨b, hb_mem⟩ : K) • v 0 + (⟨d, hd_mem⟩ : K) • v 1 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Subfield.smul_def, b]
      ring
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B : Module.Basis (Fin 2) K E := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- An involutive non-identity endomorphism `σ : E →+* E` makes `E` a quadratic field extension of
its fixed subfield `σ.eqLocusField (RingHom.id E)`. -/
theorem isQuadraticExtension_eqLocusField {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) :
    Algebra.IsQuadraticExtension (σ.eqLocusField (RingHom.id E)) E :=
  { toFree := Module.Free.of_divisionRing _ _
    finrank_eq_two' := finrank_eqLocusField_eq_two hσ hne }

/-- The relative trace `x ↦ x + σ x` of an involutive field endomorphism `σ : E →+* E`, valued in
the canonical fixed subfield `σ.eqLocusField (RingHom.id E)`. -/
def relTrace (σ : E →+* E) (hσ : Function.Involutive σ) :
    E →+ σ.eqLocusField (RingHom.id E) where
  toFun x := ⟨x + σ x, by
    rw [RingHom.mem_eqLocusField, map_add, hσ x, RingHom.id_apply, add_comm]⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [map_add]; ring

/-- Definitional formula for `RingHom.relTrace`. -/
theorem relTrace_def (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    (σ.relTrace hσ x : E) = x + σ x := rfl

/-- Coercion of `RingHom.relTrace σ hσ x` to `E` is `x + σ x`. -/
@[simp, grind =]
theorem coe_relTrace_apply (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    (σ.relTrace hσ x : E) = x + σ x := rfl

/-- `RingHom.relTrace` is invariant under `σ`. -/
@[simp]
theorem relTrace_map (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    σ.relTrace hσ (σ x) = σ.relTrace hσ x := by
  ext
  simp [hσ x, add_comm]

/-- `RingHom.relTrace` is linear with respect to scalar multiplication by the fixed subfield. -/
theorem relTrace_smul (σ : E →+* E) (hσ : Function.Involutive σ)
    (c : σ.eqLocusField (RingHom.id E)) (x : E) :
    σ.relTrace hσ (c • x) = c * σ.relTrace hσ x := by
  ext
  have hc : σ (c : E) = (c : E) := c.property
  rw [coe_relTrace_apply, Subfield.coe_mul, coe_relTrace_apply, Subfield.smul_def, smul_eq_mul,
    map_mul, hc]
  ring

/-- The relative norm `x ↦ x * σ x` of an involutive field endomorphism `σ : E →+* E`, valued in
the canonical fixed subfield `σ.eqLocusField (RingHom.id E)`. -/
def relNorm (σ : E →+* E) (hσ : Function.Involutive σ) :
    E →*₀ σ.eqLocusField (RingHom.id E) where
  toFun x := ⟨x * σ x, by
    rw [RingHom.mem_eqLocusField, map_mul, hσ x, RingHom.id_apply, mul_comm]⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [map_mul]; ring

/-- Definitional formula for `RingHom.relNorm`. -/
theorem relNorm_def (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    (σ.relNorm hσ x : E) = x * σ x := rfl

/-- Coercion of `RingHom.relNorm σ hσ x` to `E` is `x * σ x`. -/
@[simp, grind =]
theorem coe_relNorm_apply (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    (σ.relNorm hσ x : E) = x * σ x := rfl

/-- `RingHom.relNorm` is invariant under `σ`. -/
@[simp]
theorem relNorm_map (σ : E →+* E) (hσ : Function.Involutive σ) (x : E) :
    σ.relNorm hσ (σ x) = σ.relNorm hσ x := by
  ext
  simp [hσ x, mul_comm]

/-- `RingHom.relNorm` vanishes if and only if its argument is zero. -/
theorem relNorm_eq_zero_iff (σ : E →+* E) (hσ : Function.Involutive σ) {x : E} :
    σ.relNorm hσ x = 0 ↔ x = 0 := by
  rw [← Subtype.coe_inj, coe_relNorm_apply, ZeroMemClass.coe_zero, mul_eq_zero,
    map_eq_zero_iff σ σ.injective, or_self]

/-- On the fixed subfield `K := σ.eqLocusField (RingHom.id E)`, `relTrace` coincides with the field
trace `Algebra.trace K E`. -/
theorem relTrace_eq_algebraTrace {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) (x : E) :
    σ.relTrace hσ x = Algebra.trace (σ.eqLocusField (RingHom.id E)) E x := by
  let _ : Algebra.IsQuadraticExtension (σ.eqLocusField (RingHom.id E)) E :=
    isQuadraticExtension_eqLocusField hσ hne
  have hne' : σ.eqLocusFieldAlgEquiv hσ ≠ 1 := (eqLocusFieldAlgEquiv_ne_one_iff σ hσ).mpr hne
  ext
  have h := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add
    (σ.eqLocusField (RingHom.id E)) E hne' x
  exact h.symm

/-- On the fixed subfield `K := σ.eqLocusField (RingHom.id E)`, `relNorm` coincides with the field
norm `Algebra.norm K`. -/
theorem relNorm_eq_algebraNorm {σ : E →+* E} (hσ : Function.Involutive σ)
    (hne : σ ≠ RingHom.id E) (x : E) :
    σ.relNorm hσ x = Algebra.norm (σ.eqLocusField (RingHom.id E)) x := by
  let _ : Algebra.IsQuadraticExtension (σ.eqLocusField (RingHom.id E)) E :=
    isQuadraticExtension_eqLocusField hσ hne
  have hne' : σ.eqLocusFieldAlgEquiv hσ ≠ 1 := (eqLocusFieldAlgEquiv_ne_one_iff σ hσ).mpr hne
  ext
  have h := Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul
    (σ.eqLocusField (RingHom.id E)) E hne' x
  exact h.symm

end FieldInvolution

end RingHom

/-! ### 2. Quadratic Finite-Field Involutions and Exact Trace/Norm Fibers -/

namespace FiniteField

/-- A ring endomorphism `σ : E →+* E` of a finite field `E` is a *quadratic involution* if it is
involutive (`σ ∘ σ = id`) and distinct from the identity. Its fixed subfield
`K := σ.eqLocusField (RingHom.id E)` satisfies `[E : K] = 2`, `|E| = |K|²`, and `σ x = x ^ |K|`. -/
class IsQuadraticInvolution {E : Type*} [Field E] [Finite E] (σ : E →+* E) : Prop where
  /-- Applying `σ` twice recovers the identity. -/
  involutive : Function.Involutive σ
  /-- `σ` is not the identity endomorphism. -/
  ne_id : σ ≠ RingHom.id E

/-- Explicit equivalence characterizing `FiniteField.IsQuadraticInvolution`. -/
theorem isQuadraticInvolution_iff {E : Type*} [Field E] [Finite E] {σ : E →+* E} :
    IsQuadraticInvolution σ ↔ Function.Involutive σ ∧ σ ≠ RingHom.id E :=
  ⟨fun h ↦ ⟨h.involutive, h.ne_id⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The identity ring homomorphism of a finite field is never a quadratic involution. -/
theorem not_isQuadraticInvolution_id (E : Type*) [Field E] [Finite E] :
    ¬ IsQuadraticInvolution (RingHom.id E) :=
  fun h ↦ h.ne_id rfl

/-- On any finite field `E` of cardinality `p ^ (n * 2)` in characteristic `p`, the `n`-th
iterated Frobenius `iterateFrobenius E p n` (`x ↦ x ^ p ^ n`) is a quadratic involution. -/
theorem isQuadraticInvolution_iterateFrobenius {E : Type*} [Field E] [Finite E] {p n : ℕ}
    [Fact p.Prime] [CharP E p] (hE : Nat.card E = p ^ (n * 2)) :
    IsQuadraticInvolution (iterateFrobenius E p n) where
  involutive := TauCeti.FiniteField.iterateFrobenius_involutive hE
  ne_id := by
    intro heq
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hn : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', zero_mul, pow_zero] at hE
      exact absurd hE (ne_of_gt (Finite.one_lt_card (α := E)))
    have hlt : p ^ n < Nat.card E := by
      rw [hE]
      exact Nat.pow_lt_pow_right hp (by omega)
    let f : Polynomial E := Polynomial.X ^ p ^ n - Polynomial.X
    have hf : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' hp)
    have hdeg : f.natDegree = p ^ n := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [Nat.one_lt_pow hn.ne' hp]
    classical
    let _ := Fintype.ofFinite E
    have hcard_le : Fintype.card E ≤ f.natDegree := by
      have hsub : (Finset.univ : Finset E) ⊆ f.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
        have hx := DFunLike.congr_fun heq x
        rw [iterateFrobenius_def, RingHom.id_apply] at hx
        simp [f, hx]
      calc Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
    rw [hdeg, ← Nat.card_eq_fintype_card] at hcard_le
    omega

namespace IsQuadraticInvolution

variable {E : Type*} [Field E] [Finite E] {σ : E →+* E} [hσ : IsQuadraticInvolution σ]

/-- The degree of `E` over the fixed subfield `σ.eqLocusField (RingHom.id E)` is `2`. -/
theorem finrank_eqLocusField_eq_two :
    Module.finrank (σ.eqLocusField (RingHom.id E)) E = 2 :=
  RingHom.finrank_eqLocusField_eq_two hσ.involutive hσ.ne_id

/-- `E` is a quadratic field extension of `σ.eqLocusField (RingHom.id E)`. -/
theorem isQuadraticExtension_eqLocusField :
    Algebra.IsQuadraticExtension (σ.eqLocusField (RingHom.id E)) E :=
  RingHom.isQuadraticExtension_eqLocusField hσ.involutive hσ.ne_id

/-- The cardinality of `E` is the square of the cardinality of the fixed subfield
`σ.eqLocusField (RingHom.id E)`. -/
theorem natCard_eq_natCard_eqLocusField_sq :
    Nat.card E = Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := σ.eqLocusField (RingHom.id E)) (V := E),
    finrank_eqLocusField_eq_two (σ := σ)]

omit hσ in
/-- The fixed subfield `σ.eqLocusField (RingHom.id E)` has at least `2` elements. -/
theorem one_lt_natCard_eqLocusField :
    1 < Nat.card (σ.eqLocusField (RingHom.id E)) :=
  Finite.one_lt_card

/-- A quadratic involution on a finite field is the `q`-power Frobenius map `x ↦ x ^ q`, where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem apply_eq_pow_natCard_eqLocusField (x : E) :
    σ x = x ^ Nat.card (σ.eqLocusField (RingHom.id E)) := by
  let K := σ.eqLocusField (RingHom.id E)
  let _ : Algebra.IsQuadraticExtension K E := isQuadraticExtension_eqLocusField (σ := σ)
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  let φ : E ≃ₐ[K] E := AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom K E)
    ((Finite.injective_iff_bijective).mp (FiniteField.frobeniusAlgHom K E).injective)
  have hφ_apply (y : E) : φ y = y ^ Nat.card K := by
    rw [AlgEquiv.ofBijective_apply, FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
  have hφ_ne_one : φ ≠ 1 := by
    intro h1
    obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hσ.ne_id
    have hθ_pow : θ ^ Nat.card K = θ := by
      have := DFunLike.congr_fun h1 θ
      simpa only [hφ_apply, AlgEquiv.one_apply] using this
    have hmem : θ ∈ IntermediateField.frobeniusPow K E 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one]
      exact hθ_pow
    rw [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
    obtain ⟨k, rfl⟩ := hmem
    exact hθ k.property
  have hσ_ne_one : σ.eqLocusFieldAlgEquiv hσ.involutive ≠ 1 :=
    (RingHom.eqLocusFieldAlgEquiv_ne_one_iff σ hσ.involutive).mpr hσ.ne_id
  have hφ_eq : φ = σ.eqLocusFieldAlgEquiv hσ.involutive :=
    (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K E hσ_ne_one φ).resolve_left hφ_ne_one
  have hx := DFunLike.congr_fun hφ_eq x
  rw [hφ_apply, RingHom.eqLocusFieldAlgEquiv_apply] at hx
  exact hx.symm

/-- Relative trace `x ↦ x + σ x` is surjective onto `σ.eqLocusField (RingHom.id E)`. -/
theorem relTrace_surjective :
    Function.Surjective (σ.relTrace hσ.involutive) := by
  intro c
  obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := σ.eqLocusField (RingHom.id E)) (L := E) c
  exact ⟨x, (RingHom.relTrace_eq_algebraTrace hσ.involutive hσ.ne_id x).trans hx⟩

/-- Every fiber `{x : E // σ.relTrace hσ.involutive x = c}` has exact cardinality
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem natCard_relTrace_fiber (c : σ.eqLocusField (RingHom.id E)) :
    Nat.card {x : E // σ.relTrace hσ.involutive x = c} =
      Nat.card (σ.eqLocusField (RingHom.id E)) := by
  have heq : {x : E // σ.relTrace hσ.involutive x = c} ≃
      {x : E // Algebra.trace (σ.eqLocusField (RingHom.id E)) E x = c} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [RingHom.relTrace_eq_algebraTrace hσ.involutive hσ.ne_id]
  rw [Nat.card_congr heq, FiniteField.natCard_trace_fiber,
    finrank_eqLocusField_eq_two (σ := σ), pow_one]

/-- Every nonzero norm fiber `{x : E // σ.relNorm hσ.involutive x = c}` (`c ≠ 0`) has exact
cardinality `q + 1`, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem natCard_relNorm_fiber_of_ne_zero {c : σ.eqLocusField (RingHom.id E)} (hc : c ≠ 0) :
    Nat.card {x : E // σ.relNorm hσ.involutive x = c} =
      Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  have heq : {x : E // σ.relNorm hσ.involutive x = c} ≃
      {x : E // Algebra.norm (σ.eqLocusField (RingHom.id E)) x = c} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [RingHom.relNorm_eq_algebraNorm hσ.involutive hσ.ne_id]
  rw [Nat.card_congr heq, FiniteField.natCard_norm_fiber_of_ne_zero hc,
    natCard_eq_natCard_eqLocusField_sq (σ := σ)]
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := one_lt_natCard_eqLocusField (σ := σ)
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.mul_div_cancel _ (by omega)]

/-- The zero norm fiber `{x : E // σ.relNorm hσ.involutive x = 0}` is a singleton of cardinality
`1`. -/
theorem natCard_relNorm_fiber_zero :
    Nat.card {x : E // σ.relNorm hσ.involutive x = 0} = 1 := by
  have heq : {x : E // σ.relNorm hσ.involutive x = 0} ≃ {x : E // x = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ RingHom.relNorm_eq_zero_iff σ hσ.involutive
  rw [Nat.card_congr heq]
  exact Nat.card_unique

/-- Relative norm `x ↦ x * σ x` is surjective onto `σ.eqLocusField (RingHom.id E)`. -/
theorem relNorm_surjective :
    Function.Surjective (σ.relNorm hσ.involutive) := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, map_zero _⟩
  · have hpos : 0 < Nat.card {x : E // σ.relNorm hσ.involutive x = c} := by
      rw [natCard_relNorm_fiber_of_ne_zero (σ := σ) hc]
      exact Nat.succ_pos _
    obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨x, hx⟩

/-- Multiplicative Hilbert's Theorem 90 for a quadratic finite-field involution: `σ.relNorm x = 1`
if and only if `x = y ^ (q - 1)` for some unit `y : Eˣ`, where `q = |K|`. -/
theorem relNorm_eq_one_iff (x : E) :
    σ.relNorm hσ.involutive x = 1 ↔
      ∃ y : Eˣ, (y : E) ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1) = x := by
  rw [RingHom.relNorm_eq_algebraNorm hσ.involutive hσ.ne_id]
  exact FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one x

/-- There exists an element `x : E` of relative norm `1` that is not fixed by `σ` (`σ x ≠ x`). -/
theorem exists_relNorm_eq_one_and_map_ne_self :
    ∃ x : E, σ.relNorm hσ.involutive x = 1 ∧ σ x ≠ x := by
  classical
  let _ := Fintype.ofFinite E
  let K := σ.eqLocusField (RingHom.id E)
  let S : Finset E := Finset.univ.filter fun x ↦ σ.relNorm hσ.involutive x = 1
  have hS_card : S.card = Nat.card K + 1 := by
    have hbij : S.card = Nat.card {x : E // σ.relNorm hσ.involutive x = 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hbij, natCard_relNorm_fiber_of_ne_zero (σ := σ) one_ne_zero]
  have hq : 2 ≤ Nat.card K := one_lt_natCard_eqLocusField (σ := σ)
  let T : Finset E := {1, -1}
  have hT_lt : T.card < S.card := by
    have hT_le : T.card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hxS, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_lt
  rw [Finset.mem_filter] at hxS
  refine ⟨x, hxS.2, fun hfix ↦ hxT ?_⟩
  have hsq : x * x = 1 := by
    have hval := congrArg Subtype.val hxS.2
    simpa only [RingHom.coe_relNorm_apply, hfix, OneMemClass.coe_one] using hval
  have h1 : x = 1 ∨ x = -1 := mul_self_eq_one_iff.mp hsq
  simpa [T] using h1

end IsQuadraticInvolution

/-! ### 3. Concrete Positive and Negative Witnesses -/

/-- The Frobenius endomorphism `x ↦ x ^ 2` on `GaloisField 2 2` (i.e. `𝔽₄`) is a quadratic
involution, witnessing non-vacuity of `FiniteField.IsQuadraticInvolution`. -/
instance isQuadraticInvolution_frobenius_galoisField_two_two :
    IsQuadraticInvolution (iterateFrobenius (GaloisField 2 2) 2 1) :=
  isQuadraticInvolution_iterateFrobenius (by
    rw [GaloisField.card 2 2 two_ne_zero])

/-- `ZMod 2` admits no quadratic involution: its only ring endomorphism is the identity. -/
theorem not_isQuadraticInvolution_zmod_two (σ : ZMod 2 →+* ZMod 2) :
    ¬ IsQuadraticInvolution σ := by
  have hEq : σ = RingHom.id (ZMod 2) := Subsingleton.elim σ (RingHom.id (ZMod 2))
  rw [hEq]
  exact not_isQuadraticInvolution_id (ZMod 2)

end FiniteField

/-! ### 4. Canonical Complex Additive Character and Character-Sum Orthogonality -/

namespace AddChar

namespace FiniteField

variable (F : Type*) [Field F] [Finite F]

/-- The canonical complex-valued primitive additive character on a finite field `F` of prime
characteristic `p = ringChar F`, defined as `x ↦ ZMod.stdAddChar (Algebra.trace (ZMod p) F x)`
(i.e. `x ↦ exp (2 * π * I * Tr_{F / 𝔽_p}(x) / p)`). -/
noncomputable def stdAddChar : AddChar F ℂ := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  exact ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

/-- Definitional formula for `AddChar.FiniteField.stdAddChar` in terms of `ZMod.stdAddChar` and
absolute trace to `ZMod (ringChar F)`. -/
theorem stdAddChar_def [NeZero (ringChar F)] [Algebra (ZMod (ringChar F)) F] (x : F) :
    stdAddChar F x = ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F x) := by
  have hA : (inferInstance : Algebra (ZMod (ringChar F)) F) = ZMod.algebra F (ringChar F) :=
    Subsingleton.elim _ _
  subst hA
  rfl

/-- Evaluation of `AddChar.FiniteField.stdAddChar` via `ZMod.stdAddChar` and absolute trace. -/
@[simp, grind =]
theorem stdAddChar_apply [NeZero (ringChar F)] [Algebra (ZMod (ringChar F)) F] (x : F) :
    stdAddChar F x = ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F x) :=
  stdAddChar_def F x

/-- The canonical complex additive character `AddChar.FiniteField.stdAddChar F` is primitive. -/
theorem isPrimitive_stdAddChar : (stdAddChar F).IsPrimitive := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  refine IsPrimitive.of_ne_one ?_
  obtain ⟨a, ha⟩ := _root_.FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  rw [ne_one_iff]
  refine ⟨a, ?_⟩
  rw [stdAddChar_apply]
  intro h1
  exact ha (((ZMod.isPrimitive_stdAddChar (ringChar F)).zmod_char_eq_one_iff (ringChar F)
    (Algebra.trace (ZMod (ringChar F)) F a)).mp h1)

/-- The canonical complex additive character `AddChar.FiniteField.stdAddChar F` is nontrivial. -/
theorem stdAddChar_ne_one : stdAddChar F ≠ 1 :=
  (isPrimitive_stdAddChar F).ne_one

/-- Every value of `AddChar.FiniteField.stdAddChar F` is nonzero in `ℂ`. -/
theorem stdAddChar_apply_ne_zero (x : F) : stdAddChar F x ≠ 0 :=
  ((stdAddChar F).val_isUnit x).ne_zero

/-- On `ZMod p` for prime `p`, `AddChar.FiniteField.stdAddChar (ZMod p)` agrees with
`ZMod.stdAddChar`. -/
theorem stdAddChar_zmod_apply {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    stdAddChar (ZMod p) x = ZMod.stdAddChar x := by
  have hp : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hprime : (ringChar (ZMod p)).Prime := hp.symm ▸ (Fact.out : p.Prime)
  let _ : CharP (ZMod p) (ringChar (ZMod p)) := ringChar.charP (ZMod p)
  let _ : NeZero (ringChar (ZMod p)) := ⟨hprime.ne_zero⟩
  let _ : Algebra (ZMod (ringChar (ZMod p))) (ZMod p) :=
    ZMod.algebra (ZMod p) (ringChar (ZMod p))
  rw [stdAddChar_apply]
  have hcast : ∀ (n : ℕ) [NeZero n] (instA : Algebra (ZMod n) (ZMod p)), n = p →
      ZMod.stdAddChar (@Algebra.trace (ZMod n) (ZMod p) _ _ instA x) = ZMod.stdAddChar x := by
    intro n _ instA hnp
    subst hnp
    have hA : instA = Algebra.id (ZMod n) := Subsingleton.elim _ _
    subst hA
    rw [Algebra.trace_self, LinearMap.id_apply]
  exact hcast (ringChar (ZMod p)) _ hp

end FiniteField

section PuncturedAndOrthogonality

/-- **Punctured character sum**: for any finite additive group `G`, any domain `R`, and any
nontrivial additive character `ψ : AddChar G R`, the sum over all nonzero elements equals `-1`. -/
theorem sum_erase_zero_of_ne_one {G R : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [CommRing R] [IsDomain R] {ψ : AddChar G R} (hψ : ψ ≠ 1) :
    ∑ a ∈ Finset.univ.erase (0 : G), ψ a = -1 := by
  have hsum := sum_eq_zero_of_ne_one hψ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), map_zero_eq_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- Punctured multiplicative-shift sum: for a primitive additive character `ψ` on a finite
commutative ring `R` and any nonzero `b : R`, `∑ a ≠ 0, ψ (a * b) = -1`. -/
theorem sum_mulShift_erase_zero_of_ne_zero {R S : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [CommRing S] [IsDomain S] {ψ : AddChar R S} (hψ : ψ.IsPrimitive) {b : R} (hb : b ≠ 0) :
    ∑ a ∈ Finset.univ.erase (0 : R), ψ (a * b) = -1 := by
  have h := sum_erase_zero_of_ne_one (hψ hb)
  simpa only [mulShift_apply, mul_comm b] using h

/-- **Pairwise orthogonality of additive characters** on a finite commutative additive group `G`
valued in a domain `R`: `∑ a : G, ψ a * φ⁻¹ a = |G|` if `ψ = φ`, and `0` otherwise. -/
theorem sum_mul_inv_eq_ite {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R] [IsDomain R]
    (ψ φ : AddChar G R) [Decidable (ψ = φ)] :
    ∑ a : G, ψ a * φ⁻¹ a = if ψ = φ then (Fintype.card G : R) else 0 := by
  have hmul : ∀ a : G, ψ a * φ⁻¹ a = (ψ * φ⁻¹) a := fun _ ↦ rfl
  simp_rw [hmul]
  split_ifs with h
  · subst h
    exact sum_eq_card_of_eq_one (mul_inv_cancel ψ)
  · exact sum_eq_zero_of_ne_one (fun h1 ↦ h (eq_of_mul_inv_eq_one h1))

/-- **Complex Hermitian orthogonality of additive characters** on a finite commutative ring of
positive characteristic: `∑ a : R, ψ a * star (φ a) = |R|` if `ψ = φ`, and `0` otherwise. -/
theorem sum_mul_star_eq_ite {R : Type*} [CommRing R] [Fintype R] (hR : 0 < ringChar R)
    (ψ φ : AddChar R ℂ) [Decidable (ψ = φ)] :
    ∑ a : R, ψ a * star (φ a) = if ψ = φ then (Fintype.card R : ℂ) else 0 := by
  simp_rw [RCLike.star_def, starComp_apply hR]
  exact sum_mul_inv_eq_ite ψ φ

/-- **Additive-subgroup character orthogonality**: summing an additive character `ψ : AddChar G R`
over a finite subgroup `H : AddSubgroup G` yields `|H|` if `ψ` is trivial on `H`, and `0`
otherwise. -/
theorem sum_addSubgroup_eq_ite {G R : Type*} [AddGroup G] [CommRing R] [IsDomain R]
    (H : AddSubgroup G) [Fintype H] (ψ : AddChar G R) [Decidable (∀ x ∈ H, ψ x = 1)] :
    ∑ x : H, ψ x = if ∀ x ∈ H, ψ x = 1 then (Fintype.card H : R) else 0 := by
  let ψH : AddChar H R := ψ.compAddMonoidHom H.subtype
  have hsum : (∑ x : H, ψ x) = ∑ x : H, ψH x := rfl
  rw [hsum]
  split_ifs with htriv
  · refine sum_eq_card_of_eq_one ?_
    ext x
    exact htriv x.val x.property
  · refine sum_eq_zero_of_ne_one fun h1 ↦ htriv fun x hx ↦ ?_
    exact DFunLike.congr_fun h1 ⟨x, hx⟩

end PuncturedAndOrthogonality

end AddChar
