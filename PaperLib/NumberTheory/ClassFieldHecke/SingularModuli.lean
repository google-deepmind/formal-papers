module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ClassNumberOne.OrderClassification
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding

import PaperLib.NumberTheory.ClassFieldHecke.ShimuraReciprocity
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Lattice
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Complex Multiplication, Singular Moduli, and Ring Class Fields

This module develops the embedded imaginary quadratic subfield `imagQuadSubfield n ⊆ ℂ` and the
singular-moduli field `singularModuliField n` generated over `imagQuadSubfield n` by the singular
moduli `singularModulus n q`, proves (under standard Lean axioms) structural foundations, base-case
witnesses at
`n = 3, 4`, and sharpness counterexamples at `n = 2, 23`, states the canonical First Main Theorem
of Complex Multiplication for ring class fields (`complexMultiplication_ringClassField`) as a
missing-pillar `megatheorem`, and derives its standard `@[megatheorem_corollary]` consequences.

1. **Foundations (under standard Lean axioms) (`def:cfh-singular-moduli-field`,
   `prop:cfh-singular-moduli-zfc`)**:
   - `imagQuadSubfield n := IntermediateField.adjoin ℚ {(√n : ℂ) * I}` equals the `fieldRange` of
     `QuadraticAlgebra.complexEmbedding` for `n ≠ 0`, has degree `2` over `ℚ`, contains all upper
     half-plane roots `root f` of positive definite forms of discriminant `-n`, and meets `ℝ` in
     `ℚ`.
   - `singularModuliField n := IntermediateField.adjoin (imagQuadSubfield n) (Set.range
     (singularModulus n))` contains all singular moduli, whose count is `#(primitiveReducedForms
     n)`.
   - Unconditional ring-class-field bridges: negativity of the quadratic field discriminant
     `discr_lt_zero_of_isQuadraticDiscr_neg`, total degree
     `[ringClassField O_{-n} : ℚ] = 2 * #(primitiveReducedForms n)`, and Galois cardinality.
2. **Base-case (under standard Lean axioms) witnesses and sharpness counterexamples
   (`prop:cfh-singular-moduli-zfc`)**:
   - Base cases `n = 3` (`principalRoot 3 _ = ρ`, `j(ρ) = 0`, `hilbertClassPolynomial 3 = X`,
     `singularModuliField 3 = ⊥`) and `n = 4` (`principalRoot 4 _ = i`, `j(i) = 1728`,
     `hilbertClassPolynomial 4 = X - C 1728`, `singularModuliField 4 = ⊥`).
   - Sharpness counterexamples `n = 2` (`primitiveReducedForms 2 = ∅`,
     `hilbertClassPolynomial 2 = 1`, showing the congruence `-n ≡ 0, 1 (mod 4)` cannot be dropped)
     and `n = 23` (`(hilbertClassPolynomial 23).natDegree = 3`, `ringClassField O_{-23} ≠ ⊥`,
     showing `h = 1` cannot be dropped for field triviality).
3. **Canonical megatheorem pillar (`thm:cfh-complex-multiplication`)**:
   - `complexMultiplication_ringClassField`: integrality of the Hilbert class polynomial in `ℤ[X]`,
     primitive generation `K(j(q)) = L` by every singular modulus, finite abelian Galois structure
     of `L / K`, and Shimura reciprocity `Gal(L / K) ≃* Pic(O_{-n})` acting transitively on
     singular moduli.
4. **Standard `@[megatheorem_corollary]` consequences (`cor:cfh-complex-multiplication`)**:
   - Uniqueness of the monic integral lift `P ∈ ℤ[X]` of `hilbertClassPolynomial n`, algebraic
     integrality `IsIntegral ℤ (singularModulus n q)`, representative independence
     `K(j(q₁)) = K(j(q₂))`, extension degrees `[L : K] = h(-n)` and `[L : ℚ] = 2 h(-n)`, simple
     transitivity of the Galois action on singular moduli, minimal polynomials over `K`, `ℚ`, and
     `ℤ`, irreducibility of the Hilbert class polynomial over `ℚ` and `K`, triviality `L = ⊥` and
     rational integrality `∃ m : ℤ, singularModulus n q = m` when `h(-n) = 1`, and rational
     integrality across all 13 `TauCeti.heegnerOrderDiscriminants`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.imagQuadSubfield`,
  `TauCeti.BinaryQuadraticForm.imagQuadSubfield_eq_range_complexEmbedding`,
  `TauCeti.BinaryQuadraticForm.finrank_imagQuadSubfield_eq_two`,
  `TauCeti.BinaryQuadraticForm.coe_root_mem_imagQuadSubfield`,
  `TauCeti.BinaryQuadraticForm.exists_ratCast_eq_of_mem_imagQuadSubfield_of_im_eq_zero`:
  embedded imaginary quadratic subfield `ℚ(√(-n)) ⊆ ℂ` and its (under standard Lean axioms) API.
* `TauCeti.BinaryQuadraticForm.singularModuliField`,
  `TauCeti.BinaryQuadraticForm.singularModulus_mem_singularModuliField`,
  `TauCeti.BinaryQuadraticForm.ncard_range_singularModulus`,
  `TauCeti.BinaryQuadraticForm.discr_lt_zero_of_isQuadraticDiscr_neg`,
  `TauCeti.BinaryQuadraticForm.finrank_rat_ringClassField_eq_two_mul_card_primitiveReducedForms`:
  singular-moduli field and (under standard Lean axioms) ring-class-field bridges.
* `TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_three`,
  `TauCeti.BinaryQuadraticForm.singularModuliField_three`,
  `TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_four`,
  `TauCeti.BinaryQuadraticForm.singularModuliField_four`,
  `TauCeti.BinaryQuadraticForm.hilbertClassPolynomial_two`,
  `TauCeti.BinaryQuadraticForm.natDegree_hilbertClassPolynomial_twenty_three`,
  `TauCeti.BinaryQuadraticForm.ringClassField_twenty_three_ne_bot`: proved in Lean with standard
  axioms, base-case witnesses and sharpness counterexamples.
* `TauCeti.BinaryQuadraticForm.complexMultiplication_ringClassField`:
  canonical Complex Multiplication / Shimura reciprocity megatheorem.
* `TauCeti.BinaryQuadraticForm.complexMultiplication_ringClassField_corollaries`:
  bundled `@[megatheorem_corollary]` consequences (unique integral lift of the Hilbert class
  polynomial, algebraic integrality, representative independence, relative and absolute degrees,
  simply transitive Galois action, minimal polynomials over `K`, `ℚ`, and `ℤ`, irreducibility over
  `ℚ` and `K`, class-number-one triviality and rational integrality, and rational integrality
  across all 13 `TauCeti.heegnerOrderDiscriminants`).
-/

public section

open Finset Polynomial UpperHalfPlane
open scoped Real

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Embedded Imaginary Quadratic Subfield and Singular-Moduli Field (in Lean with standard
axioms) -/

section StandardAxiomsFoundations

/-- The concrete embedded imaginary quadratic subfield `ℚ(√(-n)) = ℚ(√n · i) ⊆ ℂ` over `ℚ`. -/
noncomputable def imagQuadSubfield (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {((√(n : ℝ) : ℂ) * Complex.I)}

/-- Definitional formula for `imagQuadSubfield`. -/
theorem imagQuadSubfield_def (n : ℕ) :
    imagQuadSubfield n = IntermediateField.adjoin ℚ {((√(n : ℝ) : ℂ) * Complex.I)} := by
  rfl

/-- At `n = 0`, `imagQuadSubfield 0` collapses to `⊥ = ℚ`. -/
@[simp]
theorem imagQuadSubfield_zero : imagQuadSubfield 0 = ⊥ := by
  simp [imagQuadSubfield_def]

/-- The generator `√n · i` belongs to `imagQuadSubfield n`. -/
theorem sqrt_mul_I_mem_imagQuadSubfield (n : ℕ) :
    ((√(n : ℝ) : ℂ) * Complex.I) ∈ imagQuadSubfield n :=
  IntermediateField.mem_adjoin_simple_self ℚ _

private lemma complexEmbedding_omega_neg_nat (n : ℕ) :
    QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)
      QuadraticAlgebra.omega = (√(n : ℝ) : ℂ) * Complex.I := by
  rw [QuadraticAlgebra.complexEmbedding_apply]
  simp

/-- For `n ≠ 0`, `imagQuadSubfield n` coincides with the `fieldRange` of the distinguished
complex embedding `QuadraticAlgebra.complexEmbedding` of `QuadraticAlgebra ℚ (-n) 0`. -/
theorem imagQuadSubfield_eq_range_complexEmbedding (n : ℕ) [NeZero n] :
    imagQuadSubfield n =
      (QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)).fieldRange := by
  set φ := QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)
  apply le_antisymm
  · rw [imagQuadSubfield_def, IntermediateField.adjoin_le_iff]
    rintro z rfl
    exact ⟨QuadraticAlgebra.omega, complexEmbedding_omega_neg_nat n⟩
  · rintro z ⟨w, rfl⟩
    change φ w ∈ imagQuadSubfield n
    rw [QuadraticAlgebra.complexEmbedding_apply]
    have hre : (w.re : ℂ) ∈ imagQuadSubfield n := by
      simp
    have him : (w.im : ℂ) ∈ imagQuadSubfield n := by
      simp
    have hgen : (√(-(((-n : ℤ) : ℚ) : ℝ)) : ℂ) * Complex.I ∈ imagQuadSubfield n := by
      simpa using sqrt_mul_I_mem_imagQuadSubfield n
    exact add_mem hre (mul_mem him hgen)

private noncomputable def complexEmbeddingLinearEquiv (n : ℕ) [NeZero n] :
    QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0 ≃ₗ[ℚ]
      (QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)).fieldRange :=
  let φ := QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp)
  LinearEquiv.ofBijective (φ.toLinearMap.codRestrict (φ.fieldRange.toSubmodule) fun w ↦ ⟨w, rfl⟩)
    ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h), fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩

/-- `imagQuadSubfield n` is finite-dimensional over `ℚ` for every `n : ℕ`. -/
theorem finiteDimensional_imagQuadSubfield (n : ℕ) :
    FiniteDimensional ℚ (imagQuadSubfield n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [imagQuadSubfield_zero]
    infer_instance
  · have : NeZero n := ⟨hn⟩
    rw [imagQuadSubfield_eq_range_complexEmbedding n]
    exact (complexEmbeddingLinearEquiv n).finiteDimensional

/-- For every nonzero `n : ℕ`, `imagQuadSubfield n` has degree `2` over `ℚ`. -/
theorem finrank_imagQuadSubfield_eq_two (n : ℕ) [NeZero n] :
    Module.finrank ℚ (imagQuadSubfield n) = 2 := by
  rw [imagQuadSubfield_eq_range_complexEmbedding n, ← (complexEmbeddingLinearEquiv n).finrank_eq]
  exact QuadraticAlgebra.finrank_eq_two ((-n : ℤ) : ℚ) 0

/-- Every upper half-plane root `root f` of a positive definite binary quadratic form `f` of
discriminant `-n` belongs to `imagQuadSubfield n`. -/
theorem coe_root_mem_imagQuadSubfield {n : ℕ} [NeZero n] (f : posDef n) :
    (root f : ℂ) ∈ imagQuadSubfield n := by
  rw [coe_root]
  have hb : (-(f.val.b : ℂ)) ∈ imagQuadSubfield n := by
    simp
  have h2a : (2 * (f.val.a : ℂ)) ∈ imagQuadSubfield n := by
    simpa using (imagQuadSubfield n).algebraMap_mem (2 * (f.val.a : ℚ))
  exact div_mem (add_mem hb (sqrt_mul_I_mem_imagQuadSubfield n)) h2a

/-- Any real element of `imagQuadSubfield n` (`z.im = 0`) is rational. -/
theorem exists_ratCast_eq_of_mem_imagQuadSubfield_of_im_eq_zero {n : ℕ} {z : ℂ}
    (hz : z ∈ imagQuadSubfield n) (him : z.im = 0) : ∃ r : ℚ, z = r := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [imagQuadSubfield_zero, IntermediateField.mem_bot] at hz
    obtain ⟨r, rfl⟩ := hz
    exact ⟨r, rfl⟩
  · have : NeZero n := ⟨hn⟩
    rw [imagQuadSubfield_eq_range_complexEmbedding n] at hz
    obtain ⟨w, rfl⟩ := hz
    change (QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp) w).im = 0 at him
    rw [QuadraticAlgebra.im_complexEmbedding] at him
    have hsqrt : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
    have hwim : (w.im : ℝ) * √(n : ℝ) = 0 := by
      push_cast at him
      simpa using him
    have hw0 : w.im = 0 := by
      have : (w.im : ℝ) = 0 := (mul_eq_zero.mp hwim).resolve_right hsqrt.ne'
      exact_mod_cast this
    refine ⟨w.re, ?_⟩
    change QuadraticAlgebra.complexEmbedding (a := ((-n : ℤ) : ℚ)) (by simp) w = (w.re : ℂ)
    rw [QuadraticAlgebra.complexEmbedding_apply, hw0]
    simp

/-- The **singular-moduli field** of discriminant `-n`: the intermediate field of `ℂ` over
`imagQuadSubfield n` generated by all singular moduli `singularModulus n q`. -/
noncomputable def singularModuliField (n : ℕ) [NeZero n] :
    IntermediateField (imagQuadSubfield n) ℂ :=
  IntermediateField.adjoin (imagQuadSubfield n) (Set.range (singularModulus n))

/-- Definitional formula for `singularModuliField`. -/
theorem singularModuliField_def (n : ℕ) [NeZero n] :
    singularModuliField n =
      IntermediateField.adjoin (imagQuadSubfield n) (Set.range (singularModulus n)) := by
  rfl

/-- Every singular modulus `singularModulus n q` belongs to `singularModuliField n`. -/
theorem singularModulus_mem_singularModuliField (n : ℕ) [NeZero n] (q : PosDefProperClass n) :
    singularModulus n q ∈ singularModuliField n :=
  IntermediateField.subset_adjoin (imagQuadSubfield n) (Set.range (singularModulus n)) ⟨q, rfl⟩

/-- The set of singular moduli of discriminant `-n` has cardinality `#(primitiveReducedForms n)`. -/
theorem ncard_range_singularModulus (n : ℕ) [NeZero n] :
    (Set.range (singularModulus n)).ncard = #(primitiveReducedForms n) := by
  have hbij := posDefProperClass_mk_primitiveReducedForms_bijective (D := n)
  have : Finite (PosDefProperClass n) := Finite.of_equiv _ (Equiv.ofBijective _ hbij)
  rw [Set.ncard_range_of_injective (singularModulus_injective (n := n)),
    Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For every positive `n : ℕ` with quadratic discriminant `-n ≡ 0, 1 (mod 4)`, the field
discriminant of `ℚ(√(-n))` is strictly negative. -/
theorem discr_lt_zero_of_isQuadraticDiscr_neg (n : ℕ) [NeZero n]
    (hn : (-n : ℤ).IsQuadraticDiscr) :
    NumberField.discr (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) < 0 := by
  rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart (-n) hn]
  have hneg : (-n : ℤ) < 0 := by have := NeZero.pos n; omega
  have hfac := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hn hneg.ne
  by_contra! hge
  exact hneg.not_ge (hfac ▸ mul_nonneg (sq_nonneg _) hge)

/-- Unconditional degree over `ℚ` of the abstract ring class field of the quadratic order of
discriminant `-n`: `[H_{O_{-n}} : ℚ] = 2 * #(primitiveReducedForms n)`. -/
theorem finrank_rat_ringClassField_eq_two_mul_card_primitiveReducedForms (n : ℕ) [NeZero n]
    (hn : (-n : ℤ).IsQuadraticDiscr) :
    Module.finrank ℚ
        (ClassFieldTheory.ringClassField (QuadraticOrder.numberFieldOrder (-n) hn)) =
      2 * #(primitiveReducedForms n) := by
  rw [← Module.finrank_mul_finrank ℚ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
      (ClassFieldTheory.ringClassField (QuadraticOrder.numberFieldOrder (-n) hn)),
    QuadraticAlgebra.finrank_eq_two ((-n : ℤ) : ℚ) 0,
    finrank_ringClassField_eq_card_primitiveReducedForms n hn]

/-- Unconditional Galois cardinality of the abstract ring class field of the quadratic order of
discriminant `-n`: `#Gal(H_{O_{-n}} / ℚ(√(-n))) = #(primitiveReducedForms n)`. -/
theorem card_gal_ringClassField_eq_card_primitiveReducedForms (n : ℕ) [NeZero n]
    (hn : (-n : ℤ).IsQuadraticDiscr) :
    Nat.card
        Gal(ClassFieldTheory.ringClassField (QuadraticOrder.numberFieldOrder (-n) hn) /
          QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) =
      #(primitiveReducedForms n) := by
  have hbij := posDefProperClass_mk_primitiveReducedForms_bijective (D := n)
  rw [← Nat.card_congr (posDefProperClassEquivGal n hn),
    Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

end StandardAxiomsFoundations

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses (`n = 3, 4`) and Sharpness
Counterexamples (`n = 2, 23`) -/

section StandardAxiomsWitnessesAndSharpness

/-- For discriminant `-3`, the principal root equals the elliptic point `ρ = e^{2πi/3}`. -/
theorem principalRoot_three_eq_rho :
    principalRoot 3 (by decide) = UpperHalfPlane.ρ := by
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [re_principalRoot, UpperHalfPlane.re_ρ]
    norm_num
  · rw [im_principalRoot]
    simp [UpperHalfPlane.ρ]

/-- Base-case witness `n = 3` (under standard Lean axioms): `j(τ_{-3}) = 0`. -/
theorem j_principalRoot_three :
    ModularForm.j (principalRoot 3 (by decide)) = 0 := by
  rw [principalRoot_three_eq_rho, ModularForm.j_ρ]

/-- Base-case witness `n = 3` (under standard Lean axioms): `hilbertClassPolynomial 3 = X` (monic,
integer
coefficients, degree `1`). -/
theorem hilbertClassPolynomial_three : hilbertClassPolynomial 3 = X := by
  have hpic : Nat.card (GlobalNumberFields.Pic
      (QuadraticOrder.numberFieldOrder (-(3 : ℕ)) (by decide))) = 1 :=
    card_pic_eq_one_of_mem_heegnerOrderDiscriminants (by decide) (by decide)
  rw [(card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C 3 (by decide)).mp hpic,
    j_principalRoot_three, map_zero, sub_zero]

/-- Base-case witness `n = 3` (under standard Lean axioms): every singular modulus of discriminant
`-3` equals `0`. -/
theorem singularModulus_three (q : PosDefProperClass 3) : singularModulus 3 q = 0 := by
  have hr := isRoot_hilbertClassPolynomial_singularModulus 3 q
  rw [hilbertClassPolynomial_three, Polynomial.IsRoot.def, Polynomial.eval_X] at hr
  exact hr

/-- Base-case witness `n = 3` (under standard Lean axioms): `singularModuliField 3 = ⊥`. -/
theorem singularModuliField_three : singularModuliField 3 = ⊥ := by
  rw [singularModuliField_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨q, rfl⟩
  rw [singularModulus_three q]
  exact zero_mem _

/-- For discriminant `-4`, the principal root equals the elliptic point `i`. -/
theorem principalRoot_four_eq_I :
    principalRoot 4 (by decide) = UpperHalfPlane.I := by
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [re_principalRoot]
    norm_num
  · rw [im_principalRoot]
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Base-case witness `n = 4` (under standard Lean axioms): `j(τ_{-4}) = 1728`. -/
theorem j_principalRoot_four :
    ModularForm.j (principalRoot 4 (by decide)) = 1728 := by
  rw [principalRoot_four_eq_I, ModularForm.j_I]

/-- Base-case witness `n = 4` (under standard Lean axioms): `hilbertClassPolynomial 4 = X - C
1728` (monic, integer
coefficients, degree `1`). -/
theorem hilbertClassPolynomial_four : hilbertClassPolynomial 4 = X - C 1728 := by
  have hpic : Nat.card (GlobalNumberFields.Pic
      (QuadraticOrder.numberFieldOrder (-(4 : ℕ)) (by decide))) = 1 :=
    card_pic_eq_one_of_mem_heegnerOrderDiscriminants (by decide) (by decide)
  rw [(card_pic_eq_one_iff_hilbertClassPolynomial_eq_X_sub_C 4 (by decide)).mp hpic,
    j_principalRoot_four]

/-- Base-case witness `n = 4` (under standard Lean axioms): every singular modulus of discriminant
`-4` equals
`1728`. -/
theorem singularModulus_four (q : PosDefProperClass 4) : singularModulus 4 q = 1728 := by
  have hr := isRoot_hilbertClassPolynomial_singularModulus 4 q
  rw [hilbertClassPolynomial_four, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

/-- Base-case witness `n = 4` (under standard Lean axioms): `singularModuliField 4 = ⊥`. -/
theorem singularModuliField_four : singularModuliField 4 = ⊥ := by
  rw [singularModuliField_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨q, rfl⟩
  rw [singularModulus_four q]
  exact ofNat_mem _ 1728

/-- Sharpness counterexample `n = 2` (under standard Lean axioms): `-2 ≢ 0, 1 (mod 4)` has no
primitive reduced
forms, showing that the quadratic-discriminant congruence hypothesis cannot be omitted. -/
theorem primitiveReducedForms_two_eq_empty : primitiveReducedForms 2 = ∅ := by
  decide +kernel

/-- Sharpness counterexample `n = 2` (under standard Lean axioms): `hilbertClassPolynomial 2 = 1`
has degree `0`,
violating positivity of the class-equation degree when `-n ≢ 0, 1 (mod 4)`. -/
theorem hilbertClassPolynomial_two : hilbertClassPolynomial 2 = 1 := by
  have hdeg : (hilbertClassPolynomial 2).natDegree = 0 := by
    rw [natDegree_hilbertClassPolynomial, primitiveReducedForms_two_eq_empty, Finset.card_empty]
  have hmon := monic_hilbertClassPolynomial 2
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  have hlc : (hilbertClassPolynomial 2).coeff 0 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [hlc, map_one]

/-- Sharpness counterexample `n = 2` (under standard Lean axioms): `PosDefProperClass 2` is empty,
so
`singularModuliField 2 = ⊥` vacuously. -/
theorem singularModuliField_two : singularModuliField 2 = ⊥ := by
  rw [singularModuliField_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨q, rfl⟩
  obtain ⟨⟨f, hf⟩, -⟩ := (posDefProperClass_mk_primitiveReducedForms_bijective (D := 2)).2 q
  rw [primitiveReducedForms_two_eq_empty] at hf
  exact (Finset.notMem_empty _ hf).elim

/-- Sharpness counterexample `n = 23` (under standard Lean axioms): `hilbertClassPolynomial 23`
has degree `3 > 1`,
showing that the class-number-one hypothesis cannot be dropped for linear class polynomials. -/
theorem natDegree_hilbertClassPolynomial_twenty_three :
    (hilbertClassPolynomial 23).natDegree = 3 := by
  rw [natDegree_hilbertClassPolynomial]
  decide +kernel

/-- Sharpness counterexample `n = 23` (under standard Lean axioms): discriminant `-23` has three
distinct singular
moduli. -/
theorem ncard_range_singularModulus_twenty_three :
    (Set.range (singularModulus 23)).ncard = 3 := by
  rw [ncard_range_singularModulus]
  decide +kernel

/-- Sharpness counterexample `n = 23` (under standard Lean axioms): the ring class field of
`O_{-23}` is nontrivial
(`≠ ⊥`), showing that `h(-n) = 1` cannot be omitted in field-triviality results. -/
theorem ringClassField_twenty_three_ne_bot :
    ClassFieldTheory.ringClassField
        (QuadraticOrder.numberFieldOrder (-(23 : ℕ)) (by decide)) ≠ ⊥ := by
  intro hbot
  have h1 : Module.finrank (QuadraticAlgebra ℚ ((-(23 : ℕ) : ℤ) : ℚ) 0)
      (ClassFieldTheory.ringClassField
        (QuadraticOrder.numberFieldOrder (-(23 : ℕ)) (by decide))) = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr hbot
  have h3 := finrank_ringClassField_neg_twenty_three_eq_three
  omega

end StandardAxiomsWitnessesAndSharpness

/-! ### 3. Canonical Megatheorem Pillar: Complex Multiplication & Ring Class Fields -/

/-- **First Main Theorem of Complex Multiplication and Shimura Reciprocity for Ring Class Fields**
(Weber; Fueter; Deuring; Shimura; Cox, *Primes of the Form $x^2 + n y^2$*, Theorems 11.1 and 13.2):
for every positive integer `n` with quadratic discriminant `-n ≡ 0, 1 (mod 4)`:
1. The Hilbert class polynomial `hilbertClassPolynomial n` has integer coefficients, i.e., it is
   the image of a polynomial `P ∈ ℤ[X]`;
2. Every singular modulus `singularModulus n q` generates the singular-moduli field
   `singularModuliField n` over `imagQuadSubfield n`;
3. `singularModuliField n / imagQuadSubfield n` is a finite abelian Galois extension;
4. There exists a multiplicative group isomorphism
   `e : Gal(singularModuliField n / imagQuadSubfield n) ≃* Pic(O_{-n})` intertwining the Galois
   action on singular moduli with translation in the Picard group of `O_{-n}`. -/
theorem complexMultiplication_ringClassField (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    (∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n) ∧
    (∀ q : PosDefProperClass n,
      IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q} =
        singularModuliField n) ∧
    FiniteDimensional (imagQuadSubfield n) (singularModuliField n) ∧
    IsGalois (imagQuadSubfield n) (singularModuliField n) ∧
    IsMulCommutative (singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n) ∧
    ∃ e : (singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n) ≃*
        TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn),
      ∀ (σ : singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n)
        (q : PosDefProperClass n),
        (σ ⟨singularModulus n q, singularModulus_mem_singularModuliField n q⟩ : ℂ) =
          singularModulus n
            ((posDefProperClassEquivPic n hn).symm (e σ * posDefProperClassToPic n hn q)) :=
  complexMultiplication_ringClassField_parametric n hn
    (imagQuadSubfield_eq_range_complexEmbedding n)
    (singularModuliField_def n)
    (singularModulus_mem_singularModuliField n)

/-! ### 4. Standard `@[megatheorem_corollary]` Consequences -/

section ComplexMultiplicationCorollaries

private lemma cm_minpoly_corollaries_aux (n : ℕ) [NeZero n]
    {P₀ : ℤ[X]} (hP₀ : P₀.map (Int.castRingHom ℂ) = hilbertClassPolynomial n)
    (hP₀_mon : P₀.Monic) (hP₀_deg : P₀.natDegree = #(primitiveReducedForms n))
    (hP₀_eval : ∀ q : PosDefProperClass n,
      Polynomial.eval₂ (Int.castRingHom ℂ) (singularModulus n q) P₀ = 0)
    (hgen : ∀ q : PosDefProperClass n,
      IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q} = singularModuliField n)
    (h4_finrankK : Module.finrank (imagQuadSubfield n) (singularModuliField n) =
      #(primitiveReducedForms n)) :
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly (imagQuadSubfield n) (singularModulus n q) =
          P.map (Int.castRingHom (imagQuadSubfield n))) ∧
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly ℚ (singularModulus n q) = P.map (Int.castRingHom ℚ)) ∧
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly ℤ (singularModulus n q) = P) := by
  have hP_eq : ∀ {P : ℤ[X]}, P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n → P = P₀ :=
    fun hP ↦ Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (hP.trans hP₀.symm)
  have h2_int (q : PosDefProperClass n) : IsIntegral ℤ (singularModulus n q) :=
    ⟨P₀, hP₀_mon, hP₀_eval q⟩
  have h7_minpolyK : ∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly (imagQuadSubfield n) (singularModulus n q) =
          P.map (Int.castRingHom (imagQuadSubfield n)) := by
    intro q P hP; obtain rfl := hP_eq hP
    have hint_K : IsIntegral (imagQuadSubfield n) (singularModulus n q) := (h2_int q).tower_top
    set PK : (imagQuadSubfield n)[X] := P.map (Int.castRingHom (imagQuadSubfield n))
    have hPK_deg : PK.natDegree = #(primitiveReducedForms n) := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP₀_deg]
    have haeval : Polynomial.aeval (singularModulus n q) PK = 0 := by
      have hcomp :
          (algebraMap (imagQuadSubfield n) ℂ).comp (Int.castRingHom (imagQuadSubfield n)) =
            Int.castRingHom ℂ :=
        RingHom.ext fun k ↦ map_intCast (algebraMap (imagQuadSubfield n) ℂ) k
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact hP₀_eval q
    have hdeg_min : (minpoly (imagQuadSubfield n) (singularModulus n q)).natDegree =
        #(primitiveReducedForms n) := by
      rw [← IntermediateField.adjoin.finrank hint_K, hgen q, h4_finrankK]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_K) (hP₀_mon.map _)
      (minpoly.dvd (imagQuadSubfield n) (singularModulus n q) haeval)
      (hPK_deg.trans hdeg_min.symm).le).symm
  have h8_minpolyQ : ∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly ℚ (singularModulus n q) = P.map (Int.castRingHom ℚ) := by
    intro q P hP; obtain rfl := hP_eq hP
    have hint_Q : IsIntegral ℚ (singularModulus n q) := (h2_int q).tower_top
    set PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
    have hPQ_deg : PQ.natDegree = #(primitiveReducedForms n) := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP₀_deg]
    have haevalQ : Polynomial.aeval (singularModulus n q) PQ = 0 := by
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext fun k ↦ map_intCast (algebraMap ℚ ℂ) k
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact hP₀_eval q
    have hmap_aeval :
        Polynomial.aeval (singularModulus n q)
          ((minpoly ℚ (singularModulus n q)).map (algebraMap ℚ (imagQuadSubfield n))) = 0 := by
      have hcomp :
          (algebraMap (imagQuadSubfield n) ℂ).comp (algebraMap ℚ (imagQuadSubfield n)) =
            algebraMap ℚ ℂ := (IsScalarTower.algebraMap_eq ℚ (imagQuadSubfield n) ℂ).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        minpoly.aeval ℚ (singularModulus n q)]
    have hmap_ne :
        (minpoly ℚ (singularModulus n q)).map (algebraMap ℚ (imagQuadSubfield n)) ≠ 0 := fun h0 ↦
      minpoly.ne_zero hint_Q
        ((Polynomial.map_eq_zero_iff (algebraMap ℚ (imagQuadSubfield n)).injective).mp h0)
    have hdeg_le : #(primitiveReducedForms n) ≤ (minpoly ℚ (singularModulus n q)).natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd
        (minpoly.dvd (imagQuadSubfield n) (singularModulus n q) hmap_aeval) hmap_ne
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (imagQuadSubfield n)).injective,
        h7_minpolyK q hP, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        hP₀_deg] at h1
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_Q) (hP₀_mon.map _)
      (minpoly.dvd ℚ (singularModulus n q) haevalQ) (hPQ_deg.le.trans hdeg_le)).symm
  refine ⟨h7_minpolyK, h8_minpolyQ, fun q P hP ↦ ?_⟩
  obtain rfl := hP_eq hP
  have hM_deg : (minpoly ℤ (singularModulus n q)).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_natDegree (minpoly.min ℤ (singularModulus n q) hP₀_mon (hP₀_eval q))
  have hM_aevalQ :
      Polynomial.aeval (singularModulus n q)
        ((minpoly ℤ (singularModulus n q)).map (Int.castRingHom ℚ)) = 0 := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext fun k ↦ map_intCast (algebraMap ℚ ℂ) k
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
      minpoly.aeval ℤ (singularModulus n q)]
  have hdvd : P.map (Int.castRingHom ℚ) ∣
      (minpoly ℤ (singularModulus n q)).map (Int.castRingHom ℚ) := by
    rw [← h8_minpolyQ q hP]; exact minpoly.dvd ℚ (singularModulus n q) hM_aevalQ
  have hdeg_map :
      ((minpoly ℤ (singularModulus n q)).map (Int.castRingHom ℚ)).natDegree ≤
        (P.map (Int.castRingHom ℚ)).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (hP₀_mon.map _)
      ((minpoly.monic (h2_int q)).map _) hdvd hdeg_map)

private lemma cm_ringClassField_from_pillar_aux (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (hCM : (∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n) ∧
      (∀ q : PosDefProperClass n,
        IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q} =
          singularModuliField n) ∧
      FiniteDimensional (imagQuadSubfield n) (singularModuliField n) ∧
      IsGalois (imagQuadSubfield n) (singularModuliField n) ∧
      IsMulCommutative (singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n) ∧
      ∃ e : (singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n) ≃*
        TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-n) hn),
        ∀ (σ : singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n)
          (q : PosDefProperClass n),
          (σ ⟨singularModulus n q, singularModulus_mem_singularModuliField n q⟩ : ℂ) =
            singularModulus n
              ((posDefProperClassEquivPic n hn).symm
                (e σ * posDefProperClassToPic n hn q))) :
    (∃! P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n) ∧
    (∀ q : PosDefProperClass n, IsIntegral ℤ (singularModulus n q)) ∧
    (∀ q₁ q₂ : PosDefProperClass n,
      IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q₁} =
        IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q₂}) ∧
    (Module.finrank (imagQuadSubfield n) (singularModuliField n) = #(primitiveReducedForms n)) ∧
    (Module.finrank ℚ (singularModuliField n) = 2 * #(primitiveReducedForms n)) ∧
    (∀ q₁ q₂ : PosDefProperClass n,
      ∃! σ : singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n,
        (σ ⟨singularModulus n q₁, singularModulus_mem_singularModuliField n q₁⟩ : ℂ) =
          singularModulus n q₂) ∧
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly (imagQuadSubfield n) (singularModulus n q) =
          P.map (Int.castRingHom (imagQuadSubfield n))) ∧
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly ℚ (singularModulus n q) = P.map (Int.castRingHom ℚ)) ∧
    (∀ (q : PosDefProperClass n) {P : ℤ[X]},
      P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
        minpoly ℤ (singularModulus n q) = P) ∧
    (∀ {P : ℤ[X]}, P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
      Irreducible (P.map (Int.castRingHom ℚ))) ∧
    (∀ {P : ℤ[X]}, P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
      Irreducible (P.map (Int.castRingHom (imagQuadSubfield n)))) ∧
    (#(primitiveReducedForms n) = 1 → singularModuliField n = ⊥) ∧
    (#(primitiveReducedForms n) = 1 →
      ∀ q : PosDefProperClass n, singularModulus n q ∈ imagQuadSubfield n) ∧
    (#(primitiveReducedForms n) = 1 →
      ∀ q : PosDefProperClass n, ∃ m : ℤ, singularModulus n q = m) := by
  obtain ⟨⟨P₀, hP₀⟩, hgen, hfd, hgal, _, e, he⟩ := hCM
  have hP₀_deg : P₀.natDegree = #(primitiveReducedForms n) := by
    rw [← natDegree_hilbertClassPolynomial n, ← hP₀,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hP₀_mon : P₀.Monic := by
    have h1 := congrArg Polynomial.leadingCoeff hP₀
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
      (monic_hilbertClassPolynomial n).leadingCoeff] at h1
    exact Int.cast_injective (α := ℂ) (by rw [Int.cast_one]; exact h1)
  have hP₀_eval (q : PosDefProperClass n) :
      Polynomial.eval₂ (Int.castRingHom ℂ) (singularModulus n q) P₀ = 0 := by
    have hr := isRoot_hilbertClassPolynomial_singularModulus n q
    rwa [← hP₀, Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  have h2_int (q : PosDefProperClass n) : IsIntegral ℤ (singularModulus n q) :=
    ⟨P₀, hP₀_mon, hP₀_eval q⟩
  have h4_finrankK :
      Module.finrank (imagQuadSubfield n) (singularModuliField n) = #(primitiveReducedForms n) := by
    have hbij := posDefProperClass_mk_primitiveReducedForms_bijective (D := n)
    rw [← IsGalois.card_aut_eq_finrank (imagQuadSubfield n) (singularModuliField n),
      Nat.card_congr (e.toEquiv.trans (posDefProperClassEquivPic n hn).symm),
      Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have h5_finrankQ : Module.finrank ℚ (singularModuliField n) = 2 * #(primitiveReducedForms n) := by
    have : FiniteDimensional ℚ (imagQuadSubfield n) := finiteDimensional_imagQuadSubfield n
    rw [← Module.finrank_mul_finrank ℚ (imagQuadSubfield n) (singularModuliField n),
      finrank_imagQuadSubfield_eq_two n, h4_finrankK]
  have h6_gal (q₁ q₂ : PosDefProperClass n) :
      ∃! σ : singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n,
        (σ ⟨singularModulus n q₁, singularModulus_mem_singularModuliField n q₁⟩ : ℂ) =
          singularModulus n q₂ := by
    let g := posDefProperClassToPic n hn q₂ * (posDefProperClassToPic n hn q₁)⁻¹
    refine ⟨e.symm g, ?_, fun σ hσ ↦ ?_⟩
    · dsimp only; rw [he, MulEquiv.apply_symm_apply]
      dsimp only [g]
      rw [inv_mul_cancel_right, ← posDefProperClassEquivPic_apply n hn q₂, Equiv.symm_apply_apply]
    · dsimp only at hσ; rw [he] at hσ
      have hp := (Equiv.symm_apply_eq (posDefProperClassEquivPic n hn)).mp
        (singularModulus_injective hσ)
      rw [posDefProperClassEquivPic_apply] at hp
      exact e.injective ((show e σ = g by dsimp only [g]; rw [← hp, mul_inv_cancel_right]).trans
        (e.apply_symm_apply g).symm)
  obtain ⟨h7_minpolyK, h8_minpolyQ, h9_minpolyZ⟩ :=
    cm_minpoly_corollaries_aux n hP₀ hP₀_mon hP₀_deg hP₀_eval hgen h4_finrankK
  let q₀ : PosDefProperClass n :=
    Quotient.mk _ ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn⟩
  have h12_bot : #(primitiveReducedForms n) = 1 → singularModuliField n = ⊥ :=
    fun h1 ↦ IntermediateField.finrank_eq_one_iff.mp (h4_finrankK.trans h1)
  refine ⟨⟨P₀, hP₀, fun _ hQ ↦ Polynomial.map_injective _ Int.cast_injective (hQ.trans hP₀.symm)⟩,
    h2_int, fun q₁ q₂ ↦ (hgen q₁).trans (hgen q₂).symm, h4_finrankK, h5_finrankQ, h6_gal,
    h7_minpolyK, h8_minpolyQ, h9_minpolyZ,
    fun hP ↦ h8_minpolyQ q₀ hP ▸ minpoly.irreducible (h2_int q₀).tower_top,
    fun hP ↦ h7_minpolyK q₀ hP ▸ minpoly.irreducible (h2_int q₀).tower_top, h12_bot,
    fun h1 q ↦ ?_, fun h1 q ↦ ?_⟩
  · have hmem := singularModulus_mem_singularModuliField n q
    rw [h12_bot h1, IntermediateField.mem_bot] at hmem; obtain ⟨k, hk⟩ :=
        hmem; exact hk ▸ k.property
  · have hdeg1 : P₀.natDegree = 1 := hP₀_deg.trans h1
    have hP₀_lin : P₀ = Polynomial.X + Polynomial.C (P₀.coeff 0) := by
      have hlin := Polynomial.eq_X_add_C_of_degree_le_one
        (Polynomial.degree_le_of_natDegree_le hdeg1.le)
      have hc1 : P₀.coeff 1 = 1 := by rw [← hdeg1]; exact hP₀_mon.leadingCoeff
      rwa [hc1, map_one, one_mul] at hlin
    have hsum : singularModulus n q + (P₀.coeff 0 : ℂ) = 0 := by
      have hev := hP₀_eval q
      rwa [hP₀_lin, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] at hev
    exact ⟨-P₀.coeff 0, by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left hsum⟩

/-- **Standard consequences of the First Main Theorem of Complex Multiplication for ring class
fields**: bundles all fifteen standard corollaries of `complexMultiplication_ringClassField`:
1. uniqueness of the monic integral lift `P ∈ ℤ[X]` of `hilbertClassPolynomial n`;
2. algebraic integrality `IsIntegral ℤ (singularModulus n q)`;
3. representative independence `K(j(q₁)) = K(j(q₂))`;
4. relative degree `[singularModuliField n : imagQuadSubfield n] = #(primitiveReducedForms n)`;
5. absolute degree `[singularModuliField n : ℚ] = 2 * #(primitiveReducedForms n)`;
6. simple transitivity of the Galois action on singular moduli;
7. minimal polynomial of `singularModulus n q` over `imagQuadSubfield n`;
8. minimal polynomial of `singularModulus n q` over `ℚ`;
9. integral minimal polynomial `minpoly ℤ (singularModulus n q) = P`;
10. irreducibility of `P` over `ℚ`;
11. irreducibility of `P` over `imagQuadSubfield n`;
12. field triviality `singularModuliField n = ⊥` when `#(primitiveReducedForms n) = 1`;
13. membership `singularModulus n q ∈ imagQuadSubfield n` when `#(primitiveReducedForms n) = 1`;
14. rational integrality `∃ m : ℤ, singularModulus n q = m` when `#(primitiveReducedForms n) = 1`;
15. rational integrality of every singular modulus across all 13
    `TauCeti.heegnerOrderDiscriminants`. -/
theorem complexMultiplication_ringClassField_corollaries :
    (∀ (n : ℕ) [NeZero n], ((-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) →
      (∃! P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n) ∧
      (∀ q : PosDefProperClass n, IsIntegral ℤ (singularModulus n q)) ∧
      (∀ q₁ q₂ : PosDefProperClass n,
        IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q₁} =
          IntermediateField.adjoin (imagQuadSubfield n) {singularModulus n q₂}) ∧
      (Module.finrank (imagQuadSubfield n) (singularModuliField n) = #(primitiveReducedForms n)) ∧
      (Module.finrank ℚ (singularModuliField n) = 2 * #(primitiveReducedForms n)) ∧
      (∀ q₁ q₂ : PosDefProperClass n,
        ∃! σ : singularModuliField n ≃ₐ[imagQuadSubfield n] singularModuliField n,
          (σ ⟨singularModulus n q₁, singularModulus_mem_singularModuliField n q₁⟩ : ℂ) =
            singularModulus n q₂) ∧
      (∀ (q : PosDefProperClass n) {P : ℤ[X]},
        P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
          minpoly (imagQuadSubfield n) (singularModulus n q) =
            P.map (Int.castRingHom (imagQuadSubfield n))) ∧
      (∀ (q : PosDefProperClass n) {P : ℤ[X]},
        P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
          minpoly ℚ (singularModulus n q) = P.map (Int.castRingHom ℚ)) ∧
      (∀ (q : PosDefProperClass n) {P : ℤ[X]},
        P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
          minpoly ℤ (singularModulus n q) = P) ∧
      (∀ {P : ℤ[X]},
        P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
          Irreducible (P.map (Int.castRingHom ℚ))) ∧
      (∀ {P : ℤ[X]},
        P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n →
          Irreducible (P.map (Int.castRingHom (imagQuadSubfield n)))) ∧
      (#(primitiveReducedForms n) = 1 → singularModuliField n = ⊥) ∧
      (#(primitiveReducedForms n) = 1 →
        ∀ q : PosDefProperClass n, singularModulus n q ∈ imagQuadSubfield n) ∧
      (#(primitiveReducedForms n) = 1 →
        ∀ q : PosDefProperClass n, ∃ m : ℤ, singularModulus n q = m)) ∧
    (∀ {n : ℕ} [NeZero n], n ∈ TauCeti.heegnerOrderDiscriminants →
      ∀ q : PosDefProperClass n, ∃ m : ℤ, singularModulus n q = m) := by
  have hmain := fun (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) ↦
    cm_ringClassField_from_pillar_aux n hn (complexMultiplication_ringClassField n hn)
  refine ⟨hmain, fun {n} _ hmem q ↦ ?_⟩
  have hn := TauCeti.neg_emod_four_eq_zero_or_one_of_mem_heegnerOrderDiscriminants hmem
  have h1 := TauCeti.card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants hmem
  exact (hmain n hn).2.2.2.2.2.2.2.2.2.2.2.2.2 h1 q

end ComplexMultiplicationCorollaries

end TauCeti.BinaryQuadraticForm
