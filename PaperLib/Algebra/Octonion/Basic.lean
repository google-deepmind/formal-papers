module

public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Peirce Grading, Nuclei, and Invertibility in Zorn's Split Octonions

Over an arbitrary commutative ring `R`, Zorn's `2 × 2` vector-matrix realization
`TauCeti.Octonion R` admits a canonical Peirce grading into two complementary isotropic diagonal
idempotents `e₁ = ⟨1, 0, 0, 0⟩` and `e₂ = ⟨0, 1, 0, 0⟩` together with two `3`-dimensional
Grassmann vector subspaces `upperVec R (Fin 3 → R)` and `lowerVec R (Fin 3 → R)`. This module
establishes the complete Peirce multiplication and exterior calculus of `Octonion R`, characterizes
its associator, three nuclei, total nucleus, and commutative-associative center as the scalar
subring `R · 1`, and proves the characteristic-free norm-unit invertibility criterion, explicit
Moufang-inverse cancellation formulas, and universal zero-divisor and nilpotent witnesses.

## Main declarations

- `TauCeti.Octonion.instNontrivial`: `Octonion R` is nontrivial whenever `R` is nontrivial.
- `TauCeti.Octonion.diagIdempotentOne`, `TauCeti.Octonion.diagIdempotentTwo`: the upper and lower
  Peirce diagonal idempotents `e₁ = ⟨1, 0, 0, 0⟩` and `e₂ = ⟨0, 1, 0, 0⟩`, satisfying
  `e₁ + e₂ = 1`, `conj e₁ = e₂`, `conj e₂ = e₁`, `trace eᵢ = 1`, `norm eᵢ = 0`, `eᵢ * eᵢ = eᵢ`,
  and `e₁ * e₂ = 0 = e₂ * e₁`.
- `TauCeti.Octonion.upperVec`, `TauCeti.Octonion.lowerVec`: injective `R`-linear Grassmann vector
  embeddings `(Fin 3 → R) →ₗ[R] Octonion R` into `imaginary R`, yielding the unique Peirce
  decomposition `eq_smul_diagIdempotent_add_upperVec_add_lowerVec` together with the Peirce
  bimodule table and Grassmann-Clifford pairing laws `upperVec_mul_upperVec`,
  `lowerVec_mul_lowerVec`, `upperVec_mul_lowerVec`, `lowerVec_mul_upperVec`, `upperVec_mul_self`,
  `lowerVec_mul_self`, and `upperVec_mul_lowerVec_add_lowerVec_mul_upperVec`.
- `TauCeti.Octonion.trace_associator`, `TauCeti.Octonion.associator_mem_imaginary`,
  `TauCeti.Octonion.conj_associator`, `TauCeti.Octonion.forall_mul_comm_iff_exists_eq_smul_one`,
  `TauCeti.Octonion.mem_leftNucleus_iff`, `TauCeti.Octonion.mem_middleNucleus_iff`,
  `TauCeti.Octonion.mem_rightNucleus_iff`, `TauCeti.Octonion.mem_nucleus_iff`,
  `TauCeti.Octonion.mem_assocCenter_iff`: imaginary-valuedness of associators and coincidence of
  all three nuclei, the total nucleus, the commutative center, and the associative center with
  `R · 1`.
- `TauCeti.Octonion.IsOctonionUnit`, `TauCeti.Octonion.isOctonionUnit_iff_isUnit_norm`,
  `TauCeti.Octonion.invOfUnitNorm`: two-sided (and one-sided) invertibility in `Octonion R`
  characterized by `IsUnit (norm x)`, explicit inverse `(↑h.unit⁻¹ : R) • conj x` with uniqueness
  and Moufang cancellation laws, and `[Nontrivial R]` witnesses `exists_zero_divisors`,
  `exists_ne_zero_and_mul_self_eq_zero`, and `not_noZeroDivisors`.

## References

* Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, *Kupershmidt operators on
  Hom-Malcev algebras and their deformation*, arXiv:2205.03762 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace TauCeti.Octonion

open Matrix

/-! ### 1. Nontriviality and Peirce diagonal idempotents -/

section Nontrivial

/-- Over any nontrivial carrier `R`, `Octonion R` is nontrivial. -/
instance instNontrivial {R : Type*} [Nontrivial R] : Nontrivial (Octonion R) := by
  obtain ⟨r, s, hrs⟩ := exists_pair_ne R
  exact ⟨⟨r, r, fun _ ↦ r, fun _ ↦ r⟩, ⟨s, s, fun _ ↦ s, fun _ ↦ s⟩,
    fun h ↦ hrs (congrArg Octonion.a h)⟩

end Nontrivial

section DiagIdempotents

variable (R : Type*) [Zero R] [One R]

/-- The upper Peirce diagonal idempotent `e₁ = ⟨1, 0, 0, 0⟩` in `Octonion R`. -/
def diagIdempotentOne : Octonion R := ⟨1, 0, 0, 0⟩

/-- The lower Peirce diagonal idempotent `e₂ = ⟨0, 1, 0, 0⟩` in `Octonion R`. -/
def diagIdempotentTwo : Octonion R := ⟨0, 1, 0, 0⟩

/-- Definitional unfolding of `TauCeti.Octonion.diagIdempotentOne`. -/
theorem diagIdempotentOne_def : diagIdempotentOne R = ⟨1, 0, 0, 0⟩ := by rfl

/-- Definitional unfolding of `TauCeti.Octonion.diagIdempotentTwo`. -/
theorem diagIdempotentTwo_def : diagIdempotentTwo R = ⟨0, 1, 0, 0⟩ := by rfl

variable {R}

/-- Top-left scalar coordinate of `diagIdempotentOne R`. -/
@[simp, grind =] theorem diagIdempotentOne_a : (diagIdempotentOne R).a = 1 := by rfl

/-- Bottom-right scalar coordinate of `diagIdempotentOne R`. -/
@[simp, grind =] theorem diagIdempotentOne_b : (diagIdempotentOne R).b = 0 := by rfl

/-- Top-right vector coordinate of `diagIdempotentOne R`. -/
@[simp, grind =] theorem diagIdempotentOne_v : (diagIdempotentOne R).v = 0 := by rfl

/-- Bottom-left vector coordinate of `diagIdempotentOne R`. -/
@[simp, grind =] theorem diagIdempotentOne_w : (diagIdempotentOne R).w = 0 := by rfl

/-- Top-left scalar coordinate of `diagIdempotentTwo R`. -/
@[simp, grind =] theorem diagIdempotentTwo_a : (diagIdempotentTwo R).a = 0 := by rfl

/-- Bottom-right scalar coordinate of `diagIdempotentTwo R`. -/
@[simp, grind =] theorem diagIdempotentTwo_b : (diagIdempotentTwo R).b = 1 := by rfl

/-- Top-right vector coordinate of `diagIdempotentTwo R`. -/
@[simp, grind =] theorem diagIdempotentTwo_v : (diagIdempotentTwo R).v = 0 := by rfl

/-- Bottom-left vector coordinate of `diagIdempotentTwo R`. -/
@[simp, grind =] theorem diagIdempotentTwo_w : (diagIdempotentTwo R).w = 0 := by rfl

end DiagIdempotents

section DiagIdempotentsNontrivial

variable {R : Type*} [MulZeroOneClass R] [Nontrivial R]

/-- Over a nontrivial carrier, the upper Peirce element `e₁` is nonzero. -/
@[simp]
theorem diagIdempotentOne_ne_zero : diagIdempotentOne R ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg Octonion.a h)

/-- Over a nontrivial carrier, the lower Peirce element `e₂` is nonzero. -/
@[simp]
theorem diagIdempotentTwo_ne_zero : diagIdempotentTwo R ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg Octonion.b h)

/-- Over a nontrivial carrier, `e₁` is distinct from `1`. -/
theorem diagIdempotentOne_ne_one : diagIdempotentOne R ≠ 1 :=
  fun h ↦ zero_ne_one (congrArg Octonion.b h)

/-- Over a nontrivial carrier, `e₂` is distinct from `1`. -/
theorem diagIdempotentTwo_ne_one : diagIdempotentTwo R ≠ 1 :=
  fun h ↦ zero_ne_one (congrArg Octonion.a h)

/-- Over a nontrivial carrier, the two Peirce diagonal elements `e₁` and `e₂` are distinct. -/
theorem diagIdempotentOne_ne_diagIdempotentTwo : diagIdempotentOne R ≠ diagIdempotentTwo R :=
  fun h ↦ one_ne_zero (congrArg Octonion.a h)

end DiagIdempotentsNontrivial

section DiagIdempotentsAdd

variable {R : Type*} [AddZeroClass R] [One R]

/-- The two Peirce diagonal idempotents sum to the identity `1` of `Octonion R`. -/
@[simp, grind =]
theorem diagIdempotentOne_add_diagIdempotentTwo :
    diagIdempotentOne R + diagIdempotentTwo R = 1 := by
  ext <;> simp

/-- Commuted sum of the Peirce diagonal idempotents: `e₂ + e₁ = 1`. -/
@[simp, grind =]
theorem diagIdempotentTwo_add_diagIdempotentOne :
    diagIdempotentTwo R + diagIdempotentOne R = 1 := by
  ext <;> simp

end DiagIdempotentsAdd

/-! ### 2. Grassmann vector embeddings and Peirce multiplication table -/

section PeirceGrading

variable {R : Type*} [CommRing R]

/-- Octonion conjugation exchanges `e₁` with `e₂`. -/
@[simp, grind =]
theorem conj_diagIdempotentOne : conj (diagIdempotentOne R) = diagIdempotentTwo R := by
  ext <;> simp

/-- Octonion conjugation exchanges `e₂` with `e₁`. -/
@[simp, grind =]
theorem conj_diagIdempotentTwo : conj (diagIdempotentTwo R) = diagIdempotentOne R := by
  ext <;> simp

/-- The octonion trace of `e₁` is `1`. -/
@[grind =]
theorem trace_diagIdempotentOne : trace (diagIdempotentOne R) = 1 := by
  simp

/-- The octonion trace of `e₂` is `1`. -/
@[grind =]
theorem trace_diagIdempotentTwo : trace (diagIdempotentTwo R) = 1 := by
  simp

/-- The upper Peirce idempotent `e₁` is isotropic for the octonion norm. -/
@[simp, grind =]
theorem norm_diagIdempotentOne : norm (diagIdempotentOne R) = 0 := by
  simp [norm_def]

/-- The lower Peirce idempotent `e₂` is isotropic for the octonion norm. -/
@[simp, grind =]
theorem norm_diagIdempotentTwo : norm (diagIdempotentTwo R) = 0 := by
  simp [norm_def]

/-- Under the polarized norm form, `e₁` and `e₂` form a hyperbolic pair with pairing `1`. -/
theorem polar_diagIdempotentOne_diagIdempotentTwo :
    QuadraticMap.polar (normQuadraticForm R) (diagIdempotentOne R) (diagIdempotentTwo R) = 1 := by
  simp [polar_normQuadraticForm]

/-- The upper Peirce element `e₁` is idempotent: `e₁ * e₁ = e₁`. -/
@[simp, grind =]
theorem diagIdempotentOne_mul_self :
    diagIdempotentOne R * diagIdempotentOne R = diagIdempotentOne R := by
  ext <;> simp

/-- The lower Peirce element `e₂` is idempotent: `e₂ * e₂ = e₂`. -/
@[simp, grind =]
theorem diagIdempotentTwo_mul_self :
    diagIdempotentTwo R * diagIdempotentTwo R = diagIdempotentTwo R := by
  ext <;> simp

/-- Orthogonality of the Peirce idempotents: `e₁ * e₂ = 0`. -/
@[simp, grind =]
theorem diagIdempotentOne_mul_diagIdempotentTwo :
    diagIdempotentOne R * diagIdempotentTwo R = 0 := by
  ext <;> simp

/-- Orthogonality of the Peirce idempotents: `e₂ * e₁ = 0`. -/
@[simp, grind =]
theorem diagIdempotentTwo_mul_diagIdempotentOne :
    diagIdempotentTwo R * diagIdempotentOne R = 0 := by
  ext <;> simp

variable (R) in
/-- The upper Grassmann vector embedding `v ↦ ⟨0, 0, v, 0⟩` into `Octonion R`. -/
def upperVec : (Fin 3 → R) →ₗ[R] Octonion R where
  toFun v := ⟨0, 0, v, 0⟩
  map_add' u v := by ext <;> simp
  map_smul' r v := by ext <;> simp

variable (R) in
/-- The lower Grassmann vector embedding `w ↦ ⟨0, 0, 0, w⟩` into `Octonion R`. -/
def lowerVec : (Fin 3 → R) →ₗ[R] Octonion R where
  toFun w := ⟨0, 0, 0, w⟩
  map_add' u w := by ext <;> simp
  map_smul' r w := by ext <;> simp

/-- Definitional unfolding of `TauCeti.Octonion.upperVec`. -/
theorem upperVec_def (v : Fin 3 → R) : upperVec R v = ⟨0, 0, v, 0⟩ := by rfl

/-- Definitional unfolding of `TauCeti.Octonion.lowerVec`. -/
theorem lowerVec_def (w : Fin 3 → R) : lowerVec R w = ⟨0, 0, 0, w⟩ := by rfl

/-- Top-left scalar coordinate of `upperVec R v`. -/
@[simp, grind =] theorem upperVec_a (v : Fin 3 → R) : (upperVec R v).a = 0 := by rfl

/-- Bottom-right scalar coordinate of `upperVec R v`. -/
@[simp, grind =] theorem upperVec_b (v : Fin 3 → R) : (upperVec R v).b = 0 := by rfl

/-- Top-right vector coordinate of `upperVec R v`. -/
@[simp, grind =] theorem upperVec_v (v : Fin 3 → R) : (upperVec R v).v = v := by rfl

/-- Bottom-left vector coordinate of `upperVec R v`. -/
@[simp, grind =] theorem upperVec_w (v : Fin 3 → R) : (upperVec R v).w = 0 := by rfl

/-- Top-left scalar coordinate of `lowerVec R w`. -/
@[simp, grind =] theorem lowerVec_a (w : Fin 3 → R) : (lowerVec R w).a = 0 := by rfl

/-- Bottom-right scalar coordinate of `lowerVec R w`. -/
@[simp, grind =] theorem lowerVec_b (w : Fin 3 → R) : (lowerVec R w).b = 0 := by rfl

/-- Top-right vector coordinate of `lowerVec R w`. -/
@[simp, grind =] theorem lowerVec_v (w : Fin 3 → R) : (lowerVec R w).v = 0 := by rfl

/-- Bottom-left vector coordinate of `lowerVec R w`. -/
@[simp, grind =] theorem lowerVec_w (w : Fin 3 → R) : (lowerVec R w).w = w := by rfl

/-- The upper Grassmann vector embedding `upperVec R` is injective. -/
theorem upperVec_injective : Function.Injective (upperVec R) :=
  fun _ _ h ↦ congrArg Octonion.v h

/-- The lower Grassmann vector embedding `lowerVec R` is injective. -/
theorem lowerVec_injective : Function.Injective (lowerVec R) :=
  fun _ _ h ↦ congrArg Octonion.w h

/-- An upper Grassmann vector vanishes if and only if its underlying `3`-vector vanishes. -/
@[simp, grind =]
theorem upperVec_eq_zero (v : Fin 3 → R) : upperVec R v = 0 ↔ v = 0 :=
  ⟨fun h ↦ congrArg Octonion.v h, fun h ↦ by simp [h]⟩

/-- A lower Grassmann vector vanishes if and only if its underlying `3`-vector vanishes. -/
@[simp, grind =]
theorem lowerVec_eq_zero (w : Fin 3 → R) : lowerVec R w = 0 ↔ w = 0 :=
  ⟨fun h ↦ congrArg Octonion.w h, fun h ↦ by simp [h]⟩

/-- Octonion conjugation negates every upper Grassmann vector. -/
@[simp, grind =]
theorem conj_upperVec (v : Fin 3 → R) : conj (upperVec R v) = -upperVec R v := by
  ext <;> simp

/-- Octonion conjugation negates every lower Grassmann vector. -/
@[simp, grind =]
theorem conj_lowerVec (w : Fin 3 → R) : conj (lowerVec R w) = -lowerVec R w := by
  ext <;> simp

/-- Every upper Grassmann vector has vanishing octonion trace. -/
@[grind =]
theorem trace_upperVec (v : Fin 3 → R) : trace (upperVec R v) = 0 := by
  simp

/-- Every lower Grassmann vector has vanishing octonion trace. -/
@[grind =]
theorem trace_lowerVec (w : Fin 3 → R) : trace (lowerVec R w) = 0 := by
  simp

/-- Every upper Grassmann vector is isotropic for the octonion norm. -/
@[simp, grind =]
theorem norm_upperVec (v : Fin 3 → R) : norm (upperVec R v) = 0 := by
  simp [norm_def]

/-- Every lower Grassmann vector is isotropic for the octonion norm. -/
@[simp, grind =]
theorem norm_lowerVec (w : Fin 3 → R) : norm (lowerVec R w) = 0 := by
  simp [norm_def]

/-- Every upper Grassmann vector lies in the imaginary submodule `imaginary R`. -/
theorem upperVec_mem_imaginary (v : Fin 3 → R) : upperVec R v ∈ imaginary R :=
  mem_imaginary.mpr (trace_upperVec v)

/-- Every lower Grassmann vector lies in the imaginary submodule `imaginary R`. -/
theorem lowerVec_mem_imaginary (w : Fin 3 → R) : lowerVec R w ∈ imaginary R :=
  mem_imaginary.mpr (trace_lowerVec w)

/-- **Canonical Peirce decomposition**: every split octonion `x : Octonion R` decomposes into its
two diagonal Peirce components and its upper and lower Grassmann vector components. -/
theorem eq_smul_diagIdempotent_add_upperVec_add_lowerVec (x : Octonion R) :
    x = x.a • diagIdempotentOne R + x.b • diagIdempotentTwo R +
      upperVec R x.v + lowerVec R x.w := by
  ext <;> simp

/-- Uniqueness of coefficients in the Peirce decomposition of `Octonion R`. -/
theorem smul_diagIdempotent_add_upperVec_add_lowerVec_eq_iff {a₁ a₂ b₁ b₂ : R}
    {v₁ v₂ w₁ w₂ : Fin 3 → R} :
    a₁ • diagIdempotentOne R + b₁ • diagIdempotentTwo R + upperVec R v₁ + lowerVec R w₁ =
      a₂ • diagIdempotentOne R + b₂ • diagIdempotentTwo R + upperVec R v₂ + lowerVec R w₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg Octonion.a h
    · simpa using congrArg Octonion.b h
    · simpa using congrArg Octonion.v h
    · simpa using congrArg Octonion.w h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-! #### Peirce bimodule action on upper and lower vectors -/

/-- Left Peirce `1`-eigenvalue of upper vectors under `e₁`: `e₁ * upperVec R v = upperVec R v`. -/
@[simp, grind =]
theorem diagIdempotentOne_mul_upperVec (v : Fin 3 → R) :
    diagIdempotentOne R * upperVec R v = upperVec R v := by
  ext <;> simp

/-- Right Peirce `1`-eigenvalue of upper vectors under `e₂`: `upperVec R v * e₂ = upperVec R v`. -/
@[simp, grind =]
theorem upperVec_mul_diagIdempotentTwo (v : Fin 3 → R) :
    upperVec R v * diagIdempotentTwo R = upperVec R v := by
  ext <;> simp

/-- Right Peirce `0`-eigenvalue of upper vectors under `e₁`: `upperVec R v * e₁ = 0`. -/
@[simp, grind =]
theorem upperVec_mul_diagIdempotentOne (v : Fin 3 → R) :
    upperVec R v * diagIdempotentOne R = 0 := by
  ext <;> simp

/-- Left Peirce `0`-eigenvalue of upper vectors under `e₂`: `e₂ * upperVec R v = 0`. -/
@[simp, grind =]
theorem diagIdempotentTwo_mul_upperVec (v : Fin 3 → R) :
    diagIdempotentTwo R * upperVec R v = 0 := by
  ext <;> simp

/-- Left Peirce `1`-eigenvalue of lower vectors under `e₂`: `e₂ * lowerVec R w = lowerVec R w`. -/
@[simp, grind =]
theorem diagIdempotentTwo_mul_lowerVec (w : Fin 3 → R) :
    diagIdempotentTwo R * lowerVec R w = lowerVec R w := by
  ext <;> simp

/-- Right Peirce `1`-eigenvalue of lower vectors under `e₁`: `lowerVec R w * e₁ = lowerVec R w`. -/
@[simp, grind =]
theorem lowerVec_mul_diagIdempotentOne (w : Fin 3 → R) :
    lowerVec R w * diagIdempotentOne R = lowerVec R w := by
  ext <;> simp

/-- Right Peirce `0`-eigenvalue of lower vectors under `e₂`: `lowerVec R w * e₂ = 0`. -/
@[simp, grind =]
theorem lowerVec_mul_diagIdempotentTwo (w : Fin 3 → R) :
    lowerVec R w * diagIdempotentTwo R = 0 := by
  ext <;> simp

/-- Left Peirce `0`-eigenvalue of lower vectors under `e₁`: `e₁ * lowerVec R w = 0`. -/
@[simp, grind =]
theorem diagIdempotentOne_mul_lowerVec (w : Fin 3 → R) :
    diagIdempotentOne R * lowerVec R w = 0 := by
  ext <;> simp

/-- Two-sided Peirce `(1, 1)` projection extracts `x.a • e₁`. -/
theorem diagIdempotentOne_mul_mul_diagIdempotentOne (x : Octonion R) :
    diagIdempotentOne R * (x * diagIdempotentOne R) = x.a • diagIdempotentOne R := by
  ext <;> simp

/-- Two-sided Peirce `(2, 2)` projection extracts `x.b • e₂`. -/
theorem diagIdempotentTwo_mul_mul_diagIdempotentTwo (x : Octonion R) :
    diagIdempotentTwo R * (x * diagIdempotentTwo R) = x.b • diagIdempotentTwo R := by
  ext <;> simp

/-- Two-sided Peirce `(1, 2)` projection extracts `upperVec R x.v`. -/
theorem diagIdempotentOne_mul_mul_diagIdempotentTwo (x : Octonion R) :
    diagIdempotentOne R * (x * diagIdempotentTwo R) = upperVec R x.v := by
  ext <;> simp

/-- Two-sided Peirce `(2, 1)` projection extracts `lowerVec R x.w`. -/
theorem diagIdempotentTwo_mul_mul_diagIdempotentOne (x : Octonion R) :
    diagIdempotentTwo R * (x * diagIdempotentOne R) = lowerVec R x.w := by
  ext <;> simp

/-! #### Grassmann exterior and Clifford-type pairing rules -/

/-- **Upper Grassmann exterior product**: two upper vectors multiply to the lower vector of their
three-dimensional cross product `u ⨯₃ v`. -/
@[simp, grind =]
theorem upperVec_mul_upperVec (u v : Fin 3 → R) :
    upperVec R u * upperVec R v = lowerVec R (u ⨯₃ v) := by
  ext <;> simp

/-- **Lower Grassmann exterior product**: two lower vectors multiply to the negated upper vector of
their three-dimensional cross product `u ⨯₃ v`. -/
@[simp, grind =]
theorem lowerVec_mul_lowerVec (u v : Fin 3 → R) :
    lowerVec R u * lowerVec R v = -upperVec R (u ⨯₃ v) := by
  ext <;> simp

/-- **Upper-lower inner pairing**: multiplying an upper vector `u` by a lower vector `w` yields
`(u ⬝ᵥ w) • e₁`. -/
@[simp, grind =]
theorem upperVec_mul_lowerVec (u w : Fin 3 → R) :
    upperVec R u * lowerVec R w = (u ⬝ᵥ w) • diagIdempotentOne R := by
  ext <;> simp

/-- **Lower-upper inner pairing**: multiplying a lower vector `w` by an upper vector `u` yields
`(w ⬝ᵥ u) • e₂`. -/
@[simp, grind =]
theorem lowerVec_mul_upperVec (w u : Fin 3 → R) :
    lowerVec R w * upperVec R u = (w ⬝ᵥ u) • diagIdempotentTwo R := by
  ext <;> simp

/-- Every upper Grassmann vector squares to zero: `upperVec R u * upperVec R u = 0`. -/
@[grind =]
theorem upperVec_mul_self (u : Fin 3 → R) : upperVec R u * upperVec R u = 0 := by
  simp

/-- Every lower Grassmann vector squares to zero: `lowerVec R w * lowerVec R w = 0`. -/
@[grind =]
theorem lowerVec_mul_self (w : Fin 3 → R) : lowerVec R w * lowerVec R w = 0 := by
  simp

/-- **Clifford anticommutativity between upper and lower vectors**:
`upperVec R u * lowerVec R w + lowerVec R w * upperVec R u = (u ⬝ᵥ w) • 1`. -/
theorem upperVec_mul_lowerVec_add_lowerVec_mul_upperVec (u w : Fin 3 → R) :
    upperVec R u * lowerVec R w + lowerVec R w * upperVec R u = (u ⬝ᵥ w) • 1 := by
  rw [upperVec_mul_lowerVec, lowerVec_mul_upperVec, dotProduct_comm w u, ← smul_add,
    diagIdempotentOne_add_diagIdempotentTwo]

/-- Polarized norm pairing between an upper vector and a lower vector is `-(u ⬝ᵥ w)`. -/
theorem polar_upperVec_lowerVec (u w : Fin 3 → R) :
    QuadraticMap.polar (normQuadraticForm R) (upperVec R u) (lowerVec R w) = -(u ⬝ᵥ w) := by
  simp [polar_normQuadraticForm]

end PeirceGrading

/-! ### 3. Associator, nuclei, and commutative-associative center -/

section AssociatorAndNuclei

variable {R : Type*} [CommRing R]

/-- Every associator `[x, y, z] = (x * y) * z - x * (y * z)` in `Octonion R` has vanishing trace. -/
@[grind =]
theorem trace_associator (x y z : Octonion R) : trace (associator x y z) = 0 := by
  rw [associator_apply, map_sub, trace_mul_assoc, sub_self]

/-- Every associator in `Octonion R` lies in the imaginary submodule `imaginary R`. -/
theorem associator_mem_imaginary (x y z : Octonion R) : associator x y z ∈ imaginary R :=
  mem_imaginary.mpr (trace_associator x y z)

/-- Octonion conjugation negates every associator: `conj [x, y, z] = -[x, y, z]`. -/
@[simp, grind =]
theorem conj_associator (x y z : Octonion R) : conj (associator x y z) = -associator x y z :=
  mem_imaginary_iff_conj_eq_neg.mp (associator_mem_imaginary x y z)

/-- **Commutative center of `Octonion R`**: an octonion `c` commutes with all elements of
`Octonion R` if and only if `c` is an `R`-scalar multiple of `1`. -/
theorem forall_mul_comm_iff_exists_eq_smul_one {c : Octonion R} :
    (∀ x : Octonion R, c * x = x * c) ↔ ∃ r : R, c = r • 1 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have he₁ := hc (diagIdempotentOne R)
    have hv : c.v = 0 := by simpa using (congrArg Octonion.v he₁).symm
    have hw : c.w = 0 := by simpa using congrArg Octonion.w he₁
    have hu := congrArg (fun z : Octonion R ↦ z.v 0) (hc (upperVec R ![1, 0, 0]))
    have hab : c.a = c.b := by simpa [hv, hw] using hu
    refine ⟨c.a, Octonion.ext ?_ ?_ ?_ ?_⟩
    · simp
    · simp [hab]
    · simp [hv]
    · simp [hw]
  · rintro ⟨r, rfl⟩ x
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- **Middle nucleus of `Octonion R`**: over any commutative ring `R`, `c` lies in
`NonAssocRing.middleNucleus (Octonion R)` if and only if `c` is a scalar multiple of `1`. -/
theorem mem_middleNucleus_iff (c : Octonion R) :
    c ∈ NonAssocRing.middleNucleus (Octonion R) ↔ ∃ r : R, c = r • 1 := by
  refine ⟨fun hc ↦ forall_mul_mul_eq_iff_exists_eq_smul_one.mp
    (NonAssocRing.mem_middleNucleus_iff_mul_assoc.mp hc), ?_⟩
  rintro ⟨r, rfl⟩
  exact NonAssocRing.smul_mem_middleNucleus r NonAssocRing.one_mem_middleNucleus

/-- **Left nucleus of `Octonion R`**: over any commutative ring `R`, `c` lies in
`NonAssocRing.leftNucleus (Octonion R)` if and only if `c` is a scalar multiple of `1`. -/
theorem mem_leftNucleus_iff (c : Octonion R) :
    c ∈ NonAssocRing.leftNucleus (Octonion R) ↔ ∃ r : R, c = r • 1 := by
  rw [NonAssocRing.leftNucleus_eq_middleNucleus, mem_middleNucleus_iff]

/-- **Right nucleus of `Octonion R`**: over any commutative ring `R`, `c` lies in
`NonAssocRing.rightNucleus (Octonion R)` if and only if `c` is a scalar multiple of `1`. -/
theorem mem_rightNucleus_iff (c : Octonion R) :
    c ∈ NonAssocRing.rightNucleus (Octonion R) ↔ ∃ r : R, c = r • 1 := by
  rw [← NonAssocRing.middleNucleus_eq_rightNucleus, mem_middleNucleus_iff]

/-- **Total nucleus of `Octonion R`**: over any commutative ring `R`, `c` lies in
`NonAssocRing.nucleus (Octonion R)` if and only if `c` is a scalar multiple of `1`. -/
theorem mem_nucleus_iff (c : Octonion R) :
    c ∈ NonAssocRing.nucleus (Octonion R) ↔ ∃ r : R, c = r • 1 := by
  rw [← NonAssocRing.middleNucleus_eq_nucleus, mem_middleNucleus_iff]

/-- **Commutative-associative center of `Octonion R`**: over any commutative ring `R`, `c` lies in
`NonAssocRing.assocCenter (Octonion R)` if and only if `c` is a scalar multiple of `1`. -/
theorem mem_assocCenter_iff (c : Octonion R) :
    c ∈ NonAssocRing.assocCenter (Octonion R) ↔ ∃ r : R, c = r • 1 := by
  refine ⟨fun hc ↦ (mem_nucleus_iff c).mp (NonAssocRing.assocCenter_le_nucleus hc), ?_⟩
  rintro ⟨r, rfl⟩
  exact NonAssocRing.smul_mem_assocCenter r NonAssocRing.one_mem_assocCenter

/-- The total nucleus subalgebra of `Octonion R` equals the `R`-span of `1` as a submodule. -/
theorem toSubmodule_nucleusSubalgebra :
    (NonAssocRing.nucleusSubalgebra R (Octonion R)).toSubmodule = Submodule.span R {1} := by
  ext c
  rw [NonUnitalSubalgebra.mem_toSubmodule, NonAssocRing.mem_nucleusSubalgebra_iff,
    mem_nucleus_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- The commutative-associative center subalgebra of `Octonion R` equals the `R`-span of `1` as a
submodule. -/
theorem toSubmodule_assocCenterSubalgebra :
    (NonAssocRing.assocCenterSubalgebra R (Octonion R)).toSubmodule = Submodule.span R {1} := by
  ext c
  rw [NonUnitalSubalgebra.mem_toSubmodule, NonAssocRing.mem_assocCenterSubalgebra_iff,
    mem_assocCenter_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

end AssociatorAndNuclei

/-! ### 4. Invertibility, norm units, explicit inverses, and zero divisors -/

section Invertibility

variable {R : Type*} [CommRing R]

/-- Left multiplication by `conj x` followed by `x` scales by `norm x`:
`x * (conj x * y) = norm x • y`. -/
@[simp, grind =]
theorem mul_conj_mul (x y : Octonion R) : x * (conj x * y) = norm x • y := by
  simpa only [conj_conj, norm_conj] using conj_mul_mul (conj x) y

/-- Right multiplication by `conj y` followed by `y` scales by `norm y`:
`(x * conj y) * y = norm y • x`. -/
@[simp, grind =]
theorem mul_conj_mul_right (x y : Octonion R) : x * conj y * y = norm y • x := by
  simpa only [conj_conj, norm_conj] using mul_mul_conj x (conj y)

/-- An octonion `x : Octonion R` is an *octonion unit* (`IsOctonionUnit x`) if it admits a
two-sided multiplicative inverse `y : Octonion R` with `x * y = 1` and `y * x = 1`. -/
def IsOctonionUnit (x : Octonion R) : Prop :=
  ∃ y : Octonion R, x * y = 1 ∧ y * x = 1

/-- Definitional unfolding of `TauCeti.Octonion.IsOctonionUnit`. -/
theorem isOctonionUnit_def (x : Octonion R) :
    IsOctonionUnit x = ∃ y : Octonion R, x * y = 1 ∧ y * x = 1 := by rfl

/-- Equivalence unfolding `IsOctonionUnit x` to existence of a two-sided inverse. -/
@[simp, grind =]
theorem isOctonionUnit_iff {x : Octonion R} :
    IsOctonionUnit x ↔ ∃ y : Octonion R, x * y = 1 ∧ y * x = 1 := Iff.rfl

/-- Explicit inverse `(↑h.unit⁻¹ : R) • conj x` of an octonion `x : Octonion R` whose norm is a
unit in `R`. -/
noncomputable def invOfUnitNorm (x : Octonion R) (h : IsUnit (norm x)) : Octonion R :=
  (↑h.unit⁻¹ : R) • conj x

/-- Definitional formula for `TauCeti.Octonion.invOfUnitNorm`. -/
theorem invOfUnitNorm_def (x : Octonion R) (h : IsUnit (norm x)) :
    invOfUnitNorm x h = (↑h.unit⁻¹ : R) • conj x := by rfl

/-- Top-left scalar coordinate of `invOfUnitNorm x h`. -/
@[simp, grind =]
theorem invOfUnitNorm_a (x : Octonion R) (h : IsUnit (norm x)) :
    (invOfUnitNorm x h).a = (↑h.unit⁻¹ : R) * x.b := by simp [invOfUnitNorm_def]

/-- Bottom-right scalar coordinate of `invOfUnitNorm x h`. -/
@[simp, grind =]
theorem invOfUnitNorm_b (x : Octonion R) (h : IsUnit (norm x)) :
    (invOfUnitNorm x h).b = (↑h.unit⁻¹ : R) * x.a := by simp [invOfUnitNorm_def]

/-- Top-right vector coordinate of `invOfUnitNorm x h`. -/
@[simp, grind =]
theorem invOfUnitNorm_v (x : Octonion R) (h : IsUnit (norm x)) :
    (invOfUnitNorm x h).v = -((↑h.unit⁻¹ : R) • x.v) := by
  simp [invOfUnitNorm_def]

/-- Bottom-left vector coordinate of `invOfUnitNorm x h`. -/
@[simp, grind =]
theorem invOfUnitNorm_w (x : Octonion R) (h : IsUnit (norm x)) :
    (invOfUnitNorm x h).w = -((↑h.unit⁻¹ : R) • x.w) := by
  simp [invOfUnitNorm_def]

/-- Right inverse identity `x * invOfUnitNorm x h = 1`. -/
@[simp, grind =]
theorem mul_invOfUnitNorm (x : Octonion R) (h : IsUnit (norm x)) :
    x * invOfUnitNorm x h = 1 := by
  rw [invOfUnitNorm_def, mul_smul_comm, self_mul_conj, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Left inverse identity `invOfUnitNorm x h * x = 1`. -/
@[simp, grind =]
theorem invOfUnitNorm_mul (x : Octonion R) (h : IsUnit (norm x)) :
    invOfUnitNorm x h * x = 1 := by
  rw [invOfUnitNorm_def, smul_mul_assoc, conj_mul_self, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Left Moufang cancellation `x * (invOfUnitNorm x h * y) = y`. -/
@[simp, grind =]
theorem mul_invOfUnitNorm_cancel_left (x : Octonion R) (h : IsUnit (norm x)) (y : Octonion R) :
    x * (invOfUnitNorm x h * y) = y := by
  rw [invOfUnitNorm_def, smul_mul_assoc, mul_smul_comm, mul_conj_mul, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- Left Moufang cancellation `invOfUnitNorm x h * (x * y) = y`. -/
@[simp, grind =]
theorem invOfUnitNorm_mul_cancel_left (x : Octonion R) (h : IsUnit (norm x)) (y : Octonion R) :
    invOfUnitNorm x h * (x * y) = y := by
  rw [invOfUnitNorm_def, smul_mul_assoc, conj_mul_mul, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Right Moufang cancellation `(y * x) * invOfUnitNorm x h = y`. -/
@[simp, grind =]
theorem mul_invOfUnitNorm_cancel_right (x : Octonion R) (h : IsUnit (norm x)) (y : Octonion R) :
    y * x * invOfUnitNorm x h = y := by
  rw [invOfUnitNorm_def, mul_smul_comm, mul_mul_conj, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Right Moufang cancellation `(y * invOfUnitNorm x h) * x = y`. -/
@[simp, grind =]
theorem invOfUnitNorm_mul_cancel_right (x : Octonion R) (h : IsUnit (norm x)) (y : Octonion R) :
    y * invOfUnitNorm x h * x = y := by
  rw [invOfUnitNorm_def, mul_smul_comm, smul_mul_assoc, mul_conj_mul_right, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- The norm of `invOfUnitNorm x h` is the inverse `(↑h.unit⁻¹ : R)` of `norm x`. -/
@[simp, grind =]
theorem norm_invOfUnitNorm (x : Octonion R) (h : IsUnit (norm x)) :
    norm (invOfUnitNorm x h) = (↑h.unit⁻¹ : R) := by
  rw [invOfUnitNorm_def, norm_smul, norm_conj, sq, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The trace of `invOfUnitNorm x h` is `(↑h.unit⁻¹ : R) * trace x`. -/
@[grind =]
theorem trace_invOfUnitNorm (x : Octonion R) (h : IsUnit (norm x)) :
    trace (invOfUnitNorm x h) = (↑h.unit⁻¹ : R) * trace x := by
  rw [invOfUnitNorm_def, _root_.map_smul, trace_conj, smul_eq_mul]

/-- Conjugating `invOfUnitNorm x h` yields `(↑h.unit⁻¹ : R) • x`. -/
@[simp, grind =]
theorem conj_invOfUnitNorm (x : Octonion R) (h : IsUnit (norm x)) :
    conj (invOfUnitNorm x h) = (↑h.unit⁻¹ : R) • x := by
  rw [invOfUnitNorm_def, _root_.map_smul, conj_conj]

/-- Conjugation commutes with `invOfUnitNorm`: the inverse of `conj x` equals
`conj (invOfUnitNorm x h)`. -/
theorem invOfUnitNorm_conj (x : Octonion R) (h : IsUnit (norm x)) :
    invOfUnitNorm (conj x) ((norm_conj x).symm ▸ h) = conj (invOfUnitNorm x h) := by
  have hunit : ((norm_conj x).symm ▸ h).unit = h.unit := by
    ext
    simp
  rw [invOfUnitNorm_def, hunit, conj_conj, conj_invOfUnitNorm]

/-- Uniqueness of right inverses: if `IsUnit (norm x)` and `x * y = 1`, then
`y = invOfUnitNorm x h`. -/
theorem eq_invOfUnitNorm_of_mul_eq_one {x y : Octonion R} (h : IsUnit (norm x)) (hxy : x * y = 1) :
    y = invOfUnitNorm x h := by
  rw [← invOfUnitNorm_mul_cancel_left x h y, hxy, mul_one]

/-- Uniqueness of left inverses: if `IsUnit (norm x)` and `y * x = 1`, then
`y = invOfUnitNorm x h`. -/
theorem eq_invOfUnitNorm_of_mul_eq_one_left {x y : Octonion R} (h : IsUnit (norm x))
    (hyx : y * x = 1) : y = invOfUnitNorm x h := by
  rw [← mul_invOfUnitNorm_cancel_right x h y, hyx, one_mul]

/-- Any right-invertible octonion has unit norm. -/
theorem isUnit_norm_of_mul_eq_one {x y : Octonion R} (hxy : x * y = 1) : IsUnit (norm x) :=
  IsUnit.of_mul_eq_one (norm y) (by rw [← norm_mul, hxy, norm_one])

/-- Any left-invertible octonion has unit norm. -/
theorem isUnit_norm_of_mul_eq_one_left {x y : Octonion R} (hyx : y * x = 1) : IsUnit (norm x) :=
  IsUnit.of_mul_eq_one_right (norm y) (by rw [← norm_mul, hyx, norm_one])

/-- **Norm-unit invertibility criterion**: an octonion `x : Octonion R` over any commutative ring
`R` is invertible if and only if its quadratic norm `norm x` is a unit in `R`. -/
theorem isOctonionUnit_iff_isUnit_norm (x : Octonion R) :
    IsOctonionUnit x ↔ IsUnit (norm x) :=
  ⟨fun ⟨_, hxy, _⟩ ↦ isUnit_norm_of_mul_eq_one hxy,
    fun h ↦ ⟨invOfUnitNorm x h, mul_invOfUnitNorm x h, invOfUnitNorm_mul x h⟩⟩

/-- One-sided right invertibility in `Octonion R` is equivalent to two-sided invertibility. -/
theorem isOctonionUnit_iff_exists_mul_eq_one (x : Octonion R) :
    IsOctonionUnit x ↔ ∃ y : Octonion R, x * y = 1 :=
  ⟨fun ⟨y, hxy, _⟩ ↦ ⟨y, hxy⟩,
    fun ⟨_, hxy⟩ ↦ (isOctonionUnit_iff_isUnit_norm x).mpr (isUnit_norm_of_mul_eq_one hxy)⟩

/-- One-sided left invertibility in `Octonion R` is equivalent to two-sided invertibility. -/
theorem isOctonionUnit_iff_exists_mul_eq_one_left (x : Octonion R) :
    IsOctonionUnit x ↔ ∃ y : Octonion R, y * x = 1 :=
  ⟨fun ⟨y, _, hyx⟩ ↦ ⟨y, hyx⟩,
    fun ⟨_, hyx⟩ ↦ (isOctonionUnit_iff_isUnit_norm x).mpr (isUnit_norm_of_mul_eq_one_left hyx)⟩

/-- The multiplicative identity `1 : Octonion R` is an octonion unit. -/
theorem isOctonionUnit_one : IsOctonionUnit (1 : Octonion R) :=
  ⟨1, mul_one 1, one_mul 1⟩

/-- Octonion invertibility is preserved under conjugation. -/
theorem isOctonionUnit_conj_iff (x : Octonion R) :
    IsOctonionUnit (conj x) ↔ IsOctonionUnit x := by
  rw [isOctonionUnit_iff_isUnit_norm, isOctonionUnit_iff_isUnit_norm, norm_conj]

/-- Octonion invertibility is preserved under negation. -/
theorem isOctonionUnit_neg_iff (x : Octonion R) :
    IsOctonionUnit (-x) ↔ IsOctonionUnit x := by
  rw [isOctonionUnit_iff_isUnit_norm, isOctonionUnit_iff_isUnit_norm, norm_neg]

/-- Multiplicativity of octonion invertibility: `x * y` is an octonion unit if and only if both `x`
and `y` are octonion units. -/
theorem isOctonionUnit_mul_iff (x y : Octonion R) :
    IsOctonionUnit (x * y) ↔ IsOctonionUnit x ∧ IsOctonionUnit y := by
  rw [isOctonionUnit_iff_isUnit_norm, isOctonionUnit_iff_isUnit_norm,
    isOctonionUnit_iff_isUnit_norm, norm_mul, IsUnit.mul_iff]

/-- The product of two octonion units is an octonion unit. -/
theorem IsOctonionUnit.mul {x y : Octonion R} (hx : IsOctonionUnit x) (hy : IsOctonionUnit y) :
    IsOctonionUnit (x * y) :=
  (isOctonionUnit_mul_iff x y).mpr ⟨hx, hy⟩

/-- The conjugate of an octonion unit is an octonion unit. -/
theorem IsOctonionUnit.conj {x : Octonion R} (hx : IsOctonionUnit x) :
    IsOctonionUnit (conj x) :=
  (isOctonionUnit_conj_iff x).mpr hx

/-- Positive non-vacuity witness for `IsOctonionUnit` over any commutative ring `R`. -/
theorem exists_isOctonionUnit : ∃ x : Octonion R, IsOctonionUnit x :=
  ⟨1, isOctonionUnit_one⟩

end Invertibility

section ZeroDivisorsAndWitnesses

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring `R`, `0 : Octonion R` is not an octonion unit. -/
theorem not_isOctonionUnit_zero : ¬ IsOctonionUnit (0 : Octonion R) := by
  rw [isOctonionUnit_iff_isUnit_norm, norm_zero]
  exact not_isUnit_zero

/-- Over a nontrivial commutative ring `R`, the upper Peirce idempotent `e₁` is not an octonion
unit. -/
theorem not_isOctonionUnit_diagIdempotentOne : ¬ IsOctonionUnit (diagIdempotentOne R) := by
  rw [isOctonionUnit_iff_isUnit_norm, norm_diagIdempotentOne]
  exact not_isUnit_zero

/-- Over a nontrivial commutative ring `R`, the lower Peirce idempotent `e₂` is not an octonion
unit. -/
theorem not_isOctonionUnit_diagIdempotentTwo : ¬ IsOctonionUnit (diagIdempotentTwo R) := by
  rw [isOctonionUnit_iff_isUnit_norm, norm_diagIdempotentTwo]
  exact not_isUnit_zero

/-- Over a nontrivial commutative ring `R`, no upper Grassmann vector is an octonion unit. -/
theorem not_isOctonionUnit_upperVec (v : Fin 3 → R) : ¬ IsOctonionUnit (upperVec R v) := by
  rw [isOctonionUnit_iff_isUnit_norm, norm_upperVec]
  exact not_isUnit_zero

/-- Over a nontrivial commutative ring `R`, no lower Grassmann vector is an octonion unit. -/
theorem not_isOctonionUnit_lowerVec (w : Fin 3 → R) : ¬ IsOctonionUnit (lowerVec R w) := by
  rw [isOctonionUnit_iff_isUnit_norm, norm_lowerVec]
  exact not_isUnit_zero

/-- Negative non-tautology witness for `IsOctonionUnit` over any nontrivial commutative ring `R`:
there exists a nonzero element that is not an octonion unit. -/
theorem exists_ne_zero_and_not_isOctonionUnit :
    ∃ x : Octonion R, x ≠ 0 ∧ ¬ IsOctonionUnit x :=
  ⟨diagIdempotentOne R, diagIdempotentOne_ne_zero, not_isOctonionUnit_diagIdempotentOne⟩

/-- **Zero divisors in `Octonion R`**: over every nontrivial commutative ring `R`, `Octonion R`
contains nonzero orthogonal elements whose product is `0`. -/
theorem exists_zero_divisors : ∃ x y : Octonion R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨diagIdempotentOne R, diagIdempotentTwo R, diagIdempotentOne_ne_zero, diagIdempotentTwo_ne_zero,
    diagIdempotentOne_mul_diagIdempotentTwo⟩

/-- **Nonzero square-zero elements in `Octonion R`**: over every nontrivial commutative ring `R`,
`Octonion R` contains a nonzero element `x` satisfying `x * x = 0`. -/
theorem exists_ne_zero_and_mul_self_eq_zero : ∃ x : Octonion R, x ≠ 0 ∧ x * x = 0 := by
  refine ⟨upperVec R ![1, 0, 0], ?_, upperVec_mul_self ![1, 0, 0]⟩
  rw [ne_eq, upperVec_eq_zero]
  intro h
  have h0 : (1 : R) = 0 := by simpa using congrFun h 0
  exact one_ne_zero h0

/-- Over every nontrivial commutative ring `R`, Zorn's split octonion algebra `Octonion R` fails
`NoZeroDivisors`. -/
theorem not_noZeroDivisors : ¬ NoZeroDivisors (Octonion R) := by
  intro h
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_zero_divisors (R := R)
  exact (eq_zero_or_eq_zero_of_mul_eq_zero hxy).elim hx hy

end ZeroDivisorsAndWitnesses

end TauCeti.Octonion

end
