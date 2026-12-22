module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Lie.Classical

/-!
# Homological Odd Elements, Exact BRST Identities, and Odd-Tangent Lie Superalgebras

Characteristic-free theory of homological odd elements (odd square-zero adjoint elements / BRST
charges) in Lie superalgebras over commutative rings, their cycle and boundary substructures,
exact BRST commutator identities for odd primitives, characteristic-`2` and central-extension
sharpness witnesses, and the odd-tangent (Takiff) and BRST-extended odd-tangent Lie superalgebras
associated to an arbitrary Lie algebra.

## Main declarations

- Homological odd elements and self-superbracket characterizations:
  `LieSuperalgebra.IsHomologicalOdd`, `LieSuperalgebra.isHomologicalOdd_iff`,
  `LieSuperalgebra.IsHomologicalOdd.mem_one`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_self_eq_zero`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_bracket_self`,
  `LieSuperalgebra.IsHomologicalOdd.comp_bracket_self`,
  `LieSuperalgebra.two_smul_bracket_bracket_of_mem_one`,
  `LieSuperalgebra.bracket_bracket_self_eq_zero_iff_mem_centerSubmodule`,
  `LieSuperalgebra.isHomologicalOdd_of_bracket_self_eq_zero`,
  `LieSuperalgebra.isHomologicalOdd_iff_bracket_self_eq_zero`,
  `LieSuperalgebra.ofGradedAlgebra_bracket_self_of_mem_one`,
  `LieSuperalgebra.ofGradedAlgebra_bracket_bracket_of_mem_one`,
  `LieSuperalgebra.isHomologicalOdd_ofGradedAlgebra_of_sq_eq_zero`.
- Matrix index-parity superalgebras and sharpness witnesses:
  `LieSuperalgebra.matrixParityGrading`, `LieSuperalgebra.instGradedAlgebraMatrixParityGrading`,
  `LieSuperalgebra.block21Parity`, `LieSuperalgebra.charTwoCounterexampleQ`,
  `LieSuperalgebra.exists_mem_one_bracket_self_eq_zero_not_isHomologicalOdd_zmod2`,
  `LieSuperalgebra.superHeisenbergLieSuperalgebra`,
  `LieSuperalgebra.superHeisenberg_ad_sq_eq_zero_and_bracket_self_ne_zero`.
- Cycles, boundaries, and exact BRST commutator identities:
  `LieSuperalgebra.IsHomologicalOdd.isLieSuperderivation_bracket`,
  `LieSuperalgebra.homologicalCycles`, `LieSuperalgebra.homologicalBoundaries`,
  `LieSuperalgebra.IsHomologicalOdd.homologicalBoundaries_le_homologicalCycles`,
  `LieSuperalgebra.IsHomologicalOdd.isGradedSubmodule_homologicalCycles`,
  `LieSuperalgebra.IsHomologicalOdd.isGradedSubmodule_homologicalBoundaries`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_mem_homologicalCycles`,
  `LieSuperalgebra.IsHomologicalOdd.cyclesLieSuperalgebra`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_mem_homologicalBoundaries_of_mem_cycles_left`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_mem_homologicalBoundaries_of_mem_cycles_right`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_mem_zero`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_self_right_eq_zero`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_exact_exact`,
  `LieSuperalgebra.IsHomologicalOdd.bracket_exact_exact_eq_neg`.
- Odd-tangent (Takiff) and BRST-extended odd-tangent Lie superalgebras:
  `LieSuperalgebra.oddTangentLieSuperalgebra`, `LieSuperalgebra.oddTangentBRSTLieSuperalgebra`,
  `LieSuperalgebra.brstCharge`, `LieSuperalgebra.isHomologicalOdd_brstCharge`,
  `LieSuperalgebra.oddTangentBRST_bracket_brstCharge_odd`,
  `LieSuperalgebra.homologicalBoundaries_brstCharge_eq_zero`,
  `LieSuperalgebra.oddTangentBRST_bracket_exact_exact_ne_pos_of_lie_ne_zero`,
  `LieSuperalgebra.oddTangentBRST_sign_sensitive_matrix_rat`,
  `LieSuperalgebra.oddTangentBRST_sign_sensitive_sl2_rat`.

## References

* Pavel Drozdov, Taro Kimura, *Structure of deformed $w_{1+\infty}$ symmetry and topological
  generalization in Celestial CFT*, arXiv:2306.11693 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieSuperalgebra

open Superalgebra

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;> decide

private lemma zmod2_add_cancel_mid (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;>
    rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rcases eq_zero_or_eq_one c with rfl | rfl <;> decide

private lemma eq_zero_of_two_smul_eq_zero {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (h : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, h, smul_zero]

private lemma map_units_smul_hom {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Homological odd elements and self-superbracket characterizations -/

section HomologicalOdd
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- An element `Q : L` of a Lie superalgebra `(L, ℒ)` is a homological odd element (or BRST charge)
if `Q ∈ ℒ 1`, `[Q, Q] = 0`, and `[Q, [Q, x]] = 0` for every `x : L`. -/
def IsHomologicalOdd (Q : L) : Prop :=
  Q ∈ ℒ 1 ∧ bracket ℒ Q Q = 0 ∧ ∀ x : L, bracket ℒ Q (bracket ℒ Q x) = 0

theorem isHomologicalOdd_def (Q : L) :
    IsHomologicalOdd ℒ Q =
      (Q ∈ ℒ 1 ∧ bracket ℒ Q Q = 0 ∧ ∀ x : L, bracket ℒ Q (bracket ℒ Q x) = 0) := rfl

@[simp, grind =] theorem isHomologicalOdd_iff {Q : L} :
    IsHomologicalOdd ℒ Q ↔
      Q ∈ ℒ 1 ∧ bracket ℒ Q Q = 0 ∧ ∀ x : L, bracket ℒ Q (bracket ℒ Q x) = 0 := Iff.rfl

/-- Zero is a homological odd element in every Lie superalgebra. -/
theorem isHomologicalOdd_zero : IsHomologicalOdd ℒ 0 :=
  ⟨zero_mem _, by simp, fun _ ↦ by simp⟩

end HomologicalOdd

section HomologicalOddDot
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {Q : L}

/-- A homological odd element belongs to the odd submodule `ℒ 1`. -/
theorem IsHomologicalOdd.mem_one (hQ : IsHomologicalOdd ℒ Q) : Q ∈ ℒ 1 := hQ.1

/-- A homological odd element has vanishing self-superbracket `[Q, Q] = 0`. -/
theorem IsHomologicalOdd.bracket_self_eq_zero (hQ : IsHomologicalOdd ℒ Q) :
    bracket ℒ Q Q = 0 := hQ.2.1

/-- Pointwise square-zero adjoint identity `[Q, [Q, x]] = 0` for a homological odd element `Q`. -/
theorem IsHomologicalOdd.bracket_bracket_self (hQ : IsHomologicalOdd ℒ Q) (x : L) :
    bracket ℒ Q (bracket ℒ Q x) = 0 := hQ.2.2 x

/-- Operator square-zero identity `ad_Q ∘ₗ ad_Q = 0` for a homological odd element `Q`. -/
theorem IsHomologicalOdd.comp_bracket_self (hQ : IsHomologicalOdd ℒ Q) :
    (bracket ℒ Q).comp (bracket ℒ Q) = 0 := LinearMap.ext fun x ↦ hQ.bracket_bracket_self x

/-- Negation preserves `IsHomologicalOdd`. -/
theorem IsHomologicalOdd.neg (hQ : IsHomologicalOdd ℒ Q) : IsHomologicalOdd ℒ (-Q) :=
  ⟨neg_mem hQ.mem_one, by simp [hQ.bracket_self_eq_zero],
    fun x ↦ by simp [hQ.bracket_bracket_self x]⟩

/-- Scalar multiplication by `r : R` preserves `IsHomologicalOdd`. -/
theorem IsHomologicalOdd.smul (hQ : IsHomologicalOdd ℒ Q) (r : R) : IsHomologicalOdd ℒ (r • Q) :=
  ⟨Submodule.smul_mem _ r hQ.mem_one, by simp [hQ.bracket_self_eq_zero],
    fun x ↦ by simp [hQ.bracket_bracket_self x]⟩

end HomologicalOddDot

section SelfBracketCharacterization
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- For every odd element `Q ∈ ℒ 1` and `x : L`, `[[Q, Q], x] = (2 : R) • [Q, [Q, x]]`. -/
theorem two_smul_bracket_bracket_of_mem_one {Q : L} (hQ : Q ∈ ℒ 1) (x : L) :
    bracket ℒ (bracket ℒ Q Q) x = (2 : R) • bracket ℒ Q (bracket ℒ Q x) := by
  rw [bracket_bracket_left ℒ x hQ hQ, koszulSign_one_one, Units.neg_smul, one_smul,
    sub_neg_eq_add, two_smul]

/-- When `2` is invertible in `R` and `Q ∈ ℒ 1`, the adjoint square-zero condition
`∀ x, [Q, [Q, x]] = 0` is equivalent to `[Q, Q] ∈ centerSubmodule ℒ`. -/
theorem bracket_bracket_self_eq_zero_iff_mem_centerSubmodule [Invertible (2 : R)] {Q : L}
    (hQ : Q ∈ ℒ 1) :
    (∀ x : L, bracket ℒ Q (bracket ℒ Q x) = 0) ↔ bracket ℒ Q Q ∈ centerSubmodule ℒ := by
  rw [mem_centerSubmodule_iff]
  refine ⟨fun h x ↦ by rw [two_smul_bracket_bracket_of_mem_one ℒ hQ x, h x, smul_zero],
    fun h x ↦ eq_zero_of_two_smul_eq_zero (R := R) ?_⟩
  rw [← two_smul_bracket_bracket_of_mem_one ℒ hQ x, h x]

/-- When `2` is invertible in `R`, any `Q ∈ ℒ 1` with `[Q, Q] = 0` is homological. -/
theorem isHomologicalOdd_of_bracket_self_eq_zero [Invertible (2 : R)] {Q : L}
    (hQ : Q ∈ ℒ 1) (hQQ : bracket ℒ Q Q = 0) : IsHomologicalOdd ℒ Q :=
  ⟨hQ, hQQ, (bracket_bracket_self_eq_zero_iff_mem_centerSubmodule ℒ hQ).mpr
    (hQQ ▸ zero_mem (centerSubmodule ℒ))⟩

/-- When `2` is invertible in `R`, `IsHomologicalOdd ℒ Q` is equivalent to
`Q ∈ ℒ 1 ∧ bracket ℒ Q Q = 0`. -/
theorem isHomologicalOdd_iff_bracket_self_eq_zero [Invertible (2 : R)] {Q : L} :
    IsHomologicalOdd ℒ Q ↔ Q ∈ ℒ 1 ∧ bracket ℒ Q Q = 0 :=
  ⟨fun h ↦ ⟨h.mem_one, h.bracket_self_eq_zero⟩,
    fun ⟨hQ, hQQ⟩ ↦ isHomologicalOdd_of_bracket_self_eq_zero ℒ hQ hQQ⟩

end SelfBracketCharacterization

section AssociativeSquareZero
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- In `ofGradedAlgebra 𝒜`, the self-superbracket of `Q ∈ 𝒜 1` equals `(2 : R) • (Q * Q)`. -/
theorem ofGradedAlgebra_bracket_self_of_mem_one {Q : A} (hQ : Q ∈ 𝒜 1) :
    (ofGradedAlgebra 𝒜).bracket Q Q = (2 : R) • (Q * Q) := by
  rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hQ hQ, supercommutator_one_one, ← two_smul R (Q * Q)]

/-- In `ofGradedAlgebra 𝒜`, iterating the adjoint superbracket of `Q ∈ 𝒜 1` equals the ordinary
commutator `(Q * Q) * x - x * (Q * Q)` in arbitrary characteristic. -/
theorem ofGradedAlgebra_bracket_bracket_of_mem_one {Q : A} (hQ : Q ∈ 𝒜 1) (x : A) :
    (ofGradedAlgebra 𝒜).bracket Q ((ofGradedAlgebra 𝒜).bracket Q x) =
      (Q * Q) * x - x * (Q * Q) := by
  let _ := ofGradedAlgebra 𝒜
  have h0 : ∀ {x₀ : A}, x₀ ∈ 𝒜 0 →
      (ofGradedAlgebra 𝒜).bracket Q ((ofGradedAlgebra 𝒜).bracket Q x₀) =
        (Q * Q) * x₀ - x₀ * (Q * Q) := fun {x₀} hx₀ ↦ by
    have hQx₀ : (ofGradedAlgebra 𝒜).bracket Q x₀ ∈ 𝒜 1 := by
      simpa only [add_zero] using bracket_mem_grading (ℒ := 𝒜) hQ hx₀
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hQ hQx₀,
      ofGradedAlgebra_bracket_apply_of_mem 𝒜 hQ hx₀,
      supercommutator_zero_right, supercommutator_one_one,
      mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc x₀ Q Q]; abel
  have h1 : ∀ {x₁ : A}, x₁ ∈ 𝒜 1 →
      (ofGradedAlgebra 𝒜).bracket Q ((ofGradedAlgebra 𝒜).bracket Q x₁) =
        (Q * Q) * x₁ - x₁ * (Q * Q) := fun {x₁} hx₁ ↦ by
    have hQx₁ : (ofGradedAlgebra 𝒜).bracket Q x₁ ∈ 𝒜 0 := by
      simpa only [zmod2_add_self] using bracket_mem_grading (ℒ := 𝒜) hQ hx₁
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hQ hQx₁,
      ofGradedAlgebra_bracket_apply_of_mem 𝒜 hQ hx₁,
      supercommutator_one_one, supercommutator_zero_right,
      mul_add, add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc x₁ Q Q]; abel
  rw [← proj_zero_add_proj_one 𝒜 x, map_add, map_add,
    h0 (proj_mem 𝒜 0 x), h1 (proj_mem 𝒜 1 x), mul_add, add_mul]; abel

/-- In `ofGradedAlgebra 𝒜` over an arbitrary commutative ring `R`, any odd square-zero element
`Q ∈ 𝒜 1` (`Q * Q = 0`) is a homological odd element with `[Q, Q] = 0`. -/
theorem isHomologicalOdd_ofGradedAlgebra_of_sq_eq_zero {Q : A} (hQ : Q ∈ 𝒜 1) (hsq : Q * Q = 0) :
    let _ := ofGradedAlgebra 𝒜
    IsHomologicalOdd 𝒜 Q := by
  let _ := ofGradedAlgebra 𝒜
  refine ⟨hQ, ?_, fun x ↦ ?_⟩
  · change (ofGradedAlgebra 𝒜).bracket Q Q = 0
    rw [ofGradedAlgebra_bracket_self_of_mem_one 𝒜 hQ, hsq, smul_zero]
  · change (ofGradedAlgebra 𝒜).bracket Q ((ofGradedAlgebra 𝒜).bracket Q x) = 0
    rw [ofGradedAlgebra_bracket_bracket_of_mem_one 𝒜 hQ x, hsq, zero_mul, mul_zero, sub_self]

end AssociativeSquareZero

/-! ### Matrix index-parity superalgebras and sharpness witnesses -/

section MatrixParityGrading
variable (R : Type*) {I : Type*} [CommRing R] (τ : I → ZMod 2)

/-- Block `ZMod 2`-grading on `Matrix I I R` induced by an index parity map `τ : I → ZMod 2`,
placing `M` in degree `d` when `M i j = 0` for all `τ i + τ j ≠ d`. -/
def matrixParityGrading (d : ZMod 2) : Submodule R (Matrix I I R) where
  carrier := {M | ∀ i j : I, τ i + τ j ≠ d → M i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

theorem matrixParityGrading_def (d : ZMod 2) :
    (matrixParityGrading R τ d : Set (Matrix I I R)) =
      {M | ∀ i j : I, τ i + τ j ≠ d → M i j = 0} := rfl

@[simp, grind =] theorem mem_matrixParityGrading_iff {d : ZMod 2} {M : Matrix I I R} :
    M ∈ matrixParityGrading R τ d ↔ ∀ i j : I, τ i + τ j ≠ d → M i j = 0 := Iff.rfl

/-- Homogeneous projection onto `matrixParityGrading R τ d` keeping entries with `τ i + τ j = d`. -/
def matrixParityProj (d : ZMod 2) : Matrix I I R →ₗ[R] Matrix I I R where
  toFun M := Matrix.of fun i j ↦ if τ i + τ j = d then M i j else 0
  map_add' A B := by ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' r A := by
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =] theorem matrixParityProj_apply (d : ZMod 2) (M : Matrix I I R) (i j : I) :
    matrixParityProj R τ d M i j = if τ i + τ j = d then M i j else 0 := rfl

/-- `matrixParityProj R τ d` maps every matrix into `matrixParityGrading R τ d`. -/
theorem matrixParityProj_mem (d : ZMod 2) (M : Matrix I I R) :
    matrixParityProj R τ d M ∈ matrixParityGrading R τ d := fun _ _ hij ↦ by simp [hij]

/-- `matrixParityProj R τ d` fixes matrices in `matrixParityGrading R τ d`. -/
theorem matrixParityProj_eq_self_of_mem {d : ZMod 2} {M : Matrix I I R}
    (hM : M ∈ matrixParityGrading R τ d) : matrixParityProj R τ d M = M :=
  Matrix.ext fun i j ↦ by by_cases hij : τ i + τ j = d <;> simp [hij, hM i j]

/-- `matrixParityProj R τ d₂` vanishes on `matrixParityGrading R τ d₁` when `d₁ ≠ d₂`. -/
theorem matrixParityProj_eq_zero_of_mem_ne {d₁ d₂ : ZMod 2} (hne : d₁ ≠ d₂)
    {M : Matrix I I R} (hM : M ∈ matrixParityGrading R τ d₁) :
    matrixParityProj R τ d₂ M = 0 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : τ i + τ j = d₂
    · simp [hij, hM i j (hij ▸ hne.symm)]
    · simp [hij]

/-- Computable `DirectSum.Decomposition` for `matrixParityGrading R τ`. -/
instance instDecompositionMatrixParityGrading :
    DirectSum.Decomposition (matrixParityGrading R τ) :=
  let mkP (d : ZMod 2) : Matrix I I R →ₗ[R] ↥(matrixParityGrading R τ d) :=
    (matrixParityProj R τ d).codRestrict (matrixParityGrading R τ d) (matrixParityProj_mem R τ d)
  DirectSum.Decomposition.ofLinearMap (matrixParityGrading R τ)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(matrixParityGrading R τ d)) 0).comp (mkP 0) +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(matrixParityGrading R τ d)) 1).comp (mkP 1))
    (LinearMap.ext fun M ↦ Matrix.ext fun i j ↦ by
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, matrixParityProj_apply,
        LinearMap.id_apply, Matrix.add_apply]
      rcases eq_zero_or_eq_one (τ i + τ j) with h | h <;> simp [h])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun M ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [(Subtype.ext (matrixParityProj_eq_self_of_mem R τ M.property) : mkP 0 ↑M = M),
          (Subtype.ext (matrixParityProj_eq_zero_of_mem_ne R τ
              (by decide) M.property) : mkP 1 ↑M = 0),
          map_zero, add_zero]
      · rw [(Subtype.ext (matrixParityProj_eq_zero_of_mem_ne R τ
          (by decide) M.property) : mkP 0 ↑M = 0),
          (Subtype.ext (matrixParityProj_eq_self_of_mem R τ M.property) : mkP 1 ↑M = M),
          map_zero, zero_add])

/-- Computable `R`-superalgebra structure on `Matrix I I R` equipped with `matrixParityGrading`. -/
instance instGradedAlgebraMatrixParityGrading [Fintype I] [DecidableEq I] :
    GradedAlgebra (matrixParityGrading R τ) :=
  { instDecompositionMatrixParityGrading R τ with
    one_mem := fun i j hij ↦ by
      by_cases h : i = j
      · subst h; exact absurd (zmod2_add_self (τ i)) hij
      · exact Matrix.one_apply_ne h
    mul_mem := fun {d₁ d₂ A B} hA hB i j hij ↦ by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : τ i + τ k = d₁
      · have hkj : τ k + τ j ≠ d₂ := fun hkj ↦
          hij (by rw [← zmod2_add_cancel_mid (τ i) (τ k) (τ j), hik, hkj])
        rw [hB k j hkj, mul_zero]
      · rw [hA i k hik, zero_mul] }

end MatrixParityGrading

section CharTwoAndHeisenbergWitnesses

/-- The `(2|1)` block parity map `Fin 3 → ZMod 2` sending `0, 1 ↦ 0` and `2 ↦ 1`. -/
def block21Parity (i : Fin 3) : ZMod 2 := if i = 2 then 1 else 0

theorem block21Parity_def (i : Fin 3) : block21Parity i = if i = 2 then 1 else 0 := rfl

@[simp, grind =] theorem block21Parity_zero : block21Parity 0 = 0 := rfl

@[simp, grind =] theorem block21Parity_one : block21Parity 1 = 0 := rfl

@[simp, grind =] theorem block21Parity_two : block21Parity 2 = 1 := rfl

/-- The odd `3 × 3` matrix `E₀₂ + E₂₁` over `ZMod 2` with `[Q, Q] = 0` and `ad_Q^2 ≠ 0`. -/
def charTwoCounterexampleQ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.single 0 2 1 + Matrix.single 2 1 1

theorem charTwoCounterexampleQ_def :
    charTwoCounterexampleQ = Matrix.single 0 2 (1 : ZMod 2) + Matrix.single 2 1 1 := rfl

/-- Explicit characteristic-`2` counterexample on `(2|1)` block supermatrices `M₃(𝔽₂)`:
`Q = E₀₂ + E₂₁` satisfies `Q ∈ 𝒜 1` and `[Q, Q] = 0`, yet `[Q, [Q, E₁₀]] ≠ 0`, so `Q` is not a
homological odd element. -/
theorem charTwoCounterexampleQ_mem_one_bracket_self_eq_zero_not_isHomologicalOdd :
    let 𝒜 := matrixParityGrading (ZMod 2) block21Parity
    let _ := ofGradedAlgebra 𝒜
    charTwoCounterexampleQ ∈ 𝒜 1 ∧
      bracket 𝒜 charTwoCounterexampleQ charTwoCounterexampleQ = 0 ∧
      bracket 𝒜 charTwoCounterexampleQ
        (bracket 𝒜 charTwoCounterexampleQ (Matrix.single 1 0 (1 : ZMod 2))) ≠ 0 ∧
      ¬ IsHomologicalOdd 𝒜 charTwoCounterexampleQ := by
  let 𝒜 := matrixParityGrading (ZMod 2) block21Parity
  let _ := ofGradedAlgebra 𝒜
  let E10 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.single 1 0 1
  have hQ : charTwoCounterexampleQ ∈ 𝒜 1 := by
    rw [mem_matrixParityGrading_iff]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [charTwoCounterexampleQ_def] at hij ⊢
  have hQQ : (ofGradedAlgebra 𝒜).bracket charTwoCounterexampleQ charTwoCounterexampleQ = 0 := by
    rw [ofGradedAlgebra_bracket_self_of_mem_one 𝒜 hQ,
      show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hne : (ofGradedAlgebra 𝒜).bracket charTwoCounterexampleQ
      ((ofGradedAlgebra 𝒜).bracket charTwoCounterexampleQ E10) ≠ 0 := fun hzero ↦ by
    have hentry :
        ((ofGradedAlgebra 𝒜).bracket charTwoCounterexampleQ
          ((ofGradedAlgebra 𝒜).bracket charTwoCounterexampleQ E10)) 0 0 = 0 :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦ M 0 0) hzero
    rw [ofGradedAlgebra_bracket_bracket_of_mem_one 𝒜 hQ E10] at hentry
    have hval : (((charTwoCounterexampleQ * charTwoCounterexampleQ) * E10 -
        E10 * (charTwoCounterexampleQ * charTwoCounterexampleQ)) 0 0 : ZMod 2) = 1 := by decide
    exact one_ne_zero (hval.symm.trans hentry)
  exact ⟨hQ, hQQ, hne, fun hhom ↦ hne (hhom.bracket_bracket_self _)⟩

/-- Characteristic-`2` counterexample on `Matrix (Fin 3) (Fin 3) (ZMod 2)` with the `(2|1)` block
grading: there exist `Q ∈ 𝒜 1` and `x` with `[Q, Q] = 0` and `[Q, [Q, x]] ≠ 0`, so `Q` is not
homological. -/
theorem exists_mem_one_bracket_self_eq_zero_not_isHomologicalOdd_zmod2 :
    let 𝒜 := matrixParityGrading (ZMod 2) block21Parity
    let _ := ofGradedAlgebra 𝒜
    ∃ Q x : Matrix (Fin 3) (Fin 3) (ZMod 2),
      Q ∈ 𝒜 1 ∧ bracket 𝒜 Q Q = 0 ∧ bracket 𝒜 Q (bracket 𝒜 Q x) ≠ 0 ∧ ¬ IsHomologicalOdd 𝒜 Q := by
  obtain ⟨hQ, hQQ, hne, hnot⟩ :=
    charTwoCounterexampleQ_mem_one_bracket_self_eq_zero_not_isHomologicalOdd
  exact ⟨charTwoCounterexampleQ, Matrix.single 1 0 1, hQ, hQQ, hne, hnot⟩

/-- The `2`-dimensional super-Heisenberg Lie superalgebra on `R × R` (`R ⊕ ΠR`) with superbracket
`[(a₀, a₁), (b₀, b₁)] = (a₁ * b₁, 0)`. -/
@[instance_reducible] def superHeisenbergLieSuperalgebra (R : Type*) [CommRing R] :
    LieSuperalgebra R (prodGrading R R R) where
  bracket := LinearMap.mk₂ R (fun x y ↦ (x.2 * y.2, 0))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (by simp))
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R R R).mp hx]
    · simp [(mem_prodGrading_zero_iff R R R).mp hx]
    · simp [(mem_prodGrading_zero_iff R R R).mp hy]
    · rw [zmod2_add_self, mem_prodGrading_zero_iff]; rfl
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R R R).mp hx]
    · simp [(mem_prodGrading_zero_iff R R R).mp hx]
    · simp [(mem_prodGrading_zero_iff R R R).mp hy]
    · simp [mul_comm]
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ Prod.ext (by simp) (by simp)

@[simp, grind =] theorem superHeisenberg_bracket_apply (R : Type*) [CommRing R] (x y : R × R) :
    (superHeisenbergLieSuperalgebra R).bracket x y = (x.2 * y.2, 0) := rfl

/-- Over any nontrivial commutative ring `R` (including `ℚ`), on `superHeisenbergLieSuperalgebra R`
the odd element `Q = (0, 1)` satisfies `ad_Q^2 = 0` and `[Q, Q] ∈ centerSubmodule` while
`[Q, Q] = (1, 0) ≠ 0`, so `Q` is not homological. -/
theorem superHeisenberg_ad_sq_eq_zero_and_bracket_self_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] :
    let ℒ := prodGrading R R R
    let _ := superHeisenbergLieSuperalgebra R
    let Q : R × R := (0, 1)
    Q ∈ ℒ 1 ∧ (∀ x : R × R, bracket ℒ Q (bracket ℒ Q x) = 0) ∧
      bracket ℒ Q Q ∈ centerSubmodule ℒ ∧ bracket ℒ Q Q ≠ 0 ∧ ¬ IsHomologicalOdd ℒ Q := by
  let ℒ := prodGrading R R R
  let _ := superHeisenbergLieSuperalgebra R
  refine ⟨by simp, fun x ↦ Prod.ext (by change (1 : R) * 0 = 0; simp) rfl, ?_, ?_, ?_⟩
  · rw [mem_centerSubmodule_iff]; intro y; exact Prod.ext (by change (0 : R) * y.2 = 0; simp) rfl
  · exact fun h ↦ (one_ne_zero (α := R)) (by simpa using congrArg Prod.fst h)
  · exact fun hhom ↦
      (one_ne_zero (α := R)) (by simpa using congrArg Prod.fst hhom.bracket_self_eq_zero)

end CharTwoAndHeisenbergWitnesses

/-! ### Homological cycles, boundaries, and exact BRST commutator identities -/

section CyclesAndBoundaries
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The submodule `ker (ad_Q)` of `Q`-closed elements (homological cycles) in `L`. -/
def homologicalCycles (Q : L) : Submodule R L := LinearMap.ker (bracket ℒ Q)

theorem homologicalCycles_def (Q : L) : homologicalCycles ℒ Q = LinearMap.ker (bracket ℒ Q) := rfl

@[simp, grind =] theorem mem_homologicalCycles_iff {Q x : L} :
    x ∈ homologicalCycles ℒ Q ↔ bracket ℒ Q x = 0 := LinearMap.mem_ker

/-- The submodule `range (ad_Q)` of `Q`-exact elements (homological boundaries) in `L`. -/
def homologicalBoundaries (Q : L) : Submodule R L := LinearMap.range (bracket ℒ Q)

theorem homologicalBoundaries_def (Q : L) :
    homologicalBoundaries ℒ Q = LinearMap.range (bracket ℒ Q) := rfl

@[simp, grind =] theorem mem_homologicalBoundaries_iff {Q x : L} :
    x ∈ homologicalBoundaries ℒ Q ↔ ∃ y : L, bracket ℒ Q y = x := LinearMap.mem_range

/-- Every element of the form `[Q, y]` belongs to `homologicalBoundaries ℒ Q`. -/
theorem bracket_mem_homologicalBoundaries (Q y : L) :
    bracket ℒ Q y ∈ homologicalBoundaries ℒ Q := ⟨y, rfl⟩

end CyclesAndBoundaries

section CyclesAndBoundariesHomological
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {Q : L}

/-- For a homological odd element `Q`, `bracket ℒ Q` is an odd Lie superderivation of `(L, ℒ)`. -/
theorem IsHomologicalOdd.isLieSuperderivation_bracket (hQ : IsHomologicalOdd ℒ Q) :
    IsLieSuperderivation ℒ 1 (bracket ℒ Q) :=
  LieSuperalgebra.isLieSuperderivation_bracket ℒ hQ.mem_one

/-- Every homological odd element belongs to its own cycle submodule `ker (ad_Q)`. -/
theorem IsHomologicalOdd.mem_homologicalCycles_self (hQ : IsHomologicalOdd ℒ Q) :
    Q ∈ homologicalCycles ℒ Q := hQ.bracket_self_eq_zero

/-- Every `Q`-exact element is `Q`-closed: `homologicalBoundaries ℒ Q ≤ homologicalCycles ℒ Q`. -/
theorem IsHomologicalOdd.homologicalBoundaries_le_homologicalCycles (hQ : IsHomologicalOdd ℒ Q) :
    homologicalBoundaries ℒ Q ≤ homologicalCycles ℒ Q := by
  rintro _ ⟨y, rfl⟩; exact hQ.bracket_bracket_self y

/-- Every `[Q, y]` belongs to `homologicalCycles ℒ Q` when `Q` is homological. -/
theorem IsHomologicalOdd.bracket_mem_homologicalCycles_self (hQ : IsHomologicalOdd ℒ Q) (y : L) :
    bracket ℒ Q y ∈ homologicalCycles ℒ Q :=
  hQ.homologicalBoundaries_le_homologicalCycles (bracket_mem_homologicalBoundaries ℒ Q y)

/-- The cycle submodule `homologicalCycles ℒ Q` of a homological odd element is graded. -/
theorem IsHomologicalOdd.isGradedSubmodule_homologicalCycles (hQ : IsHomologicalOdd ℒ Q) :
    IsGradedSubmodule ℒ (homologicalCycles ℒ Q) := by
  rw [isGradedSubmodule_iff]; intro i x hx; rw [mem_homologicalCycles_iff] at hx ⊢
  have hsum : bracket ℒ Q (proj ℒ 0 x) + bracket ℒ Q (proj ℒ 1 x) = 0 := by
    rw [← map_add, proj_zero_add_proj_one, hx]
  have h0 : bracket ℒ Q (proj ℒ 0 x) ∈ ℒ 1 := by
    simpa only [add_zero] using bracket_mem_grading hQ.mem_one (proj_mem ℒ 0 x)
  have h1 : bracket ℒ Q (proj ℒ 1 x) ∈ ℒ 0 := by
    simpa only [zmod2_add_self] using bracket_mem_grading hQ.mem_one (proj_mem ℒ 1 x)
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hp := congrArg (proj ℒ 1) hsum
    rwa [map_add, map_zero, proj_of_mem_same ℒ h0, proj_of_mem_ne ℒ h1 (by decide),
      add_zero] at hp
  · have hp := congrArg (proj ℒ 0) hsum
    rwa [map_add, map_zero, proj_of_mem_ne ℒ h0 (by decide), proj_of_mem_same ℒ h1,
      zero_add] at hp

/-- The boundary submodule `homologicalBoundaries ℒ Q` of a homological odd element is graded. -/
theorem IsHomologicalOdd.isGradedSubmodule_homologicalBoundaries (hQ : IsHomologicalOdd ℒ Q) :
    IsGradedSubmodule ℒ (homologicalBoundaries ℒ Q) := by
  rw [isGradedSubmodule_iff]; rintro i _ ⟨y, rfl⟩
  have h0 : bracket ℒ Q (proj ℒ 0 y) ∈ ℒ 1 := by
    simpa only [add_zero] using bracket_mem_grading hQ.mem_one (proj_mem ℒ 0 y)
  have h1 : bracket ℒ Q (proj ℒ 1 y) ∈ ℒ 0 := by
    simpa only [zmod2_add_self] using bracket_mem_grading hQ.mem_one (proj_mem ℒ 1 y)
  have hy : proj ℒ i (bracket ℒ Q y) =
      proj ℒ i (bracket ℒ Q (proj ℒ 0 y)) + proj ℒ i (bracket ℒ Q (proj ℒ 1 y)) := by
    rw [← map_add, ← map_add, proj_zero_add_proj_one]
  rw [hy]; rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_ne ℒ h0 (by decide), proj_of_mem_same ℒ h1, zero_add]
    exact bracket_mem_homologicalBoundaries ℒ Q (proj ℒ 1 y)
  · rw [proj_of_mem_same ℒ h0, proj_of_mem_ne ℒ h1 (by decide), add_zero]
    exact bracket_mem_homologicalBoundaries ℒ Q (proj ℒ 0 y)

/-- The cycle submodule `homologicalCycles ℒ Q` is closed under the superbracket. -/
theorem IsHomologicalOdd.bracket_mem_homologicalCycles (hQ : IsHomologicalOdd ℒ Q) {x y : L}
    (hx : x ∈ homologicalCycles ℒ Q) (hy : y ∈ homologicalCycles ℒ Q) :
    bracket ℒ x y ∈ homologicalCycles ℒ Q := by
  rw [mem_homologicalCycles_iff] at hy ⊢
  have hhom : ∀ (i : ZMod 2), bracket ℒ Q (bracket ℒ (proj ℒ i x) y) = 0 := fun i ↦ by
    have hxi : bracket ℒ Q (proj ℒ i x) = 0 :=
      (mem_homologicalCycles_iff ℒ).mp (hQ.isGradedSubmodule_homologicalCycles i x hx)
    rw [hQ.isLieSuperderivation_bracket.leibniz (proj_mem ℒ i x) y, hxi, hy,
      map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply, map_add, hhom 0, hhom 1,
    add_zero]

/-- Induced Lie superalgebra structure on `homologicalCycles ℒ Q` for a homological odd element. -/
@[instance_reducible] def IsHomologicalOdd.cyclesLieSuperalgebra (hQ : IsHomologicalOdd ℒ Q) :
    let _ := decompositionSubGrading ℒ hQ.isGradedSubmodule_homologicalCycles
    LieSuperalgebra R (subGrading ℒ (homologicalCycles ℒ Q)) :=
  subalgebra ℒ hQ.isGradedSubmodule_homologicalCycles
    fun _ hx _ hy ↦ hQ.bracket_mem_homologicalCycles hx hy

/-- Left ideal property of `homologicalBoundaries ℒ Q` inside `homologicalCycles ℒ Q`:
if `x ∈ ker (ad_Q)` and `b ∈ range (ad_Q)`, then `[x, b] ∈ range (ad_Q)`. -/
theorem IsHomologicalOdd.bracket_mem_homologicalBoundaries_of_mem_cycles_left
    (hQ : IsHomologicalOdd ℒ Q) {x b : L} (hx : x ∈ homologicalCycles ℒ Q)
    (hb : b ∈ homologicalBoundaries ℒ Q) :
    bracket ℒ x b ∈ homologicalBoundaries ℒ Q := by
  rcases (mem_homologicalBoundaries_iff ℒ).mp hb with ⟨z, rfl⟩
  have hhom : ∀ (i : ZMod 2), bracket ℒ (proj ℒ i x) (bracket ℒ Q z) ∈ homologicalBoundaries ℒ Q :=
    fun i ↦ by
      have hxi : bracket ℒ Q (proj ℒ i x) = 0 :=
        (mem_homologicalCycles_iff ℒ).mp (hQ.isGradedSubmodule_homologicalCycles i x hx)
      have hjac := bracket_jacobi (ℒ := ℒ) z hQ.mem_one (proj_mem ℒ i x)
      rw [hxi, map_zero, LinearMap.zero_apply, zero_add] at hjac
      refine ⟨koszulSign 1 i • bracket ℒ (proj ℒ i x) z, ?_⟩
      rw [map_units_smul_hom, hjac, smul_smul, koszulSign_mul_self, one_smul]
  rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
  exact add_mem (hhom 0) (hhom 1)

/-- Right ideal property of `homologicalBoundaries ℒ Q` inside `homologicalCycles ℒ Q`:
if `b ∈ range (ad_Q)` and `y ∈ ker (ad_Q)`, then `[b, y] ∈ range (ad_Q)`. -/
theorem IsHomologicalOdd.bracket_mem_homologicalBoundaries_of_mem_cycles_right
    (hQ : IsHomologicalOdd ℒ Q) {b y : L} (hb : b ∈ homologicalBoundaries ℒ Q)
    (hy : y ∈ homologicalCycles ℒ Q) :
    bracket ℒ b y ∈ homologicalBoundaries ℒ Q := by
  rcases (mem_homologicalBoundaries_iff ℒ).mp hb with ⟨z, rfl⟩
  rw [mem_homologicalCycles_iff] at hy
  have hhom : ∀ (j : ZMod 2), bracket ℒ (bracket ℒ Q (proj ℒ j z)) y =
      bracket ℒ Q (bracket ℒ (proj ℒ j z) y) := fun j ↦ by
    rw [bracket_bracket_left ℒ y hQ.mem_one (proj_mem ℒ j z), hy, map_zero, smul_zero, sub_zero]
  refine ⟨bracket ℒ z y, ?_⟩
  rw [← proj_zero_add_proj_one ℒ z, map_add, map_add, LinearMap.add_apply, map_add,
    ← hhom 0, ← hhom 1, ← LinearMap.add_apply, ← map_add, ← map_add]

/-! #### Exact BRST commutator identities for odd primitives -/

/-- For a homological odd element `Q` and `x ∈ ℒ 1`, the `Q`-exact element `[Q, x]` is even. -/
theorem IsHomologicalOdd.bracket_mem_zero (hQ : IsHomologicalOdd ℒ Q) {x : L} (hx : x ∈ ℒ 1) :
    bracket ℒ Q x ∈ ℒ 0 := by
  simpa only [zmod2_add_self] using bracket_mem_grading hQ.mem_one hx

/-- For a homological odd element `Q` and `x ∈ ℒ 1`, `[[Q, x], Q] = 0`. -/
theorem IsHomologicalOdd.bracket_self_right_eq_zero (hQ : IsHomologicalOdd ℒ Q) {x : L}
    (hx : x ∈ ℒ 1) : bracket ℒ (bracket ℒ Q x) Q = 0 := by
  rw [bracket_skew_of_mem_zero_left ℒ (hQ.bracket_mem_zero hx) Q, hQ.bracket_bracket_self x,
    neg_zero]

/-- Exact BRST commutator identity: for homological `Q`, odd `x ∈ ℒ 1`, and any `y : L`,
`[[Q, x], [Q, y]] = [Q, [[Q, x], y]]`. -/
theorem IsHomologicalOdd.bracket_exact_exact (hQ : IsHomologicalOdd ℒ Q) {x : L} (hx : x ∈ ℒ 1)
    (y : L) :
    bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) = bracket ℒ Q (bracket ℒ (bracket ℒ Q x) y) := by
  rw [bracket_jacobi y (hQ.bracket_mem_zero hx) hQ.mem_one, hQ.bracket_self_right_eq_zero hx,
    map_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left, one_smul]

/-- Signed exact BRST commutator identity: for homological `Q`, odd `x ∈ ℒ 1`, and any `y : L`,
`[[Q, x], [Q, y]] = -[Q, [y, [Q, x]]]`. -/
theorem IsHomologicalOdd.bracket_exact_exact_eq_neg (hQ : IsHomologicalOdd ℒ Q) {x : L}
    (hx : x ∈ ℒ 1) (y : L) :
    bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) = -bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) := by
  rw [hQ.bracket_exact_exact hx y, bracket_skew_of_mem_zero_left ℒ (hQ.bracket_mem_zero hx) y,
    map_neg]

/-- When both `x ∈ ℒ 1` and `y ∈ ℒ 1`, the `Q`-exact superbracket `[[Q, x], [Q, y]]` lies in
`ℒ 0`. -/
theorem IsHomologicalOdd.bracket_exact_exact_mem_zero (hQ : IsHomologicalOdd ℒ Q) {x y : L}
    (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) ∈ ℒ 0 := by
  simpa only [add_zero] using bracket_mem_grading (hQ.bracket_mem_zero hx) (hQ.bracket_mem_zero hy)

end CyclesAndBoundariesHomological

/-! ### Odd-tangent (Takiff) and BRST-extended odd-tangent Lie superalgebras -/

section OddTangent

/-- The odd-tangent (Takiff) Lie superalgebra `T_1 G = G ⊕ ΠG` on `G × G` over any commutative ring
`R`, with superbracket `[(a₀, a₁), (b₀, b₁)] = (⁅a₀, b₀⁆, ⁅a₀, b₁⁆ + ⁅a₁, b₀⁆)`. -/
@[instance_reducible] def oddTangentLieSuperalgebra (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] : LieSuperalgebra R (prodGrading R G G) where
  bracket := LinearMap.mk₂ R (fun x y ↦ (⁅x.1, y.1⁆, ⁅x.1, y.2⁆ + ⁅x.2, y.1⁆))
    (fun _ _ _ ↦ Prod.ext (add_lie _ _ _)
      (by simp only [Prod.fst_add, Prod.snd_add, add_lie]; abel))
    (fun _ _ _ ↦ Prod.ext (smul_lie _ _ _)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, smul_add]))
    (fun _ _ _ ↦ Prod.ext (lie_add _ _ _)
      (by simp only [Prod.fst_add, Prod.snd_add, lie_add]; abel))
    (fun _ _ _ ↦ Prod.ext (lie_smul _ _ _)
      (by simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, smul_add]))
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy]
    · simp [(mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy]
    · simp [(mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy]
    · rw [zmod2_add_self, mem_prodGrading_zero_iff]
      simp [(mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy]
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy,
        lie_zero, zero_lie, add_zero]
      exact Prod.ext (lie_skew x.1 y.1).symm neg_zero.symm
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy,
        lie_zero, zero_lie, add_zero, zero_add]
      exact Prod.ext neg_zero.symm (lie_skew x.1 y.2).symm
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_right, one_smul,
        (mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy,
        lie_zero, zero_lie, add_zero, zero_add]
      exact Prod.ext neg_zero.symm (lie_skew x.2 y.1).symm
    · simp [(mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy]
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy,
        zero_lie, lie_zero, add_zero]
      exact Prod.ext (leibniz_lie x.1 y.1 z.1) (leibniz_lie x.1 y.1 z.2)
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy,
        zero_lie, lie_zero, add_zero, zero_add]
      exact Prod.ext (add_zero (0 : G)).symm (leibniz_lie x.1 y.2 z.1)
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_right, one_smul,
        (mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_zero_iff R G G).mp hy,
        zero_lie, lie_zero, add_zero, zero_add]
      exact Prod.ext (add_zero (0 : G)).symm (leibniz_lie x.2 y.1 z.1)
    · simp [(mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy]

@[simp, grind =] theorem oddTangent_bracket_apply (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] (x y : G × G) :
    (oddTangentLieSuperalgebra R G).bracket x y = (⁅x.1, y.1⁆, ⁅x.1, y.2⁆ + ⁅x.2, y.1⁆) := rfl

/-- The odd submodule `{0} × G` of `oddTangentLieSuperalgebra R G` is an abelian subalgebra. -/
theorem isAbelianSubalgebra_oddTangent_one (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] :
    let _ := oddTangentLieSuperalgebra R G
    IsAbelianSubalgebra (prodGrading R G G) (prodGrading R G G 1) := by
  let _ := oddTangentLieSuperalgebra R G
  rw [isAbelianSubalgebra_iff]; intro x hx y hy
  change (oddTangentLieSuperalgebra R G).bracket x y = 0
  simp [(mem_prodGrading_one_iff R G G).mp hx, (mem_prodGrading_one_iff R G G).mp hy]

/-- The BRST-extended odd-tangent Lie superalgebra `G ⊕ (ΠG ⊕ R·Q)` on `G × (G × R)` over any
commutative ring `R`, with superbracket
`[(a₀, (a₁, r)), (b₀, (b₁, s))] = (⁅a₀, b₀⁆ + r • b₁ + s • a₁, (⁅a₀, b₁⁆ + ⁅a₁, b₀⁆, 0))`. -/
@[instance_reducible] def oddTangentBRSTLieSuperalgebra (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] : LieSuperalgebra R (prodGrading R G (G × R)) where
  bracket := LinearMap.mk₂ R
    (fun x y ↦ (⁅x.1, y.1⁆ + x.2.2 • y.2.1 + y.2.2 • x.2.1, (⁅x.1, y.2.1⁆ + ⁅x.2.1, y.1⁆, 0)))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, add_lie, add_smul, smul_add]; abel)
      (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, add_lie]; abel) (by simp)))
    (fun r x y ↦ Prod.ext
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_lie, mul_smul,
            smul_comm y.2.2 r, smul_add])
      (Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_lie, smul_add]) (by simp)))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, lie_add, add_smul, smul_add]; abel)
      (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, lie_add]; abel) (by simp)))
    (fun r x y ↦ Prod.ext
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, lie_smul, mul_smul,
            smul_comm x.2.2 r, smul_add])
      (Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, smul_add]) (by simp)))
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [(mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy]
    · simp [(mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy]
    · simp [(mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy]
    · rw [zmod2_add_self, mem_prodGrading_zero_iff]
      simp [(mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy]
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, lie_zero, zero_lie]
      exact Prod.ext (lie_skew x.1 y.1).symm (by simp)
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_add, lie_zero, zero_lie]
      exact Prod.ext neg_zero.symm (Prod.ext (lie_skew x.1 y.2.1).symm neg_zero.symm)
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_right, one_smul,
        (mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_add, lie_zero, zero_lie]
      exact Prod.ext neg_zero.symm (Prod.ext (lie_skew x.2.1 y.1).symm neg_zero.symm)
    · simp only [LinearMap.mk₂_apply, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg,
        (mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy, lie_zero, zero_lie, zero_add, add_zero]
      exact Prod.ext (add_comm _ _) rfl
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_lie, lie_zero]
      exact Prod.ext (leibniz_lie x.1 y.1 z.1) (Prod.ext (leibniz_lie x.1 y.1 z.2.1) (by simp))
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_left, one_smul,
        (mem_prodGrading_zero_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_add, zero_lie, lie_zero]
      exact Prod.ext (by simp only [Prod.fst_add, lie_add, lie_smul]; abel)
        (Prod.ext (leibniz_lie x.1 y.2.1 z.1) (by simp))
    · simp only [LinearMap.mk₂_apply, koszulSign_zero_right, one_smul,
        (mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_zero_iff R G (G × R)).mp hy,
        Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_add, zero_lie, lie_zero]
      refine Prod.ext ?_ (Prod.ext (leibniz_lie x.2.1 y.1 z.1) (by simp))
      simp only [Prod.fst_add, lie_add, lie_smul]; rw [← lie_skew y.1 x.2.1, smul_neg]; abel
    · simp only [LinearMap.mk₂_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        (mem_prodGrading_one_iff R G (G × R)).mp hx,
        (mem_prodGrading_one_iff R G (G × R)).mp hy,
        zero_lie, lie_zero, zero_smul, smul_zero, add_zero, zero_add]
      refine Prod.ext ?_ (Prod.ext ?_ (by simp))
      · simp only [Prod.fst_add, Prod.fst_neg, add_lie, smul_lie]; abel
      · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_add, Prod.fst_neg,
          lie_add, add_lie, smul_lie, lie_smul]
        rw [← lie_skew x.2.1 y.2.1, smul_neg]; abel

@[simp, grind =] theorem oddTangentBRST_bracket_apply (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] (x y : G × (G × R)) :
    (oddTangentBRSTLieSuperalgebra R G).bracket x y =
      (⁅x.1, y.1⁆ + x.2.2 • y.2.1 + y.2.2 • x.2.1, (⁅x.1, y.2.1⁆ + ⁅x.2.1, y.1⁆, 0)) := rfl

/-- The canonical odd BRST charge `Q := (0, (0, 1))` in `G × (G × R)`. -/
def brstCharge (R G : Type*) [One R] [Zero G] : G × (G × R) := (0, (0, 1))

theorem brstCharge_def (R G : Type*) [One R] [Zero G] : brstCharge R G = (0, (0, 1)) := rfl

@[simp, grind =] theorem brstCharge_fst (R G : Type*) [One R] [Zero G] :
    (brstCharge R G).1 = 0 := rfl

@[simp, grind =] theorem brstCharge_snd (R G : Type*) [One R] [Zero G] :
    (brstCharge R G).2 = (0, 1) := rfl

/-- `brstCharge R G` belongs to the odd submodule `prodGrading R G (G × R) 1`. -/
theorem mem_one_brstCharge (R G : Type*) [CommRing R] [AddCommGroup G] [Module R G] :
    brstCharge R G ∈ prodGrading R G (G × R) 1 := by simp

/-- Action of `brstCharge R G` on any `z : G × (G × R)`: `[Q, (c₀, (c₁, t))] = (c₁, (0, 0))`. -/
@[grind =] theorem oddTangentBRST_bracket_brstCharge_apply (R G : Type*) [CommRing R]
    [LieRing G] [LieAlgebra R G] (z : G × (G × R)) :
    (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) z = (z.2.1, (0, 0)) := by
  simp [brstCharge_def]

/-- `brstCharge R G` has vanishing self-superbracket `[Q, Q] = 0`. -/
@[grind =] theorem oddTangentBRST_bracket_brstCharge_self (R G : Type*) [CommRing R]
    [LieRing G] [LieAlgebra R G] :
    (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) (brstCharge R G) = 0 := by
  simp [Prod.zero_eq_mk]

/-- Realization of every `x : G` as `Q`-exact: `[Q, (0, (x, 0))] = (x, (0, 0))`. -/
@[grind =] theorem oddTangentBRST_bracket_brstCharge_odd (R G : Type*) [CommRing R]
    [LieRing G] [LieAlgebra R G] (x : G) :
    (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) (0, (x, 0)) = (x, (0, 0)) := by
  simp

/-- In arbitrary characteristic, `brstCharge R G` is a homological odd element of
`oddTangentBRSTLieSuperalgebra R G`. -/
theorem isHomologicalOdd_brstCharge (R G : Type*) [CommRing R] [LieRing G] [LieAlgebra R G] :
    let _ := oddTangentBRSTLieSuperalgebra R G
    IsHomologicalOdd (prodGrading R G (G × R)) (brstCharge R G) := by
  let _ := oddTangentBRSTLieSuperalgebra R G
  refine ⟨mem_one_brstCharge R G, oddTangentBRST_bracket_brstCharge_self R G, fun z ↦ ?_⟩
  change (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G)
    ((oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) z) = 0
  simp [Prod.zero_eq_mk]

/-- Characterization of `homologicalCycles` for `brstCharge R G`: `z` is `Q`-closed iff
`z.2.1 = 0`. -/
theorem mem_homologicalCycles_brstCharge_iff (R G : Type*) [CommRing R]
    [LieRing G] [LieAlgebra R G] {z : G × (G × R)} :
    let _ := oddTangentBRSTLieSuperalgebra R G
    z ∈ homologicalCycles (prodGrading R G (G × R)) (brstCharge R G) ↔ z.2.1 = 0 := by
  let _ := oddTangentBRSTLieSuperalgebra R G; dsimp only; rw [mem_homologicalCycles_iff]
  change (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) z = 0 ↔ z.2.1 = 0
  simp [Prod.ext_iff]

/-- The `Q`-exact submodule `homologicalBoundaries` of `brstCharge R G` coincides with the entire
even part `prodGrading R G (G × R) 0 = G × {(0, 0)}`. -/
theorem homologicalBoundaries_brstCharge_eq_zero (R G : Type*) [CommRing R] [LieRing G]
    [LieAlgebra R G] :
    let _ := oddTangentBRSTLieSuperalgebra R G
    homologicalBoundaries (prodGrading R G (G × R)) (brstCharge R G) =
      prodGrading R G (G × R) 0 := by
  let _ := oddTangentBRSTLieSuperalgebra R G; dsimp only; ext z
  rw [mem_homologicalBoundaries_iff, mem_prodGrading_zero_iff]
  change (∃ y, (oddTangentBRSTLieSuperalgebra R G).bracket (brstCharge R G) y = z) ↔ z.2 = 0
  refine ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, oddTangentBRST_bracket_brstCharge_apply]; rfl,
    fun hz ↦ ⟨(0, (z.1, 0)), by
      rw [oddTangentBRST_bracket_brstCharge_odd]
      exact Prod.ext rfl hz.symm⟩⟩

/-- Non-abelian sign-sensitivity of the exact BRST commutator identity: when `2` is invertible in
`R` and `⁅a, b⁆ ≠ 0` in `G`, the odd primitives `x = (0, (a, 0))` and `y = (0, (b, 0))` in
`oddTangentBRSTLieSuperalgebra R G` satisfy `[[Q, x], [Q, y]] ≠ +[Q, [y, [Q, x]]]`. -/
theorem oddTangentBRST_bracket_exact_exact_ne_pos_of_lie_ne_zero {R G : Type*} [CommRing R]
    [Invertible (2 : R)] [LieRing G] [LieAlgebra R G] {a b : G} (hab : ⁅a, b⁆ ≠ 0) :
    let _ := oddTangentBRSTLieSuperalgebra R G
    let ℒ := prodGrading R G (G × R)
    let Q := brstCharge R G
    let x : G × (G × R) := (0, (a, 0))
    let y : G × (G × R) := (0, (b, 0))
    bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) ≠
      bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) := by
  let _ := oddTangentBRSTLieSuperalgebra R G; dsimp only; intro heq
  have hfst : ⁅a, b⁆ = ⁅b, a⁆ := by
    simpa [oddTangentBRST_bracket_brstCharge_odd, oddTangentBRST_bracket_apply] using
      congrArg Prod.fst heq
  have h2 : (2 : R) • ⁅a, b⁆ = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hfst, ← lie_skew b a]
    exact add_neg_cancel ⁅a, b⁆
  exact hab (eq_zero_of_two_smul_eq_zero (R := R) h2)

/-- Concrete non-abelian sign-sensitivity witness on `Matrix (Fin 2) (Fin 2) ℚ` inside
`oddTangentBRSTLieSuperalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem oddTangentBRST_sign_sensitive_matrix_rat :
    let G := Matrix (Fin 2) (Fin 2) ℚ
    let _ : LieRing G := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ G := LieAlgebra.ofAssociativeAlgebra
    let _ := oddTangentBRSTLieSuperalgebra ℚ G
    let ℒ := prodGrading ℚ G (G × ℚ)
    let Q := brstCharge ℚ G
    ∃ x y : G × (G × ℚ),
      x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧
        bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) = -bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) ∧
        bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) ≠ bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) := by
  let G := Matrix (Fin 2) (Fin 2) ℚ
  let _ : LieRing G := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ G := LieAlgebra.ofAssociativeAlgebra
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let _ := oddTangentBRSTLieSuperalgebra ℚ G; dsimp only
  let a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let b : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have hab : (⁅a, b⁆ : G) ≠ 0 := fun h0 ↦ by
    have h00 : ((a * b - b * a : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℚ) = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h0
    have h1 : ((a * b - b * a : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℚ) = 1 := by simp [a, b]
    exact one_ne_zero (h1.symm.trans h00)
  exact ⟨(0, (a, 0)), (0, (b, 0)), by simp, by simp,
    (isHomologicalOdd_brstCharge ℚ G).bracket_exact_exact_eq_neg (by simp) (0, (b, 0)),
    oddTangentBRST_bracket_exact_exact_ne_pos_of_lie_ne_zero hab⟩

/-- Concrete non-abelian sign-sensitivity witness on `sl₂(ℚ)` inside
`oddTangentBRSTLieSuperalgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)`. -/
theorem oddTangentBRST_sign_sensitive_sl2_rat :
    let G := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
    let _ := oddTangentBRSTLieSuperalgebra ℚ G
    let ℒ := prodGrading ℚ G (G × ℚ)
    let Q := brstCharge ℚ G
    ∃ x y : G × (G × ℚ),
      x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧
        bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) = -bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) ∧
        bracket ℒ (bracket ℒ Q x) (bracket ℒ Q y) ≠ bracket ℒ Q (bracket ℒ y (bracket ℒ Q x)) := by
  let G := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let _ := oddTangentBRSTLieSuperalgebra ℚ G; dsimp only
  let a : G :=
    ⟨Matrix.single 0 1 1, Matrix.trace_single_eq_of_ne (0 : Fin 2) (1 : Fin 2) (1 : ℚ) (by decide)⟩
  let b : G :=
    ⟨Matrix.single 1 0 1, Matrix.trace_single_eq_of_ne (1 : Fin 2) (0 : Fin 2) (1 : ℚ) (by decide)⟩
  have hab : ⁅a, b⁆ ≠ 0 := fun h0 ↦ by
    have h00 : ((a.val * b.val - b.val * a.val : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℚ) = 0 :=
      congrArg (fun M : G ↦ M.val 0 0) h0
    have h1 : ((a.val * b.val - b.val * a.val : Matrix (Fin 2) (Fin 2) ℚ) 0 0 : ℚ) = 1 := by
        simp [a, b]
    exact one_ne_zero (h1.symm.trans h00)
  exact ⟨(0, (a, 0)), (0, (b, 0)), by simp, by simp,
    (isHomologicalOdd_brstCharge ℚ G).bracket_exact_exact_eq_neg (by simp) (0, (b, 0)),
    oddTangentBRST_bracket_exact_exact_ne_pos_of_lie_ne_zero hab⟩

end OddTangent

end LieSuperalgebra
