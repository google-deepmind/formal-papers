module

public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bang's Sign-Vector Matrix Inequality

This module develops Bang's sign-vector inequality for finite symmetric matrices over linearly
ordered commutative rings, together with the `{±1}` sign-vector API, the quadratic objective
used in the coordinate-flip maximizer argument, the Gram-matrix specialization `V * Vᵀ`, and
concrete `2 × 2` non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- `Matrix.bangSignVec`: maps a boolean sign assignment `ε : κ → Bool` to a `{±1}` vector in `R`,
  with `@[simp]` lemmas `bangSignVec_true`, `bangSignVec_false`, `bangSignVec_sq`,
  `bangSignVec_mul_self`, `bangSignVec_abs`, `bangSignVec_update_same`, and
  `bangSignVec_update_ne`.
- `Matrix.bangQuadratic`: the quadratic form
  `(M *ᵥ (θ * bangSignVec ε)) ⬝ᵥ (θ * bangSignVec ε) - 2 * ((θ * bangSignVec ε) ⬝ᵥ ζ)`
  maximized in Bang's proof, with exact single-coordinate flip identity
  `Matrix.IsSymm.bangQuadratic_sub_update_not`.
- `Matrix.IsSymm.exists_bangSignVec_mulVec_sub_ge` and
  `Matrix.IsSymm.exists_bangSign_mulVec_sub_ge`: Bang's lemma over any `[CommRing R]` with
  `[LinearOrder R] [IsStrictOrderedRing R]`, yielding a sign vector `ε` with
  `M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t|` for all `t`.
- `Matrix.exists_bangSignVec_mulVec_transpose_sub_ge` and
  `Matrix.exists_bangSign_mulVec_transpose_sub_ge`: Gram-matrix `V * Vᵀ` corollaries giving
  `(∑ j, V t j ^ 2) * θ t ≤ |((V * Vᵀ) *ᵥ fun i ↦ θ i * ε i) t - ζ t|`.
- `Matrix.exists_bangSign_fin2_pos_witness`, `Matrix.exists_bangSign_fin2_neg_diag_witness`,
  `Matrix.not_exists_bangSign_fin2_of_not_isSymm`, and
  `Matrix.not_exists_bangSign_fin2_of_neg_weight`: concrete `Fin 2` non-vacuity and sharpness
  witnesses over `ℤ`.

## References

* Igor Araujo, József Balogh, Letícia Mattos, *New Lower Bounds For Essential Covers Of The
  Cube*, arXiv:2209.00140 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Section 1: Boolean Sign Vectors -/

section BangSignVec

variable {κ R : Type*}

/-- Map a boolean sign assignment `ε : κ → Bool` to a `{±1}`-valued vector in `R`. -/
def bangSignVec [One R] [Neg R] (ε : κ → Bool) (i : κ) : R :=
  if ε i then 1 else -1

/-- Definitional unfolding of `Matrix.bangSignVec` as a function. -/
theorem bangSignVec_def [One R] [Neg R] (ε : κ → Bool) :
    (bangSignVec ε : κ → R) = fun i ↦ if ε i then 1 else -1 :=
  rfl

/-- Pointwise evaluation of `Matrix.bangSignVec`. -/
theorem bangSignVec_apply [One R] [Neg R] (ε : κ → Bool) (i : κ) :
    (bangSignVec ε i : R) = if ε i then 1 else -1 :=
  rfl

@[simp, grind =]
theorem bangSignVec_true [One R] [Neg R] (i : κ) :
    (bangSignVec (fun _ : κ ↦ true) i : R) = 1 :=
  rfl

@[simp, grind =]
theorem bangSignVec_false [One R] [Neg R] (i : κ) :
    (bangSignVec (fun _ : κ ↦ false) i : R) = -1 :=
  rfl

/-- Every coordinate of `Matrix.bangSignVec ε` equals `1` or `-1`. -/
theorem bangSignVec_eq_one_or_neg_one [One R] [Neg R] (ε : κ → Bool) (i : κ) :
    (bangSignVec ε i : R) = 1 ∨ (bangSignVec ε i : R) = -1 := by
  by_cases h : ε i <;> simp [bangSignVec, h]

@[simp, grind =]
theorem bangSignVec_sq [Ring R] (ε : κ → Bool) (i : κ) :
    (bangSignVec ε i : R) ^ 2 = 1 := by
  by_cases h : ε i <;> simp [bangSignVec, h]

@[simp, grind =]
theorem bangSignVec_mul_self [Ring R] (ε : κ → Bool) (i : κ) :
    (bangSignVec ε i : R) * bangSignVec ε i = 1 := by
  by_cases h : ε i <;> simp [bangSignVec, h]

@[simp, grind =]
theorem bangSignVec_abs [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (ε : κ → Bool) (i : κ) :
    |(bangSignVec ε i : R)| = 1 := by
  by_cases h : ε i <;> simp [bangSignVec, h]

@[simp, grind =]
theorem bangSignVec_update_same [One R] [Neg R] [DecidableEq κ]
    (ε : κ → Bool) (t : κ) (b : Bool) :
    (bangSignVec (Function.update ε t b) t : R) = if b then 1 else -1 := by
  simp [bangSignVec]

@[simp, grind =]
theorem bangSignVec_update_ne [One R] [Neg R] [DecidableEq κ]
    (ε : κ → Bool) {t i : κ} (b : Bool) (h : i ≠ t) :
    (bangSignVec (Function.update ε t b) i : R) = bangSignVec ε i := by
  simp [bangSignVec, Function.update_of_ne h]

/-- Flipping coordinate `t` of `ε` negates coordinate `t` of `Matrix.bangSignVec ε`. -/
theorem bangSignVec_update_not_same [Ring R] [DecidableEq κ] (ε : κ → Bool) (t : κ) :
    (bangSignVec (Function.update ε t (!ε t)) t : R) = -bangSignVec ε t := by
  by_cases h : ε t <;> simp [bangSignVec, h]

end BangSignVec

/-! ### Section 2: Quadratic Objective and Coordinate-Flip Identity -/

section BangQuadratic

variable {κ R : Type*}

/-- The quadratic objective maximized in Bang's sign-vector proof:
`(M *ᵥ (θ * bangSignVec ε)) ⬝ᵥ (θ * bangSignVec ε) - 2 * ((θ * bangSignVec ε) ⬝ᵥ ζ)`. -/
def bangQuadratic [Fintype κ] [CommRing R] (M : Matrix κ κ R) (θ ζ : κ → R)
    (ε : κ → Bool) : R :=
  (M *ᵥ fun i ↦ θ i * bangSignVec ε i) ⬝ᵥ (fun i ↦ θ i * bangSignVec ε i) -
    2 * ((fun i ↦ θ i * bangSignVec ε i) ⬝ᵥ ζ)

/-- Definitional expansion of `Matrix.bangQuadratic`. -/
theorem bangQuadratic_def [Fintype κ] [CommRing R] (M : Matrix κ κ R) (θ ζ : κ → R)
    (ε : κ → Bool) :
    bangQuadratic M θ ζ ε =
      (M *ᵥ fun i ↦ θ i * bangSignVec ε i) ⬝ᵥ (fun i ↦ θ i * bangSignVec ε i) -
        2 * ((fun i ↦ θ i * bangSignVec ε i) ⬝ᵥ ζ) :=
  rfl

/-- Flipping coordinate `t` of `ε` changes `Matrix.bangQuadratic` by a factored expression in
the `t`-th coordinate of `(M *ᵥ (θ * bangSignVec ε)) - ζ` whenever `M` is symmetric. -/
theorem IsSymm.bangQuadratic_sub_update_not [Fintype κ] [DecidableEq κ] [CommRing R]
    {M : Matrix κ κ R} (hM : M.IsSymm) (θ ζ : κ → R) (ε : κ → Bool) (t : κ) :
    bangQuadratic M θ ζ ε - bangQuadratic M θ ζ (Function.update ε t (!ε t)) =
      4 * (θ t * (bangSignVec ε t * ((M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t) -
        M t t * θ t)) := by
  let v : κ → R := fun i ↦ θ i * bangSignVec ε i
  let v' : κ → R := fun i ↦ θ i * bangSignVec (Function.update ε t (!ε t)) i
  let w : κ → R := Pi.single t (2 * v t)
  have hv' : v' = v - w := by
    ext i
    by_cases hi : i = t
    · subst hi
      simp only [v', v, w, Pi.sub_apply, Pi.single_eq_same, bangSignVec_update_not_same]
      ring
    · simp [v', v, w, hi]
  have hsymm_dot : (M *ᵥ w) ⬝ᵥ v = (M *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq]
  have hw_dot : ∀ u : κ → R, u ⬝ᵥ w = u t * (2 * v t) := by
    intro u
    simp [dotProduct, w, Pi.single_apply]
  have hMw_dot : (M *ᵥ w) ⬝ᵥ w = M t t * (2 * v t) * (2 * v t) := by
    rw [hw_dot]
    simp [mulVec, dotProduct, w, Pi.single_apply, mul_assoc]
  have h_quad :
      (M *ᵥ v') ⬝ᵥ v' =
        (M *ᵥ v) ⬝ᵥ v - 2 * ((M *ᵥ v) ⬝ᵥ w) + (M *ᵥ w) ⬝ᵥ w := by
    rw [hv', mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_dot]
    ring
  have h_lin : v' ⬝ᵥ ζ = v ⬝ᵥ ζ - w ⬝ᵥ ζ := by
    rw [hv', sub_dotProduct]
  have h_wζ : w ⬝ᵥ ζ = ζ t * (2 * v t) := by
    rw [dotProduct_comm, hw_dot]
  have h_diff :
      bangQuadratic M θ ζ ε - bangQuadratic M θ ζ (Function.update ε t (!ε t)) =
        4 * (v t * ((M *ᵥ v) t - ζ t) - M t t * (v t * v t)) := by
    simp only [bangQuadratic]
    change (M *ᵥ v) ⬝ᵥ v - 2 * (v ⬝ᵥ ζ) - ((M *ᵥ v') ⬝ᵥ v' - 2 * (v' ⬝ᵥ ζ)) = _
    rw [h_quad, h_lin, hw_dot, hMw_dot, h_wζ]
    ring
  rw [h_diff]
  have hvv : v t * v t = θ t * θ t := by
    calc
      v t * v t = (θ t * θ t) * (bangSignVec ε t * bangSignVec ε t) := by
        simp only [v]; ring
      _ = θ t * θ t := by rw [bangSignVec_mul_self, mul_one]
  rw [hvv]
  simp only [v]
  ring

end BangQuadratic

/-! ### Section 3: Bang's Sign-Vector Matrix Inequality and Gram Corollary -/

section BangTheorem

variable {κ ι R : Type*}

/-- **Bang's matrix inequality** (sign-vector form): for any finite symmetric matrix `M` over a
linearly ordered commutative ring `R`, nonnegative weights `θ : κ → R`, and target vector
`ζ : κ → R`, there exists a boolean sign assignment `ε : κ → Bool` such that
`M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t|` for every `t : κ`. -/
theorem IsSymm.exists_bangSignVec_mulVec_sub_ge [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ] {M : Matrix κ κ R} (hM : M.IsSymm)
    {θ : κ → R} (hθ : ∀ t, 0 ≤ θ t) (ζ : κ → R) :
    ∃ ε : κ → Bool, ∀ t : κ,
      M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t| := by
  classical
  obtain ⟨ε, -, hmax⟩ := Finset.univ.exists_max_image (bangQuadratic M θ ζ) Finset.univ_nonempty
  refine ⟨ε, fun t ↦ ?_⟩
  rcases eq_or_lt_of_le (hθ t) with hθ0 | hθ_pos
  · rw [← hθ0, mul_zero]
    exact abs_nonneg _
  · have h_sub_nonneg :
        0 ≤ bangQuadratic M θ ζ ε - bangQuadratic M θ ζ (Function.update ε t (!ε t)) :=
      sub_nonneg.mpr (hmax _ (Finset.mem_univ _))
    rw [hM.bangQuadratic_sub_update_not θ ζ ε t] at h_sub_nonneg
    have h4 : (0 : R) < 4 := by positivity
    have h_inner_nonneg :
        0 ≤ bangSignVec ε t * ((M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t) - M t t * θ t :=
      (mul_nonneg_iff_of_pos_left hθ_pos).mp
        ((mul_nonneg_iff_of_pos_left h4).mp h_sub_nonneg)
    calc
      M t t * θ t
        ≤ bangSignVec ε t * ((M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t) :=
          sub_nonneg.mp h_inner_nonneg
      _ ≤ |bangSignVec ε t * ((M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t)| :=
          le_abs_self _
      _ = |(M *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t| := by
          rw [abs_mul, bangSignVec_abs, one_mul]

/-- **Bang's matrix inequality** (`{±1}`-vector form): for any finite symmetric matrix `M` over a
linearly ordered commutative ring `R`, nonnegative weights `θ : κ → R`, and target vector
`ζ : κ → R`, there exists `ε : κ → R` with `ε i ∈ {1, -1}` for all `i` such that
`M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t|` for every `t : κ`. -/
theorem IsSymm.exists_bangSign_mulVec_sub_ge [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ] {M : Matrix κ κ R} (hM : M.IsSymm)
    {θ : κ → R} (hθ : ∀ t, 0 ≤ θ t) (ζ : κ → R) :
    ∃ ε : κ → R, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ t : κ, M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  obtain ⟨ε, hε⟩ := hM.exists_bangSignVec_mulVec_sub_ge hθ ζ
  exact ⟨bangSignVec ε, bangSignVec_eq_one_or_neg_one ε, hε⟩

/-- **Gram-matrix corollary of Bang's inequality** (boolean sign-vector form): for any finite
matrix `V : Matrix κ ι R`, nonnegative weights `θ : κ → R`, and target vector `ζ : κ → R`,
there exists `ε : κ → Bool` such that
`(∑ j, V t j ^ 2) * θ t ≤ |((V * Vᵀ) *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t|`
for all `t : κ`. -/
theorem exists_bangSignVec_mulVec_transpose_sub_ge [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ] [Fintype ι] (V : Matrix κ ι R)
    {θ : κ → R} (hθ : ∀ t, 0 ≤ θ t) (ζ : κ → R) :
    ∃ ε : κ → Bool, ∀ t : κ,
      (∑ j, V t j ^ 2) * θ t ≤ |((V * Vᵀ) *ᵥ fun i ↦ θ i * bangSignVec ε i) t - ζ t| := by
  have hsymm : (V * Vᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  obtain ⟨ε, hε⟩ := hsymm.exists_bangSignVec_mulVec_sub_ge hθ ζ
  refine ⟨ε, fun t ↦ ?_⟩
  have hdiag : (V * Vᵀ) t t = ∑ j, V t j ^ 2 := by
    rw [Matrix.mul_apply]
    simp [sq]
  simpa only [hdiag] using hε t

/-- **Gram-matrix corollary of Bang's inequality** (`{±1}`-vector form): for any finite matrix
`V : Matrix κ ι R`, nonnegative weights `θ : κ → R`, and target vector `ζ : κ → R`, there
exists `ε : κ → R` with `ε i ∈ {1, -1}` for all `i` such that
`(∑ j, V t j ^ 2) * θ t ≤ |((V * Vᵀ) *ᵥ fun i ↦ θ i * ε i) t - ζ t|` for all `t : κ`. -/
theorem exists_bangSign_mulVec_transpose_sub_ge [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ] [Fintype ι] (V : Matrix κ ι R)
    {θ : κ → R} (hθ : ∀ t, 0 ≤ θ t) (ζ : κ → R) :
    ∃ ε : κ → R, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ t : κ, (∑ j, V t j ^ 2) * θ t ≤ |((V * Vᵀ) *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  obtain ⟨ε, hε⟩ := exists_bangSignVec_mulVec_transpose_sub_ge V hθ ζ
  exact ⟨bangSignVec ε, bangSignVec_eq_one_or_neg_one ε, hε⟩

end BangTheorem

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2` over `ℤ` with nontrivial off-diagonal entries and nonzero
target vector `ζ`. -/
theorem exists_bangSign_fin2_pos_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (θ ζ : Fin 2 → ℤ),
      M.IsSymm ∧ (∀ t, 0 ≤ θ t) ∧ M 0 1 ≠ 0 ∧ ζ ≠ 0 ∧
        ∃ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ t, M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  refine ⟨Matrix.of ![![2, 1], ![1, 2]], ![1, 1], ![1, 0], ?_, ?_, ?_, ?_,
    ![1, 1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro t
    fin_cases t <;> decide
  · decide
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro i
    fin_cases i <;> simp
  · intro t
    fin_cases t <;> decide

/-- Positive witness on `Fin 2` over `ℤ` with a negative diagonal entry `M 0 0 < 0`,
illustrating that diagonal nonnegativity `0 ≤ M t t` is not required when `0 ≤ θ t`. -/
theorem exists_bangSign_fin2_neg_diag_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (θ ζ : Fin 2 → ℤ),
      M.IsSymm ∧ (∀ t, 0 ≤ θ t) ∧ M 0 0 < 0 ∧
        ∃ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ t, M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  refine ⟨Matrix.of ![![-1, 1], ![1, 2]], ![1, 1], ![0, 0], ?_, ?_, ?_,
    ![1, 1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro t
    fin_cases t <;> decide
  · decide
  · intro i
    fin_cases i <;> simp
  · intro t
    fin_cases t <;> decide

/-- Sharpness witness showing that symmetry `M.IsSymm` is essential: the `2 × 2` matrix
`[[2, 2], [-2, 2]]` over `ℤ` satisfies `0 ≤ M t t` and `0 ≤ θ t`, yet no `{±1}` vector satisfies
Bang's bound in all coordinates. -/
theorem not_exists_bangSign_fin2_of_not_isSymm :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (θ ζ : Fin 2 → ℤ),
      ¬ M.IsSymm ∧ (∀ t, 0 ≤ M t t) ∧ (∀ t, 0 ≤ θ t) ∧
        ¬ ∃ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ t, M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  refine ⟨Matrix.of ![![2, 2], ![-2, 2]], ![1, 1], ![0, 0], ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := h.apply 0 1
    simp at h01
  · intro t
    fin_cases t <;> decide
  · intro t
    fin_cases t <;> decide
  · rintro ⟨ε, hε, hbound⟩
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1
    · have h_eq : ε = ![1, 1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 1) (by decide)
    · have h_eq : ε = ![1, -1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 0) (by decide)
    · have h_eq : ε = ![-1, 1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 0) (by decide)
    · have h_eq : ε = ![-1, -1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 1) (by decide)

/-- Sharpness witness showing that nonnegativity `∀ t, 0 ≤ θ t` is essential: for the symmetric
matrix `[[-1, 1], [1, 1]]` and weights `θ = ![-1, 1]`, no `{±1}` vector satisfies Bang's bound in
all coordinates. -/
theorem not_exists_bangSign_fin2_of_neg_weight :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℤ) (θ ζ : Fin 2 → ℤ),
      M.IsSymm ∧ ¬ (∀ t, 0 ≤ θ t) ∧
        ¬ ∃ ε : Fin 2 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
          ∀ t, M t t * θ t ≤ |(M *ᵥ fun i ↦ θ i * ε i) t - ζ t| := by
  refine ⟨Matrix.of ![![-1, 1], ![1, 1]], ![-1, 1], ![0, 0], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h0 := h 0
    simp at h0
  · rintro ⟨ε, hε, hbound⟩
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1
    · have h_eq : ε = ![1, 1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 1) (by decide)
    · have h_eq : ε = ![1, -1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 0) (by decide)
    · have h_eq : ε = ![-1, 1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 0) (by decide)
    · have h_eq : ε = ![-1, -1] := by ext i; fin_cases i <;> assumption
      exact absurd (h_eq ▸ hbound 1) (by decide)

end Witnesses

end Matrix
