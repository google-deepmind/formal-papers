module

public import PaperLib.LinearAlgebra.Matrix.HadamardFactorization
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Real Row Span and Rank Invariance for Integer Matrices

This module develops the real row span `Matrix.realRowSpan A` of an integer matrix
`A : Matrix κ Ω ℤ` as an `ℝ`-submodule of `Ω → ℝ`, together with its vector-multiplication
characterization, identification of its real dimension with the integer matrix rank `A.rank`
via `Matrix.rank_map_intCast_field`, and rank bounds when a nonzero vector (in particular the
all-ones vector) lies in the real row span.

## Main declarations

- `Matrix.realRowSpan`: the `ℝ`-submodule of `Ω → ℝ` spanned by the rows of `A` cast to `ℝ`.
- `Matrix.realRowSpan_def`: unfolding identity for `Matrix.realRowSpan`.
- `Matrix.mem_realRowSpan_iff_exists_vecMul`: membership characterization `v ∈ A.realRowSpan`
  via `∃ η : κ → ℝ, (A.map (Int.castRingHom ℝ)).vecMul η = v`.
- `Matrix.finrank_realRowSpan_eq_rank_map`: equality
  `Module.finrank ℝ A.realRowSpan = (A.map (Int.castRingHom ℝ)).rank`.
- `Matrix.finrank_realRowSpan`: equality `Module.finrank ℝ A.realRowSpan = A.rank`.
- `Matrix.one_le_rank_of_mem_realRowSpan`: lower bound `1 ≤ A.rank` whenever `A.realRowSpan`
  contains a nonzero vector.
- `Matrix.one_le_rank_of_one_mem_realRowSpan`: lower bound `1 ≤ A.rank` whenever `Ω` is nonempty
  and `(1 : Ω → ℝ) ∈ A.realRowSpan`.
- `Matrix.rank_bounds_of_one_mem_realRowSpan`: two-sided rank bounds
  `1 ≤ A.rank ∧ A.rank ≤ Fintype.card Ω` under `(1 : Ω → ℝ) ∈ A.realRowSpan`.

## References

* Wayne A. Johnson, *Exponential Hilbert series and hierarchical log-linear models*,
  arXiv:2211.03765 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section RealRowSpan

variable {κ Ω : Type*}

/-- The `ℝ`-submodule of `Ω → ℝ` spanned by the rows of an integer matrix `A : Matrix κ Ω ℤ`
after casting entries to `ℝ`. -/
noncomputable def realRowSpan (A : Matrix κ Ω ℤ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).row)

/-- Unfolding formula for `Matrix.realRowSpan`. -/
theorem realRowSpan_def (A : Matrix κ Ω ℤ) :
    A.realRowSpan = Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).row) := by
  rw [realRowSpan]

/-- A real vector lies in `A.realRowSpan` if and only if it is of the form `ηᵀ A` for some
parameter vector `η : κ → ℝ`. -/
theorem mem_realRowSpan_iff_exists_vecMul [Fintype κ] {A : Matrix κ Ω ℤ} {v : Ω → ℝ} :
    v ∈ A.realRowSpan ↔ ∃ η : κ → ℝ, (A.map (Int.castRingHom ℝ)).vecMul η = v := by
  rw [realRowSpan_def, ← _root_.range_vecMulLinear]
  rfl

/-- The real dimension of `A.realRowSpan` equals the rank of the real-cast matrix
`A.map (Int.castRingHom ℝ)`. -/
theorem finrank_realRowSpan_eq_rank_map [Finite κ] [Finite Ω] (A : Matrix κ Ω ℤ) :
    Module.finrank ℝ A.realRowSpan = (A.map (Int.castRingHom ℝ)).rank := by
  rw [realRowSpan_def, Matrix.finrank_span_range_row]

/-- The real dimension of `A.realRowSpan` equals the integer matrix rank `A.rank`. -/
@[simp]
theorem finrank_realRowSpan [Finite κ] [Finite Ω] (A : Matrix κ Ω ℤ) :
    Module.finrank ℝ A.realRowSpan = A.rank := by
  rw [finrank_realRowSpan_eq_rank_map]
  simpa only [Int.coe_castRingHom] using Matrix.rank_map_intCast_field (K := ℝ) A

/-- If `A.realRowSpan` contains a nonzero vector, then `1 ≤ A.rank`. -/
theorem one_le_rank_of_mem_realRowSpan [Finite κ] [Finite Ω]
    {A : Matrix κ Ω ℤ} {v : Ω → ℝ} (hv : v ∈ A.realRowSpan) (hv0 : v ≠ 0) :
    1 ≤ A.rank := by
  rw [← finrank_realRowSpan]
  have hv_ne : (⟨v, hv⟩ : A.realRowSpan) ≠ 0 := fun h0 ↦ hv0 (congr_arg Subtype.val h0)
  have : Nontrivial A.realRowSpan := ⟨⟨⟨v, hv⟩, 0, hv_ne⟩⟩
  exact Module.finrank_pos

/-- If `Ω` is nonempty and the all-ones vector belongs to `A.realRowSpan`, then `1 ≤ A.rank`. -/
theorem one_le_rank_of_one_mem_realRowSpan [Finite κ] [Finite Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) : 1 ≤ A.rank := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  exact one_le_rank_of_mem_realRowSpan h1 fun h0 ↦ one_ne_zero (congr_fun h0 x₀)

/-- Under `[Nonempty Ω]` and `(1 : Ω → ℝ) ∈ A.realRowSpan`, the integer matrix rank satisfies
`1 ≤ A.rank` and `A.rank ≤ Fintype.card Ω`. -/
theorem rank_bounds_of_one_mem_realRowSpan [Finite κ] [Fintype Ω] [Nonempty Ω]
    {A : Matrix κ Ω ℤ} (h1 : (1 : Ω → ℝ) ∈ A.realRowSpan) :
    1 ≤ A.rank ∧ A.rank ≤ Fintype.card Ω :=
  ⟨one_le_rank_of_one_mem_realRowSpan h1, A.rank_le_card_width⟩

end RealRowSpan

end Matrix
