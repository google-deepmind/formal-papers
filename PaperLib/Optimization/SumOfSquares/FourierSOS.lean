module

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Optimization.SumOfSquares.ChordalPSD
public import Mathlib.Combinatorics.SimpleGraph.Cayley

import Mathlib.Data.ZMod.Basic

/-!
# Sparse Fourier Sums of Squares on Finite Abelian Groups (Fawzi–Saunderson–Parrilo)

This module defines Fourier support (`Optimization.SumOfSquares.IsFourierSupportedOn`) and sparse
Fourier sum-of-squares representations (`Optimization.SumOfSquares.IsFourierSOS`) on finite
additive abelian groups, and proves Theorem 1 of Fawzi–Saunderson–Parrilo (2016): every
nonnegative real-valued function on a finite additive abelian group `G` whose discrete Fourier
transform is supported on `S ⊆ AddChar G ℂ` admits a Fourier sum-of-squares representation
supported on any shifted maximal-clique union of a chordal graph `Γ` covering
`SimpleGraph.addCayley S`.

## Main declarations

- `Optimization.SumOfSquares.IsFourierSupportedOn`,
  `Optimization.SumOfSquares.isFourierSupportedOn_iff_exists_sum`
- `Optimization.SumOfSquares.IsFourierSOS`,
  `Optimization.SumOfSquares.isFourierSOS_iff_complex_mul_star`,
  `Optimization.SumOfSquares.nonneg_of_isFourierSOS`
- `Optimization.SumOfSquares.isFourierSOS_of_chordalCover`: Fawzi–Saunderson–Parrilo Theorem 1
- `Optimization.SumOfSquares.isFourierSOS_const_one`,
  `Optimization.SumOfSquares.isFourierSOS_zmodTwo_indicator_zero`,
  `Optimization.SumOfSquares.not_isFourierSOS_of_exists_neg`: concrete examples

## References

* Ahmad Al-Sulami, Hamza Fawzi, Shengding Sun, *Exact algorithms for quadratic optimization over
  roots of unity*, arXiv:2508.02006 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder

namespace Optimization.SumOfSquares

/-! ### Fourier Support -/

section FourierSupport

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A function `f : G → ℂ` on a finite additive abelian group `G` is Fourier-supported on a
character set `S : Set (AddChar G ℂ)` if every character `χ` with `AddChar.dft f χ ≠ 0` lies in
`S`. -/
@[expose] def IsFourierSupportedOn (f : G → ℂ) (S : Set (AddChar G ℂ)) : Prop :=
  ∀ χ : AddChar G ℂ, AddChar.dft f χ ≠ 0 → χ ∈ S

/-- Definitional expansion of `Optimization.SumOfSquares.IsFourierSupportedOn`. -/
lemma isFourierSupportedOn_def (f : G → ℂ) (S : Set (AddChar G ℂ)) :
    IsFourierSupportedOn f S = ∀ χ : AddChar G ℂ, AddChar.dft f χ ≠ 0 → χ ∈ S := rfl

/-- Logical characterization of `Optimization.SumOfSquares.IsFourierSupportedOn`. -/
theorem isFourierSupportedOn_iff {f : G → ℂ} {S : Set (AddChar G ℂ)} :
    IsFourierSupportedOn f S ↔ ∀ χ : AddChar G ℂ, AddChar.dft f χ ≠ 0 → χ ∈ S := Iff.rfl

/-- Equivalent character-expansion form of `IsFourierSupportedOn`: `f` is Fourier-supported on `S`
if and only if `f` is a complex linear combination of characters in `S`. -/
theorem isFourierSupportedOn_iff_exists_sum {f : G → ℂ} {S : Set (AddChar G ℂ)} :
    IsFourierSupportedOn f S ↔
      ∃ c : AddChar G ℂ → ℂ, (∀ χ, χ ∉ S → c χ = 0) ∧ ∀ x : G, f x = ∑ χ, c χ * χ x := by
  classical
  constructor
  · intro hf
    refine ⟨fun χ ↦ (Fintype.card G : ℂ)⁻¹ * AddChar.dft f χ, fun χ hχ ↦ ?_, fun x ↦ ?_⟩
    · have h0 : AddChar.dft f χ = 0 := by_contra fun hne ↦ hχ (hf χ hne)
      dsimp only
      rw [h0, mul_zero]
    · have hinv := AddChar.dftInv_dft_apply f x
      rw [AddChar.dftInv_apply, smul_eq_mul, Finset.mul_sum] at hinv
      rw [← hinv]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      simp only [smul_eq_mul]
      ring
  · rintro ⟨c, hc, hf⟩ χ hne
    by_contra hnot
    apply hne
    have hfun : f = fun x ↦ ∑ ψ : AddChar G ℂ, c ψ * ψ x := funext hf
    rw [hfun, AddChar.dft_apply]
    have hswap :
        ∑ x : G, χ (-x) • ∑ ψ : AddChar G ℂ, c ψ * ψ x =
          ∑ ψ : AddChar G ℂ, c ψ * ∑ x : G, star (χ x) * ψ x := by
      simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun ψ _ ↦ ?_
    rw [AddChar.sum_star_mul_eq_ite]
    by_cases hχψ : χ = ψ
    · subst hχψ; simp [hc χ hnot]
    · simp [hχψ]

/-- The zero function is Fourier-supported on every character set `S`. -/
theorem isFourierSupportedOn_zero (S : Set (AddChar G ℂ)) :
    IsFourierSupportedOn (0 : G → ℂ) S := by
  intro χ hne
  simp at hne

/-- `IsFourierSupportedOn` is closed under pointwise addition. -/
theorem IsFourierSupportedOn.add {f g : G → ℂ} {S : Set (AddChar G ℂ)}
    (hf : IsFourierSupportedOn f S) (hg : IsFourierSupportedOn g S) :
    IsFourierSupportedOn (f + g) S := by
  intro χ hne
  rw [AddChar.dft_add, Pi.add_apply] at hne
  by_contra hnot
  have hf0 : AddChar.dft f χ = 0 := by_contra fun h ↦ hnot (hf χ h)
  have hg0 : AddChar.dft g χ = 0 := by_contra fun h ↦ hnot (hg χ h)
  exact hne (by rw [hf0, hg0, add_zero])

/-- `IsFourierSupportedOn` is closed under complex scalar multiplication. -/
theorem IsFourierSupportedOn.smul (c : ℂ) {f : G → ℂ} {S : Set (AddChar G ℂ)}
    (hf : IsFourierSupportedOn f S) : IsFourierSupportedOn (c • f) S := by
  intro χ hne
  rw [AddChar.dft_smul, Pi.smul_apply, smul_eq_mul] at hne
  exact hf χ (right_ne_zero_of_mul hne)

/-- Monotonicity of `IsFourierSupportedOn` with respect to subset inclusion `S ⊆ T`. -/
theorem IsFourierSupportedOn.mono {f : G → ℂ} {S T : Set (AddChar G ℂ)}
    (hf : IsFourierSupportedOn f S) (hST : S ⊆ T) : IsFourierSupportedOn f T :=
  fun χ hne ↦ hST (hf χ hne)

/-- A single character `χ ∈ S` is Fourier-supported on `S`. -/
theorem isFourierSupportedOn_char {χ : AddChar G ℂ} {S : Set (AddChar G ℂ)} (hχ : χ ∈ S) :
    IsFourierSupportedOn (fun x : G ↦ χ x) S := by
  classical
  rw [isFourierSupportedOn_iff_exists_sum]
  refine ⟨fun ψ ↦ if ψ = χ then 1 else 0, fun ψ hψ ↦ ?_, fun x ↦ ?_⟩
  · have hne : ψ ≠ χ := fun h ↦ hψ (h ▸ hχ)
    simp [hne]
  · simp

/-- Finite sums of functions Fourier-supported on `S` remain Fourier-supported on `S`. -/
theorem IsFourierSupportedOn.sum {ι : Type*} {s : Finset ι} {f : ι → G → ℂ}
    {S : Set (AddChar G ℂ)} (hf : ∀ i ∈ s, IsFourierSupportedOn (f i) S) :
    IsFourierSupportedOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isFourierSupportedOn_zero S
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + (fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end FourierSupport

/-! ### Sparse Fourier Sums of Squares -/

section FourierSOS

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A real-valued function `f : G → ℝ` on a finite additive abelian group `G` is a Fourier sum of
squares supported on `T : Set (AddChar G ℂ)` if it can be written as
`f x = ∑ j : Fin r, ‖g j x‖ ^ 2` with each `g j : G → ℂ` Fourier-supported on `T`. -/
@[expose] def IsFourierSOS (f : G → ℝ) (T : Set (AddChar G ℂ)) : Prop :=
  ∃ (r : ℕ) (g : Fin r → G → ℂ),
    (∀ j, IsFourierSupportedOn (g j) T) ∧ ∀ x : G, f x = ∑ j : Fin r, ‖g j x‖ ^ 2

/-- Definitional expansion of `Optimization.SumOfSquares.IsFourierSOS`. -/
lemma isFourierSOS_def (f : G → ℝ) (T : Set (AddChar G ℂ)) :
    IsFourierSOS f T =
      ∃ (r : ℕ) (g : Fin r → G → ℂ),
        (∀ j, IsFourierSupportedOn (g j) T) ∧ ∀ x : G, f x = ∑ j : Fin r, ‖g j x‖ ^ 2 := rfl

/-- Logical characterization of `Optimization.SumOfSquares.IsFourierSOS`. -/
theorem isFourierSOS_iff {f : G → ℝ} {T : Set (AddChar G ℂ)} :
    IsFourierSOS f T ↔
      ∃ (r : ℕ) (g : Fin r → G → ℂ),
        (∀ j, IsFourierSupportedOn (g j) T) ∧ ∀ x : G, f x = ∑ j : Fin r, ‖g j x‖ ^ 2 := Iff.rfl

/-- Complex Hermitian-square characterization of `IsFourierSOS`: `f` is a Fourier sum of squares
supported on `T` if and only if `(f x : ℂ) = ∑ j, g j x * star (g j x)` for functions `g j`
Fourier-supported on `T`. -/
theorem isFourierSOS_iff_complex_mul_star {f : G → ℝ} {T : Set (AddChar G ℂ)} :
    IsFourierSOS f T ↔
      ∃ (r : ℕ) (g : Fin r → G → ℂ),
        (∀ j, IsFourierSupportedOn (g j) T) ∧
        ∀ x : G, (f x : ℂ) = ∑ j : Fin r, g j x * star (g j x) := by
  have hmul (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨fun ⟨r, g, hsupp, hEq⟩ ↦ ⟨r, g, hsupp, fun x ↦ ?_⟩,
    fun ⟨r, g, hsupp, hEq⟩ ↦ ⟨r, g, hsupp, fun x ↦ ?_⟩⟩
  · rw [hEq x, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hmul (g j x)).symm
  · apply Complex.ofReal_injective
    rw [hEq x, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hmul (g j x)

/-- Every Fourier sum of squares is pointwise nonnegative on `G`. -/
theorem nonneg_of_isFourierSOS {f : G → ℝ} {T : Set (AddChar G ℂ)}
    (hf : IsFourierSOS f T) (x : G) : 0 ≤ f x := by
  obtain ⟨_, g, -, hEq⟩ := hf
  rw [hEq x]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖g j x‖

/-- Monotonicity of `IsFourierSOS` with respect to frequency support inclusion `T₁ ⊆ T₂`. -/
theorem IsFourierSOS.mono {f : G → ℝ} {T₁ T₂ : Set (AddChar G ℂ)}
    (hf : IsFourierSOS f T₁) (hT : T₁ ⊆ T₂) : IsFourierSOS f T₂ := by
  obtain ⟨r, g, hsupp, hEq⟩ := hf
  exact ⟨r, g, fun j ↦ (hsupp j).mono hT, hEq⟩

/-- The zero function is a Fourier sum of squares supported on every character set `T`. -/
theorem isFourierSOS_zero (T : Set (AddChar G ℂ)) : IsFourierSOS (0 : G → ℝ) T :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, fun _ ↦ by simp⟩

/-- Fourier sums of squares supported on `T` are closed under pointwise addition. -/
theorem IsFourierSOS.add {f₁ f₂ : G → ℝ} {T : Set (AddChar G ℂ)}
    (hf₁ : IsFourierSOS f₁ T) (hf₂ : IsFourierSOS f₂ T) : IsFourierSOS (f₁ + f₂) T := by
  obtain ⟨r₁, g₁, hsupp₁, hEq₁⟩ := hf₁
  obtain ⟨r₂, g₂, hsupp₂, hEq₂⟩ := hf₂
  refine ⟨r₁ + r₂, Fin.addCases g₁ g₂, fun j ↦ ?_, fun x ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hsupp₁ i
    · simpa only [Fin.addCases_right] using hsupp₂ i
  · rw [Pi.add_apply, hEq₁ x, hEq₂ x, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · exact Finset.sum_congr rfl fun i _ ↦ by simp

/-! ### Fawzi–Saunderson–Parrilo Theorem 1 -/

/-- **Fawzi–Saunderson–Parrilo Theorem (2016, Theorem 1)**: let `G` be a finite additive abelian
group, `S ⊆ AddChar G ℂ`, and `Γ` a chordal simple graph on `AddChar G ℂ` covering
`SimpleGraph.addCayley S`. For any per-clique frequency shift `shift`, every nonnegative function
`f : G → ℝ` whose complexification is Fourier-supported on `S` is a Fourier sum of squares
supported on `⋃ C ∈ Γ.maximalCliquesFinset, (fun χ ↦ shift C + χ) '' (C : Set (AddChar G ℂ))`. -/
theorem isFourierSOS_of_chordalCover
    {S : Set (AddChar G ℂ)} {Γ : SimpleGraph (AddChar G ℂ)}
    (hcover : SimpleGraph.addCayley S ≤ Γ) (hchordal : Γ.IsChordal)
    (shift : Finset (AddChar G ℂ) → AddChar G ℂ)
    {f : G → ℝ} (hf_nonneg : ∀ x : G, 0 ≤ f x)
    (hf_supp : IsFourierSupportedOn (fun x ↦ (f x : ℂ)) S) :
    IsFourierSOS f
      (⋃ C ∈ Γ.maximalCliquesFinset, (fun χ ↦ shift C + χ) '' (C : Set (AddChar G ℂ))) := by
  classical
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u : G → AddChar G ℂ → ℂ := fun x χ ↦
    ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) * χ (-x)
  let M : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ :=
    ∑ x : G, Matrix.vecMulVec (u x) (star (u x))
  have hM_psd : M.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun x _ ↦ Matrix.posSemidef_vecMulVec_self_star (u x)
  have hM_entry (χ ψ : AddChar G ℂ) :
      M χ ψ = (Fintype.card G : ℂ)⁻¹ ^ 2 * AddChar.dft (fun x ↦ (f x : ℂ)) (χ - ψ) := by
    simp only [M, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, u, star_mul',
      Complex.star_def, Complex.conj_ofReal, AddChar.dft_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsqrt :
        ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) =
          (Fintype.card G : ℂ)⁻¹ ^ 2 * (f x : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hreal :
          (Real.sqrt (f x) / (Fintype.card G : ℝ)) * (Real.sqrt (f x) / (Fintype.card G : ℝ)) =
            (Fintype.card G : ℝ)⁻¹ ^ 2 * f x := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt (hf_nonneg x), ← sq, div_eq_mul_inv,
          inv_pow, mul_comm]
      rw [hreal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    have hchar : χ (-x) * starRingEnd ℂ (ψ (-x)) = (χ - ψ) (-x) := by
      rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, AddChar.sub_apply]
    calc ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) * χ (-x) *
            (((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (ψ (-x)))
        = (((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ)) *
            (χ (-x) * starRingEnd ℂ (ψ (-x))) := by ring
      _ = ((Fintype.card G : ℂ)⁻¹ ^ 2 * (f x : ℂ)) * (χ - ψ) (-x) := by rw [hsqrt, hchar]
      _ = (Fintype.card G : ℂ)⁻¹ ^ 2 * ((χ - ψ) (-x) * (f x : ℂ)) := by ring
  have hM_sp : M.HasSparsityPattern Γ := by
    intro χ ψ hne hnadj
    rw [hM_entry]
    have hnotCay : ¬ (SimpleGraph.addCayley S).Adj χ ψ := fun h ↦ hnadj (hcover h)
    have hnotS : χ - ψ ∉ S := by
      intro hmem
      apply hnotCay
      rw [SimpleGraph.addCayley_adj]
      refine ⟨hne, .inr ?_⟩
      simpa [sub_eq_add_neg, add_comm] using hmem
    have hdft0 : AddChar.dft (fun x ↦ (f x : ℂ)) (χ - ψ) = 0 :=
      by_contra fun h0 ↦ hnotS (hf_supp (χ - ψ) h0)
    rw [hdft0, mul_zero]
  have hrecon (x : G) :
      (f x : ℂ) = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, M χ ψ * χ x * star (ψ x) := by
    have h1 :
        ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, M χ ψ * χ x * star (ψ x) =
          ∑ y : G,
            (∑ χ : AddChar G ℂ, u y χ * χ x) *
            (∑ ψ : AddChar G ℂ, star (u y ψ) * star (ψ x)) := by
      simp only [M, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ χ : AddChar G ℂ, ∑ y : G, ∑ ψ : AddChar G ℂ,
          u y χ * star (u y ψ) * χ x * star (ψ x)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ by ring
    rw [h1]
    have hinner1 (y : G) :
        ∑ χ : AddChar G ℂ, u y χ * χ x =
          ((Real.sqrt (f y) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            if y = x then (Fintype.card G : ℂ) else 0 := by
      simp only [u, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← AddChar.sum_char_star_mul_eq_ite (x := y) (y := x)]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]
    have hinner2 (y : G) :
        ∑ ψ : AddChar G ℂ, star (u y ψ) * star (ψ x) =
          ((Real.sqrt (f y) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            if y = x then (Fintype.card G : ℂ) else 0 := by
      have hconj := congrArg star (hinner1 y)
      simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] at hconj
      have hite :
          starRingEnd ℂ (if y = x then (Fintype.card G : ℂ) else 0) =
            if y = x then (Fintype.card G : ℂ) else 0 := by
        split_ifs <;> simp
      rw [hite] at hconj
      simpa only [Complex.star_def] using hconj
    simp_rw [hinner1, hinner2]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      rw [show ((Real.sqrt (f x) / (Fintype.card G : ℝ) : ℝ) : ℂ) * (Fintype.card G : ℂ) =
          (Real.sqrt (f x) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hcard_ne]]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hf_nonneg x)]
    · intro y _ hyx; simp [hyx]
    · intro hmem; exact (hmem (Finset.mem_univ x)).elim
  obtain ⟨r, c, v, hc_mem, hv_supp, hM_decomp⟩ :=
    hM_psd.exists_chordal_vecMulVec_decomp hchordal hM_sp
  let T : Set (AddChar G ℂ) :=
    ⋃ C ∈ Γ.maximalCliquesFinset, (fun χ ↦ shift C + χ) '' (C : Set (AddChar G ℂ))
  let g : Fin r → G → ℂ := fun k x ↦ ∑ χ ∈ c k, v k χ * (shift (c k) + χ) x
  rw [isFourierSOS_iff_complex_mul_star]
  refine ⟨r, g, fun k ↦ ?_, fun x ↦ ?_⟩
  · refine IsFourierSupportedOn.sum fun χ hχ ↦ ?_
    have hmemT : shift (c k) + χ ∈ T :=
      Set.mem_biUnion (hc_mem k) ⟨χ, Finset.mem_coe.mpr hχ, rfl⟩
    exact (isFourierSupportedOn_char hmemT).smul (v k χ)
  · rw [hrecon x, hM_decomp]
    have hfactor (k : Fin r) :
        g k x * star (g k x) =
          ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
            (Matrix.vecMulVec (v k) (star (v k))) χ ψ * χ x * star (ψ x) := by
      have hg_eq : g k x = shift (c k) x * ∑ χ ∈ c k, v k χ * χ x := by
        simp only [g, AddChar.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ by ring
      have hshift_unit : shift (c k) x * star (shift (c k) x) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          AddChar.norm_apply, one_pow, Complex.ofReal_one]
      have hsum_all : ∑ χ ∈ c k, v k χ * χ x = ∑ χ : AddChar G ℂ, v k χ * χ x := by
        refine Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ ↦ ?_
        rw [hv_supp k χ hχ, zero_mul]
      rw [hg_eq, star_mul', hsum_all]
      calc shift (c k) x * (∑ χ : AddChar G ℂ, v k χ * χ x) *
              (star (shift (c k) x) * star (∑ χ : AddChar G ℂ, v k χ * χ x))
          = (shift (c k) x * star (shift (c k) x)) *
              ((∑ χ : AddChar G ℂ, v k χ * χ x) * star (∑ ψ : AddChar G ℂ, v k ψ * ψ x)) := by
            ring
        _ = (∑ χ : AddChar G ℂ, v k χ * χ x) *
              (∑ ψ : AddChar G ℂ, star (v k ψ) * star (ψ x)) := by
            rw [hshift_unit, one_mul, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun ψ _ ↦ by rw [star_mul']
        _ = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
              (Matrix.vecMulVec (v k) (star (v k))) χ ψ * χ x * star (ψ x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            simp only [Matrix.vecMulVec_apply, Pi.star_apply]
            ring
    simp_rw [hfactor]
    calc ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
            (∑ k : Fin r, Matrix.vecMulVec (v k) (star (v k))) χ ψ * χ x * star (ψ x)
        = ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ, ∑ k : Fin r,
            Matrix.vecMulVec (v k) (star (v k)) χ ψ * χ x * star (ψ x) := by
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
          simp only [Matrix.sum_apply, Finset.sum_mul]
      _ = ∑ χ : AddChar G ℂ, ∑ k : Fin r, ∑ ψ : AddChar G ℂ,
            Matrix.vecMulVec (v k) (star (v k)) χ ψ * χ x * star (ψ x) := by
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ χ : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
            Matrix.vecMulVec (v k) (star (v k)) χ ψ * χ x * star (ψ x) :=
          Finset.sum_comm

end FourierSOS

/-! ### Concrete Examples -/

section Examples

/-- The constant function `1` on any finite additive abelian group `G` is a Fourier sum of
squares supported on `{0}`. -/
theorem isFourierSOS_const_one (G : Type*) [AddCommGroup G] [Fintype G] :
    IsFourierSOS (fun _ : G ↦ (1 : ℝ)) ({0} : Set (AddChar G ℂ)) := by
  refine ⟨1, fun _ _ ↦ (1 : ℂ), fun _ ↦ ?_, fun _ ↦ by simp⟩
  have hchar : (fun _ : G ↦ (1 : ℂ)) = fun x : G ↦ (0 : AddChar G ℂ) x := by
    ext x; simp
  rw [hchar]
  exact isFourierSupportedOn_char (Set.mem_singleton 0)

/-- On `ZMod 2`, the function `f 0 = 2`, `f 1 = 0` is a Fourier sum of squares supported on
`Set.univ : Set (AddChar (ZMod 2) ℂ)`. -/
theorem isFourierSOS_zmodTwo_indicator_zero :
    IsFourierSOS (fun x : ZMod 2 ↦ if x = 0 then (2 : ℝ) else 0)
      (Set.univ : Set (AddChar (ZMod 2) ℂ)) := by
  have hcov :
      SimpleGraph.addCayley (Set.univ : Set (AddChar (ZMod 2) ℂ)) ≤
        (⊤ : SimpleGraph (AddChar (ZMod 2) ℂ)) := le_top
  have hmain := isFourierSOS_of_chordalCover hcov SimpleGraph.isChordal_top (fun _ ↦ 0)
    (f := fun x : ZMod 2 ↦ if x = 0 then (2 : ℝ) else 0)
    (fun x ↦ by split_ifs <;> norm_num) (fun _ _ ↦ Set.mem_univ _)
  exact hmain.mono (Set.subset_univ _)

/-- Any real-valued function taking a strictly negative value fails to be a Fourier sum of
squares on every character set `T`. -/
theorem not_isFourierSOS_of_exists_neg {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hneg : ∃ x : G, f x < 0) (T : Set (AddChar G ℂ)) :
    ¬ IsFourierSOS f T := by
  rintro h
  obtain ⟨x, hx⟩ := hneg
  exact not_le_of_gt hx (nonneg_of_isFourierSOS h x)

/-- On `ZMod 2`, the constant function `-1` is not a Fourier sum of squares on any character
set `T`. -/
theorem not_isFourierSOS_zmodTwo_neg_one (T : Set (AddChar (ZMod 2) ℂ)) :
    ¬ IsFourierSOS (fun _ : ZMod 2 ↦ (-1 : ℝ)) T :=
  not_isFourierSOS_of_exists_neg ⟨0, by norm_num⟩ T

end Examples

end Optimization.SumOfSquares
