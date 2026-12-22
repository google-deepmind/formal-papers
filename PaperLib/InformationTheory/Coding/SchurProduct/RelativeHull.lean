module

public import PaperLib.InformationTheory.Coding.SchurProductExt
public import PaperLib.InformationTheory.Coding.SmallHull
public import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Relative Hulls and Schur Powers of Linear Codes

This module develops the relative Euclidean hull `relativeHull C₁ C₂ = C₁ ⊓ C₂.euclideanDual`,
complements `PaperLib.InformationTheory.Coding.SmallHull` with field-level dual/dimension
identities for `Submodule.hull`, and complements
`PaperLib.InformationTheory.Coding.SchurProductExt` with Schur powers `Submodule.schurPow` and
binary Schur square properties for linear codes modeled on `Submodule R (ι → R)`.

## Main declarations

* `Submodule.relativeHull`, `Submodule.relativeHull_def`, `Submodule.mem_relativeHull`,
  `Submodule.relativeHull_le_left`, `Submodule.relativeHull_le_euclideanDual`,
  `Submodule.relativeHull_mono_left`, `Submodule.relativeHull_antitone_right`,
  `Submodule.relativeHull_bot_left`, `Submodule.relativeHull_bot_right`,
  `Submodule.relativeHull_top_left`, `Submodule.relativeHull_top_right`.
* `Submodule.euclideanDual_hull`, `Submodule.hull_eq_bot_iff_sup_euclideanDual`,
  `Submodule.finrank_sup_euclideanDual_add_finrank_hull`.
* `Submodule.schurProduct_span_one_left`, `Submodule.schurProduct_span_one_right`,
  `Submodule.schurSquare_le_iff`, `Submodule.schurPow`, `Submodule.schurPow_zero`,
  `Submodule.schurPow_succ`, `Submodule.schurPow_one`, `Submodule.schurPow_two`,
  `Submodule.schurPow_add`, `Submodule.schurPow_mono`.
* `Submodule.le_schurSquare_of_zmod_two`, `Submodule.euclideanDual_schurSquare_le_euclideanDual`,
  `Submodule.one_mem_iff_isEven_euclideanDual`, `Submodule.mem_euclideanDual_schurSquare_iff`.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003.
* H. Randriambololona, "On products and powers of linear codes under componentwise multiplication",
  *Algorithmic Arithmetic, Geometry, and Coding Theory*, Contemp. Math. 637, 2015, pp. 3–78.
* E. Camps-Moreno, H. H. López, G. L. Matthews, D. Ruano, R. San-José, and I. Soprunov,
  "An algebraic characterization of binary CSS-T codes and cyclic CSS-T codes for quantum fault
  tolerance", *Quantum Inf. Process.* 23(6), 2024.
* Eduardo Camps-Moreno, Hiram H. López, Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, et
  al., *Binary Triorthogonal and CSS-T Codes for Quantum Error Correction*, arXiv:2408.02916
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

open TauCeti

/-! ### Relative hulls and Euclidean hulls -/
section RelativeHull

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The relative Euclidean hull of `C₁` with respect to `C₂` is `C₁ ∩ C₂^⊥`. -/
def relativeHull (C₁ C₂ : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C₁ ⊓ C₂.euclideanDual

/-- Definitional expansion of `Submodule.relativeHull`. -/
theorem relativeHull_def (C₁ C₂ : Submodule R (ι → R)) :
    C₁.relativeHull C₂ = C₁ ⊓ C₂.euclideanDual := by rfl

/-- A word belongs to `C₁.relativeHull C₂` iff it belongs to `C₁` and `C₂.euclideanDual`. -/
@[simp]
theorem mem_relativeHull {C₁ C₂ : Submodule R (ι → R)} {x : ι → R} :
    x ∈ C₁.relativeHull C₂ ↔ x ∈ C₁ ∧ x ∈ C₂.euclideanDual := by rfl

/-- The relative hull of `C₁` with respect to `C₂` is contained in `C₁`. -/
theorem relativeHull_le_left (C₁ C₂ : Submodule R (ι → R)) :
    C₁.relativeHull C₂ ≤ C₁ := inf_le_left

/-- The relative hull of `C₁` with respect to `C₂` is contained in `C₂^⊥`. -/
theorem relativeHull_le_euclideanDual (C₁ C₂ : Submodule R (ι → R)) :
    C₁.relativeHull C₂ ≤ C₂.euclideanDual := inf_le_right

/-- Monotonicity of `relativeHull` in the first argument. -/
theorem relativeHull_mono_left {C₁ C₁' C₂ : Submodule R (ι → R)} (h : C₁ ≤ C₁') :
    C₁.relativeHull C₂ ≤ C₁'.relativeHull C₂ :=
  inf_le_inf_right _ h

/-- Antitonicity of `relativeHull` in the second argument. -/
theorem relativeHull_antitone_right {C₁ C₂ C₂' : Submodule R (ι → R)} (h : C₂ ≤ C₂') :
    C₁.relativeHull C₂' ≤ C₁.relativeHull C₂ :=
  inf_le_inf_left _ (euclideanDual_antitone h)

@[simp]
theorem relativeHull_bot_left (C₂ : Submodule R (ι → R)) :
    (⊥ : Submodule R (ι → R)).relativeHull C₂ = ⊥ := by
  simp [relativeHull_def]

@[simp]
theorem relativeHull_bot_right (C₁ : Submodule R (ι → R)) :
    C₁.relativeHull ⊥ = C₁ := by
  simp [relativeHull_def]

@[simp]
theorem relativeHull_top_left (C₂ : Submodule R (ι → R)) :
    (⊤ : Submodule R (ι → R)).relativeHull C₂ = C₂.euclideanDual := by
  simp [relativeHull_def]

@[simp]
theorem relativeHull_top_right (C₁ : Submodule R (ι → R)) :
    C₁.relativeHull ⊤ = ⊥ := by
  simp [relativeHull_def]

section Field

variable {K : Type*} [Field K]

/-- The Euclidean dual of `C.hull` equals `C ⊔ C.euclideanDual`. -/
@[simp]
theorem euclideanDual_hull (C : Submodule K (ι → K)) :
    C.hull.euclideanDual = C ⊔ C.euclideanDual := by
  rw [hull_def, euclideanDual_inf, euclideanDual_euclideanDual, sup_comm]

/-- `C.hull = ⊥` holds iff `C ⊔ C.euclideanDual = ⊤`. -/
theorem hull_eq_bot_iff_sup_euclideanDual (C : Submodule K (ι → K)) :
    C.hull = ⊥ ↔ C ⊔ C.euclideanDual = ⊤ := by
  constructor
  · intro h
    rw [← euclideanDual_hull, h, euclideanDual_bot_eq_top]
  · intro h
    apply euclideanDual_injective
    rw [euclideanDual_hull, h, euclideanDual_bot_eq_top]

/-- The dimensions of `C ⊔ C^⊥` and `C.hull` add up to the block length. -/
theorem finrank_sup_euclideanDual_add_finrank_hull (C : Submodule K (ι → K)) :
    Module.finrank K ↥(C ⊔ C.euclideanDual) + Module.finrank K C.hull =
      Fintype.card ι := by
  rw [← euclideanDual_hull, add_comm]
  exact finrank_add_finrank_euclideanDual C.hull

end Field

end RelativeHull

/-! ### Schur powers and repetition-span identities -/
section SchurPower

variable {R ι : Type*} [CommSemiring R]

private lemma span_one_eq_repetitionCode :
    Submodule.span R {(1 : ι → R)} = TauCeti.repetitionCode R ι := by
  ext x
  rw [Submodule.mem_span_singleton, TauCeti.mem_repetitionCode]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext; simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext; simp⟩

/-- Left Schur product with the repetition span `(1 : ι → R)` is the identity. -/
@[simp]
theorem schurProduct_span_one_left (C : Submodule R (ι → R)) :
    (Submodule.span R {(1 : ι → R)}).schurProduct C = C := by
  rw [span_one_eq_repetitionCode (R := R) (ι := ι), schurProduct_repetitionCode_left]

/-- Right Schur product with the repetition span `(1 : ι → R)` is the identity. -/
@[simp]
theorem schurProduct_span_one_right (C : Submodule R (ι → R)) :
    C.schurProduct (Submodule.span R {(1 : ι → R)}) = C := by
  rw [schurProduct_comm, schurProduct_span_one_left]

/-- `C.schurSquare ≤ D` iff every pairwise product `u * v` of elements of `C` lies in `D`. -/
theorem schurSquare_le_iff {C D : Submodule R (ι → R)} :
    C.schurSquare ≤ D ↔ ∀ u ∈ C, ∀ v ∈ C, u * v ∈ D := by
  rw [schurSquare_def, schurProduct_le_iff]

/-- The `k`-th Schur power `C^{⋆ k}` of a linear code, with `C^{⋆ 0} = Span{1}`. -/
def schurPow (C : Submodule R (ι → R)) : ℕ → Submodule R (ι → R)
  | 0 => Submodule.span R {(1 : ι → R)}
  | k + 1 => (C.schurPow k).schurProduct C

@[simp]
theorem schurPow_zero (C : Submodule R (ι → R)) :
    C.schurPow 0 = Submodule.span R {(1 : ι → R)} := by rfl

@[simp]
theorem schurPow_succ (C : Submodule R (ι → R)) (k : ℕ) :
    C.schurPow (k + 1) = (C.schurPow k).schurProduct C := by rfl

/-- The first Schur power of a code is the code itself. -/
theorem schurPow_one (C : Submodule R (ι → R)) : C.schurPow 1 = C := by
  simp [schurPow]

/-- The second Schur power of a code is its Schur square. -/
theorem schurPow_two (C : Submodule R (ι → R)) :
    C.schurPow 2 = C.schurSquare := by
  simp [schurPow, schurSquare_def]

/-- Additivity of exponents for `Submodule.schurPow`. -/
theorem schurPow_add (C : Submodule R (ι → R)) (m n : ℕ) :
    C.schurPow (m + n) = (C.schurPow m).schurProduct (C.schurPow n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, schurPow_succ, ih, schurPow_succ, schurProduct_assoc]

/-- Monotonicity of `Submodule.schurPow` in the code. -/
theorem schurPow_mono {C D : Submodule R (ι → R)} (h : C ≤ D) (k : ℕ) :
    C.schurPow k ≤ D.schurPow k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact schurProduct_mono ih h

end SchurPower

/-! ### Binary Schur squares and even duals -/
section Binary

variable {ι : Type*}

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a :=
  (by decide : ∀ x : ZMod 2, x * x = x) a

/-- Over `𝔽₂`, every codeword equals its own square, so `C ≤ C.schurSquare`. -/
theorem le_schurSquare_of_zmod_two (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    C ≤ C.schurSquare := by
  intro c hc
  have hmul : c * c = c := funext fun i ↦ zmod_two_mul_self (c i)
  simpa [hmul] using mul_mem_schurSquare hc hc

section Fintype

variable [Fintype ι]

/-- Over `𝔽₂`, `(C^{⋆ 2})^⊥ ≤ C^⊥`. -/
theorem euclideanDual_schurSquare_le_euclideanDual
    (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    C.schurSquare.euclideanDual ≤ C.euclideanDual :=
  euclideanDual_antitone (le_schurSquare_of_zmod_two C)

/-- Over `𝔽₂`, `1 ∈ D` iff `D^⊥` is an even binary code. -/
theorem one_mem_iff_isEven_euclideanDual (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    (1 : ι → ZMod 2) ∈ D ↔ BinaryCode.IsEven D.euclideanDual := by
  rw [BinaryCode.isEven_iff_one_mem_euclideanDual, euclideanDual_euclideanDual]

/-- A vector `v ∈ (C^{⋆ 2})^⊥` has zero dot product with every `u * w` (`u, w ∈ C`). -/
theorem mem_euclideanDual_schurSquare_iff {C : Submodule (ZMod 2) (ι → ZMod 2)}
    {v : ι → ZMod 2} :
    v ∈ C.schurSquare.euclideanDual ↔ ∀ u ∈ C, ∀ w ∈ C, (u * w) ⬝ᵥ v = 0 := by
  rw [schurSquare_def, schurProduct_def, mem_euclideanDual_span]
  constructor
  · intro h u hu w hw
    exact h ⟨u, hu, w, hw, rfl⟩
  · rintro h _ ⟨u, hu, w, hw, rfl⟩
    exact h u hu w hw

end Fintype

end Binary

end Submodule
