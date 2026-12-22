module

public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Lie.Sl2.ClebschGordan
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.Lie.DirectSum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Strong Lefschetz Property, Graded `sl₂`-Algebras, and Harima–Watanabe's Theorem

This module develops the strong Lefschetz property in the narrow sense for finite-dimensional
`ℕ`-graded algebras over a field `k`, its equivalence with graded `sl₂`-module structures over any
characteristic-zero field (without requiring `k` to be algebraically closed), and stability under
tensor products (Harima–Watanabe's theorem) alongside the Clebsch–Gordan decomposition and
concrete nontrivial positive and negative witnesses on trivial square-zero extensions.

## Main declarations

- `LinearMap.HasMaximalRank`, `LinearMap.hasMaximalRank_iff_injective_or_surjective`: maximal rank
  of a linear map between finite-dimensional vector spaces.
- `GradedAlgebra.hilbertPoly`, `GradedAlgebra.coeff_hilbertPoly`, `GradedAlgebra.mulPowLinearMap`,
  `GradedAlgebra.IsStrongLefschetzElement`, `GradedAlgebra.HasStrongLefschetzNarrow`: Hilbert
  polynomials, multiplication-by-power maps, and the strong Lefschetz property in the narrow sense.
- `GradedAlgebra.IsGradedSl2Algebra`, `GradedAlgebra.IsGradedSl2Algebra.exists_isInternal_sl2Std`,
  `GradedAlgebra.IsGradedSl2Algebra.isStrongLefschetzElement`,
  `GradedAlgebra.IsStrongLefschetzElement.exists_lieModule_sl2`: graded `sl₂`-representations,
  internal `TauCeti.Sl2Std` decompositions, and the Jordan–Lefschetz correspondence over any
  characteristic-zero field.
- `GradedAlgebra.tensorGrading`, `GradedAlgebra.IsGradedSl2Algebra.tensorProduct`,
  `GradedAlgebra.IsStrongLefschetzElement.tensorProduct`,
  `GradedAlgebra.HasStrongLefschetzNarrow.tensorProduct`,
  `GradedAlgebra.sl2Std_tensor_clebschGordan`: total-degree tensor grading, Harima–Watanabe's
  tensor product theorem, and Clebsch–Gordan decomposition.
- `GradedAlgebra.trivSqZeroExtGrading`, `GradedAlgebra.isStrongLefschetzElement_trivSqZeroExt_self`,
  `GradedAlgebra.hasStrongLefschetzNarrow_trivSqZeroExt_self`,
  `GradedAlgebra.not_hasStrongLefschetzNarrow_trivSqZeroExt_prod`: concrete nontrivial positive and
  negative witnesses on `TrivSqZeroExt k M` (`k[ε] / (ε^2)` satisfies the narrow strong Lefschetz
  property of top degree `1`, whereas `TrivSqZeroExt k (k × k)` fails it for every top degree `m`).
-/

@[expose] public section

open scoped DirectSum TensorProduct

/-! ### Maximal rank and strong Lefschetz property in the narrow sense -/

namespace LinearMap

variable {k M N : Type*} [DivisionRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- A linear map between vector spaces has *maximal rank* if both domain and codomain are
finite-dimensional and the dimension of its range equals `min (finrank k M) (finrank k N)`. -/
def HasMaximalRank (f : M →ₗ[k] N) : Prop :=
  Module.Finite k M ∧ Module.Finite k N ∧
    Module.finrank k (LinearMap.range f) = min (Module.finrank k M) (Module.finrank k N)

/-- Definitional formula for `LinearMap.HasMaximalRank`. -/
theorem hasMaximalRank_def (f : M →ₗ[k] N) :
    f.HasMaximalRank ↔
      Module.Finite k M ∧ Module.Finite k N ∧
        Module.finrank k (LinearMap.range f) = min (Module.finrank k M) (Module.finrank k N) :=
  Iff.rfl

/-- A linear map between finite-dimensional vector spaces has maximal rank if and only if it is
injective or surjective. -/
@[simp, grind =]
theorem hasMaximalRank_iff_injective_or_surjective [Module.Finite k M] [Module.Finite k N]
    (f : M →ₗ[k] N) :
    f.HasMaximalRank ↔ Function.Injective f ∨ Function.Surjective f := by
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hleN : Module.finrank k (LinearMap.range f) ≤ Module.finrank k N := Submodule.finrank_le _
  have hinj : Function.Injective f ↔ Module.finrank k (LinearMap.range f) = Module.finrank k M := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega
  have hsurj :
      Function.Surjective f ↔ Module.finrank k (LinearMap.range f) = Module.finrank k N := by
    rw [← LinearMap.range_eq_top]
    exact ⟨fun h ↦ by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩
  rw [hasMaximalRank_def, hinj, hsurj]
  simp only [show Module.Finite k M ∧ Module.Finite k N from ⟨inferInstance, inferInstance⟩,
    true_and]; omega

end LinearMap

namespace GradedAlgebra

section HilbertAndMulPow

variable (k : Type*) {A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A)

/-- The truncated Hilbert polynomial `∑_{j=0}^m dim_k(𝒜 j) X^j` in `ℕ[X]` associated with an
`ℕ`-graded `k`-algebra `𝒜` up to degree `m`. -/
noncomputable def hilbertPoly (m : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (Module.finrank k (𝒜 j)) * Polynomial.X ^ j

/-- Definitional formula for `GradedAlgebra.hilbertPoly`. -/
theorem hilbertPoly_def (m : ℕ) :
    hilbertPoly k 𝒜 m =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (Module.finrank k (𝒜 j)) * Polynomial.X ^ j := rfl

/-- The `j`-th coefficient of `hilbertPoly k 𝒜 m` is `finrank k (𝒜 j)` for `j ≤ m` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_hilbertPoly (m j : ℕ) :
    (hilbertPoly k 𝒜 m).coeff j = if j ≤ m then Module.finrank k (𝒜 j) else 0 := by
  classical rw [hilbertPoly_def, Polynomial.finsetSum_coeff]; simp

/-- The degree of `hilbertPoly k 𝒜 m` is at most `m`. -/
theorem hilbertPoly_natDegree_le (m : ℕ) : (hilbertPoly k 𝒜 m).natDegree ≤ m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦ by
    rw [coeff_hilbertPoly, ite_eq_right_iff]; intro; omega

variable {k 𝒜}

/-- Left multiplication by `ℓ ^ d` as a `k`-linear map `𝒜 j →ₗ[k] 𝒜 (j + d)` when `ℓ ∈ 𝒜 1`. -/
def mulPowLinearMap (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (j d : ℕ) : 𝒜 j →ₗ[k] 𝒜 (j + d) where
  toFun x := ⟨ℓ ^ d * x, by
    simpa only [add_comm d j, smul_eq_mul, mul_one] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded d hℓ) x.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (by simp [Algebra.mul_smul_comm])

/-- Definitional formula for `GradedAlgebra.mulPowLinearMap`. -/
theorem mulPowLinearMap_def (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (j d : ℕ) (x : 𝒜 j) :
    (mulPowLinearMap 𝒜 hℓ j d x : A) = ℓ ^ d * x := rfl

/-- Applying `mulPowLinearMap 𝒜 hℓ j d` multiplies the underlying element by `ℓ ^ d`. -/
@[simp, grind =]
theorem coe_mulPowLinearMap (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (j d : ℕ) (x : 𝒜 j) :
    (mulPowLinearMap 𝒜 hℓ j d x : A) = ℓ ^ d * x := rfl

/-- Multiplying by `ℓ ^ 0` is the identity linear map on `𝒜 j`. -/
@[simp]
theorem mulPowLinearMap_zero (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (j : ℕ) : mulPowLinearMap 𝒜 hℓ j 0 = LinearMap.id := by
  ext x; simp

/-- Composing `mulPowLinearMap` at shifts `d₁` and `d₂` multiplies by `ℓ ^ (d₁ + d₂)`. -/
theorem coe_mulPowLinearMap_mulPowLinearMap (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜]
    {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (j d₁ d₂ : ℕ) (x : 𝒜 j) :
    (mulPowLinearMap 𝒜 hℓ (j + d₁) d₂ (mulPowLinearMap 𝒜 hℓ j d₁ x) : A) =
      mulPowLinearMap 𝒜 hℓ j (d₁ + d₂) x := by
  simp only [coe_mulPowLinearMap, ← mul_assoc, ← pow_add, add_comm d₂ d₁]

end HilbertAndMulPow

section StrongLefschetz

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (m : ℕ)

/-- An element `ℓ ∈ 𝒜 1` of a finite-dimensional `ℕ`-graded algebra `A = ⨁_{j ≤ m} 𝒜 j` is a
*strong Lefschetz element* of top degree `m` if `A` is finite-dimensional over `k`, `𝒜 j = ⊥`
for `j > m`, multiplication by `ℓ ^ d` has maximal rank on every homogeneous component `𝒜 j`,
and the Hilbert function is symmetric about `m / 2`. -/
structure IsStrongLefschetzElement (ℓ : A) : Prop where
  /-- The graded algebra is finite-dimensional over `k`. -/
  finiteDimensional : FiniteDimensional k A
  /-- All homogeneous components above degree `m` vanish. -/
  grade_eq_bot : ∀ j, m < j → 𝒜 j = ⊥
  /-- The Lefschetz element is homogeneous of degree `1`. -/
  mem_one : ℓ ∈ 𝒜 1
  /-- Multiplication by `ℓ ^ d` from `𝒜 j` to `𝒜 (j + d)` has maximal rank for all `j, d`. -/
  maximal_rank : ∀ j d, (mulPowLinearMap 𝒜 mem_one j d).HasMaximalRank
  /-- The Hilbert function is symmetric: `finrank k (𝒜 j) = finrank k (𝒜 (m - j))` for `j ≤ m`. -/
  hilbert_symm : ∀ j ≤ m, Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j))

/-- A graded `k`-algebra `(A, 𝒜)` has the *strong Lefschetz property in the narrow sense* of top
degree `m` if it possesses a strong Lefschetz element `ℓ ∈ 𝒜 1`. -/
def HasStrongLefschetzNarrow : Prop := ∃ ℓ : A, IsStrongLefschetzElement k 𝒜 m ℓ

/-- Definitional characterization of `GradedAlgebra.HasStrongLefschetzNarrow`. -/
theorem hasStrongLefschetzNarrow_def :
    HasStrongLefschetzNarrow k 𝒜 m ↔ ∃ ℓ : A, IsStrongLefschetzElement k 𝒜 m ℓ := Iff.rfl

/-- Characterization of `IsStrongLefschetzElement` via injectivity/surjectivity of powers of `ℓ`. -/
theorem isStrongLefschetzElement_iff [FiniteDimensional k A] {ℓ : A} :
    IsStrongLefschetzElement k 𝒜 m ℓ ↔
      (∀ j, m < j → 𝒜 j = ⊥) ∧ ∃ hℓ : ℓ ∈ 𝒜 1,
        (∀ j d, Function.Injective (mulPowLinearMap 𝒜 hℓ j d) ∨
          Function.Surjective (mulPowLinearMap 𝒜 hℓ j d)) ∧
        (∀ j ≤ m, Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j))) :=
  ⟨fun h ↦ ⟨h.grade_eq_bot, h.mem_one, fun j d ↦
      (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp (h.maximal_rank j d),
      h.hilbert_symm⟩,
    fun ⟨hbot, hℓ, hrank, hsymm⟩ ↦ ⟨inferInstance, hbot, hℓ, fun j d ↦
      (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mpr (hrank j d), hsymm⟩⟩

variable {k 𝒜 m}

/-- On a strong Lefschetz algebra, multiplication by `ℓ ^ (m - 2 * j)` from `𝒜 j` to `𝒜 (m - j)`
is bijective for every `j` with `2 * j ≤ m`. -/
theorem IsStrongLefschetzElement.bijective_mulPowLinearMap_symm {ℓ : A}
    (h : IsStrongLefschetzElement k 𝒜 m ℓ) {j : ℕ} (hj : 2 * j ≤ m) :
    Function.Bijective (mulPowLinearMap 𝒜 h.mem_one j (m - 2 * j)) := by
  have _ := h.finiteDimensional
  have heq : Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (j + (m - 2 * j))) := by
    rw [show j + (m - 2 * j) = m - j by omega]; exact h.hilbert_symm j (by omega)
  rcases (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp
      (h.maximal_rank j (m - 2 * j)) with hinj | hsurj
  · exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩
  · exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩

/-- Multiplication by `ℓ ^ d` from `𝒜 j` to `𝒜 (j + d)` is injective whenever `2 * j + d ≤ m`. -/
theorem IsStrongLefschetzElement.injective_mulPowLinearMap {ℓ : A}
    (h : IsStrongLefschetzElement k 𝒜 m ℓ) {j d : ℕ} (hjd : 2 * j + d ≤ m) :
    Function.Injective (mulPowLinearMap 𝒜 h.mem_one j d) := fun x y hxy ↦ by
  apply (h.bijective_mulPowLinearMap_symm (by omega : 2 * j ≤ m)).1; ext1
  have hcalc (z : 𝒜 j) : (mulPowLinearMap 𝒜 h.mem_one j (m - 2 * j) z : A) =
      (mulPowLinearMap 𝒜 h.mem_one (j + d) (m - 2 * j - d)
        (mulPowLinearMap 𝒜 h.mem_one j d z) : A) := by
    rw [coe_mulPowLinearMap_mulPowLinearMap, show d + (m - 2 * j - d) = m - 2 * j by omega]
  rw [hcalc x, hcalc y, hxy]

/-- Multiplication by `ℓ ^ d` from `𝒜 j` to `𝒜 (j + d)` is surjective whenever `m ≤ 2 * j + d`. -/
theorem IsStrongLefschetzElement.surjective_mulPowLinearMap {ℓ : A}
    (h : IsStrongLefschetzElement k 𝒜 m ℓ) {j d : ℕ} (hjd : m ≤ 2 * j + d) :
    Function.Surjective (mulPowLinearMap 𝒜 h.mem_one j d) := fun z ↦ by
  by_cases htop : m < j + d
  · exact ⟨0, Subtype.ext (by
      simp only [map_zero, ZeroMemClass.coe_zero]
      exact ((Submodule.mem_bot k).mp (h.grade_eq_bot (j + d) htop ▸ z.property)).symm)⟩
  · set j' := m - (j + d)
    obtain ⟨w, hw⟩ := (h.bijective_mulPowLinearMap_symm (by omega : 2 * j' ≤ m)).2
      ⟨(z : A), by simpa only [show j' + (m - 2 * j') = j + d by omega] using z.property⟩
    refine ⟨⟨(mulPowLinearMap 𝒜 h.mem_one j' (j - j') w : A), by
      simpa only [show j' + (j - j') = j by omega] using
        (mulPowLinearMap 𝒜 h.mem_one j' (j - j') w).property⟩, Subtype.ext ?_⟩
    have hfac := coe_mulPowLinearMap_mulPowLinearMap 𝒜 h.mem_one j' (j - j') d w
    simp only [coe_mulPowLinearMap] at hfac ⊢
    rw [hfac, show (j - j') + d = m - 2 * j' by omega]; exact congrArg Subtype.val hw

/-- The Hilbert function of a strong Lefschetz algebra is weakly increasing up to `m / 2`. -/
theorem IsStrongLefschetzElement.finrank_le_of_add_le {ℓ : A}
    (h : IsStrongLefschetzElement k 𝒜 m ℓ) {j d : ℕ} (hjd : 2 * j + d ≤ m) :
    Module.finrank k (𝒜 j) ≤ Module.finrank k (𝒜 (j + d)) := by
  have _ := h.finiteDimensional
  exact LinearMap.finrank_le_finrank_of_injective (h.injective_mulPowLinearMap hjd)

/-- Symmetry of the coefficients of `hilbertPoly` for a strong Lefschetz algebra. -/
theorem IsStrongLefschetzElement.coeff_hilbertPoly_symm {ℓ : A}
    (h : IsStrongLefschetzElement k 𝒜 m ℓ) {j : ℕ} (hj : j ≤ m) :
    (hilbertPoly k 𝒜 m).coeff j = (hilbertPoly k 𝒜 m).coeff (m - j) := by
  simp only [coeff_hilbertPoly, hj, ↓reduceIte, Nat.sub_le, h.hilbert_symm j hj]

end StrongLefschetz

/-! ### Graded `sl₂`-algebras and Jordan–Lefschetz correspondence -/

section GradedSl2

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem finrank_eq_sum_range {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] [FiniteDimensional k A] (m : ℕ)
    (hbot : ∀ j, m < j → 𝒜 j = ⊥) :
    ∑ j ∈ Finset.range (m + 1), Module.finrank k (𝒜 j) = Module.finrank k A := by
  have hsup : ⨆ j : Fin (m + 1), 𝒜 j = ⊤ := top_le_iff.mp (by
    rw [← (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    refine iSup_le fun j ↦ ?_
    by_cases hj : j ≤ m
    · exact le_iSup (fun i : Fin (m + 1) ↦ 𝒜 i) ⟨j, Nat.lt_succ_of_le hj⟩
    · rw [hbot j (Nat.lt_of_not_ge hj)]; exact bot_le)
  have hfin := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    ((DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep.comp
      (Fin.val_injective (n := m + 1)))
  have htop_eq : Module.finrank k ↥(⨆ i : Fin (m + 1), (𝒜 ∘ Fin.val) i) = Module.finrank k A :=
    (LinearEquiv.ofEq _ _ hsup).finrank_eq.trans (finrank_top k A)
  rw [htop_eq] at hfin
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ Module.finrank k (𝒜 j)) (m + 1)).symm.trans hfin.symm

private theorem sum_telescoping_sl2_finrank {m : ℕ} (f : ℕ → ℕ)
    (hf_mono : ∀ j, 1 ≤ j → 2 * j ≤ m → f (j - 1) ≤ f j)
    (hf_symm : ∀ j ≤ m, f j = f (m - j)) :
    (∑ j : Fin (m / 2 + 1),
      (if (j : ℕ) = 0 then f 0 else f j - f ((j : ℕ) - 1)) * (m - 2 * (j : ℕ) + 1)) =
      ∑ j ∈ Finset.range (m + 1), f j := by
  have hcast : ∀ r : ℕ, 2 * r ≤ m →
      (∑ j ∈ Finset.range (r + 1),
        (if j = 0 then (f 0 : ℤ) else (f j : ℤ) - f (j - 1)) * (m - 2 * j + 1)) =
      2 * (∑ j ∈ Finset.range r, (f j : ℤ)) + ((m : ℤ) - 2 * r + 1) * f r := fun r ↦ by
    induction r with
    | zero => intro _; simp; ring
    | succ r ih =>
      intro hr; rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]; ring
  have hL : (∑ j : Fin (m / 2 + 1),
      (((if (j : ℕ) = 0 then f 0 else f j - f ((j : ℕ) - 1)) * (m - 2 * (j : ℕ) + 1) : ℕ) : ℤ)) =
      2 * (∑ j ∈ Finset.range (m / 2), (f j : ℤ)) +
        ((m : ℤ) - 2 * (m / 2 : ℕ) + 1) * f (m / 2) := by
    have hterm (j : Fin (m / 2 + 1)) :
        (((if (j : ℕ) = 0 then f 0 else f j - f ((j : ℕ) - 1)) * (m - 2 * (j : ℕ) + 1) : ℕ) : ℤ) =
          (if (j : ℕ) = 0 then (f 0 : ℤ) else (f j : ℤ) - f ((j : ℕ) - 1)) *
            ((m : ℤ) - 2 * (j : ℕ) + 1) := by
      have hj2 : 2 * (j : ℕ) ≤ m := by omega
      push_cast [Nat.cast_sub hj2]
      split_ifs with h0
      · rfl
      · rw [Nat.cast_sub (hf_mono j (Nat.pos_of_ne_zero h0) hj2)]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (if j = 0 then (f 0 : ℤ) else (f j : ℤ) - f (j - 1)) * ((m : ℤ) - 2 * j + 1))]
    exact hcast (m / 2) (by omega)
  have hR : (∑ j ∈ Finset.range (m + 1), (f j : ℤ)) =
      2 * (∑ j ∈ Finset.range (m / 2), (f j : ℤ)) +
        ((m : ℤ) - 2 * (m / 2 : ℕ) + 1) * f (m / 2) := by
    rw [show m + 1 = m / 2 + (m - m / 2 + 1) by omega, Finset.sum_range_add,
      Finset.sum_range_succ', Nat.add_zero]
    have hrefl : ∑ j ∈ Finset.range (m - m / 2), (f (m / 2 + (j + 1)) : ℤ) =
        ∑ j ∈ Finset.range (m - m / 2), (f j : ℤ) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (f j : ℤ)) (m - m / 2)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [hf_symm (m / 2 + (j + 1)) (by omega),
        show m - (m / 2 + (j + 1)) = m - m / 2 - 1 - j by omega]
    rw [hrefl]
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [show (2 * q) / 2 = q by omega, show 2 * q - q = q by omega]; push_cast; ring
    · rw [show (2 * q + 1) / 2 = q by omega, show 2 * q + 1 - q = q + 1 by omega,
        Finset.sum_range_succ]; push_cast; ring
  exact Int.natCast_inj.mp (by rw [Nat.cast_sum, Nat.cast_sum]; exact hL.trans hR.symm)

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A)
  [LieRingModule (SpecialLinear.sl (Fin 2) k) A]
  [LieModule k (SpecialLinear.sl (Fin 2) k) A] (m : ℕ) (ℓ : A)

/-- An `ℕ`-graded finite-dimensional `k`-algebra `(A, 𝒜)` equipped with an `sl₂`-action is a
*graded `sl₂`-algebra* of top degree `m` with lowering element `ℓ ∈ 𝒜 1` if `𝒜 j = ⊥` for `j > m`,
`f = slFinTwoBasis k 1` acts as left multiplication by `ℓ`, `e = slFinTwoBasis k 0` annihilates
`𝒜 0` and maps `𝒜 (j + 1)` into `𝒜 j`, and `h = slFinTwoBasis k 2` acts on `𝒜 j` by `m - 2j`. -/
structure IsGradedSl2Algebra : Prop where
  /-- The graded algebra is finite-dimensional over `k`. -/
  finiteDimensional : FiniteDimensional k A
  /-- All homogeneous components above degree `m` vanish. -/
  grade_eq_bot : ∀ j, m < j → 𝒜 j = ⊥
  /-- The lowering element is homogeneous of degree `1`. -/
  mem_one : ℓ ∈ 𝒜 1
  /-- The lowering generator acts by left multiplication by `ℓ`. -/
  lie_slFinTwoBasis_one : ∀ a : A, ⁅TauCeti.slFinTwoBasis k 1, a⁆ = ℓ * a
  /-- The raising generator annihilates degree zero. -/
  lie_slFinTwoBasis_zero_mem_zero : ∀ a ∈ 𝒜 0, ⁅TauCeti.slFinTwoBasis k 0, a⁆ = 0
  /-- The raising generator decreases degree by `1`. -/
  lie_slFinTwoBasis_zero_mem_succ : ∀ j (a : A), a ∈ 𝒜 (j + 1) →
    ⁅TauCeti.slFinTwoBasis k 0, a⁆ ∈ 𝒜 j
  /-- The Cartan generator acts on `𝒜 j` by multiplication by `m - 2j`. -/
  lie_slFinTwoBasis_two_mem : ∀ j (a : A), a ∈ 𝒜 j →
    ⁅TauCeti.slFinTwoBasis k 2, a⁆ = ((m : k) - 2 * (j : k)) • a

namespace IsGradedSl2Algebra

variable {k 𝒜 m ℓ}

/-- Iterating the lowering operator `d` times multiplies by `ℓ ^ d`. -/
theorem toEnd_slFinTwoBasis_one_pow (hg : IsGradedSl2Algebra k 𝒜 m ℓ) (d : ℕ) (a : A) :
    ((toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 1)) ^ d) a = ℓ ^ d * a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, hg.lie_slFinTwoBasis_one, ih,
      ← mul_assoc, pow_succ']

variable [CharZero k]

omit [CharZero k] in
private theorem decompose_lie_two [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ)
    (a : A) (i : ℕ) :
    (DirectSum.decompose 𝒜 ⁅TauCeti.slFinTwoBasis k 2, a⁆ i : A) =
      ((m : k) - 2 * (i : k)) • (DirectSum.decompose 𝒜 a i : A) :=
  (DirectSum.map_decompose_shift 𝒜 𝒜
    (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 2)).toAddMonoidHom
    id Function.injective_id (fun j x hx ↦ by
      change ⁅TauCeti.slFinTwoBasis k 2, x⁆ ∈ 𝒜 j
      rw [hg.lie_slFinTwoBasis_two_mem j x hx]; exact (𝒜 j).smul_mem _ hx) i a).symm.trans
    (hg.lie_slFinTwoBasis_two_mem i _ (DirectSum.decompose 𝒜 a i).property)

/-- On a graded `sl₂`-algebra over a characteristic-zero field, the `(m - 2j)`-eigenspace of the
Cartan element `h` is precisely `𝒜 j`. -/
theorem eigenspace_slFinTwoBasis_two [GradedAlgebra 𝒜]
    (hg : IsGradedSl2Algebra k 𝒜 m ℓ) (j : ℕ) :
    (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 2)).eigenspace
        ((m : k) - 2 * (j : k)) = 𝒜 j := by
  classical
  refine le_antisymm (fun v hv ↦ ?_) (fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply]
    exact hg.lie_slFinTwoBasis_two_mem j v hv)
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hv
  rw [← DirectSum.sum_support_decompose 𝒜 v]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; exact (DirectSum.decompose 𝒜 v i).property
  · have h1 : ((m : k) - 2 * (i : k)) • (DirectSum.decompose 𝒜 v i : A) =
        ((m : k) - 2 * (j : k)) • (DirectSum.decompose 𝒜 v i : A) := by
      rw [← hg.decompose_lie_two, hv, DirectSum.decompose_smul]; rfl
    have hdiff : ((2 : k) * ((j : k) - (i : k))) • (DirectSum.decompose 𝒜 v i : A) = 0 := by
      rw [show (2 : k) * ((j : k) - (i : k)) =
        ((m : k) - 2 * (i : k)) - ((m : k) - 2 * (j : k)) by ring, sub_smul, h1, sub_self]
    rw [(smul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun hc ↦ hij (Nat.cast_injective hc.symm)))]
    exact (𝒜 j).zero_mem

/-- Symmetry of the Hilbert function of a graded `sl₂`-algebra over any characteristic-zero field
(proved without assuming `k` is algebraically closed). -/
theorem hilbert_symm [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ) {j : ℕ} (hj : j ≤ m) :
    Module.finrank k (𝒜 j) = Module.finrank k (𝒜 (m - j)) := by
  have _ := hg.finiteDimensional
  have hsym := TauCeti.finrank_eigenspace_toEnd_neg (M := A)
    (TauCeti.isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1))
    ((m : k) - 2 * (j : k))
  rw [← TauCeti.slFinTwoBasis_two,
    show -((m : k) - 2 * (j : k)) = (m : k) - 2 * ((m - j : ℕ) : k) by rw [Nat.cast_sub hj]; ring,
    hg.eigenspace_slFinTwoBasis_two (m - j), hg.eigenspace_slFinTwoBasis_two j] at hsym
  exact hsym

/-- No nonzero vector in `𝒜 j` can be killed by the raising operator when `2 * j > m`. -/
theorem ker_raise_inf_grade_eq_bot (hg : IsGradedSl2Algebra k 𝒜 m ℓ) {j : ℕ} (hj : m < 2 * j) :
    LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) ⊓ 𝒜 j =
      ⊥ := by
  have _ := hg.finiteDimensional
  refine (Submodule.eq_bot_iff _).mpr fun v ⟨hvE, hvj⟩ ↦ by_contra fun hv0 ↦ ?_
  obtain ⟨n, hn⟩ := ((⟨hv0,
    by rw [← TauCeti.slFinTwoBasis_two]; exact hg.lie_slFinTwoBasis_two_mem j v hvj,
    by rw [← TauCeti.slFinTwoBasis_zero]
       simpa [LinearMap.mem_ker, toEnd_apply_apply] using hvE⟩ :
    (TauCeti.isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith v
      ((m : k) - 2 * (j : k)))).exists_nat
  have : ((m : ℤ) - 2 * (j : ℤ) : ℤ) = (n : ℤ) :=
    Int.cast_injective (α := k) (by push_cast; exact hn)
  omega

/-- No nonzero vector in `𝒜 j` can be killed by the lowering operator when `2 * j < m`. -/
theorem ker_lower_inf_grade_eq_bot (hg : IsGradedSl2Algebra k 𝒜 m ℓ) {j : ℕ} (hj : 2 * j < m) :
    LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 1)) ⊓ 𝒜 j =
      ⊥ := by
  have _ := hg.finiteDimensional
  refine (Submodule.eq_bot_iff _).mpr fun v ⟨hvF, hvj⟩ ↦ by_contra fun hv0 ↦ ?_
  obtain ⟨n, hn⟩ :=
    (TauCeti.hasPrimitiveVectorWith_symm_of_ne_zero_of_lie_h_eq_smul_of_lie_f_eq_zero
      (TauCeti.isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)) hv0
      (by rw [← TauCeti.slFinTwoBasis_two]; exact hg.lie_slFinTwoBasis_two_mem j v hvj)
      (by rw [← TauCeti.slFinTwoBasis_one]
          simpa [LinearMap.mem_ker, toEnd_apply_apply] using hvF)).exists_nat
  have : (2 * (j : ℤ) - (m : ℤ) : ℤ) = (n : ℤ) :=
    Int.cast_injective (α := k) (by push_cast; linear_combination hn)
  omega

private theorem injective_mulPow_one [SetLike.GradedMonoid 𝒜]
    (hg : IsGradedSl2Algebra k 𝒜 m ℓ) {j : ℕ} (hj : 2 * j < m) :
    Function.Injective (mulPowLinearMap 𝒜 hg.mem_one j 1) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hfx
  have hxmem : x ∈ LinearMap.ker (toEnd k _ A (TauCeti.slFinTwoBasis k 1)) ⊓ 𝒜 j :=
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, toEnd_apply_apply, hg.lie_slFinTwoBasis_one]
        simpa [coe_mulPowLinearMap, pow_one, Subtype.ext_iff] using hfx, hx⟩
  rw [hg.ker_lower_inf_grade_eq_bot hj, Submodule.mem_bot] at hxmem
  exact Subtype.ext hxmem

omit [LieModule k (SpecialLinear.sl (Fin 2) k) A] [CharZero k] in
private theorem decompose_lie_zero [GradedAlgebra 𝒜]
    (hg : IsGradedSl2Algebra k 𝒜 m ℓ) (a : A) (i : ℕ) :
    (DirectSum.decompose 𝒜 ⁅TauCeti.slFinTwoBasis k 0, a⁆ i : A) =
      ⁅TauCeti.slFinTwoBasis k 0, (DirectSum.decompose 𝒜 a (i + 1) : A)⁆ := by
  classical
  have hsum : ⁅TauCeti.slFinTwoBasis k 0, a⁆ =
      ∑ r ∈ (DirectSum.decompose 𝒜 a).support,
        ⁅TauCeti.slFinTwoBasis k 0, (DirectSum.decompose 𝒜 a r : A)⁆ := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]; rw [lie_sum]
  rw [hsum, DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_congr rfl fun r _ ↦ show (DirectSum.decompose 𝒜 ⁅TauCeti.slFinTwoBasis k 0,
      (DirectSum.decompose 𝒜 a r : A)⁆ i : A) = if r = i + 1 then
      ⁅TauCeti.slFinTwoBasis k 0, (DirectSum.decompose 𝒜 a r : A)⁆ else 0 by
        rcases r with _ | r
        · rw [hg.lie_slFinTwoBasis_zero_mem_zero _ (DirectSum.decompose 𝒜 a 0).property,
            DirectSum.decompose_zero, ite_eq_right (Nat.succ_ne_zero i).symm]; rfl
        · have hmem := hg.lie_slFinTwoBasis_zero_mem_succ r _ (DirectSum.decompose 𝒜 a (r +
          1)).property
          by_cases hri : r = i
          · subst hri; rw [ite_eq_left rfl, DirectSum.decompose_of_mem_same 𝒜 hmem]
          · rw [ite_eq_right (by omega), DirectSum.decompose_of_mem_ne 𝒜 hmem hri],
    Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · simp only [DFinsupp.mem_support_iff, not_not] at hmem
    rw [hmem, ZeroMemClass.coe_zero, lie_zero]

private theorem isCompl_range_mulPow_ker_raise [GradedAlgebra 𝒜]
    (hg : IsGradedSl2Algebra k 𝒜 m ℓ) (j : ℕ) :
    IsCompl (LinearMap.range (mulPowLinearMap 𝒜 hg.mem_one j 1))
      ((LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0))).comap
        (𝒜 (j + 1)).subtype) := by
  classical
  have _ := hg.finiteDimensional
  have hcomp : IsCompl
      (LinearMap.range (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 1)))
      (LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0))) := by
    simpa only [← TauCeti.slFinTwoBasis_one, ← TauCeti.slFinTwoBasis_zero] using
      (TauCeti.isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).symm
        |>.isCompl_range_toEnd_e_ker_toEnd_f (K := k) (M := A)
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  refine ⟨fun z ⟨w, hw⟩ hz2 ↦ Subtype.ext ((Submodule.disjoint_def.mp hcomp.disjoint) (z : A)
    ⟨(w : A), by
      rw [toEnd_apply_apply, hg.lie_slFinTwoBasis_one, ← hw, coe_mulPowLinearMap, pow_one]⟩
    hz2), ?_⟩
  rintro ⟨x, hx⟩ -
  obtain ⟨_, ⟨u, rfl⟩, v, hvker, hxy⟩ := Submodule.mem_sup.mp (hcomp.sup_eq_top.symm ▸ trivial :
    x ∈ LinearMap.range (toEnd k _ A (TauCeti.slFinTwoBasis k 1)) ⊔
      LinearMap.ker (toEnd k _ A (TauCeti.slFinTwoBasis k 0)))
  have hdecF : (DirectSum.decompose 𝒜 ⁅TauCeti.slFinTwoBasis k 1, u⁆ (j + 1) : A) =
      ℓ * (DirectSum.decompose 𝒜 u j : A) :=
    (DirectSum.map_decompose_shift 𝒜 𝒜
      (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 1)).toAddMonoidHom
      (· + 1) (fun _ _ h ↦ Nat.succ.inj h)
      (fun r w hw ↦ by
        change ⁅TauCeti.slFinTwoBasis k 1, w⁆ ∈ 𝒜 (r + 1); rw [hg.lie_slFinTwoBasis_one]
        simpa only [add_comm 1 r] using SetLike.mul_mem_graded hg.mem_one hw) j u).symm.trans
      (hg.lie_slFinTwoBasis_one _)
  have hdecE : (DirectSum.decompose 𝒜 v (j + 1) : A) ∈
      LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) := by
    rw [LinearMap.mem_ker, toEnd_apply_apply, ← hg.decompose_lie_zero v j,
      show ⁅TauCeti.slFinTwoBasis k 0, v⁆ = 0 from hvker, DirectSum.decompose_zero]; rfl
  have hsum_j1 : (⟨x, hx⟩ : 𝒜 (j + 1)) =
      mulPowLinearMap 𝒜 hg.mem_one j 1 (DirectSum.decompose 𝒜 u j) +
        DirectSum.decompose 𝒜 v (j + 1) := by
    ext1
    have hd : (DirectSum.decompose 𝒜 x (j + 1) : A) = x := DirectSum.decompose_of_mem_same 𝒜 hx
    rw [← hxy, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
      toEnd_apply_apply, hdecF] at hd
    rw [AddMemClass.coe_add, coe_mulPowLinearMap, pow_one]; exact hxy.symm.trans hd.symm
  rw [hsum_j1]; exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) hdecE

omit [CharZero k] in
/-- At degree `0`, `finrank k (ker E ⊓ 𝒜 0) = finrank k (𝒜 0)`. -/
theorem finrank_ker_raise_inf_grade_zero (hg : IsGradedSl2Algebra k 𝒜 m ℓ) :
    Module.finrank k
      ↥(LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) ⊓
        𝒜 0) = Module.finrank k (𝒜 0) := by
  rw [inf_of_le_right fun a ha ↦ by
    simpa [LinearMap.mem_ker, toEnd_apply_apply] using hg.lie_slFinTwoBasis_zero_mem_zero a ha]

/-- For `1 ≤ j` and `2 * j ≤ m`,
`finrank k (ker E ⊓ 𝒜 j) = finrank k (𝒜 j) - finrank k (𝒜 (j - 1))`. -/
theorem finrank_ker_raise_inf_grade [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ m) :
    Module.finrank k
      ↥(LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) ⊓
        𝒜 j) = Module.finrank k (𝒜 j) - Module.finrank k (𝒜 (j - 1)) := by
  have _ := hg.finiteDimensional
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hrank := Submodule.finrank_add_eq_of_isCompl (hg.isCompl_range_mulPow_ker_raise j')
  have hker_eq : Module.finrank k
      ((LinearMap.ker (toEnd k _ A (TauCeti.slFinTwoBasis k 0))).comap (𝒜 (j' + 1)).subtype) =
      Module.finrank k ↥(LinearMap.ker (toEnd k _ A (TauCeti.slFinTwoBasis k 0)) ⊓ 𝒜 (j' + 1)) :=
    ((Submodule.equivMapOfInjective (𝒜 (j' + 1)).subtype (Submodule.subtype_injective _) _).trans
      (LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm])))
      |>.finrank_eq
  rw [LinearMap.finrank_range_of_inj (hg.injective_mulPow_one (by omega : 2 * j' < m)),
    hker_eq] at hrank
  simp only [Nat.succ_eq_add_one]; rw [Nat.add_sub_cancel]; omega

/-- Monotonicity of the Hilbert function up to `m / 2` on a graded `sl₂`-algebra. -/
theorem finrank_le_succ_of_le [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ)
    {j : ℕ} (hj : 2 * (j + 1) ≤ m) :
    Module.finrank k (𝒜 j) ≤ Module.finrank k (𝒜 (j + 1)) := by
  have _ := hg.finiteDimensional
  have hrank := Submodule.finrank_add_eq_of_isCompl (hg.isCompl_range_mulPow_ker_raise j)
  rw [LinearMap.finrank_range_of_inj (hg.injective_mulPow_one (by omega : 2 * j < m))] at hrank
  omega

/-- **Graded `sl₂`-decomposition**: every graded `sl₂`-algebra of top degree `m` over a
characteristic-zero field decomposes as an internal direct sum of standard irreducible
`sl₂`-modules `TauCeti.Sl2Std k (m - 2 * j)` with multiplicity `finrank k (ker E ⊓ 𝒜 j)`. -/
theorem exists_isInternal_sl2Std [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ) :
    ∃ N : (j : Fin (m / 2 + 1)) →
        Fin (Module.finrank k
          ↥(LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) ⊓
            𝒜 j.val)) →
        LieSubmodule k (SpecialLinear.sl (Fin 2) k) A,
      DirectSum.IsInternal
        (fun p : Σ j : Fin (m / 2 + 1),
            Fin (Module.finrank k
              ↥(LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A
                (TauCeti.slFinTwoBasis k 0)) ⊓ 𝒜 j.val)) ↦
          (N p.1 p.2).toSubmodule) ∧
      (∀ j r,
        Nonempty (N j r ≃ₗ⁅k, SpecialLinear.sl (Fin 2) k⁆ TauCeti.Sl2Std k (m - 2 * j.val))) := by
  classical
  have _ := hg.finiteDimensional
  let E := toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)
  let ι := Σ j : Fin (m / 2 + 1), Fin (Module.finrank k ↥(LinearMap.ker E ⊓ 𝒜 j.val))
  let b (j : Fin (m / 2 + 1)) := Module.finBasis k ↥(LinearMap.ker E ⊓ 𝒜 j.val)
  let N (j : Fin (m / 2 + 1)) (r : Fin (Module.finrank k ↥(LinearMap.ker E ⊓ 𝒜 j.val))) :
      LieSubmodule k (SpecialLinear.sl (Fin 2) k) A :=
    LieSubmodule.lieSpan k _ {((b j r : ↥(LinearMap.ker E ⊓ 𝒜 j.val)) : A)}
  have hequiv : ∀ j r,
      Nonempty (N j r ≃ₗ⁅k, SpecialLinear.sl (Fin 2) k⁆ TauCeti.Sl2Std k (m - 2 * j.val)) :=
        fun j r ↦
    TauCeti.Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton
      { ne_zero := fun h0 ↦ (b j).ne_zero r (Subtype.ext h0)
        lie_h := by
          rw [← TauCeti.slFinTwoBasis_two, hg.lie_slFinTwoBasis_two_mem j.val _ (b j r).property.2,
            Nat.cast_sub (by omega : 2 * j.val ≤ m), Nat.cast_mul, Nat.cast_ofNat]
        lie_e := by rw [← TauCeti.slFinTwoBasis_zero]; exact (b j r).property.1 }
  let S : LieSubmodule k (SpecialLinear.sl (Fin 2) k) A := ⨆ p : ι, N p.1 p.2
  have hprim_mem (j : Fin (m / 2 + 1)) (x : A) (hx : x ∈ LinearMap.ker E ⊓ 𝒜 j.val) :
      x ∈ S.toSubmodule :=
    (show Submodule.map (LinearMap.ker E ⊓ 𝒜 j.val).subtype ⊤ ≤ S.toSubmodule by
      rw [← (b j).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      exact le_iSup (fun p : ι ↦ N p.1 p.2) ⟨j, r⟩
        (LieSubmodule.subset_lieSpan (R := k) (L := SpecialLinear.sl (Fin 2) k) rfl))
      ⟨⟨x, hx⟩, trivial, rfl⟩
  have hgrade : ∀ d : ℕ, 𝒜 d ≤ S.toSubmodule := fun d ↦ by
    induction d with
    | zero =>
      intro a ha
      exact hprim_mem ⟨0, by omega⟩ a ⟨by
        simpa [E, LinearMap.mem_ker, toEnd_apply_apply] using
          hg.lie_slFinTwoBasis_zero_mem_zero a ha, ha⟩
    | succ d ih =>
      intro a ha
      obtain ⟨_, ⟨u, hu⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp
        ((hg.isCompl_range_mulPow_ker_raise d).sup_eq_top.symm ▸ trivial :
          (⟨a, ha⟩ : 𝒜 (d + 1)) ∈ LinearMap.range (mulPowLinearMap 𝒜 hg.mem_one d 1) ⊔
            (LinearMap.ker E).comap (𝒜 (d + 1)).subtype)
      have ha_eq : a = ℓ * (u : A) + (z : A) := by
        have hv := congrArg Subtype.val hyz; rw [← hu] at hv
        simpa [coe_mulPowLinearMap, pow_one] using hv.symm
      rw [ha_eq]
      refine S.toSubmodule.add_mem (by
        rw [← hg.lie_slFinTwoBasis_one]
        exact S.lie_mem (ih u.property)) ?_
      by_cases hd : 2 * (d + 1) ≤ m
      · exact hprim_mem ⟨d + 1, by omega⟩ z ⟨hz, z.property⟩
      · have hz0 : (z : A) ∈ LinearMap.ker E ⊓ 𝒜 (d + 1) := ⟨hz, z.property⟩
        rw [hg.ker_raise_inf_grade_eq_bot (by omega : m < 2 * (d + 1)), Submodule.mem_bot] at hz0
        rw [hz0]; exact S.toSubmodule.zero_mem
  have hsurj :
      Function.Surjective (DirectSum.coeLinearMap fun p : ι ↦ (N p.1 p.2).toSubmodule) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, ← top_le_iff,
      ← (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    exact iSup_le fun d ↦ (hgrade d).trans (by simp [S, LieSubmodule.iSup_toSubmodule])
  have hrank_sum : Module.finrank k (⨁ p : ι, ↥(N p.1 p.2).toSubmodule) = Module.finrank k A := by
    rw [Module.finrank_directSum, Fintype.sum_sigma]
    have hterm (j : Fin (m / 2 + 1)) :
        (∑ r : Fin (Module.finrank k ↥(LinearMap.ker E ⊓ 𝒜 j.val)),
          Module.finrank k ↥(N j r).toSubmodule) =
        (if j.val = 0 then Module.finrank k (𝒜 0)
         else Module.finrank k (𝒜 j.val) - Module.finrank k (𝒜 (j.val - 1))) *
          (m - 2 * j.val + 1) := by
      have hdim (r) : Module.finrank k ↥(N j r).toSubmodule = m - 2 * j.val + 1 := by
        obtain ⟨φ⟩ := hequiv j r; exact φ.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq
      simp_rw [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      congr 1; split_ifs with hj0
      · rw [hj0]; exact hg.finrank_ker_raise_inf_grade_zero
      · exact hg.finrank_ker_raise_inf_grade (Nat.pos_of_ne_zero hj0) (by omega)
    simp_rw [hterm]
    rw [sum_telescoping_sl2_finrank (fun j ↦ Module.finrank k (𝒜 j))
      (fun j hj1 hj2 ↦ by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simpa using hg.finrank_le_succ_of_le hj2) (fun _ hj ↦ hg.hilbert_symm hj)]
    exact finrank_eq_sum_range 𝒜 m hg.grade_eq_bot
  have _ : FiniteDimensional k (⨁ p : ι, ↥(N p.1 p.2).toSubmodule) :=
    Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype (R := k)
      (M := fun p : ι ↦ ↥(N p.1 p.2).toSubmodule)).symm
  exact ⟨N, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_sum).mpr hsurj, hsurj⟩,
    hequiv⟩

private theorem sl2Std_eq_zero_of_diag_lower
    {m j d a : ℕ} (ha : 2 * a ≤ m) (hjd : 2 * j + d ≤ m) {v : TauCeti.Sl2Std k (m - 2 * a)}
    (hvH : ⁅TauCeti.slFinTwoBasis k 2, v⁆ = ((m : k) - 2 * (j : k)) • v)
    (hvF : ((TauCeti.Sl2Std.lower k (m - 2 * a)) ^ d) v = 0) : v = 0 := by
  funext i
  by_cases hi : a + (i : ℕ) = j
  · have hlow := congrFun hvF ⟨(i : ℕ) + d, by omega⟩
    rw [TauCeti.Sl2Std.lower_pow_apply, dite_eq_left (by omega : d ≤ (i : ℕ) + d),
      TauCeti.Sl2Std.zero_apply, show (⟨(i : ℕ) + d - d, by omega⟩ : Fin (m - 2 * a + 1)) = i by
        ext; simp] at hlow
    exact (mul_eq_zero.mp hlow).resolve_left (by
      rw [← ne_eq, Nat.cast_ne_zero, Fin.val_mk,
        show m - 2 * a - ((i : ℕ) + d) + d = m - 2 * a - (i : ℕ) by omega]
      exact (Nat.descFactorial_pos.mpr (by omega)).ne')
  · rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two] at hvH
    have hcoord := congrFun hvH i
    rw [TauCeti.Sl2Std.diag_apply, TauCeti.Sl2Std.smul_apply,
      show ((m - 2 * a : ℕ) : k) = (m : k) - 2 * (a : k) by
        rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]] at hcoord
    exact (mul_eq_zero.mp (show (2 * ((j : k) - ((a + i.val : ℕ) : k))) * v i = 0 by
      rw [Nat.cast_add]; linear_combination hcoord)).resolve_left
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun h ↦ hi (Nat.cast_injective h.symm)))

private theorem map_toEnd_slFinTwoBasis_one_pow {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LieRingModule (SpecialLinear.sl (Fin 2) R) M]
    [LieModule R (SpecialLinear.sl (Fin 2) R) M] {r : ℕ}
    (φ : M ≃ₗ⁅R,SpecialLinear.sl (Fin 2) R⁆ TauCeti.Sl2Std R r) (n : ℕ) (w : M) :
    φ (((toEnd R (SpecialLinear.sl (Fin 2) R) M (TauCeti.slFinTwoBasis R 1)) ^ n) w) =
      ((TauCeti.Sl2Std.lower R r) ^ n) (φ w) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, pow_succ', mul_apply_eq_comp,
      ← ihn, ← TauCeti.Sl2Std.lie_slFinTwoBasis_one]
    exact φ.toLieModuleHom.map_lie (TauCeti.slFinTwoBasis R 1) _

private theorem injective_mulPow [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ)
    {j d : ℕ} (hjd : 2 * j + d ≤ m) :
    Function.Injective (mulPowLinearMap 𝒜 hg.mem_one j d) := by
  classical
  have _ := hg.finiteDimensional
  obtain ⟨N, hNint, hequiv⟩ := hg.exists_isInternal_sl2Std
  let ι := Σ j : Fin (m / 2 + 1), Fin (Module.finrank k
    ↥(LinearMap.ker (toEnd k (SpecialLinear.sl (Fin 2) k) A (TauCeti.slFinTwoBasis k 0)) ⊓ 𝒜 j.val))
  let 𝒩 : ι → Submodule k A := fun q ↦ (N q.1 q.2).toSubmodule
  let _ : DirectSum.Decomposition 𝒩 := hNint.chooseDecomposition
  intro x y hxy
  set z : A := ((x - y : 𝒜 j) : A)
  have hFd : ((toEnd k _ A (TauCeti.slFinTwoBasis k 1)) ^ d) z = 0 := by
    rw [hg.toEnd_slFinTwoBasis_one_pow]
    exact (show (mulPowLinearMap 𝒜 hg.mem_one j d (x - y) : A) = 0 by
      rw [map_sub, hxy, sub_self]; rfl)
  have hcomp_zero (p : ι) : (DirectSum.decompose 𝒩 z p : A) = 0 := by
    obtain ⟨φ⟩ := hequiv p.1 p.2
    let zp : N p.1 p.2 := DirectSum.decompose 𝒩 z p
    have hHzp : ⁅TauCeti.slFinTwoBasis k 2, φ zp⁆ = ((m : k) - 2 * (j : k)) • φ zp := by
      have hmap := DirectSum.map_decompose_shift 𝒩 𝒩
        (toEnd k _ A (TauCeti.slFinTwoBasis k 2)).toAddMonoidHom id Function.injective_id
        (fun q _ hw ↦ (N q.1 q.2).lie_mem hw) p z
      rw [LinearMap.toAddMonoidHom_coe, toEnd_apply_apply, toEnd_apply_apply,
        hg.lie_slFinTwoBasis_two_mem j z (x - y).property, DirectSum.decompose_smul] at hmap
      rw [← φ.coe_toLieModuleHom, ← LieModuleHom.map_lie, show ⁅TauCeti.slFinTwoBasis k 2, zp⁆ =
        ((m : k) - 2 * (j : k)) • zp from Subtype.ext hmap, map_smul, φ.coe_toLieModuleHom]
    have hFzp : ((TauCeti.Sl2Std.lower k (m - 2 * p.1.val)) ^ d) (φ zp) = 0 := by
      have hFpow : ∀ n (w : N p.1 p.2),
          (((toEnd k _ (N p.1 p.2) (TauCeti.slFinTwoBasis k 1)) ^ n) w : A) =
            ((toEnd k _ A (TauCeti.slFinTwoBasis k 1)) ^ n) (w : A) := fun n w ↦ by
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, LieSubmodule.coe_bracket, ihn]
      have hmap := DirectSum.map_decompose_shift 𝒩 𝒩
        ((toEnd k _ A (TauCeti.slFinTwoBasis k 1)) ^ d).toAddMonoidHom id Function.injective_id
        (fun q w hw ↦ Module.End.pow_apply_mem_of_forall_mem d
          (fun _ hv ↦ (N q.1 q.2).lie_mem hv) w hw) p z
      rw [LinearMap.toAddMonoidHom_coe, hFd, DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero] at hmap
      have hzp0 : ((toEnd k (SpecialLinear.sl (Fin 2) k) (N p.1 p.2)
          (TauCeti.slFinTwoBasis k 1)) ^ d) zp = 0 :=
        Subtype.ext ((hFpow d zp).trans hmap)
      exact (map_toEnd_slFinTwoBasis_one_pow φ d zp).symm.trans
        (by rw [hzp0]; exact φ.toLinearEquiv.map_zero)
    exact congrArg Subtype.val (φ.toLinearEquiv.injective
      ((sl2Std_eq_zero_of_diag_lower (by omega) hjd hHzp hFzp).trans
        φ.toLinearEquiv.map_zero.symm))
  exact sub_eq_zero.mp (Subtype.ext (by
    change z = 0
    rw [← DirectSum.sum_support_decompose 𝒩 z]; exact Finset.sum_eq_zero fun p _ ↦ hcomp_zero p))

/-- Every graded `sl₂`-algebra of top degree `m` over a characteristic-zero field has `ℓ` as a
strong Lefschetz element of top degree `m`. -/
theorem isStrongLefschetzElement [GradedAlgebra 𝒜] (hg : IsGradedSl2Algebra k 𝒜 m ℓ) :
    IsStrongLefschetzElement k 𝒜 m ℓ := by
  have _ := hg.finiteDimensional
  refine (isStrongLefschetzElement_iff k 𝒜 m).mpr ⟨hg.grade_eq_bot, hg.mem_one, fun j d ↦ ?_,
    fun _ hj ↦ hg.hilbert_symm hj⟩
  by_cases hjd : 2 * j + d ≤ m
  · exact Or.inl (hg.injective_mulPow hjd)
  · right; intro z
    by_cases htop : m < j + d
    · exact ⟨0, Subtype.ext (by
        simp only [map_zero, ZeroMemClass.coe_zero]
        exact ((Submodule.mem_bot k).mp (hg.grade_eq_bot (j + d) htop ▸ z.property)).symm)⟩
    · set j' := m - (j + d)
      have heq' : Module.finrank k (𝒜 j') = Module.finrank k (𝒜 (j' + (m - 2 * j'))) := by
        rw [show j' + (m - 2 * j') = m - j' by omega]; exact hg.hilbert_symm (by omega)
      obtain ⟨w, hw⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq').mp
        (hg.injective_mulPow (j := j') (d := m - 2 * j') (by omega)))
        ⟨(z : A), by simpa only [show j' + (m - 2 * j') = j + d by omega] using z.property⟩
      refine ⟨⟨(mulPowLinearMap 𝒜 hg.mem_one j' (j - j') w : A), by
        simpa only [show j' + (j - j') = j by omega] using
          (mulPowLinearMap 𝒜 hg.mem_one j' (j - j') w).property⟩, Subtype.ext ?_⟩
      have hfac := coe_mulPowLinearMap_mulPowLinearMap 𝒜 hg.mem_one j' (j - j') d w
      simp only [coe_mulPowLinearMap] at hfac ⊢
      rw [hfac, show (j - j') + d = m - 2 * j' by omega]; exact congrArg Subtype.val hw

end IsGradedSl2Algebra

end GradedSl2

section JordanLefschetzConverse

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {m : ℕ} {ℓ : A}

omit [CharZero k] in
private theorem jordan_isCompl (h : IsStrongLefschetzElement k 𝒜 m ℓ)
    {j : ℕ} (hj : 2 * (j + 1) ≤ m) :
    IsCompl (LinearMap.range (mulPowLinearMap 𝒜 h.mem_one j 1))
      (LinearMap.ker (mulPowLinearMap 𝒜 h.mem_one (j + 1) (m - 2 * (j + 1) + 1))) := by
  let ψ := mulPowLinearMap 𝒜 h.mem_one j 1
  let φ := mulPowLinearMap 𝒜 h.mem_one (j + 1) (m - 2 * (j + 1) + 1)
  have hdeg : 𝒜 (j + (m - 2 * j)) = 𝒜 (j + 1 + (m - 2 * (j + 1) + 1)) := congrArg 𝒜 (by omega)
  have hbij : Function.Bijective (φ ∘ₗ ψ) := by
    rw [show φ ∘ₗ ψ =
        (LinearEquiv.ofEq _ _ hdeg).toLinearMap ∘ₗ mulPowLinearMap 𝒜 h.mem_one j (m - 2 * j) by
      ext x
      change ((φ (ψ x) : 𝒜 _) : A) =
        ((mulPowLinearMap 𝒜 h.mem_one j (m - 2 * j) x : 𝒜 _) : A)
      rw [coe_mulPowLinearMap_mulPowLinearMap]
      simp [show 1 + (m - 2 * (j + 1) + 1) = m - 2 * j by omega]]
    exact (LinearEquiv.ofEq _ _ hdeg).bijective.comp
      (h.bijective_mulPowLinearMap_symm (by omega : 2 * j ≤ m))
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  refine ⟨fun v ⟨u, hu⟩ hv ↦ by
      rw [← hu, hbij.1 ((show φ (ψ u) = 0 by rw [hu]; exact hv).trans (map_zero _).symm), map_zero],
    fun v _ ↦ by
      obtain ⟨u, hu⟩ := hbij.2 (φ v)
      have hker : v - ψ u ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hu.symm
      simpa only [add_sub_cancel] using
        Submodule.add_mem_sup (LinearMap.mem_range_self ψ u) hker⟩

/-- **Jordan–Lefschetz converse**: every strong Lefschetz algebra `(A, 𝒜, m, ℓ)` over a
characteristic-zero field carries a compatible `sl (Fin 2) k`-module structure making it a graded
`sl₂`-algebra (and hence admitting an internal `TauCeti.Sl2Std` decomposition). -/
theorem IsStrongLefschetzElement.exists_lieModule_sl2 (h : IsStrongLefschetzElement k 𝒜 m ℓ) :
    ∃ (_ : LieRingModule (SpecialLinear.sl (Fin 2) k) A)
      (_ : LieModule k (SpecialLinear.sl (Fin 2) k) A),
      IsGradedSl2Algebra k 𝒜 m ℓ := by
  classical
  have _ := h.finiteDimensional
  let P (j : Fin (m / 2 + 1)) : Submodule k (𝒜 j.val) :=
    if j.val = 0 then ⊤ else LinearMap.ker (mulPowLinearMap 𝒜 h.mem_one j.val (m - 2 * j.val + 1))
  let u (j : Fin (m / 2 + 1)) := Module.finBasis k ↥(P j)
  let ι := Σ j : Fin (m / 2 + 1), Fin (Module.finrank k ↥(P j)) × Fin (m - 2 * j.val + 1)
  let v : ι → A := fun ⟨j, r, i⟩ ↦ ℓ ^ (i : ℕ) * ((u j r : 𝒜 j.val) : A)
  have hv_mem (q : ι) : v q ∈ 𝒜 (q.1.val + q.2.2.val) := by
    simpa [v, add_comm q.2.2.val q.1.val] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded q.2.2.val h.mem_one)
        (u q.1 q.2.1 : 𝒜 q.1.val).property
  have hv_last_zero (j : Fin (m / 2 + 1)) (r) :
      ℓ ^ (m - 2 * j.val + 1) * ((u j r : 𝒜 j.val) : A) = 0 := by
    by_cases hj0 : j.val = 0
    · have hmul := SetLike.mul_mem_graded (SetLike.pow_mem_graded (m - 2 * j.val + 1) h.mem_one)
        (u j r : 𝒜 j.val).property
      rw [show (m - 2 * j.val + 1) • 1 + j.val = m + 1 by simp; omega,
        h.grade_eq_bot (m + 1) (Nat.lt_succ_self m), Submodule.mem_bot] at hmul; exact hmul
    · have hmem : (u j r : 𝒜 j.val) ∈
          LinearMap.ker (mulPowLinearMap 𝒜 h.mem_one j.val (m - 2 * j.val + 1)) := by
        have hu := (u j r).property
        simpa only [P, hj0, ↓reduceIte] using hu
      simpa only [coe_mulPowLinearMap, ZeroMemClass.coe_zero] using
        congrArg Subtype.val (LinearMap.mem_ker.mp hmem)
  let S (d : ℕ) : Submodule k A :=
    Submodule.span k (Set.range fun q : {q : ι // q.1.val + q.2.2.val = d} ↦ v q.val)
  have hP_mem_S (j : Fin (m / 2 + 1)) (w : 𝒜 j.val) (hw : w ∈ P j) : (w : A) ∈ S j.val :=
    (show Submodule.map ((𝒜 j.val).subtype.comp (P j).subtype) ⊤ ≤ S j.val by
      rw [← (u j).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨⟨j, r, ⟨0, by omega⟩⟩, rfl⟩, by simp [v]⟩)
      ⟨⟨w, hw⟩, trivial, rfl⟩
  have hS_le : ∀ d : ℕ, 2 * d ≤ m → 𝒜 d ≤ S d := fun d ↦ by
    induction d with
    | zero =>
      intro _ a ha
      exact hP_mem_S ⟨0, by omega⟩ ⟨a, ha⟩ (by
        change (⟨a, ha⟩ : 𝒜 0) ∈ if (0 : ℕ) = 0 then (⊤ : Submodule k (𝒜 0)) else _
        rw [ite_eq_left rfl]; trivial)
    | succ d ih =>
      intro hd a ha
      obtain ⟨_, ⟨w, hw⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp
        ((jordan_isCompl h hd).sup_eq_top.symm ▸ trivial : (⟨a, ha⟩ : 𝒜 (d + 1)) ∈
          LinearMap.range (mulPowLinearMap 𝒜 h.mem_one d 1) ⊔
            LinearMap.ker (mulPowLinearMap 𝒜 h.mem_one (d + 1) (m - 2 * (d + 1) + 1)))
      have ha_eq : a = ℓ * (w : A) + (z : A) := by
        have hval := congrArg Subtype.val hyz; rw [← hw] at hval
        simpa [coe_mulPowLinearMap, pow_one] using hval.symm
      rw [ha_eq]
      refine (S (d + 1)).add_mem ((Submodule.span_le.mpr ?_ : S d ≤ (S (d + 1)).comap
          (LinearMap.mulLeft k ℓ)) (ih (by omega) w.property))
        (hP_mem_S ⟨d + 1, by omega⟩ z (by
          change z ∈ if d + 1 = 0 then _ else _; rw [ite_eq_right (Nat.succ_ne_zero d)]; exact hz))
      rintro _ ⟨⟨⟨j, r, i⟩, hdeg⟩, rfl⟩
      have hdeg' : j.val + i.val = d := hdeg
      have hlt : i.val + 1 < m - 2 * j.val + 1 := by omega
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply,
        show ℓ * v ⟨j, r, i⟩ =
          v ⟨j, r, ⟨i.val + 1, hlt⟩⟩ by simp only [v, ← mul_assoc, ← pow_succ']]
      exact Submodule.subset_span
        ⟨⟨⟨j, r, ⟨i.val + 1, hlt⟩⟩, by change j.val + (i.val + 1) = d + 1; omega⟩, rfl⟩
  have hS_top : ⊤ ≤ Submodule.span k (Set.range v) := by
    rw [← (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    refine iSup_le fun d ↦ ?_
    by_cases hdm : m < d
    · rw [h.grade_eq_bot d hdm]; exact bot_le
    · by_cases hd2 : 2 * d ≤ m
      · exact (hS_le d hd2).trans (Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨q.val, rfl⟩))
      · set d' := m - d; intro x hx
        obtain ⟨y, hy⟩ := (h.bijective_mulPowLinearMap_symm (by omega : 2 * d' ≤ m)).2
          ⟨x, by simpa only [show d' + (m - 2 * d') = d by omega] using hx⟩
        rw [show x = ℓ ^ (m - 2 * d') * (y : A) from
          (congrArg Subtype.val hy).symm.trans (coe_mulPowLinearMap _ _ _ _ y)]
        refine (Submodule.span_le.mpr ?_ : S d' ≤ (Submodule.span k (Set.range v)).comap
          (LinearMap.mulLeft k (ℓ ^ (m - 2 * d')))) (hS_le d' (by omega) y.property)
        rintro _ ⟨⟨⟨j, r, i⟩, hdeg⟩, rfl⟩
        have hdeg' : j.val + i.val = d' := hdeg
        have hlt : i.val + (m - 2 * d') < m - 2 * j.val + 1 := by omega
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply,
          show ℓ ^ (m - 2 * d') * v ⟨j, r, i⟩ = v ⟨j, r, ⟨i.val + (m - 2 * d'), hlt⟩⟩ by
            simp only [v, ← mul_assoc, ← pow_add, add_comm (m - 2 * d') i.val]]
        exact Submodule.subset_span ⟨⟨j, r, ⟨i.val + (m - 2 * d'), hlt⟩⟩, rfl⟩
  have hcard : Fintype.card ι = Module.finrank k A := by
    rw [Fintype.card_sigma]
    have hterm (j : Fin (m / 2 + 1)) :
        Fintype.card (Fin (Module.finrank k ↥(P j)) × Fin (m - 2 * j.val + 1)) =
          (if j.val = 0 then Module.finrank k (𝒜 0)
           else Module.finrank k (𝒜 j.val) - Module.finrank k (𝒜 (j.val - 1))) *
            (m - 2 * j.val + 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; congr 1
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, show P j = ⊤ from ite_eq_left hj0, finrank_top, hj0]
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hrank := Submodule.finrank_add_eq_of_isCompl
          (jordan_isCompl h (by omega : 2 * (j' + 1) ≤ m))
        rw [LinearMap.finrank_range_of_inj
          (h.injective_mulPowLinearMap (j := j') (d := 1) (by omega))] at hrank
        rw [ite_eq_right hj0, show P j = _ from ite_eq_right hj0, hj']
        simp only [Nat.succ_eq_add_one]; rw [Nat.add_sub_cancel]; omega
    simp_rw [hterm]
    rw [sum_telescoping_sl2_finrank (fun j ↦ Module.finrank k (𝒜 j))
      (fun j hj1 hj2 ↦ by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simpa using h.finrank_le_of_add_le (j := j') (d := 1) (by omega)) h.hilbert_symm]
    exact finrank_eq_sum_range 𝒜 m h.grade_eq_bot
  let B : Basis ι k A := basisOfTopLeSpanOfCardEqFinrank v hS_top hcard
  have hB : ∀ q : ι, B q = v q := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v hS_top hcard)
  have hS_all : ∀ d : ℕ, 𝒜 d ≤ S d := by
    have hS_int : DirectSum.IsInternal S := by
      have hf := B.isInternal_span_image_fiber (fun q : ι ↦ q.1.val + q.2.2.val)
      have hsub : (fun d ↦ Submodule.span k (B '' {q : ι | q.1.val + q.2.2.val = d})) = S := by
        funext d; congr 1; ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨q, hq, hqx⟩ ↦ ⟨q, hq, hB q ▸ hqx⟩,
          fun ⟨q, hq, hqx⟩ ↦ ⟨q, hq, (hB q).symm ▸ hqx⟩⟩
      rwa [hsub] at hf
    have hS_le_A : ∀ d, S d ≤ 𝒜 d := fun d ↦
      Submodule.span_le.mpr (by rintro _ ⟨⟨q, rfl⟩, rfl⟩; exact hv_mem q)
    let _ := hS_int.chooseDecomposition
    intro d a ha
    let s := DirectSum.decompose S a
    have hinj := (DirectSum.Decomposition.isInternal 𝒜).1 (show DirectSum.coeAddMonoidHom 𝒜
        (∑ i ∈ s.support, DirectSum.of (fun r ↦ 𝒜 r) i ⟨(s i : A), hS_le_A i (s i).property⟩) =
        DirectSum.coeAddMonoidHom 𝒜 (DirectSum.of (fun r ↦ 𝒜 r) d ⟨a, ha⟩) by
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]; exact DirectSum.sum_support_decompose S a)
    have hzero (i : ℕ) (hi_mem : i ∈ s.support) (hid : i ≠ d) : (s i : A) = 0 := by
      have hi := congrArg (fun x : ⨁ r, 𝒜 r ↦ (x i : A)) hinj
      simp only [DirectSum.of_eq_of_ne _ _ _ hid, DirectSum.sum_apply,
        AddSubmonoidClass.coe_finsetSum] at hi
      rwa [Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [DirectSum.of_eq_of_ne (β := fun r ↦ 𝒜 r) j i _ hji.symm]; rfl)
        (fun hc ↦ absurd hi_mem hc), DirectSum.of_eq_same] at hi
    rw [show a = (s d : A) by
      conv_lhs => rw [← DirectSum.sum_support_decompose S a]
      by_cases hd : d ∈ s.support
      · rw [Finset.sum_eq_single d (fun i hi hid ↦ hzero i hi hid) (fun hc ↦ absurd hd hc)]
      · rw [Finset.sum_eq_zero (fun i hi ↦ hzero i hi (fun hid ↦ hd (hid ▸ hi))),
          show s d = 0 by simpa [DFinsupp.mem_support_iff] using hd]; rfl]
    exact (s d).property
  let ι0 := Σ j : Fin (m / 2 + 1), Fin (Module.finrank k ↥(P j))
  let SMod (p : ι0) := TauCeti.Sl2Std k (m - 2 * p.1.val)
  let c (j : Fin (m / 2 + 1)) (i : Fin (m - 2 * j.val + 1)) : k :=
    ((m - 2 * j.val).descFactorial i.val : k)
  have hc_ne (j : Fin (m / 2 + 1)) (i : Fin (m - 2 * j.val + 1)) : c j i ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact (Nat.descFactorial_pos.mpr (by omega)).ne'
  let fwd : A →ₗ[k] ⨁ p : ι0, SMod p := B.constr k fun ⟨j, r, i⟩ ↦
    DirectSum.lof k ι0 SMod ⟨j, r⟩ (c j i • TauCeti.Sl2Std.basis k (m - 2 * j.val) i)
  let invMap : (⨁ p : ι0, SMod p) →ₗ[k] A := DirectSum.toModule k ι0 A fun ⟨j, r⟩ ↦
    (TauCeti.Sl2Std.basis k (m - 2 * j.val)).constr k fun i ↦ (c j i)⁻¹ • B ⟨j, r, i⟩
  let e : A ≃ₗ[k] ⨁ p : ι0, SMod p := LinearEquiv.ofBijective fwd ⟨
    Function.HasLeftInverse.injective ⟨invMap, LinearMap.congr_fun
      (show invMap ∘ₗ fwd = LinearMap.id from B.ext fun ⟨j, r, i⟩ ↦ by
        simp [fwd, invMap, smul_smul, mul_inv_cancel₀ (hc_ne j i)])⟩,
    Function.HasRightInverse.surjective ⟨invMap, LinearMap.congr_fun
      (show fwd ∘ₗ invMap = LinearMap.id from DirectSum.linearMap_ext k fun ⟨j, r⟩ ↦
        (TauCeti.Sl2Std.basis k (m - 2 * j.val)).ext fun i ↦ by
          simp [fwd, invMap, smul_smul, inv_mul_cancel₀ (hc_ne j i)])⟩⟩
  have he_apply (j r i) : e (v ⟨j, r, i⟩) =
      DirectSum.lof k ι0 SMod ⟨j, r⟩ (c j i • TauCeti.Sl2Std.basis k (m - 2 * j.val) i) := by
    change fwd (v ⟨j, r, i⟩) = _; rw [← hB ⟨j, r, i⟩]; exact B.constr_basis k _ _
  let ρ : SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k A :=
    ((e.symm.conjAlgEquiv k).toAlgHom.toLieHom).comp
      (toEnd k (SpecialLinear.sl (Fin 2) k) (⨁ p : ι0, SMod p))
  let instLR : LieRingModule (SpecialLinear.sl (Fin 2) k) A := LieRingModule.compLieHom A ρ
  let instLM : LieModule k (SpecialLinear.sl (Fin 2) k) A := LieModule.compLieHom A ρ
  have he_lie_basis (x : SpecialLinear.sl (Fin 2) k) (j r i) :
      e (@Bracket.bracket _ _ instLR.toBracket x (v ⟨j, r, i⟩)) =
        DirectSum.lof k ι0 SMod ⟨j, r⟩ (c j i • ⁅x, TauCeti.Sl2Std.basis k (m - 2 * j.val) i⁆) := by
    rw [show e (@Bracket.bracket _ _ instLR.toBracket x (v ⟨j, r, i⟩)) = ⁅x, e (v ⟨j, r, i⟩)⁆ by
        change e (e.symm ⁅x, e (v ⟨j, r, i⟩)⁆) = _; simp, he_apply,
      show DirectSum.lof k ι0 SMod ⟨j, r⟩ _ =
        DirectSum.lieModuleOf k ι0 (SpecialLinear.sl (Fin 2) k) SMod ⟨j, r⟩ _ from rfl,
      ← LieModuleHom.map_lie, lie_smul]; rfl
  have hE_basis (j r i) :
      @Bracket.bracket _ _ instLR.toBracket (TauCeti.slFinTwoBasis k 0) (v ⟨j, r, i⟩) =
        if h0 : i.val = 0 then 0 else
          ((i.val : k) * ((m - 2 * j.val : ℕ) - i.val + 1)) • v ⟨j, r, ⟨i.val - 1, by omega⟩⟩ := by
    apply e.injective
    rw [he_lie_basis, TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis]
    split_ifs with h0
    · simp [h0]
    · rw [LinearEquiv.map_smul, he_apply, map_smul, map_smul, map_smul, smul_smul, smul_smul]
      congr 1
      have hfac := Nat.descFactorial_succ (m - 2 * j.val) (i.val - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),
        show m - 2 * j.val - (i.val - 1) = m - 2 * j.val - i.val + 1 by omega] at hfac
      have hc_eq : c j i = c j ⟨i.val - 1, by omega⟩ * (((m - 2 * j.val : ℕ) : k) - i.val + 1) := by
        simp only [c]; rw [hfac, Nat.cast_mul, Nat.cast_add,
          Nat.cast_sub (by omega : i.val ≤ m - 2 * j.val), Nat.cast_one]; ring
      rw [hc_eq]; ring
  have hH_basis (j r i) :
      @Bracket.bracket _ _ instLR.toBracket (TauCeti.slFinTwoBasis k 2) (v ⟨j, r, i⟩) =
        ((m : k) - 2 * ((j.val + i.val : ℕ) : k)) • v ⟨j, r, i⟩ := by
    apply e.injective
    rw [he_lie_basis, TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis,
      LinearEquiv.map_smul, he_apply, map_smul, map_smul, map_smul, smul_smul, smul_smul]
    congr 1; rw [Nat.cast_sub (by omega : 2 * j.val ≤ m)]; push_cast; ring
  refine ⟨instLR, instLM,
    { finiteDimensional := h.finiteDimensional, grade_eq_bot := h.grade_eq_bot, mem_one := h.mem_one
      lie_slFinTwoBasis_one := LinearMap.congr_fun
        (show ρ (TauCeti.slFinTwoBasis k 1) = LinearMap.mulLeft k ℓ from B.ext fun ⟨j, r, i⟩ ↦ by
          apply e.injective; rw [hB]
          change e (@Bracket.bracket _ _ instLR.toBracket (TauCeti.slFinTwoBasis k 1)
            (v ⟨j, r, i⟩)) = e (ℓ * v ⟨j, r, i⟩)
          rw [he_lie_basis, TauCeti.Sl2Std.lie_slFinTwoBasis_one]
          by_cases hi : i.val < m - 2 * j.val
          · rw [show ℓ * v ⟨j, r, i⟩ = v ⟨j, r, ⟨i.val + 1, by omega⟩⟩ by
                simp only [v, ← mul_assoc, ← pow_succ'], he_apply,
              TauCeti.Sl2Std.lower_basis _ hi, smul_smul]
            congr 2; simp only [c, Nat.descFactorial_succ, Nat.cast_mul]
            rw [Nat.cast_sub (by omega : i.val ≤ m - 2 * j.val)]; ring
          · rw [show i = Fin.last (m - 2 * j.val) from Fin.ext (by rw [Fin.val_last]; omega),
              TauCeti.Sl2Std.lower_basis_last, smul_zero, map_zero,
              show ℓ * v ⟨j, r, Fin.last (m - 2 * j.val)⟩ = 0 by
                simp only [v, ← mul_assoc, ← pow_succ', Fin.val_last]; exact hv_last_zero j r,
              map_zero])
      lie_slFinTwoBasis_zero_mem_zero := fun a ha ↦ (Submodule.span_le.mpr (by
        rintro _ ⟨⟨⟨j, r, i⟩, hdeg⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        exact (hE_basis j r i).trans (dite_eq_left (by simp only at hdeg; omega))) :
          S 0 ≤ LinearMap.ker (ρ (TauCeti.slFinTwoBasis k 0))) (hS_all 0 ha)
      lie_slFinTwoBasis_zero_mem_succ := fun d a ha ↦ (Submodule.span_le.mpr (by
        rintro _ ⟨⟨⟨j, r, i⟩, hdeg⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        change @Bracket.bracket _ _ instLR.toBracket (TauCeti.slFinTwoBasis k 0) (v ⟨j, r, i⟩) ∈ 𝒜 d
        rw [hE_basis]; split_ifs with h0
        · exact (𝒜 d).zero_mem
        · exact (𝒜 d).smul_mem _ (by
            simpa only [show j.val + (i.val - 1) = d by simp only at hdeg; omega] using
              hv_mem ⟨j, r, ⟨i.val - 1, by omega⟩⟩)) :
          S (d + 1) ≤ (𝒜 d).comap (ρ (TauCeti.slFinTwoBasis k 0))) (hS_all (d + 1) ha)
      lie_slFinTwoBasis_two_mem := fun d a ha ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp
        ((Submodule.span_le.mpr (by
          rintro _ ⟨⟨⟨j, r, i⟩, hdeg⟩, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply]
          rw [show ρ (TauCeti.slFinTwoBasis k 2) (v ⟨j, r, i⟩) = _ from hH_basis j r i,
            show j.val + i.val = d from hdeg, sub_self]) :
          S d ≤ LinearMap.ker (ρ (TauCeti.slFinTwoBasis k 2) -
            ((m : k) - 2 * (d : k)) • LinearMap.id)) (hS_all d ha))) }⟩

end JordanLefschetzConverse

/-! ### Tensor products and Harima–Watanabe's theorem -/

section TensorProduct

variable {k A₁ A₂ : Type*} [CommSemiring k] [Semiring A₁] [Semiring A₂]
  [Algebra k A₁] [Algebra k A₂] (𝒜₁ : ℕ → Submodule k A₁) (𝒜₂ : ℕ → Submodule k A₂)

/-- The total-degree grading on `A₁ ⊗[k] A₂`, whose degree-`n` piece is the sum of the images of
`𝒜₁ p ⊗ 𝒜₂ q` for `p + q = n`. -/
def tensorGrading (n : ℕ) : Submodule k (A₁ ⊗[k] A₂) :=
  ⨆ p : ℕ × ℕ, ⨆ _ : p.1 + p.2 = n,
    Submodule.map₂ (TensorProduct.mk k A₁ A₂) (𝒜₁ p.1) (𝒜₂ p.2)

/-- The total-degree pieces of `A₁ ⊗[k] A₂` form an internal direct sum. -/
theorem isInternal_tensorGrading (h₁ : DirectSum.IsInternal 𝒜₁) (h₂ : DirectSum.IsInternal 𝒜₂) :
    DirectSum.IsInternal (tensorGrading 𝒜₁ 𝒜₂) :=
  (DirectSum.IsInternal.tensorProduct 𝒜₁ 𝒜₂ h₁ h₂).iSup_fiber fun p ↦ p.1 + p.2

/-- A pure tensor of homogeneous elements of degrees `i` and `j` lies in `tensorGrading (i + j)`. -/
theorem tmul_mem_tensorGrading {i j : ℕ} {a : A₁} {b : A₂} (ha : a ∈ 𝒜₁ i) (hb : b ∈ 𝒜₂ j) :
    a ⊗ₜ[k] b ∈ tensorGrading 𝒜₁ 𝒜₂ (i + j) :=
  Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem rfl
    (Submodule.apply_mem_map₂ (TensorProduct.mk k A₁ A₂) ha hb))

/-- A submodule containing every pure tensor of total degree `n` contains `tensorGrading n`. -/
theorem tensorGrading_le {n : ℕ} {C : Submodule k (A₁ ⊗[k] A₂)}
    (h : ∀ i j, i + j = n → ∀ a ∈ 𝒜₁ i, ∀ b ∈ 𝒜₂ j, a ⊗ₜ[k] b ∈ C) :
    tensorGrading 𝒜₁ 𝒜₂ n ≤ C :=
  iSup_le fun p ↦ iSup_le fun hp ↦ Submodule.map₂_le.mpr fun a ha b hb ↦ h p.1 p.2 hp a ha b hb

/-- If `𝒜₁ i = ⊥` for `i > m₁` and `𝒜₂ j = ⊥` for `j > m₂`, then `tensorGrading n = ⊥` for
`n > m₁ + m₂`. -/
theorem tensorGrading_eq_bot {m₁ m₂ : ℕ}
    (h₁ : ∀ i, m₁ < i → 𝒜₁ i = ⊥) (h₂ : ∀ j, m₂ < j → 𝒜₂ j = ⊥)
    {n : ℕ} (hn : m₁ + m₂ < n) : tensorGrading 𝒜₁ 𝒜₂ n = ⊥ := by
  refine le_bot_iff.mp (tensorGrading_le 𝒜₁ 𝒜₂ fun i j hij a ha b hb ↦ ?_)
  by_cases hi : m₁ < i
  · rw [h₁ i hi, Submodule.mem_bot] at ha; simp [ha]
  · rw [h₂ j (by omega), Submodule.mem_bot] at hb; simp [hb]

/-- The total-degree pieces on `A₁ ⊗[k] A₂` form a graded monoid. -/
instance instGradedMonoidTensorGrading [SetLike.GradedMonoid 𝒜₁] [SetLike.GradedMonoid 𝒜₂] :
    SetLike.GradedMonoid (tensorGrading 𝒜₁ 𝒜₂) where
  one_mem := by
    change (1 : A₁) ⊗ₜ[k] (1 : A₂) ∈ tensorGrading 𝒜₁ 𝒜₂ (0 + 0)
    exact tmul_mem_tensorGrading 𝒜₁ 𝒜₂ (SetLike.one_mem_graded 𝒜₁) (SetLike.one_mem_graded 𝒜₂)
  mul_mem i j x y hx hy := by
    have hmul :
        Submodule.map₂ (Algebra.lmul k (A₁ ⊗[k] A₂)).toLinearMap
          (tensorGrading 𝒜₁ 𝒜₂ i) (tensorGrading 𝒜₁ 𝒜₂ j) ≤
        tensorGrading 𝒜₁ 𝒜₂ (i + j) := by
      refine Submodule.map₂_le.mpr fun x' hx' y' hy' ↦ ?_
      have hx_le : tensorGrading 𝒜₁ 𝒜₂ i ≤
          (tensorGrading 𝒜₁ 𝒜₂ (i + j)).comap
            ((Algebra.lmul k (A₁ ⊗[k] A₂)).toLinearMap.flip y') := by
        refine tensorGrading_le 𝒜₁ 𝒜₂ fun p q hpq a ha b hb ↦ ?_
        have hy_le : tensorGrading 𝒜₁ 𝒜₂ j ≤
            (tensorGrading 𝒜₁ 𝒜₂ (i + j)).comap
              (Algebra.lmul k (A₁ ⊗[k] A₂) (a ⊗ₜ[k] b)) := by
          refine tensorGrading_le 𝒜₁ 𝒜₂ fun r s hrs a' ha' b' hb' ↦ ?_
          change (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') ∈ tensorGrading 𝒜₁ 𝒜₂ (i + j)
          rw [Algebra.TensorProduct.tmul_mul_tmul, show i + j = (p + r) + (q + s) by omega]
          exact tmul_mem_tensorGrading 𝒜₁ 𝒜₂
            (SetLike.mul_mem_graded ha ha') (SetLike.mul_mem_graded hb hb')
        exact hy_le hy'
      exact hx_le hx'
    exact hmul (Submodule.apply_mem_map₂ (Algebra.lmul k (A₁ ⊗[k] A₂)).toLinearMap hx hy)

/-- The tensor product of two `ℕ`-graded `k`-algebras is an `ℕ`-graded `k`-algebra under
`tensorGrading`. -/
noncomputable instance instGradedAlgebraTensorGrading [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂] :
    GradedAlgebra (tensorGrading 𝒜₁ 𝒜₂) where
  toGradedMonoid := instGradedMonoidTensorGrading 𝒜₁ 𝒜₂
  toDecomposition := (isInternal_tensorGrading 𝒜₁ 𝒜₂ (DirectSum.Decomposition.isInternal 𝒜₁)
    (DirectSum.Decomposition.isInternal 𝒜₂)).chooseDecomposition

end TensorProduct

section HarimaWatanabe

open LieAlgebra LieModule

/-- Tensor product of two graded `sl₂`-algebras carries a graded `sl₂`-algebra structure of top
degree `m₁ + m₂` with lowering element `ℓ₁ ⊗ₜ 1 + 1 ⊗ₜ ℓ₂`. -/
theorem IsGradedSl2Algebra.tensorProduct {k A₁ A₂ : Type*} [Field k]
    [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    {𝒜₁ : ℕ → Submodule k A₁} {𝒜₂ : ℕ → Submodule k A₂}
    [SetLike.GradedOne 𝒜₁] [SetLike.GradedOne 𝒜₂]
    [LieRingModule (SpecialLinear.sl (Fin 2) k) A₁] [LieModule k (SpecialLinear.sl (Fin 2) k) A₁]
    [LieRingModule (SpecialLinear.sl (Fin 2) k) A₂] [LieModule k (SpecialLinear.sl (Fin 2) k) A₂]
    {m₁ m₂ : ℕ} {ℓ₁ : A₁} {ℓ₂ : A₂}
    (hg₁ : IsGradedSl2Algebra k 𝒜₁ m₁ ℓ₁) (hg₂ : IsGradedSl2Algebra k 𝒜₂ m₂ ℓ₂) :
    IsGradedSl2Algebra k (tensorGrading 𝒜₁ 𝒜₂) (m₁ + m₂)
      (ℓ₁ ⊗ₜ[k] (1 : A₂) + (1 : A₁) ⊗ₜ[k] ℓ₂) :=
  { finiteDimensional :=
      @Module.Finite.tensorProduct k A₁ A₂ _ _ _ _ _ hg₁.finiteDimensional hg₂.finiteDimensional
    grade_eq_bot := fun _ hn ↦ tensorGrading_eq_bot 𝒜₁ 𝒜₂ hg₁.grade_eq_bot hg₂.grade_eq_bot hn
    mem_one := Submodule.add_mem _
      (add_zero (1 : ℕ) ▸ tmul_mem_tensorGrading 𝒜₁ 𝒜₂ hg₁.mem_one (SetLike.one_mem_graded 𝒜₂))
      (zero_add (1 : ℕ) ▸ tmul_mem_tensorGrading 𝒜₁ 𝒜₂ (SetLike.one_mem_graded 𝒜₁) hg₂.mem_one)
    lie_slFinTwoBasis_one := LinearMap.congr_fun (TensorProduct.ext' fun a₁ a₂ ↦ by
      change ⁅TauCeti.slFinTwoBasis k 1, a₁ ⊗ₜ[k] a₂⁆ =
        (ℓ₁ ⊗ₜ[k] (1 : A₂) + (1 : A₁) ⊗ₜ[k] ℓ₂) * (a₁ ⊗ₜ[k] a₂)
      rw [TensorProduct.LieModule.lie_tmul_right, hg₁.lie_slFinTwoBasis_one,
        hg₂.lie_slFinTwoBasis_one, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul])
    lie_slFinTwoBasis_zero_mem_zero := fun _ hx ↦ tensorGrading_le 𝒜₁ 𝒜₂ (C := LinearMap.ker
      (TensorProduct.LieModule.hasBracketAux (R := k) (M := A₁) (N := A₂)
        (TauCeti.slFinTwoBasis k 0))) (fun i j hij a ha b hb ↦ by
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
          change ⁅TauCeti.slFinTwoBasis k 0, a ⊗ₜ[k] b⁆ = 0
          rw [TensorProduct.LieModule.lie_tmul_right, hg₁.lie_slFinTwoBasis_zero_mem_zero a ha,
            hg₂.lie_slFinTwoBasis_zero_mem_zero b hb, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, add_zero]) hx
    lie_slFinTwoBasis_zero_mem_succ := fun d _ hx ↦ tensorGrading_le 𝒜₁ 𝒜₂
      (C := (tensorGrading 𝒜₁ 𝒜₂ d).comap (TensorProduct.LieModule.hasBracketAux (R := k)
        (M := A₁) (N := A₂) (TauCeti.slFinTwoBasis k 0))) (fun i j hij a ha b hb ↦ by
          change ⁅TauCeti.slFinTwoBasis k 0, a ⊗ₜ[k] b⁆ ∈ tensorGrading 𝒜₁ 𝒜₂ d
          rw [TensorProduct.LieModule.lie_tmul_right]
          refine (tensorGrading 𝒜₁ 𝒜₂ d).add_mem ?_ ?_
          · rcases i with _ | i
            · rw [hg₁.lie_slFinTwoBasis_zero_mem_zero a ha, TensorProduct.zero_tmul]
              exact (tensorGrading 𝒜₁ 𝒜₂ d).zero_mem
            · rw [show d = i + j by omega]
              exact tmul_mem_tensorGrading 𝒜₁ 𝒜₂ (hg₁.lie_slFinTwoBasis_zero_mem_succ i a ha) hb
          · rcases j with _ | j
            · rw [hg₂.lie_slFinTwoBasis_zero_mem_zero b hb, TensorProduct.tmul_zero]
              exact (tensorGrading 𝒜₁ 𝒜₂ d).zero_mem
            · rw [show d = i + j by omega]
              exact tmul_mem_tensorGrading 𝒜₁ 𝒜₂ ha (hg₂.lie_slFinTwoBasis_zero_mem_succ j b hb)) hx
    lie_slFinTwoBasis_two_mem := fun d _ hx ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp
      (tensorGrading_le 𝒜₁ 𝒜₂ (C := LinearMap.ker (TensorProduct.LieModule.hasBracketAux (R := k)
        (M := A₁) (N := A₂) (TauCeti.slFinTwoBasis k 2) -
          (((m₁ + m₂ : ℕ) : k) - 2 * (d : k)) • LinearMap.id)) (fun i j hij a ha b hb ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        change ⁅TauCeti.slFinTwoBasis k 2, a ⊗ₜ[k] b⁆ - _ = 0
        rw [TensorProduct.LieModule.lie_tmul_right, hg₁.lie_slFinTwoBasis_two_mem i a ha,
          hg₂.lie_slFinTwoBasis_two_mem j b hb, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          ← add_smul, show ((m₁ : k) - 2 * (i : k)) + ((m₂ : k) - 2 * (j : k)) =
            ((m₁ + m₂ : ℕ) : k) - 2 * (d : k) by rw [← hij]; push_cast; ring, sub_self]) hx)) }

/-- **Harima–Watanabe's tensor product theorem**: if `(A₁, 𝒜₁)` and `(A₂, 𝒜₂)` possess strong
Lefschetz elements `ℓ₁` and `ℓ₂` over a characteristic-zero field `k`, then `ℓ₁ ⊗ₜ 1 + 1 ⊗ₜ ℓ₂` is
a strong Lefschetz element of `A₁ ⊗[k] A₂` of top degree `m₁ + m₂`. -/
theorem IsStrongLefschetzElement.tensorProduct {k A₁ A₂ : Type*} [Field k] [CharZero k]
    [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    {𝒜₁ : ℕ → Submodule k A₁} {𝒜₂ : ℕ → Submodule k A₂} [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    {m₁ m₂ : ℕ} {ℓ₁ : A₁} {ℓ₂ : A₂}
    (h₁ : IsStrongLefschetzElement k 𝒜₁ m₁ ℓ₁) (h₂ : IsStrongLefschetzElement k 𝒜₂ m₂ ℓ₂) :
    IsStrongLefschetzElement k (tensorGrading 𝒜₁ 𝒜₂) (m₁ + m₂)
      (ℓ₁ ⊗ₜ[k] (1 : A₂) + (1 : A₁) ⊗ₜ[k] ℓ₂) := by
  obtain ⟨_, _, hg₁⟩ := h₁.exists_lieModule_sl2
  obtain ⟨_, _, hg₂⟩ := h₂.exists_lieModule_sl2
  exact (hg₁.tensorProduct hg₂).isStrongLefschetzElement

/-- Preservation of the strong Lefschetz property in the narrow sense under tensor products
over any characteristic-zero field. -/
theorem HasStrongLefschetzNarrow.tensorProduct {k A₁ A₂ : Type*} [Field k] [CharZero k]
    [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    {𝒜₁ : ℕ → Submodule k A₁} {𝒜₂ : ℕ → Submodule k A₂} [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    {m₁ m₂ : ℕ} (h₁ : HasStrongLefschetzNarrow k 𝒜₁ m₁) (h₂ : HasStrongLefschetzNarrow k 𝒜₂ m₂) :
    HasStrongLefschetzNarrow k (tensorGrading 𝒜₁ 𝒜₂) (m₁ + m₂) := by
  obtain ⟨ℓ₁, hℓ₁⟩ := h₁; obtain ⟨ℓ₂, hℓ₂⟩ := h₂; exact ⟨_, hℓ₁.tensorProduct hℓ₂⟩

/-- **Clebsch–Gordan decomposition of tensor products of standard `sl₂`-modules**: over any
characteristic-zero field `k`, `Sl2Std k m₁ ⊗[k] Sl2Std k m₂` decomposes internally into
`⨁_{r ≤ min m₁ m₂} Sl2Std k (m₁ + m₂ - 2 * r)`. -/
theorem sl2Std_tensor_clebschGordan (k : Type*) [Field k] [CharZero k] (m₁ m₂ : ℕ) :
    DirectSum.IsInternal (fun r : Fin (min m₁ m₂ + 1) ↦
      (TauCeti.Sl2Std.cgSummand k m₁ m₂ r).toSubmodule) ∧
    (∀ r : Fin (min m₁ m₂ + 1),
      Nonempty (TauCeti.Sl2Std.cgSummand k m₁ m₂ r ≃ₗ⁅k, SpecialLinear.sl (Fin 2) k⁆
        TauCeti.Sl2Std k (m₁ + m₂ - 2 * r.val))) :=
  ⟨TauCeti.Sl2Std.isInternal_cgSummand, TauCeti.Sl2Std.nonempty_lieModuleEquiv_cgSummand⟩

end HarimaWatanabe

/-! ### Concrete nontrivial witnesses on trivial square-zero extensions -/

section Witnesses

section TrivSqZeroExtGrading

variable (k M : Type*) [CommSemiring k] [AddCommMonoid M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M]

/-- The natural `ℕ`-grading on the trivial square-zero extension `TrivSqZeroExt k M`, placing `k`
in degree `0`, `M` in degree `1`, and `⊥` in all degrees `≥ 2`. -/
def trivSqZeroExtGrading : ℕ → Submodule k (TrivSqZeroExt k M)
  | 0 => LinearMap.range (TrivSqZeroExt.inlAlgHom k k M).toLinearMap
  | 1 => LinearMap.range (TrivSqZeroExt.inrHom k M)
  | _ + 2 => ⊥

variable {k M}

/-- Definitional value of `trivSqZeroExtGrading` at degree `0`. -/
@[simp]
theorem trivSqZeroExtGrading_zero :
    trivSqZeroExtGrading k M 0 = LinearMap.range (TrivSqZeroExt.inlAlgHom k k M).toLinearMap := rfl

/-- Definitional value of `trivSqZeroExtGrading` at degree `1`. -/
@[simp]
theorem trivSqZeroExtGrading_one :
    trivSqZeroExtGrading k M 1 = LinearMap.range (TrivSqZeroExt.inrHom k M) := rfl

/-- Definitional value of `trivSqZeroExtGrading` at degrees `n + 2`. -/
@[simp]
theorem trivSqZeroExtGrading_add_two (n : ℕ) :
    trivSqZeroExtGrading k M (n + 2) = ⊥ := rfl

/-- `TrivSqZeroExt k M` is a graded `k`-algebra under `trivSqZeroExtGrading`. -/
instance instGradedAlgebraTrivSqZeroExt : GradedAlgebra (trivSqZeroExtGrading k M) :=
  let p0 : TrivSqZeroExt k M →ₗ[k] trivSqZeroExtGrading k M 0 :=
    LinearMap.codRestrict (trivSqZeroExtGrading k M 0)
      ((TrivSqZeroExt.inlAlgHom k k M).toLinearMap ∘ₗ (TrivSqZeroExt.fstHom k k M).toLinearMap)
      fun x ↦ ⟨TrivSqZeroExt.fst x, rfl⟩
  let p1 : TrivSqZeroExt k M →ₗ[k] trivSqZeroExtGrading k M 1 :=
    LinearMap.codRestrict (trivSqZeroExtGrading k M 1)
      (TrivSqZeroExt.inrHom k M ∘ₗ TrivSqZeroExt.sndHom k M)
      fun x ↦ ⟨TrivSqZeroExt.snd x, rfl⟩
  let decomp : TrivSqZeroExt k M →ₗ[k] ⨁ i : ℕ, trivSqZeroExtGrading k M i :=
    (DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 0 ∘ₗ p0) +
      (DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 1 ∘ₗ p1)
  { one_mem := ⟨1, TrivSqZeroExt.inl_one _⟩
    mul_mem := fun i j x y hx hy ↦ by
      match i, j with
      | 0, 0 =>
        rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
        exact ⟨a * b, (TrivSqZeroExt.inl_mul_inl M a b).symm⟩
      | 0, 1 =>
        rcases hx with ⟨a, rfl⟩; rcases hy with ⟨m, rfl⟩
        exact ⟨a • m, (TrivSqZeroExt.inl_mul_inr a m).symm⟩
      | 1, 0 =>
        rcases hx with ⟨m, rfl⟩; rcases hy with ⟨a, rfl⟩
        exact ⟨a • m, by
          change TrivSqZeroExt.inr (a • m) = TrivSqZeroExt.inr m * TrivSqZeroExt.inl a
          rw [TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul]⟩
      | 1, 1 =>
        rcases hx with ⟨m₁, rfl⟩; rcases hy with ⟨m₂, rfl⟩
        change TrivSqZeroExt.inr m₁ * TrivSqZeroExt.inr m₂ ∈ (⊥ : Submodule k _)
        rw [TrivSqZeroExt.inr_mul_inr]; exact Submodule.zero_mem _
      | _ + 2, _ =>
        rw [trivSqZeroExtGrading_add_two, Submodule.mem_bot] at hx
        rw [hx, zero_mul]; exact Submodule.zero_mem _
      | 0, _ + 2 =>
        rw [trivSqZeroExtGrading_add_two, Submodule.mem_bot] at hy
        rw [hy, mul_zero]; exact Submodule.zero_mem _
      | 1, _ + 2 =>
        rw [trivSqZeroExtGrading_add_two, Submodule.mem_bot] at hy
        rw [hy, mul_zero]; exact Submodule.zero_mem _
    toDecomposition := DirectSum.Decomposition.ofLinearMap (trivSqZeroExtGrading k M) decomp
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, decomp, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof]
        exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x)
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
        rcases i with _ | _ | i
        · rcases x with ⟨_, a, rfl⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
            decomp, LinearMap.add_apply]
          have hp0 : p0 (TrivSqZeroExt.inl a) = ⟨TrivSqZeroExt.inl a, ⟨a, rfl⟩⟩ :=
            Subtype.ext (congrArg TrivSqZeroExt.inl (TrivSqZeroExt.fst_inl M a))
          have hp1 : p1 (TrivSqZeroExt.inl a) = 0 :=
            Subtype.ext ((congrArg TrivSqZeroExt.inr (TrivSqZeroExt.snd_inl M a)).trans
              (TrivSqZeroExt.inr_zero k))
          change DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 0
                (p0 (TrivSqZeroExt.inl a)) +
              DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 1
                (p1 (TrivSqZeroExt.inl a)) =
            DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 0 ⟨TrivSqZeroExt.inl a, ⟨a, rfl⟩⟩
          rw [hp0, hp1, map_zero, add_zero]
        · rcases x with ⟨_, m, rfl⟩
          simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
            decomp, LinearMap.add_apply]
          have hp0 : p0 (TrivSqZeroExt.inr m) = 0 :=
            Subtype.ext ((congrArg TrivSqZeroExt.inl (TrivSqZeroExt.fst_inr k m)).trans
              (TrivSqZeroExt.inl_zero M))
          have hp1 : p1 (TrivSqZeroExt.inr m) = ⟨TrivSqZeroExt.inr m, ⟨m, rfl⟩⟩ :=
            Subtype.ext (congrArg TrivSqZeroExt.inr (TrivSqZeroExt.snd_inr k m))
          change DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 0
                (p0 (TrivSqZeroExt.inr m)) +
              DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 1
                (p1 (TrivSqZeroExt.inr m)) =
            DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) 1 ⟨TrivSqZeroExt.inr m, ⟨m, rfl⟩⟩
          rw [hp0, hp1, map_zero, zero_add]
        · rcases x with ⟨x, hx⟩
          rw [trivSqZeroExtGrading_add_two, Submodule.mem_bot] at hx
          subst hx
          simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof, map_zero]
          exact (map_zero (DirectSum.lof k ℕ (fun i ↦ trivSqZeroExtGrading k M i) (i + 2))).symm) }

end TrivSqZeroExtGrading

private theorem finrank_trivSqZeroExtGrading_zero (k M : Type*) [Field k]
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Module.finrank k (trivSqZeroExtGrading k M 0) = 1 := by
  have hinj : Function.Injective (TrivSqZeroExt.inlAlgHom k k M).toLinearMap :=
    TrivSqZeroExt.inl_injective
  rw [trivSqZeroExtGrading_zero, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

private theorem finrank_trivSqZeroExtGrading_one (k M : Type*) [Field k]
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Module.finrank k (trivSqZeroExtGrading k M 1) = Module.finrank k M := by
  have hinj : Function.Injective (TrivSqZeroExt.inrHom k M) := TrivSqZeroExt.inr_injective
  rw [trivSqZeroExtGrading_one, LinearMap.finrank_range_of_inj hinj]

/-- **Positive witness**: over any field `k`, the dual-number algebra `TrivSqZeroExt k k`
(isomorphic to `k[ε] / (ε^2)`) has `TrivSqZeroExt.inr 1` as a strong Lefschetz element of top
degree `1`. -/
theorem isStrongLefschetzElement_trivSqZeroExt_self (k : Type*) [Field k] :
    IsStrongLefschetzElement k (trivSqZeroExtGrading k k) 1 (TrivSqZeroExt.inr 1) := by
  have hfd : FiniteDimensional k (TrivSqZeroExt k k) := by
    let e : TrivSqZeroExt k k ≃ₗ[k] k × k :=
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq x
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    exact Module.Finite.equiv e.symm
  have hmem1 : TrivSqZeroExt.inr (1 : k) ∈ trivSqZeroExtGrading k k 1 := ⟨1, rfl⟩
  refine (isStrongLefschetzElement_iff k (trivSqZeroExtGrading k k) 1).mpr
    ⟨fun j hj ↦ by rcases j with _ | _ | j <;> [omega; omega; rfl], hmem1, ?_, ?_⟩
  · intro j d
    rcases d with _ | d
    · left; intro x y hxy
      simpa only [mulPowLinearMap_zero, LinearMap.id_apply] using hxy
    · rcases j with _ | j
      · rcases d with _ | d
        · left; intro x y hxy
          rcases x with ⟨_, a, rfl⟩; rcases y with ⟨_, b, rfl⟩
          have hval : TrivSqZeroExt.inr (1 : k) * TrivSqZeroExt.inl a =
              TrivSqZeroExt.inr (1 : k) * TrivSqZeroExt.inl b := by
            have := congrArg Subtype.val hxy
            simpa only [coe_mulPowLinearMap, Nat.zero_add, pow_one, AlgHom.toLinearMap_apply,
              TrivSqZeroExt.inlAlgHom_apply] using this
          have hab : a = b := by
            have := congrArg TrivSqZeroExt.snd hval
            simpa using this
          subst hab; rfl
        · right; intro z
          refine ⟨0, Subtype.ext ?_⟩
          simp only [map_zero, ZeroMemClass.coe_zero]
          exact ((Submodule.mem_bot k).mp (by simpa using z.property)).symm
      · right; intro z
        refine ⟨0, Subtype.ext ?_⟩
        simp only [map_zero, ZeroMemClass.coe_zero]
        have hbot : trivSqZeroExtGrading k k (j + 1 + (d + 1)) = ⊥ := by
          obtain ⟨r, hr⟩ : ∃ r, j + 1 + (d + 1) = r + 2 := ⟨j + d, by omega⟩
          rw [hr]; rfl
        exact ((Submodule.mem_bot k).mp (hbot ▸ z.property)).symm
  · intro j hj
    rcases j with _ | _ | j
    · rw [Nat.sub_zero, finrank_trivSqZeroExtGrading_zero, finrank_trivSqZeroExtGrading_one,
        Module.finrank_self]
    · rw [Nat.sub_self, finrank_trivSqZeroExtGrading_zero, finrank_trivSqZeroExtGrading_one,
        Module.finrank_self]
    · omega

/-- **Positive witness**: over any field `k`, the dual-number algebra `TrivSqZeroExt k k` satisfies
the strong Lefschetz property in the narrow sense of top degree `1`. -/
theorem hasStrongLefschetzNarrow_trivSqZeroExt_self (k : Type*) [Field k] :
    HasStrongLefschetzNarrow k (trivSqZeroExtGrading k k) 1 :=
  ⟨TrivSqZeroExt.inr 1, isStrongLefschetzElement_trivSqZeroExt_self k⟩

/-- **Negative witness**: over any field `k`, the 3-dimensional graded algebra
`TrivSqZeroExt k (k × k)` (isomorphic to `k[x, y] / (x, y)^2`, with Hilbert function `(1, 2)`)
fails the strong Lefschetz property in the narrow sense for every top degree `m : ℕ`. -/
theorem not_hasStrongLefschetzNarrow_trivSqZeroExt_prod (k : Type*) [Field k] (m : ℕ) :
    ¬ HasStrongLefschetzNarrow k (trivSqZeroExtGrading k (k × k)) m := by
  rintro ⟨ℓ, hℓ⟩
  rcases m with _ | _ | m
  · have hbot := hℓ.grade_eq_bot 1 (by omega)
    have hdim : Module.finrank k (trivSqZeroExtGrading k (k × k) 1) = 0 := by
      rw [hbot, finrank_bot]
    rw [finrank_trivSqZeroExtGrading_one, Module.finrank_prod, Module.finrank_self] at hdim
    omega
  · have hsym := hℓ.hilbert_symm 0 (by omega)
    rw [Nat.sub_zero, finrank_trivSqZeroExtGrading_zero, finrank_trivSqZeroExtGrading_one,
      Module.finrank_prod, Module.finrank_self] at hsym
    omega
  · have hsym := hℓ.hilbert_symm 0 (by omega)
    rw [Nat.sub_zero, finrank_trivSqZeroExtGrading_zero, trivSqZeroExtGrading_add_two,
      finrank_bot] at hsym
    omega

end Witnesses

end GradedAlgebra
