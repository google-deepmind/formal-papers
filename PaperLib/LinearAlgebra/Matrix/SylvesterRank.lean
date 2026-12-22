module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Sylvester and Frobenius Rank Inequalities for Linear Maps and Matrices

This module develops Sylvester's and Frobenius's rank inequalities and their nullity and equality
characterizations for linear maps over division rings and matrices over integral domains and fields,
extending `Mathlib.LinearAlgebra.Matrix.Rank` (`Matrix.rank_mul_ge`) and
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`Matrix.rank_add_rank_le_card_add_rank_mul`,
`Matrix.rank_mul_add_rank_mul_le`).

## Main declarations

- `LinearMap.finrank_range_add_finrank_range_le`,
  `LinearMap.finrank_range_add_finrank_range_eq_iff`: Sylvester's rank inequality for composable
  linear maps over a division ring with finite-dimensional middle space, and its kernel-in-range
  equality criterion.
- `LinearMap.finrank_ker_comp_eq_finrank_ker_add_finrank_inf_ker`,
  `LinearMap.finrank_ker_comp_le_finrank_ker_add_finrank_ker`,
  `LinearMap.finrank_ker_comp_eq_finrank_ker_add_finrank_ker_iff`: exact nullity formula,
  Sylvester's nullity bound, and equality criterion for compositions of linear maps.
- `LinearMap.finrank_range_comp_add_finrank_range_comp_le`,
  `LinearMap.finrank_range_comp_add_finrank_range_comp_eq_iff`: Frobenius's rank inequality for
  three composable linear maps and its equality criterion.
- `Matrix.rank_mul_add_rank_mul_le_of_isDomain`: Frobenius's matrix rank inequality over an
  arbitrary commutative integral domain.
- `Matrix.rank_add_rank_eq_card_add_rank_mul_iff`, `Matrix.rank_mul_add_rank_mul_eq_iff`:
  equality characterizations for Sylvester's and Frobenius's matrix rank inequalities over a field.
- `LinearMap.exists_finrank_range_add_finrank_range_eq_fin_two`,
  `LinearMap.exists_finrank_range_add_finrank_range_lt_fin_two`,
  `LinearMap.exists_finrank_ker_comp_eq_fin_two`,
  `LinearMap.exists_finrank_ker_comp_lt_fin_two`,
  `Matrix.exists_sylvester_rank_eq_fin_two_rat`,
  `Matrix.exists_sylvester_rank_lt_fin_two_rat`,
  `Matrix.exists_sylvester_rank_eq_fin_two_zmod_two`,
  `Matrix.exists_frobenius_rank_eq_fin_two_rat`,
  `Matrix.exists_frobenius_rank_lt_fin_two_rat`,
  `Matrix.exists_frobenius_rank_eq_fin_two_zmod_two`: concrete equality and strict-inequality
  witnesses on `Fin 2` over `ℚ` and `ZMod 2`.

## References

* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

open Module Submodule

section DivisionRing

variable {K V₁ V₂ V₃ V₄ : Type*} [DivisionRing K]
  [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]
  [AddCommGroup V₄] [Module K V₄]

private lemma range_domRestrict_range (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    LinearMap.range (f.domRestrict (LinearMap.range g)) = LinearMap.range (f.comp g) := by
  ext y
  simp only [mem_range, domRestrict_apply, Subtype.exists, comp_apply]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨g x, ⟨x, rfl⟩, hx⟩⟩

private lemma map_subtype_ker_domRestrict (f : V₂ →ₗ[K] V₃) (W : Submodule K V₂) :
    (LinearMap.ker (f.domRestrict W)).map W.subtype = W ⊓ LinearMap.ker f := by
  ext x
  simp only [Submodule.mem_map, mem_ker, domRestrict_apply, subtype_apply, Subtype.exists,
    exists_and_right, exists_eq_right, mem_inf, exists_prop]

private lemma finrank_ker_domRestrict (f : V₂ →ₗ[K] V₃) (W : Submodule K V₂) :
    finrank K (LinearMap.ker (f.domRestrict W)) =
      finrank K (W ⊓ LinearMap.ker f : Submodule K V₂) := by
  rw [← Submodule.finrank_map_subtype_eq W, map_subtype_ker_domRestrict]

/-- **Sylvester's rank inequality for linear maps.** For composable linear maps `g : V₁ →ₗ[K] V₂`
and `f : V₂ →ₗ[K] V₃` over a division ring `K` with `V₂` finite-dimensional,
`finrank K (range f) + finrank K (range g) ≤ finrank K V₂ + finrank K (range (f ∘ g))`. -/
theorem finrank_range_add_finrank_range_le [Module.Finite K V₂]
    (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g) ≤
      finrank K V₂ + finrank K (LinearMap.range (f.comp g)) := by
  have hf := f.finrank_range_add_finrank_ker
  have hfg := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  rw [range_domRestrict_range, finrank_ker_domRestrict] at hfg
  have hle : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤
      finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- Equality holds in Sylvester's rank inequality for linear maps if and only if
`ker f ≤ range g`. -/
theorem finrank_range_add_finrank_range_eq_iff [Module.Finite K V₂]
    (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g) =
      finrank K V₂ + finrank K (LinearMap.range (f.comp g)) ↔
      LinearMap.ker f ≤ LinearMap.range g := by
  have hf := f.finrank_range_add_finrank_ker
  have hfg := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  rw [range_domRestrict_range, finrank_ker_domRestrict] at hfg
  have hle : (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤ LinearMap.ker f :=
    inf_le_right
  have hdim_le : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤
      finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono hle
  constructor
  · intro heq
    have hfin_eq : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) =
        finrank K (LinearMap.ker f) := by omega
    have hsub := Submodule.eq_of_le_of_finrank_eq hle hfin_eq
    exact hsub ▸ inf_le_left
  · intro hker
    have hinf : (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) = LinearMap.ker f :=
      inf_of_le_right hker
    rw [hinf] at hfg
    omega

/-- Exact nullity formula for a composition `f ∘ g` of linear maps with finite-dimensional domain
`V₁`: `finrank K (ker (f ∘ g)) = finrank K (ker g) + finrank K (range g ⊓ ker f)`. -/
theorem finrank_ker_comp_eq_finrank_ker_add_finrank_inf_ker
    [Module.Finite K V₁] (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.ker (f.comp g)) =
      finrank K (LinearMap.ker g) +
        finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) := by
  have hg := g.finrank_range_add_finrank_ker
  have hcomp := (f.comp g).finrank_range_add_finrank_ker
  have hfg := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  rw [range_domRestrict_range, finrank_ker_domRestrict] at hfg
  omega

/-- **Sylvester's nullity inequality.** For composable linear maps `g : V₁ →ₗ[K] V₂` and
`f : V₂ →ₗ[K] V₃` with finite-dimensional `V₁` and `V₂`,
`finrank K (ker (f ∘ g)) ≤ finrank K (ker f) + finrank K (ker g)`. -/
theorem finrank_ker_comp_le_finrank_ker_add_finrank_ker
    [Module.Finite K V₁] [Module.Finite K V₂] (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.ker (f.comp g)) ≤
      finrank K (LinearMap.ker f) + finrank K (LinearMap.ker g) := by
  have h := finrank_ker_comp_eq_finrank_ker_add_finrank_inf_ker f g
  have hle : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤
      finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- Equality holds in Sylvester's nullity inequality for `f ∘ g` if and only if
`ker f ≤ range g`. -/
theorem finrank_ker_comp_eq_finrank_ker_add_finrank_ker_iff
    [Module.Finite K V₁] [Module.Finite K V₂] (f : V₂ →ₗ[K] V₃) (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.ker (f.comp g)) =
      finrank K (LinearMap.ker f) + finrank K (LinearMap.ker g) ↔
      LinearMap.ker f ≤ LinearMap.range g := by
  have h := finrank_ker_comp_eq_finrank_ker_add_finrank_inf_ker f g
  have hle : (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤ LinearMap.ker f :=
    inf_le_right
  have hdim_le : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) ≤
      finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono hle
  constructor
  · intro heq
    have hfin_eq : finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₂) =
        finrank K (LinearMap.ker f) := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq) ▸ inf_le_left
  · intro hker
    rw [inf_of_le_right hker] at h
    omega

/-- **Frobenius's rank inequality for linear maps.** Given composable linear maps
`h : V₁ →ₗ[K] V₂`, `g : V₂ →ₗ[K] V₃`, and `f : V₃ →ₗ[K] V₄` over a division ring `K` such that
`LinearMap.range g` is finite-dimensional,
`finrank K (range (f ∘ g)) + finrank K (range (g ∘ h)) ≤
  finrank K (range g) + finrank K (range (f ∘ g ∘ h))`. -/
theorem finrank_range_comp_add_finrank_range_comp_le (f : V₃ →ₗ[K] V₄) (g : V₂ →ₗ[K] V₃)
    (h : V₁ →ₗ[K] V₂) [Module.Finite K (LinearMap.range g)] :
    finrank K (LinearMap.range (f.comp g)) + finrank K (LinearMap.range (g.comp h)) ≤
      finrank K (LinearMap.range g) + finrank K (LinearMap.range (f.comp (g.comp h))) := by
  have hle : LinearMap.range (g.comp h) ≤ LinearMap.range g :=
    LinearMap.range_comp_le_range h g
  have := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h1 := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  have h2 := (f.domRestrict (LinearMap.range (g.comp h))).finrank_range_add_finrank_ker
  rw [range_domRestrict_range, finrank_ker_domRestrict] at h1
  rw [range_domRestrict_range, finrank_ker_domRestrict] at h2
  have hker : finrank K (LinearMap.range (g.comp h) ⊓ LinearMap.ker f : Submodule K V₃) ≤
      finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₃) :=
    Submodule.finrank_mono (inf_le_inf_right _ hle)
  omega

/-- Equality holds in Frobenius's rank inequality for linear maps if and only if
`range g ⊓ ker f ≤ range (g ∘ h)`. -/
theorem finrank_range_comp_add_finrank_range_comp_eq_iff (f : V₃ →ₗ[K] V₄) (g : V₂ →ₗ[K] V₃)
    (h : V₁ →ₗ[K] V₂) [Module.Finite K (LinearMap.range g)] :
    finrank K (LinearMap.range (f.comp g)) + finrank K (LinearMap.range (g.comp h)) =
      finrank K (LinearMap.range g) + finrank K (LinearMap.range (f.comp (g.comp h))) ↔
      LinearMap.range g ⊓ LinearMap.ker f ≤ LinearMap.range (g.comp h) := by
  have hle : LinearMap.range (g.comp h) ≤ LinearMap.range g :=
    LinearMap.range_comp_le_range h g
  have := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h1 := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  have h2 := (f.domRestrict (LinearMap.range (g.comp h))).finrank_range_add_finrank_ker
  rw [range_domRestrict_range, finrank_ker_domRestrict] at h1
  rw [range_domRestrict_range, finrank_ker_domRestrict] at h2
  have hsub : (LinearMap.range (g.comp h) ⊓ LinearMap.ker f : Submodule K V₃) ≤
      LinearMap.range g ⊓ LinearMap.ker f :=
    inf_le_inf_right _ hle
  have hker : finrank K (LinearMap.range (g.comp h) ⊓ LinearMap.ker f : Submodule K V₃) ≤
      finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₃) :=
    Submodule.finrank_mono hsub
  constructor
  · intro heq
    have hfin_eq : finrank K (LinearMap.range (g.comp h) ⊓ LinearMap.ker f : Submodule K V₃) =
        finrank K (LinearMap.range g ⊓ LinearMap.ker f : Submodule K V₃) := by omega
    have h_eq := Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
    exact h_eq ▸ inf_le_left
  · intro hinf
    have h_eq : (LinearMap.range (g.comp h) ⊓ LinearMap.ker f : Submodule K V₃) =
        LinearMap.range g ⊓ LinearMap.ker f :=
      le_antisymm hsub (le_inf hinf inf_le_right)
    rw [h_eq] at h2
    omega

end DivisionRing

end LinearMap

namespace Matrix

open Module Submodule

section DomainFrobenius

private lemma range_domRestrict_mulVecLin {R l m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (B : Matrix m n R) :
    LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range B.mulVecLin)) =
      LinearMap.range (A * B).mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, mulVecLin_apply]
  refine ⟨fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨B *ᵥ v, ⟨v, rfl⟩, ?_⟩⟩
  · simpa [← Matrix.mulVec_mulVec] using hv
  · simpa [Matrix.mulVec_mulVec] using hv

/-- **Frobenius's rank inequality over an integral domain.** For composable matrices
`A : Matrix l m R`, `B : Matrix m n R`, and `C : Matrix n p R` over a commutative integral domain
`R`, `(A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank`. -/
theorem rank_mul_add_rank_mul_le_of_isDomain {R l m n p : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [Fintype n] [Finite p]
    (A : Matrix l m R) (B : Matrix m n R) (C : Matrix n p R) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank := by
  have := Fintype.ofFinite p
  let f : (m → R) →ₗ[R] (l → R) := A.mulVecLin
  let U : Submodule R (m → R) := LinearMap.range B.mulVecLin
  let W : Submodule R (m → R) := LinearMap.range (B * C).mulVecLin
  have hWU : W ≤ U := by
    change LinearMap.range (B * C).mulVecLin ≤ LinearMap.range B.mulVecLin
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range C.mulVecLin B.mulVecLin
  have : Module.Finite R U := Module.Finite.range B.mulVecLin
  have : Module.Finite R W := Module.Finite.range (B * C).mulVecLin
  have hU := (f.domRestrict U).finrank_range_add_finrank_ker
  have hW := (f.domRestrict W).finrank_range_add_finrank_ker
  have hrU : finrank R (LinearMap.range (f.domRestrict U)) = (A * B).rank := by
    rw [range_domRestrict_mulVecLin A B, Matrix.finrank_range_mulVecLin]
  have hrW : finrank R (LinearMap.range (f.domRestrict W)) = (A * B * C).rank := by
    rw [range_domRestrict_mulVecLin A (B * C), ← Matrix.mul_assoc, Matrix.finrank_range_mulVecLin]
  have hker : finrank R (LinearMap.ker (f.domRestrict W)) ≤
      finrank R (LinearMap.ker (f.domRestrict U)) := by
    rw [← Submodule.finrank_map_subtype_eq W, ← Submodule.finrank_map_subtype_eq U]
    refine Cardinal.toNat_le_toNat (Submodule.rank_mono ?_)
      ((Submodule.rank_le _).trans_lt (rank_lt_aleph0 R (m → R)))
    rintro x ⟨⟨y, hyW⟩, hyker, rfl⟩
    refine ⟨⟨y, hWU hyW⟩, ?_, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.domRestrict_apply] using hyker
  have hUrank : finrank R U = B.rank := Matrix.finrank_range_mulVecLin B
  have hWrank : finrank R W = (B * C).rank := Matrix.finrank_range_mulVecLin (B * C)
  rw [hrU, hUrank] at hU
  rw [hrW, hWrank] at hW
  omega

end DomainFrobenius

section FieldEquality

variable {R l m n p : Type*} [Field R] [Fintype m] [Fintype n]

/-- Equality holds in Sylvester's matrix rank inequality over a field if and only if
`ker A.mulVecLin ≤ range B.mulVecLin`. -/
theorem rank_add_rank_eq_card_add_rank_mul_iff
    (A : Matrix l m R) (B : Matrix m n R) :
    A.rank + B.rank = Fintype.card m + (A * B).rank ↔
      LinearMap.ker A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  have h := LinearMap.finrank_range_add_finrank_range_eq_iff A.mulVecLin B.mulVecLin
  rw [← Matrix.finrank_range_mulVecLin A, ← Matrix.finrank_range_mulVecLin B,
    ← Matrix.finrank_range_mulVecLin (A * B), mulVecLin_mul]
  simpa only [Module.finrank_fintype_fun_eq_card] using h

/-- Equality holds in Frobenius's matrix rank inequality over a field if and only if
`range B.mulVecLin ⊓ ker A.mulVecLin ≤ range (B * C).mulVecLin`. -/
theorem rank_mul_add_rank_mul_eq_iff [Fintype p]
    (A : Matrix l m R) (B : Matrix m n R) (C : Matrix n p R) :
    (A * B).rank + (B * C).rank = B.rank + (A * B * C).rank ↔
      LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin ≤
        LinearMap.range (B * C).mulVecLin := by
  have : Module.Finite R (LinearMap.range B.mulVecLin) := Module.Finite.range B.mulVecLin
  have h := LinearMap.finrank_range_comp_add_finrank_range_comp_eq_iff
    A.mulVecLin B.mulVecLin C.mulVecLin
  rw [← Matrix.finrank_range_mulVecLin (A * B), ← Matrix.finrank_range_mulVecLin (B * C),
    ← Matrix.finrank_range_mulVecLin B, ← Matrix.finrank_range_mulVecLin (A * B * C),
    mulVecLin_mul, mulVecLin_mul, mulVecLin_mul, mulVecLin_mul, LinearMap.comp_assoc]
  exact h

end FieldEquality

end Matrix

section Witnesses

open Module

private noncomputable def finTwoProjZero (K : Type*) [Zero K] [One K] :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private noncomputable def finTwoProjOne (K : Type*) [Zero K] [One K] :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private lemma rank_finTwoProjAt {K : Type*} [CommRing K] [StrongRankCondition K]
    (k : Fin 2) :
    (Matrix.of (fun i j : Fin 2 ↦ if i = k ∧ j = k then (1 : K) else 0)).rank = 1 := by
  rw [← Matrix.finrank_span_range_col]
  have hspan : Submodule.span K (Set.range (Matrix.of
      (fun i j : Fin 2 ↦ if i = k ∧ j = k then (1 : K) else 0)).col) =
      Submodule.span K ({Pi.single k (1 : K)} : Set (Fin 2 → K)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases hjk : j = k
      · subst hjk
        refine Submodule.subset_span ?_
        simp only [Set.mem_singleton_iff]
        ext i
        simp [Matrix.col_apply, Pi.single_apply]
      · have hcol : (Matrix.of (fun i j : Fin 2 ↦
            if i = k ∧ j = k then (1 : K) else 0)).col j = 0 := by
          ext i
          simp [Matrix.col_apply, hjk]
        rw [hcol]
        exact Submodule.zero_mem _
    · rintro _ rfl
      refine ⟨k, ?_⟩
      ext i
      simp [Matrix.col_apply, Pi.single_apply]
  have hli :
      LinearIndependent K (fun _ : Unit ↦ Pi.single (M := fun _ : Fin 2 ↦ K) k (1 : K)) := by
    rw [linearIndependent_iff]
    intro l hl
    refine Finsupp.ext fun u ↦ ?_
    have hk := congrFun hl k
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hk
  rw [hspan, show ({Pi.single (M := fun _ : Fin 2 ↦ K) k (1 : K)} : Set (Fin 2 → K)) =
      Set.range (fun _ : Unit ↦ Pi.single (M := fun _ : Fin 2 ↦ K) k (1 : K)) by simp,
    finrank_span_eq_card hli, Fintype.card_unique]

private lemma rank_finTwoProjZero (K : Type*) [CommRing K] [StrongRankCondition K] :
    (finTwoProjZero K).rank = 1 :=
  rank_finTwoProjAt 0

private lemma rank_finTwoProjOne (K : Type*) [CommRing K] [StrongRankCondition K] :
    (finTwoProjOne K).rank = 1 :=
  rank_finTwoProjAt 1

private lemma finTwoProjZero_mul_finTwoProjOne (K : Type*) [Semiring K] :
    finTwoProjZero K * finTwoProjOne K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finTwoProjZero, finTwoProjOne, Matrix.mul_apply]

private lemma finTwoProjZero_mul_self (K : Type*) [Semiring K] :
    finTwoProjZero K * finTwoProjZero K = finTwoProjZero K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finTwoProjZero, Matrix.mul_apply]

private lemma finTwoProjZero_ne_zero (K : Type*) [Semiring K] [Nontrivial K] :
    finTwoProjZero K ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) h
  simp [finTwoProjZero] at h00

private lemma finTwoProjOne_ne_zero (K : Type*) [Semiring K] [Nontrivial K] :
    finTwoProjOne K ≠ 0 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) h
  simp [finTwoProjOne] at h11

private lemma mulVecLin_ne_zero_of_ne_zero {R m n : Type*} [CommSemiring R] [Fintype n]
    {A : Matrix m n R} (hA : A ≠ 0) : A.mulVecLin ≠ 0 := by
  classical
  intro h
  apply hA
  ext i j
  have hij := congrArg (fun φ : (n → R) →ₗ[R] (m → R) ↦ φ (Pi.single j 1) i) h
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hij

namespace LinearMap

/-- Non-vacuous equality witness for `LinearMap.finrank_range_add_finrank_range_le` on
`Fin 2 → ℚ` with nontrivial rank-one projections `f` and `g` satisfying `f ∘ g = 0`. -/
theorem exists_finrank_range_add_finrank_range_eq_fin_two :
    ∃ f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      f ≠ 0 ∧ g ≠ 0 ∧
      finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range g) =
        finrank ℚ (Fin 2 → ℚ) + finrank ℚ (LinearMap.range (f.comp g)) := by
  refine ⟨(finTwoProjZero ℚ).mulVecLin, (finTwoProjOne ℚ).mulVecLin,
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ),
    mulVecLin_ne_zero_of_ne_zero (finTwoProjOne_ne_zero ℚ), ?_⟩
  rw [← Matrix.mulVecLin_mul, finTwoProjZero_mul_finTwoProjOne, Matrix.mulVecLin_zero,
    LinearMap.range_zero, finrank_bot, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
    rank_finTwoProjZero, rank_finTwoProjOne]

/-- Strict-inequality witness for `LinearMap.finrank_range_add_finrank_range_le` on
`Fin 2 → ℚ` with `f = g` a rank-one projection. -/
theorem exists_finrank_range_add_finrank_range_lt_fin_two :
    ∃ f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      f ≠ 0 ∧ g ≠ 0 ∧
      finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range g) <
        finrank ℚ (Fin 2 → ℚ) + finrank ℚ (LinearMap.range (f.comp g)) := by
  refine ⟨(finTwoProjZero ℚ).mulVecLin, (finTwoProjZero ℚ).mulVecLin,
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ),
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ), ?_⟩
  rw [← Matrix.mulVecLin_mul, finTwoProjZero_mul_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Matrix.finrank_range_mulVecLin, rank_finTwoProjZero]
  omega

/-- Non-vacuous equality witness for `LinearMap.finrank_ker_comp_le_finrank_ker_add_finrank_ker`
on `Fin 2 → ℚ`. -/
theorem exists_finrank_ker_comp_eq_fin_two :
    ∃ f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      f ≠ 0 ∧ g ≠ 0 ∧
      finrank ℚ (LinearMap.ker (f.comp g)) =
        finrank ℚ (LinearMap.ker f) + finrank ℚ (LinearMap.ker g) := by
  refine ⟨(finTwoProjZero ℚ).mulVecLin, (finTwoProjOne ℚ).mulVecLin,
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ),
    mulVecLin_ne_zero_of_ne_zero (finTwoProjOne_ne_zero ℚ), ?_⟩
  have hf := (finTwoProjZero ℚ).mulVecLin.finrank_range_add_finrank_ker
  have hg := (finTwoProjOne ℚ).mulVecLin.finrank_range_add_finrank_ker
  have hr0 : finrank ℚ (LinearMap.range (finTwoProjZero ℚ).mulVecLin) = 1 :=
    (Matrix.finrank_range_mulVecLin _).trans (rank_finTwoProjZero ℚ)
  have hr1 : finrank ℚ (LinearMap.range (finTwoProjOne ℚ).mulVecLin) = 1 :=
    (Matrix.finrank_range_mulVecLin _).trans (rank_finTwoProjOne ℚ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf hg
  rw [← Matrix.mulVecLin_mul, finTwoProjZero_mul_finTwoProjOne, Matrix.mulVecLin_zero,
    LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Strict-inequality witness for `LinearMap.finrank_ker_comp_le_finrank_ker_add_finrank_ker`
on `Fin 2 → ℚ`. -/
theorem exists_finrank_ker_comp_lt_fin_two :
    ∃ f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ),
      f ≠ 0 ∧ g ≠ 0 ∧
      finrank ℚ (LinearMap.ker (f.comp g)) <
        finrank ℚ (LinearMap.ker f) + finrank ℚ (LinearMap.ker g) := by
  refine ⟨(finTwoProjZero ℚ).mulVecLin, (finTwoProjZero ℚ).mulVecLin,
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ),
    mulVecLin_ne_zero_of_ne_zero (finTwoProjZero_ne_zero ℚ), ?_⟩
  have hf := (finTwoProjZero ℚ).mulVecLin.finrank_range_add_finrank_ker
  have hr0 : finrank ℚ (LinearMap.range (finTwoProjZero ℚ).mulVecLin) = 1 :=
    (Matrix.finrank_range_mulVecLin _).trans (rank_finTwoProjZero ℚ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf
  rw [← Matrix.mulVecLin_mul, finTwoProjZero_mul_self]
  omega

end LinearMap

namespace Matrix

/-- Non-vacuous equality witness for Sylvester's matrix rank inequality on `Fin 2` over `ℚ`. -/
theorem exists_sylvester_rank_eq_fin_two_rat :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.rank + B.rank = Fintype.card (Fin 2) + (A * B).rank := by
  refine ⟨finTwoProjZero ℚ, finTwoProjOne ℚ,
    finTwoProjZero_ne_zero ℚ, finTwoProjOne_ne_zero ℚ, ?_⟩
  rw [finTwoProjZero_mul_finTwoProjOne, Matrix.rank_zero, rank_finTwoProjZero, rank_finTwoProjOne,
    Fintype.card_fin]

/-- Strict-inequality witness for Sylvester's matrix rank inequality on `Fin 2` over `ℚ`. -/
theorem exists_sylvester_rank_lt_fin_two_rat :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ A.rank + B.rank < Fintype.card (Fin 2) + (A * B).rank := by
  refine ⟨finTwoProjZero ℚ, finTwoProjZero ℚ,
    finTwoProjZero_ne_zero ℚ, finTwoProjZero_ne_zero ℚ, ?_⟩
  rw [finTwoProjZero_mul_self, rank_finTwoProjZero, Fintype.card_fin]
  omega

/-- Non-vacuous equality witness for Sylvester's matrix rank inequality on `Fin 2` over `ZMod 2`. -/
theorem exists_sylvester_rank_eq_fin_two_zmod_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A ≠ 0 ∧ B ≠ 0 ∧ A.rank + B.rank = Fintype.card (Fin 2) + (A * B).rank := by
  refine ⟨finTwoProjZero (ZMod 2), finTwoProjOne (ZMod 2),
    finTwoProjZero_ne_zero (ZMod 2), finTwoProjOne_ne_zero (ZMod 2), ?_⟩
  rw [finTwoProjZero_mul_finTwoProjOne, Matrix.rank_zero, rank_finTwoProjZero, rank_finTwoProjOne,
    Fintype.card_fin]

/-- Non-vacuous equality witness for Frobenius's matrix rank inequality on `Fin 2` over `ℚ`. -/
theorem exists_frobenius_rank_eq_fin_two_rat :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      (A * B).rank + (B * C).rank = B.rank + (A * B * C).rank := by
  refine ⟨finTwoProjZero ℚ, (1 : Matrix (Fin 2) (Fin 2) ℚ), finTwoProjOne ℚ,
    finTwoProjZero_ne_zero ℚ, one_ne_zero, finTwoProjOne_ne_zero ℚ, ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul, finTwoProjZero_mul_finTwoProjOne, Matrix.rank_zero,
    Matrix.rank_one, rank_finTwoProjZero, rank_finTwoProjOne, Fintype.card_fin]

/-- Strict-inequality witness for Frobenius's matrix rank inequality on `Fin 2` over `ℚ`. -/
theorem exists_frobenius_rank_lt_fin_two_rat :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      (A * B).rank + (B * C).rank < B.rank + (A * B * C).rank := by
  refine ⟨finTwoProjZero ℚ, (1 : Matrix (Fin 2) (Fin 2) ℚ), finTwoProjZero ℚ,
    finTwoProjZero_ne_zero ℚ, one_ne_zero, finTwoProjZero_ne_zero ℚ, ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul, finTwoProjZero_mul_self, Matrix.rank_one,
    rank_finTwoProjZero, Fintype.card_fin]
  omega

/-- Non-vacuous equality witness for Frobenius's matrix rank inequality on `Fin 2` over
`ZMod 2`. -/
theorem exists_frobenius_rank_eq_fin_two_zmod_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      (A * B).rank + (B * C).rank = B.rank + (A * B * C).rank := by
  refine ⟨finTwoProjZero (ZMod 2), (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)), finTwoProjOne (ZMod 2),
    finTwoProjZero_ne_zero (ZMod 2), one_ne_zero, finTwoProjOne_ne_zero (ZMod 2), ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul, finTwoProjZero_mul_finTwoProjOne, Matrix.rank_zero,
    Matrix.rank_one, rank_finTwoProjZero, rank_finTwoProjOne, Fintype.card_fin]

end Matrix

end Witnesses
