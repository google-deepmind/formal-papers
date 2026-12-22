/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.TotalComplex.Basic

import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.Exact
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Low-Degree Five-Term Exact Sequence for First-Quadrant Double Complexes

This module develops the row-homology complexes `E¹_{•, q}(K)`, the degree-2 total homology
vanishing criterion, and the low-degree five-term exact sequence
`H_2(Tot K) ⟶ E²_{2, 0}(K) ⟶ E²_{0, 1}(K) ⟶ H_1(Tot K) ⟶ E²_{1, 0}(K) ⟶ 0`
for an arbitrary first-quadrant double complex
`K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)`
over an arbitrary unital ring `R`.

## Main declarations

- `HomologicalComplex₂.rowHomologyComplex`: horizontal `E¹_{•, q}` chain complex of `K`.
- `HomologicalComplex₂.isZero_total_homology_two`: degree-2 total homology vanishing criterion.
- `HomologicalComplex₂.twoRowE201IsoCokernel`, `HomologicalComplex₂.twoRowE101ToE201`,
  `HomologicalComplex₂.columnZeroι`: cokernel identification of `E²_{0, 1}` and column-0 inclusion.
- `HomologicalComplex₂.twoRowEdgeH2ToE220`, `HomologicalComplex₂.twoRowTransgression`,
  `HomologicalComplex₂.twoRowEdgeE201ToH1`, `HomologicalComplex₂.twoRowEdgeH1ToE210`: maps of the
  five-term exact sequence `H_2(Tot K) ⟶ E²_{2, 0} ⟶ E²_{0, 1} ⟶ H_1(Tot K) ⟶ E²_{1, 0} ⟶ 0`.
- `HomologicalComplex₂.twoRow_exact_E220`, `HomologicalComplex₂.twoRow_exact_E201`,
  `HomologicalComplex₂.twoRow_exact_H1`, `HomologicalComplex₂.twoRow_surjective_edgeH1ToE210`,
  `HomologicalComplex₂.twoRow_columnZero_comp_edgeE201ToH1`: exactness, surjectivity, and column-0
  compatibility of the five-term sequence.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe v

namespace HomologicalComplex₂

/-! ### Part 1: Row-homology complex and total-complex coordinate calculus -/

section RowHomology

variable {C : Type*} [Category* C] [Abelian C]

/-- The `q`-th row homology complex `E¹_{•, q}` of a first-quadrant double complex `K`:
its degree-`p` term is `(K.X p).homology q` and its differential `p ⟶ p'` is
`HomologicalComplex.homologyMap (K.d p p') q`. -/
def rowHomologyComplex (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q : ℕ) :
    ChainComplex C ℕ :=
  ((HomologicalComplex.homologyFunctor C (down ℕ) q).mapHomologicalComplex (down ℕ)).obj K

/-- Definitional unfolding of `HomologicalComplex₂.rowHomologyComplex`. -/
theorem rowHomologyComplex_def (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q : ℕ) :
    rowHomologyComplex K q =
      ((HomologicalComplex.homologyFunctor C (down ℕ) q).mapHomologicalComplex (down ℕ)).obj K :=
  (rfl)

/-- The degree-`p` object of `rowHomologyComplex K q` is `(K.X p).homology q`. -/
@[simp]
theorem rowHomologyComplex_X (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q p : ℕ) :
    (rowHomologyComplex K q).X p = (K.X p).homology q := (rfl)

/-- The differential of `rowHomologyComplex K q` is `HomologicalComplex.homologyMap (K.d p p') q`
up to the canonical object identifications `rowHomologyComplex_X`. -/
@[simp]
theorem rowHomologyComplex_d (K : HomologicalComplex₂ C (down ℕ) (down ℕ)) (q p p' : ℕ) :
    (rowHomologyComplex K q).d p p' =
      eqToHom (rowHomologyComplex_X K q p) ≫
        HomologicalComplex.homologyMap (K.d p p') q ≫
        eqToHom (rowHomologyComplex_X K q p').symm := by
  change HomologicalComplex.homologyMap (K.d p p') q =
    eqToHom rfl ≫ HomologicalComplex.homologyMap (K.d p p') q ≫ eqToHom rfl
  simp

end RowHomology

section TotalCoords

variable {R : Type v} [Ring R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (down ℕ) (down ℕ))

/-- Projection from `(K.total (down ℕ)).X n` onto the `(p, q)` summand (`p + q = n`). -/
private def projTotal (p q n : ℕ) (h : p + q = n) : (K.total (down ℕ)).X n ⟶ (K.X p).X q :=
  K.totalDesc fun p' q' h' ↦
    if hp : p' = p then (K.XXIsoOfEq _ _ _ hp (by simp at h'; omega)).hom else 0

private lemma ιTotal_projTotal_self (p q n : ℕ) (h h' : p + q = n) :
    K.ιTotal (down ℕ) p q n h' ≫ projTotal K p q n h = 𝟙 ((K.X p).X q) := by
  simp [projTotal, XXIsoOfEq_rfl]

private lemma ιTotal_projTotal_ne (p q p' q' n : ℕ) (h : p + q = n) (h' : p' + q' = n)
    (hne : p' ≠ p) : K.ιTotal (down ℕ) p' q' n h' ≫ projTotal K p q n h = 0 := by
  simp [projTotal, hne]

private lemma projTotal_ιTotal_self_apply (p q n : ℕ) (h : p + q = n) (x : (K.X p).X q) :
    projTotal K p q n h (K.ιTotal (down ℕ) p q n h x) = x := by
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
    ConcreteCategory.congr_hom (ιTotal_projTotal_self K p q n h h) x

private lemma projTotal_ιTotal_ne_apply (p q p' q' n : ℕ) (h : p + q = n) (h' : p' + q' = n)
    (hne : p' ≠ p) (x : (K.X p').X q') :
    projTotal K p q n h (K.ιTotal (down ℕ) p' q' n h' x) = 0 := by
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using
    ConcreteCategory.congr_hom (ιTotal_projTotal_ne K p q p' q' n h h' hne) x

private lemma total_decomp_deg1 (x : (K.total (down ℕ)).X 1) :
    x = K.ιTotal (down ℕ) 1 0 1 rfl (projTotal K 1 0 1 rfl x) +
      K.ιTotal (down ℕ) 0 1 1 rfl (projTotal K 0 1 1 rfl x) := by
  have hid : projTotal K 1 0 1 rfl ≫ K.ιTotal (down ℕ) 1 0 1 rfl +
      projTotal K 0 1 1 rfl ≫ K.ιTotal (down ℕ) 0 1 1 rfl = 𝟙 _ := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq; rw [Preadditive.comp_add, Category.comp_id]
    rcases p with _ | p
    · obtain rfl : q = 1 := by omega
      simp [← Category.assoc, ιTotal_projTotal_ne K 1 0 0 1 1 rfl rfl (by omega),
        ιTotal_projTotal_self]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      simp [← Category.assoc, ιTotal_projTotal_ne K 0 1 1 0 1 rfl rfl (by omega),
        ιTotal_projTotal_self]
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, ModuleCat.id_apply]
    using (ConcreteCategory.congr_hom hid x).symm

private lemma total_decomp_deg2 (x : (K.total (down ℕ)).X 2) :
    x = K.ιTotal (down ℕ) 2 0 2 rfl (projTotal K 2 0 2 rfl x) +
      K.ιTotal (down ℕ) 1 1 2 rfl (projTotal K 1 1 2 rfl x) +
      K.ιTotal (down ℕ) 0 2 2 rfl (projTotal K 0 2 2 rfl x) := by
  have hid : projTotal K 2 0 2 rfl ≫ K.ιTotal (down ℕ) 2 0 2 rfl +
      projTotal K 1 1 2 rfl ≫ K.ιTotal (down ℕ) 1 1 2 rfl +
      projTotal K 0 2 2 rfl ≫ K.ιTotal (down ℕ) 0 2 2 rfl = 𝟙 _ := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq
    rw [Preadditive.comp_add, Preadditive.comp_add, Category.comp_id]
    rcases p with _ | _ | p
    · obtain rfl : q = 2 := by omega
      simp [← Category.assoc, ιTotal_projTotal_ne K 2 0 0 2 2 rfl rfl (by omega),
        ιTotal_projTotal_ne K 1 1 0 2 2 rfl rfl (by omega), ιTotal_projTotal_self]
    · obtain rfl : q = 1 := by omega
      simp [← Category.assoc, ιTotal_projTotal_ne K 2 0 1 1 2 rfl rfl (by omega),
        ιTotal_projTotal_ne K 0 2 1 1 2 rfl rfl (by omega), ιTotal_projTotal_self]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      simp [← Category.assoc, ιTotal_projTotal_ne K 1 1 2 0 2 rfl rfl (by omega),
        ιTotal_projTotal_ne K 0 2 2 0 2 rfl rfl (by omega), ιTotal_projTotal_self]
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, ModuleCat.id_apply]
    using (ConcreteCategory.congr_hom hid x).symm

private lemma total_d_ιTotal_zero (p : ℕ) (x : (K.X (p + 1)).X 0) :
    (K.total (down ℕ)).d (p + 1) p (K.ιTotal (down ℕ) (p + 1) 0 (p + 1) rfl x) =
      K.ιTotal (down ℕ) p 0 p rfl (((K.d (p + 1) p).f 0) x) := by
  have h : K.ιTotal (down ℕ) (p + 1) 0 (p + 1) rfl ≫ (K.total (down ℕ)).d (p + 1) p =
      (K.d (p + 1) p).f 0 ≫ K.ιTotal (down ℕ) p 0 p rfl := by
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₂_eq_zero _ _ _ _ _ (by simp), add_zero,
      d₁_eq K _ (ComplexShape.down_mk _ _ rfl) 0 p rfl]; simp
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans (ConcreteCategory.congr_hom h x)

private lemma total_d_ιTotal_colZero (q : ℕ) (x : (K.X 0).X (q + 1)) :
    (K.total (down ℕ)).d (q + 1) q (K.ιTotal (down ℕ) 0 (q + 1) (q + 1) (zero_add _) x) =
      K.ιTotal (down ℕ) 0 q q (zero_add _) ((K.X 0).d (q + 1) q x) := by
  have h : K.ιTotal (down ℕ) 0 (q + 1) (q + 1) (zero_add _) ≫ (K.total (down ℕ)).d (q + 1) q =
      (K.X 0).d (q + 1) q ≫ K.ιTotal (down ℕ) 0 q q (zero_add _) := by
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₁_eq_zero _ _ _ _ _ (by simp), zero_add,
      d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) q (zero_add _)]; simp
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans (ConcreteCategory.congr_hom h x)

private lemma total_d_ιTotal_succ (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : (K.X (p + 1)).X (q + 1)) :
    (K.total (down ℕ)).d (n + 1) n (K.ιTotal (down ℕ) (p + 1) (q + 1) (n + 1) h x) =
      K.ιTotal (down ℕ) p (q + 1) n (by simp; omega) (((K.d (p + 1) p).f (q + 1)) x) +
        ((-1 : ℤˣ) ^ (p + 1)) •
          K.ιTotal (down ℕ) (p + 1) q n (by simp; omega) ((K.X (p + 1)).d (q + 1) q x) := by
  have hm : K.ιTotal (down ℕ) (p + 1) (q + 1) (n + 1) h ≫ (K.total (down ℕ)).d (n + 1) n =
      (K.d (p + 1) p).f (q + 1) ≫ K.ιTotal (down ℕ) p (q + 1) n (by simp; omega) +
        ((-1 : ℤˣ) ^ (p + 1)) •
          ((K.X (p + 1)).d (q + 1) q ≫ K.ιTotal (down ℕ) (p + 1) q n (by simp; omega)) := by
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
      d₁_eq K _ (ComplexShape.down_mk _ _ rfl) (q + 1) n (by simp; omega),
      d₂_eq K _ (p + 1) (ComplexShape.down_mk _ _ rfl) n (by simp; omega)]; simp
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply, Units.smul_def] using
    ConcreteCategory.congr_hom hm x

private lemma total_d_ιTotal_11 (x : (K.X 1).X 1) :
    (K.total (down ℕ)).d 2 1 (K.ιTotal (down ℕ) 1 1 2 rfl x) =
      K.ιTotal (down ℕ) 0 1 1 rfl (((K.d 1 0).f 1) x) -
        K.ιTotal (down ℕ) 1 0 1 rfl ((K.X 1).d 1 0 x) := by
  simpa [Units.smul_def, sub_eq_add_neg] using total_d_ιTotal_succ K 0 0 1 rfl x

private lemma total_d_ιTotal_12 (x : (K.X 1).X 2) :
    (K.total (down ℕ)).d 3 2 (K.ιTotal (down ℕ) 1 2 3 rfl x) =
      K.ιTotal (down ℕ) 0 2 2 rfl (((K.d 1 0).f 2) x) -
        K.ιTotal (down ℕ) 1 1 2 rfl ((K.X 1).d 2 1 x) := by
  simpa [Units.smul_def, sub_eq_add_neg] using total_d_ιTotal_succ K 0 1 2 rfl x

private lemma projTotal_total_d_10 (x : (K.total (down ℕ)).X 1) :
    projTotal K 0 0 0 rfl ((K.total (down ℕ)).d 1 0 x) =
      ((K.d 1 0).f 0) (projTotal K 1 0 1 rfl x) +
        (K.X 0).d 1 0 (projTotal K 0 1 1 rfl x) := by
  have h : (K.total (down ℕ)).d 1 0 ≫ projTotal K 0 0 0 rfl =
      projTotal K 1 0 1 rfl ≫ (K.d 1 0).f 0 + projTotal K 0 1 1 rfl ≫ (K.X 0).d 1 0 := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq; rw [Preadditive.comp_add]
    rcases p with _ | p
    · obtain rfl : q = 1 := by omega
      ext a; simp [total_d_ιTotal_colZero K 0, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega)]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      ext a; simp [total_d_ιTotal_zero K 0, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 0 1 1 0 1 rfl rfl (by omega)]
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom h x

private lemma projTotal_total_d_21_10 (x : (K.total (down ℕ)).X 2) :
    projTotal K 1 0 1 rfl ((K.total (down ℕ)).d 2 1 x) =
      ((K.d 2 1).f 0) (projTotal K 2 0 2 rfl x) -
        (K.X 1).d 1 0 (projTotal K 1 1 2 rfl x) := by
  have h : (K.total (down ℕ)).d 2 1 ≫ projTotal K 1 0 1 rfl =
      projTotal K 2 0 2 rfl ≫ (K.d 2 1).f 0 - projTotal K 1 1 2 rfl ≫ (K.X 1).d 1 0 := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq; rw [Preadditive.comp_sub]
    rcases p with _ | _ | p
    · obtain rfl : q = 2 := by omega
      ext a; simp [total_d_ιTotal_colZero K 1,
        projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 2 0 0 2 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 1 1 0 2 2 rfl rfl (by omega)]
    · obtain rfl : q = 1 := by omega
      ext a; simp [total_d_ιTotal_11, projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega), projTotal_ιTotal_self_apply]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      ext a; simp [total_d_ιTotal_zero K 1, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 1 1 2 0 2 rfl rfl (by omega)]
  simpa only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom h x

private lemma projTotal_total_d_21_01 (x : (K.total (down ℕ)).X 2) :
    projTotal K 0 1 1 rfl ((K.total (down ℕ)).d 2 1 x) =
      ((K.d 1 0).f 1) (projTotal K 1 1 2 rfl x) +
        (K.X 0).d 2 1 (projTotal K 0 2 2 rfl x) := by
  have h : (K.total (down ℕ)).d 2 1 ≫ projTotal K 0 1 1 rfl =
      projTotal K 1 1 2 rfl ≫ (K.d 1 0).f 1 + projTotal K 0 2 2 rfl ≫ (K.X 0).d 2 1 := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq; rw [Preadditive.comp_add]
    rcases p with _ | _ | p
    · obtain rfl : q = 2 := by omega
      ext a; simp [total_d_ιTotal_colZero K 1, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 1 1 0 2 2 rfl rfl (by omega)]
    · obtain rfl : q = 1 := by omega
      ext a; simp [total_d_ιTotal_11, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 0 1 1 0 1 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 0 2 1 1 2 rfl rfl (by omega)]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      ext a; simp [total_d_ιTotal_zero K 1,
        projTotal_ιTotal_ne_apply K 0 1 1 0 1 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 1 1 2 0 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 0 2 2 0 2 rfl rfl (by omega)]
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom h x

private lemma projTotal_total_d_32_20 (x : (K.total (down ℕ)).X 3) :
    projTotal K 2 0 2 rfl ((K.total (down ℕ)).d 3 2 x) =
      ((K.d 3 2).f 0) (projTotal K 3 0 3 rfl x) +
        (K.X 2).d 1 0 (projTotal K 2 1 3 rfl x) := by
  have h : (K.total (down ℕ)).d 3 2 ≫ projTotal K 2 0 2 rfl =
      projTotal K 3 0 3 rfl ≫ (K.d 3 2).f 0 + projTotal K 2 1 3 rfl ≫ (K.X 2).d 1 0 := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    simp only [ComplexShape.π_eq_add] at hpq; rw [Preadditive.comp_add]
    rcases p with _ | _ | _ | p
    · obtain rfl : q = 3 := by omega
      ext a; simp [total_d_ιTotal_colZero K 2,
        projTotal_ιTotal_ne_apply K 2 0 0 2 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 3 0 0 3 3 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 2 1 0 3 3 rfl rfl (by omega)]
    · obtain rfl : q = 2 := by omega
      ext a; simp [total_d_ιTotal_12,
        projTotal_ιTotal_ne_apply K 2 0 0 2 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 3 0 1 2 3 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 2 1 1 2 3 rfl rfl (by omega)]
    · obtain rfl : q = 1 := by omega
      ext a; simp [total_d_ιTotal_succ K 1 0 2 rfl, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega),
        projTotal_ιTotal_ne_apply K 3 0 2 1 3 rfl rfl (by omega)]
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      ext a; simp [total_d_ιTotal_zero K 2, projTotal_ιTotal_self_apply,
        projTotal_ιTotal_ne_apply K 2 1 3 0 3 rfl rfl (by omega)]
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom h x

/-- Canonical projection `M.X 0 ⟶ M.homology 0` in degree `0` of a chain complex of modules. -/
private def chainH0Proj (M : ChainComplex (ModuleCat.{v} R) ℕ) : M.X 0 ⟶ M.homology 0 :=
  M.cycles₀Iso.inv ≫ M.homologyπ 0

private instance instEpiChainH0Proj (M : ChainComplex (ModuleCat.{v} R) ℕ) : Epi (chainH0Proj M) :=
  epi_comp M.cycles₀Iso.inv (M.homologyπ 0)

private lemma chainH0Proj_d_10 (M : ChainComplex (ModuleCat.{v} R) ℕ) (x : M.X 1) :
    chainH0Proj M (M.d 1 0 x) = 0 := by
  have h : M.d 1 0 ≫ chainH0Proj M = 0 := by
    rw [chainH0Proj, ← M.toCycles_i 1 0, Category.assoc,
      HomologicalComplex.iCyclesIso_hom_inv_id_assoc, HomologicalComplex.toCycles_comp_homologyπ]
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans (ConcreteCategory.congr_hom h x)

private lemma chainH0Proj_eq_zero_iff (M : ChainComplex (ModuleCat.{v} R) ℕ) (x : M.X 0) :
    chainH0Proj M x = 0 ↔ ∃ y : M.X 1, M.d 1 0 y = x := by
  rw [chainH0Proj, ModuleCat.comp_apply,
    M.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 0)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hy' := congrArg (M.iCycles 0) hy
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hy'
    have hinv := ConcreteCategory.congr_hom M.cycles₀Iso.inv_hom_id x
    simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hinv
    exact hy'.trans hinv
  · rintro ⟨y, rfl⟩
    refine ⟨y, M.moduleCat_iCycles_injective 0 ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
    have hinv := ConcreteCategory.congr_hom M.cycles₀Iso.inv_hom_id (M.d 1 0 y)
    simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hinv
    exact hinv.symm

private lemma chainH0Proj_naturality_hom {M N : ChainComplex (ModuleCat.{v} R) ℕ} (φ : M ⟶ N) :
    chainH0Proj M ≫ HomologicalComplex.homologyMap φ 0 = φ.f 0 ≫ chainH0Proj N := by
  simp only [chainH0Proj, Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (N.iCycles 0), Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i]
  have hM : M.cycles₀Iso.inv ≫ M.iCycles 0 = 𝟙 (M.X 0) := M.cycles₀Iso.inv_hom_id
  have hN : N.cycles₀Iso.inv ≫ N.iCycles 0 = 𝟙 (N.X 0) := N.cycles₀Iso.inv_hom_id
  rw [← Category.assoc, hM, Category.id_comp, hN, Category.comp_id]

/-- Projection `(K.X p).X 0 ⟶ (rowHomologyComplex K 0).X p` typed syntactically in
`(rowHomologyComplex K 0).X p` to avoid reducible-transparency mismatches. -/
private def rowZeroProj (p : ℕ) : (K.X p).X 0 ⟶ (rowHomologyComplex K 0).X p :=
  chainH0Proj (K.X p) ≫ eqToHom (rowHomologyComplex_X K 0 p).symm

private lemma rowZeroProj_surjective (p : ℕ) : Function.Surjective (rowZeroProj K p) := by
  have : Epi (rowZeroProj K p) := epi_comp _ _
  exact (ModuleCat.epi_iff_surjective _).1 this

private lemma rowZeroProj_d_10 (p : ℕ) (x : (K.X p).X 1) :
    rowZeroProj K p ((K.X p).d 1 0 x) = 0 := by
  rw [rowZeroProj, ModuleCat.comp_apply, chainH0Proj_d_10, map_zero]

private lemma rowZeroProj_eq_zero_iff (p : ℕ) (x : (K.X p).X 0) :
    rowZeroProj K p x = 0 ↔ ∃ y : (K.X p).X 1, (K.X p).d 1 0 y = x := by
  have hinj : Function.Injective (eqToHom (rowHomologyComplex_X K 0 p).symm) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  constructor
  · intro h
    exact (chainH0Proj_eq_zero_iff (K.X p) x).mp
      (hinj (by rw [← ModuleCat.comp_apply, ← rowZeroProj, h, map_zero]))
  · intro h
    rw [rowZeroProj, ModuleCat.comp_apply, (chainH0Proj_eq_zero_iff (K.X p) x).mpr h, map_zero]

private lemma rowZeroProj_naturality (p p' : ℕ) (x : (K.X p).X 0) :
    (rowHomologyComplex K 0).d p p' (rowZeroProj K p x) =
      rowZeroProj K p' (((K.d p p').f 0) x) := by
  have h : rowZeroProj K p ≫ (rowHomologyComplex K 0).d p p' =
      (K.d p p').f 0 ≫ rowZeroProj K p' := by
    simp only [rowZeroProj, rowHomologyComplex_d, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, chainH0Proj_naturality_hom, Category.assoc]
  exact (ConcreteCategory.comp_apply _ _ x).symm.trans
    ((ConcreteCategory.congr_hom h x).trans (ConcreteCategory.comp_apply _ _ x))

private lemma homology_eq_zero_of_isZero {M : ChainComplex (ModuleCat.{v} R) ℕ} {q q' : ℕ}
    (hM : IsZero (M.homology q)) (hq : (down ℕ).next q = q') {z : M.X q} (hz : M.d q q' z = 0) :
    ∃ y : M.X (q + 1), M.d (q + 1) q y = z := by
  have : Subsingleton (M.homology q) := (ModuleCat.isZero_iff_subsingleton).mp hM
  have h0 : M.homologyπ q (M.moduleCatCyclesMk z q' hq hz) = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (M.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ q) _).1 h0
  refine ⟨y, ?_⟩
  have hy' := congrArg (M.iCycles q) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hy'
  exact hy'

/-- Descend a morphism out of `M.cycles n` killing `M.toCycles (n + 1) n` to `M.homology n`. -/
private def descChainHomology {M : ChainComplex (ModuleCat.{v} R) ℕ} {A : ModuleCat.{v} R} (n : ℕ)
    (k : M.cycles n ⟶ A) (hk : M.toCycles (n + 1) n ≫ k = 0) : M.homology n ⟶ A :=
  (CokernelCofork.IsColimit.desc'
    (M.homologyIsCokernel (i := n + 1) (j := n) (ChainComplex.prev ℕ n)) k hk).val

private lemma π_descChainHomology {M : ChainComplex (ModuleCat.{v} R) ℕ} {A : ModuleCat.{v} R}
    (n : ℕ) (k : M.cycles n ⟶ A) (hk : M.toCycles (n + 1) n ≫ k = 0) :
    M.homologyπ n ≫ descChainHomology n k hk = k :=
  (CokernelCofork.IsColimit.desc'
    (M.homologyIsCokernel (i := n + 1) (j := n) (ChainComplex.prev ℕ n)) k hk).property

private lemma total_cycles2_rowZero_d (z : (K.total (down ℕ)).cycles 2) :
    (rowHomologyComplex K 0).d 2 1
      (rowZeroProj K 2 (projTotal K 2 0 2 rfl ((K.total (down ℕ)).iCycles 2 z))) = 0 := by
  rw [rowZeroProj_naturality]
  have h10 := congrArg (projTotal K 1 0 1 rfl) ((K.total (down ℕ)).moduleCat_d_iCycles_apply 2 1 z)
  rw [map_zero, projTotal_total_d_21_10] at h10
  rw [sub_eq_zero.mp h10, rowZeroProj_d_10]

private lemma total_cycles1_rowZero_d (z : (K.total (down ℕ)).cycles 1) :
    (rowHomologyComplex K 0).d 1 0
      (rowZeroProj K 1 (projTotal K 1 0 1 rfl ((K.total (down ℕ)).iCycles 1 z))) = 0 := by
  rw [rowZeroProj_naturality]
  have h00 := congrArg (projTotal K 0 0 0 rfl) ((K.total (down ℕ)).moduleCat_d_iCycles_apply 1 0 z)
  rw [map_zero, projTotal_total_d_10] at h00
  have heq : ((K.d 1 0).f 0) (projTotal K 1 0 1 rfl ((K.total (down ℕ)).iCycles 1 z)) =
      (K.X 0).d 1 0 (-projTotal K 0 1 1 rfl ((K.total (down ℕ)).iCycles 1 z)) := by
    rw [map_neg, eq_neg_of_add_eq_zero_left h00]
  rw [heq, rowZeroProj_d_10]

/-! ### Part 2: Degree-2 vanishing criterion for a first-quadrant double complex -/

/-- **Degree-2 vanishing criterion for a first-quadrant double complex.** If `H_2(K.X 0) = 0`,
`H_1(K.X 1) = 0`, and `E²_{2, 0} = H_2(rowHomologyComplex K 0) = 0`, then
`H_2(K.total (ComplexShape.down ℕ)) = 0`. -/
theorem isZero_total_homology_two
    (h02 : IsZero ((K.X 0).homology 2))
    (h11 : IsZero ((K.X 1).homology 1))
    (h20 : IsZero ((rowHomologyComplex K 0).homology 2)) :
    IsZero ((K.total (down ℕ)).homology 2) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨z, rfl⟩ := (K.total (down ℕ)).moduleCat_homologyπ_surjective 2 c
  rw [(K.total (down ℕ)).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 2)]
  let x : (K.total (down ℕ)).X 2 := (K.total (down ℕ)).iCycles 2 z
  have hdx : (K.total (down ℕ)).d 2 1 x = 0 := (K.total (down ℕ)).moduleCat_d_iCycles_apply 2 1 z
  obtain ⟨u, hu⟩ := homology_eq_zero_of_isZero h20 (ChainComplex.next_nat_succ 1)
    (total_cycles2_rowZero_d K z)
  obtain ⟨a30, rfl⟩ := rowZeroProj_surjective K 3 u
  change (rowHomologyComplex K 0).d 3 2 (rowZeroProj K 3 a30) = _ at hu
  rw [rowZeroProj_naturality] at hu
  obtain ⟨a21, ha21⟩ := (rowZeroProj_eq_zero_iff K 2 _).mp
    (show rowZeroProj K 2 (projTotal K 2 0 2 rfl x - ((K.d 3 2).f 0) a30) = 0 by
      rw [map_sub, hu, sub_self])
  let b₁ : (K.total (down ℕ)).X 3 :=
    K.ιTotal (down ℕ) 3 0 3 rfl a30 + K.ιTotal (down ℕ) 2 1 3 rfl a21
  let x₁ : (K.total (down ℕ)).X 2 := x - (K.total (down ℕ)).d 3 2 b₁
  have hdx₁ : (K.total (down ℕ)).d 2 1 x₁ = 0 := by
    simp [x₁, hdx, HomologicalComplex.d_comp_d_apply]
  have hx₁20 : projTotal K 2 0 2 rfl x₁ = 0 := by
    simp only [x₁, map_sub, projTotal_total_d_32_20, b₁, map_add, projTotal_ιTotal_self_apply,
      projTotal_ιTotal_ne_apply K 3 0 2 1 3 rfl rfl (by omega),
      projTotal_ιTotal_ne_apply K 2 1 3 0 3 rfl rfl (by omega), map_zero, ha21]
    abel
  have hdv11 : (K.X 1).d 1 0 (projTotal K 1 1 2 rfl x₁) = 0 := by
    have h10 := congrArg (projTotal K 1 0 1 rfl) hdx₁
    rw [map_zero, projTotal_total_d_21_10, hx₁20, map_zero, zero_sub, neg_eq_zero] at h10
    exact h10
  obtain ⟨a12, ha12⟩ := homology_eq_zero_of_isZero h11 (ChainComplex.next_nat_succ 0) hdv11
  change (K.X 1).d 2 1 a12 = _ at ha12
  let b₂ : (K.total (down ℕ)).X 3 := K.ιTotal (down ℕ) 1 2 3 rfl (-a12)
  let x₂ : (K.total (down ℕ)).X 2 := x₁ - (K.total (down ℕ)).d 3 2 b₂
  have hdx₂ : (K.total (down ℕ)).d 2 1 x₂ = 0 := by
    simp [x₂, hdx₁, HomologicalComplex.d_comp_d_apply]
  have hdb₂ : (K.total (down ℕ)).d 3 2 b₂ =
      K.ιTotal (down ℕ) 0 2 2 rfl (((K.d 1 0).f 2) (-a12)) +
        K.ιTotal (down ℕ) 1 1 2 rfl (projTotal K 1 1 2 rfl x₁) := by
    simp only [b₂, total_d_ιTotal_12, map_neg, ha12]; abel
  have hx₂20 : projTotal K 2 0 2 rfl x₂ = 0 := by
    rw [show x₂ = x₁ - (K.total (down ℕ)).d 3 2 b₂ from rfl, map_sub, hx₁20, zero_sub, hdb₂,
      map_add, projTotal_ιTotal_ne_apply K 2 0 0 2 2 rfl rfl (by omega),
      projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega), add_zero, neg_zero]
  have hx₂11 : projTotal K 1 1 2 rfl x₂ = 0 := by
    rw [show x₂ = x₁ - (K.total (down ℕ)).d 3 2 b₂ from rfl, map_sub, hdb₂, map_add,
      projTotal_ιTotal_ne_apply K 1 1 0 2 2 rfl rfl (by omega),
      projTotal_ιTotal_self_apply, zero_add, sub_self]
  have hdv02 : (K.X 0).d 2 1 (projTotal K 0 2 2 rfl x₂) = 0 := by
    have h01 := congrArg (projTotal K 0 1 1 rfl) hdx₂
    rw [map_zero, projTotal_total_d_21_01, hx₂11, map_zero, zero_add] at h01
    exact h01
  obtain ⟨a03, ha03⟩ := homology_eq_zero_of_isZero h02 (ChainComplex.next_nat_succ 1) hdv02
  let b₃ : (K.total (down ℕ)).X 3 := K.ιTotal (down ℕ) 0 3 3 rfl a03
  refine ⟨b₁ + b₂ + b₃, (K.total (down ℕ)).moduleCat_iCycles_injective 2 ?_⟩
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  change (K.total (down ℕ)).d 3 2 (b₁ + b₂ + b₃) = x
  have hx₂eq : x₂ = (K.total (down ℕ)).d 3 2 b₃ := by
    rw [total_decomp_deg2 K x₂, hx₂20, hx₂11, map_zero, map_zero, zero_add, zero_add,
      total_d_ιTotal_colZero K 2, ha03]
  rw [map_add, map_add, ← hx₂eq]; simp only [x₂, x₁]; abel

/-! ### Part 3: Universal five-term exact sequence for first-quadrant double complexes -/

/-- Canonical isomorphism
`(rowHomologyComplex K 1).homology 0 ≅ cokernel ((rowHomologyComplex K 1).d 1 0)`. -/
def twoRowE201IsoCokernel :
    (rowHomologyComplex K 1).homology 0 ≅ cokernel ((rowHomologyComplex K 1).d 1 0) :=
  (rowHomologyComplex K 1).isoHomologyι₀ ≪≫
    ((rowHomologyComplex K 1).opcyclesIsCokernel 1 0
      (ChainComplex.prev ℕ 0)).coconePointUniqueUpToIso (colimit.isColimit _)

/-- Canonical projection `H_1(K.X 0) ⟶ E²_{0, 1}`. -/
def twoRowE101ToE201 : (K.X 0).homology 1 ⟶ (rowHomologyComplex K 1).homology 0 :=
  eqToHom (rowHomologyComplex_X K 1 0).symm ≫ chainH0Proj (rowHomologyComplex K 1)

@[reassoc (attr := simp)]
theorem twoRowE101ToE201_comp_twoRowE201IsoCokernel_hom :
    twoRowE101ToE201 K ≫ (twoRowE201IsoCokernel K).hom =
      eqToHom (rowHomologyComplex_X K 1 0).symm ≫ cokernel.π ((rowHomologyComplex K 1).d 1 0) := by
  dsimp only [twoRowE101ToE201, chainH0Proj, twoRowE201IsoCokernel, Iso.trans_hom]
  rw [Category.assoc, Category.assoc]
  congr 1
  have h1 :
      (rowHomologyComplex K 1).cycles₀Iso.inv ≫
          ((rowHomologyComplex K 1).homologyπ 0 ≫ (rowHomologyComplex K 1).isoHomologyι₀.hom) =
        (rowHomologyComplex K 1).pOpcycles 0 := by
    change (rowHomologyComplex K 1).cycles₀Iso.inv ≫
        ((rowHomologyComplex K 1).homologyπ 0 ≫ (rowHomologyComplex K 1).homologyι 0) = _
    rw [HomologicalComplex.homology_π_ι, HomologicalComplex.iCyclesIso_inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ ((rowHomologyComplex K 1).homologyπ 0),
    h1]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((rowHomologyComplex K 1).opcyclesIsCokernel 1 0 (ChainComplex.prev ℕ 0))
    (colimit.isColimit _) WalkingParallelPair.one

/-- The edge map `H_2(Tot K) ⟶ E²_{2, 0}`. -/
def twoRowEdgeH2ToE220 :
    (K.total (down ℕ)).homology 2 ⟶ (rowHomologyComplex K 0).homology 2 :=
  descChainHomology 2
    ((rowHomologyComplex K 0).liftCycles
      ((K.total (down ℕ)).iCycles 2 ≫ projTotal K 2 0 2 rfl ≫ rowZeroProj K 2) 1
      (ChainComplex.next_nat_succ 1) (by ext z; exact total_cycles2_rowZero_d K z) ≫
      (rowHomologyComplex K 0).homologyπ 2)
    (by
      ext y
      simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [(rowHomologyComplex K 0).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 2)]
      refine ⟨rowZeroProj K 3 (projTotal K 3 0 3 rfl y),
        (rowHomologyComplex K 0).moduleCat_iCycles_injective 2 ?_⟩
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
      change (rowHomologyComplex K 0).d 3 2 (rowZeroProj K 3 _) = _
      rw [rowZeroProj_naturality]
      have hlift := ConcreteCategory.congr_hom
        (HomologicalComplex.liftCycles_i (rowHomologyComplex K 0)
          ((K.total (down ℕ)).iCycles 2 ≫ projTotal K 2 0 2 rfl ≫ rowZeroProj K 2) 1
          (ChainComplex.next_nat_succ 1) (by ext z; exact total_cycles2_rowZero_d K z))
        ((K.total (down ℕ)).toCycles 3 2 y)
      simp only [ModuleCat.comp_apply] at hlift
      rw [hlift, HomologicalComplex.moduleCat_iCycles_toCycles_apply, projTotal_total_d_32_20,
        map_add, rowZeroProj_d_10]; abel)

private lemma twoRowEdgeH2ToE220_homologyπ (z : (K.total (down ℕ)).cycles 2) :
    twoRowEdgeH2ToE220 K ((K.total (down ℕ)).homologyπ 2 z) =
      (rowHomologyComplex K 0).homologyπ 2
        ((rowHomologyComplex K 0).moduleCatCyclesMk
          (rowZeroProj K 2 (projTotal K 2 0 2 rfl ((K.total (down ℕ)).iCycles 2 z))) 1
          (ChainComplex.next_nat_succ 1) (total_cycles2_rowZero_d K z)) := by
  have hcomp : ((K.total (down ℕ)).homologyπ 2 ≫ twoRowEdgeH2ToE220 K) z = _ :=
    ConcreteCategory.congr_hom (π_descChainHomology (M := K.total (down ℕ)) 2 _ _) z
  simp only [ModuleCat.comp_apply] at hcomp
  rw [hcomp]; congr 1
  apply (rowHomologyComplex K 0).moduleCat_iCycles_injective 2
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  simpa only [ModuleCat.comp_apply] using ConcreteCategory.congr_hom
    (HomologicalComplex.liftCycles_i (rowHomologyComplex K 0)
      ((K.total (down ℕ)).iCycles 2 ≫ projTotal K 2 0 2 rfl ≫ rowZeroProj K 2) 1
      (ChainComplex.next_nat_succ 1) _) z

private lemma transgression_exists_lift (z : (rowHomologyComplex K 0).cycles 2) :
    ∃ (a : (K.X 2).X 0) (b : (K.X 1).X 1),
      rowZeroProj K 2 a = (rowHomologyComplex K 0).iCycles 2 z ∧
        ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b := by
  obtain ⟨a, ha⟩ := rowZeroProj_surjective K 2 ((rowHomologyComplex K 0).iCycles 2 z)
  have h0 : rowZeroProj K 1 (((K.d 2 1).f 0) a) = 0 := by
    rw [← rowZeroProj_naturality, ha]
    exact (rowHomologyComplex K 0).moduleCat_d_iCycles_apply 2 1 z
  obtain ⟨b, hb⟩ := (rowZeroProj_eq_zero_iff K 1 _).mp h0
  exact ⟨a, b, ha, hb.symm⟩

private lemma d_comp_d_f_apply (i j l q : ℕ) (x : (K.X i).X q) :
    ((K.d j l).f q) (((K.d i j).f q) x) = 0 := by
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.zero_f,
    ModuleCat.hom_zero, LinearMap.zero_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (K.d_comp_d i j l) q) x

private lemma transgression_cycle_cond {a : (K.X 2).X 0} {b : (K.X 1).X 1}
    (hab : ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b) :
    (K.X 0).d 1 0 (((K.d 1 0).f 1) b) = 0 := by
  rw [HomologicalComplex.Hom.comm_apply (K.d 1 0) 1 0 b, ← hab, d_comp_d_f_apply]

private lemma transgression_well_defined
    {a₁ a₂ : (K.X 2).X 0} {b₁ b₂ : (K.X 1).X 1}
    (h1 : ((K.d 2 1).f 0) a₁ = (K.X 1).d 1 0 b₁)
    (h2 : ((K.d 2 1).f 0) a₂ = (K.X 1).d 1 0 b₂)
    (hclass : ∃ u : (K.X 3).X 0, ∃ v : (K.X 2).X 1,
      a₁ - a₂ = ((K.d 3 2).f 0) u + (K.X 2).d 1 0 v) :
    twoRowE101ToE201 K ((K.X 0).homologyπ 1
        ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b₁) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K h1))) =
      twoRowE101ToE201 K ((K.X 0).homologyπ 1
        ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b₂) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K h2))) := by
  rcases hclass with ⟨u, v, huv⟩
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have hsub_cy :
      (K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b₁) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K h1) -
        (K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b₂) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K h2) =
      (K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) (b₁ - b₂)) 0 (ChainComplex.next_nat_succ 0) (by
        rw [map_sub, map_sub, transgression_cycle_cond K h1, transgression_cycle_cond K h2,
          sub_self]) := by
    apply (K.X 0).moduleCat_iCycles_injective 1; simp [map_sub]
  rw [hsub_cy]
  let w : (K.X 1).X 1 := b₁ - b₂ - ((K.d 2 1).f 1) v
  have hdw : (K.X 1).d 1 0 w = 0 := by
    simp only [w, map_sub]
    rw [← h1, ← h2, ← map_sub, huv, map_add, d_comp_d_f_apply, zero_add,
      HomologicalComplex.Hom.comm_apply (K.d 2 1) 1 0 v, sub_self]
  have hdw0 : ((K.d 1 0).f 1) w = ((K.d 1 0).f 1) (b₁ - b₂) := by
    simp only [w, map_sub, d_comp_d_f_apply, sub_zero]
  have hhom :
      (K.X 0).homologyπ 1
          ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) (b₁ - b₂)) 0 (ChainComplex.next_nat_succ 0)
            (by rw [map_sub, map_sub, transgression_cycle_cond K h1, transgression_cycle_cond K h2,
              sub_self])) =
        HomologicalComplex.homologyMap (K.d 1 0) 1
          ((K.X 1).homologyπ 1
            ((K.X 1).moduleCatCyclesMk w 0 (ChainComplex.next_nat_succ 0) hdw)) := by
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1; apply (K.X 0).moduleCat_iCycles_injective 1; simp [hdw0]
  rw [hhom, twoRowE101ToE201, ModuleCat.comp_apply]
  have hm : HomologicalComplex.homologyMap (K.d 1 0) 1 ≫
        eqToHom (rowHomologyComplex_X K 1 0).symm =
      eqToHom (rowHomologyComplex_X K 1 1).symm ≫ (rowHomologyComplex K 1).d 1 0 := by
    simp [rowHomologyComplex_d]
  have hd1 := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom hm ((K.X 1).homologyπ 1
      ((K.X 1).moduleCatCyclesMk w 0 (ChainComplex.next_nat_succ 0) hdw))).trans
      (ConcreteCategory.comp_apply _ _ _))
  rw [hd1]; exact chainH0Proj_d_10 (rowHomologyComplex K 1) _

private def transgressionFun (c : (rowHomologyComplex K 0).homology 2) :
    (rowHomologyComplex K 1).homology 0 :=
  let z := Classical.choose ((rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c)
  let b := Classical.choose (Classical.choose_spec (transgression_exists_lift K z))
  have hab : ((K.d 2 1).f 0) (Classical.choose (transgression_exists_lift K z)) =
      (K.X 1).d 1 0 b :=
    (Classical.choose_spec (Classical.choose_spec (transgression_exists_lift K z))).2
  twoRowE101ToE201 K ((K.X 0).homologyπ 1
    ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b) 0 (ChainComplex.next_nat_succ 0)
      (transgression_cycle_cond K hab)))

private lemma transgressionFun_eq {z : (rowHomologyComplex K 0).cycles 2}
    {a : (K.X 2).X 0} {b : (K.X 1).X 1}
    (ha : rowZeroProj K 2 a = (rowHomologyComplex K 0).iCycles 2 z)
    (hab : ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b) :
    transgressionFun K ((rowHomologyComplex K 0).homologyπ 2 z) =
      twoRowE101ToE201 K ((K.X 0).homologyπ 1
        ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K hab))) := by
  dsimp only [transgressionFun]
  set c := (rowHomologyComplex K 0).homologyπ 2 z
  set z' := Classical.choose ((rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c)
  have hz' : (rowHomologyComplex K 0).homologyπ 2 z' = c :=
    Classical.choose_spec ((rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c)
  set a' := Classical.choose (transgression_exists_lift K z')
  have ha' := (Classical.choose_spec (Classical.choose_spec (transgression_exists_lift K z'))).1
  have hab' := (Classical.choose_spec (Classical.choose_spec (transgression_exists_lift K z'))).2
  refine transgression_well_defined K hab' hab ?_
  obtain ⟨y, hy⟩ := ((rowHomologyComplex K 0).moduleCat_homologyπ_eq_iff
    (ChainComplex.prev ℕ 2) z' z).1 hz'
  obtain ⟨u, rfl⟩ := rowZeroProj_surjective K 3 y
  change (rowHomologyComplex K 0).d 3 2 (rowZeroProj K 3 u) = _ at hy
  rw [rowZeroProj_naturality, ← ha', ← ha, ← map_sub] at hy
  obtain ⟨v, hv⟩ := (rowZeroProj_eq_zero_iff K 2 _).mp
    (show rowZeroProj K 2 (a' - a - ((K.d 3 2).f 0) u) = 0 by rw [map_sub, hy, sub_self])
  exact ⟨u, v, by rw [hv]; abel⟩

private lemma transgressionFun_add (c₁ c₂ : (rowHomologyComplex K 0).homology 2) :
    transgressionFun K (c₁ + c₂) = transgressionFun K c₁ + transgressionFun K c₂ := by
  obtain ⟨z₁, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c₁
  obtain ⟨z₂, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c₂
  obtain ⟨a₁, b₁, ha₁, hab₁⟩ := transgression_exists_lift K z₁
  obtain ⟨a₂, b₂, ha₂, hab₂⟩ := transgression_exists_lift K z₂
  have ha12 : rowZeroProj K 2 (a₁ + a₂) = (rowHomologyComplex K 0).iCycles 2 (z₁ + z₂) := by
    rw [map_add, map_add, ha₁, ha₂]
  have hab12 : ((K.d 2 1).f 0) (a₁ + a₂) = (K.X 1).d 1 0 (b₁ + b₂) := by
    rw [map_add, map_add, hab₁, hab₂]
  rw [← map_add, transgressionFun_eq K ha12 hab12, transgressionFun_eq K ha₁ hab₁,
    transgressionFun_eq K ha₂ hab₂, ← map_add (twoRowE101ToE201 K).hom,
    ← map_add ((K.X 0).homologyπ 1).hom]
  congr 2; apply (K.X 0).moduleCat_iCycles_injective 1; simp [map_add]

private lemma transgressionFun_smul (r : R) (c : (rowHomologyComplex K 0).homology 2) :
    transgressionFun K (r • c) = RingHom.id R r • transgressionFun K c := by
  obtain ⟨z, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c
  obtain ⟨a, b, ha, hab⟩ := transgression_exists_lift K z
  have har : rowZeroProj K 2 (r • a) = (rowHomologyComplex K 0).iCycles 2 (r • z) := by
    rw [map_smul, map_smul, ha]
  have habr : ((K.d 2 1).f 0) (r • a) = (K.X 1).d 1 0 (r • b) := by
    rw [map_smul, map_smul, hab]
  rw [← map_smul, transgressionFun_eq K har habr, transgressionFun_eq K ha hab, RingHom.id_apply,
    ← map_smul (twoRowE101ToE201 K).hom, ← map_smul ((K.X 0).homologyπ 1).hom]
  congr 2; apply (K.X 0).moduleCat_iCycles_injective 1; simp [map_smul]

/-- The transgression differential `d² : E²_{2, 0} ⟶ E²_{0, 1}` of a first-quadrant double complex:
given `[a] ∈ E²_{2, 0}` with `d_h a = d_v b`, it sends `[a]` to `[[d_h b]] ∈ E²_{0, 1}`. -/
def twoRowTransgression :
    (rowHomologyComplex K 0).homology 2 ⟶ (rowHomologyComplex K 1).homology 0 :=
  ModuleCat.ofHom
    { toFun := transgressionFun K
      map_add' := transgressionFun_add K
      map_smul' := transgressionFun_smul K }

private lemma twoRowTransgression_apply {z : (rowHomologyComplex K 0).cycles 2}
    {a : (K.X 2).X 0} {b : (K.X 1).X 1}
    (ha : rowZeroProj K 2 a = (rowHomologyComplex K 0).iCycles 2 z)
    (hab : ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b) :
    twoRowTransgression K ((rowHomologyComplex K 0).homologyπ 2 z) =
      twoRowE101ToE201 K ((K.X 0).homologyπ 1
        ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b) 0 (ChainComplex.next_nat_succ 0)
          (transgression_cycle_cond K hab))) :=
  transgressionFun_eq K ha hab

/-- The canonical chain-complex inclusion of column `0` into `K.total (down ℕ)`. -/
def columnZeroι : K.X 0 ⟶ K.total (down ℕ) where
  f q := K.ιTotal (down ℕ) 0 q q (zero_add q)
  comm' := by
    rintro _ q rfl
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, d₁_eq_zero _ _ _ _ _ (by simp), zero_add,
      d₂_eq K _ 0 (ComplexShape.down_mk _ _ rfl) q (zero_add q)]; simp

@[simp]
theorem columnZeroι_f (q : ℕ) : (columnZeroι K).f q = K.ιTotal (down ℕ) 0 q q (zero_add q) :=
  (rfl)

private lemma columnZeroι_homologyMap_comp_d_zero :
    (rowHomologyComplex K 1).d 1 0 ≫ eqToHom (rowHomologyComplex_X K 1 0) ≫
        HomologicalComplex.homologyMap (columnZeroι K) 1 = 0 := by
  rw [rowHomologyComplex_d]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  suffices h : HomologicalComplex.homologyMap (K.d 1 0) 1 ≫
      HomologicalComplex.homologyMap (columnZeroι K) 1 = 0 by
    rw [h, comp_zero]
  ext c
  obtain ⟨z, rfl⟩ := (K.X 1).moduleCat_homologyπ_surjective 1 c
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    (K.total (down ℕ)).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)]
  refine ⟨K.ιTotal (down ℕ) 1 1 2 rfl ((K.X 1).iCycles 1 z),
    (K.total (down ℕ)).moduleCat_iCycles_injective 1 ?_⟩
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  change (K.total (down ℕ)).d 2 1 _ = _
  rw [total_d_ιTotal_11, (K.X 1).moduleCat_d_iCycles_apply 1 0 z, map_zero, sub_zero]
  simp [columnZeroι_f]

/-- The edge map `E²_{0, 1} ⟶ H_1(Tot K)` induced by the column-0 inclusion `K.X 0 ⟶ Tot K`. -/
def twoRowEdgeE201ToH1 :
    (rowHomologyComplex K 1).homology 0 ⟶ (K.total (down ℕ)).homology 1 :=
  descChainHomology 0
    ((rowHomologyComplex K 1).iCycles 0 ≫ eqToHom (rowHomologyComplex_X K 1 0) ≫
      HomologicalComplex.homologyMap (columnZeroι K) 1)
    (by
      rw [← Category.assoc, (rowHomologyComplex K 1).toCycles_i 1 0]
      exact columnZeroι_homologyMap_comp_d_zero K)

/-- **Generator compatibility**: composing `H_1(K.X 0) ⟶ E²_{0, 1}` with `twoRowEdgeE201ToH1`
recovers the homology map of the column-0 inclusion `K.X 0 ⟶ Tot K`. -/
@[reassoc (attr := simp)]
theorem twoRow_columnZero_comp_edgeE201ToH1 :
    twoRowE101ToE201 K ≫ twoRowEdgeE201ToH1 K =
      HomologicalComplex.homologyMap (columnZeroι K) 1 := by
  rw [twoRowE101ToE201, chainH0Proj, twoRowEdgeE201ToH1, Category.assoc, Category.assoc,
    π_descChainHomology, HomologicalComplex.iCyclesIso_inv_hom_id_assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- The edge map `H_1(Tot K) ⟶ E²_{1, 0}`. -/
def twoRowEdgeH1ToE210 :
    (K.total (down ℕ)).homology 1 ⟶ (rowHomologyComplex K 0).homology 1 :=
  descChainHomology 1
    ((rowHomologyComplex K 0).liftCycles
      ((K.total (down ℕ)).iCycles 1 ≫ projTotal K 1 0 1 rfl ≫ rowZeroProj K 1) 0
      (ChainComplex.next_nat_succ 0) (by ext z; exact total_cycles1_rowZero_d K z) ≫
      (rowHomologyComplex K 0).homologyπ 1)
    (by
      ext y
      simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [(rowHomologyComplex K 0).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)]
      refine ⟨rowZeroProj K 2 (projTotal K 2 0 2 rfl y),
        (rowHomologyComplex K 0).moduleCat_iCycles_injective 1 ?_⟩
      rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
      change (rowHomologyComplex K 0).d 2 1 (rowZeroProj K 2 _) = _
      rw [rowZeroProj_naturality]
      have hlift := ConcreteCategory.congr_hom
        (HomologicalComplex.liftCycles_i (rowHomologyComplex K 0)
          ((K.total (down ℕ)).iCycles 1 ≫ projTotal K 1 0 1 rfl ≫ rowZeroProj K 1) 0
          (ChainComplex.next_nat_succ 0) (by ext z; exact total_cycles1_rowZero_d K z))
        ((K.total (down ℕ)).toCycles 2 1 y)
      simp only [ModuleCat.comp_apply] at hlift
      rw [hlift, HomologicalComplex.moduleCat_iCycles_toCycles_apply, projTotal_total_d_21_10,
        map_sub, rowZeroProj_d_10, sub_zero])

private lemma twoRowEdgeH1ToE210_homologyπ (z : (K.total (down ℕ)).cycles 1) :
    twoRowEdgeH1ToE210 K ((K.total (down ℕ)).homologyπ 1 z) =
      (rowHomologyComplex K 0).homologyπ 1
        ((rowHomologyComplex K 0).moduleCatCyclesMk
          (rowZeroProj K 1 (projTotal K 1 0 1 rfl ((K.total (down ℕ)).iCycles 1 z))) 0
          (ChainComplex.next_nat_succ 0) (total_cycles1_rowZero_d K z)) := by
  have hcomp : ((K.total (down ℕ)).homologyπ 1 ≫ twoRowEdgeH1ToE210 K) z = _ :=
    ConcreteCategory.congr_hom (π_descChainHomology (M := K.total (down ℕ)) 1 _ _) z
  simp only [ModuleCat.comp_apply] at hcomp
  rw [hcomp]; congr 1
  apply (rowHomologyComplex K 0).moduleCat_iCycles_injective 1
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  simpa only [ModuleCat.comp_apply] using ConcreteCategory.congr_hom
    (HomologicalComplex.liftCycles_i (rowHomologyComplex K 0)
      ((K.total (down ℕ)).iCycles 1 ≫ projTotal K 1 0 1 rfl ≫ rowZeroProj K 1) 0
      (ChainComplex.next_nat_succ 0) _) z

/-- Composition `H_2(Tot K) ⟶ E²_{2, 0} ⟶ E²_{0, 1}` is zero. -/
@[reassoc (attr := simp)]
theorem twoRowEdgeH2ToE220_comp_transgression :
    twoRowEdgeH2ToE220 K ≫ twoRowTransgression K = 0 := by
  ext c
  obtain ⟨z, rfl⟩ := (K.total (down ℕ)).moduleCat_homologyπ_surjective 2 c
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [twoRowEdgeH2ToE220_homologyπ]
  let x := (K.total (down ℕ)).iCycles 2 z
  have hdx : (K.total (down ℕ)).d 2 1 x = 0 := (K.total (down ℕ)).moduleCat_d_iCycles_apply 2 1 z
  have h10 := congrArg (projTotal K 1 0 1 rfl) hdx
  rw [map_zero, projTotal_total_d_21_10] at h10
  have hab : ((K.d 2 1).f 0) (projTotal K 2 0 2 rfl x) =
      (K.X 1).d 1 0 (projTotal K 1 1 2 rfl x) := sub_eq_zero.mp h10
  rw [twoRowTransgression_apply K (a := projTotal K 2 0 2 rfl x) (b := projTotal K 1 1 2 rfl x)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk]) hab]
  have h01 := congrArg (projTotal K 0 1 1 rfl) hdx
  rw [map_zero, projTotal_total_d_21_01] at h01
  have hcy0 : (K.X 0).homologyπ 1
      ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) (projTotal K 1 1 2 rfl x)) 0
        (ChainComplex.next_nat_succ 0) (transgression_cycle_cond K hab)) = 0 := by
    rw [(K.X 0).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)]
    refine ⟨-projTotal K 0 2 2 rfl x, (K.X 0).moduleCat_iCycles_injective 1 ?_⟩
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, map_neg]
    exact (eq_neg_of_add_eq_zero_left h01).symm
  rw [hcy0, map_zero]

/-- Composition `E²_{2, 0} ⟶ E²_{0, 1} ⟶ H_1(Tot K)` is zero. -/
@[reassoc (attr := simp)]
theorem twoRowTransgression_comp_edgeE201ToH1 :
    twoRowTransgression K ≫ twoRowEdgeE201ToH1 K = 0 := by
  ext c
  obtain ⟨z, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c
  obtain ⟨a, b, ha, hab⟩ := transgression_exists_lift K z
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [twoRowTransgression_apply K ha hab, ← ModuleCat.comp_apply,
    twoRow_columnZero_comp_edgeE201ToH1, HomologicalComplex.moduleCat_homologyMap_homologyπ,
    (K.total (down ℕ)).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)]
  refine ⟨K.ιTotal (down ℕ) 2 0 2 rfl a + K.ιTotal (down ℕ) 1 1 2 rfl b,
    (K.total (down ℕ)).moduleCat_iCycles_injective 1 ?_⟩
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  change (K.total (down ℕ)).d 2 1 _ = _
  rw [map_add, total_d_ιTotal_zero K 1, total_d_ιTotal_11, hab,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, columnZeroι_f]
  abel

/-- Composition `E²_{0, 1} ⟶ H_1(Tot K) ⟶ E²_{1, 0}` is zero. -/
@[reassoc (attr := simp)]
theorem twoRowEdgeE201ToH1_comp_edgeH1ToE210 :
    twoRowEdgeE201ToH1 K ≫ twoRowEdgeH1ToE210 K = 0 := by
  have : Epi (twoRowE101ToE201 K) := epi_comp _ _
  rw [← cancel_epi (twoRowE101ToE201 K), comp_zero, twoRow_columnZero_comp_edgeE201ToH1_assoc]
  ext c
  obtain ⟨z, rfl⟩ := (K.X 0).moduleCat_homologyπ_surjective 1 c
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, twoRowEdgeH1ToE210_homologyπ]
  have h0 : projTotal K 1 0 1 rfl
      ((K.total (down ℕ)).iCycles 1 (HomologicalComplex.cyclesMap (columnZeroι K) 1 z)) = 0 := by
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, columnZeroι_f,
      projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega)]
  have hcy0 : (rowHomologyComplex K 0).moduleCatCyclesMk
      (rowZeroProj K 1 (projTotal K 1 0 1 rfl
        ((K.total (down ℕ)).iCycles 1 (HomologicalComplex.cyclesMap (columnZeroι K) 1 z))))
      0 (ChainComplex.next_nat_succ 0) (by rw [h0, map_zero, map_zero]) = 0 := by
    apply (rowHomologyComplex K 0).moduleCat_iCycles_injective 1
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, h0, map_zero, map_zero]
  rw [hcy0, map_zero]

/-- **Exactness at `E²_{2, 0}`**: `H_2(Tot K) ⟶ E²_{2, 0} ⟶ E²_{0, 1}` is exact. -/
theorem twoRow_exact_E220 :
    (ShortComplex.mk (twoRowEdgeH2ToE220 K) (twoRowTransgression K)
      (twoRowEdgeH2ToE220_comp_transgression K)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro c hc
  obtain ⟨z, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 2 c
  obtain ⟨a, b, ha, hab⟩ := transgression_exists_lift K z
  change twoRowTransgression K ((rowHomologyComplex K 0).homologyπ 2 z) = 0 at hc
  rw [twoRowTransgression_apply K ha hab, twoRowE101ToE201, ModuleCat.comp_apply] at hc
  obtain ⟨u, hu⟩ := (chainH0Proj_eq_zero_iff (rowHomologyComplex K 1) _).mp hc
  let u' : (K.X 1).homology 1 := eqToHom (rowHomologyComplex_X K 1 1) u
  obtain ⟨w, hw⟩ := (K.X 1).moduleCat_homologyπ_surjective 1 u'
  have hu1 :
      HomologicalComplex.homologyMap (K.d 1 0) 1 ((K.X 1).homologyπ 1 w) =
        (K.X 0).homologyπ 1 ((K.X 0).moduleCatCyclesMk (((K.d 1 0).f 1) b) 0
          (ChainComplex.next_nat_succ 0) (transgression_cycle_cond K hab)) := by
    have hinj : Function.Injective (eqToHom (rowHomologyComplex_X K 1 0).symm) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [hw]
    have hcomp :
        (rowHomologyComplex K 1).d 1 0 u =
          eqToHom (rowHomologyComplex_X K 1 0).symm
            (HomologicalComplex.homologyMap (K.d 1 0) 1 u') := by
      rw [rowHomologyComplex_d]; simp only [u', ModuleCat.comp_apply]
    exact hcomp.symm.trans hu
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hu1
  obtain ⟨e, he⟩ := ((K.X 0).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ 1) _ _).1 hu1
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at he
  change (K.X 0).d 2 1 e = _ at he
  let b' : (K.X 1).X 1 := b - (K.X 1).iCycles 1 w
  have hab' : ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b' := by
    simp [b', hab, (K.X 1).moduleCat_d_iCycles_apply 1 0 w]
  have hdb' : ((K.d 1 0).f 1) b' = -((K.X 0).d 2 1 e) := by
    simp only [b', map_sub, he]; abel
  let x : (K.total (down ℕ)).X 2 :=
    K.ιTotal (down ℕ) 2 0 2 rfl a + K.ιTotal (down ℕ) 1 1 2 rfl b' +
      K.ιTotal (down ℕ) 0 2 2 rfl e
  have hdx : (K.total (down ℕ)).d 2 1 x = 0 := by
    simp only [x, map_add, total_d_ιTotal_zero K 1, total_d_ιTotal_11, total_d_ιTotal_colZero K 1,
      hab', hdb', map_neg]
    abel
  refine ⟨(K.total (down ℕ)).homologyπ 2
    ((K.total (down ℕ)).moduleCatCyclesMk x 1 (ChainComplex.next_nat_succ 1) hdx), ?_⟩
  change twoRowEdgeH2ToE220 K _ = _
  rw [twoRowEdgeH2ToE220_homologyπ]
  congr 1; apply (rowHomologyComplex K 0).moduleCat_iCycles_injective 2
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, x, map_add,
    projTotal_ιTotal_self_apply, projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega),
    projTotal_ιTotal_ne_apply K 2 0 0 2 2 rfl rfl (by omega), add_zero, ha]

/-- **Exactness at `E²_{0, 1}`**: `E²_{2, 0} ⟶ E²_{0, 1} ⟶ H_1(Tot K)` is exact. -/
theorem twoRow_exact_E201 :
    (ShortComplex.mk (twoRowTransgression K) (twoRowEdgeE201ToH1 K)
      (twoRowTransgression_comp_edgeE201ToH1 K)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro c hc
  have hsurj : Function.Surjective (twoRowE101ToE201 K) := by
    have : Epi (twoRowE101ToE201 K) := epi_comp _ _
    exact (ModuleCat.epi_iff_surjective _).1 this
  obtain ⟨u, rfl⟩ := hsurj c
  obtain ⟨w, rfl⟩ := (K.X 0).moduleCat_homologyπ_surjective 1 u
  change twoRowEdgeE201ToH1 K (twoRowE101ToE201 K ((K.X 0).homologyπ 1 w)) = 0 at hc
  rw [← ModuleCat.comp_apply, twoRow_columnZero_comp_edgeE201ToH1,
    HomologicalComplex.moduleCat_homologyMap_homologyπ,
    (K.total (down ℕ)).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)] at hc
  obtain ⟨y, hy⟩ := hc
  have hy' := congrArg ((K.total (down ℕ)).iCycles 1) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, columnZeroι_f] at hy'
  let a : (K.X 2).X 0 := projTotal K 2 0 2 rfl y
  let b : (K.X 1).X 1 := projTotal K 1 1 2 rfl y
  let e : (K.X 0).X 2 := projTotal K 0 2 2 rfl y
  have hab : ((K.d 2 1).f 0) a = (K.X 1).d 1 0 b := by
    have h := congrArg (projTotal K 1 0 1 rfl) hy'
    change projTotal K 1 0 1 rfl ((K.total (down ℕ)).d 2 1 y) =
      projTotal K 1 0 1 rfl (K.ιTotal (down ℕ) 0 1 1 rfl ((K.X 0).iCycles 1 w)) at h
    rw [projTotal_total_d_21_10, projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega)] at h
    exact sub_eq_zero.mp h
  have h01 : ((K.d 1 0).f 1) b + (K.X 0).d 2 1 e = (K.X 0).iCycles 1 w := by
    have h := congrArg (projTotal K 0 1 1 rfl) hy'
    change projTotal K 0 1 1 rfl ((K.total (down ℕ)).d 2 1 y) =
      projTotal K 0 1 1 rfl (K.ιTotal (down ℕ) 0 1 1 rfl ((K.X 0).iCycles 1 w)) at h
    rw [projTotal_total_d_21_01, projTotal_ιTotal_self_apply] at h; exact h
  have hda : (rowHomologyComplex K 0).d 2 1 (rowZeroProj K 2 a) = 0 := by
    rw [rowZeroProj_naturality, hab, rowZeroProj_d_10]
  let z20 : (rowHomologyComplex K 0).cycles 2 :=
    (rowHomologyComplex K 0).moduleCatCyclesMk (rowZeroProj K 2 a) 1
      (ChainComplex.next_nat_succ 1) hda
  refine ⟨(rowHomologyComplex K 0).homologyπ 2 z20, ?_⟩
  change twoRowTransgression K _ = _
  rw [twoRowTransgression_apply K (a := a) (b := b) (by simp [z20]) hab]
  congr 1
  exact (K.X 0).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (-e) (by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, map_neg, ← h01]; abel)

/-- **Exactness at `H_1(Tot K)`**: `E²_{0, 1} ⟶ H_1(Tot K) ⟶ E²_{1, 0}` is exact. -/
theorem twoRow_exact_H1 :
    (ShortComplex.mk (twoRowEdgeE201ToH1 K) (twoRowEdgeH1ToE210 K)
      (twoRowEdgeE201ToH1_comp_edgeH1ToE210 K)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro c hc
  obtain ⟨z, rfl⟩ := (K.total (down ℕ)).moduleCat_homologyπ_surjective 1 c
  change twoRowEdgeH1ToE210 K ((K.total (down ℕ)).homologyπ 1 z) = 0 at hc
  rw [twoRowEdgeH1ToE210_homologyπ,
    (rowHomologyComplex K 0).moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ 1)] at hc
  obtain ⟨u, hu⟩ := hc
  obtain ⟨a, rfl⟩ := rowZeroProj_surjective K 2 u
  have hu' := congrArg ((rowHomologyComplex K 0).iCycles 1) hu
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hu'
  change (rowHomologyComplex K 0).d 2 1 (rowZeroProj K 2 a) = _ at hu'
  rw [rowZeroProj_naturality] at hu'
  obtain ⟨b, hb⟩ := (rowZeroProj_eq_zero_iff K 1 _).mp
    (show rowZeroProj K 1 (projTotal K 1 0 1 rfl ((K.total (down ℕ)).iCycles 1 z) -
      ((K.d 2 1).f 0) a) = 0 by rw [map_sub, hu', sub_self])
  let y : (K.total (down ℕ)).X 2 :=
    K.ιTotal (down ℕ) 2 0 2 rfl a + K.ιTotal (down ℕ) 1 1 2 rfl (-b)
  let x' : (K.total (down ℕ)).X 1 := (K.total (down ℕ)).iCycles 1 z - (K.total (down ℕ)).d 2 1 y
  have hdx' : (K.total (down ℕ)).d 1 0 x' = 0 := by
    simp [x', (K.total (down ℕ)).moduleCat_d_iCycles_apply 1 0 z, HomologicalComplex.d_comp_d_apply]
  have hx'10 : projTotal K 1 0 1 rfl x' = 0 := by
    simp only [x', map_sub, projTotal_total_d_21_10, y, map_add, projTotal_ιTotal_self_apply,
      projTotal_ιTotal_ne_apply K 2 0 1 1 2 rfl rfl (by omega),
      projTotal_ιTotal_ne_apply K 1 1 2 0 2 rfl rfl (by omega), map_zero, map_neg, hb]
    abel
  let w01 : (K.X 0).X 1 := projTotal K 0 1 1 rfl x'
  have hdw01 : (K.X 0).d 1 0 w01 = 0 := by
    have h00 := congrArg (projTotal K 0 0 0 rfl) hdx'
    rw [map_zero, projTotal_total_d_10, hx'10, map_zero, zero_add] at h00; exact h00
  let w : (K.X 0).cycles 1 :=
    (K.X 0).moduleCatCyclesMk w01 0 (ChainComplex.next_nat_succ 0) hdw01
  refine ⟨twoRowE101ToE201 K ((K.X 0).homologyπ 1 w), ?_⟩
  change twoRowEdgeE201ToH1 K (twoRowE101ToE201 K _) = _
  rw [← ModuleCat.comp_apply, twoRow_columnZero_comp_edgeE201ToH1,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  exact (K.total (down ℕ)).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (-y) (by
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, columnZeroι_f,
      HomologicalComplex.iCycles_moduleCatCyclesMk, map_neg]
    have hx'eq : x' = K.ιTotal (down ℕ) 0 1 1 rfl w01 := by
      rw [total_decomp_deg1 K x', hx'10, map_zero, zero_add]
    rw [← hx'eq]; simp only [x']; abel)

/-- **Surjectivity of `H_1(Tot K) ⟶ E²_{1, 0}`** (in `ModuleCat R`). -/
theorem twoRow_surjective_edgeH1ToE210 : Function.Surjective (twoRowEdgeH1ToE210 K) := by
  intro c
  obtain ⟨z, rfl⟩ := (rowHomologyComplex K 0).moduleCat_homologyπ_surjective 1 c
  obtain ⟨a, ha⟩ := rowZeroProj_surjective K 1 ((rowHomologyComplex K 0).iCycles 1 z)
  have h0 : rowZeroProj K 0 (((K.d 1 0).f 0) a) = 0 := by
    rw [← rowZeroProj_naturality, ha]
    exact (rowHomologyComplex K 0).moduleCat_d_iCycles_apply 1 0 z
  obtain ⟨b, hb⟩ := (rowZeroProj_eq_zero_iff K 0 _).mp h0
  let x : (K.total (down ℕ)).X 1 :=
    K.ιTotal (down ℕ) 1 0 1 rfl a + K.ιTotal (down ℕ) 0 1 1 rfl (-b)
  have hdx : (K.total (down ℕ)).d 1 0 x = 0 := by
    simp only [x, map_add, total_d_ιTotal_zero K 0, total_d_ιTotal_colZero K 0, map_neg, hb]
    abel
  refine ⟨(K.total (down ℕ)).homologyπ 1
    ((K.total (down ℕ)).moduleCatCyclesMk x 0 (ChainComplex.next_nat_succ 0) hdx), ?_⟩
  rw [twoRowEdgeH1ToE210_homologyπ]
  congr 1; apply (rowHomologyComplex K 0).moduleCat_iCycles_injective 1
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, x, map_add,
    projTotal_ιTotal_self_apply, projTotal_ιTotal_ne_apply K 1 0 0 1 1 rfl rfl (by omega),
    add_zero, ha]

/-- Categorical epimorphism form of `twoRow_surjective_edgeH1ToE210`. -/
instance instEpiTwoRowEdgeH1ToE210 : Epi (twoRowEdgeH1ToE210 K) :=
  (ModuleCat.epi_iff_surjective _).mpr (twoRow_surjective_edgeH1ToE210 K)

/-- Linear-algebraic exactness at `E²_{2, 0}`. -/
theorem twoRow_range_edgeH2ToE220_eq_ker_transgression :
    LinearMap.range (twoRowEdgeH2ToE220 K).hom = LinearMap.ker (twoRowTransgression K).hom :=
  (twoRow_exact_E220 K).moduleCat_range_eq_ker

/-- Linear-algebraic exactness at `E²_{0, 1}`. -/
theorem twoRow_range_transgression_eq_ker_edgeE201ToH1 :
    LinearMap.range (twoRowTransgression K).hom = LinearMap.ker (twoRowEdgeE201ToH1 K).hom :=
  (twoRow_exact_E201 K).moduleCat_range_eq_ker

/-- Linear-algebraic exactness at `H_1(Tot K)`. -/
theorem twoRow_range_edgeE201ToH1_eq_ker_edgeH1ToE210 :
    LinearMap.range (twoRowEdgeE201ToH1 K).hom = LinearMap.ker (twoRowEdgeH1ToE210 K).hom :=
  (twoRow_exact_H1 K).moduleCat_range_eq_ker

end TotalCoords

end HomologicalComplex₂
