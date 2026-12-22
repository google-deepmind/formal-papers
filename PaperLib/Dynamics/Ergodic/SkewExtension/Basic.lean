module

public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Skew-Product Extensions and Product Measure-Algebra Embeddings

This module develops foundational structures for skew-product extensions of measure-algebra
automorphisms over a finite or standard probability space `(Ω, μ)`:
1. **Product measure-algebra embeddings**: `MeasureAlgebra.fstProd μ` and
   `MeasureAlgebra.sndProd μ` from `MeasureAlgebra μ` into `MeasureAlgebra (μ.prod μ)`, with
   Boolean, measure, metric, injectivity, and rectangle-intersection API.
2. **Skew-product extensions and vertical automorphisms**: the closed Polish subspace
   `MeasureAlgebraAut.skewExtensions S` (`Ext(S)`) and the vertical subgroup
   `MeasureAlgebraAut.verticalAutomorphisms μ` (`skewExtensions 1`).
3. **Direct products and skew-product constructor**: Borel structure on `MeasureAlgebraAut μ`,
   `MeasureAlgebraAut.prodHom`, `MeasureAlgebraAut.skewProdAut S τ hτ`, algebraic laws,
   almost-everywhere cocycle uniqueness (`MeasureAlgebraAut.ae_eq_of_skewProdAut_eq`), and the
   fiber-distance integral formula (`MeasureAlgebraAut.integral_dist_skewProdAut_sndProd`).

## Main declarations

- `MeasureTheory.MeasureAlgebra`: `fstProd`, `sndProd`, `fstProd_def`, `sndProd_def`, `fstProd_mk`,
  `sndProd_mk`, `measure_fstProd`, `measure_sndProd`, `fstProd_bot`, `fstProd_top`, `fstProd_sup`,
  `fstProd_inf`, `fstProd_compl`, `fstProd_symmDiff`, `sndProd_bot`, `sndProd_top`, `sndProd_sup`,
  `sndProd_inf`, `sndProd_compl`, `sndProd_symmDiff`, `dist_fstProd`, `dist_sndProd`,
  `fstProd_injective`, `sndProd_injective`, `fstProd_inf_sndProd`.
- `MeasureTheory.MeasureAlgebraAut`: `skewExtensions`, `skewExtensions_def`,
  `mem_skewExtensions_iff`, `isClosed_skewExtensions`, `instPolishSpaceSkewExtensions`,
  `instBaireSpaceSkewExtensions`, `verticalAutomorphisms`,
  `coe_verticalAutomorphisms_eq_skewExtensions_one`, `mem_verticalAutomorphisms_iff`,
  `conj_mem_skewExtensions`, `conj_mem_skewExtensions'`, `instMeasurableSpace`, `instBorelSpace`,
  `eq_on_prod_of_fstProd_sndProd`, `prodHom`, `prodHom_fstProd`, `prodHom_sndProd`,
  `prodHom_mem_skewExtensions`, `prodHom_one_one`, `prodHom_mul`, `prodHom_inv`, `skewProdAut`,
  `skewProdAut_fstProd`, `skewProdAut_mem_skewExtensions`, `measure_skewProdAut_sndProd_inf`,
  `eq_of_forall_inf_measure_eq`, `skewProdAut_congr_ae`, `skewProdAut_const`,
  `skewProdAut_one_eq_prodHom`, `inv_realization_alg`, `skewProdAut_mul_of_realization`,
  `skewProdAut_inv_of_realization`, `skewProdAut_conj_of_realization`,
  `ae_eq_of_skewProdAut_eq`, `integral_dist_skewProdAut_sndProd`.

## References

* D. K. Kozyreva, V. V. Ryzhikov, *Generic extensions are recurrent for aperiodic probability
  automorphisms*, arXiv:2510.16006 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

/-! ### 1. Product Measure-Algebra Embeddings -/

namespace MeasureAlgebra

section ProdEmbeddings

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma prod_symmDiff_univ {A B : Set Ω} :
    (A ×ˢ (univ : Set Ω)) ∆ (B ×ˢ univ) = (A ∆ B) ×ˢ univ := by ext ⟨x, y⟩; simp [mem_symmDiff]

omit [MeasurableSpace Ω] in
private lemma univ_prod_symmDiff {A B : Set Ω} :
    ((univ : Set Ω) ×ˢ A) ∆ (univ ×ˢ B) = univ ×ˢ (A ∆ B) := by ext ⟨x, y⟩; simp [mem_symmDiff]

/-- Left product embedding `MeasureAlgebra μ →o MeasureAlgebra (μ.prod μ)` sending `[A]` to
`[A ×ˢ Set.univ]`. -/
@[expose] noncomputable def fstProd (μ : Measure Ω) [IsFiniteMeasure μ] :
    MeasureAlgebra μ →o MeasureAlgebra (μ.prod μ) where
  toFun := Quotient.map (fun A ↦ ⟨A.val ×ˢ univ, A.property.prod MeasurableSet.univ⟩) fun A B h ↦ by
    change (μ.prod μ) ((A.val ×ˢ univ) ∆ (B.val ×ˢ univ)) = 0
    rw [prod_symmDiff_univ, Measure.prod_prod, MeasureAlgebra.setoid_rel_iff.mp h, zero_mul]
  monotone' {q₁ q₂} h := by
    induction q₁ using Quotient.ind with | _ A =>
    induction q₂ using Quotient.ind with | _ B =>
    change (μ.prod μ) ((A.val ×ˢ univ) \ (B.val ×ˢ univ)) = 0
    have hAB : μ (A.val \ B.val) = 0 := h
    rw [show (A.val ×ˢ (univ : Set Ω)) \ (B.val ×ˢ univ) =
        (A.val \ B.val) ×ˢ univ by ext ⟨x, y⟩; simp,
      Measure.prod_prod, hAB, zero_mul]

/-- Right product embedding `MeasureAlgebra μ →o MeasureAlgebra (μ.prod μ)` sending `[B]` to
`[Set.univ ×ˢ B]`. -/
@[expose] noncomputable def sndProd (μ : Measure Ω) [IsFiniteMeasure μ] :
    MeasureAlgebra μ →o MeasureAlgebra (μ.prod μ) where
  toFun := Quotient.map
      (fun B ↦ ⟨univ ×ˢ B.val, (MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod B.property⟩)
      fun A B h ↦ by
    change (μ.prod μ) ((univ ×ˢ A.val) ∆ (univ ×ˢ B.val)) = 0
    rw [univ_prod_symmDiff, Measure.prod_prod, MeasureAlgebra.setoid_rel_iff.mp h, mul_zero]
  monotone' {q₁ q₂} h := by
    induction q₁ using Quotient.ind with | _ A =>
    induction q₂ using Quotient.ind with | _ B =>
    change (μ.prod μ) ((univ ×ˢ A.val) \ (univ ×ˢ B.val)) = 0
    have hAB : μ (A.val \ B.val) = 0 := h
    rw [show ((univ : Set Ω) ×ˢ A.val) \ (univ ×ˢ B.val) =
        univ ×ˢ (A.val \ B.val) by ext ⟨x, y⟩; simp,
      Measure.prod_prod, hAB, mul_zero]

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.fstProd` on measurable sets. -/
theorem fstProd_def (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) (hA : MeasurableSet A) :
    fstProd μ (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk (μ.prod μ) (A ×ˢ univ) (hA.prod MeasurableSet.univ) := rfl

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.sndProd` on measurable sets. -/
theorem sndProd_def (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B) :
    sndProd μ (MeasureAlgebra.mk μ B hB) =
      MeasureAlgebra.mk (μ.prod μ) (univ ×ˢ B)
        ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB) := rfl

@[simp, grind =] theorem fstProd_mk (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω)
    (hA : MeasurableSet A) : fstProd μ (MeasureAlgebra.mk μ A hA) =
    MeasureAlgebra.mk (μ.prod μ) (A ×ˢ univ) (hA.prod MeasurableSet.univ) := rfl

@[simp, grind =] theorem sndProd_mk (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω)
    (hB : MeasurableSet B) : sndProd μ (MeasureAlgebra.mk μ B hB) =
    MeasureAlgebra.mk (μ.prod μ) (univ ×ˢ B)
      ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB) := rfl

@[simp, grind =] theorem measure_fstProd {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : (fstProd μ a).measure = a.measure * μ univ := by
  induction a using MeasureAlgebra.ind; rw [fstProd_mk, measure_mk, measure_mk, Measure.prod_prod]

@[simp, grind =] theorem measure_sndProd {μ : Measure Ω} [IsFiniteMeasure μ]
    (b : MeasureAlgebra μ) : (sndProd μ b).measure = μ univ * b.measure := by
  induction b using MeasureAlgebra.ind; rw [sndProd_mk, measure_mk, measure_mk, Measure.prod_prod]

@[simp, grind =] theorem fstProd_bot (μ : Measure Ω) [IsFiniteMeasure μ] : fstProd μ ⊥ = ⊥ := by
  rw [← mk_empty μ, fstProd_mk, ← mk_empty (μ.prod μ)]; congr 1; exact Set.empty_prod

@[simp, grind =] theorem fstProd_top (μ : Measure Ω) [IsFiniteMeasure μ] : fstProd μ ⊤ = ⊤ := by
  rw [← mk_univ μ, fstProd_mk, ← mk_univ (μ.prod μ)]; congr 1; exact univ_prod_univ

@[simp, grind =] theorem fstProd_sup {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : fstProd μ (a ⊔ b) = fstProd μ a ⊔ fstProd μ b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [← mk_union, fstProd_mk, fstProd_mk, fstProd_mk, ← mk_union]
  congr 1; exact Set.union_prod

@[simp, grind =] theorem fstProd_inf {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : fstProd μ (a ⊓ b) = fstProd μ a ⊓ fstProd μ b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← mk_inter, fstProd_mk, fstProd_mk, fstProd_mk, ← mk_inter]; congr 1; ext ⟨x, y⟩; simp

@[simp, grind =] theorem fstProd_compl {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : fstProd μ aᶜ = (fstProd μ a)ᶜ := by
  induction a using MeasureAlgebra.ind
  rw [← mk_compl, fstProd_mk, fstProd_mk, ← mk_compl]; congr 1; ext ⟨x, y⟩; simp

@[simp, grind =] theorem fstProd_symmDiff {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : fstProd μ (a ∆ b) = fstProd μ a ∆ fstProd μ b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← mk_symmDiff, fstProd_mk, fstProd_mk, fstProd_mk, ← mk_symmDiff]
  congr 1; exact prod_symmDiff_univ.symm

@[simp, grind =] theorem sndProd_bot (μ : Measure Ω) [IsFiniteMeasure μ] : sndProd μ ⊥ = ⊥ := by
  rw [← mk_empty μ, sndProd_mk, ← mk_empty (μ.prod μ)]; congr 1; exact Set.prod_empty

@[simp, grind =] theorem sndProd_top (μ : Measure Ω) [IsFiniteMeasure μ] : sndProd μ ⊤ = ⊤ := by
  rw [← mk_univ μ, sndProd_mk, ← mk_univ (μ.prod μ)]; congr 1; exact univ_prod_univ

@[simp, grind =] theorem sndProd_sup {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : sndProd μ (a ⊔ b) = sndProd μ a ⊔ sndProd μ b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [← mk_union, sndProd_mk, sndProd_mk, sndProd_mk, ← mk_union]
  congr 1; exact Set.prod_union

@[simp, grind =] theorem sndProd_inf {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : sndProd μ (a ⊓ b) = sndProd μ a ⊓ sndProd μ b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← mk_inter, sndProd_mk, sndProd_mk, sndProd_mk, ← mk_inter]; congr 1; ext ⟨x, y⟩; simp

@[simp, grind =] theorem sndProd_compl {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : sndProd μ aᶜ = (sndProd μ a)ᶜ := by
  induction a using MeasureAlgebra.ind
  rw [← mk_compl, sndProd_mk, sndProd_mk, ← mk_compl]; congr 1; ext ⟨x, y⟩; simp

@[simp, grind =] theorem sndProd_symmDiff {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : sndProd μ (a ∆ b) = sndProd μ a ∆ sndProd μ b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  rw [← mk_symmDiff, sndProd_mk, sndProd_mk, sndProd_mk, ← mk_symmDiff]
  congr 1; exact univ_prod_symmDiff.symm

@[simp, grind =] theorem dist_fstProd {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : dist (fstProd μ a) (fstProd μ b) = dist a b * (μ univ).toReal := by
  rw [dist_eq, dist_eq, ← fstProd_symmDiff, measure_fstProd, ENNReal.toReal_mul]

@[simp, grind =] theorem dist_sndProd {μ : Measure Ω} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : dist (sndProd μ a) (sndProd μ b) = (μ univ).toReal * dist a b := by
  rw [dist_eq, dist_eq, ← sndProd_symmDiff, measure_sndProd, ENNReal.toReal_mul]

/-- `MeasureAlgebra.fstProd μ` is injective for any probability measure `μ`. -/
theorem fstProd_injective (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Function.Injective (fstProd μ) := fun a b h ↦ by
  rw [← dist_eq_zero]; simpa using (by rw [h, dist_self] : dist (fstProd μ a) (fstProd μ b) = 0)

/-- `MeasureAlgebra.sndProd μ` is injective for any probability measure `μ`. -/
theorem sndProd_injective (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Function.Injective (sndProd μ) := fun a b h ↦ by
  rw [← dist_eq_zero]; simpa using (by rw [h, dist_self] : dist (sndProd μ a) (sndProd μ b) = 0)

/-- Intersection of `fstProd μ [A]` and `sndProd μ [B]` is the measurable rectangle class
`[A ×ˢ B]`. -/
@[grind =] theorem fstProd_inf_sndProd (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    fstProd μ (MeasureAlgebra.mk μ A hA) ⊓ sndProd μ (MeasureAlgebra.mk μ B hB) =
      MeasureAlgebra.mk (μ.prod μ) (A ×ˢ B) (hA.prod hB) := by
  rw [fstProd_mk, sndProd_mk, ← mk_inter]; congr 1; ext ⟨x, y⟩; simp

end ProdEmbeddings

end MeasureAlgebra

/-! ### 2. Skew-Product Extensions and Vertical Automorphisms -/

namespace MeasureAlgebraAut

section SkewExtensionsAndVertical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The set `Ext(S)` of skew-product extensions of `S : MeasureAlgebraAut μ`, consisting of
automorphisms `R` of `MeasureAlgebra (μ.prod μ)` satisfying `R (fstProd μ a) = fstProd μ (S a)`
for all `a : MeasureAlgebra μ`. -/
@[expose] def skewExtensions {μ : Measure Ω} [IsFiniteMeasure μ] (S : MeasureAlgebraAut μ) :
    Set (MeasureAlgebraAut (μ.prod μ)) :=
  {R | ∀ a : MeasureAlgebra μ, R (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a)}

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.skewExtensions`. -/
theorem skewExtensions_def {μ : Measure Ω} [IsFiniteMeasure μ] (S : MeasureAlgebraAut μ) :
    skewExtensions S =
      {R | ∀ a : MeasureAlgebra μ,
        R (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a)} := rfl

@[simp, grind =] theorem mem_skewExtensions_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : MeasureAlgebraAut μ} {R : MeasureAlgebraAut (μ.prod μ)} : R ∈ skewExtensions S ↔
    ∀ a : MeasureAlgebra μ, R (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a) :=
  Iff.rfl

/-- `MeasureAlgebraAut.skewExtensions S` is closed in the weak topology on
`MeasureAlgebraAut (μ.prod μ)`. -/
theorem isClosed_skewExtensions {μ : Measure Ω} [IsFiniteMeasure μ] (S : MeasureAlgebraAut μ) :
    IsClosed (skewExtensions S) := by
  rw [show skewExtensions S = ⋂ a : MeasureAlgebra μ,
    {R : MeasureAlgebraAut (μ.prod μ) |
      R (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a)} by ext R; simp]
  exact isClosed_iInter fun a ↦
    isClosed_eq (continuous_eval (MeasureAlgebra.fstProd μ a)) continuous_const

/-- For a standard Borel space with a finite measure, `↥(skewExtensions S)` is a Polish space. -/
instance instPolishSpaceSkewExtensions [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : MeasureAlgebraAut μ) : PolishSpace ↥(skewExtensions S) :=
  (isClosed_skewExtensions S).polishSpace

/-- For a standard Borel space with a finite measure, `↥(skewExtensions S)` is a Baire space. -/
instance instBaireSpaceSkewExtensions [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : MeasureAlgebraAut μ) : BaireSpace ↥(skewExtensions S) :=
  inferInstance

/-- Subgroup of vertical automorphisms `skewExtensions 1` fixing all first-coordinate cylinders
`[A ×ˢ Set.univ]`. -/
@[expose] def verticalAutomorphisms (μ : Measure Ω) [IsFiniteMeasure μ] :
    Subgroup (MeasureAlgebraAut (μ.prod μ)) where
  carrier := skewExtensions (1 : MeasureAlgebraAut μ)
  mul_mem' {J₁ J₂} h₁ h₂ a := by
    simp only [mem_skewExtensions_iff, one_apply] at h₁ h₂ ⊢; rw [mul_apply, h₁ a, h₂ a]
  one_mem' a := by simp only [one_apply]
  inv_mem' {J} h a := by
    simp only [mem_skewExtensions_iff, one_apply] at h ⊢
    calc J⁻¹ (MeasureAlgebra.fstProd μ a)
        = J⁻¹ (J (MeasureAlgebra.fstProd μ a)) := by rw [h a]
      _ = MeasureAlgebra.fstProd μ a := inv_apply_apply J _

/-- The underlying set of `MeasureAlgebraAut.verticalAutomorphisms μ` is `skewExtensions 1`. -/
theorem coe_verticalAutomorphisms_eq_skewExtensions_one (μ : Measure Ω) [IsFiniteMeasure μ] :
    (verticalAutomorphisms μ : Set (MeasureAlgebraAut (μ.prod μ))) =
      skewExtensions (1 : MeasureAlgebraAut μ) := rfl

variable {μ : Measure Ω} [IsFiniteMeasure μ]

@[simp, grind =] theorem mem_verticalAutomorphisms_iff {J : MeasureAlgebraAut (μ.prod μ)} :
    J ∈ verticalAutomorphisms μ ↔
      ∀ a : MeasureAlgebra μ, J (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ a :=
  Iff.rfl

/-- Conjugating `R ∈ skewExtensions S` by `J ∈ verticalAutomorphisms μ` (`J⁻¹ * R * J`) stays in
`skewExtensions S`. -/
theorem conj_mem_skewExtensions {S : MeasureAlgebraAut μ} {R J : MeasureAlgebraAut (μ.prod μ)}
    (hR : R ∈ skewExtensions S) (hJ : J ∈ verticalAutomorphisms μ) :
    J⁻¹ * R * J ∈ skewExtensions S := fun a ↦ by
  have hJinv : J⁻¹ ∈ verticalAutomorphisms μ := (verticalAutomorphisms μ).inv_mem hJ
  rw [mul_apply, mul_apply, mem_verticalAutomorphisms_iff.mp hJinv a, hR a,
    mem_verticalAutomorphisms_iff.mp hJ (S a)]

/-- Conjugating `R ∈ skewExtensions S` by `J ∈ verticalAutomorphisms μ` (`J * R * J⁻¹`) stays in
`skewExtensions S`. -/
theorem conj_mem_skewExtensions' {S : MeasureAlgebraAut μ} {R J : MeasureAlgebraAut (μ.prod μ)}
    (hR : R ∈ skewExtensions S) (hJ : J ∈ verticalAutomorphisms μ) :
    J * R * J⁻¹ ∈ skewExtensions S := by
  simpa only [inv_inv] using conj_mem_skewExtensions hR ((verticalAutomorphisms μ).inv_mem hJ)

end SkewExtensionsAndVertical

/-! ### 3. Borel Structure, Direct Products, Skew-Product Automorphisms, and Disintegration -/

section BorelAndProdHom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Borel measurable structure on `MeasureAlgebraAut μ` induced by the weak topology. -/
noncomputable instance instMeasurableSpace {μ : Measure Ω} [IsFiniteMeasure μ] :
    MeasurableSpace (MeasureAlgebraAut μ) :=
  borel (MeasureAlgebraAut μ)

/-- `MeasureAlgebraAut μ` carries its Borel measurable space structure. -/
instance instBorelSpace {μ : Measure Ω} [IsFiniteMeasure μ] :
    BorelSpace (MeasureAlgebraAut μ) :=
  ⟨rfl⟩

private instance instMeasurableMul₂OfStandardBorel [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] : MeasurableMul₂ (MeasureAlgebraAut μ) :=
  ⟨continuous_mul.measurable⟩

private instance instMeasurableInvOfFinite {μ : Measure Ω} [IsFiniteMeasure μ] :
    MeasurableInv (MeasureAlgebraAut μ) :=
  ⟨continuous_inv.measurable⟩

/-- Uniqueness of product measure-algebra automorphisms determined on `fstProd` and `sndProd`.
-/
theorem eq_on_prod_of_fstProd_sndProd {μ : Measure Ω} [IsFiniteMeasure μ]
    {Φ Ψ : MeasureAlgebraAut (μ.prod μ)}
    (hfst : ∀ a : MeasureAlgebra μ,
      Φ (MeasureAlgebra.fstProd μ a) = Ψ (MeasureAlgebra.fstProd μ a))
    (hsnd : ∀ b : MeasureAlgebra μ,
      Φ (MeasureAlgebra.sndProd μ b) = Ψ (MeasureAlgebra.sndProd μ b)) :
    Φ = Ψ := by
  ext q
  induction q using MeasureAlgebra.ind with | _ C hC =>
  induction C, hC using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty => simp only [MeasureAlgebra.mk_empty, map_bot]
  | basic s hs =>
    rcases hs with ⟨A, hA, B, hB, rfl⟩
    rw [← MeasureAlgebra.fstProd_inf_sndProd μ A B hA hB, map_inf, map_inf, hfst, hsnd]
  | compl t ht ih => rw [MeasureAlgebra.mk_compl _ ht, map_compl, map_compl, ih]
  | iUnion f _ hfm ih =>
    have hsup : MeasureAlgebra.mk (μ.prod μ) (⋃ i, f i) (.iUnion hfm) =
        MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk (μ.prod μ) (f i) (hfm i)) :=
      (MeasureAlgebra.cSup_mk f hfm).symm
    rw [hsup, map_cSup, map_cSup]; exact congrArg MeasureAlgebra.cSup (funext ih)

private lemma prod_map_ae_eq_id {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → Ω} (hf : f =ᵐ[μ] id) (hg : g =ᵐ[μ] id) :
    Prod.map f g =ᵐ[μ.prod μ] id := by
  change ∀ᵐ p ∂(μ.prod μ), Prod.map f g p = id p
  rw [ae_iff]
  have hsub : {p : Ω × Ω | Prod.map f g p ≠ id p} ⊆
      ({x : Ω | f x ≠ id x} ×ˢ univ) ∪ (univ ×ˢ {y : Ω | g y ≠ id y}) := by
    rintro ⟨x, y⟩ hxy
    by_cases hx : f x = id x
    · exact Or.inr ⟨mem_univ x, fun hy ↦ hxy (Prod.ext hx hy)⟩
    · exact Or.inl ⟨hx, mem_univ y⟩
  have h0 : (μ.prod μ) (({x : Ω | f x ≠ id x} ×ˢ univ) ∪ (univ ×ˢ {y : Ω | g y ≠ id y})) = 0 :=
    measure_union_null (by rw [Measure.prod_prod, ae_iff.mp hf, zero_mul])
      (by rw [Measure.prod_prod, ae_iff.mp hg, mul_zero])
  exact measure_mono_null hsub h0

/-- Direct product `S × T` in `MeasureAlgebraAut (μ.prod μ)` for `S, T : MeasureAlgebraAut μ` on a
standard Borel probability space. -/
noncomputable def prodHom [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S T : MeasureAlgebraAut μ) : MeasureAlgebraAut (μ.prod μ) :=
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let hs := S.exists_measurePreserving_realization
  let ht := T.exists_measurePreserving_realization
  ofMeasurePreserving (Prod.map hs.choose ht.choose)
    (Prod.map hs.choose_spec.choose ht.choose_spec.choose)
    (hs.choose_spec.choose_spec.1.prod ht.choose_spec.choose_spec.1)
    (hs.choose_spec.choose_spec.2.1.prod ht.choose_spec.choose_spec.2.1)
    (prod_map_ae_eq_id hs.choose_spec.choose_spec.2.2.1 ht.choose_spec.choose_spec.2.2.1)
    (prod_map_ae_eq_id hs.choose_spec.choose_spec.2.2.2.1 ht.choose_spec.choose_spec.2.2.2.1)

@[simp, grind =] theorem prodHom_fstProd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S T : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    prodHom S T (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [MeasureAlgebra.fstProd_mk]; dsimp only [prodHom]; rw [ofMeasurePreserving_apply]
  have hmk : MeasureAlgebra.mk (μ.prod μ)
      (Prod.map S.exists_measurePreserving_realization.choose
        T.exists_measurePreserving_realization.choose ⁻¹' (A ×ˢ univ))
      ((S.exists_measurePreserving_realization.choose_spec.choose_spec.1.prod
        T.exists_measurePreserving_realization.choose_spec.choose_spec.1).measurable
        (hA.prod MeasurableSet.univ)) =
      MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ
        (S.exists_measurePreserving_realization.choose ⁻¹' A)
        (S.exists_measurePreserving_realization.choose_spec.choose_spec.1.measurable hA)) := by
    rw [MeasureAlgebra.fstProd_mk]; congr 1
  rw [hmk, S.exists_measurePreserving_realization.choose_spec.choose_spec.2.2.2.2 A hA]

@[simp, grind =] theorem prodHom_sndProd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S T : MeasureAlgebraAut μ) (b : MeasureAlgebra μ) :
    prodHom S T (MeasureAlgebra.sndProd μ b) = MeasureAlgebra.sndProd μ (T b) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.sndProd_mk]; dsimp only [prodHom]; rw [ofMeasurePreserving_apply]
  have hmk : MeasureAlgebra.mk (μ.prod μ)
      (Prod.map S.exists_measurePreserving_realization.choose
        T.exists_measurePreserving_realization.choose ⁻¹' (univ ×ˢ B))
      ((S.exists_measurePreserving_realization.choose_spec.choose_spec.1.prod
        T.exists_measurePreserving_realization.choose_spec.choose_spec.1).measurable
        ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)) =
      MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ
        (T.exists_measurePreserving_realization.choose ⁻¹' B)
        (T.exists_measurePreserving_realization.choose_spec.choose_spec.1.measurable hB)) := by
    rw [MeasureAlgebra.sndProd_mk]; congr 1
  rw [hmk, T.exists_measurePreserving_realization.choose_spec.choose_spec.2.2.2.2 B hB]

/-- The direct product `prodHom S T` lies in `skewExtensions S`. -/
theorem prodHom_mem_skewExtensions [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S T : MeasureAlgebraAut μ) :
    prodHom S T ∈ skewExtensions S :=
  fun a ↦ prodHom_fstProd S T a

@[simp, grind =] theorem prodHom_one_one [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : prodHom (1 : MeasureAlgebraAut μ) 1 = 1 :=
  eq_on_prod_of_fstProd_sndProd (fun a ↦ by simp) (fun b ↦ by simp)

@[simp, grind =] theorem prodHom_mul [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S₁ T₁ S₂ T₂ : MeasureAlgebraAut μ) :
    prodHom S₁ T₁ * prodHom S₂ T₂ = prodHom (S₁ * S₂) (T₁ * T₂) :=
  eq_on_prod_of_fstProd_sndProd (fun a ↦ by simp) (fun b ↦ by simp)

@[simp, grind =] theorem prodHom_inv [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S T : MeasureAlgebraAut μ) :
    (prodHom S T)⁻¹ = prodHom S⁻¹ T⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [prodHom_mul, mul_inv_cancel, mul_inv_cancel, prodHom_one_one])

end BorelAndProdHom

/-! #### Parameterized Borel–Cantelli and Dedekind-Cut Realization for Measurable Families -/

section ParameterizedRealization

private lemma preimage_ae_eq_of_ae_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → β} (hf : f₁ =ᵐ[μ] f₂) (A : Set β) :
    (f₁ ⁻¹' A : Set α) =ᵐ[μ] f₂ ⁻¹' A :=
  Eventually.mono hf fun _ hx ↦ by simp only [mem_preimage, hx]

private theorem exists_jointly_measurable_slice_of_measurable {P Ω : Type*}
    [MeasurableSpace P] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [SeparableSpace (MeasureAlgebra μ)] (ψ : P → MeasureAlgebra μ)
    (hψ : ∀ U : Set (MeasureAlgebra μ), IsOpen U → MeasurableSet (ψ ⁻¹' U)) :
    ∃ (E : Set (P × Ω)) (hE : MeasurableSet E),
      ∀ p : P, MeasureAlgebra.mk μ (Prod.mk p ⁻¹' E) (measurable_prodMk_left hE) = ψ p := by
  let d := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  let D : ℕ → Set Ω := fun m ↦ (Quotient.out (d m)).val
  let B : ℕ → ℕ → Set P := fun k m ↦ ψ ⁻¹' Metric.ball (d m) ((1 / 2 : ℝ) ^ k)
  let V : ℕ → ℕ → Set P := fun k m ↦ B k m \ ⋃ j < m, B k j
  have hV_meas : ∀ k m, MeasurableSet (V k m) := fun k m ↦ (hψ _ Metric.isOpen_ball).diff
    (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hψ _ Metric.isOpen_ball)
  let S : ℕ → Set (P × Ω) := fun k ↦ ⋃ m : ℕ, V k m ×ˢ D m
  let E : Set (P × Ω) := ⋂ N : ℕ, ⋃ k ≥ N, S k
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun m ↦ (hV_meas k m).prod (Quotient.out (d m)).property
  refine ⟨E, hE_meas, fun p ↦ ?_⟩
  classical
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, p ∈ B k m := fun k ↦ Metric.mem_closure_range_iff.mp
    (hd.closure_eq ▸ mem_univ (ψ p)) ((1 / 2 : ℝ) ^ k) (by positivity)
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
  have hslice_S : ∀ k, Prod.mk p ⁻¹' S k = D (idx k) := fun k ↦ by
    ext ω; simp only [S, mem_preimage, mem_iUnion, mem_prod]
    refine ⟨fun ⟨m, hm, hω⟩ ↦ ?_, fun hω ↦ ⟨idx k, ⟨Nat.find_spec (hex_m k), by
      simp only [mem_iUnion, not_exists]; intro j hj; exact Nat.find_min (hex_m k) hj⟩, hω⟩⟩
    rcases lt_trichotomy m (idx k) with hlt | rfl | hgt
    · exact False.elim (Nat.find_min (hex_m k) hlt hm.1)
    · exact hω
    · exact False.elim (hm.2 (mem_iUnion.mpr
        ⟨idx k, mem_iUnion.mpr ⟨hgt, Nat.find_spec (hex_m k)⟩⟩))
  let Ap : Set Ω := (Quotient.out (ψ p)).val
  have hAp_mk : MeasureAlgebra.mk μ Ap (Quotient.out (ψ p)).property = ψ p := Quotient.out_eq (ψ p)
  have hdist_lt : ∀ k, μ ((Prod.mk p ⁻¹' S k) ∆ Ap) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    rw [hslice_S k, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt : dist (ψ p) (d (idx k)) < (1 / 2 : ℝ) ^ k := Nat.find_spec (hex_m k)
    have hBk : MeasureAlgebra.mk μ (D (idx k)) (Quotient.out (d (idx k))).property = d (idx k) :=
      Quotient.out_eq (d (idx k))
    have hdist_eq : dist (ψ p) (d (idx k)) = (μ (D (idx k) ∆ Ap)).toReal := by
      calc dist (ψ p) (d (idx k))
          = dist (MeasureAlgebra.mk μ Ap (Quotient.out (ψ p)).property)
              (MeasureAlgebra.mk μ (D (idx k)) (Quotient.out (d (idx k))).property) := by
                rw [hAp_mk, hBk]
        _ = (μ (Ap ∆ D (idx k))).toReal := by
              rw [MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
        _ = (μ (D (idx k) ∆ Ap)).toReal := by rw [symmDiff_comm]
    exact hdist_eq ▸ hlt.le
  have hsum_ne_top : (∑' k : ℕ, μ ((Prod.mk p ⁻¹' S k) ∆ Ap)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hdist_lt)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  rw [← hAp_mk, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
  have hiff : ∀ k ≥ N₀, (p, ω) ∈ S k ↔ ω ∈ Ap := fun k hk ↦ by
    have hnot := hN₀ k hk
    by_cases h1 : (p, ω) ∈ S k <;> by_cases h2 : ω ∈ Ap <;>
      simp [h1, h2, mem_symmDiff] at hnot ⊢
  exact ⟨fun hE ↦ by
      simp only [E, mem_preimage, mem_iInter, mem_iUnion] at hE
      obtain ⟨k, hk, hSk⟩ := hE N₀; exact (hiff k hk).mp hSk,
    fun hA ↦ by
      simp only [E, mem_preimage, mem_iInter, mem_iUnion]
      intro N; exact ⟨max N N₀, le_max_left N N₀, (hiff (max N N₀) (le_max_right N N₀)).mpr hA⟩⟩

private theorem exists_rat_cut_map_of_rat_slices {P Ω : Type*} [MeasurableSpace P]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : P → MeasureAlgebraAut μ) (E : ℚ → Set (P × Ω))
    (hE_meas : ∀ q, MeasurableSet (E q))
    (hE_slice : ∀ (p : P) (q : ℚ),
      MeasureAlgebra.mk μ (Prod.mk p ⁻¹' E q) (measurable_prodMk_left (hE_meas q)) =
        τ p (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
          ((measurable_embeddingReal Ω) measurableSet_Iio))) :
    ∃ (f : P × Ω → ℝ) (hf_meas : Measurable f),
      (∀ p : P, μ.map (f ∘ Prod.mk p) = μ.map (embeddingReal Ω)) ∧
      (∀ (p : P) (q : ℚ),
        MeasureAlgebra.mk μ (f ∘ Prod.mk p ⁻¹' Iio (q : ℝ))
          ((hf_meas.comp measurable_prodMk_left) measurableSet_Iio) =
        τ p (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
          ((measurable_embeddingReal Ω) measurableSet_Iio))) := by
  classical
  let emb := embeddingReal Ω
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
  let x₀ : ℝ := emb (Classical.arbitrary Ω)
  let Irat : ℚ → Set Ω := fun q ↦ emb ⁻¹' Iio (q : ℝ)
  have hIrat : ∀ q, MeasurableSet (Irat q) := fun q ↦ hemb.measurable measurableSet_Iio
  let slice : P → ℚ → Set Ω := fun p q ↦ Prod.mk p ⁻¹' E q
  have hslice_meas : ∀ p q, MeasurableSet (slice p q) :=
    fun p q ↦ measurable_prodMk_left (hE_meas q)
  let Nmono : Set (P × Ω) := ⋃ (r : ℚ) (q : ℚ) (_ : r ≤ q), E r \ E q
  let Nbot : Set (P × Ω) := ⋂ n : ℕ, E (-(n : ℚ))
  let Ntop : Set (P × Ω) := (⋃ n : ℕ, E (n : ℚ))ᶜ
  let Nlc : Set (P × Ω) := ⋃ q : ℚ, E q \ ⋃ n : ℕ, E (q - 1 / ((n : ℚ) + 1))
  let Nbad : Set (P × Ω) := Nmono ∪ Nbot ∪ Ntop ∪ Nlc
  have hNbad_meas : MeasurableSet Nbad :=
    (((MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun q ↦
        MeasurableSet.iUnion fun _ ↦ (hE_meas r).diff (hE_meas q)).union
      (MeasurableSet.iInter fun n : ℕ ↦ hE_meas (-(n : ℚ)))).union
      (MeasurableSet.iUnion fun n : ℕ ↦ hE_meas (n : ℚ)).compl).union
      (MeasurableSet.iUnion fun q ↦ (hE_meas q).diff (MeasurableSet.iUnion fun n : ℕ ↦ hE_meas _))
  have hNbad_null : ∀ p : P, μ (Prod.mk p ⁻¹' Nbad) = 0 := fun p ↦ by
    have h1 : μ (Prod.mk p ⁻¹' Nmono) = 0 := by
      rw [show Prod.mk p ⁻¹' Nmono = ⋃ (r : ℚ) (q : ℚ) (_ : r ≤ q), slice p r \ slice p q
        by ext ω; simp [Nmono, slice]]
      refine measure_iUnion_null fun r ↦ measure_iUnion_null fun q ↦
        measure_iUnion_null fun hrq ↦ ?_
      rw [← MeasureAlgebra.mk_le_mk_iff (hA := hslice_meas p r) (hB := hslice_meas p q),
        hE_slice p r, hE_slice p q, OrderIsoClass.map_le_map_iff, MeasureAlgebra.mk_le_mk_iff,
        sdiff_eq_empty.mpr (preimage_mono (Iio_subset_Iio (Rat.cast_mono hrq))), measure_empty]
    have h2 : μ (Prod.mk p ⁻¹' Nbot) = 0 := by
      rw [show Prod.mk p ⁻¹' Nbot = ⋂ n : ℕ, slice p (-(n : ℚ)) by ext ω; simp [Nbot, slice],
        ← MeasureAlgebra.mk_eq_bot_iff (hA := MeasurableSet.iInter fun n : ℕ ↦ hslice_meas p _),
        ← MeasureAlgebra.cInf_mk (hA := fun n : ℕ ↦ hslice_meas p _),
        show (fun n : ℕ ↦ MeasureAlgebra.mk μ (slice p (-(n : ℚ))) (hslice_meas p _)) =
          fun n : ℕ ↦ τ p (MeasureAlgebra.mk μ (Irat (-(n : ℚ))) (hIrat _))
          from funext fun n ↦ hE_slice p _, ← MeasureAlgebraAut.map_cInf, MeasureAlgebra.cInf_mk]
      have hemp : (⋂ n : ℕ, Irat (-(n : ℚ))) = ∅ := by
        ext ω; simp only [Irat, mem_iInter, mem_preimage, mem_Iio, Rat.cast_neg, Rat.cast_natCast,
          mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨n, hn⟩ := exists_nat_gt (-emb ω); exact ⟨n, by linarith⟩
      simp [hemp]
    have h3 : μ (Prod.mk p ⁻¹' Ntop) = 0 := by
      rw [show Prod.mk p ⁻¹' Ntop = (⋃ n : ℕ, slice p (n : ℚ))ᶜ by ext ω; simp [Ntop, slice],
        ← MeasureAlgebra.mk_eq_top_iff (hA := MeasurableSet.iUnion fun n : ℕ ↦ hslice_meas p _),
        ← MeasureAlgebra.cSup_mk (hA := fun n : ℕ ↦ hslice_meas p _),
        show (fun n : ℕ ↦ MeasureAlgebra.mk μ (slice p (n : ℚ)) (hslice_meas p _)) =
          fun n : ℕ ↦ τ p (MeasureAlgebra.mk μ (Irat (n : ℚ)) (hIrat _))
          from funext fun n ↦ hE_slice p _, ← MeasureAlgebraAut.map_cSup, MeasureAlgebra.cSup_mk]
      have huniv : (⋃ n : ℕ, Irat (n : ℚ)) = univ := by
        ext ω; simp only [Irat, mem_iUnion, mem_preimage, mem_Iio, Rat.cast_natCast, mem_univ,
          iff_true]; exact exists_nat_gt (emb ω)
      simp [huniv]
    have h4 : μ (Prod.mk p ⁻¹' Nlc) = 0 := by
      rw [show Prod.mk p ⁻¹' Nlc =
          ⋃ q : ℚ, slice p q \ ⋃ n : ℕ, slice p (q - 1 / ((n : ℚ) + 1))
        by ext ω; simp [Nlc, slice]]
      refine measure_iUnion_null fun q ↦ ?_
      rw [← MeasureAlgebra.mk_le_mk_iff (hA := hslice_meas p q)
        (hB := MeasurableSet.iUnion fun n : ℕ ↦ hslice_meas p _),
        ← MeasureAlgebra.cSup_mk (hA := fun n : ℕ ↦ hslice_meas p _),
        show (fun n : ℕ ↦ MeasureAlgebra.mk μ (slice p (q - 1 / ((n : ℚ) + 1))) (hslice_meas p _)) =
          fun n : ℕ ↦ τ p (MeasureAlgebra.mk μ (Irat (q - 1 / ((n : ℚ) + 1))) (hIrat _))
          from funext fun n ↦ hE_slice p _,
        ← MeasureAlgebraAut.map_cSup, MeasureAlgebra.cSup_mk, hE_slice p q,
        OrderIsoClass.map_le_map_iff, MeasureAlgebra.mk_le_mk_iff]
      have hsub : Irat q ⊆ ⋃ n : ℕ, Irat (q - 1 / ((n : ℚ) + 1)) := fun ω hω ↦ by
        simp only [Irat, mem_preimage, mem_Iio, mem_iUnion, Rat.cast_sub, Rat.cast_div,
          Rat.cast_one, Rat.cast_add, Rat.cast_natCast] at hω ⊢
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω); exact ⟨n, by linarith⟩
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
    rw [show Prod.mk p ⁻¹' Nbad = (Prod.mk p ⁻¹' Nmono) ∪ (Prod.mk p ⁻¹' Nbot) ∪
      (Prod.mk p ⁻¹' Ntop) ∪ (Prod.mk p ⁻¹' Nlc) by ext ω; simp [Nbad]]
    exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4
  let f : P × Ω → ℝ := fun z ↦
    if z ∈ Nbad then x₀ else sInf ((Rat.cast : ℚ → ℝ) '' {q : ℚ | z ∈ E q})
  have hf_lt_iff : ∀ z : P × Ω, z ∉ Nbad → ∀ r : ℝ,
      f z < r ↔ ∃ q : ℚ, (q : ℝ) < r ∧ z ∈ E q := fun z hz r ↦ by
    let S : Set ℝ := (Rat.cast : ℚ → ℝ) '' {q : ℚ | z ∈ E q}
    have hS_ne : S.Nonempty := by
      have htop : z ∈ ⋃ n : ℕ, E (n : ℚ) := by by_contra hnot; exact hz (Or.inl (Or.inr hnot))
      obtain ⟨n, hn⟩ := mem_iUnion.mp htop; exact ⟨(n : ℝ), ⟨(n : ℚ), hn, by simp⟩⟩
    have hS_bdd : BddBelow S := by
      have hbot : ¬ (z ∈ ⋂ n : ℕ, E (-(n : ℚ))) := fun h ↦ hz (Or.inl (Or.inl (Or.inr h)))
      simp only [mem_iInter, not_forall] at hbot; obtain ⟨n, hn⟩ := hbot
      refine ⟨-(n : ℝ), ?_⟩; rintro _ ⟨q, hq, rfl⟩; by_contra hlt; push Not at hlt
      exact hn (by
        by_contra hnot
        exact hz (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨-(n : ℚ),
          mem_iUnion.mpr ⟨by exact_mod_cast hlt.le, ⟨hq, hnot⟩⟩⟩⟩)))))
    change (if z ∈ Nbad then x₀ else sInf S) < r ↔ _
    rw [ite_eq_right hz, csInf_lt_iff hS_bdd hS_ne]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hqr⟩ ↦ ⟨q, hqr, hq⟩, fun ⟨q, hqr, hq⟩ ↦ ⟨q, ⟨q, hq, rfl⟩, hqr⟩⟩
  have hf_lt_rat : ∀ z : P × Ω, z ∉ Nbad → ∀ q : ℚ, f z < (q : ℝ) ↔ z ∈ E q := fun z hz q ↦ by
    rw [hf_lt_iff z hz (q : ℝ)]
    refine ⟨fun ⟨r, hrq, hr⟩ ↦ ?_, fun hq ↦ ?_⟩
    · by_contra hnot
      exact hz (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨q,
        mem_iUnion.mpr ⟨(Rat.cast_lt.mp hrq).le, ⟨hr, hnot⟩⟩⟩⟩))))
    · have hmem : z ∈ ⋃ n : ℕ, E (q - 1 / ((n : ℚ) + 1)) := by
        by_contra hnot; exact hz (Or.inr (mem_iUnion.mpr ⟨q, ⟨hq, hnot⟩⟩))
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      exact ⟨q - 1 / ((n : ℚ) + 1), by rw [Rat.cast_sub, sub_lt_self_iff]; positivity, hn⟩
  have hf_meas : Measurable f := measurable_of_Iio fun r ↦ by
    have hpre : f ⁻¹' Iio r =
        ((⋃ (q : ℚ) (_ : (q : ℝ) < r), E q) \ Nbad) ∪ (if x₀ < r then Nbad else ∅) := by
      ext z; by_cases hz : z ∈ Nbad
      · simp [f, hz]
      · simp only [mem_preimage, mem_Iio, hf_lt_iff z hz r, mem_union, Set.mem_sdiff, hz,
          not_false_eq_true, and_true, mem_iUnion, exists_prop]
        by_cases hx : x₀ < r <;> simp [hx, hz]
    rw [hpre]
    refine ((MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ hE_meas q).diff
      hNbad_meas).union ?_
    by_cases hx : x₀ < r <;> simp [hx, hNbad_meas]
  have hf_slice_rat : ∀ (p : P) (q : ℚ),
      MeasureAlgebra.mk μ (f ∘ Prod.mk p ⁻¹' Iio (q : ℝ))
        ((hf_meas.comp measurable_prodMk_left) measurableSet_Iio) =
      τ p (MeasureAlgebra.mk μ (Irat q) (hIrat q)) := fun p q ↦ by
    rw [← hE_slice p q, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
    have hae : ∀ᵐ ω ∂μ, (p, ω) ∉ Nbad := by
      rw [ae_iff]; convert hNbad_null p using 2; ext ω; simp
    filter_upwards [hae] with ω hω; exact hf_lt_rat (p, ω) hω q
  have hmap_eq : ∀ p : P, μ.map (f ∘ Prod.mk p) = μ.map emb := fun p ↦ by
    have hfp_meas : Measurable (f ∘ Prod.mk p) := hf_meas.comp measurable_prodMk_left
    have : IsFiniteMeasure (μ.map emb) := Measure.isFiniteMeasure_map μ emb
    refine ext_of_generate_finite (⋃ q : ℚ, {Iio (q : ℝ)})
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat) Real.isPiSystem_Iio_rat
      (fun s hs ↦ ?_)
      (by rw [Measure.map_apply hfp_meas .univ, Measure.map_apply hemb.measurable .univ]; rfl)
    simp only [mem_iUnion, mem_singleton_iff] at hs; rcases hs with ⟨q, rfl⟩
    rw [Measure.map_apply hfp_meas measurableSet_Iio,
      Measure.map_apply hemb.measurable measurableSet_Iio,
      ← MeasureAlgebra.measure_mk _ (hfp_meas measurableSet_Iio), hf_slice_rat p q,
      MeasureAlgebraAut.measure_apply, MeasureAlgebra.measure_mk]
  exact ⟨f, hf_meas, hmap_eq, hf_slice_rat⟩

private theorem exists_realized_family_of_measurable {P Ω : Type*} [MeasurableSpace P]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : P → MeasureAlgebraAut μ) (hτ : Measurable τ) :
    ∃ (T : P → Ω → Ω) (hT_meas : Measurable (Function.uncurry T)),
      (∀ p : P, MeasurePreserving (T p) μ μ) ∧
      (∀ (p : P) (A : Set Ω) (hA : MeasurableSet A),
        MeasureAlgebra.mk μ (T p ⁻¹' A) ((hT_meas.comp measurable_prodMk_left) hA) =
          τ p (MeasureAlgebra.mk μ A hA)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let emb := embeddingReal Ω
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
  choose E hE_meas hE_slice using fun q : ℚ ↦ exists_jointly_measurable_slice_of_measurable
    (fun p ↦ τ p (MeasureAlgebra.mk μ (emb ⁻¹' Iio (q : ℝ)) (hemb.measurable measurableSet_Iio)))
    fun U hU ↦ hτ (hU.preimage (MeasureAlgebraAut.continuous_eval _)).measurableSet
  obtain ⟨f, hf_meas, hmap_eq, hf_slice_rat⟩ :=
    exists_rat_cut_map_of_rat_slices τ E hE_meas (fun p q ↦ hE_slice q p)
  let T : P → Ω → Ω := fun p ω ↦ hemb.invFun (f (p, ω))
  have hT_uncurry : Measurable (Function.uncurry T) := hemb.measurable_invFun.comp hf_meas
  have hemb_T_ae : ∀ p : P, emb ∘ T p =ᵐ[μ] f ∘ Prod.mk p := fun p ↦ by
    have hnull : μ ((f ∘ Prod.mk p) ⁻¹' (range emb)ᶜ) = 0 := by
      rw [← Measure.map_apply (hf_meas.comp measurable_prodMk_left) hemb.measurableSet_range.compl,
        hmap_eq p, Measure.map_apply hemb.measurable hemb.measurableSet_range.compl,
        show emb ⁻¹' (range emb)ᶜ = ∅ by ext ω; simp, measure_empty]
    filter_upwards [ae_iff.mpr hnull] with ω ⟨ω', hω'⟩
    change emb (hemb.invFun (f (p, ω))) = f (p, ω)
    rw [← show emb ω' = f (p, ω) from hω', hemb.leftInverse_invFun]
  have hT_mp : ∀ p : P, MeasurePreserving (T p) μ μ := fun p ↦ by
    have hTp_meas : Measurable (T p) := hT_uncurry.comp measurable_prodMk_left
    refine ⟨hTp_meas, Measure.ext fun A hA ↦ ?_⟩
    have himg_meas : MeasurableSet (emb '' A) := hemb.measurableSet_image.mpr hA
    rw [Measure.map_apply hTp_meas hA,
      show T p ⁻¹' A = (emb ∘ T p) ⁻¹' (emb '' A) by ext ω; simp [hemb.injective.eq_iff],
      measure_congr (preimage_ae_eq_of_ae_eq (hemb_T_ae p) (emb '' A)),
      ← Measure.map_apply (hf_meas.comp measurable_prodMk_left) himg_meas, hmap_eq p,
      Measure.map_apply hemb.measurable himg_meas, hemb.injective.preimage_image A]
  have hT_alg : ∀ (p : P) (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T p ⁻¹' A) ((hT_uncurry.comp measurable_prodMk_left) hA) =
        τ p (MeasureAlgebra.mk μ A hA) := fun p ↦ by
    have hTp_meas : Measurable (T p) := hT_uncurry.comp measurable_prodMk_left
    have hreal : ∀ (C : Set ℝ) (hC : MeasurableSet C),
        MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' C)) (hTp_meas (hemb.measurable hC)) =
          τ p (MeasureAlgebra.mk μ (emb ⁻¹' C) (hemb.measurable hC)) := by
      refine MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat)
        Real.isPiSystem_Iio_rat ?_ ?_ ?_ ?_
      · simp only [preimage_empty, MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot]
      · rintro t ht; simp only [mem_iUnion, mem_singleton_iff] at ht; rcases ht with ⟨q, rfl⟩
        rw [← hf_slice_rat p q, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
        exact preimage_ae_eq_of_ae_eq (hemb_T_ae p) (Iio (q : ℝ))
      · intro t ht ih
        rw [show MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' tᶜ)) (hTp_meas (hemb.measurable ht.compl)) =
            (MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' t)) (hTp_meas (hemb.measurable ht)))ᶜ from rfl,
          show MeasureAlgebra.mk μ (emb ⁻¹' tᶜ) (hemb.measurable ht.compl) =
            (MeasureAlgebra.mk μ (emb ⁻¹' t) (hemb.measurable ht))ᶜ from rfl,
          MeasureAlgebraAut.map_compl, ih]
      · intro g _ hgm ih
        rw [show MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' (⋃ i, g i)))
            (hTp_meas (hemb.measurable (.iUnion hgm))) =
            MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' g i))
              (hTp_meas (hemb.measurable (hgm i)))) by
            rw [MeasureAlgebra.cSup_mk]; congr 1; simp only [preimage_iUnion],
          show MeasureAlgebra.mk μ (emb ⁻¹' (⋃ i, g i)) (hemb.measurable (.iUnion hgm)) =
            MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (emb ⁻¹' g i)
              (hemb.measurable (hgm i))) by
            rw [MeasureAlgebra.cSup_mk]; congr 1; simp only [preimage_iUnion],
          MeasureAlgebraAut.map_cSup]
        exact congrArg MeasureAlgebra.cSup (funext ih)
    intro A hA
    simpa only [hemb.injective.preimage_image A] using hreal (emb '' A)
      (hemb.measurableSet_image.mpr hA)
  exact ⟨T, hT_uncurry, hT_mp, hT_alg⟩

end ParameterizedRealization

/-! #### Skew-Product Automorphism Constructor and Algebraic Laws -/

section SkewProdConstructor

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurePreserving_skewMap {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → Ω} {g : Ω → Ω → Ω}
    (hf : MeasurePreserving f μ μ) (hg_meas : Measurable (Function.uncurry g))
    (hg_mp : ∀ x : Ω, MeasurePreserving (g x) μ μ) :
    MeasurePreserving (fun p : Ω × Ω ↦ (f p.1, g p.1 p.2)) (μ.prod μ) (μ.prod μ) := by
  have hF_meas : Measurable (fun p : Ω × Ω ↦ (f p.1, g p.1 p.2)) :=
    (hf.measurable.comp measurable_fst).prodMk hg_meas
  refine ⟨hF_meas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hF_meas hE, Measure.prod_apply (hF_meas hE), Measure.prod_apply hE]
  have hslice : (fun x ↦ μ (Prod.mk x ⁻¹' ((fun p : Ω × Ω ↦ (f p.1, g p.1 p.2)) ⁻¹' E))) =
      fun x ↦ μ (Prod.mk (f x) ⁻¹' E) := funext fun x ↦ by
    rw [show Prod.mk x ⁻¹' ((fun p : Ω × Ω ↦ (f p.1, g p.1 p.2)) ⁻¹' E) =
      g x ⁻¹' (Prod.mk (f x) ⁻¹' E) from rfl]
    exact (hg_mp x).measure_preimage (measurable_prodMk_left hE).nullMeasurableSet
  rw [hslice]; exact hf.lintegral_comp (measurable_measure_prodMk_left hE)

private structure SkewRealization (μ : Measure Ω)
    (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ) where
  s : Ω → Ω
  s_inv : Ω → Ω
  T : Ω → Ω → Ω
  T_inv : Ω → Ω → Ω
  hs : MeasurePreserving s μ μ
  hs_inv : MeasurePreserving s_inv μ μ
  hT_meas : Measurable (Function.uncurry T)
  hT_inv_meas : Measurable (Function.uncurry T_inv)
  hss : s_inv ∘ s =ᵐ[μ] id
  hs's : s ∘ s_inv =ᵐ[μ] id
  hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
    MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA)
  hT_mp : ∀ x : Ω, MeasurePreserving (T x) μ μ
  hT_inv_mp : ∀ x : Ω, MeasurePreserving (T_inv x) μ μ
  hT_alg : ∀ (x : Ω) (A : Set Ω) (hA : MeasurableSet A),
    MeasureAlgebra.mk μ (T x ⁻¹' A) ((hT_meas.comp measurable_prodMk_left) hA) =
      τ x (MeasureAlgebra.mk μ A hA)
  hT_inv_alg : ∀ (x : Ω) (A : Set Ω) (hA : MeasurableSet A),
    MeasureAlgebra.mk μ (T_inv x ⁻¹' A) ((hT_inv_meas.comp measurable_prodMk_left) hA) =
      (τ x)⁻¹ (MeasureAlgebra.mk μ A hA)

private def SkewRealization.fwd {μ : Measure Ω} {S : MeasureAlgebraAut μ}
    {τ : Ω → MeasureAlgebraAut μ} (r : SkewRealization μ S τ) : Ω × Ω → Ω × Ω :=
  fun p ↦ (r.s p.1, r.T p.1 p.2)

private def SkewRealization.bwd {μ : Measure Ω} {S : MeasureAlgebraAut μ}
    {τ : Ω → MeasureAlgebraAut μ} (r : SkewRealization μ S τ) : Ω × Ω → Ω × Ω :=
  fun p ↦ (r.s_inv p.1, r.T_inv (r.s_inv p.1) p.2)

private lemma SkewRealization.mp_fwd {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ} (r : SkewRealization μ S τ) :
    MeasurePreserving r.fwd (μ.prod μ) (μ.prod μ) :=
  measurePreserving_skewMap r.hs r.hT_meas r.hT_mp

private lemma SkewRealization.mp_bwd {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ} (r : SkewRealization μ S τ) :
    MeasurePreserving r.bwd (μ.prod μ) (μ.prod μ) :=
  measurePreserving_skewMap (g := fun u v ↦ r.T_inv (r.s_inv u) v) r.hs_inv
    (r.hT_inv_meas.comp ((r.hs_inv.measurable.comp measurable_fst).prodMk measurable_snd))
    (fun u ↦ r.hT_inv_mp (r.s_inv u))

private lemma fiber_ae_comp_id {μ : Measure Ω} [StandardBorelSpace Ω]
    {f g : Ω → Ω} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    {Φ : MeasureAlgebraAut μ}
    (hf_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (f ⁻¹' A) (hf.measurable hA) = Φ (MeasureAlgebra.mk μ A hA))
    (hg_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (g ⁻¹' A) (hg.measurable hA) = Φ⁻¹ (MeasureAlgebra.mk μ A hA)) :
    g ∘ f =ᵐ[μ] id := by
  refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
  rw [← measure_symmDiff_eq_zero_iff, preimage_id,
    ← MeasureAlgebra.mk_eq_mk_iff (hA := (hg.measurable.comp hf.measurable) hA) (hB := hA)]
  have hcomp : MeasureAlgebra.mk μ ((g ∘ f) ⁻¹' A) ((hg.measurable.comp hf.measurable) hA) =
      MeasureAlgebra.mk μ (f ⁻¹' (g ⁻¹' A)) (hf.measurable (hg.measurable hA)) := rfl
  rw [hcomp, hf_alg (g ⁻¹' A) (hg.measurable hA), hg_alg A hA, apply_inv_apply]

private lemma skew_comp_ae_id [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω × Ω → Ω × Ω} (hF : Measurable F) (hG : Measurable G)
    {a b : Ω → Ω} (hab : a ∘ b =ᵐ[μ] id)
    (hslice : ∀ x : Ω, a (b x) = x → ∀ᵐ y ∂μ, G (F (x, y)) = (a (b x), y)) :
    G ∘ F =ᵐ[μ.prod μ] id := by
  refine ae_eq_of_forall_preimage_ae_eq fun E hE ↦ ?_
  rw [← measure_symmDiff_eq_zero_iff, preimage_id, Measure.prod_apply ((hG.comp hF hE).symmDiff hE),
    lintegral_eq_zero_iff (measurable_measure_prodMk_left ((hG.comp hF hE).symmDiff hE))]
  filter_upwards [hab] with x hx
  have hx' : a (b x) = x := hx
  change μ ((Prod.mk x ⁻¹' ((G ∘ F) ⁻¹' E)) ∆ (Prod.mk x ⁻¹' E)) = 0
  rw [measure_symmDiff_eq_zero_iff]
  filter_upwards [hslice x hx'] with y hy
  simp only [mem_preimage, comp_apply, hy, hx']

private lemma SkewRealization.bwd_comp_fwd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ}
    (r : SkewRealization μ S τ) : r.bwd ∘ r.fwd =ᵐ[μ.prod μ] id :=
  skew_comp_ae_id r.mp_fwd.measurable r.mp_bwd.measurable r.hss fun x hx ↦
    Eventually.mono (fiber_ae_comp_id (r.hT_mp x) (r.hT_inv_mp x) (r.hT_alg x) (r.hT_inv_alg x))
      fun y hy ↦ Prod.ext rfl (by
        dsimp only [SkewRealization.bwd, SkewRealization.fwd]
        rw [show r.s_inv (r.s x) = x from hx]
        exact hy)

private lemma SkewRealization.fwd_comp_bwd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ}
    (r : SkewRealization μ S τ) : r.fwd ∘ r.bwd =ᵐ[μ.prod μ] id :=
  skew_comp_ae_id r.mp_bwd.measurable r.mp_fwd.measurable r.hs's fun u _ ↦
    Eventually.mono (fiber_ae_comp_id (r.hT_inv_mp (r.s_inv u)) (r.hT_mp (r.s_inv u))
      (r.hT_inv_alg (r.s_inv u))
      (fun A hA ↦ by simpa only [inv_inv] using r.hT_alg (r.s_inv u) A hA))
      fun v hv ↦ Prod.ext rfl hv

private noncomputable def chooseSkewRealization [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ)
    (hτ : Measurable τ) : SkewRealization μ S τ :=
  Classical.choice <| by
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    obtain ⟨s, s_inv, hs, hs_inv, hss, hs's, hs_alg⟩ := S.exists_measurePreserving_realization
    obtain ⟨T, hT_meas, hT_mp, hT_alg⟩ := exists_realized_family_of_measurable τ hτ
    obtain ⟨T_inv, hT_inv_meas, hT_inv_mp, hT_inv_alg⟩ :=
      exists_realized_family_of_measurable (fun x ↦ (τ x)⁻¹) hτ.inv
    exact ⟨⟨s, s_inv, T, T_inv, hs, hs_inv, hT_meas, hT_inv_meas, hss, hs's, hs_alg,
      hT_mp, hT_inv_mp, hT_alg, hT_inv_alg⟩⟩

/-- Construct the skew-product measure-algebra automorphism `(x, y) ↦ (s x, τ x y)` over
`S : MeasureAlgebraAut μ` with measurable fiber cocycle `τ : Ω → MeasureAlgebraAut μ`. -/
noncomputable def skewProdAut [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ)
    (hτ : Measurable τ) : MeasureAlgebraAut (μ.prod μ) :=
  let r := chooseSkewRealization S τ hτ
  ofMeasurePreserving r.fwd r.bwd r.mp_fwd r.mp_bwd r.bwd_comp_fwd r.fwd_comp_bwd

@[simp, grind =] theorem skewProdAut_fstProd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ)
    (hτ : Measurable τ) (a : MeasureAlgebra μ) :
    skewProdAut S τ hτ (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a) := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [MeasureAlgebra.fstProd_mk]; dsimp only [skewProdAut]; rw [ofMeasurePreserving_apply]
  let r := chooseSkewRealization S τ hτ
  have hmk : MeasureAlgebra.mk (μ.prod μ) (r.fwd ⁻¹' (A ×ˢ univ))
      (r.mp_fwd.measurable (hA.prod MeasurableSet.univ)) =
      MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ (r.s ⁻¹' A) (r.hs.measurable hA)) := by
    rw [MeasureAlgebra.fstProd_mk]; congr 1
  rw [hmk, r.hs_alg A hA]

/-- Every skew-product automorphism `skewProdAut S τ hτ` belongs to `skewExtensions S`. -/
theorem skewProdAut_mem_skewExtensions [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ)
    (hτ : Measurable τ) :
    skewProdAut S τ hτ ∈ skewExtensions S :=
  fun a ↦ skewProdAut_fstProd S τ hτ a

private lemma measure_slice_inter_eq (μ : Measure Ω)
    {S : Set (Ω × Ω)} (hS : MeasurableSet S) {E : Set (Ω × Ω)} (hE : MeasurableSet E)
    (x : Ω) (b : MeasureAlgebra μ)
    (hslice : MeasureAlgebra.mk μ (Prod.mk x ⁻¹' S) (measurable_prodMk_left hS) = b) :
    μ (Prod.mk x ⁻¹' (S ∩ E)) =
      (b ⊓ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E) (measurable_prodMk_left hE)).measure := by
  have hinter : Prod.mk x ⁻¹' (S ∩ E) = (Prod.mk x ⁻¹' S) ∩ (Prod.mk x ⁻¹' E) := rfl
  rw [hinter, ← MeasureAlgebra.measure_mk _
      ((measurable_prodMk_left hS).inter (measurable_prodMk_left hE)),
    MeasureAlgebra.mk_inter, hslice]
  exact measurable_prodMk_left hS

/-- Evaluation of `skewProdAut S τ hτ (sndProd μ b) ⊓ [E]` as an integral of slice meets. -/
theorem measure_skewProdAut_sndProd_inf [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) (τ : Ω → MeasureAlgebraAut μ)
    (hτ : Measurable τ) (b : MeasureAlgebra μ) (E : Set (Ω × Ω)) (hE : MeasurableSet E) :
    (skewProdAut S τ hτ (MeasureAlgebra.sndProd μ b) ⊓
        MeasureAlgebra.mk (μ.prod μ) E hE).measure =
      ∫⁻ x, (τ x b ⊓
        MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E) (measurable_prodMk_left hE)).measure ∂μ := by
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.sndProd_mk]; dsimp only [skewProdAut]
  rw [ofMeasurePreserving_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
  let r := chooseSkewRealization S τ hτ
  have hS : MeasurableSet (r.fwd ⁻¹' (univ ×ˢ B)) :=
    r.mp_fwd.measurable ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)
  rw [Measure.prod_apply (hS.inter hE)]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ measure_slice_inter_eq μ hS hE x _ ?_)
  have hpre : Prod.mk x ⁻¹' (r.fwd ⁻¹' (univ ×ˢ B)) = r.T x ⁻¹' B := by
    ext y; simp [SkewRealization.fwd]
  rw [← r.hT_alg x B hB]; congr 1

/-- Uniqueness in `MeasureAlgebra ν` from equality of all meet valuations `(u ⊓ e).measure`. -/
theorem eq_of_forall_inf_measure_eq {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν]
    {u v : MeasureAlgebra ν} (h : ∀ e : MeasureAlgebra ν, (u ⊓ e).measure = (v ⊓ e).measure) :
    u = v := by
  have hle : ∀ x y : MeasureAlgebra ν,
      (∀ e : MeasureAlgebra ν, (x ⊓ e).measure = (y ⊓ e).measure) → x ≤ y := fun x y hxy ↦ by
    rw [← sdiff_eq_bot_iff, ← MeasureAlgebra.measure_eq_zero_iff]
    have hmeas : x.measure = (x ⊓ y).measure + (x \ y).measure := by
      conv_lhs => rw [show x = (x ⊓ y) ⊔ (x \ y) from (sup_inf_sdiff x y).symm]
      exact MeasureAlgebra.measure_sup_of_disjoint disjoint_inf_sdiff
    have hxy' : (x ⊓ y).measure = x.measure := by
      have h1 := hxy x; simpa only [inf_idem, inf_comm] using h1.symm
    rw [hxy'] at hmeas
    have hfin : x.measure ≠ ∞ := by
      induction x using MeasureAlgebra.ind with | _ X _ =>
      rw [MeasureAlgebra.measure_mk]; exact measure_ne_top ν X
    rw [add_comm] at hmeas
    exact (ENNReal.add_left_inj hfin).mp (hmeas.symm.trans (zero_add x.measure).symm)
  exact le_antisymm (hle u v h) (hle v u fun e ↦ (h e).symm)

private lemma eq_skewProdAut_of_spec [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : MeasureAlgebraAut (μ.prod μ)} {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ}
    (hτ : Measurable τ)
    (hfst : ∀ a : MeasureAlgebra μ, R (MeasureAlgebra.fstProd μ a) = MeasureAlgebra.fstProd μ (S a))
    (hsnd : ∀ (b : MeasureAlgebra μ) (E : Set (Ω × Ω)) (hE : MeasurableSet E),
      (R (MeasureAlgebra.sndProd μ b) ⊓ MeasureAlgebra.mk (μ.prod μ) E hE).measure =
        ∫⁻ x, (τ x b ⊓
          MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E) (measurable_prodMk_left hE)).measure ∂μ) :
    R = skewProdAut S τ hτ := by
  refine eq_on_prod_of_fstProd_sndProd (fun a ↦ ?_) (fun b ↦ ?_)
  · rw [hfst a, skewProdAut_fstProd]
  · refine eq_of_forall_inf_measure_eq fun e ↦ ?_
    induction e using MeasureAlgebra.ind with | _ E hE =>
    rw [hsnd b E hE, measure_skewProdAut_sndProd_inf S τ hτ b E hE]

/-- `skewProdAut` respects `μ`-almost-everywhere equality of fiber cocycles. -/
theorem skewProdAut_congr_ae [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ₁ τ₂ : Ω → MeasureAlgebraAut μ}
    (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂) (h : τ₁ =ᵐ[μ] τ₂) :
    skewProdAut S τ₁ hτ₁ = skewProdAut S τ₂ hτ₂ := by
  refine eq_skewProdAut_of_spec hτ₂ (skewProdAut_fstProd S τ₁ hτ₁) fun b E hE ↦ ?_
  rw [measure_skewProdAut_sndProd_inf S τ₁ hτ₁ b E hE]
  refine lintegral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [hx]

/-- A constant fiber cocycle `fun _ ↦ T` yields the direct product `prodHom S T`. -/
@[simp] theorem skewProdAut_const [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S T : MeasureAlgebraAut μ) :
    skewProdAut S (fun _ ↦ T) measurable_const = prodHom S T := by
  symm
  refine eq_skewProdAut_of_spec measurable_const (prodHom_fstProd S T) fun b E hE ↦ ?_
  rw [prodHom_sndProd]
  induction (T b) using MeasureAlgebra.ind with | _ C hC =>
  have hS : MeasurableSet ((univ : Set Ω) ×ˢ C) :=
    (MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hC
  rw [MeasureAlgebra.sndProd_mk, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    Measure.prod_apply (hS.inter hE)]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ measure_slice_inter_eq μ hS hE x _ ?_)
  congr 1; ext y; simp

/-- The skew product with identity fiber cocycle equals `prodHom S 1`. -/
theorem skewProdAut_one_eq_prodHom [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : MeasureAlgebraAut μ) :
    skewProdAut S (1 : Ω → MeasureAlgebraAut μ) measurable_const = prodHom S 1 :=
  skewProdAut_const S 1

private lemma ae_eq_of_same_realization [StandardBorelSpace Ω] {μ : Measure Ω}
    {S : MeasureAlgebraAut μ} {s₁ s₂ : Ω → Ω}
    (hs₁ : MeasurePreserving s₁ μ μ) (hs₂ : MeasurePreserving s₂ μ μ)
    (h₁ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s₁ ⁻¹' A) (hs₁.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (h₂ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s₂ ⁻¹' A) (hs₂.measurable hA) = S (MeasureAlgebra.mk μ A hA)) :
    s₁ =ᵐ[μ] s₂ := by
  refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
  rw [← measure_symmDiff_eq_zero_iff,
    ← MeasureAlgebra.mk_eq_mk_iff (hA := hs₁.measurable hA) (hB := hs₂.measurable hA),
    h₁ A hA, h₂ A hA]

/-- Algebraic action of an a.e.-inverse realization `f_inv` on `MeasureAlgebra.mk`. -/
theorem inv_realization_alg {μ : Measure Ω} {S : MeasureAlgebraAut μ}
    {f f_inv : Ω → Ω} (hf : MeasurePreserving f μ μ) (hf_inv : MeasurePreserving f_inv μ μ)
    (hgf : f_inv ∘ f =ᵐ[μ] id)
    (hf_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (f ⁻¹' A) (hf.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (A : Set Ω) (hA : MeasurableSet A) :
    MeasureAlgebra.mk μ (f_inv ⁻¹' A) (hf_inv.measurable hA) =
      S⁻¹ (MeasureAlgebra.mk μ A hA) := by
  have hcomp : MeasureAlgebra.mk μ (f ⁻¹' (f_inv ⁻¹' A))
      (hf.measurable (hf_inv.measurable hA)) = MeasureAlgebra.mk μ A hA := by
    rw [MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
    simpa only [preimage_comp, preimage_id] using preimage_ae_eq_of_ae_eq hgf A
  rw [← hcomp, hf_alg (f_inv ⁻¹' A) (hf_inv.measurable hA), inv_apply_apply]

/-- Multiplication of two skew-product automorphisms in terms of a realization `(s₂, s₂_inv)` of
the second base automorphism `S₂`. -/
theorem skewProdAut_mul_of_realization [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {S₁ S₂ : MeasureAlgebraAut μ} {τ₁ τ₂ : Ω → MeasureAlgebraAut μ}
    {hτ₁ : Measurable τ₁} {hτ₂ : Measurable τ₂}
    (s₂ s₂_inv : Ω → Ω) (hs₂ : MeasurePreserving s₂ μ μ) (_hs₂_inv : MeasurePreserving s₂_inv μ μ)
    (_hleft : s₂_inv ∘ s₂ =ᵐ[μ] id) (_hright : s₂ ∘ s₂_inv =ᵐ[μ] id)
    (hs₂_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s₂ ⁻¹' A) (hs₂.measurable hA) = S₂ (MeasureAlgebra.mk μ A hA)) :
    skewProdAut S₁ τ₁ hτ₁ * skewProdAut S₂ τ₂ hτ₂ =
      skewProdAut (S₁ * S₂) (fun x ↦ τ₁ (s₂ x) * τ₂ x)
        ((hτ₁.comp hs₂.measurable).mul hτ₂) := by
  refine eq_skewProdAut_of_spec ((hτ₁.comp hs₂.measurable).mul hτ₂) (fun a ↦ ?_)
    (fun b E hE ↦ ?_)
  · rw [mul_apply, skewProdAut_fstProd, skewProdAut_fstProd, mul_apply]
  · induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [mul_apply, MeasureAlgebra.sndProd_mk]; dsimp only [skewProdAut]
    let r₁ := chooseSkewRealization S₁ τ₁ hτ₁
    let r₂ := chooseSkewRealization S₂ τ₂ hτ₂
    rw [ofMeasurePreserving_apply, ofMeasurePreserving_apply, ← MeasureAlgebra.mk_inter,
      MeasureAlgebra.measure_mk]
    have hs_ae : r₂.s =ᵐ[μ] s₂ := ae_eq_of_same_realization r₂.hs hs₂ r₂.hs_alg hs₂_alg
    have hF₁₂_meas : Measurable (r₁.fwd ∘ r₂.fwd) :=
      r₁.mp_fwd.measurable.comp r₂.mp_fwd.measurable
    have hS : MeasurableSet ((r₁.fwd ∘ r₂.fwd) ⁻¹' ((univ : Set Ω) ×ˢ B)) :=
      hF₁₂_meas ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)
    change (μ.prod μ) ((r₁.fwd ∘ r₂.fwd) ⁻¹' ((univ : Set Ω) ×ˢ B) ∩ E) = _
    rw [Measure.prod_apply (hS.inter hE)]
    refine lintegral_congr_ae (hs_ae.mono fun x hx ↦ measure_slice_inter_eq μ hS hE x _ ?_)
    have hT₁_meas : Measurable (r₁.T (s₂ x)) := r₁.hT_meas.comp measurable_prodMk_left
    have hT₂_meas : Measurable (r₂.T x) := r₂.hT_meas.comp measurable_prodMk_left
    have hpre : Prod.mk x ⁻¹' ((r₁.fwd ∘ r₂.fwd) ⁻¹' ((univ : Set Ω) ×ˢ B)) =
        r₂.T x ⁻¹' (r₁.T (s₂ x) ⁻¹' B) := by
      ext y; simp [SkewRealization.fwd, show r₂.s x = s₂ x from hx]
    have hmk_eq : MeasureAlgebra.mk μ (Prod.mk x ⁻¹' ((r₁.fwd ∘ r₂.fwd) ⁻¹' ((univ : Set Ω) ×ˢ B)))
        (measurable_prodMk_left hS) =
        MeasureAlgebra.mk μ (r₂.T x ⁻¹' (r₁.T (s₂ x) ⁻¹' B)) (hT₂_meas (hT₁_meas hB)) := by
      congr 1
    rw [hmk_eq, r₂.hT_alg x (r₁.T (s₂ x) ⁻¹' B) (hT₁_meas hB), r₁.hT_alg (s₂ x) B hB]; rfl

/-- Inversion of a skew-product automorphism in terms of a realization `(s, s_inv)` of `S`. -/
theorem skewProdAut_inv_of_realization [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ} {hτ : Measurable τ}
    (s s_inv : Ω → Ω) (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hleft : s_inv ∘ s =ᵐ[μ] id) (_hright : s ∘ s_inv =ᵐ[μ] id)
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA)) :
    (skewProdAut S τ hτ)⁻¹ =
      skewProdAut S⁻¹ (fun x ↦ (τ (s_inv x))⁻¹) (hτ.inv.comp hs_inv.measurable) := by
  refine eq_skewProdAut_of_spec (hτ.inv.comp hs_inv.measurable) (fun a ↦ ?_) (fun b E hE ↦ ?_)
  · calc (skewProdAut S τ hτ)⁻¹ (MeasureAlgebra.fstProd μ a)
        = (skewProdAut S τ hτ)⁻¹ (MeasureAlgebra.fstProd μ (S (S⁻¹ a))) := by rw [apply_inv_apply]
      _ = (skewProdAut S τ hτ)⁻¹ (skewProdAut S τ hτ (MeasureAlgebra.fstProd μ (S⁻¹ a))) := by
            rw [skewProdAut_fstProd]
      _ = MeasureAlgebra.fstProd μ (S⁻¹ a) := inv_apply_apply _ _
  · induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [MeasureAlgebra.sndProd_mk]; dsimp only [skewProdAut]
    let r := chooseSkewRealization S τ hτ
    rw [ofMeasurePreserving_symm_apply, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
    have hs_inv_ae : r.s_inv =ᵐ[μ] s_inv := ae_eq_of_same_realization r.hs_inv hs_inv
      (inv_realization_alg r.hs r.hs_inv r.hss r.hs_alg)
      (inv_realization_alg hs hs_inv hleft hs_alg)
    have hS : MeasurableSet (r.bwd ⁻¹' ((univ : Set Ω) ×ˢ B)) :=
      r.mp_bwd.measurable ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)
    change (μ.prod μ) (r.bwd ⁻¹' ((univ : Set Ω) ×ˢ B) ∩ E) = _
    rw [Measure.prod_apply (hS.inter hE)]
    refine lintegral_congr_ae (hs_inv_ae.mono fun u hu ↦ measure_slice_inter_eq μ hS hE u _ ?_)
    have hT_inv_meas : Measurable (r.T_inv (s_inv u)) :=
      r.hT_inv_meas.comp measurable_prodMk_left
    have hpre : Prod.mk u ⁻¹' (r.bwd ⁻¹' ((univ : Set Ω) ×ˢ B)) = r.T_inv (s_inv u) ⁻¹' B := by
      ext v; simp [SkewRealization.bwd, show r.s_inv u = s_inv u from hu]
    have hmk_eq : MeasureAlgebra.mk μ (Prod.mk u ⁻¹' (r.bwd ⁻¹' ((univ : Set Ω) ×ˢ B)))
        (measurable_prodMk_left hS) =
        MeasureAlgebra.mk μ (r.T_inv (s_inv u) ⁻¹' B) (hT_inv_meas hB) := by
      congr 1
    rw [hmk_eq, r.hT_inv_alg (s_inv u) B hB]; rfl

/-- Conjugation of `skewProdAut S τ hτ` by a vertical skew-product automorphism
`J = skewProdAut 1 σ hσ` in terms of a realization `(s, s_inv)` of `S`. -/
theorem skewProdAut_conj_of_realization [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ σ : Ω → MeasureAlgebraAut μ}
    {hτ : Measurable τ} {hσ : Measurable σ}
    (s s_inv : Ω → Ω) (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hleft : s_inv ∘ s =ᵐ[μ] id) (hright : s ∘ s_inv =ᵐ[μ] id)
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA)) :
    (skewProdAut 1 σ hσ)⁻¹ * skewProdAut S τ hτ * skewProdAut 1 σ hσ =
      skewProdAut S (fun x ↦ (σ (s x))⁻¹ * τ x * σ x)
        (((hσ.comp hs.measurable).inv.mul hτ).mul hσ) := by
  have hid_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ ((id : Ω → Ω) ⁻¹' A) ((MeasurePreserving.id μ).measurable hA) =
        (1 : MeasureAlgebraAut μ) (MeasureAlgebra.mk μ A hA) := fun _ _ ↦ rfl
  have hJinv : (skewProdAut 1 σ hσ)⁻¹ = skewProdAut 1 (fun x ↦ (σ x)⁻¹) hσ.inv := by
    simpa only [inv_one, id_eq] using skewProdAut_inv_of_realization
      (S := (1 : MeasureAlgebraAut μ)) (τ := σ) (hτ := hσ) id id
      (MeasurePreserving.id μ) (MeasurePreserving.id μ) EventuallyEq.rfl EventuallyEq.rfl hid_alg
  have hstep1 : (skewProdAut 1 σ hσ)⁻¹ * skewProdAut S τ hτ =
      skewProdAut S (fun x ↦ (σ (s x))⁻¹ * τ x)
        ((hσ.comp hs.measurable).inv.mul hτ) := by
    rw [hJinv]
    simpa only [one_mul] using skewProdAut_mul_of_realization (S₁ := 1) (S₂ := S)
      (τ₁ := fun x ↦ (σ x)⁻¹) (τ₂ := τ) (hτ₁ := hσ.inv) (hτ₂ := hτ)
      s s_inv hs hs_inv hleft hright hs_alg
  rw [hstep1]
  simpa only [mul_one, id_eq] using skewProdAut_mul_of_realization (S₁ := S) (S₂ := 1)
    (τ₁ := fun x ↦ (σ (s x))⁻¹ * τ x) (τ₂ := σ)
    (hτ₁ := (hσ.comp hs.measurable).inv.mul hτ) (hτ₂ := hσ)
    id id (MeasurePreserving.id μ) (MeasurePreserving.id μ)
    EventuallyEq.rfl EventuallyEq.rfl hid_alg

end SkewProdConstructor


section UniquenessAndDistance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Almost-everywhere uniqueness of fiber cocycles**: if
`skewProdAut S τ₁ hτ₁ = skewProdAut S τ₂ hτ₂`, then `τ₁ =ᵐ[μ] τ₂`. -/
theorem ae_eq_of_skewProdAut_eq [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ}
    {τ₁ τ₂ : Ω → MeasureAlgebraAut μ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    (h : skewProdAut S τ₁ hτ₁ = skewProdAut S τ₂ hτ₂) :
    τ₁ =ᵐ[μ] τ₂ := by
  let d := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  let r₁ := chooseSkewRealization S τ₁ hτ₁
  let r₂ := chooseSkewRealization S τ₂ hτ₂
  have hpt : ∀ n : ℕ, (fun x ↦ τ₁ x (d n)) =ᵐ[μ] (fun x ↦ τ₂ x (d n)) := fun n ↦ by
    let B : Set Ω := (Quotient.out (d n)).val
    have hB : MeasurableSet B := (Quotient.out (d n)).property
    have hB_mk : MeasureAlgebra.mk μ B hB = d n := Quotient.out_eq (d n)
    have hsnd_eq : skewProdAut S τ₁ hτ₁ (MeasureAlgebra.sndProd μ (d n)) =
        skewProdAut S τ₂ hτ₂ (MeasureAlgebra.sndProd μ (d n)) := by rw [h]
    rw [← hB_mk, MeasureAlgebra.sndProd_mk] at hsnd_eq
    dsimp only [skewProdAut] at hsnd_eq
    have hsd_meas : MeasurableSet
        ((r₁.fwd ⁻¹' ((univ : Set Ω) ×ˢ B)) ∆ (r₂.fwd ⁻¹' ((univ : Set Ω) ×ˢ B))) :=
      (r₁.mp_fwd.measurable
        ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)).symmDiff
        (r₂.mp_fwd.measurable ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB))
    rw [ofMeasurePreserving_apply, ofMeasurePreserving_apply, MeasureAlgebra.mk_eq_mk_iff,
      Measure.prod_apply hsd_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hsd_meas)] at hsnd_eq
    filter_upwards [hsnd_eq] with x hx
    have hnull : μ ((r₁.T x ⁻¹' B) ∆ (r₂.T x ⁻¹' B)) = 0 := by
      convert hx using 2; ext y; simp [SkewRealization.fwd, mem_symmDiff]
    rw [← hB_mk, ← r₁.hT_alg x B hB, ← r₂.hT_alg x B hB]
    exact MeasureAlgebra.mk_eq_mk_iff.mpr hnull
  filter_upwards [ae_all_iff.mpr hpt] with x hx
  ext b
  exact congrFun (hd.equalizer (τ₁ x).isometry.continuous (τ₂ x).isometry.continuous (funext hx)) b


private lemma measurable_dist_apply [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {σ₁ σ₂ : Ω → MeasureAlgebraAut μ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (b : MeasureAlgebra μ) :
    Measurable (fun x : Ω ↦ dist (σ₁ x b) (σ₂ x b)) := by
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  exact continuous_dist.measurable.comp
    (((continuous_eval b).measurable.comp hσ₁).prodMk ((continuous_eval b).measurable.comp hσ₂))

/-- $L^1$ fiber-distance identity for skew-product automorphisms evaluated on `sndProd μ b`.
-/
theorem integral_dist_skewProdAut_sndProd [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (S' : MeasureAlgebraAut μ) (σ₁ σ₂ : Ω → MeasureAlgebraAut μ)
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) (b : MeasureAlgebra μ) :
    ∫ x, dist (σ₁ x b) (σ₂ x b) ∂μ =
      dist (skewProdAut S' σ₁ hσ₁ (MeasureAlgebra.sndProd μ b))
        (skewProdAut S' σ₂ hσ₂ (MeasureAlgebra.sndProd μ b)) := by
  induction b using MeasureAlgebra.ind with | _ B hB =>
  let r₁ := chooseSkewRealization S' σ₁ hσ₁
  let r₂ := chooseSkewRealization S' σ₂ hσ₂
  rw [MeasureAlgebra.sndProd_mk]; dsimp only [skewProdAut]
  rw [ofMeasurePreserving_apply, ofMeasurePreserving_apply,
    MeasureAlgebra.dist_mk_mk (μ := μ.prod μ),
    measureReal_def, Measure.prod_apply
    ((r₁.mp_fwd.measurable ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB)).symmDiff
      (r₂.mp_fwd.measurable ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod hB))),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ dist_nonneg)
      (measurable_dist_apply hσ₁ hσ₂ _).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hslice : Prod.mk x ⁻¹' ((r₁.fwd ⁻¹' (univ ×ˢ B)) ∆ (r₂.fwd ⁻¹' (univ ×ˢ B))) =
      (r₁.T x ⁻¹' B) ∆ (r₂.T x ⁻¹' B) := by ext y; simp [SkewRealization.fwd, mem_symmDiff]
  rw [← edist_dist, ← r₁.hT_alg x B hB, ← r₂.hT_alg x B hB]
  exact (MeasureAlgebra.edist_mk_mk _ _).trans (by rw [hslice])

end UniquenessAndDistance

end MeasureAlgebraAut

end MeasureTheory

end
