module

public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Measure-Algebra Isomorphisms, Products, and Finite-Partition Matching

This module develops measure-preserving Boolean isomorphisms
`MeasureTheory.MeasureAlgebraIso μ₁ μ₂` between measure algebras of possibly distinct measure
spaces, conjugation of automorphism groups (`MeasureAlgebraIso.conjAut` and its homeomorphism
`MeasureAlgebraIso.homeomorphAut`), product and coordinate-evaluation embeddings
(`MeasureAlgebra.prodClass` and `MeasureAlgebra.evalClass`), mod-0 and measure-algebra isomorphisms
between atomless standard Borel probability spaces (including binary and countable products),
diagonal product automorphisms (`MeasureAlgebraAut.prod` and `MeasureAlgebraAut.infinitePi`) and
their continuity in the weak topology, and the finite-partition matching isomorphism theorem.

## Main declarations

- `MeasureTheory.MeasureAlgebraIso`, `MeasureTheory.MeasureAlgebraIso.ofMod0MeasureIso`,
  `MeasureTheory.MeasureAlgebraIso.conjAut`, `MeasureTheory.MeasureAlgebraIso.homeomorphAut`:
  measure-preserving Boolean isomorphisms, pullback constructor, conjugation group isomorphism, and
  weak-topology homeomorphism.
- `MeasureTheory.MeasureAlgebra.prodClass`, `MeasureTheory.MeasureAlgebra.evalClass`:
  product rectangle classes `[A ×ˢ B]` and coordinate cylinder classes `[Function.eval i ⁻¹' A]`.
- `MeasureTheory.exists_mod0MeasureIso_of_standardBorel_nullSingleton`,
  `MeasureTheory.exists_measureAlgebraIso_of_standardBorel_nullSingleton`,
  `MeasureTheory.nullSingletonClass_prod`,
  `MeasureTheory.nullSingletonClass_infinitePi`,
  `MeasureTheory.exists_measureAlgebraIso_prod`,
  `MeasureTheory.exists_measureAlgebraIso_infinitePi`:
  isomorphism of atomless standard Borel probability spaces and their binary and countable
  products.
- `MeasureTheory.MeasureAlgebraAut.prod`, `MeasureTheory.MeasureAlgebraAut.continuous_prod`,
  `MeasureTheory.MeasureAlgebraAut.infinitePi`,
  `MeasureTheory.MeasureAlgebraAut.continuous_infinitePi`:
  diagonal binary and countable product automorphisms on standard probability spaces and their
  continuity with respect to the weak topology.
- `MeasureTheory.exists_measureAlgebraIso_of_finite_measure_eq`,
  `MeasureTheory.exists_measureAlgebraIso_prod_map_eq`,
  `MeasureTheory.exists_measureAlgebraIso_infinitePi_map_eq`:
  finite-partition matching isomorphism between atomless standard probability spaces, specialized
  to binary and countable products.
- `MeasureTheory.exists_nontrivial_measureAlgebraIso_prod_unitInterval`,
  `MeasureTheory.exists_nontrivial_measureAlgebraIso_infinitePi_unitInterval`:
  `[Nontrivial]` non-vacuity witnesses on the unit interval `(unitInterval, volume)`.

## References

* S. V. Tikhonov, *On mixing actions of locally compact groups*, arXiv:2412.12352 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology unitInterval

namespace MeasureTheory

/-! ### 1. Measure-Algebra Isomorphisms and Conjugation of Automorphism Groups -/

section MeasureAlgebraIso

/-- Measure-preserving Boolean isomorphism between `MeasureTheory.MeasureAlgebra μ₁` and
`MeasureTheory.MeasureAlgebra μ₂`. -/
structure MeasureAlgebraIso {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) where
  /-- Underlying order isomorphism between the measure algebras. -/
  toOrderIso : MeasureAlgebra μ₁ ≃o MeasureAlgebra μ₂
  /-- Preservation of the measure valuation $\bar{\mu}$. -/
  measure_map : ∀ a : MeasureAlgebra μ₁, (toOrderIso a).measure = a.measure

namespace MeasureAlgebraIso

section Basic

variable {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}

/-- `MeasureTheory.MeasureAlgebraIso μ₁ μ₂` coerces to bijections between measure algebras. -/
instance instEquivLike : EquivLike (MeasureAlgebraIso μ₁ μ₂) (MeasureAlgebra μ₁)
    (MeasureAlgebra μ₂) where
  coe v := v.toOrderIso
  inv v := v.toOrderIso.symm
  left_inv v := v.toOrderIso.left_inv
  right_inv v := v.toOrderIso.right_inv
  coe_injective' v w h _ := by cases v; cases w; congr 1; exact OrderIso.ext h

/-- Elements of `MeasureTheory.MeasureAlgebraIso μ₁ μ₂` act as order isomorphisms. -/
instance instOrderIsoClass :
    OrderIsoClass (MeasureAlgebraIso μ₁ μ₂) (MeasureAlgebra μ₁) (MeasureAlgebra μ₂) where
  map_le_map_iff v := v.toOrderIso.map_rel_iff'

@[ext]
theorem ext {v w : MeasureAlgebraIso μ₁ μ₂} (h : ∀ a : MeasureAlgebra μ₁, v a = w a) : v = w :=
  DFunLike.ext v w h

/-- Definitional unfolding of coercion on `MeasureTheory.MeasureAlgebraIso`. -/
theorem coe_toOrderIso (v : MeasureAlgebraIso μ₁ μ₂) :
    (v.toOrderIso : MeasureAlgebra μ₁ → MeasureAlgebra μ₂) = v :=
  rfl

@[simp, grind =]
theorem toOrderIso_apply (v : MeasureAlgebraIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    v.toOrderIso a = v a := rfl

/-- Identity measure-algebra isomorphism on `MeasureTheory.MeasureAlgebra μ₁`. -/
def refl (μ₁ : Measure Ω₁) : MeasureAlgebraIso μ₁ μ₁ where
  toOrderIso := OrderIso.refl _
  measure_map _ := rfl

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.refl`. -/
theorem refl_def (μ₁ : Measure Ω₁) : refl μ₁ = ⟨OrderIso.refl _, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem refl_apply (a : MeasureAlgebra μ₁) : refl μ₁ a = a := rfl

/-- Inverse of a measure-algebra isomorphism `v : MeasureAlgebraIso μ₁ μ₂`. -/
def symm (v : MeasureAlgebraIso μ₁ μ₂) : MeasureAlgebraIso μ₂ μ₁ where
  toOrderIso := v.toOrderIso.symm
  measure_map b := by
    have h := v.measure_map (v.toOrderIso.symm b)
    simpa only [OrderIso.apply_symm_apply] using h.symm

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.symm`. -/
theorem symm_def (v : MeasureAlgebraIso μ₁ μ₂) : v.symm.toOrderIso = v.toOrderIso.symm := rfl

@[simp, grind =]
theorem symm_symm (v : MeasureAlgebraIso μ₁ μ₂) : v.symm.symm = v := ext fun _ ↦ rfl

@[simp, grind =]
theorem symm_apply_apply (v : MeasureAlgebraIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    v.symm (v a) = a := v.toOrderIso.symm_apply_apply a

@[simp, grind =]
theorem apply_symm_apply (v : MeasureAlgebraIso μ₁ μ₂) (b : MeasureAlgebra μ₂) :
    v (v.symm b) = b := v.toOrderIso.apply_symm_apply b

/-- Composition of measure-algebra isomorphisms `(v.trans w) a = w (v a)`. -/
def trans (v : MeasureAlgebraIso μ₁ μ₂) (w : MeasureAlgebraIso μ₂ μ₃) :
    MeasureAlgebraIso μ₁ μ₃ where
  toOrderIso := v.toOrderIso.trans w.toOrderIso
  measure_map a := by
    change (w.toOrderIso (v.toOrderIso a)).measure = a.measure
    rw [w.measure_map, v.measure_map]

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.trans`. -/
theorem trans_def (v : MeasureAlgebraIso μ₁ μ₂) (w : MeasureAlgebraIso μ₂ μ₃) :
    (v.trans w).toOrderIso = v.toOrderIso.trans w.toOrderIso := rfl

@[simp, grind =]
theorem trans_apply (v : MeasureAlgebraIso μ₁ μ₂) (w : MeasureAlgebraIso μ₂ μ₃)
    (a : MeasureAlgebra μ₁) : (v.trans w) a = w (v a) := rfl

@[simp, grind =]
theorem symm_trans (v : MeasureAlgebraIso μ₁ μ₂) (w : MeasureAlgebraIso μ₂ μ₃) :
    (v.trans w).symm = w.symm.trans v.symm := ext fun _ ↦ rfl

@[simp, grind =]
theorem symm_refl : (refl μ₁).symm = refl μ₁ := ext fun _ ↦ rfl

@[grind =] theorem map_bot (v : MeasureAlgebraIso μ₁ μ₂) : v ⊥ = ⊥ := v.toOrderIso.map_bot

@[grind =] theorem map_top (v : MeasureAlgebraIso μ₁ μ₂) : v ⊤ = ⊤ := v.toOrderIso.map_top

@[grind =] theorem map_sup (v : MeasureAlgebraIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    v (a ⊔ b) = v a ⊔ v b := v.toOrderIso.map_sup a b

@[grind =] theorem map_inf (v : MeasureAlgebraIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    v (a ⊓ b) = v a ⊓ v b := v.toOrderIso.map_inf a b

@[grind =] theorem map_compl (v : MeasureAlgebraIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    v aᶜ = (v a)ᶜ := map_compl' v a

@[grind =] theorem map_sdiff (v : MeasureAlgebraIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    v (a \ b) = v a \ v b := map_sdiff' v a b

@[grind =] theorem map_symmDiff (v : MeasureAlgebraIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) :
    v (a ∆ b) = v a ∆ v b := map_symmDiff' v a b

@[simp, grind =] theorem measure_apply (v : MeasureAlgebraIso μ₁ μ₂) (a : MeasureAlgebra μ₁) :
    (v a).measure = a.measure := v.measure_map a

@[simp, grind =] theorem dist_apply [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) (a b : MeasureAlgebra μ₁) : dist (v a) (v b) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← map_symmDiff, measure_apply]

/-- Every measure-algebra isomorphism between finite measure spaces is an isometry. -/
theorem isometry [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (v : MeasureAlgebraIso μ₁ μ₂) :
    Isometry (v : MeasureAlgebra μ₁ → MeasureAlgebra μ₂) :=
  Isometry.of_dist_eq v.dist_apply

/-- Every measure-algebra isomorphism commutes with countable suprema `MeasureAlgebra.cSup`. -/
@[simp, grind =] theorem map_cSup {ι : Type*} [Countable ι] (v : MeasureAlgebraIso μ₁ μ₂)
    (f : ι → MeasureAlgebra μ₁) :
    v (MeasureAlgebra.cSup f) = MeasureAlgebra.cSup (fun i ↦ v (f i)) := by
  have hlub : IsLUB (Set.range (fun i ↦ v (f i))) (v (MeasureAlgebra.cSup f)) := by
    have himg : (v.toOrderIso : MeasureAlgebra μ₁ → _) '' Set.range f =
        Set.range (fun i ↦ v (f i)) := by ext x; simp
    have h1 := v.toOrderIso.isLUB_image (s := Set.range f)
      (x := v.toOrderIso (MeasureAlgebra.cSup f))
    rw [OrderIso.symm_apply_apply, himg, toOrderIso_apply] at h1
    exact h1.mpr (MeasureAlgebra.isLUB_range_cSup f)
  exact hlub.unique (MeasureAlgebra.isLUB_range_cSup _)

/-- Every measure-algebra isomorphism commutes with countable infima `MeasureAlgebra.cInf`. -/
@[simp, grind =] theorem map_cInf {ι : Type*} [Countable ι] (v : MeasureAlgebraIso μ₁ μ₂)
    (f : ι → MeasureAlgebra μ₁) :
    v (MeasureAlgebra.cInf f) = MeasureAlgebra.cInf (fun i ↦ v (f i)) := by
  have hglb : IsGLB (Set.range (fun i ↦ v (f i))) (v (MeasureAlgebra.cInf f)) := by
    have himg : (v.toOrderIso : MeasureAlgebra μ₁ → _) '' Set.range f =
        Set.range (fun i ↦ v (f i)) := by ext x; simp
    have h1 := v.toOrderIso.isGLB_image (s := Set.range f)
      (x := v.toOrderIso (MeasureAlgebra.cInf f))
    rw [OrderIso.symm_apply_apply, himg, toOrderIso_apply] at h1
    exact h1.mpr (MeasureAlgebra.isGLB_range_cInf f)
  exact hglb.unique (MeasureAlgebra.isGLB_range_cInf _)

/-- Pullback measure-algebra isomorphism induced by a mod-zero measure isomorphism
`e : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂`, sending `[B] ↦ [e.toFun ⁻¹' B]` with inverse
`[A] ↦ [e.invFun ⁻¹' A]`. -/
def ofMod0MeasureIso (e : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂) : MeasureAlgebraIso μ₂ μ₁ where
  toOrderIso :=
    { toFun := Quotient.map
        (fun B ↦ ⟨e.toFun ⁻¹' B.val, e.measurable_toFun B.property⟩) fun A B h ↦ by
        change μ₁ ((e.toFun ⁻¹' A.val) ∆ (e.toFun ⁻¹' B.val)) = 0
        rw [← preimage_symmDiff,
          e.measurePreserving.measure_preimage (A.property.symmDiff B.property).nullMeasurableSet]
        exact h
      invFun := Quotient.map
          (fun A ↦ ⟨e.invFun ⁻¹' A.val, e.measurable_invFun A.property⟩) fun A B h ↦ by
        change μ₂ ((e.invFun ⁻¹' A.val) ∆ (e.invFun ⁻¹' B.val)) = 0
        rw [← preimage_symmDiff,
          e.measurePreserving_invFun.measure_preimage
              (A.property.symmDiff B.property).nullMeasurableSet]
        exact h
      left_inv := Quotient.ind fun B ↦ Quotient.sound <| by
        change μ₂ ((e.invFun ⁻¹' (e.toFun ⁻¹' B.val)) ∆ B.val) = 0
        rw [measure_symmDiff_eq_zero_iff]; filter_upwards [e.right_inv_ae] with y hy
        simp only [mem_preimage]; rw [hy, id_eq]
      right_inv := Quotient.ind fun A ↦ Quotient.sound <| by
        change μ₁ ((e.toFun ⁻¹' (e.invFun ⁻¹' A.val)) ∆ A.val) = 0
        rw [measure_symmDiff_eq_zero_iff]; filter_upwards [e.left_inv_ae] with x hx
        simp only [mem_preimage]; rw [hx, id_eq]
      map_rel_iff' := by
        intro q₁ q₂
        induction q₁ using Quotient.ind with | _ A =>
        induction q₂ using Quotient.ind with | _ B =>
        change μ₁ ((e.toFun ⁻¹' A.val) \ (e.toFun ⁻¹' B.val)) = 0 ↔ μ₂ (A.val \ B.val) = 0
        rw [← preimage_sdiff,
          e.measurePreserving.measure_preimage (A.property.diff B.property).nullMeasurableSet] }
  measure_map := by
    intro q
    induction q using MeasureAlgebra.ind with | _ B hB =>
    change (MeasureAlgebra.mk μ₁ (e.toFun ⁻¹' B) (e.measurable_toFun hB)).measure =
      (MeasureAlgebra.mk μ₂ B hB).measure
    rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
      e.measurePreserving.measure_preimage hB.nullMeasurableSet]

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.ofMod0MeasureIso`. -/
theorem ofMod0MeasureIso_def (e : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂)
    (B : Set Ω₂) (hB : MeasurableSet B) :
    ofMod0MeasureIso e (MeasureAlgebra.mk μ₂ B hB) =
      MeasureAlgebra.mk μ₁ (e.toFun ⁻¹' B) (e.measurable_toFun hB) := rfl

@[simp, grind =] theorem ofMod0MeasureIso_apply (e : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂)
    (B : Set Ω₂) (hB : MeasurableSet B) :
    ofMod0MeasureIso e (MeasureAlgebra.mk μ₂ B hB) =
      MeasureAlgebra.mk μ₁ (e.toFun ⁻¹' B) (e.measurable_toFun hB) := rfl

@[simp, grind =] theorem ofMod0MeasureIso_symm_apply (e : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂)
    (A : Set Ω₁) (hA : MeasurableSet A) :
    (ofMod0MeasureIso e).symm (MeasureAlgebra.mk μ₁ A hA) =
      MeasureAlgebra.mk μ₂ (e.invFun ⁻¹' A) (e.measurable_invFun hA) := rfl

/-- Group isomorphism `MeasureAlgebraAut μ₁ ≃* MeasureAlgebraAut μ₂` induced by conjugation
`(v.conjAut Φ) b = v (Φ (v.symm b))`. -/
def conjAut (v : MeasureAlgebraIso μ₁ μ₂) :
    MeasureAlgebraAut μ₁ ≃* MeasureAlgebraAut μ₂ where
  toFun Φ :=
    { toOrderIso := (v.toOrderIso.symm.trans Φ.toOrderIso).trans v.toOrderIso
      measure_map b := by
        change (v (Φ (v.symm b))).measure = b.measure
        rw [v.measure_apply, Φ.measure_apply, v.symm.measure_apply] }
  invFun Ψ :=
    { toOrderIso := (v.toOrderIso.trans Ψ.toOrderIso).trans v.toOrderIso.symm
      measure_map a := by
        change (v.symm (Ψ (v a))).measure = a.measure
        rw [v.symm.measure_apply, Ψ.measure_apply, v.measure_apply] }
  left_inv Φ := by ext a; change v.symm (v (Φ (v.symm (v a)))) = Φ a; simp
  right_inv Ψ := by ext b; change v (v.symm (Ψ (v (v.symm b)))) = Ψ b; simp
  map_mul' Φ₁ Φ₂ := by
    ext b; change v (Φ₂ (Φ₁ (v.symm b))) = v (Φ₂ (v.symm (v (Φ₁ (v.symm b))))); simp

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.conjAut`. -/
theorem conjAut_def (v : MeasureAlgebraIso μ₁ μ₂) (Φ : MeasureAlgebraAut μ₁)
    (b : MeasureAlgebra μ₂) : v.conjAut Φ b = v (Φ (v.symm b)) := rfl

@[simp, grind =] theorem conjAut_apply (v : MeasureAlgebraIso μ₁ μ₂) (Φ : MeasureAlgebraAut μ₁)
    (b : MeasureAlgebra μ₂) : v.conjAut Φ b = v (Φ (v.symm b)) := rfl

@[simp, grind =] theorem conjAut_symm_apply (v : MeasureAlgebraIso μ₁ μ₂)
    (Ψ : MeasureAlgebraAut μ₂) (a : MeasureAlgebra μ₁) :
    v.conjAut.symm Ψ a = v.symm (Ψ (v a)) := rfl

@[simp, grind =] theorem conjAut_refl (Φ : MeasureAlgebraAut μ₁) :
    (refl μ₁).conjAut Φ = Φ := MeasureAlgebraAut.ext fun _ ↦ rfl

@[simp, grind =] theorem conjAut_trans (v : MeasureAlgebraIso μ₁ μ₂)
    (w : MeasureAlgebraIso μ₂ μ₃) (Φ : MeasureAlgebraAut μ₁) :
    (v.trans w).conjAut Φ = w.conjAut (v.conjAut Φ) := MeasureAlgebraAut.ext fun _ ↦ rfl

/-- When `μ₁ = μ₂`, viewing a self-isomorphism `v : MeasureAlgebraIso μ₁ μ₁` as an element of
`MeasureAlgebraAut μ₁` identifies `v.conjAut Φ` with `v⁻¹ * Φ * v` under pullback multiplication. -/
theorem conjAut_eq_inv_mul_mul (v : MeasureAlgebraIso μ₁ μ₁) (Φ : MeasureAlgebraAut μ₁) :
    v.conjAut Φ =
      (⟨v.toOrderIso, v.measure_map⟩ : MeasureAlgebraAut μ₁)⁻¹ * Φ *
        ⟨v.toOrderIso, v.measure_map⟩ := by ext a; rfl

/-- Conjugation by a measure-algebra isomorphism is continuous with respect to the weak
topologies on `MeasureAlgebraAut μ₁` and `MeasureAlgebraAut μ₂`. -/
@[fun_prop] theorem continuous_conjAut [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) : Continuous v.conjAut := by
  rw [MeasureAlgebraAut.continuous_iff_forall_eval]; intro b
  exact v.isometry.continuous.comp (MeasureAlgebraAut.continuous_eval (v.symm b))

/-- Topological homeomorphism `MeasureAlgebraAut μ₁ ≃ₜ MeasureAlgebraAut μ₂` induced by
conjugation `v.conjAut`. -/
noncomputable def homeomorphAut [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) : MeasureAlgebraAut μ₁ ≃ₜ MeasureAlgebraAut μ₂ where
  toEquiv := v.conjAut.toEquiv
  continuous_toFun := v.continuous_conjAut
  continuous_invFun := v.symm.continuous_conjAut

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraIso.homeomorphAut`. -/
theorem homeomorphAut_def [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) (Φ : MeasureAlgebraAut μ₁) :
    v.homeomorphAut Φ = v.conjAut Φ := rfl

@[simp, grind =] theorem homeomorphAut_apply [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) (Φ : MeasureAlgebraAut μ₁) :
    v.homeomorphAut Φ = v.conjAut Φ := rfl

@[simp, grind =] theorem homeomorphAut_symm_apply [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (v : MeasureAlgebraIso μ₁ μ₂) (Ψ : MeasureAlgebraAut μ₂) :
    v.homeomorphAut.symm Ψ = v.conjAut.symm Ψ := rfl

end Basic

end MeasureAlgebraIso

end MeasureAlgebraIso

/-! ### 2. Product Classes, Coordinate Classes, and Atomless Standard Borel Isomorphisms -/

section ProductClassesAndAtomlessIso

namespace MeasureAlgebra

section ProdClass

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- Product class `[A ×ˢ B]` in `MeasureAlgebra (μ₁.prod μ₂)` for classes `a = [A]` and
`b = [B]`. -/
noncomputable def prodClass [SFinite μ₂] (a : MeasureAlgebra μ₁) (b : MeasureAlgebra μ₂) :
    MeasureAlgebra (μ₁.prod μ₂) :=
  Quotient.map₂ (fun A B ↦ ⟨A.val ×ˢ B.val, A.property.prod B.property⟩) (fun A₁ A₂ hA B₁ B₂ hB ↦ by
    change (μ₁.prod μ₂) ((A₁.val ×ˢ B₁.val) ∆ (A₂.val ×ˢ B₂.val)) = 0
    have hsub : (A₁.val ×ˢ B₁.val) ∆ (A₂.val ×ˢ B₂.val) ⊆
        ((A₁.val ∆ A₂.val) ×ˢ univ) ∪ (univ ×ˢ (B₁.val ∆ B₂.val)) := by
      rintro ⟨x, y⟩ (⟨⟨hx₁, hy₁⟩, h₂⟩ | ⟨⟨hx₂, hy₂⟩, h₁⟩)
      · by_cases hx₂ : x ∈ A₂.val
        · exact Or.inr ⟨mem_univ x, Or.inl ⟨hy₁, fun hy₂ ↦ h₂ ⟨hx₂, hy₂⟩⟩⟩
        · exact Or.inl ⟨Or.inl ⟨hx₁, hx₂⟩, mem_univ y⟩
      · by_cases hx₁ : x ∈ A₁.val
        · exact Or.inr ⟨mem_univ x, Or.inr ⟨hy₂, fun hy₁ ↦ h₁ ⟨hx₁, hy₁⟩⟩⟩
        · exact Or.inl ⟨Or.inr ⟨hx₂, hx₁⟩, mem_univ y⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hA, zero_mul]
    · rw [Measure.prod_prod, hB, mul_zero]) a b

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.prodClass` on measurable sets. -/
theorem prodClass_def [SFinite μ₂] (A : Set Ω₁) (hA : MeasurableSet A) (B : Set Ω₂)
    (hB : MeasurableSet B) :
    prodClass (MeasureAlgebra.mk μ₁ A hA) (MeasureAlgebra.mk μ₂ B hB) =
      MeasureAlgebra.mk (μ₁.prod μ₂) (A ×ˢ B) (hA.prod hB) := rfl

@[simp, grind =] theorem prodClass_mk [SFinite μ₂] (A : Set Ω₁) (hA : MeasurableSet A)
    (B : Set Ω₂) (hB : MeasurableSet B) :
    prodClass (MeasureAlgebra.mk μ₁ A hA) (MeasureAlgebra.mk μ₂ B hB) =
      MeasureAlgebra.mk (μ₁.prod μ₂) (A ×ˢ B) (hA.prod hB) := rfl

@[simp, grind =] theorem measure_prodClass [SFinite μ₂] (a : MeasureAlgebra μ₁)
    (b : MeasureAlgebra μ₂) : (prodClass a b).measure = a.measure * b.measure := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  simp [Measure.prod_prod]

@[simp, grind =] theorem prodClass_inf [SFinite μ₂] (a₁ a₂ : MeasureAlgebra μ₁)
    (b₁ b₂ : MeasureAlgebra μ₂) :
    prodClass (a₁ ⊓ a₂) (b₁ ⊓ b₂) = prodClass a₁ b₁ ⊓ prodClass a₂ b₂ := by
  induction a₁ using MeasureAlgebra.ind; induction a₂ using MeasureAlgebra.ind
  induction b₁ using MeasureAlgebra.ind; induction b₂ using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_inter, prodClass_mk]; congr 1; exact Set.prod_inter_prod.symm

@[simp, grind =] theorem prodClass_bot_left [SFinite μ₂] (b : MeasureAlgebra μ₂) :
    prodClass (⊥ : MeasureAlgebra μ₁) b = ⊥ := by
  induction b using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_empty μ₁, prodClass_mk, MeasureAlgebra.mk_eq_bot_iff, empty_prod,
    measure_empty]

@[simp, grind =] theorem prodClass_bot_right [SFinite μ₂] (a : MeasureAlgebra μ₁) :
    prodClass a (⊥ : MeasureAlgebra μ₂) = ⊥ := by
  induction a using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_empty μ₂, prodClass_mk, MeasureAlgebra.mk_eq_bot_iff, prod_empty,
    measure_empty]

@[simp, grind =] theorem prodClass_top_top [SFinite μ₂] :
    prodClass (⊤ : MeasureAlgebra μ₁) (⊤ : MeasureAlgebra μ₂) = ⊤ := by
  rw [← MeasureAlgebra.mk_univ μ₁, ← MeasureAlgebra.mk_univ μ₂, prodClass_mk,
    ← MeasureAlgebra.mk_univ]
  congr 1; exact univ_prod_univ

/-- Monotonicity of `MeasureAlgebra.prodClass` in both arguments. -/
theorem prodClass_mono [SFinite μ₂] {a₁ a₂ : MeasureAlgebra μ₁} {b₁ b₂ : MeasureAlgebra μ₂}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : prodClass a₁ b₁ ≤ prodClass a₂ b₂ := by
  rw [← inf_eq_left] at ha hb ⊢; rw [← prodClass_inf, ha, hb]

@[simp, grind =] theorem prodClass_sup_left [SFinite μ₂] (a₁ a₂ : MeasureAlgebra μ₁)
    (b : MeasureAlgebra μ₂) : prodClass (a₁ ⊔ a₂) b = prodClass a₁ b ⊔ prodClass a₂ b := by
  induction a₁ using MeasureAlgebra.ind; induction a₂ using MeasureAlgebra.ind
  induction b using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_union, prodClass_mk]; congr 1; exact Set.union_prod

@[simp, grind =] theorem prodClass_sup_right [SFinite μ₂] (a : MeasureAlgebra μ₁)
    (b₁ b₂ : MeasureAlgebra μ₂) : prodClass a (b₁ ⊔ b₂) = prodClass a b₁ ⊔ prodClass a b₂ := by
  induction a using MeasureAlgebra.ind; induction b₁ using MeasureAlgebra.ind
  induction b₂ using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_union, prodClass_mk]; congr 1; exact Set.prod_union

@[simp, grind =] theorem prodClass_compl_top [SFinite μ₂] (a : MeasureAlgebra μ₁) :
    prodClass aᶜ (⊤ : MeasureAlgebra μ₂) = (prodClass a (⊤ : MeasureAlgebra μ₂))ᶜ := by
  induction a using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_compl, ← MeasureAlgebra.mk_univ μ₂, prodClass_mk, prodClass_mk,
    ← MeasureAlgebra.mk_compl]
  congr 1; ext ⟨x, y⟩; simp

@[simp, grind =] theorem prodClass_top_compl [SFinite μ₂] (b : MeasureAlgebra μ₂) :
    prodClass (⊤ : MeasureAlgebra μ₁) bᶜ = (prodClass (⊤ : MeasureAlgebra μ₁) b)ᶜ := by
  induction b using MeasureAlgebra.ind
  rw [← MeasureAlgebra.mk_compl, ← MeasureAlgebra.mk_univ μ₁, prodClass_mk, prodClass_mk,
    ← MeasureAlgebra.mk_compl]
  congr 1; ext ⟨x, y⟩; simp

end ProdClass

section EvalClass

variable {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Coordinate evaluation embedding `[A] ↦ [Function.eval i ⁻¹' A]` from `MeasureAlgebra μ` into
`MeasureAlgebra (Measure.infinitePi (fun _ : ι ↦ μ))`. -/
noncomputable def evalClass (i : ι) (a : MeasureAlgebra μ) :
    MeasureAlgebra (Measure.infinitePi (fun _ : ι ↦ μ)) :=
  Quotient.map (fun A ↦ ⟨Function.eval i ⁻¹' A.val, measurable_pi_apply i A.property⟩)
      (fun A B h ↦ by
    change Measure.infinitePi (fun _ : ι ↦ μ)
      ((Function.eval i ⁻¹' A.val) ∆ (Function.eval i ⁻¹' B.val)) = 0
    rw [← preimage_symmDiff,
      (measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i).measure_preimage
        (A.property.symmDiff B.property).nullMeasurableSet]
    exact h) a

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.evalClass` on measurable sets. -/
theorem evalClass_def (i : ι) (A : Set Ω) (hA : MeasurableSet A) :
    evalClass (ι := ι) μ i (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ))
        (Function.eval i ⁻¹' A) (measurable_pi_apply i hA) := rfl

@[simp, grind =] theorem evalClass_mk (i : ι) (A : Set Ω) (hA : MeasurableSet A) :
    evalClass (ι := ι) μ i (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ))
        (Function.eval i ⁻¹' A) (measurable_pi_apply i hA) := rfl

@[simp, grind =] theorem measure_evalClass (i : ι) (a : MeasureAlgebra μ) :
    (evalClass (ι := ι) μ i a).measure = a.measure := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [evalClass_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
    (measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i).measure_preimage hA.nullMeasurableSet]

@[simp, grind =] theorem evalClass_inf (i : ι) (a b : MeasureAlgebra μ) :
    evalClass (ι := ι) μ i (a ⊓ b) = evalClass μ i a ⊓ evalClass μ i b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_inter, evalClass_mk]; rfl

@[simp, grind =] theorem evalClass_sup (i : ι) (a b : MeasureAlgebra μ) :
    evalClass (ι := ι) μ i (a ⊔ b) = evalClass μ i a ⊔ evalClass μ i b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_union, evalClass_mk]; rfl

@[simp, grind =] theorem evalClass_compl (i : ι) (a : MeasureAlgebra μ) :
    evalClass (ι := ι) μ i aᶜ = (evalClass μ i a)ᶜ := by
  induction a using MeasureAlgebra.ind; simp only [← MeasureAlgebra.mk_compl, evalClass_mk]; rfl

@[simp, grind =] theorem evalClass_sdiff (i : ι) (a b : MeasureAlgebra μ) :
    evalClass (ι := ι) μ i (a \ b) = evalClass μ i a \ evalClass μ i b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_sdiff, evalClass_mk]; rfl

@[simp, grind =] theorem evalClass_symmDiff (i : ι) (a b : MeasureAlgebra μ) :
    evalClass (ι := ι) μ i (a ∆ b) = evalClass μ i a ∆ evalClass μ i b := by
  induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind
  simp only [← MeasureAlgebra.mk_symmDiff, evalClass_mk]; congr 1

@[simp, grind =] theorem evalClass_bot (i : ι) : evalClass (ι := ι) μ i ⊥ = ⊥ := by
  rw [← MeasureAlgebra.mk_empty μ, evalClass_mk, ← MeasureAlgebra.mk_empty]
  simp only [preimage_empty]

@[simp, grind =] theorem evalClass_top (i : ι) : evalClass (ι := ι) μ i ⊤ = ⊤ := by
  rw [← MeasureAlgebra.mk_univ μ, evalClass_mk, ← MeasureAlgebra.mk_univ]
  simp only [preimage_univ]

end EvalClass

end MeasureAlgebra

section AtomlessStandardBorelIso

/-- Any two atomless standard Borel probability spaces admit a mod-zero measure isomorphism
`TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂`. -/
theorem exists_mod0MeasureIso_of_standardBorel_nullSingleton {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂] :
    Nonempty (TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := μ₁.exists_mpModNull_equiv_unitInterval
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := μ₂.exists_mpModNull_equiv_unitInterval
  let e₁ : TauCeti.Mod0MeasureIso Ω₁ I μ₁ (volume : Measure I) :=
    ⟨f₁, g₁, hf₁.measurable, hg₁.measurable, hf₁.map_eq, hg₁.map_eq, hgf₁, hfg₁⟩
  let e₂ : TauCeti.Mod0MeasureIso Ω₂ I μ₂ (volume : Measure I) :=
    ⟨f₂, g₂, hf₂.measurable, hg₂.measurable, hf₂.map_eq, hg₂.map_eq, hgf₂, hfg₂⟩
  exact ⟨e₁.trans e₂.symm⟩

/-- Any two atomless standard Borel probability spaces have isomorphic measure algebras. -/
theorem exists_measureAlgebraIso_of_standardBorel_nullSingleton {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂] :
    Nonempty (MeasureAlgebraIso μ₁ μ₂) := by
  obtain ⟨e⟩ := exists_mod0MeasureIso_of_standardBorel_nullSingleton μ₂ μ₁
  exact ⟨MeasureAlgebraIso.ofMod0MeasureIso e⟩

/-- The binary product of a `NullSingletonClass` measure `μ₁` with any measure `μ₂` has null
singletons. -/
theorem nullSingletonClass_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [NullSingletonClass μ₁] :
    NullSingletonClass (μ₁.prod μ₂) :=
  Measure.prod.instNullSingletonClass_fst

/-- The infinite product of a `NullSingletonClass` probability measure over a nonempty index type
has null singletons. -/
theorem nullSingletonClass_infinitePi {ι Ω : Type*} [Nonempty ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    NullSingletonClass (Measure.infinitePi (fun _ : ι ↦ μ)) where
  measure_singleton f := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsub : ({f} : Set (ι → Ω)) ⊆ Function.eval i₀ ⁻¹' {f i₀} := fun g hg ↦ by
      simp only [mem_singleton_iff] at hg; simp [hg]
    refine measure_mono_null hsub ?_
    rw [(measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i₀).measure_preimage
      (measurableSet_singleton (f i₀)).nullMeasurableSet]
    exact measure_singleton (f i₀)

/-- Every atomless standard Borel probability space has measure algebra isomorphic to that of its
binary self-product. -/
theorem exists_measureAlgebraIso_prod {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Nonempty (MeasureAlgebraIso μ (μ.prod μ)) := by
  have := nullSingletonClass_prod μ μ
  exact exists_measureAlgebraIso_of_standardBorel_nullSingleton μ (μ.prod μ)

/-- Every atomless standard Borel probability space has measure algebra isomorphic to that of its
countable nonempty self-product. -/
theorem exists_measureAlgebraIso_infinitePi {ι Ω : Type*} [Countable ι] [Nonempty ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Nonempty (MeasureAlgebraIso μ (Measure.infinitePi (fun _ : ι ↦ μ))) := by
  have := nullSingletonClass_infinitePi (ι := ι) μ
  exact exists_measureAlgebraIso_of_standardBorel_nullSingleton μ
    (Measure.infinitePi (fun _ : ι ↦ μ))

end AtomlessStandardBorelIso

end ProductClassesAndAtomlessIso

/-! ### 3. Diagonal Products of Measure-Algebra Automorphisms and Weak Continuity -/

section DiagonalProducts

section ContinuousOfGeneratingPiSystem

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma dist_sup_le_ma [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊔ b₁) (a₂ ⊔ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have hsub : (a₁ ⊔ b₁) ∆ (a₂ ⊔ b₂) ≤ (a₁ ∆ a₂) ⊔ (b₁ ∆ b₂) := by
    rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
    refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
    · exact (le_symmDiff_sup_right a₁ a₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_right b₁ b₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
    · exact (le_symmDiff_sup_left a₁ a₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_left b₁ b₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  have h1 := MeasureAlgebra.measure_mono hsub
  have h2 : ((a₁ ∆ a₂) ⊔ (b₁ ∆ b₂)).measure ≤ (a₁ ∆ a₂).measure + (b₁ ∆ b₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (a₁ ∆ a₂) (b₁ ∆ b₂)).le
  have hf1 : (a₁ ∆ a₂).measure ≠ ∞ := by
    induction a₁ ∆ a₂ using MeasureAlgebra.ind
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ _
  have hf2 : (b₁ ∆ b₂).measure ≠ ∞ := by
    induction b₁ ∆ b₂ using MeasureAlgebra.ind
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ _
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

private lemma dist_compl_eq_ma [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    dist aᶜ bᶜ = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, compl_symmDiff_compl]

private lemma dist_inf_le_ma [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊓ b₁) (a₂ ⊓ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  calc dist (a₁ ⊓ b₁) (a₂ ⊓ b₂)
      = dist (a₁ ⊓ b₁)ᶜ (a₂ ⊓ b₂)ᶜ := (dist_compl_eq_ma _ _).symm
    _ = dist (a₁ᶜ ⊔ b₁ᶜ) (a₂ᶜ ⊔ b₂ᶜ) := by rw [compl_inf, compl_inf]
    _ ≤ dist a₁ᶜ a₂ᶜ + dist b₁ᶜ b₂ᶜ := dist_sup_le_ma _ _ _ _
    _ = dist a₁ a₂ + dist b₁ b₂ := by rw [dist_compl_eq_ma, dist_compl_eq_ma]

private lemma continuous_inf_ma [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊓ p.2) := by
  rw [Metric.continuous_iff]; rintro ⟨u, v⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨u', v'⟩ h ↦ ?_⟩
  calc dist (u' ⊓ v') (u ⊓ v) ≤ dist u' u + dist v' v := dist_inf_le_ma _ _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

private lemma continuous_sup_ma [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊔ p.2) := by
  rw [Metric.continuous_iff]; rintro ⟨u, v⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨u', v'⟩ h ↦ ?_⟩
  calc dist (u' ⊔ v') (u ⊔ v) ≤ dist u' u + dist v' v := dist_sup_le_ma _ _ _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

private lemma tendsto_biUnion_measureAlgebra [IsFiniteMeasure μ] {g : ℕ → Set Ω}
    (hg : ∀ n, MeasurableSet (g n)) :
    Tendsto (fun N : ℕ ↦ MeasureAlgebra.mk μ (⋃ n < N, g n)
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n))
      atTop (𝓝 (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hg))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdiff : ∀ N : ℕ,
      dist (MeasureAlgebra.mk μ (⋃ n < N, g n)
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n))
        (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hg)) =
      (μ ((⋃ n, g n) \ (⋃ n < N, g n))).toReal := fun N ↦ by
    rw [MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
    congr 2
    rw [symmDiff_comm, symmDiff_of_ge (iUnion₂_subset fun n _ ↦ subset_iUnion g n)]
  simp_rw [hdiff]
  have hanti : Antitone (fun N : ℕ ↦ (⋃ n, g n) \ (⋃ n < N, g n)) := fun M N hMN ↦
    sdiff_subset_sdiff Subset.rfl (iUnion₂_mono' fun n hn ↦ ⟨n, hn.trans_le hMN, Subset.rfl⟩)
  have hinter : (⋂ N : ℕ, (⋃ n, g n) \ (⋃ n < N, g n)) = ∅ := by
    ext x; simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false]
    rintro h; obtain ⟨n, hn⟩ := (h 0).1; exact (h (n + 1)).2 ⟨n, Nat.lt_succ_self n, hn⟩
  have htend_enn : Tendsto (fun N : ℕ ↦ μ ((⋃ n, g n) \ (⋃ n < N, g n))) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun N ↦ ((MeasurableSet.iUnion hg).diff
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hg n)).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at ht
  simpa [Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn

/-- Continuity of a map `F : X → MeasureAlgebraAut μ` holds as soon as `x ↦ F x [s]` is continuous
for every `s` in a generating π-system `C`. -/
private theorem continuous_measureAlgebraAut_of_generateFrom_piSystem [IsFiniteMeasure μ]
    {X : Type*} [TopologicalSpace X] {F : X → MeasureAlgebraAut μ}
    {C : Set (Set Ω)} (hgen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (hC : ∀ s ∈ C, ∀ (hs : MeasurableSet s),
      Continuous (fun x ↦ F x (MeasureAlgebra.mk μ s hs))) : Continuous F := by
  rw [MeasureAlgebraAut.continuous_iff_forall_eval]; intro a
  induction a using MeasureAlgebra.ind with | _ A hA =>
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ A hA
  · simp only [MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot]; exact continuous_const
  · intro s hs; exact hC s hs (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs)
  · intro s hs ih
    have hcomp : (fun x ↦ F x (MeasureAlgebra.mk μ sᶜ hs.compl)) =
        fun x ↦ (F x (MeasureAlgebra.mk μ s hs))ᶜ := by
      ext x; rw [MeasureAlgebra.mk_compl, MeasureAlgebraAut.map_compl]
    rw [hcomp]; exact (Isometry.of_dist_eq dist_compl_eq_ma).continuous.comp ih
  · intro g _ hgm ih
    have hfin : ∀ N : ℕ, Continuous (fun x ↦ F x (MeasureAlgebra.mk μ (⋃ n < N, g n)
        (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))) := by
      intro N; induction N with
      | zero =>
        have hemp : (⋃ n < 0, g n) = ∅ := by simp
        simp only [hemp, MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot]; exact continuous_const
      | succ N ihN =>
        have hstep : (⋃ n < N + 1, g n) = (⋃ n < N, g n) ∪ g N := by
          ext ω; simp only [mem_iUnion, mem_union, Nat.lt_succ_iff]
          exact ⟨fun ⟨n, hn, hω⟩ ↦ hn.lt_or_eq.elim (fun hlt ↦ Or.inl ⟨n, hlt, hω⟩)
              (fun heq ↦ Or.inr (heq ▸ hω)),
            fun h ↦ h.elim (fun ⟨n, hn, hω⟩ ↦ ⟨n, hn.le, hω⟩) (fun hω ↦ ⟨N, le_rfl, hω⟩)⟩
        have hfeq : (fun x ↦ F x (MeasureAlgebra.mk μ (⋃ n < N + 1, g n)
            (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))) =
            fun x ↦ F x (MeasureAlgebra.mk μ (⋃ n < N, g n)
                (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)) ⊔
              F x (MeasureAlgebra.mk μ (g N) (hgm N)) := by
          ext x; rw [← MeasureAlgebraAut.map_sup, ← MeasureAlgebra.mk_union]; simp_rw [hstep]
        rw [hfeq]; exact continuous_sup_ma.comp (ihN.prodMk (ih N))
    rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have ht := Metric.tendsto_nhds.mp
      (tendsto_biUnion_measureAlgebra (μ := μ) hgm) (ε / 3) (by positivity)
    rw [eventually_atTop] at ht; obtain ⟨N, hN⟩ := ht; have hN0 := hN N le_rfl
    have hcontN := Metric.tendsto_nhds.mp ((hfin N).continuousAt (x := x₀)) (ε / 3) (by positivity)
    filter_upwards [hcontN] with x hx
    calc dist (F x (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm)))
          (F x₀ (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm)))
        ≤ dist (F x (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm)))
            (F x (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))) +
          dist (F x (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)))
            (F x₀ (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))) +
          dist (F x₀ (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)))
            (F x₀ (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm))) :=
          dist_triangle4 _ _ _ _
      _ = dist (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm))
            (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)) +
          dist (F x (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)))
            (F x₀ (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))) +
          dist (MeasureAlgebra.mk μ (⋃ n < N, g n)
              (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n))
            (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm)) := by
          rw [(F x).dist_apply, (F x₀).dist_apply]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have hN0' : dist (MeasureAlgebra.mk μ (⋃ n, g n) (MeasurableSet.iUnion hgm))
              (MeasureAlgebra.mk μ (⋃ n < N, g n)
                (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hgm n)) < ε / 3 := by
            rwa [dist_comm]
          exact add_lt_add (add_lt_add hN0' hx) hN0
      _ = ε := by ring

/-- Two measure-algebra automorphisms that agree on every element of a generating π-system `C` are
equal. -/
private theorem measureAlgebraAut_ext_of_generateFrom_piSystem
    {Φ Ψ : MeasureAlgebraAut μ} {C : Set (Set Ω)}
    (hgen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (hC : ∀ s ∈ C, ∀ (hs : MeasurableSet s),
      Φ (MeasureAlgebra.mk μ s hs) = Ψ (MeasureAlgebra.mk μ s hs)) : Φ = Ψ := by
  ext a; induction a using MeasureAlgebra.ind with | _ A hA =>
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ A hA
  · simp only [MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot]
  · intro s hs; exact hC s hs (hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs)
  · intro s hs ih; rw [MeasureAlgebra.mk_compl, MeasureAlgebraAut.map_compl,
      MeasureAlgebraAut.map_compl, ih]
  · intro g _ hgm ih
    have heq : MeasureAlgebra.mk μ (⋃ i, g i) (.iUnion hgm) =
        MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (g i) (hgm i)) :=
      (MeasureAlgebra.cSup_mk g hgm).symm
    rw [heq, MeasureAlgebraAut.map_cSup, MeasureAlgebraAut.map_cSup]
    exact congrArg MeasureAlgebra.cSup (funext ih)

end ContinuousOfGeneratingPiSystem

namespace MeasureAlgebraAut

section BinaryProduct

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Diagonal binary product `Φ.prod Ψ : MeasureAlgebraAut (μ₁.prod μ₂)` of measure-algebra
automorphisms on standard probability spaces. -/
noncomputable def prod (Φ : MeasureAlgebraAut μ₁) (Ψ : MeasureAlgebraAut μ₂) :
    MeasureAlgebraAut (μ₁.prod μ₂) :=
  have : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure μ₁
  have : Nonempty Ω₂ := nonempty_of_isProbabilityMeasure μ₂
  let hΦ := Φ.exists_measurePreserving_realization
  let hΨ := Ψ.exists_measurePreserving_realization
  let T₁ := Classical.choose hΦ
  let S₁ := Classical.choose (Classical.choose_spec hΦ)
  let hT₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hΦ))
  let hrest₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΦ))
  let T₂ := Classical.choose hΨ
  let S₂ := Classical.choose (Classical.choose_spec hΨ)
  let hT₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hΨ))
  let hrest₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΨ))
  ofMeasurePreserving (Prod.map T₁ T₂) (Prod.map S₁ S₂)
    (hT₁.prod hT₂) (hrest₁.1.prod hrest₂.1)
    (by
      have h1 : ∀ᵐ p ∂(μ₁.prod μ₂), S₁ (T₁ p.1) = p.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hrest₁.2.1
      have h2 : ∀ᵐ p ∂(μ₁.prod μ₂), S₂ (T₂ p.2) = p.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hrest₂.2.1
      filter_upwards [h1, h2] with ⟨x, y⟩ hx hy; exact Prod.ext hx hy)
    (by
      have h1 : ∀ᵐ p ∂(μ₁.prod μ₂), T₁ (S₁ p.1) = p.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hrest₁.2.2.1
      have h2 : ∀ᵐ p ∂(μ₁.prod μ₂), T₂ (S₂ p.2) = p.2 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hrest₂.2.2.1
      filter_upwards [h1, h2] with ⟨x, y⟩ hx hy; exact Prod.ext hx hy)

/-- On measurable rectangles, `Φ.prod Ψ` acts componentwise:
`(Φ.prod Ψ) (prodClass a b) = prodClass (Φ a) (Ψ b)`. -/
@[simp, grind =]
theorem prod_apply_prodClass (Φ : MeasureAlgebraAut μ₁) (Ψ : MeasureAlgebraAut μ₂)
    (a : MeasureAlgebra μ₁) (b : MeasureAlgebra μ₂) :
    (Φ.prod Ψ) (MeasureAlgebra.prodClass a b) = MeasureAlgebra.prodClass (Φ a) (Ψ b) := by
  have : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure μ₁
  have : Nonempty Ω₂ := nonempty_of_isProbabilityMeasure μ₂
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  dsimp only [prod]
  let hΦ := Φ.exists_measurePreserving_realization
  let hΨ := Ψ.exists_measurePreserving_realization
  let hrest₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΦ))
  let hrest₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hΨ))
  rw [MeasureAlgebra.prodClass_mk, ofMeasurePreserving_apply, ← hrest₁.2.2.2 A hA,
    ← hrest₂.2.2.2 B hB, MeasureAlgebra.prodClass_mk]; congr 1

/-- Uniqueness of `Φ.prod Ψ`: any automorphism of `μ₁.prod μ₂` acting as `prodClass (Φ a) (Ψ b)`
on rectangles equals `Φ.prod Ψ`. -/
theorem eq_prod_of_apply_prodClass {Φ : MeasureAlgebraAut μ₁} {Ψ : MeasureAlgebraAut μ₂}
    {Θ : MeasureAlgebraAut (μ₁.prod μ₂)}
    (h : ∀ a b, Θ (MeasureAlgebra.prodClass a b) = MeasureAlgebra.prodClass (Φ a) (Ψ b)) :
    Θ = Φ.prod Ψ := by
  refine measureAlgebraAut_ext_of_generateFrom_piSystem generateFrom_prod.symm isPiSystem_prod ?_
  rintro s ⟨A, hA, B, hB, rfl⟩ hs
  rw [← MeasureAlgebra.prodClass_mk A hA B hB, h, prod_apply_prodClass]

@[simp, grind =]
theorem prod_one_one : (1 : MeasureAlgebraAut μ₁).prod (1 : MeasureAlgebraAut μ₂) = 1 :=
  (eq_prod_of_apply_prodClass fun a b ↦ by simp).symm

@[simp, grind =]
theorem prod_mul (Φ₁ Φ₂ : MeasureAlgebraAut μ₁) (Ψ₁ Ψ₂ : MeasureAlgebraAut μ₂) :
    (Φ₁ * Φ₂).prod (Ψ₁ * Ψ₂) = (Φ₁.prod Ψ₁) * (Φ₂.prod Ψ₂) :=
  (eq_prod_of_apply_prodClass fun a b ↦ by simp).symm

@[simp, grind =]
theorem prod_inv (Φ : MeasureAlgebraAut μ₁) (Ψ : MeasureAlgebraAut μ₂) :
    (Φ⁻¹).prod (Ψ⁻¹) = (Φ.prod Ψ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← prod_mul, inv_mul_cancel, inv_mul_cancel, prod_one_one]

/-- Continuity of the diagonal product `(Φ, Ψ) ↦ Φ.prod Ψ` in the weak topology. -/
@[fun_prop]
theorem continuous_prod :
    Continuous (fun p : MeasureAlgebraAut μ₁ × MeasureAlgebraAut μ₂ ↦ p.1.prod p.2) := by
  refine continuous_measureAlgebraAut_of_generateFrom_piSystem
    generateFrom_prod.symm isPiSystem_prod ?_
  rintro s ⟨A, hA, B, hB, rfl⟩ hs
  have hfeq :
      (fun p : MeasureAlgebraAut μ₁ × MeasureAlgebraAut μ₂ ↦
        (p.1.prod p.2) (MeasureAlgebra.mk (μ₁.prod μ₂) (A ×ˢ B) hs)) =
      fun p ↦ MeasureAlgebra.prodClass (p.1 (MeasureAlgebra.mk μ₁ A hA))
        (p.2 (MeasureAlgebra.mk μ₂ B hB)) := by
    ext ⟨Φ, Ψ⟩; rw [← MeasureAlgebra.prodClass_mk A hA B hB, prod_apply_prodClass]
  rw [hfeq]
  have h1_iso : Isometry (fun a : MeasureAlgebra μ₁ ↦
      MeasureAlgebra.prodClass a (⊤ : MeasureAlgebra μ₂)) :=
    Isometry.of_dist_eq fun a₂ a₁ ↦ by
      induction a₁ using MeasureAlgebra.ind with | _ A₁ hA₁ =>
      induction a₂ using MeasureAlgebra.ind with | _ A₂ hA₂ =>
      rw [← MeasureAlgebra.mk_univ μ₂, MeasureAlgebra.prodClass_mk, MeasureAlgebra.prodClass_mk,
        MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff,
        ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk]
      have hsd : (A₂ ×ˢ (univ : Set Ω₂)) ∆ (A₁ ×ˢ univ) = (A₂ ∆ A₁) ×ˢ univ := by
        ext ⟨x, y⟩; simp [mem_symmDiff]
      rw [hsd, Measure.prod_prod, measure_univ, mul_one]
  have h2_iso : Isometry (fun b : MeasureAlgebra μ₂ ↦
      MeasureAlgebra.prodClass (⊤ : MeasureAlgebra μ₁) b) :=
    Isometry.of_dist_eq fun b₂ b₁ ↦ by
      induction b₁ using MeasureAlgebra.ind with | _ B₁ hB₁ =>
      induction b₂ using MeasureAlgebra.ind with | _ B₂ hB₂ =>
      rw [← MeasureAlgebra.mk_univ μ₁, MeasureAlgebra.prodClass_mk, MeasureAlgebra.prodClass_mk,
        MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff,
        ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk]
      have hsd : ((univ : Set Ω₁) ×ˢ B₂) ∆ (univ ×ˢ B₁) = univ ×ˢ (B₂ ∆ B₁) := by
        ext ⟨x, y⟩; simp [mem_symmDiff]
      rw [hsd, Measure.prod_prod, measure_univ, one_mul]
  have hsplit : (fun p : MeasureAlgebraAut μ₁ × MeasureAlgebraAut μ₂ ↦
      MeasureAlgebra.prodClass (p.1 (MeasureAlgebra.mk μ₁ A hA))
        (p.2 (MeasureAlgebra.mk μ₂ B hB))) =
      fun p ↦ MeasureAlgebra.prodClass (p.1 (MeasureAlgebra.mk μ₁ A hA)) ⊤ ⊓
        MeasureAlgebra.prodClass ⊤ (p.2 (MeasureAlgebra.mk μ₂ B hB)) := by
    ext p; rw [← MeasureAlgebra.prodClass_inf, inf_top_eq, top_inf_eq]
  rw [hsplit]
  exact continuous_inf_ma.comp
    ((h1_iso.continuous.comp
      ((continuous_eval (MeasureAlgebra.mk μ₁ A hA)).comp continuous_fst)).prodMk
      (h2_iso.continuous.comp
        ((continuous_eval (MeasureAlgebra.mk μ₂ B hB)).comp continuous_snd)))

end BinaryProduct

section InfinitePiProduct

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Diagonal countable product `MeasureAlgebraAut.infinitePi Φ` acting coordinatewise on
`MeasureAlgebra (Measure.infinitePi (fun _ : ι ↦ μ))`. -/
noncomputable def infinitePi (Φ : ι → MeasureAlgebraAut μ) :
    MeasureAlgebraAut (Measure.infinitePi (fun _ : ι ↦ μ)) :=
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let hΦ : ∀ i, _ := fun i ↦ (Φ i).exists_measurePreserving_realization
  let T : ι → Ω → Ω := fun i ↦ Classical.choose (hΦ i)
  let S : ι → Ω → Ω := fun i ↦ Classical.choose (Classical.choose_spec (hΦ i))
  let hT : ∀ i, MeasurePreserving (T i) μ μ :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hΦ i)))
  let hrest := fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hΦ i)))
  ofMeasurePreserving (fun x i ↦ T i (x i)) (fun x i ↦ S i (x i))
    ⟨measurable_pi_iff.mpr fun i ↦ (hT i).measurable.comp (measurable_pi_apply i), by
      rw [Measure.infinitePi_map_pi (μ := fun _ : ι ↦ μ) (fun i ↦ (hT i).measurable)]
      exact congrArg Measure.infinitePi (funext fun i ↦ (hT i).map_eq)⟩
    ⟨measurable_pi_iff.mpr fun i ↦ (hrest i).1.measurable.comp (measurable_pi_apply i), by
      rw [Measure.infinitePi_map_pi (μ := fun _ : ι ↦ μ) (fun i ↦ (hrest i).1.measurable)]
      exact congrArg Measure.infinitePi (funext fun i ↦ (hrest i).1.map_eq)⟩
    (by
      have hcoord : ∀ i : ι, ∀ᵐ x ∂(Measure.infinitePi (fun _ : ι ↦ μ)), S i (T i (x i)) = x i :=
        fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i).quasiMeasurePreserving.ae
          (hrest i).2.1
      filter_upwards [ae_all_iff.mpr hcoord] with x hx; exact funext hx)
    (by
      have hcoord : ∀ i : ι, ∀ᵐ x ∂(Measure.infinitePi (fun _ : ι ↦ μ)), T i (S i (x i)) = x i :=
        fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i).quasiMeasurePreserving.ae
          (hrest i).2.2.1
      filter_upwards [ae_all_iff.mpr hcoord] with x hx; exact funext hx)

/-- Action of `MeasureAlgebraAut.infinitePi Φ` on single-coordinate classes
`MeasureAlgebra.evalClass μ i a`. -/
@[simp, grind =]
theorem infinitePi_apply_evalClass (Φ : ι → MeasureAlgebraAut μ) (i : ι)
    (a : MeasureAlgebra μ) :
    infinitePi Φ (MeasureAlgebra.evalClass μ i a) = MeasureAlgebra.evalClass μ i (Φ i a) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  induction a using MeasureAlgebra.ind with | _ A hA =>
  dsimp only [infinitePi]
  let hΦ : ∀ j, _ := fun j ↦ (Φ j).exists_measurePreserving_realization
  let hrest := fun j ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hΦ j)))
  rw [MeasureAlgebra.evalClass_mk, ofMeasurePreserving_apply, ← (hrest i).2.2.2 A hA,
    MeasureAlgebra.evalClass_mk]
  congr 1

/-- Action of `MeasureAlgebraAut.infinitePi Φ` on finite cylinder sets `Set.pi s t`. -/
theorem infinitePi_apply_pi (Φ : ι → MeasureAlgebraAut μ) (s : Finset ι) (t : ι → Set Ω)
    (ht : ∀ i, MeasurableSet (t i)) :
    infinitePi Φ (MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((s : Set ι).pi t)
      (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i)) =
    s.inf (fun i ↦ MeasureAlgebra.evalClass μ i (Φ i (MeasureAlgebra.mk μ (t i) (ht i)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, empty_pi, MeasureAlgebra.mk_univ, MeasureAlgebraAut.map_top,
      Finset.inf_empty]
  | insert j s hjs ih =>
    have hset : ((insert j s : Finset ι) : Set ι).pi t =
        (Function.eval j ⁻¹' t j) ∩ (s : Set ι).pi t := by
      ext x
      simp only [Finset.coe_insert, Set.mem_pi, mem_inter_iff, mem_preimage, Function.eval]
      exact ⟨fun h ↦ ⟨h j (Or.inl rfl), fun k hk ↦ h k (Or.inr hk)⟩,
        fun ⟨hj, hs⟩ k hk ↦ hk.elim (fun h ↦ h ▸ hj) (hs k)⟩
    have hmk : MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ))
        (((insert j s : Finset ι) : Set ι).pi t)
        (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ ht i) =
        MeasureAlgebra.evalClass μ j (MeasureAlgebra.mk μ (t j) (ht j)) ⊓
        MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((s : Set ι).pi t)
          (MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i) := by
      rw [MeasureAlgebra.evalClass_mk, ← MeasureAlgebra.mk_inter]; congr 1
    rw [hmk, map_inf, infinitePi_apply_evalClass, ih, Finset.inf_insert]

/-- Uniqueness of `MeasureAlgebraAut.infinitePi Φ`: any automorphism of
`Measure.infinitePi (fun _ : ι ↦ μ)` acting as `evalClass μ i (Φ i a)` on single-coordinate
classes equals `infinitePi Φ`. -/
theorem eq_infinitePi_of_apply_evalClass {Φ : ι → MeasureAlgebraAut μ}
    {Θ : MeasureAlgebraAut (Measure.infinitePi (fun _ : ι ↦ μ))}
    (h : ∀ i a, Θ (MeasureAlgebra.evalClass μ i a) = MeasureAlgebra.evalClass μ i (Φ i a)) :
    Θ = infinitePi Φ := by
  have hpi : IsPiSystem (squareCylinders fun _ : ι ↦ {s : Set Ω | MeasurableSet s}) :=
    isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ MeasurableSet.univ)
  refine measureAlgebraAut_ext_of_generateFrom_piSystem
    generateFrom_squareCylinders.symm hpi ?_
  rintro S ⟨s, t, ht, rfl⟩ hS
  simp only [Set.mem_univ_pi, mem_ofPred_eq] at ht
  rw [infinitePi_apply_pi Φ s t ht]
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, empty_pi, MeasureAlgebra.mk_univ, map_top, Finset.inf_empty]
  | insert j s hjs ih =>
    have hset : ((insert j s : Finset ι) : Set ι).pi t =
        (Function.eval j ⁻¹' t j) ∩ (s : Set ι).pi t := by
      ext x
      simp only [Finset.coe_insert, Set.mem_pi, mem_inter_iff, mem_preimage, Function.eval]
      exact ⟨fun h' ↦ ⟨h' j (Or.inl rfl), fun k hk ↦ h' k (Or.inr hk)⟩,
        fun ⟨hj, hs'⟩ k hk ↦ hk.elim (fun h' ↦ h' ▸ hj) (hs' k)⟩
    have hs_meas : MeasurableSet ((s : Set ι).pi t) :=
      MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i
    have hmk : MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ))
        (((insert j s : Finset ι) : Set ι).pi t) hS =
        MeasureAlgebra.evalClass μ j (MeasureAlgebra.mk μ (t j) (ht j)) ⊓
        MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((s : Set ι).pi t) hs_meas := by
      rw [MeasureAlgebra.evalClass_mk, ← MeasureAlgebra.mk_inter]; congr 1
    rw [hmk, map_inf, h j, ih hs_meas, Finset.inf_insert]

@[simp] theorem infinitePi_one : infinitePi (fun _ : ι ↦ (1 : MeasureAlgebraAut μ)) = 1 :=
  (eq_infinitePi_of_apply_evalClass fun _ _ ↦ by simp).symm

@[simp] theorem infinitePi_mul (Φ Ψ : ι → MeasureAlgebraAut μ) :
    infinitePi (fun i ↦ Φ i * Ψ i) = infinitePi Φ * infinitePi Ψ :=
  (eq_infinitePi_of_apply_evalClass fun _ _ ↦ by simp).symm

@[simp] theorem infinitePi_inv (Φ : ι → MeasureAlgebraAut μ) :
    infinitePi (fun i ↦ (Φ i)⁻¹) = (infinitePi Φ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_; rw [← infinitePi_mul]; simp

/-- Continuity of the diagonal countable product `Φ ↦ MeasureAlgebraAut.infinitePi Φ` with respect
to the product topology on `ι → MeasureAlgebraAut μ` and the weak topology on the target. -/
@[fun_prop]
theorem continuous_infinitePi :
    Continuous (infinitePi (ι := ι) (μ := μ)) := by
  have hpi : IsPiSystem (squareCylinders fun _ : ι ↦ {s : Set Ω | MeasurableSet s}) :=
    isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ MeasurableSet.univ)
  refine continuous_measureAlgebraAut_of_generateFrom_piSystem
    generateFrom_squareCylinders.symm hpi ?_
  rintro S ⟨s, t, ht, rfl⟩ hS
  simp only [Set.mem_univ_pi, mem_ofPred_eq] at ht
  have heq : (fun Φ : ι → MeasureAlgebraAut μ ↦
      infinitePi Φ (MeasureAlgebra.mk (Measure.infinitePi (fun _ : ι ↦ μ)) ((s : Set ι).pi t) hS)) =
      fun Φ ↦ s.inf fun i ↦ MeasureAlgebra.evalClass μ i (Φ i (MeasureAlgebra.mk μ (t i) (ht i))) :=
    funext fun Φ ↦ infinitePi_apply_pi Φ s t ht
  rw [heq]
  have heval_iso : ∀ i : ι, Isometry (MeasureAlgebra.evalClass (ι := ι) μ i) := fun i ↦
    Isometry.of_dist_eq fun a b ↦ by
      rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← MeasureAlgebra.evalClass_symmDiff,
        MeasureAlgebra.measure_evalClass]
  classical
  clear heq hS
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact continuous_const
  | insert j s hjs ih =>
    simp_rw [Finset.inf_insert]
    have hcoord : Continuous (fun Φ : ι → MeasureAlgebraAut μ ↦
        MeasureAlgebra.evalClass μ j (Φ j (MeasureAlgebra.mk μ (t j) (ht j)))) :=
      (heval_iso j).continuous.comp
        ((continuous_eval (MeasureAlgebra.mk μ (t j) (ht j))).comp (continuous_apply j))
    exact continuous_inf_ma.comp (hcoord.prodMk ih)

end InfinitePiProduct

end MeasureAlgebraAut

end DiagonalProducts

/-! ### 4. Finite-Partition Matching Isomorphism -/

section FinitePartitionMatching

/-- Boolean atom associated to a sign vector `σ : Fin m → Bool` and a finite family
`a : Fin m → MeasureAlgebra μ`: `⋀_k (if σ k then a k else (a k)ᶜ)`. -/
def MeasureAlgebra.boolAtom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    (a : Fin m → MeasureAlgebra μ) (s : Fin m → Bool) : MeasureAlgebra μ :=
  Finset.univ.inf fun k : Fin m ↦ if s k then a k else (a k)ᶜ

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.boolAtom`. -/
theorem MeasureAlgebra.boolAtom_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
    (a : Fin m → MeasureAlgebra μ) (s : Fin m → Bool) :
    MeasureAlgebra.boolAtom a s =
      Finset.univ.inf fun k : Fin m ↦ if s k then a k else (a k)ᶜ := rfl

private lemma sup_boolAtom_eq_top {B : Type*} [BooleanAlgebra B] {m : ℕ} (a : Fin m → B) :
    (Finset.univ.sup fun s : Fin m → Bool ↦
      Finset.univ.inf fun k : Fin m ↦ if s k then a k else (a k)ᶜ) = ⊤ := by
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [huniq, Finset.sup_singleton]; simp
  | succ m ih =>
    let a' : Fin m → B := fun i ↦ a i.castSucc
    let atom : (Fin (m + 1) → Bool) → B := fun s ↦
      Finset.univ.inf fun k : Fin (m + 1) ↦ if s k then a k else (a k)ᶜ
    let atom' : (Fin m → Bool) → B := fun t ↦
      Finset.univ.inf fun k : Fin m ↦ if t k then a' k else (a' k)ᶜ
    have hsplit : ∀ t : Fin m → Bool,
        atom (Fin.snoc t true) ⊔ atom (Fin.snoc t false) = atom' t := fun t ↦ by
      have hT : atom (Fin.snoc t true) = atom' t ⊓ a (Fin.last m) := by
        dsimp [atom, atom', a']
        rw [Fin.univ_castSuccEmb, Finset.inf_cons, Finset.inf_map, inf_comm]
        simp [Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc]
      have hF : atom (Fin.snoc t false) = atom' t ⊓ (a (Fin.last m))ᶜ := by
        dsimp [atom, atom', a']
        rw [Fin.univ_castSuccEmb, Finset.inf_cons, Finset.inf_map, inf_comm]
        simp [Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hT, hF, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    refine eq_top_iff.mpr ?_; rw [← ih a']; refine Finset.sup_le fun t _ ↦ ?_
    change atom' t ≤ Finset.univ.sup atom; rw [← hsplit t]
    exact sup_le (Finset.le_sup (f := atom) (Finset.mem_univ (Fin.snoc (α := fun _ ↦ Bool) t true)))
      (Finset.le_sup (f := atom) (Finset.mem_univ (Fin.snoc (α := fun _ ↦ Bool) t false)))

private lemma sup_boolAtom_filter_eq {B : Type*} [BooleanAlgebra B] {m : ℕ}
    (a : Fin m → B) (k : Fin m) :
    ((Finset.univ.filter fun s : Fin m → Bool ↦ s k = true).sup fun s ↦
      Finset.univ.inf fun j : Fin m ↦ if s j then a j else (a j)ᶜ) = a k := by
  let atom : (Fin m → Bool) → B := fun s ↦
    Finset.univ.inf fun j : Fin m ↦ if s j then a j else (a j)ᶜ
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun s hs ↦ ?_
    have hk : s k = true := (Finset.mem_filter.mp hs).2
    simpa [atom, hk] using Finset.inf_le (f := fun j : Fin m ↦ if s j then a j else (a j)ᶜ)
      (Finset.mem_univ k)
  · have htop := sup_boolAtom_eq_top a
    calc a k = a k ⊓ ⊤ := (inf_top_eq (a k)).symm
      _ = a k ⊓ Finset.univ.sup atom := by rw [← htop]
      _ = Finset.univ.sup (fun s ↦ a k ⊓ atom s) := by
          rw [Finset.sup_inf_distrib_left]
      _ ≤ (Finset.univ.filter fun s : Fin m → Bool ↦ s k = true).sup atom := by
          refine Finset.sup_le fun s _ ↦ ?_
          cases hs : s k
          · have hle : atom s ≤ (a k)ᶜ := by
              simpa [atom, hs] using Finset.inf_le
                (f := fun j : Fin m ↦ if s j then a j else (a j)ᶜ) (Finset.mem_univ k)
            have hbot : a k ⊓ atom s = ⊥ :=
              le_bot_iff.mp
                ((inf_le_inf_left (a k) hle).trans (BooleanAlgebra.inf_compl_le_bot (a k)))
            rw [hbot]; exact bot_le
          · exact inf_le_right.trans
              (Finset.le_sup (f := atom) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))

private theorem exists_mod0MeasureIso_restrict {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂]
    {A : Set Ω₁} {B : Set Ω₂} (hpos : μ₁ A ≠ 0) (heq : μ₁ A = μ₂ B) :
    Nonempty (TauCeti.Mod0MeasureIso Ω₁ Ω₂ (μ₁.restrict A) (μ₂.restrict B)) := by
  have hBpos : μ₂ B ≠ 0 := heq ▸ hpos
  have hAfin : μ₁ A ≠ ∞ := measure_ne_top μ₁ A
  have hBfin : μ₂ B ≠ ∞ := measure_ne_top μ₂ B
  have hP₁ : IsProbabilityMeasure ((μ₁ A)⁻¹ • μ₁.restrict A) :=
    ⟨by simp [ENNReal.inv_mul_cancel hpos hAfin]⟩
  have hN₁ : NullSingletonClass ((μ₁ A)⁻¹ • μ₁.restrict A) := ⟨fun x ↦ by simp⟩
  have hP₂ : IsProbabilityMeasure ((μ₂ B)⁻¹ • μ₂.restrict B) :=
    ⟨by simp [ENNReal.inv_mul_cancel hBpos hBfin]⟩
  have hN₂ : NullSingletonClass ((μ₂ B)⁻¹ • μ₂.restrict B) := ⟨fun x ↦ by simp⟩
  obtain ⟨e⟩ := exists_mod0MeasureIso_of_standardBorel_nullSingleton
    ((μ₁ A)⁻¹ • μ₁.restrict A) ((μ₂ B)⁻¹ • μ₂.restrict B)
  have hinv₁ : (μ₁ A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hAfin
  have hinv₂ : (μ₂ B)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hBfin
  refine ⟨{
    toFun := e.toFun, invFun := e.invFun
    measurable_toFun := e.measurable_toFun, measurable_invFun := e.measurable_invFun
    map_toFun := by
      have hm := congrArg (fun ν ↦ μ₁ A • ν) e.map_toFun
      rw [← Measure.map_smul _ e.measurable_toFun.aemeasurable, smul_smul,
        ENNReal.mul_inv_cancel hpos hAfin, one_smul] at hm
      rw [hm, smul_smul, heq, ENNReal.mul_inv_cancel hBpos hBfin, one_smul]
    map_invFun := by
      have hm := congrArg (fun ν ↦ μ₂ B • ν) e.map_invFun
      rw [← Measure.map_smul _ e.measurable_invFun.aemeasurable, smul_smul,
        ENNReal.mul_inv_cancel hBpos hBfin, one_smul] at hm
      rw [hm, smul_smul, ← heq, ENNReal.mul_inv_cancel hpos hAfin, one_smul]
    left_inv_ae := (Measure.ae_ennreal_smul_measure_iff hinv₁).mp e.left_inv_ae
    right_inv_ae := (Measure.ae_ennreal_smul_measure_iff hinv₂).mp e.right_inv_ae }⟩

private lemma mk_atom_eq_boolAtom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (a : Fin m → MeasureAlgebra μ) (A : Fin m → Set Ω) (hAm : ∀ k, MeasurableSet (A k))
    (hAmk : ∀ k, MeasureAlgebra.mk μ (A k) (hAm k) = a k) (s : Fin m → Bool) :
    MeasureAlgebra.mk μ (⋂ k : Fin m, if s k then A k else (A k)ᶜ)
      (MeasurableSet.iInter fun k ↦ by cases s k <;> simp [hAm k, (hAm k).compl]) =
    MeasureAlgebra.boolAtom a s := by
  classical
  have hinf : ∀ t : Finset (Fin m),
      MeasureAlgebra.mk μ (⋂ k ∈ t, if s k then A k else (A k)ᶜ)
        (MeasurableSet.biInter (Finset.countable_toSet t) fun k _ ↦ by
          cases s k <;> simp [hAm k, (hAm k).compl]) =
      t.inf fun k ↦ if s k then a k else (a k)ᶜ := by
    intro t; induction t using Finset.induction_on with
    | empty => simp [MeasureAlgebra.mk_univ]
    | insert k t hkt ih =>
      have hstep : (⋂ j ∈ insert k t, if s j then A j else (A j)ᶜ) =
          (if s k then A k else (A k)ᶜ) ∩ (⋂ j ∈ t, if s j then A j else (A j)ᶜ) := by
        ext x; simp
      have hmk_k : MeasureAlgebra.mk μ (if s k then A k else (A k)ᶜ)
          (by cases s k <;> simp [hAm k, (hAm k).compl]) = if s k then a k else (a k)ᶜ := by
        cases hsk : s k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (MeasureAlgebra.mk_compl μ (hAm k)).trans (congrArg compl (hAmk k))
        · simp only [↓reduceIte]; exact hAmk k
      rw [Finset.inf_insert, ← ih, ← hmk_k, ← MeasureAlgebra.mk_inter]; congr 1
  have hall : (⋂ k ∈ (Finset.univ : Finset (Fin m)), if s k then A k else (A k)ᶜ) =
      ⋂ k : Fin m, if s k then A k else (A k)ᶜ := by ext x; simp
  simpa [hall, MeasureAlgebra.boolAtom_def] using hinf Finset.univ

private lemma pairwise_disjoint_atomSets {Ω : Type*} {m : ℕ} (A : Fin m → Set Ω) :
    Pairwise (Disjoint on fun s : Fin m → Bool ↦ ⋂ k : Fin m, if s k then A k else (A k)ᶜ) := by
  intro s t hne; rw [Function.onFun, Set.disjoint_left]; intro x hxs hxt
  have hex : ∃ k : Fin m, s k ≠ t k := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨k, hk⟩ := hex
  have h1 := mem_iInter.mp hxs k; have h2 := mem_iInter.mp hxt k
  cases hs : s k <;> cases ht : t k
  · exact hk (hs.trans ht.symm)
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at h1
    simp only [ht, ↓reduceIte] at h2; exact h1 h2
  · simp only [hs, ↓reduceIte] at h1
    simp only [ht, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at h2; exact h2 h1
  · exact hk (hs.trans ht.symm)

private lemma iUnion_atomSets_eq_univ {Ω : Type*} {m : ℕ} (A : Fin m → Set Ω) :
    (⋃ s : Fin m → Bool, ⋂ k : Fin m, if s k then A k else (A k)ᶜ) = univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun k ↦ decide (x ∈ A k), mem_iInter.mpr fun k ↦ ?_⟩
  by_cases hx : x ∈ A k <;> simp [hx]

/-- **Finite-partition matching isomorphism**: given two atomless standard Borel probability spaces
`(Ω₁, μ₁)` and `(Ω₂, μ₂)` and finite families `a : Fin m → MeasureAlgebra μ₁`,
`b : Fin m → MeasureAlgebra μ₂` whose Boolean atoms have matching measures, there exists a
measure-algebra isomorphism `v : MeasureAlgebraIso μ₁ μ₂` satisfying `∀ k, v (a k) = b k`. -/
theorem exists_measureAlgebraIso_of_finite_measure_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂]
    {m : ℕ} (a : Fin m → MeasureAlgebra μ₁) (b : Fin m → MeasureAlgebra μ₂)
    (hmeas : ∀ s : Fin m → Bool,
      (MeasureAlgebra.boolAtom a s).measure = (MeasureAlgebra.boolAtom b s).measure) :
    ∃ v : MeasureAlgebraIso μ₁ μ₂, ∀ k : Fin m, v (a k) = b k := by
  classical
  let A₀ : Fin m → Set Ω₁ := fun k ↦ (Quotient.out (a k)).val
  have hA₀m : ∀ k, MeasurableSet (A₀ k) := fun k ↦ (Quotient.out (a k)).property
  have hA₀mk : ∀ k, MeasureAlgebra.mk μ₁ (A₀ k) (hA₀m k) = a k := fun k ↦ Quotient.out_eq (a k)
  let B₀ : Fin m → Set Ω₂ := fun k ↦ (Quotient.out (b k)).val
  have hB₀m : ∀ k, MeasurableSet (B₀ k) := fun k ↦ (Quotient.out (b k)).property
  have hB₀mk : ∀ k, MeasureAlgebra.mk μ₂ (B₀ k) (hB₀m k) = b k := fun k ↦ Quotient.out_eq (b k)
  let P : (Fin m → Bool) → Set Ω₁ := fun s ↦ ⋂ k : Fin m, if s k then A₀ k else (A₀ k)ᶜ
  let Q : (Fin m → Bool) → Set Ω₂ := fun s ↦ ⋂ k : Fin m, if s k then B₀ k else (B₀ k)ᶜ
  have hPm : ∀ s, MeasurableSet (P s) := fun s ↦
    MeasurableSet.iInter fun k ↦ by cases s k <;> simp [hA₀m k, (hA₀m k).compl]
  have hQm : ∀ s, MeasurableSet (Q s) := fun s ↦
    MeasurableSet.iInter fun k ↦ by cases s k <;> simp [hB₀m k, (hB₀m k).compl]
  have hPmk : ∀ s, MeasureAlgebra.mk μ₁ (P s) (hPm s) = MeasureAlgebra.boolAtom a s :=
    mk_atom_eq_boolAtom μ₁ a A₀ hA₀m hA₀mk
  have hQmk : ∀ s, MeasureAlgebra.mk μ₂ (Q s) (hQm s) = MeasureAlgebra.boolAtom b s :=
    mk_atom_eq_boolAtom μ₂ b B₀ hB₀m hB₀mk
  have hPdisj : Pairwise (Disjoint on P) := pairwise_disjoint_atomSets A₀
  have hQdisj : Pairwise (Disjoint on Q) := pairwise_disjoint_atomSets B₀
  have hPuniv : (⋃ s : Fin m → Bool, P s) = univ := iUnion_atomSets_eq_univ A₀
  have hQuniv : (⋃ s : Fin m → Bool, Q s) = univ := iUnion_atomSets_eq_univ B₀
  have hPQmeas : ∀ s, μ₁ (P s) = μ₂ (Q s) := fun s ↦ by
    rw [← MeasureAlgebra.measure_mk _ (hPm s), ← MeasureAlgebra.measure_mk _ (hQm s),
      hPmk s, hQmk s, hmeas s]
  have hne₁ : Nonempty Ω₁ := nonempty_of_isProbabilityMeasure μ₁
  have hne₂ : Nonempty Ω₂ := nonempty_of_isProbabilityMeasure μ₂
  have hcell : ∀ s : Fin m → Bool,
      Nonempty (TauCeti.Mod0MeasureIso Ω₂ Ω₁ (μ₂.restrict (Q s)) (μ₁.restrict (P s))) := fun s ↦ by
    by_cases h0 : μ₂ (Q s) = 0
    · have h0' : μ₁ (P s) = 0 := (hPQmeas s).trans h0
      have hrQ : μ₂.restrict (Q s) = 0 := Measure.restrict_eq_zero.mpr h0
      have hrP : μ₁.restrict (P s) = 0 := Measure.restrict_eq_zero.mpr h0'
      exact ⟨{
        toFun := fun _ ↦ Classical.arbitrary Ω₁, invFun := fun _ ↦ Classical.arbitrary Ω₂
        measurable_toFun := measurable_const, measurable_invFun := measurable_const
        map_toFun := by simp [hrQ, hrP], map_invFun := by simp [hrQ, hrP]
        left_inv_ae := by simp [EventuallyEq, hrQ]
        right_inv_ae := by simp [EventuallyEq, hrP] }⟩
    · exact exists_mod0MeasureIso_restrict μ₂ μ₁ h0 (hPQmeas s).symm
  let ecell : ∀ s : Fin m → Bool,
      TauCeti.Mod0MeasureIso Ω₂ Ω₁ (μ₂.restrict (Q s)) (μ₁.restrict (P s)) :=
    fun s ↦ Classical.choice (hcell s)
  have hQcompat : ∀ (s t : Fin m → Bool) (y : Ω₂), y ∈ Q s → y ∈ Q t →
      (ecell s).toFun y = (ecell t).toFun y := fun s t y h1 h2 ↦ by
    by_cases hst : s = t
    · subst hst; rfl
    · exact False.elim (Set.disjoint_left.mp (hQdisj hst) h1 h2)
  have hPcompat : ∀ (s t : Fin m → Bool) (x : Ω₁), x ∈ P s → x ∈ P t →
      (ecell s).invFun x = (ecell t).invFun x := fun s t x h1 h2 ↦ by
    by_cases hst : s = t
    · subst hst; rfl
    · exact False.elim (Set.disjoint_left.mp (hPdisj hst) h1 h2)
  let F : Ω₂ → Ω₁ := Set.liftCover Q (fun s y ↦ (ecell s).toFun y) hQcompat hQuniv
  let G : Ω₁ → Ω₂ := Set.liftCover P (fun s x ↦ (ecell s).invFun x) hPcompat hPuniv
  have hFm : Measurable F := measurable_liftCover Q hQm _
    (fun s ↦ (ecell s).measurable_toFun.comp measurable_subtypeVal) hQcompat hQuniv
  have hGm : Measurable G := measurable_liftCover P hPm _
    (fun s ↦ (ecell s).measurable_invFun.comp measurable_subtypeVal) hPcompat hPuniv
  have hF_eq : ∀ s, F =ᵐ[μ₂.restrict (Q s)] (ecell s).toFun := fun s ↦
    (ae_restrict_mem (hQm s)).mono fun y hy ↦
      Set.liftCover_of_mem (f := fun s y ↦ (ecell s).toFun y) (hf := hQcompat) (hS := hQuniv) hy
  have hG_eq : ∀ s, G =ᵐ[μ₁.restrict (P s)] (ecell s).invFun := fun s ↦
    (ae_restrict_mem (hPm s)).mono fun x hx ↦
      Set.liftCover_of_mem (f := fun s x ↦ (ecell s).invFun x) (hf := hPcompat) (hS := hPuniv) hx
  have hF_map_cell : ∀ s, (μ₂.restrict (Q s)).map F = μ₁.restrict (P s) := fun s ↦ by
    rw [Measure.map_congr (hF_eq s), (ecell s).map_toFun]
  have hG_map_cell : ∀ s, (μ₁.restrict (P s)).map G = μ₂.restrict (Q s) := fun s ↦ by
    rw [Measure.map_congr (hG_eq s), (ecell s).map_invFun]
  have hμ₁_sum : μ₁ = Measure.sum (fun s ↦ μ₁.restrict (P s)) := by
    rw [← Measure.restrict_iUnion hPdisj hPm, hPuniv, Measure.restrict_univ]
  have hμ₂_sum : μ₂ = Measure.sum (fun s ↦ μ₂.restrict (Q s)) := by
    rw [← Measure.restrict_iUnion hQdisj hQm, hQuniv, Measure.restrict_univ]
  have hF_map : μ₂.map F = μ₁ := by
    rw [hμ₂_sum, Measure.map_sum hFm.aemeasurable, hμ₁_sum]
    exact congrArg Measure.sum (funext hF_map_cell)
  have hG_map : μ₁.map G = μ₂ := by
    rw [hμ₁_sum, Measure.map_sum hGm.aemeasurable, hμ₂_sum]
    exact congrArg Measure.sum (funext hG_map_cell)
  have hGF_ae : (fun y ↦ G (F y)) =ᵐ[μ₂] id := by
    rw [hμ₂_sum]; refine Measure.ae_sum_iff.mpr fun s ↦ ?_
    have hG_on_F : ∀ᵐ y ∂(μ₂.restrict (Q s)), G (F y) = (ecell s).invFun (F y) :=
      (⟨hFm, hF_map_cell s⟩ : MeasurePreserving F _ _).quasiMeasurePreserving.ae_eq_comp (hG_eq s)
    filter_upwards [hG_on_F, hF_eq s, (ecell s).left_inv_ae] with y hy1 hy2 hy3
    simp only [id_eq] at hy3 ⊢; rw [hy1, hy2, hy3]
  have hFG_ae : (fun x ↦ F (G x)) =ᵐ[μ₁] id := by
    rw [hμ₁_sum]; refine Measure.ae_sum_iff.mpr fun s ↦ ?_
    have hF_on_G : ∀ᵐ x ∂(μ₁.restrict (P s)), F (G x) = (ecell s).toFun (G x) :=
      (⟨hGm, hG_map_cell s⟩ : MeasurePreserving G _ _).quasiMeasurePreserving.ae_eq_comp (hF_eq s)
    filter_upwards [hF_on_G, hG_eq s, (ecell s).right_inv_ae] with x hx1 hx2 hx3
    simp only [id_eq] at hx3 ⊢; rw [hx1, hx2, hx3]
  let e : TauCeti.Mod0MeasureIso Ω₂ Ω₁ μ₂ μ₁ :=
    ⟨F, G, hFm, hGm, hF_map, hG_map, hGF_ae, hFG_ae⟩
  let v : MeasureAlgebraIso μ₁ μ₂ := MeasureAlgebraIso.ofMod0MeasureIso e
  have hv_atom : ∀ s : Fin m → Bool,
      v (MeasureAlgebra.boolAtom a s) = MeasureAlgebra.boolAtom b s := fun s ↦ by
    rw [← hPmk s, ← hQmk s, MeasureAlgebraIso.ofMod0MeasureIso_apply, MeasureAlgebra.mk_eq_mk_iff,
      measure_symmDiff_eq_zero_iff]
    change (F ⁻¹' P s : Set Ω₂) =ᵐ[μ₂] Q s
    rw [hμ₂_sum]; refine Measure.ae_sum_iff.mpr fun t ↦ ?_
    have hF_in_Pt : ∀ᵐ y ∂(μ₂.restrict (Q t)), F y ∈ P t :=
      (⟨hFm, hF_map_cell t⟩ : MeasurePreserving F _ _).quasiMeasurePreserving.ae
        (ae_restrict_mem (hPm t))
    filter_upwards [ae_restrict_mem (hQm t), hF_in_Pt] with y hyQ hyP
    by_cases hst : t = s
    · subst hst; exact ⟨fun _ ↦ hyQ, fun _ ↦ hyP⟩
    · exact ⟨fun h ↦ False.elim (Set.disjoint_left.mp (hPdisj hst) hyP h),
        fun h ↦ False.elim (Set.disjoint_left.mp (hQdisj hst) hyQ h)⟩
  refine ⟨v, fun k ↦ ?_⟩
  rw [← sup_boolAtom_filter_eq a k, ← sup_boolAtom_filter_eq b k, map_finset_sup]
  exact Finset.sup_congr rfl fun s _ ↦ hv_atom s

/-- **Binary-product finite-partition matching**: on an atomless standard Borel probability space
`(Ω, μ)`, for any finite family `a : Fin m → MeasureAlgebra μ`, there exists a measure-algebra
isomorphism `v : MeasureAlgebraIso μ (μ.prod μ)` sending each `a k` to
`MeasureAlgebra.prodClass (a k) ⊤`. -/
theorem exists_measureAlgebraIso_prod_map_eq {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} (a : Fin m → MeasureAlgebra μ) :
    ∃ v : MeasureAlgebraIso μ (μ.prod μ),
      ∀ k : Fin m, v (a k) = MeasureAlgebra.prodClass (a k) ⊤ := by
  have hatom : ∀ s : Fin m → Bool,
      MeasureAlgebra.boolAtom (fun k ↦ MeasureAlgebra.prodClass (a k) ⊤) s =
        MeasureAlgebra.prodClass (MeasureAlgebra.boolAtom a s) ⊤ := fun s ↦ by
    simp only [MeasureAlgebra.boolAtom_def]
    classical
    have hgen : ∀ t : Finset (Fin m),
        (t.inf fun k ↦ if s k then MeasureAlgebra.prodClass (a k) (⊤ : MeasureAlgebra μ)
          else (MeasureAlgebra.prodClass (a k) ⊤)ᶜ) =
        MeasureAlgebra.prodClass (t.inf fun k ↦ if s k then a k else (a k)ᶜ) ⊤ := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
        rw [Finset.inf_insert, Finset.inf_insert, ih]
        cases s k
        · have hc : (MeasureAlgebra.prodClass (a k) (⊤ : MeasureAlgebra μ))ᶜ =
              MeasureAlgebra.prodClass (a k)ᶜ (⊤ : MeasureAlgebra μ) :=
            (MeasureAlgebra.prodClass_compl_top (a k)).symm
          simp only [Bool.false_eq_true, ↓reduceIte, hc, ← MeasureAlgebra.prodClass_inf, top_inf_eq]
        · simp only [↓reduceIte, ← MeasureAlgebra.prodClass_inf, top_inf_eq]
    exact hgen Finset.univ
  have := nullSingletonClass_prod μ μ
  refine exists_measureAlgebraIso_of_finite_measure_eq μ (μ.prod μ) a
    (fun k ↦ MeasureAlgebra.prodClass (a k) ⊤) fun s ↦ ?_
  rw [hatom s, MeasureAlgebra.measure_prodClass, MeasureAlgebra.measure_top, measure_univ, mul_one]

/-- **Countable-product finite-partition matching**: on an atomless standard Borel probability
space `(Ω, μ)`, for any countable index type `ι`, distinguished coordinate `i₀ : ι`, and finite
family `a : Fin m → MeasureAlgebra μ`, there exists a measure-algebra isomorphism
`v : MeasureAlgebraIso μ (Measure.infinitePi (fun _ : ι ↦ μ))` sending each `a k` to
`MeasureAlgebra.evalClass μ i₀ (a k)`. -/
theorem exists_measureAlgebraIso_infinitePi_map_eq {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (i₀ : ι) {m : ℕ} (a : Fin m → MeasureAlgebra μ) :
    ∃ v : MeasureAlgebraIso μ (Measure.infinitePi (fun _ : ι ↦ μ)),
      ∀ k : Fin m, v (a k) = MeasureAlgebra.evalClass μ i₀ (a k) := by
  have : Nonempty ι := ⟨i₀⟩
  have := nullSingletonClass_infinitePi (ι := ι) μ
  refine exists_measureAlgebraIso_of_finite_measure_eq μ (Measure.infinitePi (fun _ : ι ↦ μ)) a
    (fun k ↦ MeasureAlgebra.evalClass μ i₀ (a k)) fun s ↦ ?_
  have hatom : MeasureAlgebra.boolAtom (fun k ↦ MeasureAlgebra.evalClass μ i₀ (a k)) s =
      MeasureAlgebra.evalClass μ i₀ (MeasureAlgebra.boolAtom a s) := by
    simp only [MeasureAlgebra.boolAtom_def]
    classical
    have hgen : ∀ t : Finset (Fin m),
        (t.inf fun k ↦ if s k then MeasureAlgebra.evalClass μ i₀ (a k)
          else (MeasureAlgebra.evalClass μ i₀ (a k))ᶜ) =
        MeasureAlgebra.evalClass μ i₀ (t.inf fun k ↦ if s k then a k else (a k)ᶜ) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
        rw [Finset.inf_insert, Finset.inf_insert, ih]
        cases s k
        · simp only [Bool.false_eq_true, ↓reduceIte, ← MeasureAlgebra.evalClass_compl,
            ← MeasureAlgebra.evalClass_inf]
        · simp only [↓reduceIte, ← MeasureAlgebra.evalClass_inf]
    exact hgen Finset.univ
  rw [hatom, MeasureAlgebra.measure_evalClass]

end FinitePartitionMatching

/-! ### 5. Nontriviality Witnesses on the Unit Interval -/

section Witnesses

private lemma half_unitInterval_witness_class :
    ∃ a : MeasureAlgebra (volume : Measure I), a ≠ ⊥ ∧ a ≠ ⊤ := by
  let half : I := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let a : MeasureAlgebra (volume : Measure I) :=
    MeasureAlgebra.mk volume (Set.Iic half) measurableSet_Iic
  have ha_meas : a.measure = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [MeasureAlgebra.measure_mk, unitInterval.volume_Iic]
  have ha_ne_bot : a ≠ ⊥ := fun h ↦ by
    have h0 : a.measure = 0 := by rw [h, MeasureAlgebra.measure_bot]
    rw [ha_meas] at h0; norm_num at h0
  have ha_ne_top : a ≠ ⊤ := fun h ↦ by
    have h1 : a.measure = 1 := by rw [h, MeasureAlgebra.measure_top, measure_univ]
    rw [ha_meas] at h1
    have h2 : (1 / 2 : ℝ) = 1 := by have := congrArg ENNReal.toReal h1; norm_num at this
    norm_num at h2
  exact ⟨a, ha_ne_bot, ha_ne_top⟩

/-- Concrete `[Nontrivial]` witness for binary-product finite-partition matching on
`(unitInterval, volume)`: the half-interval class `a = [[0, 1/2]]` is nontrivial (`a ≠ ⊥` and
`a ≠ ⊤`) and admits a measure-algebra isomorphism
`v : MeasureAlgebraIso volume (volume.prod volume)` with `v a = MeasureAlgebra.prodClass a ⊤`. -/
theorem exists_nontrivial_measureAlgebraIso_prod_unitInterval :
    ∃ (a : MeasureAlgebra (volume : Measure I))
      (v : MeasureAlgebraIso (volume : Measure I)
        ((volume : Measure I).prod (volume : Measure I))),
      a ≠ ⊥ ∧ a ≠ ⊤ ∧ v a = MeasureAlgebra.prodClass a ⊤ := by
  obtain ⟨a, ha_bot, ha_top⟩ := half_unitInterval_witness_class
  obtain ⟨v, hv⟩ := exists_measureAlgebraIso_prod_map_eq (volume : Measure I) (fun _ : Fin 1 ↦ a)
  exact ⟨a, v, ha_bot, ha_top, hv 0⟩

/-- Concrete `[Nontrivial]` witness for countable-product finite-partition matching on
`(unitInterval, volume)`: the half-interval class `a = [[0, 1/2]]` is nontrivial (`a ≠ ⊥` and
`a ≠ ⊤`) and admits a measure-algebra isomorphism
`v : MeasureAlgebraIso volume (Measure.infinitePi (fun _ : ℕ ↦ volume))` with
`v a = MeasureAlgebra.evalClass volume 0 a`. -/
theorem exists_nontrivial_measureAlgebraIso_infinitePi_unitInterval :
    ∃ (a : MeasureAlgebra (volume : Measure I))
      (v : MeasureAlgebraIso (volume : Measure I)
        (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I)))),
      a ≠ ⊥ ∧ a ≠ ⊤ ∧ v a = MeasureAlgebra.evalClass (volume : Measure I) 0 a := by
  obtain ⟨a, ha_bot, ha_top⟩ := half_unitInterval_witness_class
  obtain ⟨v, hv⟩ :=
    exists_measureAlgebraIso_infinitePi_map_eq (ι := ℕ) (volume : Measure I) 0 (fun _ : Fin 1 ↦ a)
  exact ⟨a, v, ha_bot, ha_top, hv 0⟩

end Witnesses

end MeasureTheory
