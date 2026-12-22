/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra.BooleanMetric
public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measure-Preserving Homomorphisms and Automorphisms of Measure Algebras

This file develops the category of measure-preserving Boolean homomorphisms `MeasureAlgebraHom μ ν`,
the topological group `MeasurePreservingAlgebraAut μ` of measure-preserving measure-algebra
automorphisms (bridging `MeasureTheory.MeasureAlgebraAut μ`), and the canonical functor from
almost-everywhere invertible measure-preserving point transformations modulo `μ`-a.e. equality.

## Main Definitions

* `MeasureTheory.MeasureAlgebraHom μ ν`: a `BoundedLatticeHom` between `MeasureAlgebra μ` and
  `MeasureAlgebra ν` preserving the valuation `MeasureAlgebra.measure`.
* `MeasureTheory.MeasureAlgebraHom.ofMeasurePreserving`: the contravariant pullback homomorphism
  induced by `MeasurePreserving T ν μ`.
* `MeasureTheory.MeasurePreservingAlgebraAut μ`: the group of measure-preserving Boolean
  automorphisms of `MeasureAlgebra μ`, equipped with the weak topology of pointwise convergence in
  the Fréchet–Nikodym metric, bridged canonically to `MeasureTheory.MeasureAlgebraAut μ`.
* `MeasureTheory.MeasurePreservingAlgebraAut.weakNbhd`: explicit basic weak neighborhoods
  `{Ψ | ∀ a ∈ F, dist (Ψ a) (Φ a) < ε}`.
* `MeasureTheory.MeasurePreservingAEAut μ` and `MeasureTheory.MeasurePreservingAEMod μ`:
  almost-everywhere invertible measure-preserving point self-maps and their group modulo `=ᵐ[μ]`,
  together with the homomorphism `MeasurePreservingAEMod.toMeasurePreservingAlgebraAut`.

## Main Results

* `MeasureTheory.MeasureAlgebraHom.map_compl`, `MeasureAlgebraHom.injective`,
  `MeasureAlgebraHom.edist_apply`, `MeasureAlgebraHom.isometry`,
  `MeasureAlgebraHom.map_cSup`, `MeasureAlgebraHom.map_cInf`: every measure-preserving Boolean
  homomorphism automatically preserves complements, symmetric differences, order, and (for finite
  measures) countable suprema and infima, and is an isometry for the Fréchet–Nikodym metric.
* `MeasureTheory.MeasurePreservingAlgebraAut.symmDiffDist_eq`,
  `MeasurePreservingAlgebraAut.hasBasis_nhds_weakNbhd`,
  `MeasurePreservingAlgebraAut.instIsTopologicalGroup`,
  `MeasurePreservingAlgebraAut.instPolishSpace`,
  `MeasurePreservingAlgebraAut.polishSpace_of_countablyGenerated`.
* `MeasureTheory.MeasurePreservingAEMod.toMeasurePreservingAlgebraAut_injective`,
  `MeasureTheory.MeasurePreservingAEMod.toMeasurePreservingAlgebraAut_surjective`,
  `MeasureTheory.MeasurePreservingAEMod.mulEquivMeasurePreservingAlgebraAut`: on standard Borel
  probability spaces, `MeasurePreservingAEMod μ` is canonically isomorphic to
  `MeasurePreservingAlgebraAut μ`.

## References

* D. H. Fremlin, *Measure Theory, Vol. 3: Measure Algebras*, Torres Fremlin, 2004, Ch. 32–33.
* P. R. Halmos, *Measure Theory*, Springer GTM 18, Ch. VIII.
* V. I. Bogachev, *Measure Theory*, Vols. 1–2, Springer, 2007.
* Pietro Ursino, *Comparing the Automorphism Group of the Measure Algebra with Some Groups
  Related to the Infinite Permutation Group of the Natural Numbers*, arXiv:math/0312472 (2003)
  (source licensed under CC BY 4.0).
-/

open Set Filter Topology TopologicalSpace
open scoped ENNReal symmDiff

@[expose] public section

namespace MeasureTheory

/-! ### Measure-preserving Boolean homomorphisms -/

section MeasureAlgebraHom

/-- A measure-preserving Boolean homomorphism between the measure algebras of `μ` and `ν`: a
bounded lattice homomorphism preserving `MeasureAlgebra.measure`. Automatically preserves
complements, set differences, symmetric differences, and the Fréchet–Nikodym metric, and is
injective. -/
structure MeasureAlgebraHom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    extends BoundedLatticeHom (MeasureAlgebra μ) (MeasureAlgebra ν) where
  /-- The homomorphism preserves the canonical measure valuation. -/
  measure_map : ∀ a : MeasureAlgebra μ, (toBoundedLatticeHom a).measure = a.measure

namespace MeasureAlgebraHom

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

instance instFunLike :
    FunLike (MeasureAlgebraHom μ ν) (MeasureAlgebra μ) (MeasureAlgebra ν) where
  coe f := f.toBoundedLatticeHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (MeasureAlgebraHom μ ν) (MeasureAlgebra μ) (MeasureAlgebra ν) where
  map_sup f := f.toBoundedLatticeHom.map_sup'
  map_inf f := f.toBoundedLatticeHom.map_inf'
  map_top f := f.toBoundedLatticeHom.map_top'
  map_bot f := f.toBoundedLatticeHom.map_bot'

@[ext]
theorem ext {f g : MeasureAlgebraHom μ ν} (h : ∀ a : MeasureAlgebra μ, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toBoundedLatticeHom (f : MeasureAlgebraHom μ ν) :
    (f.toBoundedLatticeHom : MeasureAlgebra μ → MeasureAlgebra ν) = f := rfl

@[simp]
theorem toBoundedLatticeHom_apply (f : MeasureAlgebraHom μ ν) (a : MeasureAlgebra μ) :
    f.toBoundedLatticeHom a = f a := rfl

@[simp]
theorem measure_apply (f : MeasureAlgebraHom μ ν) (a : MeasureAlgebra μ) :
    (f a).measure = a.measure :=
  f.measure_map a

theorem map_bot (f : MeasureAlgebraHom μ ν) : f ⊥ = ⊥ :=
  f.toBoundedLatticeHom.map_bot'

theorem map_top (f : MeasureAlgebraHom μ ν) : f ⊤ = ⊤ :=
  f.toBoundedLatticeHom.map_top'

theorem map_sup (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    f (a ⊔ b) = f a ⊔ f b :=
  f.toBoundedLatticeHom.map_sup' a b

theorem map_inf (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    f (a ⊓ b) = f a ⊓ f b :=
  f.toBoundedLatticeHom.map_inf' a b

theorem map_compl (f : MeasureAlgebraHom μ ν) (a : MeasureAlgebra μ) :
    f aᶜ = (f a)ᶜ := by
  have hcomp : IsCompl (f a) (f aᶜ) := by
    constructor
    · rw [disjoint_iff, ← map_inf, inf_compl_eq_bot, map_bot]
    · rw [codisjoint_iff, ← map_sup, sup_compl_eq_top, map_top]
  exact hcomp.compl_eq.symm

theorem map_sdiff (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    f (a \ b) = f a \ f b := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq, map_inf, map_compl]

theorem map_symmDiff (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    f (a ∆ b) = f a ∆ f b := by
  rw [symmDiff_def, symmDiff_def, map_sup, map_sdiff, map_sdiff]

theorem map_finset_sup {ι : Type*} (f : MeasureAlgebraHom μ ν) (s : Finset ι)
    (g : ι → MeasureAlgebra μ) :
    f (s.sup g) = s.sup (fun i ↦ f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, ih]

theorem monotone (f : MeasureAlgebraHom μ ν) : Monotone f :=
  OrderHomClass.monotone f

/-- Every measure-preserving Boolean homomorphism is an order embedding: because `measure` is
strictly positive on nonzero elements, `f a ≤ f b ↔ a ≤ b` holds for arbitrary measures. -/
@[simp]
theorem map_le_map_iff (f : MeasureAlgebraHom μ ν) {a b : MeasureAlgebra μ} :
    f a ≤ f b ↔ a ≤ b := by
  constructor
  · intro h
    have h0 : (f (a \ b)).measure = 0 := by
      rw [map_sdiff, sdiff_eq_bot_iff.mpr h, MeasureAlgebra.measure_bot]
    rw [measure_apply, MeasureAlgebra.measure_eq_zero_iff, sdiff_eq_bot_iff] at h0
    exact h0
  · exact fun h ↦ f.monotone h

/-- Every measure-preserving Boolean homomorphism is automatically injective. -/
theorem injective (f : MeasureAlgebraHom μ ν) : Function.Injective f := fun _ _ h ↦
  le_antisymm (f.map_le_map_iff.mp h.le) (f.map_le_map_iff.mp h.ge)

/-- View a `MeasureAlgebraHom` as an `OrderEmbedding`. -/
def toOrderEmbedding (f : MeasureAlgebraHom μ ν) : MeasureAlgebra μ ↪o MeasureAlgebra ν where
  toFun := f
  inj' := f.injective
  map_rel_iff' := f.map_le_map_iff

@[simp]
theorem toOrderEmbedding_apply (f : MeasureAlgebraHom μ ν) (a : MeasureAlgebra μ) :
    f.toOrderEmbedding a = f a := rfl

@[simp]
theorem edist_apply (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    edist (f a) (f b) = edist a b := by
  rw [MeasureAlgebra.edist_eq, MeasureAlgebra.edist_eq, ← map_symmDiff, measure_apply]

@[simp]
theorem dist_apply [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : MeasureAlgebraHom μ ν) (a b : MeasureAlgebra μ) :
    dist (f a) (f b) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← map_symmDiff, measure_apply]

theorem isometry [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : MeasureAlgebraHom μ ν) :
    Isometry f :=
  Isometry.of_dist_eq f.dist_apply

/-- For finite measures, every measure-preserving Boolean homomorphism automatically preserves
countable suprema (`MeasureAlgebra.cSup`). -/
theorem map_cSup [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ι : Type*} [Countable ι]
    (f : MeasureAlgebraHom μ ν) (g : ι → MeasureAlgebra μ) :
    f (MeasureAlgebra.cSup g) = MeasureAlgebra.cSup (fun i ↦ f (g i)) := by
  have hle : MeasureAlgebra.cSup (fun i ↦ f (g i)) ≤ f (MeasureAlgebra.cSup g) :=
    MeasureAlgebra.cSup_le_iff.mpr fun i ↦ f.monotone (MeasureAlgebra.le_cSup g i)
  have hmeas_le : (f (MeasureAlgebra.cSup g)).measure ≤
      (MeasureAlgebra.cSup (fun i ↦ f (g i))).measure := by
    rw [measure_apply,
      MeasureAlgebra.measure_isLUB_eq_iSup_finset (MeasureAlgebra.isLUB_range_cSup g)]
    refine iSup₂_le fun F hF ↦ ?_
    have hF_le : f (F.sup id) ≤ MeasureAlgebra.cSup (fun i ↦ f (g i)) := by
      rw [map_finset_sup]
      refine Finset.sup_le fun a ha ↦ ?_
      obtain ⟨i, rfl⟩ := hF ha
      exact MeasureAlgebra.le_cSup (fun j ↦ f (g j)) i
    simpa only [measure_apply] using MeasureAlgebra.measure_mono hF_le
  have hdiff : (f (MeasureAlgebra.cSup g) \ MeasureAlgebra.cSup (fun i ↦ f (g i))).measure = 0 := by
    have hsplit : (MeasureAlgebra.cSup (fun i ↦ f (g i))).measure +
        (f (MeasureAlgebra.cSup g) \ MeasureAlgebra.cSup (fun i ↦ f (g i))).measure =
        (f (MeasureAlgebra.cSup g)).measure := by
      rw [← MeasureAlgebra.measure_sup_of_disjoint disjoint_sdiff_self_right,
        sup_sdiff_cancel_right hle]
    have hfin : (MeasureAlgebra.cSup (fun i ↦ f (g i))).measure ≠ ∞ :=
      MeasureAlgebra.measure_ne_top _
    have hge : (f (MeasureAlgebra.cSup g)).measure ≤
        (MeasureAlgebra.cSup (fun i ↦ f (g i))).measure + 0 := by
      simpa using hmeas_le
    rw [← hsplit] at hge
    exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp hge) bot_le
  rw [MeasureAlgebra.measure_eq_zero_iff, sdiff_eq_bot_iff] at hdiff
  exact le_antisymm hdiff hle

/-- For finite measures, every measure-preserving Boolean homomorphism automatically preserves
countable infima (`MeasureAlgebra.cInf`). -/
theorem map_cInf [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ι : Type*} [Countable ι]
    (f : MeasureAlgebraHom μ ν) (g : ι → MeasureAlgebra μ) :
    f (MeasureAlgebra.cInf g) = MeasureAlgebra.cInf (fun i ↦ f (g i)) := by
  have h := f.map_cSup (fun i ↦ (g i)ᶜ)
  have hcompl := congrArg compl h
  simp only [MeasureAlgebra.compl_cSup, compl_compl, ← map_compl] at hcompl
  simpa only [compl_compl] using hcompl

/-- The identity measure-preserving Boolean homomorphism on `MeasureAlgebra μ`. -/
def id (μ : Measure X) : MeasureAlgebraHom μ μ where
  toBoundedLatticeHom := BoundedLatticeHom.id (MeasureAlgebra μ)
  measure_map _ := rfl

@[simp]
theorem id_apply (a : MeasureAlgebra μ) : id μ a = a := rfl

/-- Composition of measure-preserving Boolean homomorphisms. -/
def comp (g : MeasureAlgebraHom ν ρ) (f : MeasureAlgebraHom μ ν) : MeasureAlgebraHom μ ρ where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  measure_map a := by
    change (g (f a)).measure = a.measure
    rw [g.measure_apply, f.measure_apply]

@[simp]
theorem comp_apply (g : MeasureAlgebraHom ν ρ) (f : MeasureAlgebraHom μ ν) (a : MeasureAlgebra μ) :
    (g.comp f) a = g (f a) := rfl

@[simp]
theorem comp_id (f : MeasureAlgebraHom μ ν) : f.comp (id μ) = f := by
  ext a; rfl

@[simp]
theorem id_comp (f : MeasureAlgebraHom μ ν) : (id ν).comp f = f := by
  ext a; rfl

theorem comp_assoc {W : Type*} [MeasurableSpace W] {σ : Measure W}
    (h : MeasureAlgebraHom ρ σ) (g : MeasureAlgebraHom ν ρ) (f : MeasureAlgebraHom μ ν) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext a; rfl

/-- Contravariant pullback homomorphism `MeasureAlgebra μ → MeasureAlgebra ν` induced by a
measure-preserving map `T : Y → X` with `MeasurePreserving T ν μ`. -/
def ofMeasurePreserving {T : Y → X} (hT : MeasurePreserving T ν μ) :
    MeasureAlgebraHom μ ν where
  toFun := Quotient.lift
    (fun A : {s : Set X // MeasurableSet s} ↦
      MeasureAlgebra.mk ν (T ⁻¹' A.val) (hT.measurable A.property))
    (fun A B hAB ↦ by
      rw [MeasureAlgebra.mk_eq_mk_iff]
      change μ (A.val ∆ B.val) = 0 at hAB
      rw [← preimage_symmDiff, hT.measure_preimage
          (A.property.symmDiff B.property).nullMeasurableSet, hAB])
  map_sup' := fun a b ↦ by
    refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
    change MeasureAlgebra.mk ν (T ⁻¹' (A ∪ B)) _ =
      MeasureAlgebra.mk ν (T ⁻¹' A) _ ⊔ MeasureAlgebra.mk ν (T ⁻¹' B) _
    rw [← MeasureAlgebra.mk_union, MeasureAlgebra.mk_eq_mk_iff, preimage_union,
      symmDiff_self, Set.bot_eq_empty, measure_empty]
  map_inf' := fun a b ↦ by
    refine MeasureAlgebra.ind (fun A hA ↦ MeasureAlgebra.ind (fun B hB ↦ ?_) b) a
    change MeasureAlgebra.mk ν (T ⁻¹' (A ∩ B)) _ =
      MeasureAlgebra.mk ν (T ⁻¹' A) _ ⊓ MeasureAlgebra.mk ν (T ⁻¹' B) _
    rw [← MeasureAlgebra.mk_inter, MeasureAlgebra.mk_eq_mk_iff, preimage_inter,
      symmDiff_self, Set.bot_eq_empty, measure_empty]
  map_top' := by
    change MeasureAlgebra.mk ν (T ⁻¹' univ) _ = ⊤
    rw [← MeasureAlgebra.mk_univ, MeasureAlgebra.mk_eq_mk_iff, preimage_univ,
      symmDiff_self, Set.bot_eq_empty, measure_empty]
  map_bot' := by
    change MeasureAlgebra.mk ν (T ⁻¹' ∅) _ = ⊥
    rw [← MeasureAlgebra.mk_empty, MeasureAlgebra.mk_eq_mk_iff, preimage_empty,
      symmDiff_self, Set.bot_eq_empty, measure_empty]
  measure_map := fun a ↦ by
    refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
    change (MeasureAlgebra.mk ν (T ⁻¹' A) (hT.measurable hA)).measure =
      (MeasureAlgebra.mk μ A hA).measure
    rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
      hT.measure_preimage hA.nullMeasurableSet]

theorem ofMeasurePreserving_def {T : Y → X} (hT : MeasurePreserving T ν μ)
    (A : Set X) (hA : MeasurableSet A) :
    ofMeasurePreserving hT (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (T ⁻¹' A) (hT.measurable hA) := rfl

@[simp]
theorem ofMeasurePreserving_apply {T : Y → X} (hT : MeasurePreserving T ν μ)
    (A : Set X) (hA : MeasurableSet A) :
    ofMeasurePreserving hT (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (T ⁻¹' A) (hT.measurable hA) := rfl

@[simp]
theorem ofMeasurePreserving_id (μ : Measure X) :
    ofMeasurePreserving (MeasurePreserving.id μ) = id μ := by
  ext a
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  simp

theorem ofMeasurePreserving_comp {T : Z → Y} {S : Y → X}
    (hS : MeasurePreserving S ν μ) (hT : MeasurePreserving T ρ ν) :
    ofMeasurePreserving (hS.comp hT) =
      (ofMeasurePreserving hT).comp (ofMeasurePreserving hS) := by
  ext a
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  simp [Set.preimage_comp]

/-- Two `ν`-almost-everywhere equal measure-preserving maps induce the same `MeasureAlgebraHom`. -/
theorem ofMeasurePreserving_congr_ae {T₁ T₂ : Y → X}
    (hT₁ : MeasurePreserving T₁ ν μ) (hT₂ : MeasurePreserving T₂ ν μ)
    (h : T₁ =ᵐ[ν] T₂) :
    ofMeasurePreserving hT₁ = ofMeasurePreserving hT₂ := by
  ext a
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  rw [ofMeasurePreserving_apply, ofMeasurePreserving_apply, MeasureAlgebra.mk_eq_mk_iff]
  refine measure_mono_null (s := (T₁ ⁻¹' A) ∆ (T₂ ⁻¹' A)) (t := {y | T₁ y ≠ T₂ y}) ?_ ?_
  · intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> intro heq
    · exact h2 (by simpa [heq] using h1)
    · exact h1 (by simpa [heq] using h2)
  · exact h

end MeasureAlgebraHom

end MeasureAlgebraHom

/-! ### Measure-preserving measure-algebra automorphisms -/

section MeasurePreservingAlgebraAut

/-- A measure-preserving automorphism of `MeasureAlgebra μ`: a bijective measure-preserving Boolean
endomorphism of `MeasureAlgebra μ`. -/
structure MeasurePreservingAlgebraAut {X : Type*} [MeasurableSpace X] (μ : Measure X)
    extends MeasureAlgebraHom μ μ where
  /-- The two-sided inverse map on `MeasureAlgebra μ`. -/
  invFun : MeasureAlgebra μ → MeasureAlgebra μ
  /-- `invFun` is a left inverse of `toFun`. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- `invFun` is a right inverse of `toFun`. -/
  right_inv : Function.RightInverse invFun toFun

namespace MeasurePreservingAlgebraAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

instance instEquivLike :
    EquivLike (MeasurePreservingAlgebraAut μ) (MeasureAlgebra μ) (MeasureAlgebra μ) where
  coe Φ := Φ.toMeasureAlgebraHom
  inv Φ := Φ.invFun
  left_inv Φ := Φ.left_inv
  right_inv Φ := Φ.right_inv
  coe_injective' Φ Ψ h hinv := by
    cases Φ with
    | mk f₁ g₁ l₁ r₁ =>
      cases Ψ with
      | mk f₂ g₂ l₂ r₂ =>
        have hhom : f₁ = f₂ := DFunLike.coe_injective h
        subst hhom
        change g₁ = g₂ at hinv
        subst hinv
        rfl

instance instOrderIsoClass :
    OrderIsoClass (MeasurePreservingAlgebraAut μ) (MeasureAlgebra μ) (MeasureAlgebra μ) where
  map_le_map_iff Φ := Φ.toMeasureAlgebraHom.map_le_map_iff

@[ext]
theorem ext {Φ Ψ : MeasurePreservingAlgebraAut μ}
    (h : ∀ a : MeasureAlgebra μ, Φ a = Ψ a) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

@[simp]
theorem coe_toMeasureAlgebraHom (Φ : MeasurePreservingAlgebraAut μ) :
    (Φ.toMeasureAlgebraHom : MeasureAlgebra μ → MeasureAlgebra μ) = Φ := rfl

@[simp]
theorem toMeasureAlgebraHom_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ.toMeasureAlgebraHom a = Φ a := rfl

@[simp]
theorem measure_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    (Φ a).measure = a.measure :=
  Φ.toMeasureAlgebraHom.measure_apply a

theorem map_bot (Φ : MeasurePreservingAlgebraAut μ) : Φ ⊥ = ⊥ :=
  Φ.toMeasureAlgebraHom.map_bot

theorem map_top (Φ : MeasurePreservingAlgebraAut μ) : Φ ⊤ = ⊤ :=
  Φ.toMeasureAlgebraHom.map_top

theorem map_sup (Φ : MeasurePreservingAlgebraAut μ) (a b : MeasureAlgebra μ) :
    Φ (a ⊔ b) = Φ a ⊔ Φ b :=
  Φ.toMeasureAlgebraHom.map_sup a b

theorem map_inf (Φ : MeasurePreservingAlgebraAut μ) (a b : MeasureAlgebra μ) :
    Φ (a ⊓ b) = Φ a ⊓ Φ b :=
  Φ.toMeasureAlgebraHom.map_inf a b

theorem map_compl (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ aᶜ = (Φ a)ᶜ :=
  Φ.toMeasureAlgebraHom.map_compl a

theorem map_sdiff (Φ : MeasurePreservingAlgebraAut μ) (a b : MeasureAlgebra μ) :
    Φ (a \ b) = Φ a \ Φ b :=
  Φ.toMeasureAlgebraHom.map_sdiff a b

theorem map_symmDiff (Φ : MeasurePreservingAlgebraAut μ) (a b : MeasureAlgebra μ) :
    Φ (a ∆ b) = Φ a ∆ Φ b :=
  Φ.toMeasureAlgebraHom.map_symmDiff a b

@[simp]
theorem edist_apply (Φ : MeasurePreservingAlgebraAut μ) (a b : MeasureAlgebra μ) :
    edist (Φ a) (Φ b) = edist a b :=
  Φ.toMeasureAlgebraHom.edist_apply a b

/-- Every measure-preserving measure-algebra automorphism preserves the Fréchet–Nikodym
symmetric-difference metric. -/
@[simp]
theorem symmDiffDist_eq [IsFiniteMeasure μ] (Φ : MeasurePreservingAlgebraAut μ)
    (a b : MeasureAlgebra μ) :
    dist (Φ a) (Φ b) = dist a b :=
  Φ.toMeasureAlgebraHom.dist_apply a b

theorem isometry [IsFiniteMeasure μ] (Φ : MeasurePreservingAlgebraAut μ) :
    Isometry (Φ : MeasureAlgebra μ → MeasureAlgebra μ) :=
  Isometry.of_dist_eq Φ.symmDiffDist_eq

/-- Convert a `MeasurePreservingAlgebraAut μ` to the canonical
`MeasureTheory.MeasureAlgebraAut μ`. -/
def toMeasureAlgebraAut (Φ : MeasurePreservingAlgebraAut μ) : MeasureAlgebraAut μ where
  toOrderIso :=
    { toFun := Φ
      invFun := Φ.invFun
      left_inv := Φ.left_inv
      right_inv := Φ.right_inv
      map_rel_iff' := Φ.toMeasureAlgebraHom.map_le_map_iff }
  measure_map := Φ.measure_apply

/-- Convert a `MeasureTheory.MeasureAlgebraAut μ` to a `MeasurePreservingAlgebraAut μ`. -/
def ofMeasureAlgebraAut (Φ : MeasureAlgebraAut μ) : MeasurePreservingAlgebraAut μ where
  toBoundedLatticeHom :=
    { toFun := Φ
      map_sup' := Φ.map_sup
      map_inf' := Φ.map_inf
      map_top' := Φ.map_top
      map_bot' := Φ.map_bot }
  measure_map := Φ.measure_apply
  invFun := Φ.toOrderIso.symm
  left_inv := Φ.toOrderIso.left_inv
  right_inv := Φ.toOrderIso.right_inv

theorem toMeasureAlgebraAut_def (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ.toMeasureAlgebraAut a = Φ a := rfl

@[simp]
theorem toMeasureAlgebraAut_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ.toMeasureAlgebraAut a = Φ a := rfl

theorem ofMeasureAlgebraAut_def (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    ofMeasureAlgebraAut Φ a = Φ a := rfl

@[simp]
theorem ofMeasureAlgebraAut_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    ofMeasureAlgebraAut Φ a = Φ a := rfl

@[simp]
theorem ofMeasureAlgebraAut_toMeasureAlgebraAut (Φ : MeasurePreservingAlgebraAut μ) :
    ofMeasureAlgebraAut Φ.toMeasureAlgebraAut = Φ := by
  ext a; rfl

@[simp]
theorem toMeasureAlgebraAut_ofMeasureAlgebraAut (Φ : MeasureAlgebraAut μ) :
    (ofMeasureAlgebraAut Φ).toMeasureAlgebraAut = Φ := by
  ext a; rfl

/-- Construct a `MeasurePreservingAlgebraAut μ` from any surjective `MeasureAlgebraHom μ μ`
(injectivity is automatic from measure preservation). -/
noncomputable def ofSurjectiveHom (f : MeasureAlgebraHom μ μ) (hf : Function.Surjective f) :
    MeasurePreservingAlgebraAut μ where
  toMeasureAlgebraHom := f
  invFun := (Equiv.ofBijective f ⟨f.injective, hf⟩).symm
  left_inv := (Equiv.ofBijective f ⟨f.injective, hf⟩).left_inv
  right_inv := (Equiv.ofBijective f ⟨f.injective, hf⟩).right_inv

@[simp]
theorem ofSurjectiveHom_apply (f : MeasureAlgebraHom μ μ) (hf : Function.Surjective f)
    (a : MeasureAlgebra μ) :
    ofSurjectiveHom f hf a = f a := rfl

/-- Countable suprema are preserved by every `MeasurePreservingAlgebraAut` (for any measure). -/
theorem map_cSup {ι : Type*} [Countable ι] (Φ : MeasurePreservingAlgebraAut μ)
    (f : ι → MeasureAlgebra μ) :
    Φ (MeasureAlgebra.cSup f) = MeasureAlgebra.cSup (fun i ↦ Φ (f i)) :=
  Φ.toMeasureAlgebraAut.map_cSup f

/-- Countable infima are preserved by every `MeasurePreservingAlgebraAut` (for any measure). -/
theorem map_cInf {ι : Type*} [Countable ι] (Φ : MeasurePreservingAlgebraAut μ)
    (f : ι → MeasureAlgebra μ) :
    Φ (MeasureAlgebra.cInf f) = MeasureAlgebra.cInf (fun i ↦ Φ (f i)) :=
  Φ.toMeasureAlgebraAut.map_cInf f

/-! #### Group structure (pullback convention matching `MeasureAlgebraAut`) -/

instance instOne : One (MeasurePreservingAlgebraAut μ) where
  one := ofMeasureAlgebraAut 1

/-- Multiplication uses the pullback convention `(Φ * Ψ) a = Ψ (Φ a)`, matching
`MeasureTheory.MeasureAlgebraAut` so that point-map pullback is a covariant group homomorphism. -/
instance instMul : Mul (MeasurePreservingAlgebraAut μ) where
  mul Φ Ψ := ofMeasureAlgebraAut (Φ.toMeasureAlgebraAut * Ψ.toMeasureAlgebraAut)

instance instInv : Inv (MeasurePreservingAlgebraAut μ) where
  inv Φ := ofMeasureAlgebraAut Φ.toMeasureAlgebraAut⁻¹

@[simp]
theorem one_apply (a : MeasureAlgebra μ) : (1 : MeasurePreservingAlgebraAut μ) a = a := rfl

@[simp]
theorem mul_apply (Φ Ψ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    (Φ * Ψ) a = Ψ (Φ a) := rfl

theorem inv_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ⁻¹ a = Φ.invFun a := rfl

@[simp]
theorem inv_apply_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ⁻¹ (Φ a) = a :=
  Φ.left_inv a

@[simp]
theorem apply_inv_apply (Φ : MeasurePreservingAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ (Φ⁻¹ a) = a :=
  Φ.right_inv a

instance instGroup : Group (MeasurePreservingAlgebraAut μ) where
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel Φ := ext fun a ↦ Φ.right_inv a

/-- Canonical group isomorphism between `MeasurePreservingAlgebraAut μ` and
`MeasureTheory.MeasureAlgebraAut μ`. -/
def mulEquivMeasureAlgebraAut (μ : Measure X) :
    MeasurePreservingAlgebraAut μ ≃* MeasureAlgebraAut μ where
  toFun := toMeasureAlgebraAut
  invFun := ofMeasureAlgebraAut
  left_inv := ofMeasureAlgebraAut_toMeasureAlgebraAut
  right_inv := toMeasureAlgebraAut_ofMeasureAlgebraAut
  map_mul' _ _ := MeasureAlgebraAut.ext fun _ ↦ rfl

@[simp]
theorem mulEquivMeasureAlgebraAut_apply (Φ : MeasurePreservingAlgebraAut μ) :
    mulEquivMeasureAlgebraAut μ Φ = Φ.toMeasureAlgebraAut := rfl

@[simp]
theorem mulEquivMeasureAlgebraAut_symm_apply (Φ : MeasureAlgebraAut μ) :
    (mulEquivMeasureAlgebraAut μ).symm Φ = ofMeasureAlgebraAut Φ := rfl

/-! #### Weak topology, weak neighborhood basis, and Polish group structure -/

/-- The weak topology on `MeasurePreservingAlgebraAut μ` (for a finite measure `μ`): the topology
of pointwise convergence on `MeasureAlgebra μ` with respect to the Fréchet–Nikodym metric. -/
noncomputable instance instTopologicalSpace [IsFiniteMeasure μ] :
    TopologicalSpace (MeasurePreservingAlgebraAut μ) :=
  TopologicalSpace.induced
    (fun Φ : MeasurePreservingAlgebraAut μ ↦ (fun a : MeasureAlgebra μ ↦ Φ a))
    Pi.topologicalSpace

theorem isInducing_coeFn [IsFiniteMeasure μ] :
    Topology.IsInducing
      (fun Φ : MeasurePreservingAlgebraAut μ ↦ (fun a : MeasureAlgebra μ ↦ Φ a)) :=
  ⟨rfl⟩

/-- Canonical homeomorphism between `MeasurePreservingAlgebraAut μ` and
`MeasureTheory.MeasureAlgebraAut μ` in their weak topologies. -/
noncomputable def homeomorphMeasureAlgebraAut (μ : Measure X) [IsFiniteMeasure μ] :
    MeasurePreservingAlgebraAut μ ≃ₜ MeasureAlgebraAut μ where
  toFun := toMeasureAlgebraAut
  invFun := ofMeasureAlgebraAut
  left_inv := ofMeasureAlgebraAut_toMeasureAlgebraAut
  right_inv := toMeasureAlgebraAut_ofMeasureAlgebraAut
  continuous_toFun := by
    rw [MeasureAlgebraAut.continuous_iff_forall_eval]
    intro a
    exact (continuous_apply a).comp isInducing_coeFn.continuous
  continuous_invFun := by
    rw [isInducing_coeFn.continuous_iff]
    exact continuous_pi fun a ↦ MeasureAlgebraAut.continuous_eval a

@[simp]
theorem homeomorphMeasureAlgebraAut_apply [IsFiniteMeasure μ]
    (Φ : MeasurePreservingAlgebraAut μ) :
    homeomorphMeasureAlgebraAut μ Φ = Φ.toMeasureAlgebraAut := rfl

@[simp]
theorem homeomorphMeasureAlgebraAut_symm_apply [IsFiniteMeasure μ] (Φ : MeasureAlgebraAut μ) :
    (homeomorphMeasureAlgebraAut μ).symm Φ = ofMeasureAlgebraAut Φ := rfl

theorem continuous_iff_forall_eval [IsFiniteMeasure μ] {Y : Type*} [TopologicalSpace Y]
    {f : Y → MeasurePreservingAlgebraAut μ} :
    Continuous f ↔ ∀ a : MeasureAlgebra μ, Continuous (fun y ↦ f y a) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]
  rfl

theorem continuous_eval [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    Continuous (fun Φ : MeasurePreservingAlgebraAut μ ↦ Φ a) :=
  (continuous_apply a).comp isInducing_coeFn.continuous

theorem tendsto_iff_forall_eval [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι}
    {f : ι → MeasurePreservingAlgebraAut μ} {Φ : MeasurePreservingAlgebraAut μ} :
    Tendsto f l (𝓝 Φ) ↔ ∀ a : MeasureAlgebra μ, Tendsto (fun i ↦ f i a) l (𝓝 (Φ a)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- Explicit basic weak neighborhood around `Φ` determined by a finite set `F` of measure-algebra
elements and a tolerance `ε > 0`. -/
def weakNbhd [IsFiniteMeasure μ] (Φ : MeasurePreservingAlgebraAut μ)
    (F : Finset (MeasureAlgebra μ)) (ε : ℝ) : Set (MeasurePreservingAlgebraAut μ) :=
  {Ψ | ∀ a ∈ F, dist (Ψ a) (Φ a) < ε}

theorem weakNbhd_def [IsFiniteMeasure μ] (Φ : MeasurePreservingAlgebraAut μ)
    (F : Finset (MeasureAlgebra μ)) (ε : ℝ) :
    weakNbhd Φ F ε = {Ψ | ∀ a ∈ F, dist (Ψ a) (Φ a) < ε} := rfl

@[simp]
theorem mem_weakNbhd_iff [IsFiniteMeasure μ] {Φ Ψ : MeasurePreservingAlgebraAut μ}
    {F : Finset (MeasureAlgebra μ)} {ε : ℝ} :
    Ψ ∈ weakNbhd Φ F ε ↔ ∀ a ∈ F, dist (Ψ a) (Φ a) < ε := Iff.rfl

/-- The family `weakNbhd Φ F ε` (`F` finite, `ε > 0`) forms a neighborhood basis of `Φ` in the
weak topology on `MeasurePreservingAlgebraAut μ`. -/
theorem hasBasis_nhds_weakNbhd [IsFiniteMeasure μ] (Φ : MeasurePreservingAlgebraAut μ) :
    (𝓝 Φ).HasBasis (fun p : Finset (MeasureAlgebra μ) × ℝ ↦ 0 < p.2)
      (fun p ↦ weakNbhd Φ p.1 p.2) := by
  rw [Filter.hasBasis_iff]
  intro U
  rw [isInducing_coeFn.nhds_eq_comap, Filter.mem_comap]
  constructor
  · rintro ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi] at hV
    obtain ⟨I, hI, t, ht, hItV⟩ := hV
    have hball : ∀ a : MeasureAlgebra μ, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (Φ a) δ ⊆ t a := fun a ↦
      Metric.mem_nhds_iff.mp (ht a)
    choose δ hδ_pos hδ_sub using hball
    let F : Finset (MeasureAlgebra μ) := hI.toFinset
    by_cases hF : F.Nonempty
    · refine ⟨(F, F.inf' hF δ), ?_, ?_⟩
      · exact (Finset.lt_inf'_iff hF).mpr fun a _ ↦ hδ_pos a
      · intro Ψ hΨ
        refine hVU (hItV fun a haI ↦ hδ_sub a ?_)
        have haF : a ∈ F := hI.mem_toFinset.mpr haI
        exact lt_of_lt_of_le (hΨ a haF) (Finset.inf'_le δ haF)
    · refine ⟨(∅, 1), zero_lt_one, ?_⟩
      intro Ψ _
      refine hVU (hItV fun a haI ↦ ?_)
      exact (hF ⟨a, hI.mem_toFinset.mpr haI⟩).elim
  · rintro ⟨⟨F, ε⟩, hε, hsub⟩
    refine ⟨(F : Set (MeasureAlgebra μ)).pi (fun a ↦ Metric.ball (Φ a) ε), ?_, ?_⟩
    · rw [nhds_pi, Filter.mem_pi]
      exact ⟨(F : Set _), F.finite_toSet, fun a ↦ Metric.ball (Φ a) ε,
        fun a ↦ Metric.ball_mem_nhds (Φ a) hε, Subset.rfl⟩
    · intro Ψ hΨ
      exact hsub fun a ha ↦ hΨ a ha

instance instIsTopologicalGroup [IsFiniteMeasure μ] :
    IsTopologicalGroup (MeasurePreservingAlgebraAut μ) where
  continuous_mul := by
    have h := (homeomorphMeasureAlgebraAut μ).symm.continuous.comp
      (continuous_mul.comp ((homeomorphMeasureAlgebraAut μ).continuous.prodMap
        (homeomorphMeasureAlgebraAut μ).continuous))
    exact h
  continuous_inv := by
    have h := (homeomorphMeasureAlgebraAut μ).symm.continuous.comp
      (continuous_inv.comp (homeomorphMeasureAlgebraAut μ).continuous)
    exact h

instance instT2Space [IsFiniteMeasure μ] : T2Space (MeasurePreservingAlgebraAut μ) :=
  (homeomorphMeasureAlgebraAut μ).isEmbedding.t2Space

instance instPolishSpace [IsFiniteMeasure μ] [SeparableSpace (MeasureAlgebra μ)] :
    PolishSpace (MeasurePreservingAlgebraAut μ) :=
  (homeomorphMeasureAlgebraAut μ).isClosedEmbedding.polishSpace

/-- Whenever `(X, μ)` is a finite measure space whose `σ`-algebra is countably generated, the weak
topology makes `MeasurePreservingAlgebraAut μ` a Polish group. -/
theorem polishSpace_of_countablyGenerated [IsFiniteMeasure μ]
    [MeasurableSpace.CountablyGenerated X] :
    PolishSpace (MeasurePreservingAlgebraAut μ) := by
  have : SeparableSpace (MeasureAlgebra μ) := MeasureAlgebra.separableSpace_of_countablyGenerated
  infer_instance

end MeasurePreservingAlgebraAut

end MeasurePreservingAlgebraAut

/-! ### Measure-preserving point transformations modulo a.e. equality -/

section PointTransformations

/-- An almost-everywhere invertible measure-preserving point transformation on `(X, μ)`: a pair of
measure-preserving self-maps that are mutually inverse `μ`-almost everywhere. -/
structure MeasurePreservingAEAut {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The forward measure-preserving self-map. -/
  toFun : X → X
  /-- The `μ`-a.e. inverse measure-preserving self-map. -/
  invFun : X → X
  /-- The forward map preserves `μ`. -/
  measurePreserving_toFun : MeasurePreserving toFun μ μ
  /-- The inverse map preserves `μ`. -/
  measurePreserving_invFun : MeasurePreserving invFun μ μ
  /-- Left inverse identity `μ`-almost everywhere. -/
  left_inv_ae : invFun ∘ toFun =ᵐ[μ] id
  /-- Right inverse identity `μ`-almost everywhere. -/
  right_inv_ae : toFun ∘ invFun =ᵐ[μ] id

namespace MeasurePreservingAEAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The identity almost-everywhere invertible measure-preserving self-map. -/
def id (μ : Measure X) : MeasurePreservingAEAut μ where
  toFun := _root_.id
  invFun := _root_.id
  measurePreserving_toFun := MeasurePreserving.id μ
  measurePreserving_invFun := MeasurePreserving.id μ
  left_inv_ae := EventuallyEq.rfl
  right_inv_ae := EventuallyEq.rfl

/-- Composition of almost-everywhere invertible measure-preserving self-maps. -/
def comp (f g : MeasurePreservingAEAut μ) : MeasurePreservingAEAut μ where
  toFun := f.toFun ∘ g.toFun
  invFun := g.invFun ∘ f.invFun
  measurePreserving_toFun := f.measurePreserving_toFun.comp g.measurePreserving_toFun
  measurePreserving_invFun := g.measurePreserving_invFun.comp f.measurePreserving_invFun
  left_inv_ae := by
    have h1 : (f.invFun ∘ f.toFun) ∘ g.toFun =ᵐ[μ] g.toFun :=
      g.measurePreserving_toFun.quasiMeasurePreserving.ae_eq_comp f.left_inv_ae
    have h2 : g.invFun ∘ ((f.invFun ∘ f.toFun) ∘ g.toFun) =ᵐ[μ] g.invFun ∘ g.toFun :=
      h1.fun_comp g.invFun
    exact h2.trans g.left_inv_ae
  right_inv_ae := by
    have h1 : (g.toFun ∘ g.invFun) ∘ f.invFun =ᵐ[μ] f.invFun :=
      f.measurePreserving_invFun.quasiMeasurePreserving.ae_eq_comp g.right_inv_ae
    have h2 : f.toFun ∘ ((g.toFun ∘ g.invFun) ∘ f.invFun) =ᵐ[μ] f.toFun ∘ f.invFun :=
      h1.fun_comp f.toFun
    exact h2.trans f.right_inv_ae

/-- The inverse of an almost-everywhere invertible measure-preserving self-map. -/
def symm (f : MeasurePreservingAEAut μ) : MeasurePreservingAEAut μ where
  toFun := f.invFun
  invFun := f.toFun
  measurePreserving_toFun := f.measurePreserving_invFun
  measurePreserving_invFun := f.measurePreserving_toFun
  left_inv_ae := f.right_inv_ae
  right_inv_ae := f.left_inv_ae

@[simp]
theorem id_toFun (μ : Measure X) : (id μ).toFun = _root_.id := rfl

@[simp]
theorem comp_toFun (f g : MeasurePreservingAEAut μ) :
    (f.comp g).toFun = f.toFun ∘ g.toFun := rfl

@[simp]
theorem symm_toFun (f : MeasurePreservingAEAut μ) : f.symm.toFun = f.invFun := rfl

@[simp]
theorem symm_invFun (f : MeasurePreservingAEAut μ) : f.symm.invFun = f.toFun := rfl

/-- If two `MeasurePreservingAEAut`s agree `μ`-a.e., then their inverses also agree `μ`-a.e. -/
theorem invFun_ae_eq_of_toFun_ae_eq {f g : MeasurePreservingAEAut μ}
    (h : f.toFun =ᵐ[μ] g.toFun) : f.invFun =ᵐ[μ] g.invFun := by
  have h1 : f.invFun =ᵐ[μ] (g.invFun ∘ g.toFun) ∘ f.invFun :=
    (f.measurePreserving_invFun.quasiMeasurePreserving.ae_eq_comp g.left_inv_ae).symm
  have h2 : g.toFun ∘ f.invFun =ᵐ[μ] f.toFun ∘ f.invFun :=
    f.measurePreserving_invFun.quasiMeasurePreserving.ae_eq_comp h.symm
  have h3 : g.invFun ∘ (g.toFun ∘ f.invFun) =ᵐ[μ] g.invFun ∘ (f.toFun ∘ f.invFun) :=
    h2.fun_comp g.invFun
  have h4 : g.invFun ∘ (f.toFun ∘ f.invFun) =ᵐ[μ] g.invFun :=
    f.right_inv_ae.fun_comp g.invFun
  exact (h1.trans h3).trans h4

/-- The setoid identifying `MeasurePreservingAEAut μ` elements that agree `μ`-almost everywhere. -/
def aeSetoid (μ : Measure X) : Setoid (MeasurePreservingAEAut μ) where
  r f g := f.toFun =ᵐ[μ] g.toFun
  iseqv :=
    { refl := fun _ ↦ EventuallyEq.rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

theorem aeSetoid_rel_iff {f g : MeasurePreservingAEAut μ} :
    aeSetoid μ f g ↔ f.toFun =ᵐ[μ] g.toFun := Iff.rfl

/-- The measure-algebra automorphism induced by an almost-everywhere invertible measure-preserving
point transformation via pullback of measurable sets. -/
def toMeasurePreservingAlgebraAut (f : MeasurePreservingAEAut μ) :
    MeasurePreservingAlgebraAut μ :=
  MeasurePreservingAlgebraAut.ofMeasureAlgebraAut
    (MeasureAlgebraAut.ofMeasurePreserving f.toFun f.invFun
      f.measurePreserving_toFun f.measurePreserving_invFun f.left_inv_ae f.right_inv_ae)

theorem toMeasurePreservingAlgebraAut_def (f : MeasurePreservingAEAut μ)
    (A : Set X) (hA : MeasurableSet A) :
    f.toMeasurePreservingAlgebraAut (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (f.toFun ⁻¹' A) (f.measurePreserving_toFun.measurable hA) := by
  simp [toMeasurePreservingAlgebraAut, MeasureAlgebraAut.ofMeasurePreserving_apply]

@[simp]
theorem toMeasurePreservingAlgebraAut_apply (f : MeasurePreservingAEAut μ)
    (A : Set X) (hA : MeasurableSet A) :
    f.toMeasurePreservingAlgebraAut (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (f.toFun ⁻¹' A) (f.measurePreserving_toFun.measurable hA) :=
  f.toMeasurePreservingAlgebraAut_def A hA

theorem toMeasurePreservingAlgebraAut_congr_ae {f g : MeasurePreservingAEAut μ}
    (h : f.toFun =ᵐ[μ] g.toFun) :
    f.toMeasurePreservingAlgebraAut = g.toMeasurePreservingAlgebraAut := by
  ext a
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  have hhom := MeasureAlgebraHom.ofMeasurePreserving_congr_ae
    f.measurePreserving_toFun g.measurePreserving_toFun h
  simpa using congrArg (fun φ : MeasureAlgebraHom μ μ ↦ φ (MeasureAlgebra.mk μ A hA)) hhom

end MeasurePreservingAEAut

/-- The group of almost-everywhere invertible measure-preserving point transformations of `(X, μ)`
modulo `μ`-almost-everywhere equality. -/
def MeasurePreservingAEMod {X : Type*} [MeasurableSpace X] (μ : Measure X) : Type _ :=
  Quotient (MeasurePreservingAEAut.aeSetoid μ)

namespace MeasurePreservingAEMod

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Quotient projection from `MeasurePreservingAEAut μ` to `MeasurePreservingAEMod μ`. -/
def mk (f : MeasurePreservingAEAut μ) : MeasurePreservingAEMod μ :=
  Quotient.mk (MeasurePreservingAEAut.aeSetoid μ) f

theorem mk_def (f : MeasurePreservingAEAut μ) :
    mk f = Quotient.mk (MeasurePreservingAEAut.aeSetoid μ) f := rfl

@[simp]
theorem mk_eq_mk_iff {f g : MeasurePreservingAEAut μ} :
    mk f = mk g ↔ f.toFun =ᵐ[μ] g.toFun :=
  Quotient.eq

instance instOne : One (MeasurePreservingAEMod μ) where
  one := mk (MeasurePreservingAEAut.id μ)

instance instMul : Mul (MeasurePreservingAEMod μ) where
  mul := Quotient.lift₂ (fun f g ↦ mk (f.comp g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    apply Quotient.sound
    change f₁.toFun ∘ g₁.toFun =ᵐ[μ] f₂.toFun ∘ g₂.toFun
    have h1 : f₁.toFun ∘ g₁.toFun =ᵐ[μ] f₂.toFun ∘ g₁.toFun :=
      g₁.measurePreserving_toFun.quasiMeasurePreserving.ae_eq_comp hf
    have h2 : f₂.toFun ∘ g₁.toFun =ᵐ[μ] f₂.toFun ∘ g₂.toFun :=
      hg.fun_comp f₂.toFun
    exact h1.trans h2

instance instInv : Inv (MeasurePreservingAEMod μ) where
  inv := Quotient.lift (fun f ↦ mk f.symm) fun _ _ h ↦
    Quotient.sound (MeasurePreservingAEAut.invFun_ae_eq_of_toFun_ae_eq h)

@[simp]
theorem one_eq : (1 : MeasurePreservingAEMod μ) = mk (MeasurePreservingAEAut.id μ) := rfl

@[simp]
theorem mk_mul_mk (f g : MeasurePreservingAEAut μ) : mk f * mk g = mk (f.comp g) := rfl

@[simp]
theorem mk_inv (f : MeasurePreservingAEAut μ) : (mk f)⁻¹ = mk f.symm := rfl

instance instGroup : Group (MeasurePreservingAEMod μ) where
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun f g h ↦ ?_
    exact Quotient.sound EventuallyEq.rfl
  one_mul a := by
    refine Quotient.inductionOn a fun f ↦ ?_
    exact Quotient.sound EventuallyEq.rfl
  mul_one a := by
    refine Quotient.inductionOn a fun f ↦ ?_
    exact Quotient.sound EventuallyEq.rfl
  inv_mul_cancel a := by
    refine Quotient.inductionOn a fun f ↦ ?_
    exact Quotient.sound f.left_inv_ae

/-- Canonical group homomorphism sending an a.e.-equivalence class of invertible measure-preserving
point maps to the induced automorphism in `MeasurePreservingAlgebraAut μ`. -/
def toMeasurePreservingAlgebraAut (μ : Measure X) :
    MeasurePreservingAEMod μ →* MeasurePreservingAlgebraAut μ where
  toFun := Quotient.lift MeasurePreservingAEAut.toMeasurePreservingAlgebraAut
    (fun _ _ h ↦ MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_congr_ae h)
  map_one' := by
    change (MeasurePreservingAEAut.id μ).toMeasurePreservingAlgebraAut = 1
    ext a
    refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
    simp
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y fun f g ↦ ?_
    change (f.comp g).toMeasurePreservingAlgebraAut =
      f.toMeasurePreservingAlgebraAut * g.toMeasurePreservingAlgebraAut
    ext a
    refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
    simp only [MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply,
      MeasurePreservingAEAut.comp_toFun, MeasurePreservingAlgebraAut.mul_apply,
      Set.preimage_comp]

@[simp]
theorem toMeasurePreservingAlgebraAut_mk (f : MeasurePreservingAEAut μ) :
    toMeasurePreservingAlgebraAut μ (mk f) = f.toMeasurePreservingAlgebraAut := rfl

/-- On any standard Borel space, the functor `MeasurePreservingAEMod μ →*
MeasurePreservingAlgebraAut μ` is injective. -/
theorem toMeasurePreservingAlgebraAut_injective [StandardBorelSpace X] (μ : Measure X) :
    Function.Injective (toMeasurePreservingAlgebraAut μ) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun f g h ↦ ?_) hxy
  change mk f = mk g
  rw [mk_eq_mk_iff]
  refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
  have heq := congrArg (fun Φ : MeasurePreservingAlgebraAut μ ↦ Φ (MeasureAlgebra.mk μ A hA)) h
  change f.toMeasurePreservingAlgebraAut (MeasureAlgebra.mk μ A hA) =
    g.toMeasurePreservingAlgebraAut (MeasureAlgebra.mk μ A hA) at heq
  simp only [MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply,
    MeasureAlgebra.mk_eq_mk_iff] at heq
  exact measure_symmDiff_eq_zero_iff.mp heq

/-- On any nonempty standard Borel probability space, every `MeasurePreservingAlgebraAut μ` is
realized by an almost-everywhere invertible measure-preserving point transformation. -/
theorem toMeasurePreservingAlgebraAut_surjective [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Function.Surjective (toMeasurePreservingAlgebraAut μ) := by
  intro Φ
  obtain ⟨T, S, hT, hS, hST, hTS, hact⟩ :=
    Φ.toMeasureAlgebraAut.exists_measurePreserving_realization
  refine ⟨mk ⟨T, S, hT, hS, hST, hTS⟩, ?_⟩
  ext a
  refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
  simpa only [toMeasurePreservingAlgebraAut_mk,
    MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply,
    MeasurePreservingAlgebraAut.toMeasureAlgebraAut_apply] using hact A hA

/-- Canonical group isomorphism `MeasurePreservingAEMod μ ≃* MeasurePreservingAlgebraAut μ` on any
nonempty standard Borel probability space. -/
noncomputable def mulEquivMeasurePreservingAlgebraAut [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreservingAEMod μ ≃* MeasurePreservingAlgebraAut μ :=
  MulEquiv.ofBijective (toMeasurePreservingAlgebraAut μ)
    ⟨toMeasurePreservingAlgebraAut_injective μ, toMeasurePreservingAlgebraAut_surjective μ⟩

@[simp]
theorem mulEquivMeasurePreservingAlgebraAut_apply [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : MeasurePreservingAEMod μ) :
    mulEquivMeasurePreservingAlgebraAut μ x = toMeasurePreservingAlgebraAut μ x := rfl

end MeasurePreservingAEMod

end PointTransformations

/-! ### Non-vacuity witnesses -/

section Examples

/-- Non-vacuity witness on an atomless standard Borel probability space: reflection `x ↦ -x` on
`[-1, 1]` with normalized Lebesgue measure induces a nontrivial involution in
`MeasurePreservingAlgebraAut μ` realizing a nontrivial element of `MeasurePreservingAEMod μ`. -/
theorem exists_nontrivial_measurePreservingAlgebraAut :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Φ : MeasurePreservingAlgebraAut μ),
      Φ ≠ 1 ∧ Φ * Φ = 1 := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (volume.restrict (Icc (-1 : ℝ) 1))
  have hμ_univ : μ univ = 1 := by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc]
    have h2 : ENNReal.ofReal (1 - (-1 : ℝ)) = 2 := by norm_num
    rw [h2, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hneg_mp : MeasurePreserving (Neg.neg : ℝ → ℝ) μ μ := by
    have hvol : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' s = ((-1 : ℝ) * ·) ⁻¹' s := by
        ext x; simp
      rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    have hrest : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-1 : ℝ) 1))
        (volume.restrict (Icc (-1 : ℝ) 1)) := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : (Neg.neg ⁻¹' s) ∩ Icc (-1 : ℝ) 1 = Neg.neg ⁻¹' (s ∩ Icc (-1 : ℝ) 1) := by
        ext x; simp [and_comm]
      rw [hpre, hvol.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet]
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
      hrest.measure_preimage hs.nullMeasurableSet]
  let f : MeasurePreservingAEAut μ :=
    { toFun := Neg.neg
      invFun := Neg.neg
      measurePreserving_toFun := hneg_mp
      measurePreserving_invFun := hneg_mp
      left_inv_ae := Eventually.of_forall fun x ↦ neg_neg x
      right_inv_ae := Eventually.of_forall fun x ↦ neg_neg x }
  let Φ : MeasurePreservingAlgebraAut μ := f.toMeasurePreservingAlgebraAut
  refine ⟨μ, hprob, Φ, ?_, ?_⟩
  · intro h1
    let A : Set ℝ := Ioc (0 : ℝ) 1
    have hA : MeasurableSet A := measurableSet_Ioc
    have heq := congrArg (fun Ψ : MeasurePreservingAlgebraAut μ ↦ Ψ (MeasureAlgebra.mk μ A hA)) h1
    simp only [Φ, f, MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply,
      MeasurePreservingAlgebraAut.one_apply, MeasureAlgebra.mk_eq_mk_iff] at heq
    have hsub : A ⊆ (Neg.neg ⁻¹' A) ∆ A := fun x hx ↦ Or.inr ⟨hx, fun hneg ↦ by
      simp only [A, mem_preimage, mem_Ioc] at hneg hx; linarith⟩
    have hμA0 : μ A = 0 := measure_mono_null hsub heq
    have hμA_pos : μ A ≠ 0 := by
      have hAIcc : A ∩ Icc (-1 : ℝ) 1 = A := inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
      simp only [μ, A, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc, hAIcc, Real.volume_Ioc]
      norm_num
    exact hμA_pos hμA0
  · ext a
    refine MeasureAlgebra.ind (fun A hA ↦ ?_) a
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' ((Neg.neg : ℝ → ℝ) ⁻¹' A) = A := by
      ext x
      simp only [mem_preimage, neg_neg]
    simp only [Φ, f, MeasurePreservingAlgebraAut.mul_apply,
      MeasurePreservingAEAut.toMeasurePreservingAlgebraAut_apply,
      MeasurePreservingAlgebraAut.one_apply, hpre]

/-- Non-vacuity witness for a strictly non-surjective `MeasureAlgebraHom`: first-coordinate
pullback along `Prod.fst` from the product of an atomless probability space with itself embeds
`MeasureAlgebra μ` strictly into `MeasureAlgebra (μ.prod μ)`. -/
theorem exists_nonSurjective_measureAlgebraHom :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (φ : MeasureAlgebraHom μ (μ.prod μ)),
      ¬ Function.Surjective φ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ]
  let φ : MeasureAlgebraHom μ (μ.prod μ) :=
    MeasureAlgebraHom.ofMeasurePreserving (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ))
  refine ⟨μ, hprob, φ, ?_⟩
  intro hsurj
  let B : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) (1 / 2)
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Icc
  obtain ⟨a, ha⟩ := hsurj (MeasureAlgebra.mk (μ.prod μ) B hB)
  refine MeasureAlgebra.ind (fun A hA ha' ↦ ?_) a ha
  simp only [φ, MeasureAlgebraHom.ofMeasurePreserving_apply, MeasureAlgebra.mk_eq_mk_iff] at ha'
  have hfst : Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [hfst] at ha'
  let S₁ : Set (ℝ × ℝ) := A ×ˢ Ioc (1 / 2 : ℝ) 1
  let S₂ : Set (ℝ × ℝ) := Aᶜ ×ˢ Icc (0 : ℝ) (1 / 2)
  have hS₁_sub : S₁ ⊆ (A ×ˢ univ) ∆ B := fun p hp ↦ Or.inl ⟨⟨hp.1, trivial⟩, fun hB' ↦ by
    have h1 := hp.2.1; have h2 := hB'.2.2; linarith⟩
  have hS₂_sub : S₂ ⊆ (A ×ˢ univ) ∆ B := fun p hp ↦ Or.inr ⟨⟨trivial, hp.2⟩, fun hA' ↦ hp.1 hA'.1⟩
  have h1 : (μ.prod μ) S₁ = 0 := measure_mono_null hS₁_sub ha'
  have h2 : (μ.prod μ) S₂ = 0 := measure_mono_null hS₂_sub ha'
  rw [Measure.prod_prod] at h1 h2
  have hpos1 : μ (Ioc (1 / 2 : ℝ) 1) ≠ 0 := by
    have hsub : Ioc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ioc (1 / 2 : ℝ) 1 :=
      inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    simp only [μ, Measure.restrict_apply measurableSet_Ioc, hsub, Real.volume_Ioc]
    norm_num
  have hpos2 : μ (Icc (0 : ℝ) (1 / 2)) ≠ 0 := by
    have hsub : Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) :=
      inter_eq_left.mpr fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    simp only [μ, Measure.restrict_apply measurableSet_Icc, hsub, Real.volume_Icc]
    norm_num
  have hA0 : μ A = 0 := (mul_eq_zero.mp h1).resolve_right hpos1
  have hAc0 : μ Aᶜ = 0 := (mul_eq_zero.mp h2).resolve_right hpos2
  have htot : μ univ = 0 := by
    rw [← union_compl_self A, measure_union disjoint_compl_right hA.compl, hA0, hAc0, add_zero]
  rw [measure_univ] at htot
  exact one_ne_zero htot

end Examples

end MeasureTheory
