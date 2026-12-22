module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Algebra.Group.Baire

/-!
# Probability-Space Automorphism Groups and the Glasner–Tsirelson–Weiss Correspondence

This module develops the automorphism group `MeasureTheory.MeasureAlgebraAut μ` of the measure
algebra `MeasureTheory.MeasureAlgebra μ` of a measure space `(Ω, μ)`, its weak topology and Polish
group structure for standard probability spaces, the point realization theorem for Boolean
isometries (`MeasureAlgebraAut.exists_measurePreserving_realization`), and the
Glasner–Tsirelson–Weiss correspondence between measurable a.e.-probability-preserving actions
(`MeasureTheory.IsAEProbabilityPreservingAction`) of a Polish group `G` and continuous
homomorphisms `G →* MeasureAlgebraAut μ`.

## Main declarations

- `MeasureTheory.MeasureAlgebraAut`: group of measure-preserving order automorphisms of
  `MeasureTheory.MeasureAlgebra μ`, with `EquivLike`/`OrderIsoClass`/`Group` instances,
  composition-matching multiplication `(Φ * Ψ) a = Ψ (Φ a)`, and
  `MeasureAlgebraAut.ofMeasurePreserving`.
- `MeasureTheory.MeasureAlgebraAut.instTopologicalSpace`,
  `MeasureTheory.MeasureAlgebraAut.instIsTopologicalGroup`,
  `MeasureTheory.MeasureAlgebra.instSeparableSpaceOfStandardBorel`,
  `MeasureTheory.MeasureAlgebraAut.instPolishSpace`: weak topology on `MeasureAlgebraAut μ`,
  topological group structure, separability of `MeasureAlgebra μ` for standard probability spaces,
  and Polishness of `MeasureAlgebraAut μ`.
- `MeasureTheory.MeasureAlgebraAut.exists_measurePreserving_realization`,
  `MeasureTheory.ae_eq_of_forall_preimage_ae_eq`: point realization of Boolean measure-algebra
  automorphisms on standard probability spaces and uniqueness up to `μ`-a.e. equality.
- `MeasureTheory.IsAEProbabilityPreservingAction`,
  `MeasureTheory.isAEProbabilityPreservingAction_def`,
  `MeasureTheory.isAEProbabilityPreservingAction_iff`,
  `MeasureTheory.IsAEProbabilityPreservingAction.toMeasureAlgebraAutHom`,
  `MeasureTheory.IsAEProbabilityPreservingAction.continuous_toMeasureAlgebraAutHom`,
  `MeasureTheory.exists_isAEProbabilityPreservingAction_of_continuous_hom`:
  the Glasner–Tsirelson–Weiss correspondence between measurable probability-preserving actions of a
  Polish group `G` and continuous homomorphisms `G →* MeasureAlgebraAut μ`.
- `MeasureTheory.exists_nontrivial_measureAlgebraAut_real`,
  `MeasureTheory.exists_not_isAEProbabilityPreservingAction_real`:
  `[Nontrivial]` positive and negative witnesses on Borel `ℝ`.

## References

* Nachi Avraham-Re'em, Emmanuel Roy, *Ergodicity and weak mixing for group-indexed infinitely
  divisible stationary processes*, arXiv:2601.17988 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

/-! ### 1. Automorphism Group of a Measure Algebra -/

section MeasureAlgebraAut

/-- Group of measure-preserving Boolean automorphisms of `MeasureTheory.MeasureAlgebra μ`.
Multiplication follows pullback order `(Φ * Ψ) a = Ψ (Φ a)` so that `T ↦ (A ↦ T⁻¹' A)` is a
group homomorphism. -/
structure MeasureAlgebraAut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Underlying order automorphism of `MeasureTheory.MeasureAlgebra μ`. -/
  toOrderIso : MeasureAlgebra μ ≃o MeasureAlgebra μ
  /-- Preservation of the measure valuation $\bar{\mu}$. -/
  measure_map : ∀ a : MeasureAlgebra μ, (toOrderIso a).measure = a.measure

namespace MeasureAlgebraAut

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `MeasureTheory.MeasureAlgebraAut μ` coerces to bijections of
`MeasureTheory.MeasureAlgebra μ`. -/
instance instEquivLike : EquivLike (MeasureAlgebraAut μ) (MeasureAlgebra μ) (MeasureAlgebra μ) where
  coe Φ := Φ.toOrderIso
  inv Φ := Φ.toOrderIso.symm
  left_inv Φ := Φ.toOrderIso.left_inv
  right_inv Φ := Φ.toOrderIso.right_inv
  coe_injective' Φ Ψ h _ := by
    cases Φ; cases Ψ
    congr 1
    exact OrderIso.ext h

/-- Elements of `MeasureTheory.MeasureAlgebraAut μ` act as order isomorphisms. -/
instance instOrderIsoClass :
    OrderIsoClass (MeasureAlgebraAut μ) (MeasureAlgebra μ) (MeasureAlgebra μ) where
  map_le_map_iff Φ := Φ.toOrderIso.map_rel_iff'

@[ext]
theorem ext {Φ Ψ : MeasureAlgebraAut μ} (h : ∀ a : MeasureAlgebra μ, Φ a = Ψ a) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Definitional unfolding of coercion on `MeasureTheory.MeasureAlgebraAut`. -/
theorem coe_toOrderIso (Φ : MeasureAlgebraAut μ) : (Φ.toOrderIso : MeasureAlgebra μ → _) = Φ :=
  rfl

@[simp, grind =]
theorem toOrderIso_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ.toOrderIso a = Φ a := rfl

@[grind =]
theorem map_bot (Φ : MeasureAlgebraAut μ) : Φ ⊥ = ⊥ := Φ.toOrderIso.map_bot

@[grind =]
theorem map_top (Φ : MeasureAlgebraAut μ) : Φ ⊤ = ⊤ := Φ.toOrderIso.map_top

@[grind =]
theorem map_sup (Φ : MeasureAlgebraAut μ) (a b : MeasureAlgebra μ) : Φ (a ⊔ b) = Φ a ⊔ Φ b :=
  Φ.toOrderIso.map_sup a b

@[grind =]
theorem map_inf (Φ : MeasureAlgebraAut μ) (a b : MeasureAlgebra μ) : Φ (a ⊓ b) = Φ a ⊓ Φ b :=
  Φ.toOrderIso.map_inf a b

@[grind =]
theorem map_compl (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) : Φ aᶜ = (Φ a)ᶜ :=
  map_compl' Φ a

@[grind =]
theorem map_sdiff (Φ : MeasureAlgebraAut μ) (a b : MeasureAlgebra μ) : Φ (a \ b) = Φ a \ Φ b :=
  map_sdiff' Φ a b

@[grind =]
theorem map_symmDiff (Φ : MeasureAlgebraAut μ) (a b : MeasureAlgebra μ) : Φ (a ∆ b) = Φ a ∆ Φ b :=
  map_symmDiff' Φ a b

@[simp, grind =]
theorem measure_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    (Φ a).measure = a.measure :=
  Φ.measure_map a

@[simp, grind =]
theorem dist_apply [IsFiniteMeasure μ] (Φ : MeasureAlgebraAut μ) (a b : MeasureAlgebra μ) :
    dist (Φ a) (Φ b) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← map_symmDiff, measure_apply]

/-- A measure-algebra automorphism is an isometry for finite `μ`. -/
theorem isometry [IsFiniteMeasure μ] (Φ : MeasureAlgebraAut μ) :
    Isometry (Φ : MeasureAlgebra μ → _) :=
  Isometry.of_dist_eq Φ.dist_apply

/-- Identity automorphism of `MeasureTheory.MeasureAlgebra μ`. -/
instance instOne : One (MeasureAlgebraAut μ) where
  one := ⟨OrderIso.refl _, fun _ ↦ rfl⟩

/-- Pullback-ordered multiplication `(Φ * Ψ) a = Ψ (Φ a)` on `MeasureTheory.MeasureAlgebraAut μ`. -/
instance instMul : Mul (MeasureAlgebraAut μ) where
  mul Φ Ψ := ⟨Φ.toOrderIso.trans Ψ.toOrderIso, fun a ↦ by simp⟩

/-- Inverse automorphism on `MeasureTheory.MeasureAlgebraAut μ`. -/
instance instInv : Inv (MeasureAlgebraAut μ) where
  inv Φ := ⟨Φ.toOrderIso.symm, fun a ↦ by
    have h := Φ.measure_map (Φ.toOrderIso.symm a)
    simpa only [OrderIso.apply_symm_apply] using h.symm⟩

@[simp, grind =]
theorem one_apply (a : MeasureAlgebra μ) : (1 : MeasureAlgebraAut μ) a = a := rfl

@[simp, grind =]
theorem mul_apply (Φ Ψ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    (Φ * Ψ) a = Ψ (Φ a) := rfl

@[grind =]
theorem inv_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ⁻¹ a = Φ.toOrderIso.symm a := rfl

@[simp, grind =]
theorem inv_apply_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ⁻¹ (Φ a) = a :=
  Φ.toOrderIso.symm_apply_apply a

@[simp, grind =]
theorem apply_inv_apply (Φ : MeasureAlgebraAut μ) (a : MeasureAlgebra μ) :
    Φ (Φ⁻¹ a) = a :=
  Φ.toOrderIso.apply_symm_apply a

/-- Group structure on `MeasureTheory.MeasureAlgebraAut μ` with `(Φ * Ψ) a = Ψ (Φ a)`. -/
instance instGroup : Group (MeasureAlgebraAut μ) where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel Φ := by
    ext a
    simp only [mul_apply, inv_apply, one_apply]
    exact apply_inv_apply Φ a

/-- Construct the measure-algebra automorphism induced by an a.e.-invertible measure-preserving
transformation `(T, S)` via `A ↦ T ⁻¹' A`. -/
def ofMeasurePreserving (T S : Ω → Ω) (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id) : MeasureAlgebraAut μ where
  toOrderIso :=
    { toFun := Quotient.map (fun A ↦ ⟨T ⁻¹' A.val, hT.measurable A.property⟩) fun A B h ↦ by
        change μ ((T ⁻¹' A.val) ∆ (T ⁻¹' B.val)) = 0
        rw [← preimage_symmDiff, hT.measure_preimage
            (A.property.symmDiff B.property).nullMeasurableSet]
        exact h
      invFun := Quotient.map (fun A ↦ ⟨S ⁻¹' A.val, hS.measurable A.property⟩) fun A B h ↦ by
        change μ ((S ⁻¹' A.val) ∆ (S ⁻¹' B.val)) = 0
        rw [← preimage_symmDiff, hS.measure_preimage
            (A.property.symmDiff B.property).nullMeasurableSet]
        exact h
      left_inv := Quotient.ind fun A ↦ Quotient.sound <| by
        change μ ((S ⁻¹' (T ⁻¹' A.val)) ∆ A.val) = 0
        rw [measure_symmDiff_eq_zero_iff]
        filter_upwards [hTS] with ω hω
        simp only [mem_preimage]
        rw [← comp_apply (f := T) (g := S), hω, id_eq]
      right_inv := Quotient.ind fun A ↦ Quotient.sound <| by
        change μ ((T ⁻¹' (S ⁻¹' A.val)) ∆ A.val) = 0
        rw [measure_symmDiff_eq_zero_iff]
        filter_upwards [hST] with ω hω
        simp only [mem_preimage]
        rw [← comp_apply (f := S) (g := T), hω, id_eq]
      map_rel_iff' := by
        intro q₁ q₂
        induction q₁ using Quotient.ind with | _ A =>
        induction q₂ using Quotient.ind with | _ B =>
        change μ ((T ⁻¹' A.val) \ (T ⁻¹' B.val)) = 0 ↔ μ (A.val \ B.val) = 0
        rw [← preimage_sdiff, hT.measure_preimage (A.property.diff B.property).nullMeasurableSet] }
  measure_map := by
    intro q
    induction q using MeasureAlgebra.ind with | _ A hA =>
    change (MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA)).measure =
      (MeasureAlgebra.mk μ A hA).measure
    rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
      hT.measure_preimage hA.nullMeasurableSet]

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.ofMeasurePreserving`. -/
theorem ofMeasurePreserving_def (T S : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    (A : Set Ω) (hA : MeasurableSet A) :
    ofMeasurePreserving T S hT hS hST hTS (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) :=
  rfl

@[simp, grind =]
theorem ofMeasurePreserving_apply (T S : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    (A : Set Ω) (hA : MeasurableSet A) :
    ofMeasurePreserving T S hT hS hST hTS (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) :=
  rfl

@[simp, grind =]
theorem ofMeasurePreserving_symm_apply (T S : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    (A : Set Ω) (hA : MeasurableSet A) :
    (ofMeasurePreserving T S hT hS hST hTS)⁻¹ (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (S ⁻¹' A) (hS.measurable hA) :=
  rfl

end MeasureAlgebraAut

end MeasureAlgebraAut

/-! ### 2. Weak Topology, Topological Group, Separability, and Polishness -/

section WeakTopologyAndPolish

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace MeasureAlgebra

/-- For a standard Borel space equipped with a finite measure, `MeasureAlgebra μ` is separable. -/
instance instSeparableSpaceOfStandardBorel [StandardBorelSpace Ω] [IsFiniteMeasure μ] :
    SeparableSpace (MeasureAlgebra μ) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 1 μ) := inferInstance
  exact (MeasureAlgebra.isometry_toLp (μ := μ)).isEmbedding.separableSpace

private lemma sup_symmDiff_sup_le_measureAlgebra (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    (a₁ ⊔ b₁) ∆ (a₂ ⊔ b₂) ≤ (a₁ ∆ a₂) ⊔ (b₁ ∆ b₂) := by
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

private lemma measure_ne_top_measureAlgebra [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    a.measure ≠ ∞ := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ A

private lemma dist_sup_le_measureAlgebra [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊔ b₁) (a₂ ⊔ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono (sup_symmDiff_sup_le_measureAlgebra a₁ a₂ b₁ b₂)
  have h2 : ((a₁ ∆ a₂) ⊔ (b₁ ∆ b₂)).measure ≤ (a₁ ∆ a₂).measure + (b₁ ∆ b₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (a₁ ∆ a₂) (b₁ ∆ b₂)).le
  have hf1 := measure_ne_top_measureAlgebra (a₁ ∆ a₂)
  have hf2 := measure_ne_top_measureAlgebra (b₁ ∆ b₂)
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

private lemma continuous_sup_measureAlgebra [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊔ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₁, b₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a₂, b₂⟩ h ↦ ?_⟩
  calc dist (a₂ ⊔ b₂) (a₁ ⊔ b₁) ≤ dist a₂ a₁ + dist b₂ b₁ := dist_sup_le_measureAlgebra _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

private lemma continuous_measure_toReal [IsFiniteMeasure μ] :
    Continuous (fun a : MeasureAlgebra μ ↦ a.measure.toReal) := by
  have heq : (fun a : MeasureAlgebra μ ↦ a.measure.toReal) = fun a ↦ dist a ⊥ := by
    ext a; rw [MeasureAlgebra.dist_eq, symmDiff_bot]
  exact heq ▸ continuous_id.dist continuous_const

private lemma measure_eq_iff_toReal_eq [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    a.measure = b.measure ↔ a.measure.toReal = b.measure.toReal :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top_measureAlgebra a)
    (measure_ne_top_measureAlgebra b)).symm

end MeasureAlgebra

namespace MeasureAlgebraAut

/-- Weak topology on `MeasureAlgebraAut μ` induced by the evaluation map `Φ ↦ (a ↦ Φ a)` into
`MeasureAlgebra μ → MeasureAlgebra μ`. -/
noncomputable instance instTopologicalSpace [IsFiniteMeasure μ] :
    TopologicalSpace (MeasureAlgebraAut μ) :=
  TopologicalSpace.induced (fun Φ : MeasureAlgebraAut μ ↦ (fun a : MeasureAlgebra μ ↦ Φ a))
    Pi.topologicalSpace

/-- The evaluation coercion `Φ ↦ (a ↦ Φ a)` is topologically inducing. -/
theorem isInducing_coeFn [IsFiniteMeasure μ] :
    IsInducing (fun Φ : MeasureAlgebraAut μ ↦ (fun a : MeasureAlgebra μ ↦ Φ a)) := ⟨rfl⟩

/-- Continuity into `MeasureAlgebraAut μ` is equivalent to pointwise continuity at each element of
`MeasureAlgebra μ`. -/
theorem continuous_iff_forall_eval [IsFiniteMeasure μ] {X : Type*} [TopologicalSpace X]
    {f : X → MeasureAlgebraAut μ} :
    Continuous f ↔ ∀ a : MeasureAlgebra μ, Continuous (fun x ↦ f x a) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Pointwise evaluation `Φ ↦ Φ a` on `MeasureAlgebraAut μ` is continuous. -/
@[fun_prop]
theorem continuous_eval [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    Continuous (fun Φ : MeasureAlgebraAut μ ↦ Φ a) :=
  continuous_iff_forall_eval.mp continuous_id a

private lemma tendsto_eval_of_tendsto_inv [IsFiniteMeasure μ] {X : Type*} {l : Filter X}
    {f : X → MeasureAlgebraAut μ} {Φ₀ : MeasureAlgebraAut μ}
    (hf : ∀ a : MeasureAlgebra μ, Tendsto (fun x ↦ f x a) l (𝓝 (Φ₀ a))) (a : MeasureAlgebra μ) :
    Tendsto (fun x ↦ (f x)⁻¹ a) l (𝓝 (Φ₀⁻¹ a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hf (Φ₀⁻¹ a))) ε hε] with x hx
  have hdist : dist ((f x)⁻¹ a) (Φ₀⁻¹ a) = dist (f x (Φ₀⁻¹ a)) (Φ₀ (Φ₀⁻¹ a)) := by
    calc dist ((f x)⁻¹ a) (Φ₀⁻¹ a)
        = dist (f x ((f x)⁻¹ a)) (f x (Φ₀⁻¹ a)) := ((f x).dist_apply _ _).symm
      _ = dist (Φ₀ (Φ₀⁻¹ a)) (f x (Φ₀⁻¹ a)) := by rw [apply_inv_apply, apply_inv_apply]
      _ = dist (f x (Φ₀⁻¹ a)) (Φ₀ (Φ₀⁻¹ a)) := dist_comm _ _
  rwa [hdist]

private lemma continuous_mul_aux [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebraAut μ × MeasureAlgebraAut μ ↦ p.1 * p.2) := by
  rw [continuous_iff_forall_eval]
  intro a
  rw [continuous_iff_continuousAt]
  rintro ⟨Φ₀, Ψ₀⟩
  rw [ContinuousAt, nhds_prod_eq, Metric.tendsto_nhds]
  intro ε hε
  have h1 : {Φ : MeasureAlgebraAut μ | dist (Φ a) (Φ₀ a) < ε / 2} ∈ 𝓝 Φ₀ :=
    (continuous_eval a).continuousAt.tendsto (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : {Ψ : MeasureAlgebraAut μ | dist (Ψ (Φ₀ a)) (Ψ₀ (Φ₀ a)) < ε / 2} ∈ 𝓝 Ψ₀ :=
    (continuous_eval (Φ₀ a)).continuousAt.tendsto (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [Filter.prod_mem_prod h1 h2] with ⟨Φ, Ψ⟩ ⟨hΦ, hΨ⟩
  change dist (Ψ (Φ a)) (Ψ₀ (Φ₀ a)) < ε
  calc dist (Ψ (Φ a)) (Ψ₀ (Φ₀ a))
      ≤ dist (Ψ (Φ a)) (Ψ (Φ₀ a)) + dist (Ψ (Φ₀ a)) (Ψ₀ (Φ₀ a)) := dist_triangle _ _ _
    _ = dist (Φ a) (Φ₀ a) + dist (Ψ (Φ₀ a)) (Ψ₀ (Φ₀ a)) := by rw [Ψ.dist_apply]
    _ < ε / 2 + ε / 2 := add_lt_add hΦ hΨ
    _ = ε := add_halves ε

private lemma continuous_inv_aux [IsFiniteMeasure μ] :
    Continuous (fun Φ : MeasureAlgebraAut μ ↦ Φ⁻¹) :=
  continuous_iff_forall_eval.mpr fun a ↦ continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_eval_of_tendsto_inv (fun b ↦ (continuous_eval b).continuousAt) a

/-- For any finite measure `μ`, `MeasureAlgebraAut μ` with the weak topology is a topological
group. -/
instance instIsTopologicalGroup [IsFiniteMeasure μ] :
    IsTopologicalGroup (MeasureAlgebraAut μ) where
  continuous_mul := continuous_mul_aux
  continuous_inv := continuous_inv_aux

/-- `MeasureAlgebraAut μ` is Hausdorff in the weak topology. -/
instance instT2Space [IsFiniteMeasure μ] : T2Space (MeasureAlgebraAut μ) :=
  T2Space.of_injective_continuous DFunLike.coe_injective (continuous_pi continuous_eval)

private noncomputable def evalDensePair
    (d : ℕ → MeasureAlgebra μ) (Φ : MeasureAlgebraAut μ) :
    (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ) :=
  (fun n ↦ Φ (d n), fun n ↦ Φ⁻¹ (d n))

private lemma isInducing_evalDensePair [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) :
    IsInducing (evalDensePair (μ := μ) d) := by
  refine isInducing_iff_nhds.mpr fun Φ₀ ↦ le_antisymm ?_ ?_
  · exact ((continuous_pi fun n ↦ continuous_eval (d n)).prodMk
      (continuous_pi fun n ↦ (continuous_eval (d n)).comp continuous_inv)).continuousAt.le_comap
  · rw [isInducing_coeFn.nhds_eq_comap, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
    intro a
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ a)
      (ε / 3) (by positivity)
    have hn' : dist (d n) a < ε / 3 := by rwa [dist_comm]
    have hcont_n : Tendsto (fun Φ : MeasureAlgebraAut μ ↦ Φ (d n))
        (comap (evalDensePair (μ := μ) d) (𝓝 (evalDensePair d Φ₀))) (𝓝 (Φ₀ (d n))) := by
      have hfst : Tendsto (fun p : (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ) ↦ p.1 n)
          (𝓝 (evalDensePair d Φ₀)) (𝓝 (Φ₀ (d n))) :=
        ((continuous_apply n).comp continuous_fst).continuousAt
      exact hfst.comp tendsto_comap
    filter_upwards [Metric.tendsto_nhds.mp hcont_n (ε / 3) (by positivity)] with Φ hΦ
    calc dist (Φ a) (Φ₀ a)
        ≤ dist (Φ a) (Φ (d n)) + dist (Φ (d n)) (Φ₀ (d n)) + dist (Φ₀ (d n)) (Φ₀ a) :=
          dist_triangle4 _ _ _ _
      _ = dist a (d n) + dist (Φ (d n)) (Φ₀ (d n)) + dist (d n) a := by
          rw [Φ.dist_apply, Φ₀.dist_apply]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hn hΦ) hn'
      _ = ε := by ring

private lemma injective_evalDensePair [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) :
    Function.Injective (evalDensePair (μ := μ) d) := fun Φ Ψ h ↦ by
  ext a
  exact congrFun (hd.equalizer Φ.isometry.continuous Ψ.isometry.continuous
    (funext fun n ↦ congrFun (congrArg Prod.fst h) n)) a

private lemma exists_approx_index {d : ℕ → MeasureAlgebra μ} [IsFiniteMeasure μ]
    (hd : DenseRange d) (a : MeasureAlgebra μ) (k : ℕ) :
    ∃ m : ℕ, dist a (d m) < (1 / 2 : ℝ) ^ k :=
  Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ a) ((1 / 2 : ℝ) ^ k) (by positivity)

private lemma tendsto_dense_approx_index [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) (a : MeasureAlgebra μ) :
    Tendsto (fun k ↦ d (Classical.choose (exists_approx_index hd a k))) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
  rw [dist_comm]
  exact (Classical.choose_spec (exists_approx_index hd a k)).le

private noncomputable def extendIsometryFromDense [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) (w : ℕ → MeasureAlgebra μ)
    (a : MeasureAlgebra μ) : MeasureAlgebra μ :=
  limUnder atTop (fun k : ℕ ↦ w (Classical.choose (exists_approx_index hd a k)))

private lemma tendsto_extendIsometryFromDense [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) {w : ℕ → MeasureAlgebra μ}
    (hw : ∀ m n, dist (w m) (w n) = dist (d m) (d n)) (a : MeasureAlgebra μ) :
    Tendsto (fun k : ℕ ↦ w (Classical.choose (exists_approx_index hd a k))) atTop
      (𝓝 (extendIsometryFromDense hd w a)) := by
  let idx : ℕ → ℕ := fun k ↦ Classical.choose (exists_approx_index hd a k)
  have hcauchy : CauchySeq (fun k ↦ w (idx k)) := by
    have hd_cauchy : CauchySeq (fun k ↦ d (idx k)) := (tendsto_dense_approx_index hd a).cauchySeq
    rw [Metric.cauchySeq_iff] at hd_cauchy ⊢
    simpa only [hw] using hd_cauchy
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : extendIsometryFromDense hd w a = L := hL.limUnder_eq
  rwa [heq]

private lemma dist_extendIsometryFromDense [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) {w : ℕ → MeasureAlgebra μ}
    (hw : ∀ m n, dist (w m) (w n) = dist (d m) (d n)) (a b : MeasureAlgebra μ) :
    dist (extendIsometryFromDense hd w a) (extendIsometryFromDense hd w b) = dist a b := by
  have h1 := (tendsto_extendIsometryFromDense hd hw a).dist
    (tendsto_extendIsometryFromDense hd hw b)
  have h2 := (tendsto_dense_approx_index hd a).dist (tendsto_dense_approx_index hd b)
  exact tendsto_nhds_unique h1 ((funext fun _ ↦ hw _ _) ▸ h2)

private lemma extendIsometryFromDense_apply_dense [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) {w : ℕ → MeasureAlgebra μ}
    (hw : ∀ m n, dist (w m) (w n) = dist (d m) (d n)) (n : ℕ) :
    extendIsometryFromDense hd w (d n) = w n := by
  have hw_tend : Tendsto (fun k ↦ w (Classical.choose (exists_approx_index hd (d n) k)))
      atTop (𝓝 (w n)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [hw, ← tendsto_iff_dist_tendsto_zero] using tendsto_dense_approx_index hd (d n)
  exact tendsto_nhds_unique (tendsto_extendIsometryFromDense hd hw (d n)) hw_tend

private def IsDenseAutPair [IsFiniteMeasure μ] (d : ℕ → MeasureAlgebra μ)
    (p : (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)) : Prop :=
  (∀ m n, dist (p.1 m) (p.1 n) = dist (d m) (d n)) ∧
  (∀ m n, dist (p.2 m) (p.2 n) = dist (d m) (d n)) ∧
  (∀ m n, dist (p.1 m) (d n) = dist (d m) (p.2 n)) ∧
  (∀ m, (p.1 m).measure.toReal = (d m).measure.toReal) ∧
  (∀ m n k, dist (p.1 k) (p.1 m ⊔ p.1 n) = dist (d k) (d m ⊔ d n))

private lemma isClosed_isDenseAutPair [IsFiniteMeasure μ] (d : ℕ → MeasureAlgebra μ) :
    IsClosed {p | IsDenseAutPair d p} := by
  let E := (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)
  have hc1 : ∀ m, Continuous (fun p : E ↦ p.1 m) := fun m ↦ (continuous_apply m).comp continuous_fst
  have hc2 : ∀ m, Continuous (fun p : E ↦ p.2 m) := fun m ↦ (continuous_apply m).comp continuous_snd
  have h1 : IsClosed {p : E | ∀ m n, dist (p.1 m) (p.1 n) = dist (d m) (d n)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc1 m).dist (hc1 n)) continuous_const
  have h2 : IsClosed {p : E | ∀ m n, dist (p.2 m) (p.2 n) = dist (d m) (d n)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc2 m).dist (hc2 n)) continuous_const
  have h3 : IsClosed {p : E | ∀ m n, dist (p.1 m) (d n) = dist (d m) (p.2 n)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc1 m).dist continuous_const) (continuous_const.dist (hc2 n))
  have h4 : IsClosed {p : E | ∀ m, (p.1 m).measure.toReal = (d m).measure.toReal} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦
      isClosed_eq (MeasureAlgebra.continuous_measure_toReal.comp (hc1 m)) continuous_const
  have h5 : IsClosed {p : E | ∀ m n k, dist (p.1 k) (p.1 m ⊔ p.1 n) = dist (d k) (d m ⊔ d n)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun k ↦
      isClosed_eq ((hc1 k).dist
        (MeasureAlgebra.continuous_sup_measureAlgebra.comp ((hc1 m).prodMk (hc1 n))))
        continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma isClosed_range_evalDensePair [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) :
    IsClosed (Set.range (evalDensePair (μ := μ) d)) := by
  have hrange : Set.range (evalDensePair (μ := μ) d) = {p | IsDenseAutPair d p} := by
    ext ⟨u, v⟩
    simp only [Set.mem_range, mem_ofPred_eq, IsDenseAutPair]
    constructor
    · rintro ⟨Φ, hΦ⟩
      have hu : ∀ n, u n = Φ (d n) := fun n ↦ (congrFun (congrArg Prod.fst hΦ) n).symm
      have hv : ∀ n, v n = Φ⁻¹ (d n) := fun n ↦ (congrFun (congrArg Prod.snd hΦ) n).symm
      simp only [hu, hv]
      refine ⟨fun m n ↦ Φ.dist_apply _ _, fun m n ↦ Φ⁻¹.dist_apply _ _, fun m n ↦ ?_,
        fun m ↦ by rw [Φ.measure_apply], fun m n k ↦ by rw [← map_sup, Φ.dist_apply]⟩
      calc dist (Φ (d m)) (d n) = dist (Φ (d m)) (Φ (Φ⁻¹ (d n))) := by rw [apply_inv_apply]
        _ = dist (d m) (Φ⁻¹ (d n)) := Φ.dist_apply _ _
    · rintro ⟨hu_dist, hv_dist, huv_adj, hu_meas, hu_sup⟩
      let F := extendIsometryFromDense hd u
      let G := extendIsometryFromDense hd v
      have hF_iso : Isometry F := Isometry.of_dist_eq (dist_extendIsometryFromDense hd hu_dist)
      have hG_iso : Isometry G := Isometry.of_dist_eq (dist_extendIsometryFromDense hd hv_dist)
      have hFu : ∀ n, F (d n) = u n := extendIsometryFromDense_apply_dense hd hu_dist
      have hGv : ∀ n, G (d n) = v n := extendIsometryFromDense_apply_dense hd hv_dist
      have hadj : ∀ a b, dist (F a) b = dist a (G b) := fun a ↦
        congrFun <| hd.equalizer (continuous_const.dist continuous_id)
          (continuous_const.dist hG_iso.continuous) <| funext fun n ↦
            congrFun (hd.equalizer (hF_iso.continuous.dist continuous_const)
              (continuous_id.dist continuous_const)
              (funext fun m ↦ by
                change dist (F (d m)) (d n) = dist (d m) (G (d n))
                rw [hFu m, hGv n]; exact huv_adj m n)) a
      have hGF : ∀ a, G (F a) = a := fun a ↦ dist_eq_zero.mp (by rw [dist_comm, ← hadj, dist_self])
      have hFG : ∀ b, F (G b) = b := fun b ↦ dist_eq_zero.mp (by rw [hadj, dist_self])
      have hF_meas : ∀ a, (F a).measure = a.measure := fun a ↦
        (MeasureAlgebra.measure_eq_iff_toReal_eq (F a) a).mpr <|
          congrFun (hd.equalizer (MeasureAlgebra.continuous_measure_toReal.comp hF_iso.continuous)
            MeasureAlgebra.continuous_measure_toReal
            (funext fun m ↦ by
              change (F (d m)).measure.toReal = (d m).measure.toReal
              rw [hFu m, hu_meas m])) a
      have hF_sup : ∀ a b, F (a ⊔ b) = F a ⊔ F b := by
        have h_dense_sup : ∀ m n, F (d m ⊔ d n) = F (d m) ⊔ F (d n) := fun m n ↦ by
          apply dist_eq_zero.mp
          have h_all_x : ∀ x, dist (F x) (F (d m ⊔ d n)) = dist (F x) (F (d m) ⊔ F (d n)) :=
            congrFun <| hd.equalizer (hF_iso.continuous.dist continuous_const)
              (hF_iso.continuous.dist continuous_const) <| funext fun k ↦ by
                change dist (F (d k)) (F (d m ⊔ d n)) = dist (F (d k)) (F (d m) ⊔ F (d n))
                rw [hF_iso.dist_eq, hFu k, hFu m, hFu n, hu_sup m n k]
          have hspec := h_all_x (G (F (d m) ⊔ F (d n)))
          rwa [hFG, dist_self, dist_comm] at hspec
        intro a b
        have h_for_m : ∀ m, F (d m ⊔ b) = F (d m) ⊔ F b := fun m ↦
          congrFun (hd.equalizer
            (hF_iso.continuous.comp
              (MeasureAlgebra.continuous_sup_measureAlgebra.comp
                (continuous_const.prodMk continuous_id)))
            (MeasureAlgebra.continuous_sup_measureAlgebra.comp
              (continuous_const.prodMk hF_iso.continuous))
            (funext fun n ↦ h_dense_sup m n)) b
        exact congrFun (hd.equalizer
          (hF_iso.continuous.comp
            (MeasureAlgebra.continuous_sup_measureAlgebra.comp
              (continuous_id.prodMk continuous_const)))
          (MeasureAlgebra.continuous_sup_measureAlgebra.comp
            (hF_iso.continuous.prodMk continuous_const))
          (funext h_for_m)) a
      let e : MeasureAlgebra μ ≃o MeasureAlgebra μ :=
        { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG
          map_rel_iff' := fun {a b} ↦ by
            change F a ≤ F b ↔ a ≤ b
            rw [← sup_eq_right, ← sup_eq_right, ← hF_sup]
            exact ⟨fun h ↦ by simpa only [hGF] using congrArg G h, fun h ↦ congrArg F h⟩ }
      exact ⟨⟨e, hF_meas⟩, Prod.ext (funext hFu) (funext hGv)⟩
  exact hrange ▸ isClosed_isDenseAutPair d

/-- Whenever `μ` is finite and `MeasureAlgebra μ` is separable (in particular for any standard
probability space), `MeasureAlgebraAut μ` is a Polish space in the weak topology. -/
instance instPolishSpace [IsFiniteMeasure μ] [SeparableSpace (MeasureAlgebra μ)] :
    PolishSpace (MeasureAlgebraAut μ) := by
  have hd : DenseRange (denseSeq (MeasureAlgebra μ)) := denseRange_denseSeq (MeasureAlgebra μ)
  exact IsClosedEmbedding.polishSpace
    { toIsInducing := isInducing_evalDensePair hd
      injective := injective_evalDensePair hd
      isClosed_range := isClosed_range_evalDensePair hd }

end MeasureAlgebraAut

end WeakTopologyAndPolish

/-! ### 3. Point Realization of Boolean Isometries on Standard Probability Spaces -/

section PointRealization

namespace MeasureAlgebraAut

/-- Every measure-algebra automorphism commutes with countable suprema `MeasureAlgebra.cSup`. -/
@[simp, grind =]
theorem map_cSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Countable ι]
    (Φ : MeasureAlgebraAut μ) (f : ι → MeasureAlgebra μ) :
    Φ (MeasureAlgebra.cSup f) = MeasureAlgebra.cSup (fun i ↦ Φ (f i)) := by
  have hlub : IsLUB (Set.range (fun i ↦ Φ (f i))) (Φ (MeasureAlgebra.cSup f)) := by
    have himg : (Φ.toOrderIso : MeasureAlgebra μ → _) '' Set.range f =
        Set.range (fun i ↦ Φ (f i)) := by ext x; simp
    have h1 := Φ.toOrderIso.isLUB_image (s := Set.range f)
      (x := Φ.toOrderIso (MeasureAlgebra.cSup f))
    rw [OrderIso.symm_apply_apply, himg, toOrderIso_apply] at h1
    exact h1.mpr (MeasureAlgebra.isLUB_range_cSup f)
  exact hlub.unique (MeasureAlgebra.isLUB_range_cSup _)

/-- Every measure-algebra automorphism commutes with countable infima `MeasureAlgebra.cInf`. -/
@[simp, grind =]
theorem map_cInf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Countable ι]
    (Φ : MeasureAlgebraAut μ) (f : ι → MeasureAlgebra μ) :
    Φ (MeasureAlgebra.cInf f) = MeasureAlgebra.cInf (fun i ↦ Φ (f i)) := by
  have hglb : IsGLB (Set.range (fun i ↦ Φ (f i))) (Φ (MeasureAlgebra.cInf f)) := by
    have himg : (Φ.toOrderIso : MeasureAlgebra μ → _) '' Set.range f =
        Set.range (fun i ↦ Φ (f i)) := by ext x; simp
    have h1 := Φ.toOrderIso.isGLB_image (s := Set.range f)
      (x := Φ.toOrderIso (MeasureAlgebra.cInf f))
    rw [OrderIso.symm_apply_apply, himg, toOrderIso_apply] at h1
    exact h1.mpr (MeasureAlgebra.isGLB_range_cInf f)
  exact hglb.unique (MeasureAlgebra.isGLB_range_cInf _)

end MeasureAlgebraAut

/-- Uniqueness up to `μ`-a.e. equality on a standard Borel space: two maps whose preimages of every
measurable set agree `μ`-almost everywhere coincide `μ`-almost everywhere. -/
theorem ae_eq_of_forall_preimage_ae_eq {Ω α : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure α} {T₁ T₂ : α → Ω}
    (h : ∀ A : Set Ω, MeasurableSet A → (T₁ ⁻¹' A : Set α) =ᵐ[μ] T₂ ⁻¹' A) :
    T₁ =ᵐ[μ] T₂ := by
  let emb := embeddingReal Ω
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
  have hrat : ∀ q : ℚ,
      (T₁ ⁻¹' (emb ⁻¹' Iio (q : ℝ)) : Set α) =ᵐ[μ] T₂ ⁻¹' (emb ⁻¹' Iio (q : ℝ)) :=
    fun q ↦ h _ (hemb.measurable measurableSet_Iio)
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  apply hemb.injective
  refine le_antisymm (le_of_forall_lt_rat_imp_le fun q hq ↦ ?_)
    (le_of_forall_lt_rat_imp_le fun q hq ↦ ?_)
  · have hx1 : emb (T₁ x) < (q : ℝ) := (hx q).mpr hq
    exact hx1.le
  · have hx2 : emb (T₂ x) < (q : ℝ) := (hx q).mp hq
    exact hx2.le

private lemma preimage_ae_eq_of_ae_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → β} (hf : f₁ =ᵐ[μ] f₂) (A : Set β) : (f₁ ⁻¹' A : Set α) =ᵐ[μ] f₂ ⁻¹' A := by
  filter_upwards [hf] with x hx
  simp only [mem_preimage, hx]

/-- Step 1 of parameterized Dedekind-cut realization: from jointly measurable rational cut sets
`E q ⊆ P × Ω` whose slices represent `τ p [embeddingReal Ω ⁻¹' Iio q]`, construct a jointly
measurable `f : P × Ω → ℝ` whose slices have law `μ.map (embeddingReal Ω)` and satisfy
`[f (p, ·) ⁻¹' Iio q] = τ p [embeddingReal Ω ⁻¹' Iio q]`. -/
private theorem exists_rat_cut_map_of_rat_slices {P Ω : Type*} [MeasurableSpace P]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : P → MeasureAlgebraAut μ) (E : ℚ → Set (P × Ω))
    (hE_meas : ∀ q, MeasurableSet (E q))
    (hE_slice : ∀ (p : P) (q : ℚ),
      MeasureAlgebra.mk μ {ω | (p, ω) ∈ E q} (measurable_prodMk_left (hE_meas q)) =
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
  let slice : P → ℚ → Set Ω := fun p q ↦ {ω | (p, ω) ∈ E q}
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
  have hNbad_null : ∀ p : P, μ {ω | (p, ω) ∈ Nbad} = 0 := fun p ↦ by
    have h1 : μ {ω | (p, ω) ∈ Nmono} = 0 := by
      rw [show {ω | (p, ω) ∈ Nmono} = ⋃ (r : ℚ) (q : ℚ) (_ : r ≤ q), slice p r \ slice p q
        by ext ω; simp [Nmono, slice]]
      refine measure_iUnion_null fun r ↦ measure_iUnion_null fun q ↦
        measure_iUnion_null fun hrq ↦ ?_
      rw [← MeasureAlgebra.mk_le_mk_iff (hA := hslice_meas p r) (hB := hslice_meas p q),
        hE_slice p r, hE_slice p q, OrderIsoClass.map_le_map_iff, MeasureAlgebra.mk_le_mk_iff,
        sdiff_eq_empty.mpr (preimage_mono (Iio_subset_Iio (Rat.cast_mono hrq))), measure_empty]
    have h2 : μ {ω | (p, ω) ∈ Nbot} = 0 := by
      rw [show {ω | (p, ω) ∈ Nbot} = ⋂ n : ℕ, slice p (-(n : ℚ)) by ext ω; simp [Nbot, slice],
        ← MeasureAlgebra.mk_eq_bot_iff (hA := MeasurableSet.iInter fun n : ℕ ↦ hslice_meas p _),
        ← MeasureAlgebra.cInf_mk (hA := fun n : ℕ ↦ hslice_meas p _),
        show (fun n : ℕ ↦ MeasureAlgebra.mk μ (slice p (-(n : ℚ))) (hslice_meas p _)) =
          fun n : ℕ ↦ τ p (MeasureAlgebra.mk μ (Irat (-(n : ℚ))) (hIrat _))
          from funext fun n ↦ hE_slice p _,
        ← MeasureAlgebraAut.map_cInf, MeasureAlgebra.cInf_mk]
      have hemp : (⋂ n : ℕ, Irat (-(n : ℚ))) = ∅ := by
        ext ω; simp only [Irat, mem_iInter, mem_preimage, mem_Iio, Rat.cast_neg, Rat.cast_natCast,
          mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨n, hn⟩ := exists_nat_gt (-emb ω); exact ⟨n, by linarith⟩
      simp [hemp]
    have h3 : μ {ω | (p, ω) ∈ Ntop} = 0 := by
      rw [show {ω | (p, ω) ∈ Ntop} = (⋃ n : ℕ, slice p (n : ℚ))ᶜ by ext ω; simp [Ntop, slice],
        ← MeasureAlgebra.mk_eq_top_iff (hA := MeasurableSet.iUnion fun n : ℕ ↦ hslice_meas p _),
        ← MeasureAlgebra.cSup_mk (hA := fun n : ℕ ↦ hslice_meas p _),
        show (fun n : ℕ ↦ MeasureAlgebra.mk μ (slice p (n : ℚ)) (hslice_meas p _)) =
          fun n : ℕ ↦ τ p (MeasureAlgebra.mk μ (Irat (n : ℚ)) (hIrat _))
          from funext fun n ↦ hE_slice p _,
        ← MeasureAlgebraAut.map_cSup, MeasureAlgebra.cSup_mk]
      have huniv : (⋃ n : ℕ, Irat (n : ℚ)) = univ := by
        ext ω; simp only [Irat, mem_iUnion, mem_preimage, mem_Iio, Rat.cast_natCast, mem_univ,
          iff_true]; exact exists_nat_gt (emb ω)
      simp [huniv]
    have h4 : μ {ω | (p, ω) ∈ Nlc} = 0 := by
      rw [show {ω | (p, ω) ∈ Nlc} = ⋃ q : ℚ, slice p q \ ⋃ n : ℕ, slice p (q - 1 / ((n : ℚ) + 1))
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
        simp only [Irat, mem_preimage, mem_Iio] at hω ⊢
        simp only [mem_iUnion, mem_preimage, mem_Iio, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
          Rat.cast_add, Rat.cast_natCast]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω); exact ⟨n, by linarith⟩
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
    rw [show {ω | (p, ω) ∈ Nbad} = {ω | (p, ω) ∈ Nmono} ∪ {ω | (p, ω) ∈ Nbot} ∪
      {ω | (p, ω) ∈ Ntop} ∪ {ω | (p, ω) ∈ Nlc} by ext ω; simp [Nbad]]
    exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4
  let f : P × Ω → ℝ := fun z ↦
    if z ∈ Nbad then x₀ else sInf ((Rat.cast : ℚ → ℝ) '' {q : ℚ | z ∈ E q})
  have hf_lt_iff : ∀ z : P × Ω, z ∉ Nbad → ∀ r : ℝ,
      f z < r ↔ ∃ q : ℚ, (q : ℝ) < r ∧ z ∈ E q := fun z hz r ↦ by
    have hnot_mono : z ∉ Nmono := fun h ↦ hz (Or.inl (Or.inl (Or.inl h)))
    have hnot_bot : z ∉ Nbot := fun h ↦ hz (Or.inl (Or.inl (Or.inr h)))
    have hnot_top : z ∉ Ntop := fun h ↦ hz (Or.inl (Or.inr h))
    let S : Set ℝ := (Rat.cast : ℚ → ℝ) '' {q : ℚ | z ∈ E q}
    have hS_ne : S.Nonempty := by
      rw [Set.notMem_compl_iff, mem_iUnion] at hnot_top
      obtain ⟨n, hn⟩ := hnot_top; exact ⟨(n : ℝ), ⟨(n : ℚ), hn, by simp⟩⟩
    have hS_bdd : BddBelow S := by
      simp only [Nbot, mem_iInter, not_forall] at hnot_bot
      obtain ⟨n, hn⟩ := hnot_bot
      refine ⟨-(n : ℝ), ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      by_contra hlt; push Not at hlt
      have hrle : q ≤ -(n : ℚ) := by exact_mod_cast hlt.le
      exact hn (by
        by_contra hnot
        exact hnot_mono (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨-(n : ℚ),
          mem_iUnion.mpr ⟨hrle, ⟨hq, hnot⟩⟩⟩⟩))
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
      ext z
      by_cases hz : z ∈ Nbad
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
    have hae : ∀ᵐ ω ∂μ, (p, ω) ∉ Nbad := ae_iff.mpr (by simpa [not_not] using hNbad_null p)
    filter_upwards [hae] with ω hω
    exact hf_lt_rat (p, ω) hω q
  have hmap_eq : ∀ p : P, μ.map (f ∘ Prod.mk p) = μ.map emb := fun p ↦ by
    have hfp_meas : Measurable (f ∘ Prod.mk p) := hf_meas.comp measurable_prodMk_left
    have : IsFiniteMeasure (μ.map emb) := Measure.isFiniteMeasure_map μ emb
    refine ext_of_generate_finite (⋃ q : ℚ, {Iio (q : ℝ)})
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat) Real.isPiSystem_Iio_rat
      (fun s hs ↦ ?_)
      (by rw [Measure.map_apply hfp_meas .univ, Measure.map_apply hemb.measurable .univ]; rfl)
    simp only [mem_iUnion, mem_singleton_iff] at hs
    rcases hs with ⟨q, rfl⟩
    rw [Measure.map_apply hfp_meas measurableSet_Iio,
      Measure.map_apply hemb.measurable measurableSet_Iio,
      ← MeasureAlgebra.measure_mk _ (hfp_meas measurableSet_Iio), hf_slice_rat p q,
      MeasureAlgebraAut.measure_apply, MeasureAlgebra.measure_mk]
  exact ⟨f, hf_meas, hmap_eq, hf_slice_rat⟩

/-- Parameterized Dedekind-cut realization over a measurable parameter space `P`: given a family
`τ : P → MeasureAlgebraAut μ` and jointly measurable sets `E q ⊆ P × Ω` (`q : ℚ`) whose slices
represent `τ p [embeddingReal Ω ⁻¹' Iio q]`, produces a jointly measurable map `T : P → Ω → Ω`
such that for every `p : P`, `MeasurePreserving (T p) μ μ` and `[T p ⁻¹' A] = τ p [A]` for all
measurable `A ⊆ Ω`. -/
private theorem exists_realized_family_of_rat_slices {P Ω : Type*} [MeasurableSpace P]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (τ : P → MeasureAlgebraAut μ) (E : ℚ → Set (P × Ω))
    (hE_meas : ∀ q, MeasurableSet (E q))
    (hE_slice : ∀ (p : P) (q : ℚ),
      MeasureAlgebra.mk μ {ω | (p, ω) ∈ E q} (measurable_prodMk_left (hE_meas q)) =
        τ p (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
          ((measurable_embeddingReal Ω) measurableSet_Iio))) :
    ∃ (T : P → Ω → Ω) (hT_meas : Measurable (Function.uncurry T)),
      (∀ p : P, MeasurePreserving (T p) μ μ) ∧
      (∀ (p : P) (A : Set Ω) (hA : MeasurableSet A),
        MeasureAlgebra.mk μ (T p ⁻¹' A) ((hT_meas.comp measurable_prodMk_left) hA) =
          τ p (MeasureAlgebra.mk μ A hA)) := by
  let emb := embeddingReal Ω
  have hemb : MeasurableEmbedding emb := measurableEmbedding_embeddingReal Ω
  obtain ⟨f, hf_meas, hmap_eq, hf_slice_rat⟩ :=
    exists_rat_cut_map_of_rat_slices τ E hE_meas hE_slice
  let T : P → Ω → Ω := fun p ω ↦ hemb.invFun (f (p, ω))
  have hT_uncurry : Measurable (Function.uncurry T) := hemb.measurable_invFun.comp hf_meas
  have hemb_T_ae : ∀ p : P, emb ∘ T p =ᵐ[μ] f ∘ Prod.mk p := fun p ↦ by
    have hfp_meas : Measurable (f ∘ Prod.mk p) := hf_meas.comp measurable_prodMk_left
    have hnull : μ ((f ∘ Prod.mk p) ⁻¹' (range emb)ᶜ) = 0 := by
      rw [← Measure.map_apply hfp_meas hemb.measurableSet_range.compl, hmap_eq p,
        Measure.map_apply hemb.measurable hemb.measurableSet_range.compl,
        show emb ⁻¹' (range emb)ᶜ = ∅ by ext ω; simp, measure_empty]
    have hae : ∀ᵐ ω ∂μ, f (p, ω) ∈ range emb := ae_iff.mpr hnull
    filter_upwards [hae] with ω ⟨ω', hω'⟩
    change emb (hemb.invFun (f (p, ω))) = f (p, ω)
    rw [← hω', hemb.leftInverse_invFun]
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
      · rintro t ht
        simp only [mem_iUnion, mem_singleton_iff] at ht
        rcases ht with ⟨q, rfl⟩
        rw [← hf_slice_rat p q, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
        exact preimage_ae_eq_of_ae_eq (hemb_T_ae p) (Iio (q : ℝ))
      · intro t ht ih
        have h1 : MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' tᶜ)) (hTp_meas (hemb.measurable ht.compl)) =
            (MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' t)) (hTp_meas (hemb.measurable ht)))ᶜ := rfl
        have h2 : MeasureAlgebra.mk μ (emb ⁻¹' tᶜ) (hemb.measurable ht.compl) =
            (MeasureAlgebra.mk μ (emb ⁻¹' t) (hemb.measurable ht))ᶜ := rfl
        rw [h1, h2, MeasureAlgebraAut.map_compl, ih]
      · intro g _ hgm ih
        have h1 : MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' (⋃ i, g i)))
            (hTp_meas (hemb.measurable (.iUnion hgm))) =
            MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (T p ⁻¹' (emb ⁻¹' g i))
              (hTp_meas (hemb.measurable (hgm i)))) := by
          rw [MeasureAlgebra.cSup_mk]; congr 1; simp only [preimage_iUnion]
        have h2 : MeasureAlgebra.mk μ (emb ⁻¹' (⋃ i, g i)) (hemb.measurable (.iUnion hgm)) =
            MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (emb ⁻¹' g i)
              (hemb.measurable (hgm i))) := by
          rw [MeasureAlgebra.cSup_mk]; congr 1; simp only [preimage_iUnion]
        rw [h1, h2, MeasureAlgebraAut.map_cSup]
        exact congrArg MeasureAlgebra.cSup (funext ih)
    intro A hA
    simpa only [hemb.injective.preimage_image A] using hreal (emb '' A)
      (hemb.measurableSet_image.mpr hA)
  exact ⟨T, hT_uncurry, hT_mp, hT_alg⟩

namespace MeasureAlgebraAut

/-- **Point realization of Boolean isometries**: on any nonempty standard probability space
`(Ω, μ)`, every measure-algebra automorphism `Φ : MeasureAlgebraAut μ` is induced by a pair of
measure-preserving maps `T, S : Ω → Ω` with `S ∘ T =ᵐ[μ] id` and `T ∘ S =ᵐ[μ] id`. -/
theorem exists_measurePreserving_realization {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Φ : MeasureAlgebraAut μ) :
    ∃ (T S : Ω → Ω) (hT : MeasurePreserving T μ μ),
      MeasurePreserving S μ μ ∧ (S ∘ T =ᵐ[μ] id) ∧ (T ∘ S =ᵐ[μ] id) ∧
      ∀ (A : Set Ω) (hA : MeasurableSet A),
        MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA) := by
  have one_side : ∀ Ψ : MeasureAlgebraAut μ,
      ∃ (T : Ω → Ω) (hT : MeasurePreserving T μ μ),
        ∀ (A : Set Ω) (hA : MeasurableSet A),
          MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Ψ (MeasureAlgebra.mk μ A hA) := by
    intro Ψ
    let B : ℚ → {s : Set Ω // MeasurableSet s} := fun q ↦
      Quotient.out (Ψ (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
        ((measurable_embeddingReal Ω) measurableSet_Iio)))
    let E : ℚ → Set (Unit × Ω) := fun q ↦ univ ×ˢ (B q).val
    have hE_meas : ∀ q, MeasurableSet (E q) := fun q ↦ MeasurableSet.univ.prod (B q).property
    have hE_slice : ∀ (p : Unit) (q : ℚ),
        MeasureAlgebra.mk μ {ω | (p, ω) ∈ E q} (measurable_prodMk_left (hE_meas q)) =
        Ψ (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
          ((measurable_embeddingReal Ω) measurableSet_Iio)) := by
      intro p q
      have hset : {ω | (p, ω) ∈ E q} = (B q).val := by ext ω; simp [E]
      have hmk : MeasureAlgebra.mk μ {ω | (p, ω) ∈ E q} (measurable_prodMk_left (hE_meas q)) =
          MeasureAlgebra.mk μ (B q).val (B q).property := by simp [hset]
      rw [hmk]
      exact Quotient.out_eq _
    obtain ⟨Tfam, _, hTmp, hTalg⟩ :=
      exists_realized_family_of_rat_slices (fun _ : Unit ↦ Ψ) E hE_meas hE_slice
    refine ⟨Tfam (), hTmp (), fun A hA ↦ ?_⟩
    exact hTalg () A hA
  obtain ⟨T, hT, hT_alg⟩ := one_side Φ
  obtain ⟨S, hS, hS_alg⟩ := one_side Φ⁻¹
  have hST : S ∘ T =ᵐ[μ] id := by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff, preimage_id,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := (hS.measurable.comp hT.measurable) hA) (hB := hA)]
    have hcomp : MeasureAlgebra.mk μ ((S ∘ T) ⁻¹' A) ((hS.measurable.comp hT.measurable) hA) =
        MeasureAlgebra.mk μ (T ⁻¹' (S ⁻¹' A)) (hT.measurable (hS.measurable hA)) := rfl
    rw [hcomp, hT_alg (S ⁻¹' A) (hS.measurable hA), hS_alg A hA, apply_inv_apply]
  have hTS : T ∘ S =ᵐ[μ] id := by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff, preimage_id,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := (hT.measurable.comp hS.measurable) hA) (hB := hA)]
    have hcomp : MeasureAlgebra.mk μ ((T ∘ S) ⁻¹' A) ((hT.measurable.comp hS.measurable) hA) =
        MeasureAlgebra.mk μ (S ⁻¹' (T ⁻¹' A)) (hS.measurable (hT.measurable hA)) := rfl
    rw [hcomp, hS_alg (T ⁻¹' A) (hT.measurable hA), hT_alg A hA, inv_apply_apply]
  exact ⟨T, S, hT, hS, hST, hTS, hT_alg⟩

end MeasureAlgebraAut

end PointRealization

/-! ### 4. Glasner–Tsirelson–Weiss Correspondence -/

section GlasnerTsirelsonWeiss

/-- A map `T : G → Ω → Ω` is an **a.e.-probability-preserving action** of a measurable group `G` on
`(Ω, μ)` if `(g, ω) ↦ T g ω` is jointly measurable, `T 1 =ᵐ[μ] id`, `T (g * h) =ᵐ[μ] T g ∘ T h` for
all `g, h : G`, and `MeasurePreserving (T g) μ μ` for all `g : G`. -/
def IsAEProbabilityPreservingAction {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Ω] (T : G → Ω → Ω) (μ : Measure Ω) : Prop :=
  Measurable (Function.uncurry T) ∧ (T 1 =ᵐ[μ] id) ∧
    (∀ g h : G, T (g * h) =ᵐ[μ] T g ∘ T h) ∧ (∀ g : G, MeasurePreserving (T g) μ μ)

/-- Definitional unfolding of `MeasureTheory.IsAEProbabilityPreservingAction`. -/
theorem isAEProbabilityPreservingAction_def {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Ω] (T : G → Ω → Ω) (μ : Measure Ω) :
    IsAEProbabilityPreservingAction T μ =
      (Measurable (Function.uncurry T) ∧ (T 1 =ᵐ[μ] id) ∧
        (∀ g h : G, T (g * h) =ᵐ[μ] T g ∘ T h) ∧ (∀ g : G, MeasurePreserving (T g) μ μ)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsAEProbabilityPreservingAction`. -/
@[simp, grind =]
theorem isAEProbabilityPreservingAction_iff {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Ω] {T : G → Ω → Ω} {μ : Measure Ω} :
    IsAEProbabilityPreservingAction T μ ↔
      Measurable (Function.uncurry T) ∧ (T 1 =ᵐ[μ] id) ∧
        (∀ g h : G, T (g * h) =ᵐ[μ] T g ∘ T h) ∧ (∀ g : G, MeasurePreserving (T g) μ μ) :=
  Iff.rfl

namespace IsAEProbabilityPreservingAction

section Basic

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω]
  {T : G → Ω → Ω} {μ : Measure Ω}

/-- Joint measurability of `(g, ω) ↦ T g ω`. -/
theorem measurable_uncurry (hT : IsAEProbabilityPreservingAction T μ) :
    Measurable (Function.uncurry T) :=
  hT.1

/-- Identity law `T 1 =ᵐ[μ] id` for an a.e.-probability-preserving action. -/
theorem map_one_ae (hT : IsAEProbabilityPreservingAction T μ) : T 1 =ᵐ[μ] id :=
  hT.2.1

/-- Cocycle composition law `T (g * h) =ᵐ[μ] T g ∘ T h` for an a.e.-probability-preserving
action. -/
theorem map_mul_ae (hT : IsAEProbabilityPreservingAction T μ) (g h : G) :
    T (g * h) =ᵐ[μ] T g ∘ T h :=
  hT.2.2.1 g h

/-- Each slice `T g` preserves `μ`. -/
theorem measurePreserving (hT : IsAEProbabilityPreservingAction T μ) (g : G) :
    MeasurePreserving (T g) μ μ :=
  hT.2.2.2 g

/-- Left a.e.-inverse law `T g⁻¹ ∘ T g =ᵐ[μ] id`. -/
theorem inv_comp_ae (hT : IsAEProbabilityPreservingAction T μ) (g : G) :
    T g⁻¹ ∘ T g =ᵐ[μ] id :=
  (hT.map_mul_ae g⁻¹ g).symm.trans ((inv_mul_cancel g) ▸ hT.map_one_ae)

/-- Right a.e.-inverse law `T g ∘ T g⁻¹ =ᵐ[μ] id`. -/
theorem comp_inv_ae (hT : IsAEProbabilityPreservingAction T μ) (g : G) :
    T g ∘ T g⁻¹ =ᵐ[μ] id :=
  (hT.map_mul_ae g g⁻¹).symm.trans ((mul_inv_cancel g) ▸ hT.map_one_ae)

/-- Group homomorphism `G →* MeasureAlgebraAut μ` induced by an a.e.-probability-preserving action
via `g ↦ (A ↦ T g ⁻¹' A)`. -/
def toMeasureAlgebraAutHom (hT : IsAEProbabilityPreservingAction T μ) :
    G →* MeasureAlgebraAut μ where
  toFun g := MeasureAlgebraAut.ofMeasurePreserving (T g) (T g⁻¹)
    (hT.measurePreserving g) (hT.measurePreserving g⁻¹) (hT.inv_comp_ae g) (hT.comp_inv_ae g)
  map_one' := by
    ext q
    induction q using MeasureAlgebra.ind with | _ A hA =>
    rw [MeasureAlgebraAut.ofMeasurePreserving_apply, MeasureAlgebraAut.one_apply,
      MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
    exact preimage_ae_eq_of_ae_eq hT.map_one_ae A
  map_mul' g h := by
    ext q
    induction q using MeasureAlgebra.ind with | _ A hA =>
    rw [MeasureAlgebraAut.mul_apply, MeasureAlgebraAut.ofMeasurePreserving_apply,
      MeasureAlgebraAut.ofMeasurePreserving_apply, MeasureAlgebraAut.ofMeasurePreserving_apply,
      MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
    exact preimage_ae_eq_of_ae_eq (hT.map_mul_ae g h) A

/-- Definitional unfolding of `IsAEProbabilityPreservingAction.toMeasureAlgebraAutHom` on
equivalence classes. -/
theorem toMeasureAlgebraAutHom_def (hT : IsAEProbabilityPreservingAction T μ) (g : G)
    (A : Set Ω) (hA : MeasurableSet A) :
    hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (T g ⁻¹' A) ((hT.measurePreserving g).measurable hA) :=
  rfl

@[simp, grind =]
theorem toMeasureAlgebraAutHom_apply (hT : IsAEProbabilityPreservingAction T μ) (g : G)
    (A : Set Ω) (hA : MeasurableSet A) :
    hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (T g ⁻¹' A) ((hT.measurePreserving g).measurable hA) :=
  rfl

end Basic

/-- **Glasner–Tsirelson–Weiss Correspondence, Direction 1**: for any Polish group `G` and standard
probability space `(Ω, μ)`, the induced homomorphism
`hT.toMeasureAlgebraAutHom : G →* MeasureAlgebraAut μ` of an a.e.-probability-preserving action `T`
is continuous. -/
theorem continuous_toMeasureAlgebraAutHom {G Ω : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : G → Ω → Ω} (hT : IsAEProbabilityPreservingAction T μ) :
    Continuous hT.toMeasureAlgebraAutHom := by
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  have : SecondCountableTopology (MeasureAlgebra μ) := UniformSpace.secondCountable_of_separable _
  let _ : MeasurableSpace (MeasureAlgebraAut μ) := borel (MeasureAlgebraAut μ)
  have : BorelSpace (MeasureAlgebraAut μ) := ⟨rfl⟩
  have h_orbit_meas : ∀ a : MeasureAlgebra μ,
      Measurable (fun g : G ↦ hT.toMeasureAlgebraAutHom g a) := by
    intro a
    induction a using MeasureAlgebra.ind with | _ A hA =>
    have hdist_meas : ∀ b : MeasureAlgebra μ,
        Measurable (fun g : G ↦
          dist (hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA)) b) := by
      intro b
      induction b using MeasureAlgebra.ind with | _ B hB =>
      have hS : MeasurableSet (((Function.uncurry T) ⁻¹' A) ∆ (univ ×ˢ B)) :=
        (hT.measurable_uncurry hA).symmDiff (MeasurableSet.univ.prod hB)
      have hfn_eq : (fun g : G ↦ dist (hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA))
          (MeasureAlgebra.mk μ B hB)) =
          fun g : G ↦ (μ (Prod.mk g ⁻¹' (((Function.uncurry T) ⁻¹' A) ∆ (univ ×ˢ B)))).toReal := by
        ext g
        rw [hT.toMeasureAlgebraAutHom_apply g A hA, MeasureAlgebra.dist_eq,
          ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
        congr 2
        ext ω
        simp [mem_symmDiff]
      rw [hfn_eq]
      exact (measurable_measure_prodMk_left hS).ennreal_toReal
    let d : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
    have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hU_eq : U = ⋃ (m : ℕ) (q : ℚ)
        (_ : 0 < q ∧ Metric.ball (d m) (q : ℝ) ⊆ U), Metric.ball (d m) (q : ℝ) := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨m, q, ⟨_, hsub⟩, hmem⟩ ↦ hsub hmem⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt (half_pos hε)
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ x) (q : ℝ)
        (by exact_mod_cast hq_pos)
      refine ⟨m, q, ⟨hq_pos, fun y hy ↦ hball ?_⟩, ?_⟩
      · calc dist y x ≤ dist y (d m) + dist (d m) x := dist_triangle _ _ _
          _ < (q : ℝ) + (q : ℝ) := by
              rw [dist_comm (d m) x]
              exact add_lt_add hy hm
          _ < ε / 2 + ε / 2 := add_lt_add hq_lt hq_lt
          _ = ε := add_halves ε
      · rwa [Metric.mem_ball]
    rw [hU_eq, preimage_iUnion]
    refine MeasurableSet.iUnion fun m ↦ ?_
    rw [preimage_iUnion]
    refine MeasurableSet.iUnion fun q ↦ ?_
    rw [preimage_iUnion]
    refine MeasurableSet.iUnion fun _ ↦ ?_
    have hpre_ball : (fun g : G ↦ hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA)) ⁻¹'
        Metric.ball (d m) (q : ℝ) =
        (fun g : G ↦ dist (hT.toMeasureAlgebraAutHom g (MeasureAlgebra.mk μ A hA)) (d m)) ⁻¹'
          Iio (q : ℝ) := by
      ext g; simp [Metric.mem_ball]
    rw [hpre_ball]
    exact hdist_meas (d m) measurableSet_Iio
  let d : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  have hind : IsInducing (MeasureAlgebraAut.evalDensePair (μ := μ) d) :=
    MeasureAlgebraAut.isInducing_evalDensePair hd
  have hcomp_meas : Measurable (MeasureAlgebraAut.evalDensePair (μ := μ) d ∘
      hT.toMeasureAlgebraAutHom) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun n ↦ h_orbit_meas (d n))
      (measurable_pi_iff.mpr fun n ↦ ?_)
    have hinv_eq : (fun g : G ↦ (hT.toMeasureAlgebraAutHom g)⁻¹ (d n)) =
        fun g : G ↦ hT.toMeasureAlgebraAutHom g⁻¹ (d n) := by
      ext g; rw [← map_inv]
    change Measurable (fun g : G ↦ (hT.toMeasureAlgebraAutHom g)⁻¹ (d n))
    rw [hinv_eq]
    exact (h_orbit_meas (d n)).comp measurable_inv
  have h_hom_meas : Measurable hT.toMeasureAlgebraAutHom := by
    let E := (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)
    have hborel_eq : borel (MeasureAlgebraAut μ) =
        MeasurableSpace.comap (MeasureAlgebraAut.evalDensePair (μ := μ) d)
          (inferInstance : MeasurableSpace E) := by
      rw [BorelSpace.measurable_eq (α := E)]
      exact (@borel_comap (MeasureAlgebraAut μ) E
        (MeasureAlgebraAut.evalDensePair (μ := μ) d) _).symm ▸
        congrArg (@borel (MeasureAlgebraAut μ)) hind.eq_induced
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := MeasureAlgebraAut μ), hborel_eq,
      MeasurableSpace.comap_comp]
    exact hcomp_meas.comap_le
  exact TauCeti.continuous_of_measurable_monoidHom hT.toMeasureAlgebraAutHom h_hom_meas

end IsAEProbabilityPreservingAction

/-- Borel–Cantelli jointly measurable representative slice for a continuous curve
`ψ : G → MeasureAlgebra μ`. -/
private theorem exists_jointly_measurable_slice_of_continuous {G Ω : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SeparableSpace (MeasureAlgebra μ)]
    (ψ : G → MeasureAlgebra μ) (hψ : Continuous ψ) :
    ∃ (E : Set (G × Ω)) (hE : MeasurableSet E),
      ∀ g : G, MeasureAlgebra.mk μ {ω | (g, ω) ∈ E} (measurable_prodMk_left hE) = ψ g := by
  let d : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  let D : ℕ → Set Ω := fun m ↦ (Quotient.out (d m)).val
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦ (Quotient.out (d m)).property
  let B : ℕ → ℕ → Set G := fun k m ↦ ψ ⁻¹' Metric.ball (d m) ((1 / 2 : ℝ) ^ k)
  have hB_meas : ∀ k m, MeasurableSet (B k m) :=
    fun k m ↦ (Metric.isOpen_ball.preimage hψ).measurableSet
  let V : ℕ → ℕ → Set G := fun k m ↦ B k m \ ⋃ j < m, B k j
  have hV_meas : ∀ k m, MeasurableSet (V k m) := fun k m ↦
    (hB_meas k m).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hB_meas k j)
  let S : ℕ → Set (G × Ω) := fun k ↦ ⋃ m : ℕ, V k m ×ˢ D m
  have hS_meas : ∀ k, MeasurableSet (S k) :=
    fun k ↦ MeasurableSet.iUnion fun m ↦ (hV_meas k m).prod (hD_meas m)
  let E : Set (G × Ω) := ⋂ N : ℕ, ⋃ k ≥ N, S k
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hS_meas k
  refine ⟨E, hE_meas, fun g ↦ ?_⟩
  classical
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, g ∈ B k m := fun k ↦ by
    obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ (ψ g))
      ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨m, hm⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
  have hidx_mem : ∀ k, g ∈ V k (idx k) := fun k ↦ by
    refine ⟨Nat.find_spec (hex_m k), ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hmem
    exact Nat.find_min (hex_m k) hj hmem
  have hidx_uniq : ∀ k m, g ∈ V k m → m = idx k := fun k m hm ↦ by
    rcases lt_trichotomy m (idx k) with hlt | rfl | hgt
    · exact False.elim (Nat.find_min (hex_m k) hlt hm.1)
    · rfl
    · exfalso
      exact hm.2 (mem_iUnion.mpr ⟨idx k, mem_iUnion.mpr ⟨hgt, Nat.find_spec (hex_m k)⟩⟩)
  have hslice_S : ∀ k, {ω | (g, ω) ∈ S k} = D (idx k) := fun k ↦ by
    ext ω
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_prod]
    exact ⟨fun ⟨m, hm, hω⟩ ↦ hidx_uniq k m hm ▸ hω, fun hω ↦ ⟨idx k, hidx_mem k, hω⟩⟩
  let Ag : Set Ω := (Quotient.out (ψ g)).val
  have hAg_meas : MeasurableSet Ag := (Quotient.out (ψ g)).property
  have hAg_mk : MeasureAlgebra.mk μ Ag hAg_meas = ψ g := Quotient.out_eq (ψ g)
  have hdist_lt : ∀ k, μ ({ω | (g, ω) ∈ S k} ∆ Ag) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [hslice_S k]
    have hlt_real : dist (ψ g) (d (idx k)) < (1 / 2 : ℝ) ^ k := Nat.find_spec (hex_m k)
    have hmk_d : MeasureAlgebra.mk μ (D (idx k)) (hD_meas (idx k)) = d (idx k) :=
      Quotient.out_eq (d (idx k))
    have hdist_eq : dist (ψ g) (d (idx k)) = (μ (D (idx k) ∆ Ag)).toReal := by
      rw [← hAg_mk, ← hmk_d, MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff,
        MeasureAlgebra.measure_mk, symmDiff_comm]
    rw [hdist_eq] at hlt_real
    have hfin : μ (D (idx k) ∆ Ag) ≠ ∞ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hlt_real.le
  have hsum_ne_top : (∑' k : ℕ, μ ({ω | (g, ω) ∈ S k} ∆ Ag)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hdist_lt)
    have hgeom : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  have hae_ev : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ ({ω' | (g, ω') ∈ S k} ∆ Ag) :=
    ae_eventually_notMem hsum_ne_top
  rw [← hAg_mk, MeasureAlgebra.mk_eq_mk_iff, measure_symmDiff_eq_zero_iff]
  filter_upwards [hae_ev] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨N₀, hN₀⟩ := hω
  have hiff : ∀ k ≥ N₀, (g, ω) ∈ S k ↔ ω ∈ Ag := fun k hk ↦ by
    have hnot := hN₀ k hk
    by_cases h1 : (g, ω) ∈ S k <;> by_cases h2 : ω ∈ Ag
    · simp [h1, h2]
    · exfalso; exact hnot (Or.inl ⟨h1, h2⟩)
    · exfalso; exact hnot (Or.inr ⟨h2, h1⟩)
    · simp [h1, h2]
  exact ⟨fun hE ↦ by
      simp only [E, mem_iInter, mem_iUnion] at hE
      obtain ⟨k, hk, hSk⟩ := hE N₀
      exact (hiff k hk).mp hSk,
    fun hA ↦ by
      simp only [E, mem_iInter, mem_iUnion]
      intro N
      refine ⟨max N N₀, le_max_left N N₀, (hiff (max N N₀) (le_max_right N N₀)).mpr hA⟩⟩

/-- **Glasner–Tsirelson–Weiss Correspondence, Direction 2**: for any group `G` equipped with a
topology and measurable space satisfying `OpensMeasurableSpace G` (in particular, any Polish group
with its Borel σ-algebra) and any standard probability space `(Ω, μ)`, every continuous homomorphism
`τ : G →* MeasureAlgebraAut μ` is realized by a jointly measurable a.e.-probability-preserving
action `T : G → Ω → Ω`. -/
theorem exists_isAEProbabilityPreservingAction_of_continuous_hom {G Ω : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : G →* MeasureAlgebraAut μ) (hτ : Continuous τ) :
    ∃ (T : G → Ω → Ω) (hT : IsAEProbabilityPreservingAction T μ),
      ∀ (g : G) (A : Set Ω) (hA : MeasurableSet A),
        MeasureAlgebra.mk μ (T g ⁻¹' A) ((hT.measurePreserving g).measurable hA) =
          τ g (MeasureAlgebra.mk μ A hA) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hex_E : ∀ q : ℚ, ∃ (E : Set (G × Ω)) (hE : MeasurableSet E),
      ∀ g : G, MeasureAlgebra.mk μ {ω | (g, ω) ∈ E} (measurable_prodMk_left hE) =
        τ g (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
          ((measurable_embeddingReal Ω) measurableSet_Iio)) :=
    fun q ↦ exists_jointly_measurable_slice_of_continuous
      (fun g ↦ τ g (MeasureAlgebra.mk μ (embeddingReal Ω ⁻¹' Iio (q : ℝ))
        ((measurable_embeddingReal Ω) measurableSet_Iio)))
      ((MeasureAlgebraAut.continuous_eval _).comp hτ)
  choose E hE_meas hE_slice using hex_E
  obtain ⟨T, hT_meas, hT_mp, hT_alg⟩ :=
    exists_realized_family_of_rat_slices τ E hE_meas (fun g q ↦ hE_slice q g)
  have hT_one : T 1 =ᵐ[μ] id := by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff, preimage_id,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := (hT_mp 1).measurable hA) (hB := hA)]
    have h1 := hT_alg 1 A hA
    simpa only [map_one, MeasureAlgebraAut.one_apply] using h1
  have hT_mul : ∀ g h : G, T (g * h) =ᵐ[μ] T g ∘ T h := fun g h ↦ by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := (hT_mp (g * h)).measurable hA)
        (hB := ((hT_mp g).measurable.comp (hT_mp h).measurable) hA)]
    have hcomp : MeasureAlgebra.mk μ ((T g ∘ T h) ⁻¹' A)
        (((hT_mp g).measurable.comp (hT_mp h).measurable) hA) =
        MeasureAlgebra.mk μ (T h ⁻¹' (T g ⁻¹' A))
          ((hT_mp h).measurable ((hT_mp g).measurable hA)) := rfl
    rw [hT_alg (g * h) A hA, hcomp, hT_alg h (T g ⁻¹' A) ((hT_mp g).measurable hA),
      hT_alg g A hA, map_mul, MeasureAlgebraAut.mul_apply]
  have hAction : IsAEProbabilityPreservingAction T μ := ⟨hT_meas, hT_one, hT_mul, hT_mp⟩
  exact ⟨T, hAction, hT_alg⟩

end GlasnerTsirelsonWeiss

/-! ### 5. Domain-Authentic Positive and Negative Witnesses on Borel `ℝ` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on Borel `ℝ`: for the balanced two-point probability measure
`μ = (1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 1` on `ℝ`, the involution `x ↦ 1 - x`
induces a nontrivial automorphism `Φ ∈ MeasureAlgebraAut μ` (`Φ ≠ 1`). -/
theorem exists_nontrivial_measureAlgebraAut_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Φ : MeasureAlgebraAut μ), Φ ≠ 1 := by
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let T : ℝ → ℝ := fun x ↦ 1 - x
  have hT_meas : Measurable T := measurable_const.sub measurable_id
  have hTT : T ∘ T = id := by ext x; simp [T]
  have hT_mp : MeasurePreserving T μ μ := by
    classical
    refine ⟨hT_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hT_meas hs]
    have h0_eq : (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) 0 = s.indicator 1 1 := by
      by_cases h1 : (1 : ℝ) ∈ s <;> simp [T, h1]
    have h1_eq : (T ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) 1 = s.indicator 1 0 := by
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [T, h0]
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hT_meas hs), h0_eq, h1_eq]
    exact add_comm _ _
  let Φ : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving T T hT_mp hT_mp (EventuallyEq.of_eq hTT)
      (EventuallyEq.of_eq hTT)
  refine ⟨μ, hprob, Φ, fun hΦ ↦ ?_⟩
  have h0 : Φ (MeasureAlgebra.mk μ {(0 : ℝ)} (measurableSet_singleton 0)) =
      MeasureAlgebra.mk μ {(0 : ℝ)} (measurableSet_singleton 0) := by
    rw [hΦ, MeasureAlgebraAut.one_apply]
  rw [MeasureAlgebraAut.ofMeasurePreserving_apply, MeasureAlgebra.mk_eq_mk_iff] at h0
  have hpre : T ⁻¹' {(0 : ℝ)} = {(1 : ℝ)} := by
    ext x
    simp only [T, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hpre] at h0
  have h0_mem : (0 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) ∆ {(0 : ℝ)} := Or.inr ⟨rfl, by norm_num⟩
  have hmset : MeasurableSet (({(1 : ℝ)} : Set ℝ) ∆ {(0 : ℝ)}) :=
    (measurableSet_singleton 1).symmDiff (measurableSet_singleton 0)
  have hne0 : μ (({(1 : ℝ)} : Set ℝ) ∆ {(0 : ℝ)}) ≠ 0 := by
    rw [show μ _ = (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : ℝ) _ +
      (1 / 2 : ℝ≥0∞) * Measure.dirac (1 : ℝ) _ from rfl,
      Measure.dirac_apply' _ hmset, Set.indicator_of_mem h0_mem, Pi.one_apply, mul_one]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_self_add)
  exact hne0 h0

/-- Negative `[Nontrivial]` witness on Borel `ℝ`: there exist a probability measure `μ` on `ℝ` and
a jointly measurable map `T : ℝˣ → ℝ → ℝ` that is not an a.e.-probability-preserving action
(`¬ IsAEProbabilityPreservingAction T μ`). -/
theorem exists_not_isAEProbabilityPreservingAction_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (T : ℝˣ → ℝ → ℝ),
      Measurable (Function.uncurry T) ∧ ¬ IsAEProbabilityPreservingAction T μ := by
  let _ : MeasurableSpace ℝˣ := MeasurableSpace.comap (Units.val : ℝˣ → ℝ) inferInstance
  let μ : Measure ℝ := Measure.dirac (0 : ℝ)
  have hprob : IsProbabilityMeasure μ := inferInstance
  let T : ℝˣ → ℝ → ℝ := fun _ _ ↦ 1
  have hmeas : Measurable (Function.uncurry T) := measurable_const
  refine ⟨μ, hprob, T, hmeas, fun hT ↦ ?_⟩
  have hone := hT.map_one_ae
  have h0 : T 1 0 = id (0 : ℝ) := by
    rw [EventuallyEq, ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_id)] at hone
    exact hone
  norm_num [T] at h0

end Witnesses

end MeasureTheory
