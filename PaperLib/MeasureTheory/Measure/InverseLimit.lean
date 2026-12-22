module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.Cofinal
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.MeasureTheory.Measure.ThickSubset
import PaperLib.SetTheory.Ordinal.CocountableMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Directed Inverse Limits of Probability and Finite Measure Spaces

This module develops the measure theory of directed inverse limits
$\varprojlim_{\gamma \in \Gamma} (\Omega_\gamma, \mathcal{F}_\gamma, \mu_\gamma)$ over
arbitrary preordered and directed index sets $\Gamma$, extending the topological inverse-limit
carrier `Topology.DirectedInverseLimit`.

## Main declarations

* `Topology.DirectedInverseLimit.instMeasurableSpace`,
  `Topology.DirectedInverseLimit.measurableSpace_eq_iSup_comap`,
  `Topology.DirectedInverseLimit.measurable_proj`,
  `Topology.DirectedInverseLimit.measurable_lift_iff`,
  `Topology.DirectedInverseLimit.cofinalMeasurableEquiv`, and
  `Topology.DirectedInverseLimit.measurableEquivConst`: the canonical subspace $\sigma$-algebra,
  its initial $\sigma$-algebra description $\bigvee_\gamma \pi_\gamma^{-1}(\mathcal{F}_\gamma)$,
  and measurable cofinal/constant equivalences.
* `MeasureTheory.IsInverseMeasureFamily` and `MeasureTheory.IsSimplyMaximal`: projective systems
  of measure spaces and Bochner's simple-maximality condition.
* `MeasureTheory.cylinderAlgebra`, `MeasureTheory.cylinderFun`, and
  `MeasureTheory.cylinderContent`: the cylinder set algebra $\mathcal{F}_0$ and finitely additive
  cylinder content $\mu_0$.
* `MeasureTheory.IsSigmaAdditiveOnCylinder`, `MeasureTheory.inverseLimitMeasure`,
  `MeasureTheory.measurePreserving_proj`, and `MeasureTheory.inverseLimitMeasure_unique`:
  Carathéodory extension of $\sigma$-additive cylinder contents and uniqueness for
  finite/probability inverse limits.
* `MeasureTheory.isSigmaAdditiveOnCylinder_of_upperBound` and
  `MeasureTheory.measurePreserving_lift_of_upperBound`: Bochner's upper-bound convergence criterion.
* `MeasureTheory.isSigmaAdditiveOnCylinder_restrict_iff`,
  `MeasureTheory.measurePreserving_cofinalMeasurableEquiv`,
  `MeasureTheory.inverseLimitMap`, `MeasureTheory.inverseLimitMeasurableEquiv`, and
  `MeasureTheory.dense_iUnion_range_compMeasurePreserving_proj`: cofinal invariance, functorial
  maps/isomorphisms, and $L^2$ density of cylinder pullbacks.
* Separating witnesses (`MeasureTheory.exists_convergent_const_bool`,
  `MeasureTheory.exists_surjective_bonds_isEmpty_directedInverseLimit`, and
  `MeasureTheory.exists_isSimplyMaximal_not_isSigmaAdditiveOnCylinder`).

## References

* Remus Floricel, Patrick Melanson, *Convergence of Tsirelson convolution systems of probability
  spaces*, arXiv:2406.18468 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal

namespace Topology.DirectedInverseLimit

section MeasurableStructure

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁} [∀ γ, MeasurableSpace (P γ)]

/-- Subspace measurable structure on `Topology.DirectedInverseLimit P f` inherited from the
product $\sigma$-algebra on $\prod_{\gamma \in \Gamma} P_\gamma$. -/
instance instMeasurableSpace : MeasurableSpace (DirectedInverseLimit P f) :=
  inferInstanceAs (MeasurableSpace (DirectedInverseLimitSet P f))

/-- The subspace $\sigma$-algebra on `Topology.DirectedInverseLimit P f` agrees with the supremum
of the comap $\sigma$-algebras along all coordinate projections $\pi_\gamma$. -/
theorem measurableSpace_eq_iSup_comap :
    (inferInstance : MeasurableSpace (DirectedInverseLimit P f)) =
      ⨆ γ : Γ, MeasurableSpace.comap (proj (P := P) (f := f) γ) inferInstance := by
  have h :
      (inferInstance : MeasurableSpace (DirectedInverseLimit P f)) =
        MeasurableSpace.comap (fun (x : DirectedInverseLimit P f) γ ↦ x.val γ)
          MeasurableSpace.pi := rfl
  rw [h]
  simpa only [proj_def] using
    MeasurableSpace.comap_process_pi (fun γ (x : DirectedInverseLimit P f) ↦ x.val γ)

/-- Every coordinate projection `DirectedInverseLimit.proj γ` is measurable. -/
@[fun_prop]
lemma measurable_proj (γ : Γ) : Measurable (proj (P := P) (f := f) γ) :=
  (measurable_pi_apply γ).comp measurable_subtypeVal

/-- A compatible lift `lift φ hφ : Z → DirectedInverseLimit P f` is measurable if and only if each
coordinate map `φ γ : Z → P γ` is measurable. -/
theorem measurable_lift_iff {Z : Type*} [MeasurableSpace Z]
    (φ : ∀ γ : Γ, Z → P γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (z : Z), f h (φ γ₂ z) = φ γ₁ z) :
    Measurable (lift φ hφ) ↔ ∀ γ : Γ, Measurable (φ γ) := by
  refine ⟨fun h γ ↦ ?_, fun h ↦ Measurable.subtype_mk (measurable_pi_iff.mpr h)⟩
  rw [← proj_comp_lift φ hφ γ]
  exact (measurable_proj γ).comp h

/-- Compatibility-respecting lift `lift φ hφ` is measurable when every `φ γ` is measurable. -/
@[fun_prop]
lemma measurable_lift {Z : Type*} [MeasurableSpace Z]
    (φ : ∀ γ : Γ, Z → P γ)
    (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (z : Z), f h (φ γ₂ z) = φ γ₁ z)
    (hφ_m : ∀ γ : Γ, Measurable (φ γ)) :
    Measurable (lift φ hφ) :=
  (measurable_lift_iff φ hφ).mpr hφ_m

/-- Restricting coherent threads to a subset `Γ' ⊆ Γ` is measurable. -/
@[fun_prop]
lemma measurable_restrict (Γ' : Set Γ) :
    Measurable (restrict (P := P) (f := f) Γ') :=
  Measurable.subtype_mk (measurable_pi_iff.mpr fun γ' ↦ measurable_proj γ'.val)

section CofinalMeasurable

variable [IsDirectedOrder Γ] {Γ' : Set Γ}
  (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ')
  (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
    f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
  (hf_meas : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Measurable (f h))

include h_cof hf_comp hf_meas

/-- Extending coherent threads from a cofinal subset is measurable whenever all bonding maps are
measurable. -/
@[fun_prop]
lemma measurable_cofinalExtend :
    Measurable (cofinalExtend (P := P) (f := f) h_cof hf_comp) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun γ ↦ ?_)
  exact (hf_meas (h_cof γ).choose_spec.2).comp
    (measurable_proj (⟨(h_cof γ).choose, (h_cof γ).choose_spec.1⟩ : Γ'))

/-- Canonical measurable equivalence between a directed inverse limit over $\Gamma$ and its
restriction to a cofinal subset $\Gamma' \subseteq \Gamma$. -/
noncomputable def cofinalMeasurableEquiv :
    DirectedInverseLimit P f ≃ᵐ
      DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h) where
  toEquiv := cofinalEquiv h_cof hf_comp
  measurable_toFun := measurable_restrict Γ'
  measurable_invFun := measurable_cofinalExtend h_cof hf_comp hf_meas

/-- Definitional unfolding of `Topology.DirectedInverseLimit.cofinalMeasurableEquiv`. -/
lemma cofinalMeasurableEquiv_def :
    cofinalMeasurableEquiv (P := P) (f := f) h_cof hf_comp hf_meas =
      { toEquiv := cofinalEquiv h_cof hf_comp
        measurable_toFun := measurable_restrict Γ'
        measurable_invFun := measurable_cofinalExtend h_cof hf_comp hf_meas } := rfl

@[simp, grind =]
lemma cofinalMeasurableEquiv_apply (x : DirectedInverseLimit P f) (γ' : Γ') :
    (cofinalMeasurableEquiv h_cof hf_comp hf_meas x).val γ' = x.val γ'.val := rfl

@[simp, grind =]
lemma cofinalMeasurableEquiv_symm_apply
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ : Γ) :
    ((cofinalMeasurableEquiv h_cof hf_comp hf_meas).symm y).val γ =
      (cofinalExtend h_cof hf_comp y).val γ := rfl

end CofinalMeasurable

end MeasurableStructure

section ConstMeasurable

variable (Γ X : Type*) [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ] [MeasurableSpace X]

/-- Canonical measurable equivalence between the inverse limit of a constant measurable system with
identity bonding maps over a nonempty directed preorder $\Gamma$ and $X$. -/
noncomputable def measurableEquivConst :
    DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id) ≃ᵐ X where
  toEquiv := equivConst Γ X
  measurable_toFun := measurable_proj (Classical.arbitrary Γ)
  measurable_invFun := Measurable.subtype_mk (measurable_pi_iff.mpr fun _ ↦ measurable_id)

/-- Definitional unfolding of `Topology.DirectedInverseLimit.measurableEquivConst`. -/
lemma measurableEquivConst_def :
    measurableEquivConst Γ X =
      { toEquiv := equivConst Γ X
        measurable_toFun := measurable_proj (Classical.arbitrary Γ)
        measurable_invFun :=
          Measurable.subtype_mk (measurable_pi_iff.mpr fun _ ↦ measurable_id) } := rfl

/-- Evaluating `Topology.DirectedInverseLimit.measurableEquivConst` matches every projection. -/
lemma measurableEquivConst_apply_eq
    (x : DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) (γ : Γ) :
    measurableEquivConst Γ X x = x.val γ :=
  equivConst_apply_eq Γ X x γ

@[simp, grind =]
lemma measurableEquivConst_symm_apply (a : X) (γ : Γ) :
    ((measurableEquivConst Γ X).symm a).val γ = a := rfl

end ConstMeasurable

end Topology.DirectedInverseLimit

namespace MeasureTheory

open Topology Topology.DirectedInverseLimit

section InverseMeasureFamily

/-- A projective (inverse) system of measure spaces over a preorder $\iota$: functorial bonding
maps $T_{i \le j} \colon \Omega_j \to \Omega_i$ that are measurable and measure-preserving from
$\mu_j$ to $\mu_i$. -/
class IsInverseMeasureFamily {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i)
    (μ : ∀ i, Measure (Ω i)) : Prop where
  map_self : ∀ (i : ι) (x : Ω i), T le_rfl x = x
  map_comp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : Ω k),
    T (hij.trans hjk) x = T hij (T hjk x)
  measurePreserving : ∀ ⦃i j : ι⦄ (hij : i ≤ j), MeasurePreserving (T hij) (μ j) (μ i)

lemma IsInverseMeasureFamily.measurable {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i)
    (μ : ∀ i, Measure (Ω i)) [IsInverseMeasureFamily T μ]
    {i j : ι} (hij : i ≤ j) : Measurable (T hij) :=
  (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hij).measurable

lemma IsInverseMeasureFamily.restrict {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i)
    (μ : ∀ i, Measure (Ω i)) [IsInverseMeasureFamily T μ] (Γ' : Set ι) :
    IsInverseMeasureFamily (Ω := fun i' : Γ' ↦ Ω i'.val)
      (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val) where
  map_self i' x := IsInverseMeasureFamily.map_self (T := T) (μ := μ) i'.val x
  map_comp _ _ _ h₁₂ h₂₃ x := IsInverseMeasureFamily.map_comp (T := T) (μ := μ) h₁₂ h₂₃ x
  measurePreserving _ _ h := IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) h

lemma IsInverseMeasureFamily.measure_univ_eq {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))
    [IsInverseMeasureFamily T μ] (i j : ι) :
    μ i univ = μ j univ := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have hi := (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hik).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  have hj := (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hjk).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at hi hj
  exact hi.symm.trans hj

/-- An inverse system $(\Omega_i, T_{i \le j})$ in $\mathbf{Set}$ is *simply maximal* if its
inverse limit $\varprojlim \Omega_i$ is nonempty and every coordinate projection
$\pi_i \colon \varprojlim \Omega \to \Omega_i$ is surjective. -/
def IsSimplyMaximal {ι : Type*} [Preorder ι] (Ω : ι → Type*)
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) : Prop :=
  Nonempty (DirectedInverseLimit Ω T) ∧ ∀ i : ι, Function.Surjective (proj (P := Ω) (f := T) i)

lemma isSimplyMaximal_def {ι : Type*} [Preorder ι] (Ω : ι → Type*)
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) :
    IsSimplyMaximal Ω T =
      (Nonempty (DirectedInverseLimit Ω T) ∧
        ∀ i : ι, Function.Surjective (proj (P := Ω) (f := T) i)) := rfl

lemma isSimplyMaximal_iff {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} :
    IsSimplyMaximal Ω T ↔
      Nonempty (DirectedInverseLimit Ω T) ∧
        ∀ i : ι, Function.Surjective (proj (P := Ω) (f := T) i) := Iff.rfl

lemma IsSimplyMaximal.nonempty {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} (h : IsSimplyMaximal Ω T) :
    Nonempty (DirectedInverseLimit Ω T) := h.1

lemma IsSimplyMaximal.surjective_proj {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} (h : IsSimplyMaximal Ω T) (i : ι) :
    Function.Surjective (proj (P := Ω) (f := T) i) := h.2 i

lemma IsSimplyMaximal.surjective_bond {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} (h : IsSimplyMaximal Ω T) {i j : ι} (hij : i ≤ j) :
    Function.Surjective (T hij) := by
  intro y
  obtain ⟨x, hx⟩ := h.2 i y
  refine ⟨x.val j, ?_⟩
  rw [x.bond hij]
  exact hx

lemma IsSimplyMaximal.of_compatible {ι : Type*} [Preorder ι] {Ω : ι → Type*}
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} {N : Type*} [Nonempty N]
    (S : ∀ i : ι, N → Ω i)
    (hS_comp : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (n : N), T hij (S j n) = S i n)
    (hS_surj : ∀ i : ι, Function.Surjective (S i)) :
    IsSimplyMaximal Ω T := by
  refine ⟨⟨lift S hS_comp (Classical.arbitrary N)⟩, fun i y ↦ ?_⟩
  obtain ⟨n, hn⟩ := hS_surj i y
  exact ⟨lift S hS_comp n, hn⟩

end InverseMeasureFamily

private lemma proj_eq_bond_comp_proj {ι : Type*} [Preorder ι] (Ω : ι → Type*)
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) {i j : ι} (hij : i ≤ j) :
    proj (P := Ω) (f := T) i = T hij ∘ proj (P := Ω) (f := T) j := by
  ext x
  exact (x.bond hij).symm

section CylinderAlgebra

variable {ι : Type*} [Preorder ι] (Ω : ι → Type*)
  (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) [∀ i, MeasurableSpace (Ω i)]

/-- The cylinder set algebra $\mathcal{F}_0 = \bigcup_{i \in \iota} \pi_i^{-1}(\mathcal{F}_i)$
on `Topology.DirectedInverseLimit Ω T`. -/
def cylinderAlgebra : Set (Set (DirectedInverseLimit Ω T)) :=
  ⋃ i : ι, {S | ∃ A : Set (Ω i), MeasurableSet A ∧ S = proj (P := Ω) (f := T) i ⁻¹' A}

lemma cylinderAlgebra_def :
    cylinderAlgebra Ω T =
      ⋃ i : ι, {S | ∃ A : Set (Ω i), MeasurableSet A ∧ S = proj (P := Ω) (f := T) i ⁻¹' A} :=
  rfl

lemma mem_cylinderAlgebra_iff {S : Set (DirectedInverseLimit Ω T)} :
    S ∈ cylinderAlgebra Ω T ↔
      ∃ (i : ι) (A : Set (Ω i)), MeasurableSet A ∧ S = proj (P := Ω) (f := T) i ⁻¹' A := by
  simp [cylinderAlgebra_def]

lemma preimage_proj_mem_cylinderAlgebra {i : ι} {A : Set (Ω i)} (hA : MeasurableSet A) :
    proj (P := Ω) (f := T) i ⁻¹' A ∈ cylinderAlgebra Ω T :=
  (mem_cylinderAlgebra_iff Ω T).mpr ⟨i, A, hA, rfl⟩

lemma measurableSet_of_mem_cylinderAlgebra {S : Set (DirectedInverseLimit Ω T)}
    (hS : S ∈ cylinderAlgebra Ω T) : MeasurableSet S := by
  rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, hA, rfl⟩
  exact measurable_proj i hA

/-- For measurable bonding maps over a directed preorder, `cylinderAlgebra Ω T` is a $\pi$-system.
-/
theorem isPiSystem_cylinderAlgebra [IsDirectedOrder ι]
    (hT : ∀ ⦃i j : ι⦄ (hij : i ≤ j), Measurable (T hij)) :
    IsPiSystem (cylinderAlgebra Ω T) := by
  intro S₁ hS₁ S₂ hS₂ _
  rcases (mem_cylinderAlgebra_iff Ω T).mp hS₁ with ⟨i, A, hA, rfl⟩
  rcases (mem_cylinderAlgebra_iff Ω T).mp hS₂ with ⟨j, B, hB, rfl⟩
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  refine (mem_cylinderAlgebra_iff Ω T).mpr
    ⟨k, (T hik ⁻¹' A) ∩ (T hjk ⁻¹' B), (hT hik hA).inter (hT hjk hB), ?_⟩
  rw [preimage_inter, ← preimage_comp, ← preimage_comp,
    ← proj_eq_bond_comp_proj Ω T hik, ← proj_eq_bond_comp_proj Ω T hjk]

/-- Over a nonempty directed preorder with measurable bonding maps, `cylinderAlgebra Ω T` is a
set algebra. -/
theorem isSetAlgebra_cylinderAlgebra [IsDirectedOrder ι] [Nonempty ι]
    (hT : ∀ ⦃i j : ι⦄ (hij : i ≤ j), Measurable (T hij)) :
    IsSetAlgebra (cylinderAlgebra Ω T) where
  empty_mem := (mem_cylinderAlgebra_iff Ω T).mpr
    ⟨Classical.arbitrary ι, ∅, MeasurableSet.empty, preimage_empty.symm⟩
  compl_mem := by
    intro S hS
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, hA, rfl⟩
    exact (mem_cylinderAlgebra_iff Ω T).mpr ⟨i, Aᶜ, hA.compl, preimage_compl.symm⟩
  union_mem := by
    intro S₁ S₂ hS₁ hS₂
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS₁ with ⟨i, A, hA, rfl⟩
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS₂ with ⟨j, B, hB, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine (mem_cylinderAlgebra_iff Ω T).mpr
      ⟨k, (T hik ⁻¹' A) ∪ (T hjk ⁻¹' B), (hT hik hA).union (hT hjk hB), ?_⟩
    rw [preimage_union, ← preimage_comp, ← preimage_comp,
      ← proj_eq_bond_comp_proj Ω T hik, ← proj_eq_bond_comp_proj Ω T hjk]

/-- `cylinderAlgebra Ω T` generates the canonical subspace $\sigma$-algebra on
`Topology.DirectedInverseLimit Ω T`. -/
theorem generateFrom_cylinderAlgebra_eq :
    MeasurableSpace.generateFrom (cylinderAlgebra Ω T) =
      (inferInstance : MeasurableSpace (DirectedInverseLimit Ω T)) := by
  refine le_antisymm ?_ ?_
  · exact MeasurableSpace.generateFrom_le fun _ hS ↦ measurableSet_of_mem_cylinderAlgebra Ω T hS
  · rw [measurableSpace_eq_iSup_comap]
    refine iSup_le fun i S hS ↦ ?_
    rcases hS with ⟨A, hA, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (preimage_proj_mem_cylinderAlgebra Ω T hA)

end CylinderAlgebra

section CylinderContent

variable {ι : Type*} [Preorder ι] {Ω : ι → Type*}
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i))

/-- The cylinder set function evaluating a set $S \in \mathcal{F}_0$ via its defining marginal
measure $\mu_i(A)$ when $S = \pi_i^{-1}(A)$, and returning $0$ outside $\mathcal{F}_0$. -/
noncomputable def cylinderFun (S : Set (DirectedInverseLimit Ω T)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ (i : ι) (A : Set (Ω i)), MeasurableSet A ∧ S = proj (P := Ω) (f := T) i ⁻¹' A then
    μ h.choose h.choose_spec.choose
  else 0

lemma cylinderFun_of_notMem {S : Set (DirectedInverseLimit Ω T)} (hS : S ∉ cylinderAlgebra Ω T) :
    cylinderFun (T := T) μ S = 0 := by
  have hnot : ¬ ∃ (i : ι) (A : Set (Ω i)),
      MeasurableSet A ∧ S = proj (P := Ω) (f := T) i ⁻¹' A :=
    fun h ↦ hS ((mem_cylinderAlgebra_iff Ω T).mpr h)
  simp [cylinderFun, hnot]

lemma cylinderFun_preimage_eq [IsDirectedOrder ι] [IsInverseMeasureFamily T μ]
    (hmax : IsSimplyMaximal Ω T) {i j : ι} {A : Set (Ω i)} {B : Set (Ω j)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (heq : proj (P := Ω) (f := T) i ⁻¹' A = proj (P := Ω) (f := T) j ⁻¹' B) :
    μ i A = μ j B := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have hpre :
      proj (P := Ω) (f := T) k ⁻¹' (T hik ⁻¹' A) =
        proj (P := Ω) (f := T) k ⁻¹' (T hjk ⁻¹' B) := by
    rw [← preimage_comp, ← preimage_comp, ← proj_eq_bond_comp_proj Ω T hik,
      ← proj_eq_bond_comp_proj Ω T hjk, heq]
  have hset : T hik ⁻¹' A = T hjk ⁻¹' B := (hmax.surjective_proj k).preimage_injective hpre
  rw [← (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hik).measure_preimage
        hA.nullMeasurableSet,
      ← (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hjk).measure_preimage
        hB.nullMeasurableSet,
      hset]

@[simp, grind =]
lemma cylinderFun_preimage [IsDirectedOrder ι] [IsInverseMeasureFamily T μ]
    (hmax : IsSimplyMaximal Ω T) {i : ι} {A : Set (Ω i)} (hA : MeasurableSet A) :
    cylinderFun (T := T) μ (proj (P := Ω) (f := T) i ⁻¹' A) = μ i A := by
  classical
  have hex : ∃ (j : ι) (B : Set (Ω j)),
      MeasurableSet B ∧
        proj (P := Ω) (f := T) i ⁻¹' A = proj (P := Ω) (f := T) j ⁻¹' B :=
    ⟨i, A, hA, rfl⟩
  simp only [cylinderFun, hex, ↓reduceDIte]
  exact (cylinderFun_preimage_eq μ hmax hA hex.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.2).symm

/-- Finitely additive `AddContent ℝ≥0∞` on `cylinderAlgebra Ω T` for a simply maximal inverse
measure family over a nonempty directed preorder. -/
noncomputable def cylinderContent [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hmax : IsSimplyMaximal Ω T) :
    AddContent ℝ≥0∞ (cylinderAlgebra Ω T) :=
  (isSetAlgebra_cylinderAlgebra Ω T (fun _ _ h ↦
      IsInverseMeasureFamily.measurable (T := T) (μ := μ) h)).isSetRing.addContent_of_union
    (cylinderFun (T := T) μ)
    (by
      rw [← preimage_empty (f := proj (P := Ω) (f := T) (Classical.arbitrary ι)),
        cylinderFun_preimage μ hmax MeasurableSet.empty, measure_empty])
    (by
      intro S₁ S₂ hS₁ hS₂ hdisj
      rcases (mem_cylinderAlgebra_iff Ω T).mp hS₁ with ⟨i, A, hA, rfl⟩
      rcases (mem_cylinderAlgebra_iff Ω T).mp hS₂ with ⟨j, B, hB, rfl⟩
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      have hAi :
          proj (P := Ω) (f := T) i ⁻¹' A =
            proj (P := Ω) (f := T) k ⁻¹' (T hik ⁻¹' A) := by
        rw [← preimage_comp, ← proj_eq_bond_comp_proj Ω T hik]
      have hBj :
          proj (P := Ω) (f := T) j ⁻¹' B =
            proj (P := Ω) (f := T) k ⁻¹' (T hjk ⁻¹' B) := by
        rw [← preimage_comp, ← proj_eq_bond_comp_proj Ω T hjk]
      have hA_k : MeasurableSet (T hik ⁻¹' A) :=
        IsInverseMeasureFamily.measurable (T := T) (μ := μ) hik hA
      have hB_k : MeasurableSet (T hjk ⁻¹' B) :=
        IsInverseMeasureFamily.measurable (T := T) (μ := μ) hjk hB
      have hdisj_k : Disjoint (T hik ⁻¹' A) (T hjk ⁻¹' B) := by
        rw [Set.disjoint_iff_inter_eq_empty] at hdisj ⊢
        apply (hmax.surjective_proj k).preimage_injective
        rw [preimage_empty, preimage_inter, ← hAi, ← hBj, hdisj]
      rw [hAi, hBj, ← preimage_union, cylinderFun_preimage μ hmax (hA_k.union hB_k),
        cylinderFun_preimage μ hmax hA_k, cylinderFun_preimage μ hmax hB_k,
        measure_union hdisj_k hB_k])

lemma cylinderContent_def [IsDirectedOrder ι] [Nonempty ι] [IsInverseMeasureFamily T μ]
    (hmax : IsSimplyMaximal Ω T) (S : Set (DirectedInverseLimit Ω T)) :
    cylinderContent μ hmax S = cylinderFun (T := T) μ S := rfl

@[simp, grind =]
lemma cylinderContent_preimage [IsDirectedOrder ι] [Nonempty ι] [IsInverseMeasureFamily T μ]
    (hmax : IsSimplyMaximal Ω T) {i : ι} {A : Set (Ω i)} (hA : MeasurableSet A) :
    cylinderContent μ hmax (proj (P := Ω) (f := T) i ⁻¹' A) = μ i A :=
  cylinderFun_preimage μ hmax hA

end CylinderContent

section InverseLimitMeasure

variable {ι : Type*} [Preorder ι] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)]
  (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))

/-- A projective system of measure spaces is *convergent* ($\sigma$-additive on $\mathcal{F}_0$)
if it is simply maximal and `cylinderFun μ` is countably additive on every pairwise disjoint
sequence of cylinder sets whose union lies in the cylinder algebra. -/
def IsSigmaAdditiveOnCylinder : Prop :=
  IsSimplyMaximal Ω T ∧
    ∀ f : ℕ → Set (DirectedInverseLimit Ω T),
      (∀ n, f n ∈ cylinderAlgebra Ω T) →
      (⋃ n, f n) ∈ cylinderAlgebra Ω T →
      Pairwise (Disjoint on f) →
      cylinderFun (T := T) μ (⋃ n, f n) = ∑' n, cylinderFun (T := T) μ (f n)

lemma isSigmaAdditiveOnCylinder_def :
    IsSigmaAdditiveOnCylinder T μ =
      (IsSimplyMaximal Ω T ∧
        ∀ f : ℕ → Set (DirectedInverseLimit Ω T),
          (∀ n, f n ∈ cylinderAlgebra Ω T) →
          (⋃ n, f n) ∈ cylinderAlgebra Ω T →
          Pairwise (Disjoint on f) →
          cylinderFun (T := T) μ (⋃ n, f n) = ∑' n, cylinderFun (T := T) μ (f n)) := rfl

lemma isSigmaAdditiveOnCylinder_iff {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i}
    {μ : ∀ i, Measure (Ω i)} :
    IsSigmaAdditiveOnCylinder T μ ↔
      IsSimplyMaximal Ω T ∧
        ∀ f : ℕ → Set (DirectedInverseLimit Ω T),
          (∀ n, f n ∈ cylinderAlgebra Ω T) →
          (⋃ n, f n) ∈ cylinderAlgebra Ω T →
          Pairwise (Disjoint on f) →
          cylinderFun (T := T) μ (⋃ n, f n) = ∑' n, cylinderFun (T := T) μ (f n) := Iff.rfl

lemma IsSigmaAdditiveOnCylinder.isSimplyMaximal {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i}
    {μ : ∀ i, Measure (Ω i)} (h : IsSigmaAdditiveOnCylinder T μ) :
    IsSimplyMaximal Ω T := h.1

lemma IsSigmaAdditiveOnCylinder.isSigmaSubadditive_cylinderContent
    [IsDirectedOrder ι] [Nonempty ι] [IsInverseMeasureFamily T μ]
    (hσ : IsSigmaAdditiveOnCylinder T μ) :
    (cylinderContent μ hσ.isSimplyMaximal).IsSigmaSubadditive := by
  have hA := isSetAlgebra_cylinderAlgebra Ω T fun _ _ h ↦
    IsInverseMeasureFamily.measurable (T := T) (μ := μ) h
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hA.isSetRing fun f hf hfU hdisj ↦ ?_
  simpa [cylinderContent_def] using hσ.2 f hf hfU hdisj

/-- The canonical inverse limit measure $\varprojlim_i \mu_i$ on `Topology.DirectedInverseLimit Ω T`
for a convergent projective system of measure spaces. -/
noncomputable def inverseLimitMeasure [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ) :
    Measure (DirectedInverseLimit Ω T) :=
  (cylinderContent μ hσ.isSimplyMaximal).measure
    (isSetAlgebra_cylinderAlgebra Ω T fun _ _ h ↦
      IsInverseMeasureFamily.measurable (T := T) (μ := μ) h).isSetRing.isSetSemiring
    (generateFrom_cylinderAlgebra_eq Ω T).symm.le
    (IsSigmaAdditiveOnCylinder.isSigmaSubadditive_cylinderContent T μ hσ)

lemma inverseLimitMeasure_def [IsDirectedOrder ι] [Nonempty ι] [IsInverseMeasureFamily T μ]
    (hσ : IsSigmaAdditiveOnCylinder T μ) :
    inverseLimitMeasure T μ hσ =
      (cylinderContent μ hσ.isSimplyMaximal).measure
        (isSetAlgebra_cylinderAlgebra Ω T fun _ _ h ↦
          IsInverseMeasureFamily.measurable (T := T) (μ := μ) h).isSetRing.isSetSemiring
        (generateFrom_cylinderAlgebra_eq Ω T).symm.le
        (IsSigmaAdditiveOnCylinder.isSigmaSubadditive_cylinderContent T μ hσ) := rfl

lemma inverseLimitMeasure_apply_mem_cylinderAlgebra [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ)
    {S : Set (DirectedInverseLimit Ω T)} (hS : S ∈ cylinderAlgebra Ω T) :
    inverseLimitMeasure T μ hσ S = cylinderFun (T := T) μ S := by
  rw [inverseLimitMeasure_def,
    AddContent.measure_eq _ _ (generateFrom_cylinderAlgebra_eq Ω T).symm _ hS, cylinderContent_def]

@[simp, grind =]
lemma inverseLimitMeasure_preimage_proj [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ)
    (i : ι) {A : Set (Ω i)} (hA : MeasurableSet A) :
    inverseLimitMeasure T μ hσ (proj (P := Ω) (f := T) i ⁻¹' A) = μ i A := by
  rw [inverseLimitMeasure_apply_mem_cylinderAlgebra T μ hσ
    (preimage_proj_mem_cylinderAlgebra Ω T hA), cylinderFun_preimage μ hσ.isSimplyMaximal hA]

/-- Every coordinate projection $\pi_i$ from the inverse limit space is measure-preserving. -/
theorem measurePreserving_proj [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ) (i : ι) :
    MeasurePreserving (proj (P := Ω) (f := T) i) (inverseLimitMeasure T μ hσ) (μ i) where
  measurable := measurable_proj i
  map_eq := by
    ext A hA
    rw [Measure.map_apply (measurable_proj i) hA,
      inverseLimitMeasure_preimage_proj T μ hσ i hA]

/-- If every marginal measure $\mu_i$ is finite, then `inverseLimitMeasure T μ hσ` is finite. -/
theorem isFiniteMeasure_inverseLimitMeasure [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ)
    [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (inverseLimitMeasure T μ hσ) := by
  refine ⟨?_⟩
  let i₀ := Classical.arbitrary ι
  rw [← preimage_univ (f := proj (P := Ω) (f := T) i₀),
    inverseLimitMeasure_preimage_proj T μ hσ i₀ MeasurableSet.univ]
  exact measure_lt_top (μ i₀) univ

/-- If every marginal measure $\mu_i$ is a probability measure, then `inverseLimitMeasure T μ hσ`
is a probability measure. -/
theorem isProbabilityMeasure_inverseLimitMeasure [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (inverseLimitMeasure T μ hσ) := by
  refine ⟨?_⟩
  let i₀ := Classical.arbitrary ι
  rw [← preimage_univ (f := proj (P := Ω) (f := T) i₀),
    inverseLimitMeasure_preimage_proj T μ hσ i₀ MeasurableSet.univ, measure_univ]

/-- Uniqueness of finite (in particular probability) inverse limit measures: any finite measure on
`Topology.DirectedInverseLimit Ω T` making every coordinate projection measure-preserving agrees
with `inverseLimitMeasure T μ hσ`. -/
theorem inverseLimitMeasure_unique [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] (hσ : IsSigmaAdditiveOnCylinder T μ)
    (ν : Measure (DirectedInverseLimit Ω T)) [IsFiniteMeasure ν]
    (hν : ∀ i : ι, MeasurePreserving (proj (P := Ω) (f := T) i) ν (μ i)) :
    ν = inverseLimitMeasure T μ hσ := by
  refine ext_of_generate_finite (cylinderAlgebra Ω T)
    (generateFrom_cylinderAlgebra_eq Ω T).symm
    (isPiSystem_cylinderAlgebra Ω T fun _ _ h ↦
      IsInverseMeasureFamily.measurable (T := T) (μ := μ) h)
    (fun S hS ↦ ?_) ?_
  · rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, hA, rfl⟩
    rw [(hν i).measure_preimage hA.nullMeasurableSet,
      inverseLimitMeasure_preimage_proj T μ hσ i hA]
  · let i₀ := Classical.arbitrary ι
    rw [← preimage_univ (f := proj (P := Ω) (f := T) i₀),
      (hν i₀).measure_preimage MeasurableSet.univ.nullMeasurableSet,
      inverseLimitMeasure_preimage_proj T μ hσ i₀ MeasurableSet.univ]

end InverseLimitMeasure

section UpperBoundSimpleMax

variable {ι : Type*} [Preorder ι] {Ω : ι → Type*}
  {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i}

/-- Bochner's upper-bound criterion: a nonempty space $N$ with compatible surjections
$S_i \colon N \to \Omega_i$ witnesses simple maximality. -/
theorem isSimplyMaximal_of_upperBound {N : Type*} [Nonempty N]
    (S : ∀ i : ι, N → Ω i)
    (hS_comp : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (n : N), T hij (S j n) = S i n)
    (hS_surj : ∀ i : ι, Function.Surjective (S i)) :
    IsSimplyMaximal Ω T :=
  IsSimplyMaximal.of_compatible S hS_comp hS_surj

end UpperBoundSimpleMax

section UpperBound

variable {ι : Type*} [Preorder ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))

/-- Bochner's upper-bound convergence criterion: any compatible family of surjective
measure-preserving maps $S_i \colon (N, \nu) \to (\Omega_i, \mu_i)$ from a nonempty measure space
forces `IsSigmaAdditiveOnCylinder T μ`. -/
theorem isSigmaAdditiveOnCylinder_of_upperBound [IsDirectedOrder ι]
    [IsInverseMeasureFamily T μ] {N : Type*} [Nonempty N] [MeasurableSpace N]
    {ν : Measure N} (S : ∀ i : ι, N → Ω i)
    (hS_comp : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (n : N), T hij (S j n) = S i n)
    (hS_surj : ∀ i : ι, Function.Surjective (S i))
    (hS_mp : ∀ i : ι, MeasurePreserving (S i) ν (μ i)) :
    IsSigmaAdditiveOnCylinder T μ := by
  have hmax := isSimplyMaximal_of_upperBound (T := T) S hS_comp hS_surj
  refine ⟨hmax, fun f hf hfU hdisj ↦ ?_⟩
  let φ : N → DirectedInverseLimit Ω T := lift S hS_comp
  have hφ_pre : ∀ (C : Set (DirectedInverseLimit Ω T)), C ∈ cylinderAlgebra Ω T →
      MeasurableSet (φ ⁻¹' C) ∧ cylinderFun (T := T) μ C = ν (φ ⁻¹' C) := by
    intro C hC
    rcases (mem_cylinderAlgebra_iff Ω T).mp hC with ⟨i, A, hA, rfl⟩
    have hpre : φ ⁻¹' (proj (P := Ω) (f := T) i ⁻¹' A) = S i ⁻¹' A := rfl
    refine ⟨(hS_mp i).measurable hA, ?_⟩
    rw [cylinderFun_preimage μ hmax hA, hpre, (hS_mp i).measure_preimage hA.nullMeasurableSet]
  have hU_spec := hφ_pre (⋃ n, f n) hfU
  have hf_spec : ∀ n, MeasurableSet (φ ⁻¹' f n) ∧ cylinderFun (T := T) μ (f n) = ν (φ ⁻¹' f n) :=
    fun n ↦ hφ_pre (f n) (hf n)
  rw [hU_spec.2, preimage_iUnion, measure_iUnion
    (fun i j hij ↦ (hdisj hij).preimage φ) (fun n ↦ (hf_spec n).1)]
  exact tsum_congr fun n ↦ (hf_spec n).2.symm

/-- For finite marginal measures, the universal lift `lift S hS_comp : N → DirectedInverseLimit Ω T`
from an upper-bound measure space $(N, \nu)$ is measure-preserving into `inverseLimitMeasure`. -/
theorem measurePreserving_lift_of_upperBound [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] {N : Type*} [Nonempty N] [MeasurableSpace N]
    {ν : Measure N} [IsFiniteMeasure ν] (S : ∀ i : ι, N → Ω i)
    (hS_comp : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (n : N), T hij (S j n) = S i n)
    (hS_surj : ∀ i : ι, Function.Surjective (S i))
    (hS_mp : ∀ i : ι, MeasurePreserving (S i) ν (μ i)) :
    MeasurePreserving (lift S hS_comp) ν
      (inverseLimitMeasure T μ
        (isSigmaAdditiveOnCylinder_of_upperBound T μ S hS_comp hS_surj hS_mp)) := by
  have hσ := isSigmaAdditiveOnCylinder_of_upperBound T μ S hS_comp hS_surj hS_mp
  have hmeas : Measurable (lift S hS_comp) := measurable_lift S hS_comp fun i ↦ (hS_mp i).measurable
  refine ⟨hmeas, inverseLimitMeasure_unique T μ hσ (ν.map (lift S hS_comp)) fun i ↦ ?_⟩
  have hcomp : proj (P := Ω) (f := T) i ∘ lift S hS_comp = S i := proj_comp_lift S hS_comp i
  refine ⟨measurable_proj i, ?_⟩
  rw [Measure.map_map (measurable_proj i) hmeas, hcomp, (hS_mp i).map_eq]

/-- Version of `measurePreserving_lift_of_upperBound` targeting an arbitrary convergence witness
`hσ : IsSigmaAdditiveOnCylinder T μ`. -/
theorem measurePreserving_lift_of_upperBound_eq [IsDirectedOrder ι] [Nonempty ι]
    [IsInverseMeasureFamily T μ] {N : Type*} [MeasurableSpace N]
    {ν : Measure N} [IsFiniteMeasure ν] (hσ : IsSigmaAdditiveOnCylinder T μ)
    (S : ∀ i : ι, N → Ω i)
    (hS_comp : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (n : N), T hij (S j n) = S i n)
    (hS_mp : ∀ i : ι, MeasurePreserving (S i) ν (μ i)) :
    MeasurePreserving (lift S hS_comp) ν (inverseLimitMeasure T μ hσ) := by
  have hmeas : Measurable (lift S hS_comp) := measurable_lift S hS_comp fun i ↦ (hS_mp i).measurable
  refine ⟨hmeas, inverseLimitMeasure_unique T μ hσ (ν.map (lift S hS_comp)) fun i ↦ ?_⟩
  have hcomp : proj (P := Ω) (f := T) i ∘ lift S hS_comp = S i := proj_comp_lift S hS_comp i
  refine ⟨measurable_proj i, ?_⟩
  rw [Measure.map_map (measurable_proj i) hmeas, hcomp, (hS_mp i).map_eq]

end UpperBound

section Cofinal

section CofinalSimpleMax

variable {ι : Type*} [Preorder ι] {Ω : ι → Type*} {T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i}

/-- Simple maximality passes from an inverse system over $\iota$ to any subset $\Gamma' \subseteq
\iota$. -/
theorem IsSimplyMaximal.restrict (hmax : IsSimplyMaximal Ω T) (Γ' : Set ι) :
    IsSimplyMaximal (fun i' : Γ' ↦ Ω i'.val) (fun _ _ h ↦ T h) := by
  refine ⟨⟨DirectedInverseLimit.restrict Γ' hmax.nonempty.some⟩, fun i' y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hmax.surjective_proj i'.val y
  exact ⟨DirectedInverseLimit.restrict Γ' x, hx⟩

/-- Conversely, when $\Gamma' \subseteq \iota$ is cofinal, bonding maps are functorial, and every
$T_{i \le j}$ is surjective, simple maximality over $\Gamma'$ lifts back to $\iota$. -/
theorem isSimplyMaximal_of_restrict_of_surjective [IsDirectedOrder ι]
    {Γ' : Set ι} (hcof : IsCofinal Γ')
    (hf_comp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : Ω k),
      T (hij.trans hjk) x = T hij (T hjk x))
    (hmax' : IsSimplyMaximal (fun i' : Γ' ↦ Ω i'.val) (fun _ _ h ↦ T h))
    (hT_surj : ∀ ⦃i j : ι⦄ (hij : i ≤ j), Function.Surjective (T hij)) :
    IsSimplyMaximal Ω T := by
  refine ⟨⟨cofinalExtend hcof hf_comp hmax'.nonempty.some⟩, fun i y ↦ ?_⟩
  obtain ⟨j, hj, hij⟩ := hcof i
  obtain ⟨z, hz⟩ := hT_surj hij y
  obtain ⟨x', hx'⟩ := hmax'.surjective_proj ⟨j, hj⟩ z
  rw [proj_apply] at hx'
  refine ⟨cofinalExtend hcof hf_comp x', ?_⟩
  rw [proj_apply, cofinalExtend_apply_of_le (γ' := ⟨j, hj⟩) hcof hf_comp x' hij, hx', hz]

end CofinalSimpleMax

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]

/-- Any cofinal subset of a directed preorder is directed. -/
lemma isDirectedOrder_of_isCofinal {Γ' : Set ι} (hcof : IsCofinal Γ') :
    IsDirectedOrder Γ' := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨c, hac, hbc⟩ := exists_ge_ge a.val b.val
  obtain ⟨d, hd, hcd⟩ := hcof c
  exact ⟨⟨d, hd⟩, hac.trans hcd, hbc.trans hcd⟩

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))

/-- Under simple maximality of the full system, convergence on $\iota$ is equivalent to convergence
on any cofinal subset $\Gamma' \subseteq \iota$. -/
theorem isSigmaAdditiveOnCylinder_restrict_iff [IsInverseMeasureFamily T μ]
    {Γ' : Set ι} (hcof : IsCofinal Γ') (hmax : IsSimplyMaximal Ω T) :
    IsSigmaAdditiveOnCylinder (Ω := fun i' : Γ' ↦ Ω i'.val)
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val) ↔
      IsSigmaAdditiveOnCylinder T μ := by
  have hdir' : IsDirectedOrder Γ' := isDirectedOrder_of_isCofinal hcof
  have hfam' :
      IsInverseMeasureFamily (Ω := fun i' : Γ' ↦ Ω i'.val)
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val) :=
    IsInverseMeasureFamily.restrict T μ Γ'
  have hmax' := hmax.restrict Γ'
  have hcomp : ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : Ω k),
      T (hij.trans hjk) x = T hij (T hjk x) := fun _ _ _ h₁₂ h₂₃ x ↦
    IsInverseMeasureFamily.map_comp (T := T) (μ := μ) h₁₂ h₂₃ x
  let e := cofinalEquiv (P := Ω) (f := T) hcof hcomp
  have himg : ∀ (S : Set (DirectedInverseLimit Ω T)), S ∈ cylinderAlgebra Ω T →
      ⇑e '' S ∈ cylinderAlgebra (fun i' : Γ' ↦ Ω i'.val) (fun _ _ h ↦ T h) ∧
        cylinderFun (Ω := fun i' : Γ' ↦ Ω i'.val) (T := fun _ _ h ↦ T h)
          (fun i' : Γ' ↦ μ i'.val) (⇑e '' S) = cylinderFun (T := T) μ S := by
    intro S hS
    rcases (mem_cylinderAlgebra_iff Ω T).mp hS with ⟨i, A, hA, rfl⟩
    obtain ⟨j, hj, hij⟩ := hcof i
    have hj_mem : (proj (P := fun i' : Γ' ↦ Ω i'.val) (f := fun _ _ h ↦ T h) ⟨j, hj⟩) ⁻¹'
        (T hij ⁻¹' A) = ⇑e '' ((proj (P := Ω) (f := T) i) ⁻¹' A) := by
      rw [e.image_eq_preimage_symm]
      ext y
      change T hij (y.val ⟨j, hj⟩) ∈ A ↔ (cofinalExtend hcof hcomp y).val i ∈ A
      rw [cofinalExtend_apply_of_le (γ' := ⟨j, hj⟩) hcof hcomp y hij]
    have hAm : MeasurableSet (T hij ⁻¹' A) :=
      IsInverseMeasureFamily.measurable T μ hij hA
    refine ⟨?_, ?_⟩
    · rw [← hj_mem]
      exact preimage_proj_mem_cylinderAlgebra _ _ hAm
    · rw [← hj_mem,
        cylinderFun_preimage (Ω := fun i' : Γ' ↦ Ω i'.val) (T := fun _ _ h ↦ T h)
          (fun i' : Γ' ↦ μ i'.val) hmax' hAm,
        cylinderFun_preimage μ hmax hA,
        (IsInverseMeasureFamily.measurePreserving (T := T) (μ := μ) hij).measure_preimage
          hA.nullMeasurableSet]
  have hpre : ∀ (S' : Set (DirectedInverseLimit (fun i' : Γ' ↦ Ω i'.val) (fun _ _ h ↦ T h))),
      S' ∈ cylinderAlgebra (fun i' : Γ' ↦ Ω i'.val) (fun _ _ h ↦ T h) →
      ⇑e ⁻¹' S' ∈ cylinderAlgebra Ω T ∧
        cylinderFun (T := T) μ (⇑e ⁻¹' S') =
          cylinderFun (Ω := fun i' : Γ' ↦ Ω i'.val) (T := fun _ _ h ↦ T h)
            (fun i' : Γ' ↦ μ i'.val) S' := by
    intro S' hS'
    rcases (mem_cylinderAlgebra_iff _ _).mp hS' with ⟨i', A, hA, rfl⟩
    have heq : ⇑e ⁻¹' ((proj (P := fun i' : Γ' ↦ Ω i'.val)
        (f := fun _ _ h ↦ T h) i') ⁻¹' A) = proj (P := Ω) (f := T) i'.val ⁻¹' A := rfl
    rw [heq]
    exact ⟨preimage_proj_mem_cylinderAlgebra Ω T hA,
      by rw [cylinderFun_preimage μ hmax hA,
        cylinderFun_preimage (Ω := fun i' : Γ' ↦ Ω i'.val) (T := fun _ _ h ↦ T h)
          (fun i' : Γ' ↦ μ i'.val) hmax' hA]⟩
  refine ⟨fun hσ' ↦ ⟨hmax, fun f hf hfU hdisj ↦ ?_⟩,
    fun hσ ↦ ⟨hmax', fun f' hf' hf'U hdisj' ↦ ?_⟩⟩
  · have he_disj : Pairwise (Disjoint on fun n ↦ ⇑e '' f n) := fun a b hab ↦
      Set.disjoint_iff.mpr fun _ ⟨⟨_, hx, hx_eq⟩, _, hy, hy_eq⟩ ↦
        (hdisj hab).le_bot ⟨hx, e.injective (hx_eq.trans hy_eq.symm) ▸ hy⟩
    have heU : (⋃ n, ⇑e '' f n) = ⇑e '' (⋃ n, f n) := (image_iUnion).symm
    have hUspec := himg (⋃ n, f n) hfU
    rw [← hUspec.2, ← heU, hσ'.2 _ (fun n ↦ (himg _ (hf n)).1) (heU ▸ hUspec.1) he_disj]
    exact tsum_congr fun n ↦ (himg _ (hf n)).2
  · have hpe_disj : Pairwise (Disjoint on fun n ↦ ⇑e ⁻¹' f' n) := fun a b hab ↦
      (hdisj' hab).preimage e
    have hpeU : (⋃ n, ⇑e ⁻¹' f' n) = ⇑e ⁻¹' (⋃ n, f' n) := (preimage_iUnion).symm
    have hUspec := hpre (⋃ n, f' n) hf'U
    rw [← hUspec.2, ← hpeU, hσ.2 _ (fun n ↦ (hpre _ (hf' n)).1) (hpeU ▸ hUspec.1) hpe_disj]
    exact tsum_congr fun n ↦ (hpre _ (hf' n)).2

/-- When a directed inverse system of finite measure spaces is convergent, the canonical restriction
map to a cofinal subset `Γ'` is measure-preserving. -/
theorem measurePreserving_cofinalMeasurableEquiv [Nonempty ι] [IsInverseMeasureFamily T μ]
    [∀ i, IsFiniteMeasure (μ i)] (hσ : IsSigmaAdditiveOnCylinder T μ)
    {Γ' : Set ι} (hcof : IsCofinal Γ') :
    MeasurePreserving
      (cofinalMeasurableEquiv hcof
        (fun _ _ _ h₁₂ h₂₃ x ↦ IsInverseMeasureFamily.map_comp (T := T) (μ := μ) h₁₂ h₂₃ x)
        fun _ _ h ↦ IsInverseMeasureFamily.measurable T μ h)
      (inverseLimitMeasure T μ hσ)
      (@inverseLimitMeasure Γ' _ (fun i' : Γ' ↦ Ω i'.val) _
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val)
        (isDirectedOrder_of_isCofinal hcof) hcof.nonempty.to_subtype
        (IsInverseMeasureFamily.restrict T μ Γ')
        ((isSigmaAdditiveOnCylinder_restrict_iff T μ hcof hσ.isSimplyMaximal).mpr hσ)) := by
  have hdir' : IsDirectedOrder Γ' := isDirectedOrder_of_isCofinal hcof
  have hne' : Nonempty Γ' := hcof.nonempty.to_subtype
  have hfam' :
      IsInverseMeasureFamily (Ω := fun i' : Γ' ↦ Ω i'.val)
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val) :=
    IsInverseMeasureFamily.restrict T μ Γ'
  have hσ' :
      IsSigmaAdditiveOnCylinder (Ω := fun i' : Γ' ↦ Ω i'.val)
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val) :=
    (isSigmaAdditiveOnCylinder_restrict_iff T μ hcof hσ.isSimplyMaximal).mpr hσ
  let e := cofinalMeasurableEquiv (P := Ω) (f := T) hcof
    (fun _ _ _ h₁₂ h₂₃ x ↦ IsInverseMeasureFamily.map_comp (T := T) (μ := μ) h₁₂ h₂₃ x)
    fun _ _ h ↦ IsInverseMeasureFamily.measurable T μ h
  have hfinLim : IsFiniteMeasure (inverseLimitMeasure T μ hσ) :=
    isFiniteMeasure_inverseLimitMeasure T μ hσ
  refine ⟨e.measurable, inverseLimitMeasure_unique _ _ hσ' ((inverseLimitMeasure T μ hσ).map e)
    fun i' ↦ ⟨measurable_proj i', ?_⟩⟩
  rw [Measure.map_map (measurable_proj i') e.measurable]
  have hcomp : proj (P := fun j : Γ' ↦ Ω j.val) (f := fun _ _ h ↦ T h) i' ∘ e =
      proj (P := Ω) (f := T) i'.val := rfl
  rw [hcomp, (measurePreserving_proj T μ hσ i'.val).map_eq]

/-- Inverse direction of `measurePreserving_cofinalMeasurableEquiv`: cofinal extension from
`Γ'` to `ι` is measure-preserving. -/
theorem measurePreserving_cofinalMeasurableEquiv_symm [Nonempty ι] [IsInverseMeasureFamily T μ]
    [∀ i, IsFiniteMeasure (μ i)] (hσ : IsSigmaAdditiveOnCylinder T μ)
    {Γ' : Set ι} (hcof : IsCofinal Γ') :
    MeasurePreserving
      (cofinalMeasurableEquiv hcof
        (fun _ _ _ h₁₂ h₂₃ x ↦ IsInverseMeasureFamily.map_comp (T := T) (μ := μ) h₁₂ h₂₃ x)
        fun _ _ h ↦ IsInverseMeasureFamily.measurable T μ h).symm
      (@inverseLimitMeasure Γ' _ (fun i' : Γ' ↦ Ω i'.val) _
        (fun _ _ h ↦ T h) (fun i' : Γ' ↦ μ i'.val)
        (isDirectedOrder_of_isCofinal hcof) hcof.nonempty.to_subtype
        (IsInverseMeasureFamily.restrict T μ Γ')
        ((isSigmaAdditiveOnCylinder_restrict_iff T μ hcof hσ.isSimplyMaximal).mpr hσ))
      (inverseLimitMeasure T μ hσ) :=
  (measurePreserving_cofinalMeasurableEquiv T μ hσ hcof).symm

end Cofinal

section Functoriality

section FunctorialMap

variable {ι : Type*} [Preorder ι] {Ω₁ Ω₂ : ι → Type*}
  {T₁ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₁ j → Ω₁ i} {T₂ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₂ j → Ω₂ i}

/-- Functorial induced map $\varprojlim \Omega₁ \to \varprojlim \Omega₂$ determined by a
compatible family of maps $\theta_i \colon \Omega₁_i \to \Omega₂_i$. -/
def inverseLimitMap (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x)) :
    DirectedInverseLimit Ω₁ T₁ → DirectedInverseLimit Ω₂ T₂ :=
  lift (fun i x ↦ θ i (x.val i)) fun _ _ hij x ↦ by rw [hθ hij, x.bond hij]

lemma inverseLimitMap_def (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x)) :
    inverseLimitMap (T₁ := T₁) (T₂ := T₂) θ hθ =
      lift (fun i x ↦ θ i (x.val i)) fun _ _ hij x ↦ by rw [hθ hij, x.bond hij] := rfl

@[simp, grind =]
lemma inverseLimitMap_apply (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x))
    (x : DirectedInverseLimit Ω₁ T₁) (i : ι) :
    (inverseLimitMap θ hθ x).val i = θ i (x.val i) := rfl

@[simp, grind =]
lemma proj_comp_inverseLimitMap (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x)) (i : ι) :
    proj (P := Ω₂) (f := T₂) i ∘ inverseLimitMap θ hθ = θ i ∘ proj (P := Ω₁) (f := T₁) i := rfl

end FunctorialMap

variable {ι : Type*} [Preorder ι]
  {Ω₁ Ω₂ : ι → Type*} [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
  {T₁ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₁ j → Ω₁ i} {T₂ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₂ j → Ω₂ i}

@[fun_prop]
lemma measurable_inverseLimitMap (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x))
    (hθ_m : ∀ i : ι, Measurable (θ i)) :
    Measurable (inverseLimitMap (T₁ := T₁) (T₂ := T₂) θ hθ) :=
  measurable_lift _ _ fun i ↦ (hθ_m i).comp (measurable_proj i)

/-- Functorial measure preservation of `inverseLimitMap` for convergent inverse systems of finite
measure spaces. -/
theorem measurePreserving_inverseLimitMap [IsDirectedOrder ι] [Nonempty ι]
    (T₁ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₁ j → Ω₁ i) (T₂ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₂ j → Ω₂ i)
    (μ₁ : ∀ i, Measure (Ω₁ i)) (μ₂ : ∀ i, Measure (Ω₂ i))
    [IsInverseMeasureFamily T₁ μ₁] [IsInverseMeasureFamily T₂ μ₂]
    [∀ i, IsFiniteMeasure (μ₁ i)]
    (hσ₁ : IsSigmaAdditiveOnCylinder T₁ μ₁) (hσ₂ : IsSigmaAdditiveOnCylinder T₂ μ₂)
    (θ : ∀ i : ι, Ω₁ i → Ω₂ i)
    (hθ : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (θ j x) = θ i (T₁ hij x))
    (hθ_mp : ∀ i : ι, MeasurePreserving (θ i) (μ₁ i) (μ₂ i)) :
    MeasurePreserving (inverseLimitMap (T₁ := T₁) (T₂ := T₂) θ hθ)
      (inverseLimitMeasure T₁ μ₁ hσ₁) (inverseLimitMeasure T₂ μ₂ hσ₂) := by
  have hm := measurable_inverseLimitMap (T₁ := T₁) (T₂ := T₂) θ hθ fun i ↦ (hθ_mp i).measurable
  have hfinLim : IsFiniteMeasure (inverseLimitMeasure T₁ μ₁ hσ₁) :=
    isFiniteMeasure_inverseLimitMeasure T₁ μ₁ hσ₁
  refine ⟨hm, inverseLimitMeasure_unique T₂ μ₂ hσ₂
    ((inverseLimitMeasure T₁ μ₁ hσ₁).map (inverseLimitMap (T₁ := T₁) (T₂ := T₂) θ hθ))
    fun i ↦ ⟨measurable_proj i, ?_⟩⟩
  rw [Measure.map_map (measurable_proj i) hm, proj_comp_inverseLimitMap,
    ← Measure.map_map (hθ_mp i).measurable (measurable_proj i),
    (measurePreserving_proj T₁ μ₁ hσ₁ i).map_eq, (hθ_mp i).map_eq]

/-- Inverse equivalences commute with inverse-system bonding maps when forward equivalences do. -/
lemma inverseLimitMap_symm_comm (e : ∀ i : ι, Ω₁ i ≃ᵐ Ω₂ i)
    (he : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (e j x) = e i (T₁ hij x))
    ⦃i j : ι⦄ (hij : i ≤ j) (y : Ω₂ j) :
    T₁ hij ((e j).symm y) = (e i).symm (T₂ hij y) := by
  apply (e i).injective
  simp only [MeasurableEquiv.apply_symm_apply]
  exact (he hij ((e j).symm y)).symm.trans (by simp)

/-- Canonical measurable equivalence between directed inverse limits induced by a compatible family
of levelwise measurable equivalences `e i : Ω₁ i ≃ᵐ Ω₂ i`. -/
def inverseLimitMeasurableEquiv (e : ∀ i : ι, Ω₁ i ≃ᵐ Ω₂ i)
    (he : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (e j x) = e i (T₁ hij x)) :
    DirectedInverseLimit Ω₁ T₁ ≃ᵐ DirectedInverseLimit Ω₂ T₂ where
  toEquiv :=
    { toFun := inverseLimitMap (T₁ := T₁) (T₂ := T₂) (fun i ↦ e i) he
      invFun := inverseLimitMap (T₁ := T₂) (T₂ := T₁) (fun i ↦ (e i).symm)
        (inverseLimitMap_symm_comm e he)
      left_inv x := by ext i; simp
      right_inv y := by ext i; simp }
  measurable_toFun := measurable_inverseLimitMap (T₁ := T₁) (T₂ := T₂) _ he fun i ↦
    (e i).measurable
  measurable_invFun := measurable_inverseLimitMap (T₁ := T₂) (T₂ := T₁) _
    (inverseLimitMap_symm_comm e he) fun i ↦ (e i).symm.measurable

@[simp, grind =]
lemma inverseLimitMeasurableEquiv_apply (e : ∀ i : ι, Ω₁ i ≃ᵐ Ω₂ i)
    (he : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (e j x) = e i (T₁ hij x))
    (x : DirectedInverseLimit Ω₁ T₁) (i : ι) :
    (inverseLimitMeasurableEquiv (T₁ := T₁) (T₂ := T₂) e he x).val i = e i (x.val i) := rfl

@[simp, grind =]
lemma inverseLimitMeasurableEquiv_symm_apply (e : ∀ i : ι, Ω₁ i ≃ᵐ Ω₂ i)
    (he : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (e j x) = e i (T₁ hij x))
    (y : DirectedInverseLimit Ω₂ T₂) (i : ι) :
    ((inverseLimitMeasurableEquiv (T₁ := T₁) (T₂ := T₂) e he).symm y).val i =
      (e i).symm (y.val i) := rfl

/-- When each level equivalence `e i : Ω₁ i ≃ᵐ Ω₂ i` is measure-preserving, the induced inverse
limit equivalence `inverseLimitMeasurableEquiv e he` is measure-preserving. -/
theorem measurePreserving_inverseLimitMeasurableEquiv [IsDirectedOrder ι] [Nonempty ι]
    (T₁ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₁ j → Ω₁ i) (T₂ : ∀ ⦃i j : ι⦄, i ≤ j → Ω₂ j → Ω₂ i)
    (μ₁ : ∀ i, Measure (Ω₁ i)) (μ₂ : ∀ i, Measure (Ω₂ i))
    [IsInverseMeasureFamily T₁ μ₁] [IsInverseMeasureFamily T₂ μ₂]
    [∀ i, IsFiniteMeasure (μ₁ i)]
    (hσ₁ : IsSigmaAdditiveOnCylinder T₁ μ₁) (hσ₂ : IsSigmaAdditiveOnCylinder T₂ μ₂)
    (e : ∀ i : ι, Ω₁ i ≃ᵐ Ω₂ i)
    (he : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : Ω₁ j), T₂ hij (e j x) = e i (T₁ hij x))
    (he_mp : ∀ i : ι, MeasurePreserving (e i) (μ₁ i) (μ₂ i)) :
    MeasurePreserving (inverseLimitMeasurableEquiv (T₁ := T₁) (T₂ := T₂) e he)
      (inverseLimitMeasure T₁ μ₁ hσ₁) (inverseLimitMeasure T₂ μ₂ hσ₂) :=
  measurePreserving_inverseLimitMap T₁ T₂ μ₁ μ₂ hσ₁ hσ₂ (fun i ↦ e i) he he_mp

end Functoriality

section L2Density

private lemma compMeasurePreserving_indicatorConstLp {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]
    {f : α → β} (hf : MeasurePreserving f μ ν) {A : Set β} (hA : MeasurableSet A)
    (hνA : ν A ≠ ∞) (c : E) :
    Lp.compMeasurePreserving f hf (indicatorConstLp 2 hA hνA c) =
      indicatorConstLp 2 (hf.measurable hA)
        (by rw [hf.measure_preimage hA.nullMeasurableSet]; exact hνA) c := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hνA c) hf,
    hf.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := ν) (s := A) (hs := hA) (hμs := hνA) (c := c)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := f ⁻¹' A) (hs := hf.measurable hA)
      (hμs := by rw [hf.measure_preimage hA.nullMeasurableSet]; exact hνA) (c := c)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, Function.comp_apply]
  by_cases hx : f x ∈ A <;> simp [hx]

private lemma compMeasurePreserving_congr_fun {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f g : α → β} (h : f = g) (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν)
    (x : Lp E p ν) :
    Lp.compMeasurePreserving f hf x = Lp.compMeasurePreserving g hg x := by
  subst h
  rfl

/-- The closed linear span of the Koopman ranges of all coordinate projections $\pi_i$ equals the
entire space $L^2(\varprojlim \mu_i; \mathbb{k})$. -/
theorem iSup_range_compMeasurePreservingₗᵢ_topologicalClosure_eq_top
    (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))
    [IsInverseMeasureFamily T μ] [∀ i, IsFiniteMeasure (μ i)]
    (hσ : IsSigmaAdditiveOnCylinder T μ) :
    (⨆ i : ι, LinearMap.range
        (Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) i)
          (measurePreserving_proj T μ hσ i) :
          Lp 𝕜 2 (μ i) →ₗᵢ[𝕜] Lp 𝕜 2 (inverseLimitMeasure T μ hσ)).toLinearMap).topologicalClosure =
      ⊤ := by
  let μlim := inverseLimitMeasure T μ hσ
  have hfinLim : IsFiniteMeasure μlim := isFiniteMeasure_inverseLimitMeasure T μ hσ
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hpi : ∀ i : ι, ∀ A : Set (Ω i), MeasurableSet A →
      ∫ x in proj (P := Ω) (f := T) i ⁻¹' A, f x ∂μlim = 0 := by
    intro i A hA
    let mp := measurePreserving_proj T μ hσ i
    let g : Lp 𝕜 2 (μ i) := indicatorConstLp 2 hA (measure_ne_top (μ i) A) (1 : 𝕜)
    have hmem :
        Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) i) mp g ∈
          ⨆ j : ι, LinearMap.range
            (Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) j)
              (measurePreserving_proj T μ hσ j) :
              Lp 𝕜 2 (μ j) →ₗᵢ[𝕜] Lp 𝕜 2 μlim).toLinearMap :=
      Submodule.mem_iSup_of_mem i ⟨g, rfl⟩
    have horth :
        inner 𝕜 (Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) i) mp g) f = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ hmem
    rw [Lp.compMeasurePreservingₗᵢ_apply, compMeasurePreserving_indicatorConstLp mp hA
      (measure_ne_top (μ i) A) (1 : 𝕜)] at horth
    rwa [L2.inner_indicatorConstLp_one (measurable_proj i hA) _ f] at horth
  have huniv : ∫ x, f x ∂μlim = 0 := by
    let i₀ := Classical.arbitrary ι
    simpa [preimage_univ] using hpi i₀ Set.univ MeasurableSet.univ
  have hf_int : Integrable (f : DirectedInverseLimit Ω T → 𝕜) μlim :=
    (Lp.memLp f).integrable one_le_two
  have hzero : ∀ u : Set (DirectedInverseLimit Ω T), MeasurableSet u → ∫ x in u, f x ∂μlim = 0 := by
    refine TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl
      (generateFrom_cylinderAlgebra_eq Ω T).symm
      (isPiSystem_cylinderAlgebra Ω T fun _ _ h ↦
        IsInverseMeasureFamily.measurable (T := T) (μ := μ) h)
      hf_int huniv fun s hs ↦ ?_
    rcases (mem_cylinderAlgebra_iff Ω T).mp hs with ⟨i, A, hA, rfl⟩
    exact hpi i A hA
  refine Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero f ENNReal.ofNat_ne_top
    (fun _ _ _ ↦ hf_int.integrableOn) fun _ hu _ ↦ hzero _ hu).trans
    (Lp.coeFn_zero 𝕜 2 μlim).symm)

/-- Density of cylinder $L^2$ functions: the union of the Koopman ranges of all coordinate
projections $\pi_i$ is dense in $L^2(\varprojlim \mu_i; \mathbb{k})$. -/
theorem dense_iUnion_range_compMeasurePreserving_proj
    (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (T : ∀ ⦃i j : ι⦄, i ≤ j → Ω j → Ω i) (μ : ∀ i, Measure (Ω i))
    [IsInverseMeasureFamily T μ] [∀ i, IsFiniteMeasure (μ i)]
    (hσ : IsSigmaAdditiveOnCylinder T μ) :
    Dense (⋃ i : ι, Set.range
      (Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) i)
        (measurePreserving_proj T μ hσ i) :
        Lp 𝕜 2 (μ i) → Lp 𝕜 2 (inverseLimitMeasure T μ hσ))) := by
  let μlim := inverseLimitMeasure T μ hσ
  let R : ι → Submodule 𝕜 (Lp 𝕜 2 μlim) := fun i ↦ LinearMap.range
    (Lp.compMeasurePreservingₗᵢ 𝕜 (proj (P := Ω) (f := T) i)
      (measurePreserving_proj T μ hσ i) :
      Lp 𝕜 2 (μ i) →ₗᵢ[𝕜] Lp 𝕜 2 μlim).toLinearMap
  have hmono : ∀ ⦃i j : ι⦄, i ≤ j → R i ≤ R j := by
    intro i j hij x hx
    rcases LinearMap.mem_range.mp hx with ⟨g, rfl⟩
    refine LinearMap.mem_range.mpr ⟨Lp.compMeasurePreservingₗᵢ 𝕜 (T hij)
      (IsInverseMeasureFamily.measurePreserving hij) g, ?_⟩
    simp only [LinearIsometry.coe_toLinearMap, Lp.compMeasurePreservingₗᵢ_apply]
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (compMeasurePreserving_congr_fun (proj_eq_bond_comp_proj Ω T hij) _ _ g).symm
  have hcarrier : ((⨆ i : ι, R i : Submodule 𝕜 (Lp 𝕜 2 μlim)) : Set (Lp 𝕜 2 μlim)) =
      ⋃ i : ι, (R i : Set (Lp 𝕜 2 μlim)) := by
    refine le_antisymm ?_ (iUnion_subset fun i _ hx ↦ Submodule.mem_iSup_of_mem i hx)
    let U : Submodule 𝕜 (Lp 𝕜 2 μlim) :=
      { carrier := ⋃ i : ι, (R i : Set (Lp 𝕜 2 μlim))
        zero_mem' := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (R _).zero_mem⟩
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_iUnion, SetLike.mem_coe] at ha hb ⊢
          rcases ha with ⟨i, hi⟩
          rcases hb with ⟨j, hj⟩
          obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
          exact ⟨k, (R k).add_mem (hmono hik hi) (hmono hjk hj)⟩
        smul_mem' := by
          intro c a ha
          simp only [Set.mem_iUnion, SetLike.mem_coe] at ha ⊢
          rcases ha with ⟨i, hi⟩
          exact ⟨i, (R i).smul_mem c hi⟩ }
    exact iSup_le fun i ↦ show R i ≤ U from fun _ hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩
  have hd : Dense ((⨆ i : ι, R i : Submodule 𝕜 (Lp 𝕜 2 μlim)) : Set (Lp 𝕜 2 μlim)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      iSup_range_compMeasurePreservingₗᵢ_topologicalClosure_eq_top 𝕜 T μ hσ]
    rfl
  rw [hcarrier] at hd
  refine hd.mono fun u hu ↦ ?_
  rcases Set.mem_iUnion.mp hu with ⟨i, x, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, x, rfl⟩

end L2Density

section Witnesses

/-- Positive witness: the constant $\mathbb{N}$-indexed inverse system on `Bool` with uniform
probability measure is convergent and measure-preservingly isomorphic to `Measure.uniformOfFinset
Finset.univ`. -/
theorem exists_convergent_const_bool :
    let μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
    let T : ∀ ⦃m n : ℕ⦄, m ≤ n → Bool → Bool := fun _ _ _ ↦ id
    ∃ (hfam : IsInverseMeasureFamily T μ) (hσ : IsSigmaAdditiveOnCylinder T μ),
      (∀ n : ℕ, IsProbabilityMeasure (μ n)) ∧
      MeasurePreserving (measurableEquivConst ℕ Bool)
        (@inverseLimitMeasure ℕ _ (fun _ ↦ Bool) _ T μ _ _ hfam hσ)
        (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let μ : ℕ → Measure Bool := fun _ ↦ μ₀
  let T : ∀ ⦃m n : ℕ⦄, m ≤ n → Bool → Bool := fun _ _ _ ↦ id
  have hprob : ∀ n : ℕ, IsProbabilityMeasure (μ n) := fun _ ↦ ⟨by
    simp only [μ, μ₀, Measure.uniformOfFinset_apply, mem_univ, Finset.filter_true,
      Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.div_self two_ne_zero (by norm_num)⟩
  have hfam : IsInverseMeasureFamily T μ :=
    { map_self := fun _ _ ↦ rfl
      map_comp := fun _ _ _ _ _ _ ↦ rfl
      measurePreserving := fun _ _ _ ↦ MeasurePreserving.id _ }
  have hσ : IsSigmaAdditiveOnCylinder T μ :=
    isSigmaAdditiveOnCylinder_of_upperBound T μ (fun _ ↦ id) (fun _ _ _ _ ↦ rfl)
      (fun _ ↦ Function.surjective_id) (fun _ ↦ MeasurePreserving.id _)
  refine ⟨hfam, hσ, hprob, ⟨(measurableEquivConst ℕ Bool).measurable, ?_⟩⟩
  change (@inverseLimitMeasure ℕ _ (fun _ ↦ Bool) _ T μ _ _ hfam hσ).map
      (proj (P := fun _ : ℕ ↦ Bool) (f := T) (Classical.arbitrary ℕ)) = μ₀
  exact (@measurePreserving_proj ℕ _ (fun _ ↦ Bool) _ T μ _ _ hfam hσ
    (Classical.arbitrary ℕ)).map_eq

/-- Sharpness witness for simple maximality (Henkin--Waterhouse): an inverse system of nonempty
types over `Finset ℝ` with all bonding maps surjective can still have empty inverse limit. -/
theorem exists_surjective_bonds_isEmpty_directedInverseLimit :
    ∃ (Ω : Finset ℝ → Type) (T : ∀ ⦃I J : Finset ℝ⦄, I ≤ J → Ω J → Ω I),
      (∀ I : Finset ℝ, Nonempty (Ω I)) ∧
      (∀ ⦃I J : Finset ℝ⦄ (h : I ≤ J), Function.Surjective (T h)) ∧
      IsEmpty (DirectedInverseLimit Ω T) ∧
      ¬ IsSimplyMaximal Ω T := by
  let Ω : Finset ℝ → Type := fun I ↦ {f : I → ℕ // Function.Injective f}
  let T : ∀ ⦃I J : Finset ℝ⦄, I ≤ J → Ω J → Ω I :=
    fun _ J h f ↦ ⟨fun x ↦ f.val ⟨x.val, h x.property⟩, fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : J → ℝ) (f.property hab))⟩
  have hne : ∀ I : Finset ℝ, Nonempty (Ω I) := fun I ↦ by
    classical
    let e := (Finset.equivFin I).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
    exact ⟨⟨e, e.injective⟩⟩
  have hsurj : ∀ ⦃I J : Finset ℝ⦄ (h : I ≤ J), Function.Surjective (T h) := by
    intro I J h f
    classical
    let M := 1 + (Finset.univ.image f.val).sup id
    let enc : J → ℕ := fun x ↦ if hx : x.val ∈ I then f.val ⟨x.val, hx⟩
      else M + (Finset.equivFin (J \ I)) ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
    have henc_inj : Function.Injective enc := by
      intro a b hab
      by_cases ha : a.val ∈ I <;> by_cases hb : b.val ∈ I
      · simp only [enc, ha, hb, ↓reduceDIte] at hab
        exact Subtype.ext (congrArg (Subtype.val : I → ℝ) (f.property hab))
      · exfalso
        have hlt : f.val ⟨a.val, ha⟩ < M :=
          Nat.lt_one_add_iff.mpr (Finset.le_sup (f := id) (Finset.mem_image_of_mem f.val
            (Finset.mem_univ _)))
        have hge : M ≤ M + (Finset.equivFin (J \ I))
            ⟨b.val, Finset.mem_sdiff.mpr ⟨b.property, hb⟩⟩ := Nat.le_add_right _ _
        simp only [enc, ha, hb, ↓reduceDIte] at hab
        omega
      · exfalso
        have hlt : f.val ⟨b.val, hb⟩ < M :=
          Nat.lt_one_add_iff.mpr (Finset.le_sup (f := id) (Finset.mem_image_of_mem f.val
            (Finset.mem_univ _)))
        have hge : M ≤ M + (Finset.equivFin (J \ I))
            ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩ := Nat.le_add_right _ _
        simp only [enc, ha, hb, ↓reduceDIte] at hab
        omega
      · simp only [enc, ha, hb, ↓reduceDIte] at hab
        have hidx := (Finset.equivFin (J \ I)).injective (Fin.ext (Nat.add_left_cancel hab))
        exact Subtype.ext (congrArg (Subtype.val : ↥(J \ I) → ℝ) hidx)
    refine ⟨⟨enc, henc_inj⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    simp [T, enc, x.property]
  have hempty : IsEmpty (DirectedInverseLimit Ω T) := by
    refine ⟨fun x ↦ ?_⟩
    let g : ℝ → ℕ := fun r ↦ (x.val {r}).val ⟨r, Finset.mem_singleton_self r⟩
    have hg : Function.Injective g := by
      intro r₁ r₂ hr
      have hsub₁ : ({r₁} : Finset ℝ) ≤ {r₁, r₂} := Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self r₁ {r₂})
      have hsub₂ : ({r₂} : Finset ℝ) ≤ {r₁, r₂} := Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
      have hb₁ := congrArg (fun f : Ω {r₁} ↦ f.val ⟨r₁, Finset.mem_singleton_self r₁⟩)
        (x.bond hsub₁)
      have hb₂ := congrArg (fun f : Ω {r₂} ↦ f.val ⟨r₂, Finset.mem_singleton_self r₂⟩)
        (x.bond hsub₂)
      have heq : (x.val {r₁, r₂}).val ⟨r₁, Finset.mem_insert_self r₁ {r₂}⟩ =
          (x.val {r₁, r₂}).val ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)⟩ := by
        calc
          (x.val {r₁, r₂}).val ⟨r₁, Finset.mem_insert_self r₁ {r₂}⟩
              = (T hsub₁ (x.val {r₁, r₂})).val ⟨r₁, Finset.mem_singleton_self r₁⟩ := rfl
          _ = g r₁ := hb₁
          _ = g r₂ := hr
          _ = (T hsub₂ (x.val {r₁, r₂})).val ⟨r₂, Finset.mem_singleton_self r₂⟩ := hb₂.symm
          _ = (x.val {r₁, r₂}).val ⟨r₂, Finset.mem_insert_of_mem
              (Finset.mem_singleton_self r₂)⟩ := rfl
      exact congrArg (Subtype.val : ↥({r₁, r₂} : Finset ℝ) → ℝ) ((x.val {r₁, r₂}).property heq)
    have hcount : Countable ℝ := hg.countable
    exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) hcount
  exact ⟨Ω, T, hne, hsurj, hempty, fun h ↦ hempty.false h.nonempty.some⟩

/-- Negative witness: a simply maximal inverse system of probability spaces over $\mathbb{N}$
whose cylinder content fails to be $\sigma$-additive (`¬ IsSigmaAdditiveOnCylinder T μ`). -/
theorem exists_isSimplyMaximal_not_isSigmaAdditiveOnCylinder :
    ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (T : ∀ ⦃m n : ℕ⦄, m ≤ n → Ω n → Ω m)
      (μ : ∀ n, @Measure (Ω n) (mΩ n)),
      (∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (μ n)) ∧
      @IsInverseMeasureFamily ℕ _ Ω mΩ T μ ∧
      IsSimplyMaximal Ω T ∧
      ¬ @IsSigmaAdditiveOnCylinder ℕ _ Ω mΩ T μ := by
  let mY : MeasurableSpace (ℝ × ℕ) := MeasurableSpace.countableCocountable (ℝ × ℕ)
  have hUnc : Uncountable (ℝ × ℕ) :=
    Function.Injective.uncountable (f := fun x : ℝ ↦ (x, (0 : ℕ))) fun _ _ h ↦ (Prod.mk.inj h).1
  let ρ : @Measure (ℝ × ℕ) mY := @cocountableMeasure (ℝ × ℕ) hUnc
  let E : ℕ → Set (ℝ × ℕ) := fun k ↦ {p : ℝ × ℕ | k ≤ p.2}
  have hE_unc : ∀ k, ¬ (E k).Countable := fun k hc ↦ by
    have hinj : Function.Injective
        (fun x : ℝ ↦ (⟨(x, k), show k ≤ (x, k).2 from le_rfl⟩ : E k)) :=
      fun _ _ hab ↦ congrArg (fun z : E k ↦ z.val.1) hab
    have hcount : Countable (E k) := countable_coe_iff.mpr hc
    exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) hinj.countable
  have hE_thick : ∀ k, @IsThickSubset (ℝ × ℕ) mY ρ (E k) := fun k C hC hCE ↦ by
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hC with hCc | hCcc
    · exact @cocountableMeasure_apply_of_countable (ℝ × ℕ) hUnc C hCc
    · exact (hE_unc k (hCcc.mono (subset_compl_comm.mp hCE))).elim
  let mE : ∀ n, MeasurableSpace (E n) := fun n ↦ @Subtype.instMeasurableSpace (ℝ × ℕ) (· ∈ E n) mY
  let μE : ∀ n, @Measure (E n) (mE n) := fun n ↦ @IsThickSubset.inducedMeasure _ mY ρ (E n)
    (hE_thick n)
  let Ω : ℕ → Type := fun n ↦ ∀ k : Fin (n + 1), E k.val
  let Δ : ∀ n, E n → Ω n := fun n y k ↦ ⟨y.val, (Nat.le_of_lt_succ k.isLt).trans y.property⟩
  let mΩ : ∀ n, MeasurableSpace (Ω n) := fun n ↦ MeasurableSpace.map (Δ n) (mE n)
  let T : ∀ ⦃m n : ℕ⦄, m ≤ n → Ω n → Ω m :=
    fun _ _ h x k ↦ x (Fin.castLE (Nat.succ_le_succ h) k)
  let μ : ∀ n, @Measure (Ω n) (mΩ n) := fun n ↦ @Measure.map _ _ (mE n) (mΩ n) (Δ n) (μE n)
  have hΔ_meas : ∀ n, @Measurable _ _ (mE n) (mΩ n) (Δ n) := fun _ _ hS ↦ hS
  have hμ_prob : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (μ n) := fun n ↦ ⟨by
    rw [@Measure.map_apply (E n) (Ω n) (mE n) (mΩ n) (μE n) (Δ n) (hΔ_meas n) Set.univ
        (@MeasurableSet.univ (Ω n) (mΩ n)),
      preimage_univ, ← preimage_univ (f := (Subtype.val : E n → ℝ × ℕ)),
      @IsThickSubset.inducedMeasure_preimage _ mY ρ (E n) (hE_thick n) Set.univ
        (@MeasurableSet.univ (ℝ × ℕ) mY),
      @cocountableMeasure_apply_of_compl_countable (ℝ × ℕ) hUnc _ (by simp [countable_empty])]⟩
  have hT_mp : ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
      @MeasurePreserving _ _ (mΩ n) (mΩ m) (T h) (μ n) (μ m) := by
    intro m n h
    let incl : E n → E m := inclusion fun p hp ↦ h.trans hp
    have hincl_meas : @Measurable _ _ (mE n) (mE m) incl :=
      @measurable_inclusion (ℝ × ℕ) mY (E n) (E m) fun p hp ↦ h.trans hp
    have hcomm : T h ∘ Δ n = Δ m ∘ incl := rfl
    have hm : @Measurable _ _ (mΩ n) (mΩ m) (T h) := by
      intro S hS
      change MeasurableSet[mE n] (Δ n ⁻¹' (T h ⁻¹' S))
      rw [← preimage_comp, hcomm, preimage_comp]
      exact hincl_meas hS
    refine ⟨hm, ?_⟩
    rw [@Measure.map_map (E n) (Ω n) (Ω m) (mE n) (mΩ n) (mΩ m) (μE n) (T h) (Δ n) hm
        (hΔ_meas n),
      hcomm,
      ← @Measure.map_map (E n) (E m) (Ω m) (mE n) (mE m) (mΩ m) (μE n) (Δ m) incl (hΔ_meas m)
        hincl_meas]
    congr 1
    refine @Measure.ext (E m) (mE m) _ _ fun B hB ↦ ?_
    rcases hB with ⟨C, hC, rfl⟩
    rw [@Measure.map_apply (E n) (E m) (mE n) (mE m) (μE n) incl hincl_meas _
        (by refine ⟨C, hC, rfl⟩ : MeasurableSet[mE m] _)]
    have hpre : incl ⁻¹' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' C := rfl
    rw [hpre, @IsThickSubset.inducedMeasure_preimage _ mY ρ (E n) (hE_thick n) C hC,
      @IsThickSubset.inducedMeasure_preimage _ mY ρ (E m) (hE_thick m) C hC]
  have hfam : @IsInverseMeasureFamily ℕ _ Ω mΩ T μ :=
    { map_self := fun _ _ ↦ rfl
      map_comp := fun _ _ _ _ _ _ ↦ rfl
      measurePreserving := hT_mp }
  have hmax : IsSimplyMaximal Ω T := by
    have hbase : DirectedInverseLimit Ω T :=
      ⟨fun _ k ↦ ⟨(0, k.val), show (k.val : ℕ) ≤ (0, k.val).2 from le_rfl⟩, fun _ _ _ ↦ rfl⟩
    refine ⟨⟨hbase⟩, fun n x₀ ↦ ?_⟩
    let x : DirectedInverseLimit Ω T :=
      ⟨fun m k ↦ if hk : k.val ≤ n then x₀ ⟨k.val, Nat.lt_succ_of_le hk⟩
        else ⟨(0, k.val), show (k.val : ℕ) ≤ (0, k.val).2 from le_rfl⟩,
        fun {m₁ m₂} _ ↦ funext fun k ↦ rfl⟩
    refine ⟨x, funext fun k ↦ ?_⟩
    rw [proj_apply]
    change (if hk : k.val ≤ n then x₀ ⟨k.val, Nat.lt_succ_of_le hk⟩
      else ⟨(0, k.val), show (k.val : ℕ) ≤ (0, k.val).2 from le_rfl⟩) = x₀ k
    split_ifs with hk
    · rfl
    · exact absurd (Nat.le_of_lt_succ k.isLt) hk
  have hnot : ¬ @IsSigmaAdditiveOnCylinder ℕ _ Ω mΩ T μ := by
    intro hσ
    let D : ℕ → Set (DirectedInverseLimit Ω T) := fun n ↦
      proj (P := Ω) (f := T) n ⁻¹' (Set.range (Δ n))
    have hR_meas : ∀ n, MeasurableSet[mΩ n] (Set.range (Δ n)) := fun n ↦ by
      change MeasurableSet[mE n] (Δ n ⁻¹' Set.range (Δ n))
      rw [preimage_range]; exact @MeasurableSet.univ (E n) (mE n)
    have hD_anti : ∀ n, D (n + 1) ⊆ D n := fun n x hx ↦ by
      rcases hx with ⟨y, hy⟩; rw [proj_apply] at hy
      refine ⟨inclusion (show E (n + 1) ⊆ E n from fun _ hp ↦ (Nat.le_succ n).trans hp) y, ?_⟩
      rw [proj_apply, ← x.bond (Nat.le_succ n), ← hy]
    have hD_empty : (⋂ n, D n) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      let k := ((x.val 0 ⟨0, Nat.zero_lt_succ 0⟩).val).2
      refine ⟨k + 1, fun hk ↦ ?_⟩; rcases hk with ⟨y, hy⟩; rw [proj_apply] at hy
      have h0 : (x.val (k + 1) ⟨0, Nat.zero_lt_succ (k + 1)⟩).val =
          (x.val 0 ⟨0, Nat.zero_lt_succ 0⟩).val :=
        congrArg (fun w : Ω 0 ↦ (w ⟨0, Nat.zero_lt_succ 0⟩).val) (x.bond (Nat.zero_le (k + 1)))
      have hy0 : y.val = (x.val 0 ⟨0, Nat.zero_lt_succ 0⟩).val :=
        (congrArg (fun w : Ω (k + 1) ↦ (w ⟨0, Nat.zero_lt_succ (k + 1)⟩).val) hy).trans h0
      have hk_ge : k + 1 ≤ ((x.val 0 ⟨0, Nat.zero_lt_succ 0⟩).val).2 := hy0 ▸ y.property
      exact Nat.not_succ_le_self k hk_ge
    let C : ℕ → Set (DirectedInverseLimit Ω T) := fun n ↦
      match n with
      | 0 => (D 0)ᶜ
      | n + 1 => D n \ D (n + 1)
    have hC_cyl : ∀ n, C n ∈ @cylinderAlgebra ℕ _ Ω T mΩ := fun n ↦ by
      cases n with
      | zero =>
        rw [show C 0 = proj (P := Ω) (f := T) 0 ⁻¹' (Set.range (Δ 0))ᶜ from rfl]
        exact @preimage_proj_mem_cylinderAlgebra ℕ _ Ω T mΩ 0 _ (hR_meas 0).compl
      | succ n =>
        have heq : C (n + 1) = proj (P := Ω) (f := T) (n + 1) ⁻¹'
            (T (Nat.le_succ n) ⁻¹' Set.range (Δ n) \ Set.range (Δ (n + 1))) := by
          ext x; simp [C, D, ← x.bond (Nat.le_succ n)]
        rw [heq]
        exact @preimage_proj_mem_cylinderAlgebra ℕ _ Ω T mΩ (n + 1) _
          (((hT_mp (Nat.le_succ n)).measurable (hR_meas n)).diff (hR_meas (n + 1)))
    have hD_mono : ∀ {i j}, i ≤ j → D j ⊆ D i := fun {i j} hij ↦ by
      induction hij with
      | refl => exact Subset.rfl
      | step _ ih => exact (hD_anti _).trans ih
    have hC_disj_lt : ∀ {a b : ℕ}, a < b → Disjoint (C a) (C b) := by
      intro a b hlt; rw [Set.disjoint_left]; intro x hxa hxb
      rcases b with _ | b
      · exact (Nat.not_lt_zero a hlt).elim
      · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
        cases a with
        | zero => exact hxa (hD_mono hle hxb.1)
        | succ a => exact hxa.2 (hD_mono hle hxb.1)
    have hC_disj : Pairwise (Disjoint on C) := by
      intro a b hab; rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hC_disj_lt hlt
      · exact (hab rfl).elim
      · exact (hC_disj_lt hgt).symm
    have hC_univ : (⋃ n, C n) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]; by_contra hnone
      have hxD : ∀ n, x ∈ D n := fun n ↦ by
        induction n with
        | zero => by_contra hx0; exact hnone ⟨0, hx0⟩
        | succ n ih => by_contra hx1; exact hnone ⟨n + 1, ih, hx1⟩
      have hx_inter : x ∈ ⋂ n, D n := mem_iInter.mpr hxD
      rw [hD_empty] at hx_inter; exact hx_inter
    have hU_cyl : (⋃ n, C n) ∈ @cylinderAlgebra ℕ _ Ω T mΩ := by
      rw [hC_univ, ← preimage_univ (f := proj (P := Ω) (f := T) 0)]
      exact @preimage_proj_mem_cylinderAlgebra ℕ _ Ω T mΩ 0 Set.univ
        (@MeasurableSet.univ (Ω 0) (mΩ 0))
    have hμ_range : ∀ n, (μ n) (Set.range (Δ n)) = 1 := fun n ↦ by
      rw [@Measure.map_apply (E n) (Ω n) (mE n) (mΩ n) (μE n) (Δ n) (hΔ_meas n)
          (Set.range (Δ n)) (hR_meas n), preimage_range]
      exact (@IsThickSubset.isEmbeddedMeasureSubspace_inducedMeasure _ mY ρ (E n)
        (hE_thick n)).measure_univ.trans
        (@cocountableMeasure_apply_of_compl_countable (ℝ × ℕ) hUnc _ (by simp [countable_empty]))
    have hC_zero : ∀ n, @cylinderFun ℕ _ Ω T mΩ μ (C n) = 0 := fun n ↦ by
      cases n with
      | zero =>
        rw [show C 0 = proj (P := Ω) (f := T) 0 ⁻¹' (Set.range (Δ 0))ᶜ from rfl,
          @cylinderFun_preimage ℕ _ Ω T mΩ μ _ hfam hmax 0 _ (hR_meas 0).compl]
        have hcomp0 := @measure_compl _ (mΩ 0) (μ 0) (Set.range (Δ 0)) (hR_meas 0)
          (ne_of_eq_of_ne (hμ_range 0) ENNReal.one_ne_top)
        rw [hμ_range 0, (hμ_prob 0).measure_univ, tsub_self] at hcomp0; exact hcomp0
      | succ n =>
        let A := T (Nat.le_succ n) ⁻¹' Set.range (Δ n) \ Set.range (Δ (n + 1))
        have heq : C (n + 1) = proj (P := Ω) (f := T) (n + 1) ⁻¹' A := by
          ext x; simp [C, D, A, ← x.bond (Nat.le_succ n)]
        have hAm : MeasurableSet[mΩ (n + 1)] A :=
          ((hT_mp (Nat.le_succ n)).measurable (hR_meas n)).diff (hR_meas (n + 1))
        rw [heq, @cylinderFun_preimage ℕ _ Ω T mΩ μ _ hfam hmax (n + 1) A hAm]
        have h1 := @measure_compl _ (mΩ (n + 1)) (μ (n + 1)) (Set.range (Δ (n + 1)))
          (hR_meas (n + 1)) (ne_of_eq_of_ne (hμ_range (n + 1)) ENNReal.one_ne_top)
        rw [hμ_range (n + 1), (hμ_prob (n + 1)).measure_univ, tsub_self] at h1
        have hsubA : A ⊆ (Set.range (Δ (n + 1)))ᶜ := fun _ hy ↦ hy.2
        exact nonpos_iff_eq_zero.mp (((μ (n + 1)).mono hsubA).trans h1.le)
    have hsum := hσ.2 C hC_cyl hU_cyl hC_disj
    rw [hC_univ, ← preimage_univ (f := proj (P := Ω) (f := T) 0),
      @cylinderFun_preimage ℕ _ Ω T mΩ μ _ hfam hmax 0 Set.univ
        (@MeasurableSet.univ (Ω 0) (mΩ 0)), (hμ_prob 0).measure_univ] at hsum
    simp only [hC_zero, tsum_zero] at hsum; exact one_ne_zero hsum
  exact ⟨Ω, mΩ, T, μ, hμ_prob, hfam, hmax, hnot⟩

end Witnesses

end MeasureTheory
