module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Pseudogroups and Failure of the Unique Extension Property

This module formalizes pseudogroups of local homeomorphisms, the global extension property, and
quasianalyticity following W. M. Goldman, *Geometric Structures on Manifolds* (AMS GSM 227, 2022),
Chapter 5, and S. Kobayashi, *Transformation Groups in Differential Geometry* (Springer, 1972):

- **Pseudogroups**: `Manifold.Pseudogroup X` packages a collection of `OpenPartialHomeomorph X X`
  closed under the identity, inversion, composition, open restriction, and local gluing (sheaf
  condition).
- **Global extension and quasianalyticity**: `Manifold.Pseudogroup.HasGlobalExtensionProperty`
  and `Manifold.Pseudogroup.IsQuasianalytic`.
- **Positive witness**: the locally constant translation pseudogroup
  `Manifold.translationPseudogroup` satisfies both the global extension property and
  quasianalyticity (`Manifold.translationPseudogroup_hasGlobalExtension_and_isQuasianalytic`).
- **Negative theorems**: the `C^r` local diffeomorphism (`n ≥ 1`), local biholomorphism (`n ≥ 1`),
  volume-preserving (`n ≥ 2`), and symplectic (`2m ≥ 2`) pseudogroups all fail the global extension
  property (`Manifold.pseudogroups_not_hasGlobalExtensionProperty`), and smooth local
  diffeomorphisms (`n ≥ 1`) also fail quasianalyticity
  (`Manifold.not_isQuasianalytic_diffPseudogroup`).

## Main declarations

- `Manifold.Pseudogroup`, `Manifold.Pseudogroup.HasGlobalExtensionProperty`,
  `Manifold.Pseudogroup.IsQuasianalytic`
- `Manifold.translationPseudogroup`, `Manifold.diffPseudogroup`,
  `Manifold.biholomorphicPseudogroup`, `Manifold.volumePreservingPseudogroup`,
  `Manifold.symplecticPseudogroup`
- `Manifold.translationPseudogroup_hasGlobalExtension_and_isQuasianalytic`,
  `Manifold.pseudogroups_not_hasGlobalExtensionProperty`,
  `Manifold.not_isQuasianalytic_diffPseudogroup`

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace Manifold

/-! ### Pseudogroups and failure of the unique extension property -/

section Pseudogroups

/-- A pseudogroup of local homeomorphisms on a topological space `X` (Goldman, Kobayashi):
a collection of `OpenPartialHomeomorph X X` closed under the identity, inversion, composition,
restriction to open subsets, and local gluing (the sheaf property). -/
structure Pseudogroup (X : Type*) [TopologicalSpace X] where
  /-- The underlying set of local transformations belonging to the pseudogroup. -/
  elems : Set (OpenPartialHomeomorph X X)
  /-- The global identity belongs to the pseudogroup. -/
  refl_mem : OpenPartialHomeomorph.refl X ∈ elems
  /-- The pseudogroup is closed under inversion. -/
  symm_mem : ∀ {g}, g ∈ elems → g.symm ∈ elems
  /-- The pseudogroup is closed under composition. -/
  trans_mem : ∀ {g₁ g₂}, g₁ ∈ elems → g₂ ∈ elems → g₁.trans g₂ ∈ elems
  /-- The pseudogroup is closed under restriction to open subsets. -/
  restr_mem : ∀ {g}, g ∈ elems → ∀ {U : Set X}, IsOpen U → g.restr U ∈ elems
  /-- Local gluing (sheaf condition): a local homeomorphism that agrees on a neighborhood of
  every point of its source with an element of the pseudogroup belongs to the pseudogroup. -/
  gluing_mem : ∀ g : OpenPartialHomeomorph X X,
    (∀ x ∈ g.source, ∃ h ∈ elems, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ U ⊆ h.source ∧
      EqOn g h U ∧ EqOn g.symm h.symm (g '' U)) → g ∈ elems

/-- A pseudogroup `P` has the **global extension property** if every element `g ∈ P` defined on a
nonempty connected open set extends to a global transformation `G ∈ P` (`G.source = univ`,
`G.target = univ`) agreeing with `g` on `g.source`. -/
def Pseudogroup.HasGlobalExtensionProperty {X : Type*} [TopologicalSpace X]
    (P : Pseudogroup X) : Prop :=
  ∀ g ∈ P.elems, g.source.Nonempty → IsConnected g.source →
    ∃ G ∈ P.elems, G.source = Set.univ ∧ G.target = Set.univ ∧ EqOn G g g.source

/-- Definitional unfolding of `Manifold.Pseudogroup.HasGlobalExtensionProperty`. -/
theorem Pseudogroup.hasGlobalExtensionProperty_def {X : Type*} [TopologicalSpace X]
    (P : Pseudogroup X) :
    P.HasGlobalExtensionProperty =
      (∀ g ∈ P.elems, g.source.Nonempty → IsConnected g.source →
        ∃ G ∈ P.elems, G.source = Set.univ ∧ G.target = Set.univ ∧ EqOn G g g.source) := rfl

/-- A pseudogroup `P` is **quasianalytic** (unique continuation property) if any two elements
`g₁, g₂ ∈ P` agreeing on a nonempty open subset `V` of a connected open domain
`U ⊆ g₁.source ∩ g₂.source` agree on all of `U`. -/
def Pseudogroup.IsQuasianalytic {X : Type*} [TopologicalSpace X] (P : Pseudogroup X) : Prop :=
  ∀ g₁ ∈ P.elems, ∀ g₂ ∈ P.elems, ∀ U V : Set X,
    IsOpen U → IsConnected U → U ⊆ g₁.source ∩ g₂.source →
    IsOpen V → V.Nonempty → V ⊆ U → EqOn g₁ g₂ V → EqOn g₁ g₂ U

/-- Definitional unfolding of `Manifold.Pseudogroup.IsQuasianalytic`. -/
theorem Pseudogroup.isQuasianalytic_def {X : Type*} [TopologicalSpace X] (P : Pseudogroup X) :
    P.IsQuasianalytic =
      (∀ g₁ ∈ P.elems, ∀ g₂ ∈ P.elems, ∀ U V : Set X,
        IsOpen U → IsConnected U → U ⊆ g₁.source ∩ g₂.source →
        IsOpen V → V.Nonempty → V ⊆ U → EqOn g₁ g₂ V → EqOn g₁ g₂ U) := rfl

/-- The pseudogroup of locally constant translations on a normed additive group `E`: local
homeomorphisms that agree near every point of their source with a translation `x ↦ x + v`. -/
def translationPseudogroup (E : Type*) [NormedAddCommGroup E] :
    Pseudogroup E where
  elems := {g | ∀ x ∈ g.source, ∃ v : E, ∃ U : Set E,
    IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ ∀ y ∈ U, g y = y + v}
  refl_mem := fun x _ ↦ ⟨0, Set.univ, isOpen_univ, mem_univ x, subset_univ _, fun y _ ↦ by simp⟩
  symm_mem := fun {g} hg y hy ↦ by
    obtain ⟨v, U, hU_open, hxU, hU_sub, hgv⟩ := hg (g.symm y) (g.map_target hy)
    refine ⟨-v, g '' U, g.isOpen_image_of_subset_source hU_open hU_sub,
      ⟨g.symm y, hxU, g.right_inv hy⟩, ?_, ?_⟩
    · rintro z ⟨w, hwU, rfl⟩; exact g.map_source (hU_sub hwU)
    · rintro z ⟨w, hwU, rfl⟩
      rw [g.left_inv (hU_sub hwU), hgv w hwU, add_neg_cancel_right]
  trans_mem := fun {g₁ g₂} h₁ h₂ x hx ↦ by
    obtain ⟨v₁, U₁, hU₁_open, hxU₁, hU₁_sub, hg₁⟩ := h₁ x hx.1
    obtain ⟨v₂, U₂, hU₂_open, hgxU₂, hU₂_sub, hg₂⟩ := h₂ (g₁ x) hx.2
    let U := U₁ ∩ g₁ ⁻¹' U₂ ∩ g₁.source ∩ g₁ ⁻¹' g₂.source
    refine ⟨v₁ + v₂, U, ?_, ⟨⟨⟨hxU₁, hgxU₂⟩, hx.1⟩, hx.2⟩,
      fun y hy ↦ ⟨hy.1.2, hy.2⟩, fun y hy ↦ ?_⟩
    · have hU12 : IsOpen (U₁ ∩ g₁ ⁻¹' U₂) := by
        have hcont := g₁.continuousOn.isOpen_inter_preimage g₁.open_source hU₂_open
        have : U₁ ∩ g₁ ⁻¹' U₂ = U₁ ∩ (g₁.source ∩ g₁ ⁻¹' U₂) := by
          ext z; exact ⟨fun hz ↦ ⟨hz.1, hU₁_sub hz.1, hz.2⟩, fun hz ↦ ⟨hz.1, hz.2.2⟩⟩
        rw [this]
        exact hU₁_open.inter hcont
      have hsrc : IsOpen (g₁.source ∩ g₁ ⁻¹' g₂.source) :=
        g₁.continuousOn.isOpen_inter_preimage g₁.open_source g₂.open_source
      simpa [U, inter_assoc] using hU12.inter hsrc
    · change g₂ (g₁ y) = y + (v₁ + v₂)
      rw [hg₂ (g₁ y) hy.1.1.2, hg₁ y hy.1.1.1, add_assoc]
  restr_mem := fun {g} hg U hU x hx ↦ by
    obtain ⟨v, V, hV_open, hxV, hV_sub, hgv⟩ := hg x hx.1
    exact ⟨v, V ∩ U, hV_open.inter hU, ⟨hxV, hU.interior_eq ▸ hx.2⟩,
      fun y hy ↦ ⟨hV_sub hy.1, hU.interior_eq.symm ▸ hy.2⟩, fun y hy ↦ hgv y hy.1⟩
  gluing_mem := fun g hglue x hx ↦ by
    obtain ⟨h, hh, U, hU_open, hxU, hU_sub, hU_h, hgh, _⟩ := hglue x hx
    obtain ⟨v, V, hV_open, hxV, hV_sub, hhv⟩ := hh x (hU_h hxU)
    exact ⟨v, U ∩ V, hU_open.inter hV_open, ⟨hxU, hxV⟩,
      fun y hy ↦ hU_sub hy.1, fun y hy ↦ (hgh hy.1).trans (hhv y hy.2)⟩

/-- Positive witness for `HasGlobalExtensionProperty` and `IsQuasianalytic`: the translation
pseudogroup on any normed additive group satisfies both global extension and quasianalyticity. -/
theorem translationPseudogroup_hasGlobalExtension_and_isQuasianalytic
    (E : Type*) [NormedAddCommGroup E] :
    (translationPseudogroup E).HasGlobalExtensionProperty ∧
    (translationPseudogroup E).IsQuasianalytic := by
  have hconst_on_conn : ∀ (g : OpenPartialHomeomorph E E),
      g ∈ (translationPseudogroup E).elems →
      ∀ U : Set E, IsOpen U → IsConnected U → U ⊆ g.source →
      ∃ v : E, ∀ y ∈ U, g y = y + v := by
    intro g hg U hU_open hU_conn hU_sub
    obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
    obtain ⟨v₀, _, _, _, _, _⟩ := hg x₀ (hU_sub hx₀)
    have hdiff :
        ∀ x ∈ U, ∃ v : E, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, g y - y = v := by
      intro x hx
      obtain ⟨v, W, hW_open, hxW, _, hgv⟩ := hg x (hU_sub hx)
      exact ⟨v, W ∩ U, hW_open.inter hU_open, ⟨hxW, hx⟩, inter_subset_right,
        fun y hy ↦ sub_eq_iff_eq_add'.mpr (hgv y hy.1)⟩
    let S := {y ∈ U | g y - y = g x₀ - x₀}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨hxU, hxeq⟩
      obtain ⟨v, V, hV_open, hxV, hVU, hgv⟩ := hdiff x hxU
      refine ⟨V, fun y hy ↦ ⟨hVU hy, ?_⟩, hV_open, hxV⟩
      rw [hgv y hy, ← hgv x hxV, hxeq]
    let T := {y ∈ U | g y - y ≠ g x₀ - x₀}
    have hT_open : IsOpen T := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨hxU, hxne⟩
      obtain ⟨v, V, hV_open, hxV, hVU, hgv⟩ := hdiff x hxU
      refine ⟨V, fun y hy ↦ ⟨hVU hy, ?_⟩, hV_open, hxV⟩
      rw [hgv y hy, ← hgv x hxV]
      exact hxne
    have hcov : U ⊆ S ∪ T := fun y hy ↦ by
      by_cases h : g y - y = g x₀ - x₀
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hT_empty : (U ∩ T).Nonempty → False := fun hne ↦ by
      obtain ⟨y, _, hyS, hyT⟩ := hU_conn.isPreconnected S T hS_open hT_open hcov
        ⟨x₀, hx₀, hx₀, rfl⟩ hne
      exact hyT.2 hyS.2
    refine ⟨g x₀ - x₀, fun y hy ↦ ?_⟩
    by_contra hne
    exact hT_empty ⟨y, hy, hy, fun h ↦ hne (sub_eq_iff_eq_add'.mp h)⟩
  constructor
  · intro g hg _ hconn
    obtain ⟨v, hv⟩ := hconst_on_conn g hg g.source g.open_source hconn subset_rfl
    let G : OpenPartialHomeomorph E E := (Homeomorph.addRight v).toOpenPartialHomeomorph
    refine ⟨G, fun x _ ↦ ⟨v, Set.univ, isOpen_univ, mem_univ x, subset_univ _, fun _ _ ↦ rfl⟩,
      rfl, rfl, fun x hx ↦ (hv x hx).symm⟩
  · intro g₁ hg₁ g₂ hg₂ U V hU_open hU_conn hU_sub _ ⟨x₀, hx₀V⟩ hVU heq
    obtain ⟨v₁, hv₁⟩ := hconst_on_conn g₁ hg₁ U hU_open hU_conn (hU_sub.trans inter_subset_left)
    obtain ⟨v₂, hv₂⟩ := hconst_on_conn g₂ hg₂ U hU_open hU_conn (hU_sub.trans inter_subset_right)
    have hv : v₁ = v₂ := by
      have h1 := hv₁ x₀ (hVU hx₀V)
      have h2 := hv₂ x₀ (hVU hx₀V)
      have h3 := heq hx₀V
      have : x₀ + v₁ = x₀ + v₂ := h1.symm.trans (h3.trans h2)
      exact add_left_cancel this
    intro x hx
    rw [hv₁ x hx, hv₂ x hx, hv]

private lemma gluing_target_eventuallyEq {X : Type*} [TopologicalSpace X]
    {P : OpenPartialHomeomorph X X → Prop} {g : OpenPartialHomeomorph X X}
    (hglue : ∀ x ∈ g.source, ∃ h, P h ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      U ⊆ g.source ∧ U ⊆ h.source ∧ EqOn g h U ∧ EqOn g.symm h.symm (g '' U))
    {y : X} (hy : y ∈ g.target) :
    ∃ h, P h ∧ y ∈ h.target ∧ g.symm =ᶠ[𝓝 y] h.symm := by
  obtain ⟨h, hh, U, hU_open, hxU, hU_sub, hU_h, hgh, hsymm⟩ :=
    hglue (g.symm y) (g.map_target hy)
  have hy_img : y ∈ g '' U := ⟨g.symm y, hxU, g.right_inv hy⟩
  have hopen_img : IsOpen (g '' U) := g.isOpen_image_of_subset_source hU_open hU_sub
  have hy_htgt : y ∈ h.target := by
    rw [← g.right_inv hy, hgh hxU]
    exact h.map_source (hU_h hxU)
  exact ⟨h, hh, hy_htgt, Filter.eventuallyEq_of_mem (hopen_img.mem_nhds hy_img) hsymm⟩

/-- The pseudogroup of `C^r` local diffeomorphisms of `ℝⁿ = Fin n → ℝ`. -/
def diffPseudogroup (n : ℕ) (r : WithTop ℕ∞) : Pseudogroup (Fin n → ℝ) where
  elems := {g | ContDiffOn ℝ r g g.source ∧ ContDiffOn ℝ r g.symm g.target}
  refl_mem := ⟨contDiffOn_id, contDiffOn_id⟩
  symm_mem := fun h ↦ ⟨h.2, h.1⟩
  trans_mem := fun {g₁ g₂} ⟨h₁f, h₁s⟩ ⟨h₂f, h₂s⟩ ↦ by
    refine ⟨?_, ?_⟩
    · exact h₂f.comp (h₁f.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
    · exact h₁s.comp (h₂s.mono (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
  restr_mem := fun {g} hg U hU ↦
    ⟨hg.1.mono inter_subset_left,
     hg.2.mono fun _ hy ↦ hy.1⟩
  gluing_mem := fun g hglue ↦ by
    constructor
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      exact ((hh.2.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).contDiffWithinAt

/-- The pseudogroup of local biholomorphisms of `ℂⁿ = Fin n → ℂ`. -/
def biholomorphicPseudogroup (n : ℕ) : Pseudogroup (Fin n → ℂ) where
  elems := {g | DifferentiableOn ℂ g g.source ∧ DifferentiableOn ℂ g.symm g.target}
  refl_mem := ⟨differentiableOn_id, differentiableOn_id⟩
  symm_mem := fun h ↦ ⟨h.2, h.1⟩
  trans_mem := fun {g₁ g₂} ⟨h₁f, h₁s⟩ ⟨h₂f, h₂s⟩ ↦ by
    refine ⟨?_, ?_⟩
    · exact h₂f.comp (h₁f.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
    · exact h₁s.comp (h₂s.mono (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
  restr_mem := fun {g} hg U _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.mono fun _ hy ↦ hy.1⟩
  gluing_mem := fun g hglue ↦ by
    constructor
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.differentiableAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).differentiableWithinAt
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      exact ((hh.2.differentiableAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).differentiableWithinAt

/-- The pseudogroup of volume-preserving `C¹` local diffeomorphisms of `ℝⁿ = Fin n → ℝ`,
characterized by `det (Df(x)) = 1`. -/
def volumePreservingPseudogroup (n : ℕ) : Pseudogroup (Fin n → ℝ) where
  elems := {g | ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
    (∀ x ∈ g.source, LinearMap.det (fderiv ℝ g x).toLinearMap = 1) ∧
    (∀ y ∈ g.target, LinearMap.det (fderiv ℝ g.symm y).toLinearMap = 1)}
  refl_mem := ⟨contDiffOn_id, contDiffOn_id,
    fun x _ ↦ by simp, fun y _ ↦ by simp⟩
  symm_mem := fun h ↦ ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans_mem := fun {g₁ g₂} h₁ h₂ ↦ by
    refine ⟨h₂.1.comp (h₁.1.mono inter_subset_left) fun _ hx ↦ hx.2,
      h₁.2.1.comp (h₂.2.1.mono inter_subset_left) fun _ hx ↦ hx.2, ?_, ?_⟩
    · intro x hx
      have hx1 : x ∈ g₁.source := hx.1
      have hx2 : g₁ x ∈ g₂.source := hx.2
      have hd1 : DifferentiableAt ℝ g₁ x :=
        (h₁.1.contDiffAt (g₁.open_source.mem_nhds hx1)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ g₂ (g₁ x) :=
        (h₂.1.contDiffAt (g₂.open_source.mem_nhds hx2)).differentiableAt one_ne_zero
      change LinearMap.det (fderiv ℝ (g₂ ∘ g₁) x).toLinearMap = 1
      rw [fderiv_comp x hd2 hd1]
      have hmul : ((fderiv ℝ g₂ (g₁ x)).comp (fderiv ℝ g₁ x)).toLinearMap =
          (fderiv ℝ g₂ (g₁ x)).toLinearMap * (fderiv ℝ g₁ x).toLinearMap := rfl
      rw [hmul, map_mul, h₂.2.2.1 (g₁ x) hx2, h₁.2.2.1 x hx1, mul_one]
    · intro y hy
      have hy1 : y ∈ g₂.target := hy.1
      have hy2 : g₂.symm y ∈ g₁.target := hy.2
      have hd2 : DifferentiableAt ℝ g₂.symm y :=
        (h₂.2.1.contDiffAt (g₂.open_target.mem_nhds hy1)).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ g₁.symm (g₂.symm y) :=
        (h₁.2.1.contDiffAt (g₁.open_target.mem_nhds hy2)).differentiableAt one_ne_zero
      change LinearMap.det (fderiv ℝ (g₁.symm ∘ g₂.symm) y).toLinearMap = 1
      rw [fderiv_comp y hd1 hd2]
      have hmul : ((fderiv ℝ g₁.symm (g₂.symm y)).comp (fderiv ℝ g₂.symm y)).toLinearMap =
          (fderiv ℝ g₁.symm (g₂.symm y)).toLinearMap * (fderiv ℝ g₂.symm y).toLinearMap := rfl
      rw [hmul, map_mul, h₁.2.2.2 (g₂.symm y) hy2, h₂.2.2.2 y hy1, mul_one]
  restr_mem := fun {g} hg U _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.1.mono fun _ hy ↦ hy.1,
     fun x hx ↦ hg.2.2.1 x hx.1, fun y hy ↦ hg.2.2.2 y hy.1⟩
  gluing_mem := fun g hglue ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      exact ((hh.2.1.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      have hfd : fderiv ℝ g x = fderiv ℝ h x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)
      rw [hfd]
      exact hh.2.2.1 x (hU_h hxU)
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      rw [Filter.EventuallyEq.fderiv_eq heq]
      exact hh.2.2.2 y hy_htgt

/-- The standard symplectic bilinear form on `ℝ^{2m} = Fin (2 * m) → ℝ`:
`ω₀(u, v) = ∑ i : Fin m, (u (2i) * v (2i+1) - u (2i+1) * v (2i))`. -/
def stdSymplecticForm (m : ℕ) (u v : Fin (2 * m) → ℝ) : ℝ :=
  ∑ i : Fin m,
    (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
     u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- The standard symplectic form vanishes when its first argument is zero. -/
@[simp, grind =]
theorem stdSymplecticForm_zero_left (m : ℕ) (v : Fin (2 * m) → ℝ) :
    stdSymplecticForm m 0 v = 0 := by
  simp [stdSymplecticForm]

/-- The standard symplectic form vanishes when its second argument is zero. -/
@[simp, grind =]
theorem stdSymplecticForm_zero_right (m : ℕ) (u : Fin (2 * m) → ℝ) :
    stdSymplecticForm m u 0 = 0 := by
  simp [stdSymplecticForm]

/-- The pseudogroup of `C¹` local symplectomorphisms of `(ℝ^{2m}, ω₀)`. -/
def symplecticPseudogroup (m : ℕ) : Pseudogroup (Fin (2 * m) → ℝ) where
  elems := {g | ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
    (∀ x ∈ g.source, ∀ u v,
      stdSymplecticForm m (fderiv ℝ g x u) (fderiv ℝ g x v) = stdSymplecticForm m u v) ∧
    (∀ y ∈ g.target, ∀ u v,
      stdSymplecticForm m (fderiv ℝ g.symm y u) (fderiv ℝ g.symm y v) = stdSymplecticForm m u v)}
  refl_mem := ⟨contDiffOn_id, contDiffOn_id,
    fun x _ u v ↦ by simp [fderiv_id], fun y _ u v ↦ by simp [fderiv_id]⟩
  symm_mem := fun h ↦ ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans_mem := fun {g₁ g₂} h₁ h₂ ↦ by
    refine ⟨h₂.1.comp (h₁.1.mono inter_subset_left) fun _ hx ↦ hx.2,
      h₁.2.1.comp (h₂.2.1.mono inter_subset_left) fun _ hx ↦ hx.2, ?_, ?_⟩
    · intro x hx u v
      have hx1 : x ∈ g₁.source := hx.1
      have hx2 : g₁ x ∈ g₂.source := hx.2
      have hd1 : DifferentiableAt ℝ g₁ x :=
        (h₁.1.contDiffAt (g₁.open_source.mem_nhds hx1)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ g₂ (g₁ x) :=
        (h₂.1.contDiffAt (g₂.open_source.mem_nhds hx2)).differentiableAt one_ne_zero
      change stdSymplecticForm m (fderiv ℝ (g₂ ∘ g₁) x u) (fderiv ℝ (g₂ ∘ g₁) x v) = _
      rw [fderiv_comp x hd2 hd1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        h₂.2.2.1 (g₁ x) hx2, h₁.2.2.1 x hx1]
    · intro y hy u v
      have hy1 : y ∈ g₂.target := hy.1
      have hy2 : g₂.symm y ∈ g₁.target := hy.2
      have hd2 : DifferentiableAt ℝ g₂.symm y :=
        (h₂.2.1.contDiffAt (g₂.open_target.mem_nhds hy1)).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ g₁.symm (g₂.symm y) :=
        (h₁.2.1.contDiffAt (g₁.open_target.mem_nhds hy2)).differentiableAt one_ne_zero
      change stdSymplecticForm m (fderiv ℝ (g₁.symm ∘ g₂.symm) y u)
        (fderiv ℝ (g₁.symm ∘ g₂.symm) y v) = _
      rw [fderiv_comp y hd1 hd2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        h₁.2.2.2 (g₂.symm y) hy2, h₂.2.2.2 y hy1]
  restr_mem := fun {g} hg U _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.1.mono fun _ hy ↦ hy.1,
     fun x hx ↦ hg.2.2.1 x hx.1, fun y hy ↦ hg.2.2.2 y hy.1⟩
  gluing_mem := fun g hglue ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      exact ((hh.2.1.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · intro x hx u v
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)]
      exact hh.2.2.1 x (hU_h hxU) u v
    · intro y hy u v
      obtain ⟨h, hh, hy_htgt, heq⟩ := gluing_target_eventuallyEq hglue hy
      rw [Filter.EventuallyEq.fderiv_eq heq]
      exact hh.2.2.2 y hy_htgt u v

private noncomputable def realInvPartialHomeo {n : ℕ} (hn : 0 < n) :
    OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) where
  toFun x := Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹
  invFun x := Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹
  source := {x | 0 < x ⟨0, hn⟩}
  target := {x | 0 < x ⟨0, hn⟩}
  map_source' := fun x (hx : 0 < x ⟨0, hn⟩) ↦ by
    change 0 < Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹ ⟨0, hn⟩
    rw [Function.update_self]
    exact inv_pos.mpr hx
  map_target' := fun x (hx : 0 < x ⟨0, hn⟩) ↦ by
    change 0 < Function.update x ⟨0, hn⟩ (x ⟨0, hn⟩)⁻¹ ⟨0, hn⟩
    rw [Function.update_self]
    exact inv_pos.mpr hx
  left_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  right_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  open_source := isOpen_lt continuous_const (continuous_apply (⟨0, hn⟩ : Fin n))
  open_target := isOpen_lt continuous_const (continuous_apply (⟨0, hn⟩ : Fin n))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun y ↦ (y ⟨0, hn⟩)⁻¹ := funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun x (hx : 0 < x ⟨0, hn⟩) ↦ hx.ne'
    · have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun y ↦ (y ⟨0, hn⟩)⁻¹ := funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun x (hx : 0 < x ⟨0, hn⟩) ↦ hx.ne'
    · have hfun : (fun y : Fin n → ℝ ↦ Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩)⁻¹ i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private noncomputable def complexInvPartialHomeo {n : ℕ} (hn : 0 < n) :
    OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ) where
  toFun z := Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹
  invFun z := Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹
  source := {z | 0 < (z ⟨0, hn⟩).re}
  target := {z | 0 < (z ⟨0, hn⟩).re}
  map_source' := fun z (hz : 0 < (z ⟨0, hn⟩).re) ↦ by
    change 0 < (Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩).re
    rw [Function.update_self, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hz; simp at hz)
  map_target' := fun z (hz : 0 < (z ⟨0, hn⟩).re) ↦ by
    change 0 < (Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩).re
    rw [Function.update_self, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hz; simp at hz)
  left_inv' := fun z _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  right_inv' := fun z _ ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  open_source :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (⟨0, hn⟩ : Fin n)))
  open_target :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (⟨0, hn⟩ : Fin n)))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun z ↦ (z ⟨0, hn⟩)⁻¹ := funext fun z ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun z (hz : 0 < (z ⟨0, hn⟩).re) h0 ↦ by
        rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ i) =
          fun z ↦ z i := funext fun z ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ ⟨0, hn⟩) =
          fun z ↦ (z ⟨0, hn⟩)⁻¹ := funext fun z ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, hn⟩ : Fin n)).continuousOn.inv₀
        fun z (hz : 0 < (z ⟨0, hn⟩).re) h0 ↦ by
        rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ Function.update z ⟨0, hn⟩ (z ⟨0, hn⟩)⁻¹ i) =
          fun z ↦ z i := funext fun z ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private noncomputable def shearPartialHomeo {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) where
  toFun x := Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹)
  invFun x := Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹)
  source := {x | 0 < x ⟨1, by omega⟩}
  target := {x | 0 < x ⟨1, by omega⟩}
  map_source' := fun x (hx : 0 < x ⟨1, by omega⟩) ↦ by
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    change 0 < Function.update x ⟨0, by omega⟩ _ ⟨1, by omega⟩
    rwa [Function.update_of_ne h10]
  map_target' := fun x (hx : 0 < x ⟨1, by omega⟩) ↦ by
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    change 0 < Function.update x ⟨0, by omega⟩ _ ⟨1, by omega⟩
    rwa [Function.update_of_ne h10]
  left_inv' := fun x _ ↦ by
    ext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  right_inv' := fun x _ ↦ by
    ext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  open_source := isOpen_lt continuous_const (continuous_apply (⟨1, by omega⟩ : Fin n))
  open_target := isOpen_lt continuous_const (continuous_apply (⟨1, by omega⟩ : Fin n))
  continuousOn_toFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩
            (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun x ↦ x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹ :=
        funext fun x ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, by omega⟩ : Fin n)).continuousOn.add
        (continuousOn_const.mul
          ((continuous_apply (⟨1, by omega⟩ : Fin n)).continuousOn.inv₀
            fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
    · have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) i) =
          fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩
            (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun x ↦ x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹ :=
        funext fun x ↦ Function.update_self _ _ _
      rw [hfun]
      exact (continuous_apply (⟨0, by omega⟩ : Fin n)).continuousOn.sub
        (continuousOn_const.mul
          ((continuous_apply (⟨1, by omega⟩ : Fin n)).continuousOn.inv₀
            fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
    · have hfun : (fun x : Fin n → ℝ ↦
          Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ - s * (x ⟨1, by omega⟩)⁻¹) i) =
          fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
      rw [hfun]
      exact (continuous_apply i).continuousOn

private lemma shear_hasFDerivAt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (x : Fin n → ℝ)
    (hx : 0 < x ⟨1, by omega⟩) :
    HasFDerivAt (fun y : Fin n → ℝ ↦
        Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹))
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        (-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).smulRight
            (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))) x := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin n → ℝ) +
      (-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨1, by omega⟩ : Fin n)).smulRight
          (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))
  have hpi : HasFDerivAt (fun y : Fin n → ℝ ↦
      Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp L) x := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      have h0 : HasFDerivAt (fun y : Fin n → ℝ ↦ y ⟨0, by omega⟩)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (⟨0, by omega⟩ : Fin n)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, by omega⟩ : Fin n)).hasFDerivAt
      have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ s * (y ⟨1, by omega⟩)⁻¹)
          ((-s * ((x ⟨1, by omega⟩) ^ 2)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              (⟨1, by omega⟩ : Fin n)) x := by
        have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((x ⟨1, by omega⟩) ^ 2)⁻¹) (x ⟨1, by omega⟩) :=
          hasDerivAt_inv hx.ne'
        have hc := (hinv.const_mul s).comp_hasFDerivAt x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).hasFDerivAt
        refine hc.congr_fderiv ?_
        ext v
        simp
      have hfun : (fun y : Fin n → ℝ ↦
          Function.update y ⟨0, by omega⟩
            (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
          fun y ↦ y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹ :=
        funext fun y ↦ Function.update_self _ _ _
      rw [hfun]
      refine (h0.add h1).congr_fderiv ?_
      ext v
      simp [L]
    · have hfun : (fun y : Fin n → ℝ ↦
          Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + s * (y ⟨1, by omega⟩)⁻¹) i) =
          fun y ↦ y i := funext fun y ↦ Function.update_of_ne hi _ _
      rw [hfun]
      refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.congr_fderiv
        ?_
      ext v
      simp [L, Pi.single_eq_of_ne hi]
  refine hpi.congr_fderiv ?_
  ext v j
  simp [L]

private lemma shear_det_eq_one {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    LinearMap.det
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨1, by omega⟩ : Fin n)).smulRight
          (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))).toLinearMap) = 1 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
      c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        (⟨1, by omega⟩ : Fin n)).smulRight
        (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)))).toLinearMap
  change LinearMap.det L = 1
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)) L]
  have htri : Matrix.BlockTriangular
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L) id := by
    intro i j hij
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    have hneq : i ≠ j := ne_of_gt hij
    simp only [L, ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq, zero_add]
    by_cases hj : j = ⟨1, by omega⟩
    · rw [hj] at hij ⊢
      by_cases hi0 : i = ⟨0, by omega⟩
      · rw [hi0] at hij; simp at hij
      · simp [hi0]
    · simp [Ne.symm hj]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [L, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0; simp
  · simp [hi0]

private lemma shear_preserves_symplectic {m : ℕ} (hm : 0 < m) (c : ℝ)
    (u v : Fin (2 * m) → ℝ) :
    let L : (Fin (2 * m) → ℝ) →L[ℝ] (Fin (2 * m) → ℝ) :=
      ContinuousLinearMap.id ℝ (Fin (2 * m) → ℝ) +
        c • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ)
          (⟨1, by omega⟩ : Fin (2 * m))).smulRight
          (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : ℝ)))
    stdSymplecticForm m (L u) (L v) = stdSymplecticForm m u v := by
  intro L
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · have h2i : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2i1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h10 : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by intro h; simp at h
    rw [h2i, h2i1]
    simp only [L, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne h10, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · have h2i : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have h2i1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    simp only [L, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h2i,
      Pi.single_eq_of_ne h2i1, smul_eq_mul, mul_zero, add_zero]

private lemma not_continuous_of_blowup {n : ℕ} {i j : Fin n}
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (hG : Continuous G)
    (hval : ∀ t : ℝ, 0 < t → G (Pi.single j t) i = t⁻¹) : False := by
  have hlim : Tendsto (fun k : ℕ ↦ Pi.single j (((k : ℝ) + 1)⁻¹) : ℕ → Fin n → ℝ)
      atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro m
    by_cases hm : m = j
    · subst hm
      have hfun : (fun k : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) m (((k : ℝ) + 1)⁻¹) m) =
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ :=
        funext fun k ↦ Pi.single_eq_same (M := fun _ : Fin n ↦ ℝ) m (((k : ℝ) + 1)⁻¹)
      rw [hfun, Pi.zero_apply]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · simp [Pi.single_eq_of_ne hm]
  have hGlim : Tendsto (fun k : ℕ ↦ G (Pi.single j (((k : ℝ) + 1)⁻¹)) i) atTop (nhds (G 0 i)) :=
    ((continuous_apply i).comp hG).tendsto 0 |>.comp hlim
  have hGeq : (fun k : ℕ ↦ G (Pi.single j (((k : ℝ) + 1)⁻¹)) i) = fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k
    rw [hval _ (inv_pos.mpr (by positivity)), inv_inv]
  rw [hGeq] at hGlim
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 < G 0 i + 1 :=
    hGlim.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ k : ℕ in atTop, G 0 i + 1 ≤ (k : ℝ) + 1 :=
    htop.eventually (Ici_mem_atTop _)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  linarith

private lemma shear_contDiffOn {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    ContDiffOn ℝ 1
      (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹))
      {x | 0 < x ⟨1, by omega⟩} := by
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    have hfun : (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩
          (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) ⟨0, by omega⟩) =
        fun x ↦ x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹ :=
      funext fun x ↦ Function.update_self _ _ _
    rw [hfun]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        (⟨0, by omega⟩ : Fin n)).contDiff.contDiffOn).add
      (contDiffOn_const.mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            (⟨1, by omega⟩ : Fin n)).contDiff.contDiffOn).inv
          fun x (hx : 0 < x ⟨1, by omega⟩) ↦ hx.ne'))
  · have hfun : (fun x : Fin n → ℝ ↦
        Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + s * (x ⟨1, by omega⟩)⁻¹) i) =
        fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn

private lemma shearPartialHomeo_symm_eq {n : ℕ} (hn : 2 ≤ n) :
    ((shearPartialHomeo hn 1).symm : (Fin n → ℝ) → (Fin n → ℝ)) = fun x : Fin n → ℝ ↦
      Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + (-1) * (x ⟨1, by omega⟩)⁻¹) := by
  ext x i
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    dsimp [shearPartialHomeo]
    rw [Function.update_self, Function.update_self]
    ring
  · simp [shearPartialHomeo, hi]

private lemma shearPartialHomeo_source_connected {n : ℕ} (hn : 2 ≤ n) :
    (shearPartialHomeo hn 1).source.Nonempty ∧ IsConnected (shearPartialHomeo hn 1).source := by
  have hsrc_ne : (shearPartialHomeo hn 1).source.Nonempty :=
    ⟨fun _ ↦ 1, by change (0 : ℝ) < 1; norm_num⟩
  refine ⟨hsrc_ne, hsrc_ne, Convex.isPreconnected ?_⟩
  intro x (hx : 0 < x ⟨1, by omega⟩) y (hy : 0 < y ⟨1, by omega⟩) a b ha hb hab
  change 0 < a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hy
  · nlinarith [mul_pos ha' hx, mul_nonneg hb (le_of_lt hy)]

private lemma shearPartialHomeo_no_global_ext {n : ℕ} (hn : 2 ≤ n)
    (G : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (hG_src : G.source = univ)
    (hGg : EqOn G (shearPartialHomeo hn 1) (shearPartialHomeo hn 1).source) : False := by
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  exact not_continuous_of_blowup (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) G hG_cont fun t ht ↦ by
    have hmem :
        Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨1, by omega⟩ : Fin n) t ∈
          (shearPartialHomeo hn 1).source := by
      change 0 < (Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨1, by omega⟩ : Fin n) t) ⟨1, by omega⟩
      simpa using ht
    rw [hGg hmem]
    simp [shearPartialHomeo]

private lemma not_hasGlobalExtensionProperty_diff (n : ℕ) (hn : 1 ≤ n) (r : WithTop ℕ∞) :
    ¬(diffPseudogroup n r).HasGlobalExtensionProperty := by
  intro hext
  have hpos : 0 < n := by omega
  let g := realInvPartialHomeo hpos
  have hg_diff : ContDiffOn ℝ r g g.source := by
    rw [contDiffOn_pi]
    intro i
    by_cases hi : i = ⟨0, hpos⟩
    · subst hi
      have hfun : (fun x : Fin n → ℝ ↦ g x ⟨0, hpos⟩) = fun x ↦ (x ⟨0, hpos⟩)⁻¹ :=
        funext fun x ↦ by dsimp [g, realInvPartialHomeo]; exact Function.update_self _ _ _
      rw [hfun]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff.contDiffOn).inv
        fun x (hx : 0 < x ⟨0, hpos⟩) ↦ hx.ne'
    · have hfun : (fun x : Fin n → ℝ ↦ g x i) = fun x ↦ x i :=
        funext fun x ↦ by dsimp [g, realInvPartialHomeo]; exact Function.update_of_ne hi _ _
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
  have hsrc_ne : g.source.Nonempty := ⟨fun _ ↦ 1, by change (0 : ℝ) < 1; norm_num⟩
  have hsrc_conn : IsConnected g.source := by
    refine ⟨hsrc_ne, Convex.isPreconnected ?_⟩
    intro x (hx : 0 < x ⟨0, hpos⟩) y (hy : 0 < y ⟨0, hpos⟩) a b ha hb hab
    change 0 < a * x ⟨0, hpos⟩ + b * y ⟨0, hpos⟩
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · nlinarith [mul_pos ha' hx, mul_nonneg hb (le_of_lt hy)]
  obtain ⟨G, _, hG_src, _, hGg⟩ := hext g ⟨hg_diff, hg_diff⟩ hsrc_ne hsrc_conn
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  exact not_continuous_of_blowup (i := ⟨0, hpos⟩) (j := ⟨0, hpos⟩) G hG_cont fun t ht ↦ by
    have hmem : Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t ∈ g.source := by
      change 0 < (Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t) ⟨0, hpos⟩
      simpa using ht
    rw [hGg hmem]
    simp [g, realInvPartialHomeo]

private lemma not_hasGlobalExtensionProperty_biholomorphic (n : ℕ) (hn : 1 ≤ n) :
    ¬(biholomorphicPseudogroup n).HasGlobalExtensionProperty := by
  intro hext
  have hpos : 0 < n := by omega
  let g := complexInvPartialHomeo hpos
  have hg_holo : DifferentiableOn ℂ g g.source := by
    rw [differentiableOn_pi]
    intro i
    by_cases hi : i = ⟨0, hpos⟩
    · subst hi
      have hfun : (fun z : Fin n → ℂ ↦ g z ⟨0, hpos⟩) = fun z ↦ (z ⟨0, hpos⟩)⁻¹ :=
        funext fun z ↦ by dsimp [g, complexInvPartialHomeo]; exact Function.update_self _ _ _
      rw [hfun]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
          (⟨0, hpos⟩ : Fin n)).differentiable.differentiableOn).inv
        fun z (hz : 0 < (z ⟨0, hpos⟩).re) h0 ↦ by
          simp only [ContinuousLinearMap.proj_apply] at h0; rw [h0] at hz; simp at hz
    · have hfun : (fun z : Fin n → ℂ ↦ g z i) = fun z ↦ z i :=
        funext fun z ↦ by dsimp [g, complexInvPartialHomeo]; exact Function.update_of_ne hi _ _
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n ↦ ℂ) i).differentiable.differentiableOn
  have hsrc_ne : g.source.Nonempty := ⟨fun _ ↦ 1, by change 0 < (1 : ℂ).re; norm_num⟩
  have hsrc_conn : IsConnected g.source := by
    refine ⟨hsrc_ne, Convex.isPreconnected ?_⟩
    intro z (hz : 0 < (z ⟨0, hpos⟩).re) w (hw : 0 < (w ⟨0, hpos⟩).re) a b ha hb hab
    change 0 < ((a • z + b • w) ⟨0, hpos⟩).re
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hw
    · nlinarith [mul_pos ha' hz, mul_nonneg hb (le_of_lt hw)]
  obtain ⟨G, _, hG_src, _, hGg⟩ := hext g ⟨hg_holo, hg_holo⟩ hsrc_ne hsrc_conn
  have hG_cont : Continuous G := continuousOn_univ.mp (hG_src ▸ G.continuousOn)
  have hG_real : Continuous (fun x : Fin n → ℝ ↦ fun i ↦ (G (fun k ↦ (x k : ℂ)) i).re) :=
    continuous_pi fun i ↦ Complex.continuous_re.comp
      (((continuous_apply i).comp hG_cont).comp
        (continuous_pi fun k ↦ Complex.continuous_ofReal.comp (continuous_apply k)))
  exact not_continuous_of_blowup (i := ⟨0, hpos⟩) (j := ⟨0, hpos⟩) _ hG_real fun t ht ↦ by
    have hmem :
        (fun k : Fin n ↦
          ((Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t k : ℝ) : ℂ)) ∈
        g.source := by
      change 0 < ((Pi.single (M := fun _ : Fin n ↦ ℝ) (⟨0, hpos⟩ : Fin n) t ⟨0, hpos⟩ : ℝ) : ℂ).re
      simpa using ht
    rw [hGg hmem]
    simp [g, complexInvPartialHomeo]

/-- Failure of the global extension property for the four classical geometric pseudogroups
(Goldman, Ch. 5):
1. `C^r` local diffeomorphisms of `ℝⁿ` (`n ≥ 1`, all `r : WithTop ℕ∞`),
2. local biholomorphisms of `ℂⁿ` (`n ≥ 1`),
3. volume-preserving `C¹` local diffeomorphisms of `ℝⁿ` (`n ≥ 2`),
4. `C¹` local symplectomorphisms of `(ℝ^{2m}, ω₀)` (`m ≥ 1`). -/
theorem pseudogroups_not_hasGlobalExtensionProperty :
    (∀ n : ℕ, 1 ≤ n → ∀ r : WithTop ℕ∞, ¬(diffPseudogroup n r).HasGlobalExtensionProperty) ∧
    (∀ n : ℕ, 1 ≤ n → ¬(biholomorphicPseudogroup n).HasGlobalExtensionProperty) ∧
    (∀ n : ℕ, 2 ≤ n → ¬(volumePreservingPseudogroup n).HasGlobalExtensionProperty) ∧
    (∀ m : ℕ, 1 ≤ m → ¬(symplecticPseudogroup m).HasGlobalExtensionProperty) := by
  refine ⟨not_hasGlobalExtensionProperty_diff, not_hasGlobalExtensionProperty_biholomorphic, ?_, ?_⟩
  · intro n hn hext
    have hg_mem : shearPartialHomeo hn 1 ∈ (volumePreservingPseudogroup n).elems := by
      refine ⟨shear_contDiffOn hn 1, ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [shearPartialHomeo_symm_eq hn]; exact shear_contDiffOn hn (-1)
      · change LinearMap.det (fderiv ℝ (fun y : Fin n → ℝ ↦
            Function.update y ⟨0, by omega⟩
              (y ⟨0, by omega⟩ + 1 * (y ⟨1, by omega⟩)⁻¹)) x).toLinearMap = 1
        rw [(shear_hasFDerivAt hn 1 x hx).fderiv]
        exact shear_det_eq_one hn _
      · rw [shearPartialHomeo_symm_eq hn, (shear_hasFDerivAt hn (-1) y hy).fderiv]
        exact shear_det_eq_one hn _
    obtain ⟨hsrc_ne, hsrc_conn⟩ := shearPartialHomeo_source_connected hn
    obtain ⟨G, _, hG_src, _, hGg⟩ := hext _ hg_mem hsrc_ne hsrc_conn
    exact shearPartialHomeo_no_global_ext hn G hG_src hGg
  · intro m hm hext
    have h2m : 2 ≤ 2 * m := by omega
    have hg_mem : shearPartialHomeo h2m 1 ∈ (symplecticPseudogroup m).elems := by
      refine ⟨shear_contDiffOn h2m 1, ?_, fun x hx u v ↦ ?_, fun y hy u v ↦ ?_⟩
      · rw [shearPartialHomeo_symm_eq h2m]; exact shear_contDiffOn h2m (-1)
      · change stdSymplecticForm m (fderiv ℝ (fun y : Fin (2 * m) → ℝ ↦
            Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + 1 * (y ⟨1, by omega⟩)⁻¹)) x u)
            (fderiv ℝ (fun y : Fin (2 * m) → ℝ ↦
            Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩ + 1 * (y ⟨1, by omega⟩)⁻¹)) x v) = _
        rw [(shear_hasFDerivAt h2m 1 x hx).fderiv]
        exact shear_preserves_symplectic (by omega) _ u v
      · rw [shearPartialHomeo_symm_eq h2m, (shear_hasFDerivAt h2m (-1) y hy).fderiv]
        exact shear_preserves_symplectic (by omega) _ u v
    obtain ⟨hsrc_ne, hsrc_conn⟩ := shearPartialHomeo_source_connected h2m
    obtain ⟨G, _, hG_src, _, hGg⟩ := hext _ hg_mem hsrc_ne hsrc_conn
    exact shearPartialHomeo_no_global_ext h2m G hG_src hGg

/-- Failure of quasianalyticity (unique continuation) for smooth local diffeomorphisms of `ℝⁿ`
(`n ≥ 1`): the global smooth diffeomorphism `x ↦ update x 0 (x 0 + smoothTransition (x 0))` agrees
with the identity on the nonempty open half-space `{x | x 0 < 0}` without being globally equal to
the identity. -/
theorem not_isQuasianalytic_diffPseudogroup (n : ℕ) (hn : 1 ≤ n) :
    ¬(diffPseudogroup n (⊤ : ℕ∞)).IsQuasianalytic := by
  intro hqa
  have hpos : 0 < n := by omega
  let φ : ℝ → ℝ := fun t ↦ t + Real.smoothTransition t
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_id.add Real.smoothTransition.contDiff
  have hφ_strict : StrictMono φ := fun a b hab ↦
    add_lt_add_of_lt_of_le hab (Real.smoothTransition.monotone hab.le)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hlow : φ (y - 1) ≤ y := by
      dsimp [φ]; linarith [Real.smoothTransition.le_one (y - 1)]
    have hhigh : y ≤ φ y := by
      dsimp [φ]; linarith [Real.smoothTransition.nonneg y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y)
      hφ_cd.continuous.continuousOn ⟨hlow, hhigh⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hφ_strict.orderIsoOfSurjective φ hφ_surj).toHomeomorph
  have hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have hst_cd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      (hst_cd.differentiable (by decide) t).hasDerivAt
    have hnn : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
    have hd : HasDerivAt φ (1 + deriv Real.smoothTransition t) t := hd1.add hd2
    rw [hd.deriv]
    linarith
  have he_symm_cd : ContDiff ℝ (⊤ : ℕ∞) e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hfx : φ x = y := e.apply_symm_apply y
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ x) (hφ_deriv_pos x).ne')
    have hf' : HasFDerivAt φ (f' : ℝ →L[ℝ] ℝ) x := by
      have hd : HasDerivAt φ (deriv φ x) x := (hφ_cd.differentiable (by decide) x).hasDerivAt
      convert hd.hasFDerivAt using 1
      ext
      simp [f']
    have hcdx : ContDiffAt ℝ (⊤ : ℕ∞) φ x := hφ_cd.contDiffAt
    have hloc : ContDiffAt ℝ (⊤ : ℕ∞) (hcdx.localInverse hf' (by simp)) y := by
      simpa only [hfx] using hcdx.to_localInverse hf' (by simp)
    have hsf := hcdx.hasStrictFDerivAt hf' (by simp)
    refine hloc.congr_of_eventuallyEq ?_
    have hmem : y ∈ (hsf.toOpenPartialHomeomorph φ).target := by
      rw [← hfx]
      exact (hsf.toOpenPartialHomeomorph φ).map_source (hsf.mem_toOpenPartialHomeomorph_source)
    filter_upwards [(hsf.toOpenPartialHomeomorph φ).open_target.mem_nhds hmem] with z hz
    have h1 : φ (e.symm z) = z := e.apply_symm_apply z
    have h2 : φ (hcdx.localInverse hf' (by simp) z) = z :=
      (hsf.toOpenPartialHomeomorph φ).right_inv hz
    exact hφ_strict.injective (h1.trans h2.symm)
  let G : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
    { toFun := fun x ↦ Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩))
      invFun := fun x ↦ Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩))
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ mem_univ _
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hpos⟩ <;> simp [hi]
      right_inv' := fun x _ ↦ by ext i; by_cases hi : i = ⟨0, hpos⟩ <;> simp [hi]
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_pi]
        intro i
        by_cases hi : i = ⟨0, hpos⟩
        · subst hi
          have hfun : (fun x : Fin n → ℝ ↦
              Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩)) ⟨0, hpos⟩) =
              fun x ↦ e (x ⟨0, hpos⟩) := funext fun x ↦ Function.update_self _ _ _
          rw [hfun]
          exact (e.continuous.comp (continuous_apply (⟨0, hpos⟩ : Fin n))).continuousOn
        · have hfun : (fun x : Fin n → ℝ ↦ Function.update x ⟨0, hpos⟩ (e (x ⟨0, hpos⟩)) i) =
              fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
          rw [hfun]
          exact (continuous_apply i).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_pi]
        intro i
        by_cases hi : i = ⟨0, hpos⟩
        · subst hi
          have hfun : (fun x : Fin n → ℝ ↦
              Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩)) ⟨0, hpos⟩) =
              fun x ↦ e.symm (x ⟨0, hpos⟩) := funext fun x ↦ Function.update_self _ _ _
          rw [hfun]
          exact (e.symm.continuous.comp (continuous_apply (⟨0, hpos⟩ : Fin n))).continuousOn
        · have hfun : (fun x : Fin n → ℝ ↦ Function.update x ⟨0, hpos⟩ (e.symm (x ⟨0, hpos⟩)) i) =
              fun x ↦ x i := funext fun x ↦ Function.update_of_ne hi _ _
          rw [hfun]
          exact (continuous_apply i).continuousOn }
  have hG_mem : G ∈ (diffPseudogroup n (⊤ : ℕ∞)).elems := by
    refine ⟨?_, ?_⟩
    · rw [contDiffOn_pi]
      intro i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        have hfun : (fun x : Fin n → ℝ ↦ G x ⟨0, hpos⟩) = fun x ↦ φ (x ⟨0, hpos⟩) :=
          funext fun x ↦ by simp [G, e]
        rw [hfun]
        exact (hφ_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff).contDiffOn
      · have hfun : (fun x : Fin n → ℝ ↦ G x i) = fun x ↦ x i :=
          funext fun x ↦ Function.update_of_ne hi _ _
        rw [hfun]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
    · rw [contDiffOn_pi]
      intro i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        have hfun : (fun x : Fin n → ℝ ↦ G.symm x ⟨0, hpos⟩) = fun x ↦ e.symm (x ⟨0, hpos⟩) :=
          funext fun x ↦ by simp [G]
        rw [hfun]
        exact (he_symm_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          (⟨0, hpos⟩ : Fin n)).contDiff).contDiffOn
      · have hfun : (fun x : Fin n → ℝ ↦ G.symm x i) = fun x ↦ x i :=
          funext fun x ↦ Function.update_of_ne hi _ _
        rw [hfun]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
  have heq_univ := hqa G hG_mem (OpenPartialHomeomorph.refl _) (diffPseudogroup n (⊤ : ℕ∞)).refl_mem
    Set.univ {x : Fin n → ℝ | x ⟨0, hpos⟩ < 0} isOpen_univ isConnected_univ (by simp [G])
    (isOpen_lt (continuous_apply (⟨0, hpos⟩ : Fin n)) continuous_const)
    ⟨fun _ ↦ -1, by change (-1 : ℝ) < 0; norm_num⟩ (subset_univ _)
    (fun x (hx : x ⟨0, hpos⟩ < 0) ↦ by
      ext i
      by_cases hi : i = ⟨0, hpos⟩
      · subst hi
        change x ⟨0, hpos⟩ + Real.smoothTransition (x ⟨0, hpos⟩) = x ⟨0, hpos⟩
        rw [Real.smoothTransition.zero_of_nonpos hx.le, add_zero]
      · simp [G, Function.update_of_ne hi])
  have h1 := congrFun (heq_univ (mem_univ (fun _ ↦ (1 : ℝ)))) ⟨0, hpos⟩
  change (1 : ℝ) + Real.smoothTransition 1 = 1 at h1
  rw [Real.smoothTransition.one] at h1
  norm_num at h1

end Pseudogroups

end Manifold
