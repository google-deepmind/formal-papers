module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Biholomorphic Maps, Partial Biholomorphisms, and Polydisc Automorphisms

This module defines biholomorphic maps `Complex.IsBiholomorphicOn`, biholomorphic subset
equivalence `Complex.IsBiholomorphicEquiv`, and bundled partial biholomorphisms
`Complex.PartialBiholomorphism` between complex normed spaces, develops their groupoid calculus,
complex Jacobian isomorphism `Complex.PartialBiholomorphism.fderivEquiv`, and invariance of finite
complex dimension, and constructs the transitive coordinatewise Möbius automorphisms
`Complex.polydiscMoebius` and `Complex.polydiscTransitiveAut` of the open unit polydisc
`ball (0 : ι → ℂ) 1`.

## Main declarations

* `Complex.IsBiholomorphicOn`, `Complex.IsBiholomorphicEquiv`: biholomorphic maps from `U ⊆ E₁`
  onto `V ⊆ E₂` and biholomorphic equivalence of subsets, with `@[simp, grind =]` characterizations,
  equivalence-relation laws, continuous linear equivalence restrictions, and `[Nontrivial]`
  positive and negative witnesses.
* `Complex.PartialBiholomorphism`, `Complex.PartialBiholomorphism.mkOfOpen`: bundled partial
  biholomorphisms extending `OpenPartialHomeomorph E₁ E₂` with complex differentiability on source
  and target, equipped with groupoid operations (`ofSet`, `refl`, `symm`, `trans`,
  `ofContinuousLinearEquiv`).
* `Complex.PartialBiholomorphism.fderivEquiv`, `Complex.fderivEquivOfOpen`,
  `Complex.IsBiholomorphicOn.finrank_eq`, `Complex.IsBiholomorphicEquiv.finrank_eq`: complex
  Jacobian continuous linear isomorphism `E₁ ≃L[ℂ] E₂` and invariance of finite complex dimension.
* `Complex.polydiscMoebius`, `Complex.polydiscMoebiusPartialBiholomorphism`,
  `Complex.polydiscTransitiveAut`: coordinatewise Möbius automorphisms and transitive action on the
  open unit polydisc `ball (0 : ι → ℂ) 1`.

## References

* M. Mateljević, N. Mutavdžić, *The Boundary Schwarz lemma for harmonic and pluriharmonic
  mappings and some generalisations*, arXiv:2111.02384 (2021) (source licensed under CC BY 4.0).
-/

public section

open Function Metric Set
open scoped Topology

namespace Complex

/-! ### Biholomorphic maps, biholomorphic equivalence, and partial biholomorphisms -/

section Definitions

variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄]

/-- A map `f : E₁ → E₂` is biholomorphic from `U ⊆ E₁` onto `V ⊆ E₂` if `f` is complex
differentiable within `U`, maps `U` bijectively onto `V`, and admits a map `g : E₂ → E₁` complex
differentiable within `V` that is a two-sided inverse to `f` between `U` and `V`. -/
def IsBiholomorphicOn (f : E₁ → E₂) (U : Set E₁) (V : Set E₂) : Prop :=
  DifferentiableOn ℂ f U ∧ BijOn f U V ∧
    ∃ g : E₂ → E₁, DifferentiableOn ℂ g V ∧ LeftInvOn g f U ∧ RightInvOn g f V

/-- Definitional unfolding of `Complex.IsBiholomorphicOn`. -/
lemma isBiholomorphicOn_def (f : E₁ → E₂) (U : Set E₁) (V : Set E₂) :
    IsBiholomorphicOn f U V =
      (DifferentiableOn ℂ f U ∧ BijOn f U V ∧
        ∃ g : E₂ → E₁, DifferentiableOn ℂ g V ∧ LeftInvOn g f U ∧ RightInvOn g f V) := by rfl

/-- Equivalence characterization of `Complex.IsBiholomorphicOn`. -/
@[simp, grind =] lemma isBiholomorphicOn_iff {f : E₁ → E₂} {U : Set E₁} {V : Set E₂} :
    IsBiholomorphicOn f U V ↔
      DifferentiableOn ℂ f U ∧ BijOn f U V ∧
        ∃ g : E₂ → E₁, DifferentiableOn ℂ g V ∧ LeftInvOn g f U ∧ RightInvOn g f V := by rfl

/-- Two subsets `U ⊆ E₁` and `V ⊆ E₂` are biholomorphically equivalent if there exists a map
`f : E₁ → E₂` biholomorphic from `U` onto `V`. -/
def IsBiholomorphicEquiv (U : Set E₁) (V : Set E₂) : Prop :=
  ∃ f : E₁ → E₂, IsBiholomorphicOn f U V

/-- Definitional unfolding of `Complex.IsBiholomorphicEquiv`. -/
lemma isBiholomorphicEquiv_def (U : Set E₁) (V : Set E₂) :
    IsBiholomorphicEquiv U V = ∃ f : E₁ → E₂, IsBiholomorphicOn f U V := by rfl

/-- Equivalence characterization of `Complex.IsBiholomorphicEquiv`. -/
@[simp, grind =] lemma isBiholomorphicEquiv_iff {U : Set E₁} {V : Set E₂} :
    IsBiholomorphicEquiv U V ↔ ∃ f : E₁ → E₂, IsBiholomorphicOn f U V := by rfl

/-- Every map biholomorphic from `U` onto `V` witnesses biholomorphic equivalence of `U` and `V`. -/
theorem IsBiholomorphicOn.isBiholomorphicEquiv {f : E₁ → E₂} {U : Set E₁} {V : Set E₂}
    (hf : IsBiholomorphicOn f U V) : IsBiholomorphicEquiv U V := ⟨f, hf⟩

/-- The identity map is biholomorphic on every subset `U ⊆ E₁`. -/
theorem isBiholomorphicOn_id (U : Set E₁) : IsBiholomorphicOn id U U :=
  ⟨differentiableOn_id, bijOn_id U, id, differentiableOn_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Criterion building `IsBiholomorphicOn f U V` from mutually inverse complex-differentiable maps
`f` and `g` mapping `U` into `V` and `V` into `U`. -/
theorem IsBiholomorphicOn.of_inv {f : E₁ → E₂} {g : E₂ → E₁} {U : Set E₁} {V : Set E₂}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hUV : MapsTo f U V) (hVU : MapsTo g V U)
    (hleft : LeftInvOn g f U) (hright : RightInvOn g f V) : IsBiholomorphicOn f U V :=
  ⟨hf, InvOn.bijOn ⟨hleft, hright⟩ hUV hVU, g, hg, hleft, hright⟩

/-- Symmetry of `IsBiholomorphicOn`: if `f` is biholomorphic from `U` onto `V`, there exists a map
`g` biholomorphic from `V` onto `U` that is inverse to `f`. -/
theorem IsBiholomorphicOn.exists_symm {f : E₁ → E₂} {U : Set E₁} {V : Set E₂}
    (hf : IsBiholomorphicOn f U V) :
    ∃ g : E₂ → E₁, IsBiholomorphicOn g V U ∧ LeftInvOn g f U ∧ RightInvOn g f V := by
  obtain ⟨hfd, hbij, g, hgd, hleft, hright⟩ := hf
  have hg_maps : MapsTo g V U := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa only [hleft hz] using hz
  exact ⟨g, IsBiholomorphicOn.of_inv hgd hfd hg_maps hbij.mapsTo hright hleft, hleft, hright⟩

/-- Composition of biholomorphic maps: if `f₁` is biholomorphic from `U` onto `V` and `f₂` is
biholomorphic from `V` onto `W`, then `f₂ ∘ f₁` is biholomorphic from `U` onto `W`. -/
theorem IsBiholomorphicOn.comp {f₁ : E₁ → E₂} {f₂ : E₂ → E₃}
    {U : Set E₁} {V : Set E₂} {W : Set E₃}
    (hf₂ : IsBiholomorphicOn f₂ V W) (hf₁ : IsBiholomorphicOn f₁ U V) :
    IsBiholomorphicOn (f₂ ∘ f₁) U W := by
  obtain ⟨hf₁d, hbij₁, g₁, hg₁d, hl₁, hr₁⟩ := hf₁
  obtain ⟨hf₂d, hbij₂, g₂, hg₂d, hl₂, hr₂⟩ := hf₂
  have hg₂_maps : MapsTo g₂ W V := fun w hw ↦ by
    obtain ⟨y, hy, rfl⟩ := hbij₂.surjOn hw; simpa only [hl₂ hy] using hy
  refine ⟨hf₂d.comp hf₁d hbij₁.mapsTo, hbij₂.comp hbij₁, g₁ ∘ g₂, hg₁d.comp hg₂d hg₂_maps,
    fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Function.comp_apply, hl₂ (hbij₁.mapsTo hx), hl₁ hx]
  · simp only [Function.comp_apply, hr₁ (hg₂_maps hz), hr₂ hz]

/-- Biholomorphic equivalence of subsets is reflexive. -/
@[refl] theorem IsBiholomorphicEquiv.refl (U : Set E₁) : IsBiholomorphicEquiv U U :=
  ⟨id, isBiholomorphicOn_id U⟩

/-- Biholomorphic equivalence of subsets is symmetric. -/
@[symm] theorem IsBiholomorphicEquiv.symm {U : Set E₁} {V : Set E₂}
    (h : IsBiholomorphicEquiv U V) : IsBiholomorphicEquiv V U := by
  obtain ⟨f, hf⟩ := h; obtain ⟨g, hg, -, -⟩ := hf.exists_symm; exact ⟨g, hg⟩

/-- Biholomorphic equivalence of subsets is transitive. -/
@[trans] theorem IsBiholomorphicEquiv.trans {U : Set E₁} {V : Set E₂} {W : Set E₃}
    (h₁ : IsBiholomorphicEquiv U V) (h₂ : IsBiholomorphicEquiv V W) :
    IsBiholomorphicEquiv U W := by
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂; exact ⟨f₂ ∘ f₁, hf₂.comp hf₁⟩

/-- Every continuous `ℂ`-linear equivalence `L : E₁ ≃L[ℂ] E₂` restricts to a biholomorphism from
any subset `U ⊆ E₁` onto `L '' U`. -/
theorem _root_.ContinuousLinearEquiv.isBiholomorphicOn (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) :
    IsBiholomorphicOn L U (L '' U) :=
  IsBiholomorphicOn.of_inv L.differentiable.differentiableOn
    L.symm.differentiable.differentiableOn (mapsTo_image L U)
    (by rintro _ ⟨x, hx, rfl⟩; simpa only [L.symm_apply_apply] using hx)
    (fun x _ ↦ L.symm_apply_apply x)
    (by rintro _ ⟨x, _, rfl⟩; exact L.apply_symm_apply (L x))

/-- Every subset `U ⊆ E₁` is biholomorphically equivalent to its image under `L : E₁ ≃L[ℂ] E₂`. -/
theorem _root_.ContinuousLinearEquiv.isBiholomorphicEquiv_image (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) :
    IsBiholomorphicEquiv U (L '' U) := ⟨L, L.isBiholomorphicOn U⟩

/-- Non-vacuity positive witness: on any nontrivial complex normed space `E₁`, negation `z ↦ -z`
is a non-identity biholomorphic automorphism of the open unit ball `ball (0 : E₁) 1`. -/
theorem exists_isBiholomorphicOn_witness [Nontrivial E₁] :
    ∃ f : E₁ → E₁, f ≠ id ∧ IsBiholomorphicOn f (ball (0 : E₁) 1) (ball (0 : E₁) 1) := by
  let T : E₁ →L[ℂ] E₁ := -ContinuousLinearMap.id ℂ E₁
  have hmaps : MapsTo T (ball (0 : E₁) 1) (ball (0 : E₁) 1) := fun z hz ↦ by
    simpa only [T, neg_apply, ContinuousLinearMap.id_apply,
      mem_ball_zero_iff, norm_neg] using hz
  refine ⟨T, fun h ↦ ?_, IsBiholomorphicOn.of_inv T.differentiable.differentiableOn
    T.differentiable.differentiableOn hmaps hmaps (fun x _ ↦ by simp [T]) (fun x _ ↦ by simp [T])⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have hv_eq : -v = v := by simpa only [T, neg_apply,
    ContinuousLinearMap.id_apply, id_eq] using congr_fun h v
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hv_eq.symm
  exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Non-tautology negative witness: on any nontrivial complex normed space `E₁`, the zero constant
map is not biholomorphic from `ball (0 : E₁) 1` onto itself. -/
theorem exists_not_isBiholomorphicOn_witness [Nontrivial E₁] :
    ∃ f : E₁ → E₁, ¬ IsBiholomorphicOn f (ball (0 : E₁) 1) (ball (0 : E₁) 1) := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E₁)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E₁ := ((1 / (2 * ‖v‖) : ℝ) : ℂ) • v
  have hw_ne : w ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hv
  have hw_mem : w ∈ ball (0 : E₁) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc 1 / (2 * ‖v‖) * ‖v‖ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  exact hw_ne (h.2.1.injOn hw_mem (mem_ball_self zero_lt_one) rfl)

end Definitions

/-- Bundled partial biholomorphism between complex normed spaces `E₁` and `E₂`: an open partial
homeomorphism whose forward map is complex differentiable on `source` and whose inverse map is
complex differentiable on `target`. -/
structure PartialBiholomorphism (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    extends OpenPartialHomeomorph E₁ E₂ where
  /-- The forward map is complex differentiable on `source`. -/
  differentiableOn_toFun : DifferentiableOn ℂ toFun source
  /-- The inverse map is complex differentiable on `target`. -/
  differentiableOn_invFun : DifferentiableOn ℂ invFun target

namespace PartialBiholomorphism

/-- Identity partial biholomorphism on the whole space `E`. -/
protected def refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    PartialBiholomorphism E E :=
  ⟨OpenPartialHomeomorph.refl E, differentiableOn_id, differentiableOn_id⟩

section PartialBiholomorphismAPI

variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℂ E₄]

/-- Coercion of a `PartialBiholomorphism` to its underlying function `E₁ → E₂`. -/
@[coe] def toFun' (e : PartialBiholomorphism E₁ E₂) : E₁ → E₂ := e.toOpenPartialHomeomorph

/-- Function coercion instance for `PartialBiholomorphism`. -/
instance instCoeFun : CoeFun (PartialBiholomorphism E₁ E₂) (fun _ ↦ E₁ → E₂) := ⟨toFun'⟩

/-- Coercion of `e.toOpenPartialHomeomorph` agrees with coercion of `e`. -/
@[simp] lemma coe_toOpenPartialHomeomorph (e : PartialBiholomorphism E₁ E₂) :
    (e.toOpenPartialHomeomorph : E₁ → E₂) = e := by rfl

/-- The underlying forward map `e.toFun` agrees with the function coercion of `e`. -/
lemma toFun_eq_coe (e : PartialBiholomorphism E₁ E₂) : e.toFun = e := by rfl

/-- The forgetful map `PartialBiholomorphism.toOpenPartialHomeomorph` is injective. -/
theorem toOpenPartialHomeomorph_injective :
    Injective (toOpenPartialHomeomorph :
      PartialBiholomorphism E₁ E₂ → OpenPartialHomeomorph E₁ E₂)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl

/-- Two partial biholomorphisms are equal if their forward maps, inverse maps, and sources agree. -/
@[ext] theorem ext {e e' : PartialBiholomorphism E₁ E₂} (h : ∀ x, e x = e' x)
    (hinv : ∀ y, e.toOpenPartialHomeomorph.symm y = e'.toOpenPartialHomeomorph.symm y)
    (hs : e.source = e'.source) : e = e' :=
  toOpenPartialHomeomorph_injective (OpenPartialHomeomorph.ext _ _ h hinv hs)

/-- Inverse of a partial biholomorphism, exchanging `source` and `target`. -/
@[symm] def symm (e : PartialBiholomorphism E₁ E₂) : PartialBiholomorphism E₂ E₁ :=
  ⟨e.toOpenPartialHomeomorph.symm, e.differentiableOn_invFun, e.differentiableOn_toFun⟩

/-- Underlying open partial homeomorphism of `e.symm`. -/
@[simp] lemma symm_toOpenPartialHomeomorph (e : PartialBiholomorphism E₁ E₂) :
    e.symm.toOpenPartialHomeomorph = e.toOpenPartialHomeomorph.symm := by rfl

/-- Coercion of `e.toOpenPartialHomeomorph.symm` agrees with coercion of `e.symm`. -/
@[simp] lemma coe_toOpenPartialHomeomorph_symm (e : PartialBiholomorphism E₁ E₂) :
    (e.toOpenPartialHomeomorph.symm : E₂ → E₁) = e.symm := by rfl

/-- The underlying inverse map `e.invFun` agrees with the function coercion of `e.symm`. -/
lemma invFun_eq_symm (e : PartialBiholomorphism E₁ E₂) : e.invFun = e.symm := by rfl

/-- The source of `e.symm` equals the target of `e`. -/
lemma symm_source (e : PartialBiholomorphism E₁ E₂) : e.symm.source = e.target := by rfl

/-- The target of `e.symm` equals the source of `e`. -/
lemma symm_target (e : PartialBiholomorphism E₁ E₂) : e.symm.target = e.source := by rfl

/-- Inversion of partial biholomorphisms is an involution. -/
@[simp] lemma symm_symm (e : PartialBiholomorphism E₁ E₂) : e.symm.symm = e := by rfl

/-- The forward map of `e` is complex differentiable on `e.source`. -/
protected theorem differentiableOn (e : PartialBiholomorphism E₁ E₂) :
    DifferentiableOn ℂ e e.source := e.differentiableOn_toFun

/-- The inverse map `e.symm` is complex differentiable on `e.target`. -/
theorem differentiableOn_symm (e : PartialBiholomorphism E₁ E₂) :
    DifferentiableOn ℂ e.symm e.target := e.differentiableOn_invFun

/-- The forward map of `e` is complex differentiable at every point `z ∈ e.source`. -/
theorem differentiableAt (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    DifferentiableAt ℂ e z := e.differentiableOn.differentiableAt (e.open_source.mem_nhds hz)

/-- The inverse map `e.symm` is complex differentiable at every point `w ∈ e.target`. -/
theorem differentiableAt_symm (e : PartialBiholomorphism E₁ E₂) {w : E₂} (hw : w ∈ e.target) :
    DifferentiableAt ℂ e.symm w :=
  e.differentiableOn_symm.differentiableAt (e.open_target.mem_nhds hw)

/-- A partial biholomorphism maps every point of `e.source` into `e.target`. -/
@[simp] lemma map_source (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    e z ∈ e.target := e.toOpenPartialHomeomorph.map_source hz

/-- The inverse `e.symm` maps every point of `e.target` into `e.source`. -/
@[simp] lemma map_target (e : PartialBiholomorphism E₁ E₂) {w : E₂} (hw : w ∈ e.target) :
    e.symm w ∈ e.source := e.toOpenPartialHomeomorph.map_target hw

/-- Left-inverse law `e.symm (e z) = z` for `z ∈ e.source`. -/
@[simp] lemma left_inv (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    e.symm (e z) = z := e.toOpenPartialHomeomorph.left_inv hz

/-- Right-inverse law `e (e.symm w) = w` for `w ∈ e.target`. -/
@[simp] lemma right_inv (e : PartialBiholomorphism E₁ E₂) {w : E₂} (hw : w ∈ e.target) :
    e (e.symm w) = w := e.toOpenPartialHomeomorph.right_inv hw

/-- Forward continuity of a partial biholomorphism on its source. -/
protected theorem continuousOn (e : PartialBiholomorphism E₁ E₂) : ContinuousOn e e.source :=
  e.differentiableOn.continuousOn

/-- A partial biholomorphism maps its source bijectively onto its target. -/
protected theorem bijOn (e : PartialBiholomorphism E₁ E₂) : BijOn e e.source e.target :=
  e.toOpenPartialHomeomorph.bijOn

/-- Image of `e.source` under a partial biholomorphism `e` equals `e.target`. -/
theorem image_source_eq_target (e : PartialBiholomorphism E₁ E₂) : e '' e.source = e.target :=
  e.toOpenPartialHomeomorph.image_source_eq_target

/-- Smart constructor building a `PartialBiholomorphism` from open sets `U ⊆ E₁`, `V ⊆ E₂` and
mutually inverse complex-differentiable maps `f : E₁ → E₂` and `g : E₂ → E₁`. -/
def mkOfOpen (f : E₁ → E₂) (g : E₂ → E₁) (U : Set E₁) (V : Set E₂)
    (hU : IsOpen U) (hV : IsOpen V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hleft : LeftInvOn g f U) (hright : RightInvOn g f V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) :
    PartialBiholomorphism E₁ E₂ where
  toFun := f; invFun := g; source := U; target := V
  map_source' := hfU; map_target' := hgV; left_inv' := hleft; right_inv' := hright
  open_source := hU; open_target := hV
  continuousOn_toFun := hf.continuousOn; continuousOn_invFun := hg.continuousOn
  differentiableOn_toFun := hf; differentiableOn_invFun := hg

section MkOfOpenSimps

variable (f : E₁ → E₂) (g : E₂ → E₁) (U : Set E₁) (V : Set E₂)
  (hU : IsOpen U) (hV : IsOpen V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
  (hleft : LeftInvOn g f U) (hright : RightInvOn g f V)
  (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)

/-- Forward evaluation of `PartialBiholomorphism.mkOfOpen`. -/
@[simp] lemma mkOfOpen_apply (z : E₁) :
    mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg z = f z := by rfl

/-- Inverse evaluation of `PartialBiholomorphism.mkOfOpen`. -/
lemma mkOfOpen_symm_apply (w : E₂) :
    (mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg).symm w = g w := by rfl

/-- Source set of `PartialBiholomorphism.mkOfOpen`. -/
@[simp] lemma mkOfOpen_source :
    (mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg).source = U := by rfl

/-- Target set of `PartialBiholomorphism.mkOfOpen`. -/
@[simp] lemma mkOfOpen_target :
    (mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg).target = V := by rfl

/-- Inverse of `PartialBiholomorphism.mkOfOpen`. -/
@[simp] lemma mkOfOpen_symm :
    (mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg).symm =
      mkOfOpen g f V U hV hU hgV hfU hright hleft hg hf := by rfl

end MkOfOpenSimps

/-- Every bundled partial biholomorphism `e` defines a biholomorphic map from `e.source` onto
`e.target`. -/
theorem toIsBiholomorphicOn (e : PartialBiholomorphism E₁ E₂) :
    IsBiholomorphicOn e e.source e.target :=
  ⟨e.differentiableOn, e.toOpenPartialHomeomorph.bijOn, e.symm, e.differentiableOn_symm,
    e.toOpenPartialHomeomorph.leftInvOn, e.toOpenPartialHomeomorph.rightInvOn⟩

/-! ### Groupoid structure and complex Jacobian isomorphism -/

/-- Identity partial biholomorphism on an open subset `U ⊆ E₁`. -/
def ofSet (U : Set E₁) (hU : IsOpen U) : PartialBiholomorphism E₁ E₁ :=
  ⟨OpenPartialHomeomorph.ofSet U hU, differentiableOn_id, differentiableOn_id⟩

/-- Pointwise evaluation of `PartialBiholomorphism.ofSet`. -/
@[simp] lemma ofSet_apply (U : Set E₁) (hU : IsOpen U) (z : E₁) : ofSet U hU z = z := by rfl

/-- Source set of `PartialBiholomorphism.ofSet`. -/
@[simp] lemma ofSet_source (U : Set E₁) (hU : IsOpen U) : (ofSet U hU).source = U := by rfl

/-- Target set of `PartialBiholomorphism.ofSet`. -/
@[simp] lemma ofSet_target (U : Set E₁) (hU : IsOpen U) : (ofSet U hU).target = U := by rfl

/-- Inverse of `PartialBiholomorphism.ofSet` is itself. -/
@[simp] lemma ofSet_symm (U : Set E₁) (hU : IsOpen U) : (ofSet U hU).symm = ofSet U hU := by rfl

/-- Pointwise evaluation of `PartialBiholomorphism.refl`. -/
@[simp] lemma refl_apply (z : E₁) : PartialBiholomorphism.refl E₁ z = z := by rfl

/-- Source set of `PartialBiholomorphism.refl` is `Set.univ`. -/
@[simp] lemma refl_source : (PartialBiholomorphism.refl E₁).source = univ := by rfl

/-- Target set of `PartialBiholomorphism.refl` is `Set.univ`. -/
@[simp] lemma refl_target : (PartialBiholomorphism.refl E₁).target = univ := by rfl

/-- Inverse of `PartialBiholomorphism.refl` is itself. -/
@[simp] lemma refl_symm : (PartialBiholomorphism.refl E₁).symm = PartialBiholomorphism.refl E₁ := by
  rfl

/-- Composition of two partial biholomorphisms on the maximal open domain where their composition is
defined. -/
@[trans] def trans (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃) :
    PartialBiholomorphism E₁ E₃ where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  differentiableOn_toFun := by
    change DifferentiableOn ℂ (e' ∘ e) (e.source ∩ e ⁻¹' e'.source)
    exact e'.differentiableOn.comp (e.differentiableOn.mono inter_subset_left) fun _ hx ↦ hx.2
  differentiableOn_invFun := by
    change DifferentiableOn ℂ (e.symm ∘ e'.symm) (e'.target ∩ e'.symm ⁻¹' e.target)
    exact e.differentiableOn_symm.comp (e'.differentiableOn_symm.mono inter_subset_left)
      fun _ hy ↦ hy.2

/-- Underlying function of `e.trans e'` is `e' ∘ e`. -/
@[simp] lemma coe_trans (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃) :
    (e.trans e' : E₁ → E₃) = e' ∘ e := by rfl

/-- Pointwise evaluation of `e.trans e'`. -/
@[simp] lemma trans_apply (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃)
    (z : E₁) : e.trans e' z = e' (e z) := by rfl

/-- Inverse of a composition `e.trans e'` is `e'.symm.trans e.symm`. -/
@[simp] lemma trans_symm (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃) :
    (e.trans e').symm = e'.symm.trans e.symm := by rfl

/-- Source set of `e.trans e'`. -/
lemma trans_source (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃) :
    (e.trans e').source = e.source ∩ e ⁻¹' e'.source := by rfl

/-- Target set of `e.trans e'`. -/
lemma trans_target (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃) :
    (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target := by rfl

/-- When `e.target = e'.source`, the source of `e.trans e'` equals `e.source`. -/
lemma trans_source_of_eq (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃)
    (h : e.target = e'.source) : (e.trans e').source = e.source := by
  rw [trans_source, ← h]; exact inter_eq_left.mpr e.toOpenPartialHomeomorph.mapsTo

/-- When `e.target = e'.source`, the target of `e.trans e'` equals `e'.target`. -/
lemma trans_target_of_eq (e : PartialBiholomorphism E₁ E₂) (e' : PartialBiholomorphism E₂ E₃)
    (h : e.target = e'.source) : (e.trans e').target = e'.target := by
  rw [trans_target, h]; exact inter_eq_left.mpr e'.toOpenPartialHomeomorph.mapsTo_symm

/-- Composition of partial biholomorphisms is associative. -/
theorem trans_assoc (e₁ : PartialBiholomorphism E₁ E₂)
    (e₂ : PartialBiholomorphism E₂ E₃) (e₃ : PartialBiholomorphism E₃ E₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  toOpenPartialHomeomorph_injective
    (e₁.toOpenPartialHomeomorph.trans_assoc e₂.toOpenPartialHomeomorph e₃.toOpenPartialHomeomorph)

/-- Right identity law for `PartialBiholomorphism.trans`. -/
@[simp] theorem trans_refl (e : PartialBiholomorphism E₁ E₂) :
    e.trans (PartialBiholomorphism.refl E₂) = e :=
  toOpenPartialHomeomorph_injective e.toOpenPartialHomeomorph.trans_refl

/-- Left identity law for `PartialBiholomorphism.trans`. -/
@[simp] theorem refl_trans (e : PartialBiholomorphism E₁ E₂) :
    (PartialBiholomorphism.refl E₁).trans e = e :=
  toOpenPartialHomeomorph_injective e.toOpenPartialHomeomorph.refl_trans

/-- Restriction of a continuous `ℂ`-linear equivalence `L : E₁ ≃L[ℂ] E₂` to an open subset
`U ⊆ E₁` as a bundled partial biholomorphism onto `L '' U`. -/
def ofContinuousLinearEquiv (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) (hU : IsOpen U) :
    PartialBiholomorphism E₁ E₂ :=
  mkOfOpen L L.symm U (L '' U) hU (L.toHomeomorph.isOpenMap U hU) (mapsTo_image L U)
    (by rintro _ ⟨z, hz, rfl⟩; simpa only [L.symm_apply_apply] using hz)
    (fun z _ ↦ L.symm_apply_apply z)
    (by rintro _ ⟨z, _, rfl⟩; exact L.apply_symm_apply (L z))
    L.differentiable.differentiableOn L.symm.differentiable.differentiableOn

/-- Forward evaluation of `PartialBiholomorphism.ofContinuousLinearEquiv`. -/
@[simp] lemma ofContinuousLinearEquiv_apply (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) (hU : IsOpen U)
    (z : E₁) : ofContinuousLinearEquiv L U hU z = L z := by rfl

/-- Inverse evaluation of `PartialBiholomorphism.ofContinuousLinearEquiv`. -/
@[simp] lemma ofContinuousLinearEquiv_symm_apply (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) (hU : IsOpen U)
    (w : E₂) : (ofContinuousLinearEquiv L U hU).symm w = L.symm w := by rfl

/-- Source set of `PartialBiholomorphism.ofContinuousLinearEquiv`. -/
@[simp] lemma ofContinuousLinearEquiv_source (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) (hU : IsOpen U) :
    (ofContinuousLinearEquiv L U hU).source = U := by rfl

/-- Target set of `PartialBiholomorphism.ofContinuousLinearEquiv`. -/
@[simp] lemma ofContinuousLinearEquiv_target (L : E₁ ≃L[ℂ] E₂) (U : Set E₁) (hU : IsOpen U) :
    (ofContinuousLinearEquiv L U hU).target = L '' U := by rfl

/-- At every point `z ∈ e.source`, `fderiv ℂ e.symm (e z)` and `fderiv ℂ e z` compose to `id`. -/
theorem fderiv_symm_comp_fderiv (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    (fderiv ℂ e.symm (e z)).comp (fderiv ℂ e z) = ContinuousLinearMap.id ℂ E₁ := by
  have hev : (e.symm ∘ e) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hz) fun x hx ↦ e.left_inv hx
  have hcomp : HasFDerivAt (e.symm ∘ e) ((fderiv ℂ e.symm (e z)).comp (fderiv ℂ e z)) z :=
    (e.differentiableAt_symm (e.map_source hz)).hasFDerivAt.comp z
      (e.differentiableAt hz).hasFDerivAt
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z)

/-- At every point `z ∈ e.source`, `fderiv ℂ e z` and `fderiv ℂ e.symm (e z)` compose to `id`. -/
theorem fderiv_comp_fderiv_symm (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    (fderiv ℂ e z).comp (fderiv ℂ e.symm (e z)) = ContinuousLinearMap.id ℂ E₂ := by
  simpa only [symm_symm, left_inv e hz] using e.symm.fderiv_symm_comp_fderiv (e.map_source hz)

/-- Complex Jacobian isomorphism of a partial biholomorphism `e` at `z ∈ e.source`, bundling
`fderiv ℂ e z` and `fderiv ℂ e.symm (e z)` as a continuous `ℂ`-linear equivalence `E₁ ≃L[ℂ] E₂`. -/
noncomputable def fderivEquiv (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    E₁ ≃L[ℂ] E₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℂ e z) (fderiv ℂ e.symm (e z))
    (e.fderiv_comp_fderiv_symm hz) (e.fderiv_symm_comp_fderiv hz)

/-- Forward evaluation of `PartialBiholomorphism.fderivEquiv`. -/
@[simp] lemma fderivEquiv_apply (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source)
    (v : E₁) : e.fderivEquiv hz v = fderiv ℂ e z v := by rfl

/-- Inverse evaluation of `PartialBiholomorphism.fderivEquiv`. -/
@[simp] lemma fderivEquiv_symm_apply (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source)
    (w : E₂) : (e.fderivEquiv hz).symm w = fderiv ℂ e.symm (e z) w := by rfl

/-- Coercion of `PartialBiholomorphism.fderivEquiv` to a continuous linear map. -/
@[simp] lemma coe_fderivEquiv (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    (e.fderivEquiv hz : E₁ →L[ℂ] E₂) = fderiv ℂ e z := by rfl

/-- Coercion of the inverse of `PartialBiholomorphism.fderivEquiv` to a continuous linear map. -/
@[simp] lemma coe_fderivEquiv_symm (e : PartialBiholomorphism E₁ E₂) {z : E₁} (hz : z ∈ e.source) :
    ((e.fderivEquiv hz).symm : E₂ →L[ℂ] E₁) = fderiv ℂ e.symm (e z) := by rfl

end PartialBiholomorphismAPI

end PartialBiholomorphism

section UnbundledJacobian

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Unbundled complex Jacobian continuous `ℂ`-linear isomorphism `E₁ ≃L[ℂ] E₂` at `z ∈ U` for a pair
of mutually inverse complex-differentiable maps `(f, g)` between open subsets `U ⊆ E₁` and
`V ⊆ E₂`. -/
noncomputable def fderivEquivOfOpen {f : E₁ → E₂} {g : E₂ → E₁} {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hleft : LeftInvOn g f U) (hright : RightInvOn g f V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) {z : E₁} (hz : z ∈ U) :
    E₁ ≃L[ℂ] E₂ :=
  (PartialBiholomorphism.mkOfOpen f g U V hU hV hfU hgV hleft hright hf hg).fderivEquiv hz

/-- Forward evaluation of `Complex.fderivEquivOfOpen`. -/
@[simp] lemma fderivEquivOfOpen_apply {f : E₁ → E₂} {g : E₂ → E₁} {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hl : LeftInvOn g f U) (hr : RightInvOn g f V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) {z : E₁} (hz : z ∈ U) (v : E₁) :
    fderivEquivOfOpen hU hV hfU hgV hl hr hf hg hz v = fderiv ℂ f z v := by rfl

/-- Inverse evaluation of `Complex.fderivEquivOfOpen`. -/
@[simp] lemma fderivEquivOfOpen_symm_apply {f : E₁ → E₂} {g : E₂ → E₁} {U : Set E₁} {V : Set E₂}
    (hU : IsOpen U) (hV : IsOpen V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hl : LeftInvOn g f U) (hr : RightInvOn g f V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) {z : E₁} (hz : z ∈ U) (w : E₂) :
    (fderivEquivOfOpen hU hV hfU hgV hl hr hf hg hz).symm w = fderiv ℂ g (f z) w := by rfl

/-- **Complex dimension invariance under biholomorphisms**: if `U ⊆ E₁` and `V ⊆ E₂` are open sets,
`U` is nonempty, and `f` is biholomorphic from `U` onto `V`, then
`Module.finrank ℂ E₁ = Module.finrank ℂ E₂`. -/
theorem IsBiholomorphicOn.finrank_eq
    {f : E₁ → E₂} {U : Set E₁} {V : Set E₂}
    (hf : IsBiholomorphicOn f U V) (hU : IsOpen U) (hV : IsOpen V) (hne : U.Nonempty) :
    Module.finrank ℂ E₁ = Module.finrank ℂ E₂ := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hfd, hbij, g, hgd, hleft, hright⟩ := hf
  have hgV : MapsTo g V U := fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw; simpa only [hleft hx] using hx
  exact (fderivEquivOfOpen hU hV hbij.mapsTo hgV hleft hright hfd hgd hz).toLinearEquiv.finrank_eq

/-- **Complex dimension invariance under biholomorphic equivalence**: nonempty biholomorphically
equivalent open subsets of complex normed spaces have equal `Module.finrank ℂ`. -/
theorem IsBiholomorphicEquiv.finrank_eq
    {U : Set E₁} {V : Set E₂}
    (h : IsBiholomorphicEquiv U V) (hU : IsOpen U) (hV : IsOpen V) (hne : U.Nonempty) :
    Module.finrank ℂ E₁ = Module.finrank ℂ E₂ := by
  obtain ⟨f, hf⟩ := h; exact hf.finrank_eq hU hV hne

end UnbundledJacobian

/-! ### Transitive Möbius automorphisms of the open unit polydisc -/

section PolydiscAutomorphisms

/-- Coordinatewise Möbius map `Φ_a : (ι → ℂ) → (ι → ℂ)` centered at `a`, sending `z` to
`i ↦ (z i - a i) / (1 - conj (a i) * z i)`. -/
noncomputable def polydiscMoebius {ι : Type*} (a z : ι → ℂ) : ι → ℂ :=
  fun i ↦ (z i - a i) / (1 - starRingEnd ℂ (a i) * z i)

/-- Definitional unfolding of `Complex.polydiscMoebius`. -/
lemma polydiscMoebius_def {ι : Type*} (a z : ι → ℂ) :
    polydiscMoebius a z = fun i ↦ (z i - a i) / (1 - starRingEnd ℂ (a i) * z i) := by rfl

/-- Coordinate evaluation of `Complex.polydiscMoebius`. -/
@[simp, grind =] lemma polydiscMoebius_apply {ι : Type*} (a z : ι → ℂ) (i : ι) :
    polydiscMoebius a z i = (z i - a i) / (1 - starRingEnd ℂ (a i) * z i) := by rfl

/-- `polydiscMoebius a` sends `a` to `0`. -/
@[simp] lemma polydiscMoebius_self {ι : Type*} (a : ι → ℂ) : polydiscMoebius a a = 0 := by
  ext i; simp

/-- `polydiscMoebius a` sends `0` to `-a`. -/
@[simp] lemma polydiscMoebius_zero {ι : Type*} (a : ι → ℂ) : polydiscMoebius a 0 = -a := by
  ext i; simp

/-- `polydiscMoebius 0` is the identity map. -/
@[simp] lemma polydiscMoebius_zero_left {ι : Type*} (z : ι → ℂ) : polydiscMoebius 0 z = z := by
  ext i; simp

/-- For `a ∈ ball (0 : ι → ℂ) 1` (`[Fintype ι]`), `polydiscMoebius a` maps `ball 0 1` to itself. -/
theorem mapsTo_polydiscMoebius_ball {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : a ∈ ball (0 : ι → ℂ) 1) :
    MapsTo (polydiscMoebius a) (ball (0 : ι → ℂ) 1) (ball (0 : ι → ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at ha hz ⊢
  intro i
  simpa only [mem_ball_zero_iff, polydiscMoebius_apply] using
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (ha i) (mem_ball_zero_iff.mpr (hz i))

/-- For `a ∈ ball (0 : ι → ℂ) 1` (`[Fintype ι]`), `polydiscMoebius a` is complex differentiable on
`ball (0 : ι → ℂ) 1`. -/
theorem differentiableOn_polydiscMoebius_ball {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : a ∈ ball (0 : ι → ℂ) 1) :
    DifferentiableOn ℂ (polydiscMoebius a) (ball (0 : ι → ℂ) 1) := by
  rw [differentiableOn_pi]
  intro i
  have hai : ‖a i‖ < 1 := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp ha) i
  refine (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hai).comp
    (differentiable_apply i).differentiableOn fun z hz ↦ ?_
  exact mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz) i)

/-- Involution law on the open unit polydisc: `polydiscMoebius (-a) (polydiscMoebius a z) = z` for
all `a, z ∈ ball (0 : ι → ℂ) 1` (`[Fintype ι]`). -/
@[simp]
theorem polydiscMoebius_neg_apply {ι : Type*} [Fintype ι] {a z : ι → ℂ}
    (ha : a ∈ ball (0 : ι → ℂ) 1) (hz : z ∈ ball (0 : ι → ℂ) 1) :
    polydiscMoebius (-a) (polydiscMoebius a z) = z := by
  ext i
  have hai : ‖a i‖ < 1 := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp ha) i
  have hzi : ‖z i‖ < 1 := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz) i
  simpa only [polydiscMoebius_apply, Pi.neg_apply] using
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hai (mem_ball_zero_iff.mpr hzi)

/-- Involution law in the opposite order: `polydiscMoebius a (polydiscMoebius (-a) z) = z` on
`ball (0 : ι → ℂ) 1`. -/
@[simp]
theorem polydiscMoebius_apply_neg_apply {ι : Type*} [Fintype ι] {a z : ι → ℂ}
    (ha : a ∈ ball (0 : ι → ℂ) 1) (hz : z ∈ ball (0 : ι → ℂ) 1) :
    polydiscMoebius a (polydiscMoebius (-a) z) = z := by
  have hna : -a ∈ ball (0 : ι → ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using ha
  simpa only [neg_neg] using polydiscMoebius_neg_apply hna hz

/-- Bundled partial biholomorphism of the open unit polydisc `ball (0 : ι → ℂ) 1` given by the
coordinatewise Möbius map `polydiscMoebius a` with inverse `polydiscMoebius (-a)`. -/
noncomputable def polydiscMoebiusPartialBiholomorphism {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) :
    PartialBiholomorphism (ι → ℂ) (ι → ℂ) :=
  have hna : -a ∈ ball (0 : ι → ℂ) 1 := by simpa only [mem_ball_zero_iff, norm_neg] using ha
  PartialBiholomorphism.mkOfOpen (polydiscMoebius a) (polydiscMoebius (-a))
    (ball (0 : ι → ℂ) 1) (ball (0 : ι → ℂ) 1) isOpen_ball isOpen_ball
    (mapsTo_polydiscMoebius_ball ha) (mapsTo_polydiscMoebius_ball hna)
    (fun _ hz ↦ polydiscMoebius_neg_apply ha hz)
    (fun _ hz ↦ polydiscMoebius_apply_neg_apply ha hz)
    (differentiableOn_polydiscMoebius_ball ha)
    (differentiableOn_polydiscMoebius_ball hna)

/-- Forward evaluation of `Complex.polydiscMoebiusPartialBiholomorphism`. -/
@[simp] lemma polydiscMoebiusPartialBiholomorphism_apply {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (z : ι → ℂ) :
    polydiscMoebiusPartialBiholomorphism a ha z = polydiscMoebius a z := by rfl

/-- Inverse evaluation of `Complex.polydiscMoebiusPartialBiholomorphism`. -/
@[simp] lemma polydiscMoebiusPartialBiholomorphism_symm_apply {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (w : ι → ℂ) :
    (polydiscMoebiusPartialBiholomorphism a ha).symm w = polydiscMoebius (-a) w := by rfl

/-- Source set of `Complex.polydiscMoebiusPartialBiholomorphism` is the open unit polydisc. -/
@[simp] lemma polydiscMoebiusPartialBiholomorphism_source {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) :
    (polydiscMoebiusPartialBiholomorphism a ha).source = ball (0 : ι → ℂ) 1 := by rfl

/-- Target set of `Complex.polydiscMoebiusPartialBiholomorphism` is the open unit polydisc. -/
@[simp] lemma polydiscMoebiusPartialBiholomorphism_target {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) :
    (polydiscMoebiusPartialBiholomorphism a ha).target = ball (0 : ι → ℂ) 1 := by rfl

/-- Transitive biholomorphic automorphism `Φ_{-b} ∘ Φ_a` of the open unit polydisc
`ball (0 : ι → ℂ) 1` mapping any `a ∈ ball 0 1` to any `b ∈ ball 0 1`. -/
noncomputable def polydiscTransitiveAut {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (hb : b ∈ ball (0 : ι → ℂ) 1) :
    PartialBiholomorphism (ι → ℂ) (ι → ℂ) :=
  (polydiscMoebiusPartialBiholomorphism a ha).trans
    (polydiscMoebiusPartialBiholomorphism (-b)
      (by simpa only [mem_ball_zero_iff, norm_neg] using hb))

/-- Pointwise evaluation of `Complex.polydiscTransitiveAut`. -/
@[simp] lemma polydiscTransitiveAut_apply {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (hb : b ∈ ball (0 : ι → ℂ) 1) (z : ι → ℂ) :
    polydiscTransitiveAut a b ha hb z = polydiscMoebius (-b) (polydiscMoebius a z) := by rfl

/-- Source set of `Complex.polydiscTransitiveAut` is the open unit polydisc. -/
@[simp] lemma polydiscTransitiveAut_source {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (hb : b ∈ ball (0 : ι → ℂ) 1) :
    (polydiscTransitiveAut a b ha hb).source = ball (0 : ι → ℂ) 1 :=
  PartialBiholomorphism.trans_source_of_eq _ _ rfl

/-- Target set of `Complex.polydiscTransitiveAut` is the open unit polydisc. -/
@[simp] lemma polydiscTransitiveAut_target {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (hb : b ∈ ball (0 : ι → ℂ) 1) :
    (polydiscTransitiveAut a b ha hb).target = ball (0 : ι → ℂ) 1 :=
  PartialBiholomorphism.trans_target_of_eq _ _ rfl

/-- `polydiscTransitiveAut a b ha hb` maps `a` to `b`. -/
lemma polydiscTransitiveAut_apply_self {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (ha : a ∈ ball (0 : ι → ℂ) 1) (hb : b ∈ ball (0 : ι → ℂ) 1) :
    polydiscTransitiveAut a b ha hb a = b := by simp

end PolydiscAutomorphisms

end Complex
