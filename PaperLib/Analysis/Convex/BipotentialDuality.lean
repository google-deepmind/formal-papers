/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Bipotentials on Real Dual Pairs and Likelihood Equivalences

Let `E` and `F` be real vector spaces paired by a bilinear form `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`.
A *bipotential* with respect to `d` is an extended-real function `b : E → F → EReal` that is
convex (via its real epigraph) and lower semicontinuous in each argument separately, satisfies the
generalized Fenchel–Young bound `d x y ≤ b x y`, and achieves equality `b x y = d x y` exactly
when `y ∈ subdifferential d (fun w ↦ b w y) x` and `x ∈ subdifferential d.flip (fun w ↦ b x w) y`.

## Main definitions

* `PaperLib.Bipotential.IsWeakBipotential`, `PaperLib.Bipotential.IsBipotential`,
  `PaperLib.Bipotential.IsDualBipotential`, `PaperLib.Bipotential.IsInnerBipotential`: weak,
  general, normed-dual, and inner-product bipotential predicates.
* `PaperLib.Bipotential.bipotentialShift`: duality change `b'(x, y) = b(x, y) - d(x, y) + d'(x, y)`.
* `PaperLib.Bipotential.fenchelBipotential`: separable Fenchel bipotential `f(x) + f⋆(y)`.
* `PaperLib.Bipotential.infoContent`, `PaperLib.Bipotential.IsLikelihoodPair`,
  `PaperLib.Bipotential.likelihoodBipotential`: information content `I = -ln π`, two-variable
  likelihood pairs, and associated bipotential candidates.
* `PaperLib.Bipotential.realMulPairing` (alias for `LinearMap.mul ℝ ℝ`),
  `PaperLib.Bipotential.gaussianLikelihood`, `PaperLib.Bipotential.nonAttainingLikelihood`,
  `PaperLib.Bipotential.nonConvexLikelihood`: concrete pairings and likelihood examples on `ℝ × ℝ`.

## Main results

* `PaperLib.Bipotential.isWeakBipotential_bipotentialShift_iff`,
  `PaperLib.Bipotential.isBipotential_bipotentialShift_iff`: invariance of weak bipotentials and
  bipotentials under duality shifts.
* `PaperLib.Bipotential.isBipotential_fenchelBipotential`,
  `PaperLib.Bipotential.isBipotential_fenchelBipotential_topDualPairing`,
  `PaperLib.Bipotential.isBipotential_fenchelBipotential_innerₗ`: separable Fenchel bipotentials
  `f(x) + f⋆(y)` are bipotentials on locally convex dual pairs, seminormed spaces, and Hilbert
  spaces.
* `PaperLib.Bipotential.isLikelihoodPair_iff_isBipotential`: exact equivalence between two-variable
  likelihoods and bipotentials.
* `PaperLib.Bipotential.gaussianLikelihood_isBipotential`,
  `PaperLib.Bipotential.nonAttainingLikelihood_isBipotential`,
  `PaperLib.Bipotential.nonAttainingLikelihood_not_exists_isMaxOn`,
  `PaperLib.Bipotential.nonConvexLikelihood_isWeakBipotential`, and
  `PaperLib.Bipotential.nonConvexLikelihood_not_isBipotential`: sharpness examples on `ℝ × ℝ`.

## References

* G. de Saxcé and Z.-Q. Feng, *The bipotential method: A constructive approach to design the
  complete contact law with friction and improved numerical algorithms*, Mathematical and Computer
  Modelling (1998), DOI: 10.1016/s0895-7177(98)00119-8.
* M. Buliga and G. de Saxcé, *Existence and Construction of Bipotentials for Graphs of Multivalued
  Laws*, Journal of Convex Analysis (2008), DOI: 10.68381/jca15007.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: 10.1515/9781400873173.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  DOI: 10.1007/978-3-642-02431-3.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, SIAM (1999),
  DOI: 10.1137/1.9781611971088.
* Marius Buliga, *Dissipation and the information content of the deviation from hamiltonian
  dynamics*, arXiv:2304.14158 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Bipotential

open TauCeti

section Helpers

private lemma ereal_add_coe_ne_bot (a : EReal) (r : ℝ) : a + (r : EReal) ≠ ⊥ ↔ a ≠ ⊥ := by
  induction a <;> simp

private lemma ereal_add_coe_ne_top (a : EReal) (r : ℝ) : a + (r : EReal) ≠ ⊤ ↔ a ≠ ⊤ := by
  induction a with
  | bot => simp
  | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe t => simp [← EReal.coe_add]

private lemma ereal_add_coe_eq_coe_iff (a : EReal) (r s : ℝ) :
    a + (r : EReal) = (s : EReal) ↔ a = ((s - r : ℝ) : EReal) := by
  induction a with
  | bot =>
    rw [EReal.bot_add]
    exact iff_of_false (EReal.coe_ne_bot s).symm (EReal.coe_ne_bot (s - r)).symm
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact iff_of_false (EReal.coe_ne_top s).symm (EReal.coe_ne_top (s - r)).symm
  | coe t =>
    simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_coe_le_add_coe_iff (a : EReal) (r s : ℝ) :
    (s : EReal) ≤ a + (r : EReal) ↔ ((s - r : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe t =>
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_add_coe_le_add_coe_iff (a b : EReal) (r s : ℝ) :
    a + (r : EReal) ≤ b + (s : EReal) ↔ a + ((r - s : ℝ) : EReal) ≤ b := by
  induction a with
  | bot => simp
  | top =>
    have htop1 : (⊤ : EReal) + (r : EReal) = ⊤ := EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    have htop2 : (⊤ : EReal) + ((r - s : ℝ) : EReal) = ⊤ :=
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    rw [htop1, htop2]
    induction b with
    | bot => simp
    | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe v => simp [← EReal.coe_add]
  | coe u =>
    induction b with
    | bot => simp only [EReal.bot_add, le_bot_iff, ← EReal.coe_add, EReal.coe_ne_bot]
    | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe v =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

private lemma convex_epigraph_add_realLinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + ((ℓ p.1 + c : ℝ) : EReal) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  have key : ∀ (g : E → EReal) (m : E →ₗ[ℝ] ℝ) (k : ℝ),
      Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} →
      Convex ℝ {p : E × ℝ | g p.1 + ((m p.1 + k : ℝ) : EReal) ≤ p.2} := by
    intro g m k hg
    let L : E × ℝ →ₗ[ℝ] E × ℝ :=
      (LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ - m ∘ₗ LinearMap.fst ℝ E ℝ)
    convert (hg.translate_preimage_right ((0 : E), -k)).linear_preimage L using 1
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, Prod.fst_add, zero_add, Prod.snd_add,
      LinearMap.prod_apply, LinearMap.coe_fst, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.coe_comp, Function.comp_apply, L]
    rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    congr! 2
    ring
  refine ⟨fun h ↦ ?_, key f ℓ c⟩
  convert key (fun z ↦ f z + ((ℓ z + c : ℝ) : EReal)) (-ℓ) (-c) h using 4 with p
  induction f p.1 with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_add, LinearMap.neg_apply, EReal.coe_eq_coe_iff]
    ring

private lemma convex_epigraph_add_ereal_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {a : EReal} (ha : a ≠ ⊥) :
    Convex ℝ {p : E × ℝ | f p.1 + a ≤ p.2} := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    have hempty : {p : E × ℝ | f p.1 + ⊤ ≤ (p.2 : EReal)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [EReal.add_top_of_ne_bot (hbot p.1)]
      exact EReal.coe_lt_top p.2
    rw [hempty]
    exact convex_empty
  | coe r =>
    have h0 := (convex_epigraph_add_realLinear (0 : E →ₗ[ℝ] ℝ) r).2 hf
    simpa only [LinearMap.zero_apply, zero_add] using h0

private lemma lowerSemicontinuous_add_ereal_const {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {a : EReal} (ha : a ≠ ⊥) :
    LowerSemicontinuous fun x ↦ f x + a :=
  hf.add' lowerSemicontinuous_const fun x ↦ EReal.continuousAt_add (Or.inr ha) (Or.inl (hbot x))

private lemma lowerSemicontinuous_add_real_iff {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {g : E → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) ↔ LowerSemicontinuous f := by
  constructor
  · intro h
    have hneg : LowerSemicontinuous (fun x ↦ f x + (g x : EReal) + ((-g x : ℝ) : EReal)) :=
      h.add' (continuous_coe_real_ereal.comp hg.neg).lowerSemicontinuous fun _ ↦
        EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have hEq : (fun x ↦ f x + (g x : EReal) + ((-g x : ℝ) : EReal)) = f := by
      funext x
      induction f x with
      | bot => simp
      | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      | coe r =>
        simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
    rwa [hEq] at hneg
  · intro hf
    exact hf.add' (continuous_coe_real_ereal.comp hg).lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end Helpers

/-! ### Weak bipotentials and bipotentials -/

section BipotentialDefs

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A *weak bipotential* with respect to a bilinear pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` is a
function `b : E → F → EReal` satisfying `d x y ≤ b x y` and the extremal equivalences
`b x y = d x y ↔ y ∈ subdifferential d (fun w ↦ b w y) x` and
`b x y = d x y ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y`, without imposing convexity or
lower semicontinuity. -/
def IsWeakBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  (∀ x y, (d x y : EReal) ≤ b x y) ∧
    (∀ x y, b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x) ∧
    (∀ x y, b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y)

/-- Defining equivalence for `IsWeakBipotential`. -/
theorem isWeakBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsWeakBipotential d b ↔
      (∀ x y, (d x y : EReal) ≤ b x y) ∧
        (∀ x y, b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x) ∧
        (∀ x y, b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y) :=
  Iff.rfl

/-- Any weak bipotential satisfies the generalized Fenchel–Young bound `d x y ≤ b x y`. -/
theorem IsWeakBipotential.duality_le {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal}
    (hb : IsWeakBipotential d b) (x : E) (y : F) : (d x y : EReal) ≤ b x y :=
  hb.1 x y

/-- Any weak bipotential avoids the value `⊥`. -/
theorem IsWeakBipotential.ne_bot {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal}
    (hb : IsWeakBipotential d b) (x : E) (y : F) : b x y ≠ ⊥ :=
  ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (d x y)) (hb.duality_le x y))

/-- Extremal left-subdifferential characterization for a weak bipotential. -/
theorem IsWeakBipotential.eq_duality_iff_mem_subdifferential_left {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {b : E → F → EReal} (hb : IsWeakBipotential d b) (x : E) (y : F) :
    b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x :=
  hb.2.1 x y

/-- Extremal right-subdifferential characterization for a weak bipotential. -/
theorem IsWeakBipotential.eq_duality_iff_mem_subdifferential_right {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {b : E → F → EReal} (hb : IsWeakBipotential d b) (x : E) (y : F) :
    b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y :=
  hb.2.2 x y

/-- Symmetry of weak bipotentials under transposing `d` and swapping arguments. -/
theorem isWeakBipotential_flip_iff (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsWeakBipotential d.flip (fun y x ↦ b x y) ↔ IsWeakBipotential d b := by
  simp only [isWeakBipotential_def, LinearMap.flip_apply, LinearMap.flip_flip]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun x y ↦ h₁ y x, fun x y ↦ h₃ y x, fun x y ↦ h₂ y x⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun y x ↦ h₁ x y, fun y x ↦ h₃ x y, fun y x ↦ h₂ x y⟩⟩

/-- A *bipotential* with respect to `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` is a weak bipotential whose slices
`w ↦ b w y` and `w ↦ b x w` are convex (on their real epigraphs) and lower semicontinuous. -/
def IsBipotential [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
    (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
    (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
    (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
    IsWeakBipotential d b

/-- Defining equivalence for `IsBipotential`. -/
theorem isBipotential_def [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential d b ↔
      (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
        (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
        (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
        (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
        IsWeakBipotential d b :=
  Iff.rfl

/-- Every bipotential is a weak bipotential. -/
theorem IsBipotential.toIsWeakBipotential [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) :
    IsWeakBipotential d b :=
  hb.2.2.2.2

/-- Left-slice convexity of a bipotential. -/
theorem IsBipotential.convex_left [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) (y : F) :
    Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)} :=
  hb.1 y

/-- Left-slice lower semicontinuity of a bipotential. -/
theorem IsBipotential.lsc_left [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) (y : F) :
    LowerSemicontinuous fun x ↦ b x y :=
  hb.2.1 y

/-- Right-slice convexity of a bipotential. -/
theorem IsBipotential.convex_right [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) (x : E) :
    Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)} :=
  hb.2.2.1 x

/-- Right-slice lower semicontinuity of a bipotential. -/
theorem IsBipotential.lsc_right [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) (x : E) :
    LowerSemicontinuous fun y ↦ b x y :=
  hb.2.2.2.1 x

/-- Symmetry of bipotentials under transposing `d` and swapping arguments. -/
theorem isBipotential_flip_iff [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential d.flip (fun y x ↦ b x y) ↔ IsBipotential d b := by
  simp only [isBipotential_def, isWeakBipotential_flip_iff]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, hw⟩ ↦ ⟨h₃, h₄, h₁, h₂, hw⟩,
    fun ⟨h₁, h₂, h₃, h₄, hw⟩ ↦ ⟨h₃, h₄, h₁, h₂, hw⟩⟩

/-- Swapping arguments turns a bipotential with respect to `d` into a bipotential with respect to
`d.flip`. -/
theorem IsBipotential.flip [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} (hb : IsBipotential d b) :
    IsBipotential d.flip (Function.swap b) :=
  (isBipotential_flip_iff d b).2 hb

end BipotentialDefs

/-- A *dual bipotential* on a real seminormed space `E` is a bipotential with respect to the
canonical evaluation pairing `(topDualPairing ℝ E).flip : E →ₗ[ℝ] StrongDual ℝ E →ₗ[ℝ] ℝ`. -/
abbrev IsDualBipotential (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → StrongDual ℝ E → EReal) : Prop :=
  IsBipotential (topDualPairing ℝ E).flip b

/-- An *inner-product bipotential* on a real seminormed inner product space `H` is a bipotential
with respect to `innerₗ H : H →ₗ[ℝ] H →ₗ[ℝ] ℝ`. -/
abbrev IsInnerBipotential (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : H → H → EReal) : Prop :=
  IsBipotential (innerₗ H) b

/-! ### Duality change for bipotentials -/

section DualityShift

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Shifts a function `b` from duality `d` to duality `d'` via
`b'(x, y) = b(x, y) - d(x, y) + d'(x, y)`. -/
def bipotentialShift (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) (x : E) (y : F) : EReal :=
  b x y - (d x y : EReal) + (d' x y : EReal)

/-- Defining formula for `bipotentialShift`. -/
theorem bipotentialShift_def (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal)
    (x : E) (y : F) :
    bipotentialShift d d' b x y = b x y - (d x y : EReal) + (d' x y : EReal) :=
  (rfl)

/-- Rewriting `bipotentialShift` as addition of a real difference `d' x y - d x y`. -/
theorem bipotentialShift_eq_add (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal)
    (x : E) (y : F) :
    bipotentialShift d d' b x y = b x y + ((d' x y - d x y : ℝ) : EReal) := by
  rw [bipotentialShift_def, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
    neg_add_eq_sub]

/-- Shifting by the same duality is the identity. -/
@[simp, grind =]
theorem bipotentialShift_self (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    bipotentialShift d d b = b := by
  funext x y
  simp [bipotentialShift_eq_add]

/-- Successive duality shifts compose. -/
@[simp, grind =]
theorem bipotentialShift_shift (d₁ d₂ d₃ : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    bipotentialShift d₂ d₃ (bipotentialShift d₁ d₂ b) = bipotentialShift d₁ d₃ b := by
  funext x y
  simp only [bipotentialShift_eq_add, add_assoc, ← EReal.coe_add]
  congr 2
  ring

private lemma mem_subdifferential_bipotentialShift_left_iff (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) (x : E) (y : F) :
    y ∈ subdifferential d' (fun w ↦ bipotentialShift d d' b w y) x ↔
      y ∈ subdifferential d (fun w ↦ b w y) x := by
  have hdiff : ∀ w, bipotentialShift d d' b w y =
      b w y + ((d' w y - d w y : ℝ) : EReal) := fun w ↦ bipotentialShift_eq_add d d' b w y
  simp_rw [mem_subdifferential_iff, hdiff, ne_eq, ereal_add_coe_ne_bot, ereal_add_coe_ne_top]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x' ↦ ?_))
  rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff]
  have hlin1 : d' (x' - x) y = d' x' y - d' x y := map_sub (d'.flip y) x' x
  have hlin2 : d (x' - x) y = d x' y - d x y := map_sub (d.flip y) x' x
  have hcoeff : d' x y - d x y + d' (x' - x) y - (d' x' y - d x' y) = d (x' - x) y := by
    rw [hlin1, hlin2]
    ring
  rw [hcoeff]

/-- Weak bipotentials are invariant under duality shifts
`b'(x, y) = b(x, y) - d(x, y) + d'(x, y)`. -/
@[simp]
theorem isWeakBipotential_bipotentialShift_iff (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) :
    IsWeakBipotential d' (bipotentialShift d d' b) ↔ IsWeakBipotential d b := by
  have hle : ∀ x y, ((d' x y : EReal) ≤ bipotentialShift d d' b x y ↔ (d x y : EReal) ≤ b x y) := by
    intro x y
    rw [bipotentialShift_eq_add, ereal_coe_le_add_coe_iff]
    have hsub : ((d' x y - (d' x y - d x y) : ℝ) : EReal) = (d x y : EReal) := by
      congr 1
      ring
    rw [hsub]
  have heq : ∀ x y, (bipotentialShift d d' b x y = (d' x y : EReal) ↔ b x y = (d x y : EReal)) := by
    intro x y
    rw [bipotentialShift_eq_add, ereal_add_coe_eq_coe_iff]
    have hsub : ((d' x y - (d' x y - d x y) : ℝ) : EReal) = (d x y : EReal) := by
      congr 1
      ring
    rw [hsub]
  have hflip : ∀ x w, bipotentialShift d d' b x w = bipotentialShift d.flip d'.flip
      (fun u v ↦ b v u) w x := fun _ _ ↦ rfl
  simp only [isWeakBipotential_def]
  constructor
  · intro ⟨h₁, h₂, h₃⟩
    refine ⟨fun x y ↦ (hle x y).1 (h₁ x y), fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have := h₂ x y
      rwa [heq, mem_subdifferential_bipotentialShift_left_iff] at this
    · have harg : (fun w ↦ bipotentialShift d d' b x w) =
          fun w ↦ bipotentialShift d.flip d'.flip (fun u v ↦ b v u) w x := funext (hflip x ·)
      have := h₃ x y
      rwa [heq, harg, mem_subdifferential_bipotentialShift_left_iff] at this
  · intro ⟨h₁, h₂, h₃⟩
    refine ⟨fun x y ↦ (hle x y).2 (h₁ x y), fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [heq, mem_subdifferential_bipotentialShift_left_iff]
      exact h₂ x y
    · have harg : (fun w ↦ bipotentialShift d d' b x w) =
          fun w ↦ bipotentialShift d.flip d'.flip (fun u v ↦ b v u) w x := funext (hflip x ·)
      rw [heq, harg, mem_subdifferential_bipotentialShift_left_iff]
      exact h₃ x y

/-- Bipotentials are invariant under duality shifts between separately continuous bilinear
pairings. -/
theorem isBipotential_bipotentialShift_iff [TopologicalSpace E] [TopologicalSpace F]
    {d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hdL : ∀ y, Continuous (d.flip y)) (hdR : ∀ x, Continuous (d x))
    (hd'L : ∀ y, Continuous (d'.flip y)) (hd'R : ∀ x, Continuous (d' x))
    (b : E → F → EReal) :
    IsBipotential d' (bipotentialShift d d' b) ↔ IsBipotential d b := by
  simp only [isBipotential_def, isWeakBipotential_bipotentialShift_iff]
  have hdiffL : ∀ y, (fun x ↦ bipotentialShift d d' b x y) =
      fun x ↦ b x y + (((d'.flip y - d.flip y) x : ℝ) : EReal) := fun y ↦ funext fun x ↦ by
    rw [bipotentialShift_eq_add, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.flip_apply]
  have hdiffR : ∀ x, (fun y ↦ bipotentialShift d d' b x y) =
      fun y ↦ b x y + (((d' x - d x) y : ℝ) : EReal) := fun x ↦ funext fun y ↦ by
    rw [bipotentialShift_eq_add, LinearMap.sub_apply]
  have hconvL : (∀ y, Convex ℝ {p : E × ℝ | bipotentialShift d d' b p.1 y ≤ (p.2 : EReal)}) ↔
      (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) := by
    refine forall_congr' fun y ↦ ?_
    have heq : {p : E × ℝ | bipotentialShift d d' b p.1 y ≤ (p.2 : EReal)} =
        {p : E × ℝ | b p.1 y + (((d'.flip y - d.flip y) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      have hp := congrFun (hdiffL y) p.1
      simp only [Set.mem_ofPred_eq, hp, add_zero]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ b w y) (d'.flip y - d.flip y) 0
  have hlscL : (∀ y, LowerSemicontinuous fun x ↦ bipotentialShift d d' b x y) ↔
      (∀ y, LowerSemicontinuous fun x ↦ b x y) := by
    refine forall_congr' fun y ↦ ?_
    rw [hdiffL y]
    exact lowerSemicontinuous_add_real_iff ((hd'L y).sub (hdL y))
  have hconvR : (∀ x, Convex ℝ {p : F × ℝ | bipotentialShift d d' b x p.1 ≤ (p.2 : EReal)}) ↔
      (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) := by
    refine forall_congr' fun x ↦ ?_
    have heq : {p : F × ℝ | bipotentialShift d d' b x p.1 ≤ (p.2 : EReal)} =
        {p : F × ℝ | b x p.1 + (((d' x - d x) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      have hp := congrFun (hdiffR x) p.1
      simp only [Set.mem_ofPred_eq, hp, add_zero]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ b x w) (d' x - d x) 0
  have hlscR : (∀ x, LowerSemicontinuous fun y ↦ bipotentialShift d d' b x y) ↔
      (∀ x, LowerSemicontinuous fun y ↦ b x y) := by
    refine forall_congr' fun x ↦ ?_
    rw [hdiffR x]
    exact lowerSemicontinuous_add_real_iff ((hd'R x).sub (hdR x))
  rw [hconvL, hlscL, hconvR, hlscR]

end DualityShift

/-! ### Separable Fenchel bipotentials -/

section FenchelBipotential

/-- The separable Fenchel bipotential `f x + f⋆ y` associated to `f : E → EReal` and a bilinear
pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def fenchelBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (x : E) (y : F) : EReal :=
  f x + fenchelConjugate d f y

/-- Defining formula for `fenchelBipotential`. -/
theorem fenchelBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (x : E) (y : F) :
    fenchelBipotential d f x y = f x + fenchelConjugate d f y :=
  (rfl)

private lemma subdifferential_add_const_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    {c : EReal} (hcbot : c ≠ ⊥) (hctop : c ≠ ⊤) (x : E) :
    subdifferential d (fun w ↦ f w + c) x = subdifferential d f x := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.toReal, (EReal.coe_toReal hctop hcbot).symm⟩
  ext z
  simp only [mem_subdifferential_iff, ne_eq, ereal_add_coe_ne_bot, ereal_add_coe_ne_top]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x' ↦ ?_))
  rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff]
  have hsub : r + d (x' - x) z - r = d (x' - x) z := by ring
  rw [hsub]

/-- **Separable Fenchel bipotential theorem.** On a real locally convex topological vector space `E`
paired with `F` via a bilinear form `d` with continuous slices `d x` representing every continuous
linear functional on `E`, if `f : E → EReal` is proper (`f ≠ ⊥` everywhere and finite somewhere),
lower semicontinuous, and has convex real epigraph, then `b_f(x, y) = f(x) + f⋆(y)` is a
bipotential with respect to `d`. -/
theorem isBipotential_fenchelBipotential {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdR : ∀ x, Continuous (d x))
    (hdRep : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, d x y = ℓ x)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential d (fenchelBipotential d f) := by
  obtain ⟨x₀, hx₀⟩ := hf_top
  have hstar_ne_bot : ∀ y, fenchelConjugate d f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot d hx₀ y
  have hbic : fenchelConjugate d.flip (fenchelConjugate d f) = f :=
    fenchelConjugate_flip_fenchelConjugate_eq hdRep hf_conv hf_lsc hf_bot
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ ?_⟩
  · exact convex_epigraph_add_ereal_const hf_conv hf_bot (hstar_ne_bot y)
  · exact lowerSemicontinuous_add_ereal_const hf_lsc hf_bot (hstar_ne_bot y)
  · simpa only [fenchelBipotential_def, add_comm] using
      convex_epigraph_add_ereal_const (convex_epigraph_fenchelConjugate d f) hstar_ne_bot (hf_bot x)
  · simpa only [fenchelBipotential_def, add_comm] using
      lowerSemicontinuous_add_ereal_const (lowerSemicontinuous_fenchelConjugate d hdR f)
        hstar_ne_bot (hf_bot x)
  · exact le_add_fenchelConjugate d (hf_bot x) (hstar_ne_bot y)
  · constructor
    · intro heq
      have hy_top : fenchelConjugate d f y ≠ ⊤ := by
        intro htop
        rw [fenchelBipotential_def, htop, EReal.add_top_of_ne_bot (hf_bot x)] at heq
        exact EReal.coe_ne_top _ heq.symm
      simp only [fenchelBipotential_def]
      rw [subdifferential_add_const_eq d (hstar_ne_bot y) hy_top x]
      exact (mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
    · intro hmem
      have hntop : f x + fenchelConjugate d f y ≠ ⊤ := ne_top_of_mem_subdifferential d hmem
      have hy_top : fenchelConjugate d f y ≠ ⊤ := fun htop ↦
        hntop (by rw [htop, EReal.add_top_of_ne_bot (hf_bot x)])
      simp only [fenchelBipotential_def] at hmem ⊢
      rw [subdifferential_add_const_eq d (hstar_ne_bot y) hy_top x] at hmem
      exact (mem_subdifferential_iff_add_fenchelConjugate_eq d).1 hmem
  · have harg : (fun w ↦ fenchelBipotential d f x w) = fun w ↦ fenchelConjugate d f w + f x := by
      funext w
      simp [fenchelBipotential_def, add_comm]
    rw [harg]
    constructor
    · intro heq
      have hx_top : f x ≠ ⊤ := by
        intro htop
        rw [fenchelBipotential_def, htop, EReal.top_add_of_ne_bot (hstar_ne_bot y)] at heq
        exact EReal.coe_ne_top _ heq.symm
      rw [subdifferential_add_const_eq d.flip (hf_bot x) hx_top y]
      have hy := (mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
      exact mem_subdifferential_fenchelConjugate_of_mem_subdifferential d hy
    · intro hmem
      have hntop : fenchelConjugate d f y + f x ≠ ⊤ := ne_top_of_mem_subdifferential d.flip hmem
      have hx_top : f x ≠ ⊤ := fun htop ↦
        hntop (by rw [htop, EReal.add_top_of_ne_bot (hstar_ne_bot y)])
      rw [subdifferential_add_const_eq d.flip (hf_bot x) hx_top y] at hmem
      have hy := (mem_subdifferential_fenchelConjugate_iff d (congrFun hbic x)).1 hmem
      exact (mem_subdifferential_iff_add_fenchelConjugate_eq d).1 hy

/-- On a real seminormed space, every proper convex lower-semicontinuous function `f` yields a
separable Fenchel bipotential `f(x) + f⋆(ξ)` with respect to `(topDualPairing ℝ E).flip`. -/
theorem isBipotential_fenchelBipotential_topDualPairing {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential (topDualPairing ℝ E).flip (fenchelBipotential (topDualPairing ℝ E).flip f) :=
  isBipotential_fenchelBipotential
    (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).continuous)
    (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hf_conv hf_lsc hf_bot hf_top

/-- On a real Hilbert space, every proper convex lower-semicontinuous function `f` yields a
separable Fenchel bipotential `f(x) + f⋆(y)` with respect to `innerₗ G`. -/
theorem isBipotential_fenchelBipotential_innerₗ {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {f : G → EReal}
    (hf_conv : Convex ℝ {p : G × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential (innerₗ G) (fenchelBipotential (innerₗ G) f) :=
  isBipotential_fenchelBipotential
    (fun x ↦ (continuous_const.inner continuous_id).congr fun y ↦ (innerₗ_apply_apply x y).symm)
    (fun ℓ ↦ ⟨(InnerProductSpace.toDual ℝ G).symm ℓ, fun x ↦ by
      rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩)
    hf_conv hf_lsc hf_bot hf_top

end FenchelBipotential

/-! ### Information content and likelihood–bipotential equivalence -/

section Likelihoods

/-- Information content `I(x, y) = -ln π(x, y)` in `EReal`, guarding `π x y ≤ 0` to `⊤`. -/
def infoContent {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) : EReal :=
  if π x y ≤ 0 then ⊤ else ((-Real.log (π x y) : ℝ) : EReal)

/-- Defining formula for `infoContent`. -/
theorem infoContent_def {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y = if π x y ≤ 0 then ⊤ else ((-Real.log (π x y) : ℝ) : EReal) :=
  (rfl)

/-- Information content is `⊤` when `π x y ≤ 0`. -/
@[simp, grind =]
theorem infoContent_of_nonpos {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : π x y ≤ 0) : infoContent π x y = ⊤ := by
  simp [infoContent_def, h]

/-- Information content is `-Real.log (π x y)` when `0 < π x y`. -/
theorem infoContent_of_pos {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : 0 < π x y) : infoContent π x y = ((-Real.log (π x y) : ℝ) : EReal) := by
  simp [infoContent_def, not_le.2 h]

/-- Information content never takes the value `⊥`. -/
@[simp]
theorem infoContent_ne_bot {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y ≠ ⊥ := by
  by_cases h : π x y ≤ 0 <;> simp [infoContent_def, h]

/-- Information content is `⊤` if and only if `π x y ≤ 0`. -/
@[simp, grind =]
theorem infoContent_eq_top_iff {E F : Type*} {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = ⊤ ↔ π x y ≤ 0 := by
  by_cases h : π x y ≤ 0 <;> simp [infoContent_def, h]

/-- Information content is nonnegative whenever `π x y ≤ 1`. -/
theorem infoContent_nonneg_of_le_one {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : π x y ≤ 1) : 0 ≤ infoContent π x y := by
  by_cases h0 : π x y ≤ 0
  · simp [h0]
  · have hpos : 0 < π x y := lt_of_not_ge h0
    rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonneg]
    exact Real.log_nonpos hpos.le h

/-- Information content vanishes if and only if `π x y = 1`. -/
@[simp, grind =]
theorem infoContent_eq_zero_iff {E F : Type*} {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = 0 ↔ π x y = 1 := by
  by_cases h0 : π x y ≤ 0
  · have hne : π x y ≠ 1 := by linarith
    simp [h0, hne]
  · have hpos : 0 < π x y := lt_of_not_ge h0
    rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero,
      Real.log_eq_zero]
    refine ⟨fun hlog ↦ ?_, fun h1 ↦ by simp [h1]⟩
    rcases hlog with hlt | heq | hneg
    · exact absurd hlt hpos.ne'
    · exact heq
    · linarith

/-- Order reversal of `infoContent` on nonnegative values (possibly for two functions). -/
theorem infoContent_le_infoContent_iff {E F : Type*} {π₁ π₂ : E → F → ℝ}
    {x₁ x₂ : E} {y₁ y₂ : F} (h₁ : 0 ≤ π₁ x₁ y₁) (h₂ : 0 ≤ π₂ x₂ y₂) :
    infoContent π₁ x₁ y₁ ≤ infoContent π₂ x₂ y₂ ↔ π₂ x₂ y₂ ≤ π₁ x₁ y₁ := by
  by_cases hp₂ : π₂ x₂ y₂ = 0
  · simp only [hp₂, le_refl, infoContent_of_nonpos, le_top, true_iff]
    exact h₁
  · have hpos₂ : 0 < π₂ x₂ y₂ := lt_of_le_of_ne h₂ (Ne.symm hp₂)
    by_cases hp₁ : π₁ x₁ y₁ = 0
    · simp only [hp₁, le_refl, infoContent_of_nonpos, infoContent_of_pos hpos₂, top_le_iff,
        EReal.coe_ne_top, false_iff, not_le]
      exact hpos₂
    · have hpos₁ : 0 < π₁ x₁ y₁ := lt_of_le_of_ne h₁ (Ne.symm hp₁)
      rw [infoContent_of_pos hpos₁, infoContent_of_pos hpos₂, EReal.coe_le_coe_iff,
        neg_le_neg_iff, Real.log_le_log_iff hpos₂ hpos₁]

/-- Two-variable likelihood predicate: `π` takes values in `[0, 1]`, any existing slice
global maximum of `π` equals `0` or `1`, and `infoContent π` is convex (on its real epigraph)
and lower semicontinuous in each variable separately. -/
def IsLikelihoodPair {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (π : E → F → ℝ) : Prop :=
  (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x y, IsMaxOn (fun w ↦ π w y) Set.univ x → π x y = 0 ∨ π x y = 1) ∧
    (∀ x y, IsMaxOn (π x) Set.univ y → π x y = 0 ∨ π x y = 1) ∧
    (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
    (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
    (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
    (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y)

/-- Defining equivalence for `IsLikelihoodPair`. -/
theorem isLikelihoodPair_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (π : E → F → ℝ) :
    IsLikelihoodPair π ↔
      (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x y, IsMaxOn (fun w ↦ π w y) Set.univ x → π x y = 0 ∨ π x y = 1) ∧
        (∀ x y, IsMaxOn (π x) Set.univ y → π x y = 0 ∨ π x y = 1) ∧
        (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
        (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
        (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
        (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y) :=
  Iff.rfl

/-- The bipotential candidate `b_d(x, y) = I(x, y) + d(x, y)` associated to `π` and `d`. -/
def likelihoodBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (π : E → F → ℝ)
    (x : E) (y : F) : EReal :=
  infoContent π x y + (d x y : EReal)

/-- Defining formula for `likelihoodBipotential`. -/
theorem likelihoodBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (π : E → F → ℝ)
    (x : E) (y : F) :
    likelihoodBipotential d π x y = infoContent π x y + (d x y : EReal) :=
  (rfl)

private lemma mem_subdifferential_likelihoodBipotential_left_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) (x : E) (y : F) :
    y ∈ subdifferential d (fun w ↦ likelihoodBipotential d π w y) x ↔
      0 < π x y ∧ IsMaxOn (fun w ↦ π w y) Set.univ x := by
  rw [mem_subdifferential_iff]
  simp only [likelihoodBipotential_def, ne_eq, ereal_add_coe_ne_bot, ereal_add_coe_ne_top]
  have htop : infoContent π x y ≠ ⊤ ↔ 0 < π x y := by
    simp [infoContent_eq_top_iff, not_le]
  refine ⟨fun ⟨_, ht, hle⟩ ↦ ⟨htop.1 ht, fun w _ ↦ ?_⟩, fun ⟨hpos, hmax⟩ ↦
    ⟨infoContent_ne_bot π x y, htop.2 hpos, fun w ↦ ?_⟩⟩
  · have h₁ := hle w
    rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff,
      show d x y + d (w - x) y - d w y = 0 by rw [map_sub, LinearMap.sub_apply]; ring,
      EReal.coe_zero, add_zero] at h₁
    exact (infoContent_le_infoContent_iff (hπ x y).1 (hπ w y).1).1 h₁
  · rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff,
      show d x y + d (w - x) y - d w y = 0 by rw [map_sub, LinearMap.sub_apply]; ring,
      EReal.coe_zero, add_zero]
    exact (infoContent_le_infoContent_iff (hπ x y).1 (hπ w y).1).2 (hmax (Set.mem_univ w))

/-- **Likelihood–bipotential equivalence.** Given `π : E → F → [0, 1]` and a separately
continuous bilinear pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, `π` satisfies the likelihood axioms
(`IsLikelihoodPair π`) if and only if `b_d(x, y) = I(x, y) + d(x, y)` is a bipotential with
respect to `d`. -/
theorem isLikelihoodPair_iff_isBipotential {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdL : ∀ y, Continuous (d.flip y)) (hdR : ∀ x, Continuous (d x))
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    IsLikelihoodPair π ↔ IsBipotential d (likelihoodBipotential d π) := by
  have hconvL : ∀ y,
      Convex ℝ {p : E × ℝ | likelihoodBipotential d π p.1 y ≤ (p.2 : EReal)} ↔
        Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)} := fun y ↦ by
    have heq : {p : E × ℝ | likelihoodBipotential d π p.1 y ≤ (p.2 : EReal)} =
        {p : E × ℝ | infoContent π p.1 y + (((d.flip y) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      simp [likelihoodBipotential_def]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ infoContent π w y) (d.flip y) 0
  have hlscL : ∀ y,
      LowerSemicontinuous (fun x ↦ likelihoodBipotential d π x y) ↔
        LowerSemicontinuous (fun x ↦ infoContent π x y) := fun y ↦
    lowerSemicontinuous_add_real_iff (hdL y)
  have hconvR : ∀ x,
      Convex ℝ {p : F × ℝ | likelihoodBipotential d π x p.1 ≤ (p.2 : EReal)} ↔
        Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)} := fun x ↦ by
    have heq : {p : F × ℝ | likelihoodBipotential d π x p.1 ≤ (p.2 : EReal)} =
        {p : F × ℝ | infoContent π x p.1 + (((d x) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      simp [likelihoodBipotential_def]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ infoContent π x w) (d x) 0
  have hlscR : ∀ x,
      LowerSemicontinuous (fun y ↦ likelihoodBipotential d π x y) ↔
        LowerSemicontinuous (fun y ↦ infoContent π x y) := fun x ↦
    lowerSemicontinuous_add_real_iff (hdR x)
  have hle : ∀ x y, (d x y : EReal) ≤ likelihoodBipotential d π x y := fun x y ↦ by
    rw [likelihoodBipotential_def]
    simpa using add_le_add (infoContent_nonneg_of_le_one (hπ x y).2) le_rfl
  have heq : ∀ x y, likelihoodBipotential d π x y = (d x y : EReal) ↔ π x y = 1 := fun x y ↦ by
    rw [likelihoodBipotential_def, ereal_add_coe_eq_coe_iff, sub_self, EReal.coe_zero,
      infoContent_eq_zero_iff]
  have hsubR : ∀ x y,
      x ∈ subdifferential d.flip (fun w ↦ likelihoodBipotential d π x w) y ↔
        0 < π x y ∧ IsMaxOn (π x) Set.univ y := fun x y ↦ by
    have harg : (fun w ↦ likelihoodBipotential d π x w) =
        fun w ↦ likelihoodBipotential d.flip (fun u v ↦ π v u) w x := rfl
    rw [harg]
    exact mem_subdifferential_likelihoodBipotential_left_iff d.flip (fun u v ↦ hπ v u) y x
  simp only [isLikelihoodPair_def, isBipotential_def, isWeakBipotential_def]
  simp_rw [hconvL, hlscL, hconvR, hlscR, heq,
    mem_subdifferential_likelihoodBipotential_left_iff d hπ, hsubR]
  refine ⟨fun ⟨_, hmL, hmR, hcL, hsL, hcR, hsR⟩ ↦
      ⟨hcL, hsL, hcR, hsR, hle, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hcL, hsL, hcR, hsR, _, hmL, hmR⟩ ↦
      ⟨hπ, fun x y hmax ↦ ?_, fun x y hmax ↦ ?_, hcL, hsL, hcR, hsR⟩⟩
  · refine ⟨fun h1 ↦ ⟨h1.symm ▸ zero_lt_one, fun w _ ↦ ?_⟩,
      fun ⟨hpos, hmax⟩ ↦ (hmL x y hmax).resolve_left hpos.ne'⟩
    exact (hπ w y).2.trans_eq h1.symm
  · refine ⟨fun h1 ↦ ⟨h1.symm ▸ zero_lt_one, fun w _ ↦ ?_⟩,
      fun ⟨hpos, hmax⟩ ↦ (hmR x y hmax).resolve_left hpos.ne'⟩
    exact (hπ x w).2.trans_eq h1.symm
  · by_cases hpos : 0 < π x y
    · exact Or.inr ((hmL x y).2 ⟨hpos, hmax⟩)
    · exact Or.inl (le_antisymm (not_lt.1 hpos) (hπ x y).1)
  · by_cases hpos : 0 < π x y
    · exact Or.inr ((hmR x y).2 ⟨hpos, hmax⟩)
    · exact Or.inl (le_antisymm (not_lt.1 hpos) (hπ x y).1)

end Likelihoods

/-! ### Concrete witnesses and sharpness examples on `ℝ × ℝ` -/

section Witnesses

/-- Standard scalar multiplication pairing `ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ`, defined as Mathlib's
`LinearMap.mul ℝ ℝ`. -/
def realMulPairing : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mul ℝ ℝ

/-- Evaluation formula for `realMulPairing`. -/
@[simp, grind =]
theorem realMulPairing_apply (x y : ℝ) : realMulPairing x y = x * y :=
  (rfl)

/-- Gaussian likelihood `exp(-(x - y)^2 / 2)` on `ℝ × ℝ`. -/
def gaussianLikelihood (x y : ℝ) : ℝ :=
  Real.exp (-((x - y) ^ 2) / 2)

/-- Defining formula for `gaussianLikelihood`. -/
theorem gaussianLikelihood_def (x y : ℝ) :
    gaussianLikelihood x y = Real.exp (-((x - y) ^ 2) / 2) :=
  (rfl)

/-- Non-attaining likelihood `(1 / 2) * exp(-exp(-x) - exp(-y))` on `ℝ × ℝ`. -/
def nonAttainingLikelihood (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-Real.exp (-x) - Real.exp (-y))

/-- Defining formula for `nonAttainingLikelihood`. -/
theorem nonAttainingLikelihood_def (x y : ℝ) :
    nonAttainingLikelihood x y = (1 / 2 : ℝ) * Real.exp (-Real.exp (-x) - Real.exp (-y)) :=
  (rfl)

/-- Non-convex likelihood `(1 / 2) * exp(-(1 + x^2)⁻¹ - (1 + y^2)⁻¹)` on `ℝ × ℝ`. -/
def nonConvexLikelihood (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-((1 + x ^ 2)⁻¹) - ((1 + y ^ 2)⁻¹))

/-- Defining formula for `nonConvexLikelihood`. -/
theorem nonConvexLikelihood_def (x y : ℝ) :
    nonConvexLikelihood x y = (1 / 2 : ℝ) * Real.exp (-((1 + x ^ 2)⁻¹) - ((1 + y ^ 2)⁻¹)) :=
  (rfl)

private lemma realMulPairing_continuous_left (y : ℝ) : Continuous (realMulPairing.flip y) :=
  (realMulPairing.flip y).continuous_of_finiteDimensional

private lemma realMulPairing_continuous_right (x : ℝ) : Continuous (realMulPairing x) :=
  (realMulPairing x).continuous_of_finiteDimensional

private lemma gaussianLikelihood_mem_Icc (x y : ℝ) :
    gaussianLikelihood x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gaussianLikelihood_def]
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
  nlinarith [sq_nonneg (x - y)]

private lemma gaussianLikelihood_isLikelihoodPair :
    IsLikelihoodPair gaussianLikelihood := by
  have hinfo : ∀ x y, infoContent gaussianLikelihood x y = (((x - y) ^ 2 / 2 : ℝ) : EReal) := by
    intro x y
    have hpos : 0 < gaussianLikelihood x y := by
      rw [gaussianLikelihood_def]
      exact Real.exp_pos _
    rw [infoContent_of_pos hpos, gaussianLikelihood_def, Real.log_exp]
    congr 1
    ring
  have hconv : ∀ y, Convex ℝ {p : ℝ × ℝ | ((p.1 - y) ^ 2 / 2 : ℝ) ≤ p.2} := by
    intro y
    have hfun : ConvexOn ℝ Set.univ (fun w : ℝ ↦ (w - y) ^ 2 / 2) := by
      refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : a * x₁ + b * x₂ - y = a * (x₁ - y) + b * (x₂ - y) := by
        calc a * x₁ + b * x₂ - y = a * x₁ + b * x₂ - (a + b) * y := by rw [hab, one_mul]
          _ = a * (x₁ - y) + b * (x₂ - y) := by ring
      have hsq : (a * (x₁ - y) + b * (x₂ - y)) ^ 2 ≤ a * (x₁ - y) ^ 2 + b * (x₂ - y) ^ 2 := by
        have hdiff : a * (x₁ - y) ^ 2 + b * (x₂ - y) ^ 2 - (a * (x₁ - y) + b * (x₂ - y)) ^ 2 =
            a * b * ((x₁ - y) - (x₂ - y)) ^ 2 := by
          have h1 : a * (1 - a) = a * b := by congr 1; linarith
          have h2 : b * (1 - b) = b * a := by congr 1; linarith
          calc a * (x₁ - y) ^ 2 + b * (x₂ - y) ^ 2 - (a * (x₁ - y) + b * (x₂ - y)) ^ 2
              = a * (1 - a) * (x₁ - y) ^ 2 + b * (1 - b) * (x₂ - y) ^ 2 -
                  2 * a * b * (x₁ - y) * (x₂ - y) := by ring
            _ = a * b * (x₁ - y) ^ 2 + b * a * (x₂ - y) ^ 2 -
                  2 * a * b * (x₁ - y) * (x₂ - y) := by rw [h1, h2]
            _ = a * b * ((x₁ - y) - (x₂ - y)) ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x₁ - y) - (x₂ - y)))]
      rw [hid]
      linarith
    simpa [Set.univ_inter] using hfun.convex_epigraph
  refine ⟨gaussianLikelihood_mem_Icc, fun x y hmax ↦ Or.inr ?_, fun x y hmax ↦ Or.inr ?_,
    fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : gaussianLikelihood y y ≤ gaussianLikelihood x y := hmax (Set.mem_univ y)
    have hself : gaussianLikelihood y y = 1 := by simp [gaussianLikelihood_def]
    exact le_antisymm (gaussianLikelihood_mem_Icc x y).2 (hself ▸ h1)
  · have h1 : gaussianLikelihood x x ≤ gaussianLikelihood x y := hmax (Set.mem_univ x)
    have hself : gaussianLikelihood x x = 1 := by simp [gaussianLikelihood_def]
    exact le_antisymm (gaussianLikelihood_mem_Icc x y).2 (hself ▸ h1)
  · simpa [hinfo] using hconv y
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  · have heq : {p : ℝ × ℝ | infoContent gaussianLikelihood x p.1 ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | ((p.1 - x) ^ 2 / 2 : ℝ) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
      have hsq : (x - p.1) ^ 2 = (p.1 - x) ^ 2 := by ring
      rw [hsq]
    rw [heq]
    exact hconv x
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous

/-- The Gaussian coupling `b_G(x, y) = (x - y)^2 / 2 + x y = (x^2 + y^2) / 2` is a bipotential
with respect to scalar multiplication on `ℝ × ℝ`. -/
theorem gaussianLikelihood_isBipotential :
    IsBipotential realMulPairing (likelihoodBipotential realMulPairing gaussianLikelihood) :=
  (isLikelihoodPair_iff_isBipotential realMulPairing_continuous_left realMulPairing_continuous_right
    gaussianLikelihood_mem_Icc).1 gaussianLikelihood_isLikelihoodPair

private lemma nonAttainingLikelihood_mem_Icc (x y : ℝ) :
    nonAttainingLikelihood x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hexp : Real.exp (-Real.exp (-x) - Real.exp (-y)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (-x), Real.exp_pos (-y)])
  rw [nonAttainingLikelihood_def]
  exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, by linarith⟩

/-- Neither slice of `nonAttainingLikelihood` attains a global maximum on `ℝ`. -/
theorem nonAttainingLikelihood_not_exists_isMaxOn :
    (∀ x y, ¬IsMaxOn (fun w ↦ nonAttainingLikelihood w y) Set.univ x) ∧
      (∀ x y, ¬IsMaxOn (nonAttainingLikelihood x) Set.univ y) := by
  refine ⟨fun x y hmax ↦ ?_, fun x y hmax ↦ ?_⟩
  · have hlt : nonAttainingLikelihood x y < nonAttainingLikelihood (x + 1) y := by
      have hexp : Real.exp (-(x + 1)) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
      rw [nonAttainingLikelihood_def, nonAttainingLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (x + 1))) (not_le_of_gt hlt)
  · have hlt : nonAttainingLikelihood x y < nonAttainingLikelihood x (y + 1) := by
      have hexp : Real.exp (-(y + 1)) < Real.exp (-y) := Real.exp_lt_exp.2 (by linarith)
      rw [nonAttainingLikelihood_def, nonAttainingLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (y + 1))) (not_le_of_gt hlt)

/-- The non-attaining likelihood `(1 / 2) * exp(-exp(-x) - exp(-y))` yields a genuine bipotential
even though no global maximum of either slice exists. -/
theorem nonAttainingLikelihood_isBipotential :
    IsBipotential realMulPairing (likelihoodBipotential realMulPairing nonAttainingLikelihood) := by
  have hpos : ∀ x y, 0 < nonAttainingLikelihood x y := fun x y ↦ by
    rw [nonAttainingLikelihood_def]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hinfo : ∀ x y, infoContent nonAttainingLikelihood x y =
      ((Real.log 2 + Real.exp (-x) + Real.exp (-y) : ℝ) : EReal) := by
    intro x y
    rw [infoContent_of_pos (hpos x y), nonAttainingLikelihood_def, one_div, Real.log_mul
      (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    congr 1
    ring
  have hexp_conv : ∀ c : ℝ, Convex ℝ {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + c ≤ p.2} := by
    intro c
    have hf : ConvexOn ℝ Set.univ (fun w : ℝ ↦ Real.log 2 + Real.exp (-w) + c) := by
      have h1 : ConvexOn ℝ Set.univ (fun w : ℝ ↦ Real.exp (-w)) := by
        simpa [Function.comp_def] using convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)
      exact ((convexOn_const (Real.log 2) convex_univ).add h1).add
        (convexOn_const c convex_univ)
    simpa [Set.univ_inter] using hf.convex_epigraph
  refine (isLikelihoodPair_iff_isBipotential realMulPairing_continuous_left
    realMulPairing_continuous_right nonAttainingLikelihood_mem_Icc).1
    ⟨nonAttainingLikelihood_mem_Icc,
      fun x y hmax ↦ absurd hmax (nonAttainingLikelihood_not_exists_isMaxOn.1 x y),
      fun x y hmax ↦ absurd hmax (nonAttainingLikelihood_not_exists_isMaxOn.2 x y),
      fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have heq : {p : ℝ × ℝ | infoContent nonAttainingLikelihood p.1 y ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + Real.exp (-y) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
    rw [heq]
    exact hexp_conv (Real.exp (-y))
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  · have heq : {p : ℝ × ℝ | infoContent nonAttainingLikelihood x p.1 ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + Real.exp (-x) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact hexp_conv (Real.exp (-x))
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous

/-- The non-convex function `(1 / 2) * exp(-(1 + x^2)⁻¹ - (1 + y^2)⁻¹)` yields a weak bipotential
with respect to `realMulPairing` (no slice attains a maximum and the information content is strictly
positive). -/
theorem nonConvexLikelihood_isWeakBipotential :
    IsWeakBipotential realMulPairing
      (likelihoodBipotential realMulPairing nonConvexLikelihood) := by
  have hmem : ∀ x y, nonConvexLikelihood x y ∈ Set.Icc (0 : ℝ) 1 := by
    intro x y
    have h0 : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have h1 : 0 ≤ (1 + y ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have hexp : Real.exp (-((1 + x ^ 2)⁻¹) - ((1 + y ^ 2)⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    rw [nonConvexLikelihood_def]
    exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, by linarith⟩
  have hnomaxL : ∀ x y, ¬IsMaxOn (fun w ↦ nonConvexLikelihood w y) Set.univ x := by
    intro x y hmax
    have hden : 1 + x ^ 2 < 1 + (|x| + 1) ^ 2 := by
      nlinarith [abs_nonneg x, sq_abs x]
    have hinv : (1 + (|x| + 1) ^ 2)⁻¹ < (1 + x ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hden
    have hlt : nonConvexLikelihood x y < nonConvexLikelihood (|x| + 1) y := by
      rw [nonConvexLikelihood_def, nonConvexLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (|x| + 1))) (not_le_of_gt hlt)
  have hnomaxR : ∀ x y, ¬IsMaxOn (nonConvexLikelihood x) Set.univ y := by
    intro x y hmax
    have hden : 1 + y ^ 2 < 1 + (|y| + 1) ^ 2 := by
      nlinarith [abs_nonneg y, sq_abs y]
    have hinv : (1 + (|y| + 1) ^ 2)⁻¹ < (1 + y ^ 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hden
    have hlt : nonConvexLikelihood x y < nonConvexLikelihood x (|y| + 1) := by
      rw [nonConvexLikelihood_def, nonConvexLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (|y| + 1))) (not_le_of_gt hlt)
  have hlt1 : ∀ x y, nonConvexLikelihood x y < 1 := fun x y ↦ by
    have h0 : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have h1 : 0 ≤ (1 + y ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
    have hexp : Real.exp (-((1 + x ^ 2)⁻¹) - ((1 + y ^ 2)⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    rw [nonConvexLikelihood_def]
    linarith
  have heq : ∀ x y, likelihoodBipotential realMulPairing nonConvexLikelihood x y =
      (realMulPairing x y : EReal) ↔ nonConvexLikelihood x y = 1 := fun x y ↦ by
    rw [likelihoodBipotential_def, ereal_add_coe_eq_coe_iff, sub_self, EReal.coe_zero,
      infoContent_eq_zero_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [likelihoodBipotential_def]
    simpa using add_le_add (infoContent_nonneg_of_le_one (hmem x y).2) le_rfl
  · rw [heq, mem_subdifferential_likelihoodBipotential_left_iff realMulPairing hmem]
    exact ⟨fun h1 ↦ absurd h1 (hlt1 x y).ne, fun h ↦ absurd h.2 (hnomaxL x y)⟩
  · rw [heq]
    have harg : (fun w ↦ likelihoodBipotential realMulPairing nonConvexLikelihood x w) =
        fun w ↦ likelihoodBipotential realMulPairing.flip (fun u v ↦ nonConvexLikelihood v u)
          w x := rfl
    rw [harg, mem_subdifferential_likelihoodBipotential_left_iff realMulPairing.flip
      (fun u v ↦ hmem v u)]
    exact ⟨fun h1 ↦ absurd h1 (hlt1 x y).ne, fun h ↦ absurd h.2 (hnomaxR x y)⟩

/-- However, `likelihoodBipotential realMulPairing nonConvexLikelihood` fails left-slice
convexity and therefore is not a bipotential. -/
theorem nonConvexLikelihood_not_isBipotential :
    ¬IsBipotential realMulPairing
      (likelihoodBipotential realMulPairing nonConvexLikelihood) := by
  intro hb
  have hconv := hb.convex_left 0
  have hinfo : ∀ x, likelihoodBipotential realMulPairing nonConvexLikelihood x 0 =
      ((Real.log 2 + (1 + x ^ 2)⁻¹ + 1 : ℝ) : EReal) := by
    intro x
    have hpos : 0 < nonConvexLikelihood x 0 := by
      rw [nonConvexLikelihood_def]
      exact mul_pos (by norm_num) (Real.exp_pos _)
    rw [likelihoodBipotential_def, infoContent_of_pos hpos, nonConvexLikelihood_def, one_div,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    simp only [realMulPairing_apply, mul_zero, EReal.coe_zero, add_zero, sq, inv_one]
    congr 1
    ring
  have hmem_neg : ((-1 : ℝ), Real.log 2 + (3 / 2 : ℝ)) ∈
      {p : ℝ × ℝ |
        likelihoodBipotential realMulPairing nonConvexLikelihood p.1 0 ≤ (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
    norm_num
    linarith
  have hmem_pos : ((1 : ℝ), Real.log 2 + (3 / 2 : ℝ)) ∈
      {p : ℝ × ℝ |
        likelihoodBipotential realMulPairing nonConvexLikelihood p.1 0 ≤ (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
    norm_num
    linarith
  have hmid := hconv hmem_neg hmem_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [Set.mem_ofPred_eq] at hmid
  have hfst : ((1 / 2 : ℝ) • ((-1 : ℝ), Real.log 2 + (3 / 2 : ℝ)) +
      (1 / 2 : ℝ) • ((1 : ℝ), Real.log 2 + (3 / 2 : ℝ))).1 = 0 := by norm_num
  have hsnd : ((1 / 2 : ℝ) • ((-1 : ℝ), Real.log 2 + (3 / 2 : ℝ)) +
      (1 / 2 : ℝ) • ((1 : ℝ), Real.log 2 + (3 / 2 : ℝ))).2 = Real.log 2 + 3 / 2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hfst, hsnd, hinfo, EReal.coe_le_coe_iff] at hmid
  norm_num at hmid
  linarith

end Witnesses

end PaperLib.Bipotential

end
