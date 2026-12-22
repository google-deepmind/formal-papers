/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.Zariski

import PaperLib.Algebra.Order.RealNullstellensatz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Real Regular Functions, Regular Maps, Single-Fraction Representation, and Gluing

This module develops regular functions, regular maps, and global single-fraction, extension, and
gluing properties on subsets of affine coordinate spaces `σ → K` under standard Lean axioms:

1. **Regular functions and regular maps** (`MvPolynomial.IsRegularFunction`,
   `MvPolynomial.RegularFunctionRing`, `MvPolynomial.IsRegularMap`): local polynomial-quotient
   regularity, commutative `K`-algebra structure, Zariski-open cover locality, binary open gluing,
   and Zariski-density uniqueness (`MvPolynomial.IsRegularMap.eq_of_eqOn_isZariskiDenseIn`).
2. **Global single-fraction representation, extension, gluing, and regularity**
: global sum-of-squares denominator and
   common-denominator presentations over linearly ordered fields with finitely many variables,
   global regular extension from algebraic sets, piecewise regular gluing across disjoint algebraic
   sets, closure under composition, Zariski and Euclidean continuity, real-analyticity on
   Euclidean-open sets, and non-regularity separation witnesses (`|x₀|` on `ℝ¹` and `|u₀|` on `S¹`).

## Main declarations

- `MvPolynomial.IsRegularFunction`, `MvPolynomial.RegularFunctionRing`,
  `MvPolynomial.IsRegularMap`
- `MvPolynomial.IsRegularFunction.exists_eval_div_isSumSq`,
  `MvPolynomial.isRegularFunction_iff_exists_eval_div`,
  `MvPolynomial.IsRegularMap.exists_common_denominator`,
  `MvPolynomial.IsAlgebraicSet.exists_regular_extension_function`,
  `MvPolynomial.IsAlgebraicSet.exists_regular_extension_map`,
  `MvPolynomial.IsAlgebraicSet.isRegularMap_piecewise_union_of_disjoint`,
  `MvPolynomial.IsRegularMap.comp`, `MvPolynomial.IsRegularMap.preimage_isZariskiOpenIn`,
  `MvPolynomial.IsRegularMap.continuous_zariskiTopology`,
  `MvPolynomial.IsRegularMap.continuous`, `MvPolynomial.IsRegularFunction.analyticOnNhd`,
  `MvPolynomial.IsRegularMap.analyticOnNhd`,
  `MvPolynomial.not_isRegularFunction_abs_fin_one`,
  `MvPolynomial.not_isRegularFunction_abs_zero_unitSphereLocus_one`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace MvPolynomial

/-! ### 3. Regular functions and regular maps -/

section RegularFunctionsAndMaps

variable {K σ : Type*} [Field K]

/-- A function `f : U → K` on `U : Set (σ → K)` is *regular* if near every `x : U` in the relative
Zariski topology it equals a quotient `P / Q` of polynomials with `Q` nonvanishing on that
Zariski-open neighborhood. -/
def IsRegularFunction {U : Set (σ → K)} (f : U → K) : Prop :=
  ∀ x : U, ∃ (V : Set (σ → K)) (P Q : MvPolynomial σ K),
    IsZariskiOpenIn V U ∧ x.val ∈ V ∧
      ∀ y : U, y.val ∈ V → eval y.val Q ≠ 0 ∧ f y = eval y.val P / eval y.val Q

/-- Definitional equality for `MvPolynomial.IsRegularFunction`. -/
theorem isRegularFunction_def {U : Set (σ → K)} (f : U → K) :
    IsRegularFunction f =
      (∀ x : U, ∃ (V : Set (σ → K)) (P Q : MvPolynomial σ K),
        IsZariskiOpenIn V U ∧ x.val ∈ V ∧
          ∀ y : U, y.val ∈ V → eval y.val Q ≠ 0 ∧ f y = eval y.val P / eval y.val Q) := rfl

/-- Regularity of a function is preserved under pointwise equality. -/
theorem IsRegularFunction.congr {U : Set (σ → K)} {f g : U → K}
    (hf : IsRegularFunction f) (h : ∀ x : U, f x = g x) : IsRegularFunction g :=
  funext h ▸ hf

/-- Constant functions on any subset `U ⊆ σ → K` are regular. -/
theorem IsRegularFunction.const {U : Set (σ → K)} (c : K) :
    IsRegularFunction (fun _ : U ↦ c) := fun x ↦
  ⟨U, C c, 1, isZariskiOpenIn_self U, x.property, fun _ _ ↦ by simp⟩

/-- Coordinate projections `x ↦ x i` are regular functions on any subset `U ⊆ σ → K`. -/
theorem IsRegularFunction.coord {U : Set (σ → K)} (i : σ) :
    IsRegularFunction (fun x : U ↦ x.val i) := fun x ↦
  ⟨U, X i, 1, isZariskiOpenIn_self U, x.property, fun _ _ ↦ by simp⟩

/-- Every multivariate polynomial restricts to a regular function on any subset `U ⊆ σ → K`. -/
theorem IsRegularFunction.eval_mvPolynomial {U : Set (σ → K)} (P : MvPolynomial σ K) :
    IsRegularFunction (fun x : U ↦ eval x.val P) := fun x ↦
  ⟨U, P, 1, isZariskiOpenIn_self U, x.property, fun _ _ ↦ by simp⟩

/-- Every rational expression `eval x P / eval x Q` with `Q` nowhere vanishing on `U` is a
regular function on `U`. -/
theorem IsRegularFunction.div_mvPolynomial {U : Set (σ → K)} {P Q : MvPolynomial σ K}
    (hQ : ∀ x : U, eval x.val Q ≠ 0) :
    IsRegularFunction (fun x : U ↦ eval x.val P / eval x.val Q) := fun x ↦
  ⟨U, P, Q, isZariskiOpenIn_self U, x.property, fun y _ ↦ ⟨hQ y, rfl⟩⟩

/-- The sum of two regular functions is regular. -/
@[to_fun]
theorem IsRegularFunction.add {U : Set (σ → K)} {f g : U → K}
    (hf : IsRegularFunction f) (hg : IsRegularFunction g) : IsRegularFunction (f + g) := by
  intro x
  obtain ⟨V₁, P₁, Q₁, hV₁, hx₁, h₁⟩ := hf x
  obtain ⟨V₂, P₂, Q₂, hV₂, hx₂, h₂⟩ := hg x
  refine ⟨V₁ ∩ V₂, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, fun y hy ↦ ?_⟩
  obtain ⟨hq₁, hf₁⟩ := h₁ y hy.1
  obtain ⟨hq₂, hg₂⟩ := h₂ y hy.2
  exact ⟨by simp [hq₁, hq₂], by simp [hf₁, hg₂, div_add_div _ _ hq₁ hq₂]; ring⟩

/-- The negation of a regular function is regular. -/
@[to_fun]
theorem IsRegularFunction.neg {U : Set (σ → K)} {f : U → K}
    (hf : IsRegularFunction f) : IsRegularFunction (-f) := by
  intro x
  obtain ⟨V, P, Q, hV, hx, h⟩ := hf x
  exact ⟨V, -P, Q, hV, hx, fun y hy ↦ ⟨(h y hy).1, by simp [(h y hy).2, neg_div]⟩⟩

/-- The difference of two regular functions is regular. -/
@[to_fun]
theorem IsRegularFunction.sub {U : Set (σ → K)} {f g : U → K}
    (hf : IsRegularFunction f) (hg : IsRegularFunction g) : IsRegularFunction (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- The product of two regular functions is regular. -/
@[to_fun]
theorem IsRegularFunction.mul {U : Set (σ → K)} {f g : U → K}
    (hf : IsRegularFunction f) (hg : IsRegularFunction g) : IsRegularFunction (f * g) := by
  intro x
  obtain ⟨V₁, P₁, Q₁, hV₁, hx₁, h₁⟩ := hf x
  obtain ⟨V₂, P₂, Q₂, hV₂, hx₂, h₂⟩ := hg x
  refine ⟨V₁ ∩ V₂, P₁ * P₂, Q₁ * Q₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, fun y hy ↦ ?_⟩
  obtain ⟨hq₁, hf₁⟩ := h₁ y hy.1
  obtain ⟨hq₂, hg₂⟩ := h₂ y hy.2
  exact ⟨by simp [hq₁, hq₂], by simp [hf₁, hg₂, (div_mul_div_comm _ _ _ _).symm]⟩

/-- Scalar multiplication of a regular function by a constant is regular. -/
@[to_fun]
theorem IsRegularFunction.smul {U : Set (σ → K)} (c : K) {f : U → K} (hf : IsRegularFunction f) :
    IsRegularFunction (c • f) := (IsRegularFunction.const c).mul hf

/-- Natural-number powers of a regular function are regular. -/
@[to_fun]
theorem IsRegularFunction.pow {U : Set (σ → K)} {f : U → K}
    (hf : IsRegularFunction f) (n : ℕ) : IsRegularFunction (f ^ n) := by
  induction n with
  | zero => exact (IsRegularFunction.const (1 : K)).congr fun _ ↦ (pow_zero _).symm
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- The pointwise inverse of a nowhere-vanishing regular function is regular. -/
@[to_fun]
theorem IsRegularFunction.inv {U : Set (σ → K)} {f : U → K}
    (hf : IsRegularFunction f) (hf0 : ∀ x : U, f x ≠ 0) : IsRegularFunction f⁻¹ := by
  intro x
  obtain ⟨V, P, Q, hV, hx, h⟩ := hf x
  refine ⟨V, Q, P, hV, hx, fun y hy ↦ ?_⟩
  obtain ⟨hq, hfy⟩ := h y hy
  exact ⟨fun hp0 ↦ hf0 y (by rw [hfy, hp0, zero_div]), by simp [hfy, inv_div]⟩

/-- The pointwise quotient of regular functions with nowhere-vanishing denominator is regular. -/
@[to_fun]
theorem IsRegularFunction.div {U : Set (σ → K)} {f g : U → K}
    (hf : IsRegularFunction f) (hg : IsRegularFunction g) (hg0 : ∀ x : U, g x ≠ 0) :
    IsRegularFunction (f / g) := by
  rw [div_eq_mul_inv]; exact hf.mul (hg.inv hg0)

/-- Restricting a regular function along a subset inclusion preserves regularity. -/
theorem IsRegularFunction.restrict {U V : Set (σ → K)} {f : U → K}
    (hf : IsRegularFunction f) (hVU : V ⊆ U) : IsRegularFunction (f ∘ Set.inclusion hVU) := by
  intro x
  obtain ⟨W, P, Q, hW, hxW, hPQ⟩ := hf (Set.inclusion hVU x)
  exact ⟨V ∩ W, P, Q, hW.mono_inter hVU, ⟨x.property, hxW⟩, fun y hy ↦ hPQ
      (Set.inclusion hVU y) hy.2⟩

/-- Every function on the empty subset is regular. -/
@[simp]
theorem isRegularFunction_empty (f : (∅ : Set (σ → K)) → K) : IsRegularFunction f :=
  fun x ↦ x.property.elim

/-- Zariski-open cover locality: `f : U → K` is regular whenever its restriction to each member
of a Zariski-open cover of `U` is regular. -/
theorem isRegularFunction_of_forall_isZariskiOpenIn {U : Set (σ → K)} {f : U → K} {ι : Sort*}
    {V : ι → Set (σ → K)} (hV : ∀ i, IsZariskiOpenIn (V i) U) (hcov : U ⊆ ⋃ i, V i)
    (hf : ∀ i, IsRegularFunction (f ∘ Set.inclusion (hV i).subset)) : IsRegularFunction f := by
  intro x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov x.property)
  obtain ⟨W, P, Q, hW, hxW, hPQ⟩ := hf i ⟨x.val, hxi⟩
  exact ⟨W, P, Q, hW.trans (hV i), hxW, fun y hyW ↦ hPQ ⟨y.val, hW.subset hyW⟩ hyW⟩

/-- Binary Zariski-open gluing for regular functions agreeing on the overlap. -/
theorem IsRegularFunction.glue_zariskiOpenIn {U U₁ U₂ : Set (σ → K)} {f₁ : U₁ → K} {f₂ : U₂ → K}
    (hf₁ : IsRegularFunction f₁) (hf₂ : IsRegularFunction f₂) (hU₁ : IsZariskiOpenIn U₁ U)
    (hU₂ : IsZariskiOpenIn U₂ U) (hcov : U ⊆ U₁ ∪ U₂)
    (hagree : ∀ (x₁ : U₁) (x₂ : U₂), x₁.val = x₂.val → f₁ x₁ = f₂ x₂) :
    ∃ f : U → K, IsRegularFunction f ∧
      (∀ x : U₁, f (Set.inclusion hU₁.subset x) = f₁ x) ∧
      (∀ x : U₂, f (Set.inclusion hU₂.subset x) = f₂ x) := by
  classical
  let f : U → K := fun x ↦
    if hx : x.val ∈ U₁ then f₁ ⟨x.val, hx⟩ else f₂ ⟨x.val, (hcov x.property).resolve_left hx⟩
  have hres₁ : ∀ x : U₁, f (Set.inclusion hU₁.subset x) = f₁ x := fun x ↦ by simp [f, x.property]
  have hres₂ : ∀ x : U₂, f (Set.inclusion hU₂.subset x) = f₂ x := fun x ↦ by
    dsimp [f]
    split_ifs with hx₁
    · exact hagree ⟨x.val, hx₁⟩ x rfl
    · rfl
  refine ⟨f, isRegularFunction_of_forall_isZariskiOpenIn (V := Bool.rec U₂ U₁)
    (Bool.rec hU₂ hU₁) (fun x hx ↦ (hcov hx).elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩)
      (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)) ?_, hres₁, hres₂⟩
  rintro (_ | _)
  · exact hf₂.congr fun x ↦ (hres₂ x).symm
  · exact hf₁.congr fun x ↦ (hres₁ x).symm

end RegularFunctionsAndMaps

section RegularFunctionRingSection

/-- The commutative `K`-subalgebra `R(U)` of regular functions on `U : Set (σ → K)`. -/
def RegularFunctionRing (K : Type*) {σ : Type*} [Field K] (U : Set (σ → K)) :
    Subalgebra K (U → K) where
  carrier := {f : U → K | IsRegularFunction f}
  add_mem' := IsRegularFunction.add
  mul_mem' := IsRegularFunction.mul
  algebraMap_mem' c := IsRegularFunction.const c

end RegularFunctionRingSection

section RegularFunctionsAndMapsCont

variable {K σ : Type*} [Field K]

/-- Membership in `MvPolynomial.RegularFunctionRing K U` is `MvPolynomial.IsRegularFunction`. -/
@[simp, grind =]
theorem mem_regularFunctionRing_iff {U : Set (σ → K)} {f : U → K} :
    f ∈ RegularFunctionRing K U ↔ IsRegularFunction f := Iff.rfl

/-- Whenever `U` is nonempty, `MvPolynomial.RegularFunctionRing K U` is nontrivial. -/
theorem RegularFunctionRing.nontrivial_of_nonempty {U : Set (σ → K)} (hU : U.Nonempty) :
    Nontrivial (RegularFunctionRing K U) := by
  obtain ⟨x, hx⟩ := hU
  exact ⟨⟨0, 1, fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) ⟨x, hx⟩).symm⟩⟩

/-- Nonemptiness of the domain `U` yields `Nontrivial (RegularFunctionRing K U)`. -/
instance {U : Set (σ → K)} [Nonempty U] : Nontrivial (RegularFunctionRing K U) :=
  let ⟨x, hx⟩ := ‹Nonempty U›; RegularFunctionRing.nontrivial_of_nonempty ⟨x, hx⟩

/-- A map `F : U → V` between subsets `U ⊆ σ → K` and `V ⊆ τ → K` is *regular* if each
coordinate function `x ↦ (F x : τ → K) j` is regular on `U`. -/
def IsRegularMap {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)} (F : U → V) : Prop :=
  ∀ j : τ, IsRegularFunction (fun x : U ↦ (F x : τ → K) j)

/-- Definitional equality for `MvPolynomial.IsRegularMap`. -/
theorem isRegularMap_def {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)} (F : U → V) :
    IsRegularMap F = (∀ j : τ, IsRegularFunction (fun x : U ↦ (F x : τ → K) j)) := rfl

/-- Coordinatewise characterization of `MvPolynomial.IsRegularMap`. -/
@[grind =]
theorem isRegularMap_iff {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V} :
    IsRegularMap F ↔ ∀ j : τ, IsRegularFunction (fun x : U ↦ (F x : τ → K) j) := Iff.rfl

/-- Regularity of a map is preserved under pointwise equality. -/
theorem IsRegularMap.congr {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)} {F G : U → V}
    (hF : IsRegularMap F) (h : ∀ x : U, F x = G x) : IsRegularMap G := funext h ▸ hF

/-- The identity map on any subset `U ⊆ σ → K` is regular. -/
theorem IsRegularMap.id (U : Set (σ → K)) : IsRegularMap (id : U → U) :=
  fun j ↦ IsRegularFunction.coord j

/-- Every constant map into `V ⊆ τ → K` is regular. -/
theorem IsRegularMap.const {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)} (v : V) :
    IsRegularMap (fun _ : U ↦ v) := fun j ↦ IsRegularFunction.const (v.val j)

/-- Every subset inclusion `Set.inclusion hUV : U → V` is a regular map. -/
theorem IsRegularMap.inclusion {U V : Set (σ → K)} (hUV : U ⊆ V) :
    IsRegularMap (Set.inclusion hUV) := fun j ↦ IsRegularFunction.coord j

/-- Restricting the codomain of a regular map `F : U → W` to any set `V` containing its image
preserves regularity. -/
theorem IsRegularMap.codRestrict {τ : Type*} {U : Set (σ → K)} {V W : Set (τ → K)} {F : U → W}
    (hF : IsRegularMap F) (hFV : ∀ x : U, (F x : τ → K) ∈ V) :
    IsRegularMap (fun x : U ↦ (⟨(F x : τ → K), hFV x⟩ : V)) := hF

/-- Postcomposing a regular map with a codomain inclusion preserves regularity. -/
theorem IsRegularMap.comp_inclusion {τ : Type*} {U : Set (σ → K)} {V W : Set (τ → K)}
    {F : U → V} (hF : IsRegularMap F) (hVW : V ⊆ W) :
    IsRegularMap (Set.inclusion hVW ∘ F) := hF

/-- Restricting the domain of a regular map along a subset inclusion preserves regularity. -/
theorem IsRegularMap.restrict {τ : Type*} {U U' : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) (hU' : U' ⊆ U) : IsRegularMap (F ∘ Set.inclusion hU') :=
  fun j ↦ (hF j).restrict hU'

/-- The first projection `zariskiProd Y Z → Y` is a regular map. -/
theorem IsRegularMap.fst_zariskiProd {τ : Type*} (Y : Set (σ → K)) (Z : Set (τ → K)) :
    IsRegularMap (fun z : zariskiProd Y Z ↦
      (⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩ : Y)) :=
  fun j ↦ IsRegularFunction.coord (Sum.inl j)

/-- The second projection `zariskiProd Y Z → Z` is a regular map. -/
theorem IsRegularMap.snd_zariskiProd {τ : Type*} (Y : Set (σ → K)) (Z : Set (τ → K)) :
    IsRegularMap (fun z : zariskiProd Y Z ↦
      (⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩ : Z)) :=
  fun j ↦ IsRegularFunction.coord (Sum.inr j)

/-- Pairing two regular maps `F : U → Y` and `G : U → Z` yields a regular map into
`zariskiProd Y Z`. -/
theorem IsRegularMap.sumElim_zariskiProd {τ μ : Type*} {U : Set (σ → K)} {Y : Set (τ → K)}
    {Z : Set (μ → K)} {F : U → Y} {G : U → Z} (hF : IsRegularMap F) (hG : IsRegularMap G) :
    IsRegularMap (fun x : U ↦
      (⟨Sum.elim (F x).val (G x).val, sumElim_mem_zariskiProd_iff.mpr ⟨(F x).property,
          (G x).property⟩⟩ :
        zariskiProd Y Z)) := fun k ↦ by
  cases k with | inl j => exact hF j | inr j => exact hG j

/-- Zariski-open cover locality for regular maps. -/
theorem IsRegularMap.of_zariskiOpenIn_cover {τ : Type*} {U : Set (σ → K)} {V : Set (τ → K)}
    {F : U → V} {ι : Sort*} {Uᵢ : ι → Set (σ → K)} (hU : ∀ i, IsZariskiOpenIn (Uᵢ i) U)
    (hcov : U ⊆ ⋃ i, Uᵢ i) (hF : ∀ i, IsRegularMap (F ∘ Set.inclusion (hU i).subset)) :
    IsRegularMap F := fun j ↦
  isRegularFunction_of_forall_isZariskiOpenIn hU hcov fun i ↦ hF i j

/-- Binary Zariski-open gluing for regular maps agreeing on the overlap. -/
theorem IsRegularMap.glue_zariskiOpenIn {τ : Type*} {U U₁ U₂ : Set (σ → K)} {V : Set (τ → K)}
    {F₁ : U₁ → V} {F₂ : U₂ → V} (hF₁ : IsRegularMap F₁) (hF₂ : IsRegularMap F₂)
    (hU₁ : IsZariskiOpenIn U₁ U) (hU₂ : IsZariskiOpenIn U₂ U) (hcov : U ⊆ U₁ ∪ U₂)
    (hagree : ∀ (x₁ : U₁) (x₂ : U₂), x₁.val = x₂.val → F₁ x₁ = F₂ x₂) :
    ∃ F : U → V, IsRegularMap F ∧
      (∀ x : U₁, F (Set.inclusion hU₁.subset x) = F₁ x) ∧
      (∀ x : U₂, F (Set.inclusion hU₂.subset x) = F₂ x) := by
  classical
  let F : U → V := fun x ↦
    if hx : x.val ∈ U₁ then F₁ ⟨x.val, hx⟩ else F₂ ⟨x.val, (hcov x.property).resolve_left hx⟩
  have hres₁ : ∀ x : U₁, F (Set.inclusion hU₁.subset x) = F₁ x := fun x ↦ by simp [F, x.property]
  have hres₂ : ∀ x : U₂, F (Set.inclusion hU₂.subset x) = F₂ x := fun x ↦ by
    dsimp [F]
    split_ifs with hx₁
    · exact hagree ⟨x.val, hx₁⟩ x rfl
    · rfl
  refine ⟨F, IsRegularMap.of_zariskiOpenIn_cover (Uᵢ := Bool.rec U₂ U₁)
    (Bool.rec hU₂ hU₁) (fun x hx ↦ (hcov hx).elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩)
      (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)) ?_, hres₁, hres₂⟩
  rintro (_ | _)
  · exact hF₂.congr fun x ↦ (hres₂ x).symm
  · exact hF₁.congr fun x ↦ (hres₁ x).symm

/-- Density uniqueness for regular functions: two regular functions on `Y` agreeing on a
Zariski-dense subset `U` of `Y` are equal everywhere on `Y`. -/
theorem IsRegularFunction.eq_of_eqOn_isZariskiDenseIn {U Y : Set (σ → K)} {f g : Y → K}
    (hf : IsRegularFunction f) (hg : IsRegularFunction g) (hUY : IsZariskiDenseIn U Y)
    (hEq : Set.EqOn f g (Subtype.val ⁻¹' U)) : f = g := by
  funext y
  obtain ⟨V₁, P₁, Q₁, ⟨W₁, hW₁, rfl⟩, hy₁, h₁⟩ := hf y
  obtain ⟨V₂, P₂, Q₂, ⟨W₂, hW₂, rfl⟩, hy₂, h₂⟩ := hg y
  obtain ⟨I, hI⟩ := isAlgebraicSet_iff.mp (hW₁.union hW₂)
  obtain ⟨R, hRI, hyR⟩ : ∃ R ∈ I, eval y.val R ≠ 0 := by
    by_contra hall; push Not at hall
    have hyZ : y.val ∈ zeroLocus K I := mem_zeroLocus_iff.mpr fun p hp ↦ by simpa using hall p hp
    rw [← hI] at hyZ
    exact hyZ.elim (fun h ↦ hy₁.2 h) (fun h ↦ hy₂.2 h)
  have hH_van : R * (P₁ * Q₂ - P₂ * Q₁) ∈ vanishingIdeal K U := by
    rw [mem_vanishingIdeal_iff]
    intro u hu
    rw [aeval_eq_eval, map_mul, map_sub, map_mul, map_mul]
    by_cases huW : u ∈ zeroLocus K I
    · simp [show eval u R = 0 by simpa using mem_zeroLocus_iff.mp huW R hRI]
    · have huY : u ∈ Y := hUY.subset hu
      rw [← hI] at huW
      obtain ⟨hq₁, hfu⟩ := h₁ ⟨u, huY⟩ ⟨huY, fun h ↦ huW (Or.inl h)⟩
      obtain ⟨hq₂, hgu⟩ := h₂ ⟨u, huY⟩ ⟨huY, fun h ↦ huW (Or.inr h)⟩
      have heq_u : f ⟨u, huY⟩ = g ⟨u, huY⟩ := hEq hu
      rw [hfu, hgu, div_eq_div_iff hq₁ hq₂] at heq_u
      rw [heq_u, sub_self, mul_zero]
  have hy_eval : eval y.val (R * (P₁ * Q₂ - P₂ * Q₁)) = 0 := by
    simpa using mem_vanishingIdeal_iff.mp ((isZariskiDenseIn_iff_vanishingIdeal.mp hUY).2 hH_van)
      y.val y.property
  rw [map_mul, map_sub, map_mul, map_mul, mul_eq_zero] at hy_eval
  obtain ⟨hq₁, hfy⟩ := h₁ y hy₁
  obtain ⟨hq₂, hgy⟩ := h₂ y hy₂
  rw [hfy, hgy, div_eq_div_iff hq₁ hq₂]
  exact sub_eq_zero.mp (hy_eval.resolve_left hyR)

/-- Density uniqueness for regular maps: two regular maps on `Y` agreeing on a Zariski-dense
subset `U` of `Y` are equal everywhere on `Y`. -/
theorem IsRegularMap.eq_of_eqOn_isZariskiDenseIn {τ : Type*} {U Y : Set (σ → K)}
    {V : Set (τ → K)} {F G : Y → V} (hF : IsRegularMap F) (hG : IsRegularMap G)
    (hUY : IsZariskiDenseIn U Y) (hEq : Set.EqOn F G (Subtype.val ⁻¹' U)) : F = G := by
  funext y; apply Subtype.ext; funext j
  exact congrFun ((hF j).eq_of_eqOn_isZariskiDenseIn (hG j) hUY
    fun x hx ↦ congrFun (congrArg Subtype.val (hEq hx)) j) y

end RegularFunctionsAndMapsCont

/-! ### 4. Main theorem on real regular functions and regular maps -/

section MainTheorem

/-! #### (a) Global single-fraction presentation -/

/-- Over a linearly ordered field with finitely many variables, every regular function admits a
global single-fraction representation `P / Q` with a sum-of-squares denominator `Q` nowhere
vanishing on `U`. -/
theorem IsRegularFunction.exists_eval_div_isSumSq {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {U : Set (σ → R)} {f : U → R}
    (hf : IsRegularFunction f) :
    ∃ P Q : MvPolynomial σ R, IsSumSq Q ∧ (∀ x : U, eval x.val Q ≠ 0) ∧
      ∀ x : U, f x = eval x.val P / eval x.val Q := by
  classical
  have hloc : ∀ x : U, ∃ P Q : MvPolynomial σ R,
      eval x.val Q ≠ 0 ∧ ∀ y : U, eval y.val Q * f y = eval y.val P := by
    intro x
    obtain ⟨V, P, Q, hV, hxV, hPQ⟩ := hf x
    obtain ⟨S, _, rfl⟩ := isZariskiOpenIn_iff_exists_isSumSq_eval_ne_zero.mp hV
    refine ⟨S * P, S * Q, by simp [hxV.2, (hPQ x hxV).1], fun y ↦ ?_⟩
    by_cases hyS : eval y.val S = 0
    · simp [hyS]
    · obtain ⟨hyQ, hfy⟩ := hPQ y ⟨y.property, hyS⟩
      simp only [map_mul, hfy]; field_simp [hyQ]
  choose P' Q' hQ'ne hQ'eq using hloc
  let I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range Q')
  obtain ⟨B, hB⟩ := IsNoetherian.noetherian I
  have hB_span : ∀ b : B, ∃ c : U →₀ MvPolynomial σ R, (c.sum fun x a ↦ a * Q' x) = b.val :=
    fun b ↦ Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp
      (show b.val ∈ I from hB ▸ Ideal.subset_span b.property)
  choose c hc using hB_span
  let S : Finset U := B.attach.biUnion fun b ↦ (c b).support
  have hpos : ∀ y : U, 0 < eval y.val (∑ x ∈ S, Q' x ^ 2) := by
    intro y
    have hnonzero : ∃ x ∈ S, eval y.val (Q' x) ≠ 0 := by
      by_contra hall; push Not at hall
      have hB0 : ∀ b ∈ B, eval y.val b = 0 := fun b hb ↦ by
        have hcb := hc ⟨b, hb⟩
        dsimp only at hcb
        rw [← hcb, Finsupp.sum, map_sum]
        exact Finset.sum_eq_zero fun x hx ↦ by
          rw [map_mul, hall x (Finset.mem_biUnion.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, hx⟩),
            mul_zero]
      have hyI : Q' y ∈ Ideal.span (B : Set (MvPolynomial σ R)) := by
        change Q' y ∈ Submodule.span (MvPolynomial σ R) (B : Set (MvPolynomial σ R))
        rw [hB]
        exact Ideal.subset_span ⟨y, rfl⟩
      exact hQ'ne y (Ideal.span_le (I := RingHom.ker (eval y.val)) |>.mpr (fun b hb ↦ hB0 b hb) hyI)
    obtain ⟨x₀, hx₀S, hx₀ne⟩ := hnonzero
    rw [map_sum]
    refine lt_of_lt_of_le (sq_pos_iff.mpr hx₀ne) ?_
    simpa only [map_pow] using
      Finset.single_le_sum (fun x _ ↦ sq_nonneg (eval y.val (Q' x))) hx₀S
  refine ⟨∑ x ∈ S, P' x * Q' x, ∑ x ∈ S, Q' x ^ 2, IsSumSq.sum_sq S Q',
    fun y ↦ (hpos y).ne', fun y ↦ ?_⟩
  refine eq_div_of_mul_eq (hpos y).ne' ?_
  simp only [map_sum, Finset.mul_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc
    f y * eval y.val (Q' x) ^ 2 = eval y.val (Q' x) * (eval y.val (Q' x) * f y) := by ring
    _ = eval y.val (Q' x) * eval y.val (P' x) := by rw [hQ'eq x y]
    _ = eval y.val (P' x) * eval y.val (Q' x) := by ring

/-- Equivalence form of `IsRegularFunction.exists_eval_div_isSumSq`. -/
theorem isRegularFunction_iff_exists_eval_div_isSumSq {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {U : Set (σ → R)} {f : U → R} :
    IsRegularFunction f ↔
      ∃ P Q : MvPolynomial σ R, IsSumSq Q ∧ (∀ x : U, eval x.val Q ≠ 0) ∧
        ∀ x : U, f x = eval x.val P / eval x.val Q :=
  ⟨IsRegularFunction.exists_eval_div_isSumSq, fun ⟨_, _, _, hQ, hf⟩ ↦
    (IsRegularFunction.div_mvPolynomial hQ).congr fun x ↦ (hf x).symm⟩

/-- Over a linearly ordered field with finitely many variables, `f : U → R` is regular iff it is
globally a single fraction `eval x P / eval x Q` with `Q` nowhere zero on `U`. -/
theorem isRegularFunction_iff_exists_eval_div {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {U : Set (σ → R)} {f : U → R} :
    IsRegularFunction f ↔
      ∃ P Q : MvPolynomial σ R, (∀ x : U, eval x.val Q ≠ 0) ∧
        ∀ x : U, f x = eval x.val P / eval x.val Q :=
  ⟨fun hf ↦ let ⟨P, Q, _, hQ, h⟩ := hf.exists_eval_div_isSumSq; ⟨P, Q, hQ, h⟩,
    fun ⟨_, _, hQ, hf⟩ ↦ (IsRegularFunction.div_mvPolynomial hQ).congr fun x ↦ (hf x).symm⟩

/-- Over a linearly ordered field with finite index types, any regular map admits a common
sum-of-squares denominator `Q` nowhere vanishing on `U`. -/
theorem IsRegularMap.exists_common_denominator_isSumSq {R σ τ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] [Finite τ] {U : Set (σ → R)} {V : Set (τ → R)}
    {F : U → V} (hF : IsRegularMap F) :
    ∃ (P : τ → MvPolynomial σ R) (Q : MvPolynomial σ R),
      IsSumSq Q ∧ (∀ x : U, eval x.val Q ≠ 0) ∧
        ∀ (x : U) (j : τ), (F x : τ → R) j = eval x.val (P j) / eval x.val Q := by
  classical
  have := Fintype.ofFinite τ
  choose P₀ Q₀ hQ₀ss hQ₀ne hF₀ using fun j : τ ↦ (hF j).exists_eval_div_isSumSq
  refine ⟨fun j ↦ P₀ j * ∏ k ∈ Finset.univ.erase j, Q₀ k, ∏ j : τ, Q₀ j,
    IsSumSq.prod fun j _ ↦ hQ₀ss j,
    fun x ↦ by rw [map_prod, Finset.prod_ne_zero_iff]; exact fun j _ ↦ hQ₀ne j x, fun x j ↦ ?_⟩
  have hrest : eval x.val (∏ k ∈ Finset.univ.erase j, Q₀ k) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]; exact fun k _ ↦ hQ₀ne k x
  have hsplit : (∏ k : τ, Q₀ k) = Q₀ j * ∏ k ∈ Finset.univ.erase j, Q₀ k :=
    (Finset.mul_prod_erase Finset.univ Q₀ (Finset.mem_univ j)).symm
  rw [hsplit, map_mul, map_mul, mul_div_mul_right _ _ hrest]
  exact hF₀ j x

/-- Over a linearly ordered field with finite index types, any regular map admits a single common
denominator `Q` nowhere vanishing on `U`. -/
theorem IsRegularMap.exists_common_denominator {R σ τ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] [Finite τ] {U : Set (σ → R)} {V : Set (τ → R)}
    {F : U → V} (hF : IsRegularMap F) :
    ∃ (P : τ → MvPolynomial σ R) (Q : MvPolynomial σ R),
      (∀ x : U, eval x.val Q ≠ 0) ∧
        ∀ (x : U) (j : τ), (F x : τ → R) j = eval x.val (P j) / eval x.val Q :=
  let ⟨P, Q, _, hQ, hF'⟩ := hF.exists_common_denominator_isSumSq; ⟨P, Q, hQ, hF'⟩

/-- Equivalence characterization of regular maps via a common denominator. -/
theorem isRegularMap_iff_exists_common_denominator {R σ τ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] [Finite τ] {U : Set (σ → R)} {V : Set (τ → R)}
    {F : U → V} :
    IsRegularMap F ↔
      ∃ (P : τ → MvPolynomial σ R) (Q : MvPolynomial σ R),
        (∀ x : U, eval x.val Q ≠ 0) ∧
          ∀ (x : U) (j : τ), (F x : τ → R) j = eval x.val (P j) / eval x.val Q :=
  ⟨IsRegularMap.exists_common_denominator, fun ⟨_, _, hQ, hF⟩ j ↦
    (IsRegularFunction.div_mvPolynomial hQ).congr fun x ↦ (hF x j).symm⟩

/-! #### (b) Global extension from algebraic sets -/

/-- Every regular function on an algebraic set `Z ⊆ σ → R` extends to a global regular function
on `univ : Set (σ → R)`. -/
theorem IsAlgebraicSet.exists_regular_extension_function {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {Z : Set (σ → R)} (hZ : IsAlgebraicSet R Z)
    {f : Z → R} (hf : IsRegularFunction f) :
    ∃ g : ↥(univ : Set (σ → R)) → R,
      IsRegularFunction g ∧ ∀ x : Z, g ⟨x.val, mem_univ x.val⟩ = f x := by
  obtain ⟨P_Z, hPZ_ss, hZeq⟩ := isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero.mp hZ
  obtain ⟨P, Q, _, hQne, hf_eq⟩ := hf.exists_eval_div_isSumSq
  have hdenom : ∀ x : (univ : Set (σ → R)), eval x.val (Q ^ 2 + P_Z) ≠ 0 := by
    intro x h0
    rw [map_add, map_pow] at h0
    have hpz : 0 ≤ eval x.val P_Z := isSumSq_eval_nonneg hPZ_ss x.val
    have hsq : 0 ≤ eval x.val Q ^ 2 := sq_nonneg _
    exact hQne ⟨x.val, hZeq ▸ (by linarith : eval x.val P_Z = 0)⟩
      (sq_eq_zero_iff.mp (by linarith : eval x.val Q ^ 2 = 0))
  refine ⟨fun x ↦ eval x.val (P * Q) / eval x.val (Q ^ 2 + P_Z),
    IsRegularFunction.div_mvPolynomial hdenom, fun x ↦ ?_⟩
  simp only [map_mul, map_add, map_pow, show eval x.val P_Z =
      0 from hZeq ▸ x.property, add_zero, hf_eq x]
  rw [sq, mul_div_mul_right _ _ (hQne x)]

/-- Every regular map from an algebraic set `Z ⊆ σ → R` into `T ⊆ τ → R` extends to a global
regular map `univ → univ` into the ambient space `τ → R`. -/
theorem IsAlgebraicSet.exists_regular_extension_map {R σ τ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {Z : Set (σ → R)} (hZ : IsAlgebraicSet R Z)
    {T : Set (τ → R)} {F : Z → T} (hF : IsRegularMap F) :
    ∃ G : ↥(univ : Set (σ → R)) → ↥(univ : Set (τ → R)),
      IsRegularMap G ∧ ∀ x : Z, (G ⟨x.val, mem_univ x.val⟩ : τ → R) = (F x : τ → R) := by
  choose g hg hgeq using fun j : τ ↦ hZ.exists_regular_extension_function (hF j)
  exact ⟨fun x ↦ ⟨fun j ↦ g j x, mem_univ _⟩, fun j ↦ hg j,
    fun x ↦ funext fun j ↦ hgeq j x⟩

/-! #### (c) Gluing across disjoint algebraic sets -/

/-- Any map on a union `A ∪ B` of two disjoint algebraic sets whose restrictions to `A` and `B`
are regular is itself regular. -/
theorem IsAlgebraicSet.isRegularMap_piecewise_union_of_disjoint {K σ τ : Type*} [Field K]
    {A B : Set (σ → K)} (hA : IsAlgebraicSet K A) (hB : IsAlgebraicSet K B)
    (hAB : Disjoint A B) {T : Set (τ → K)} {FA : A → T} {FB : B → T}
    (hFA : IsRegularMap FA) (hFB : IsRegularMap FB) {F : ↑(A ∪ B) → T}
    (hF_left : ∀ x : A, F ⟨x.val, Or.inl x.property⟩ = FA x)
    (hF_right : ∀ x : B, F ⟨x.val, Or.inr x.property⟩ = FB x) : IsRegularMap F := by
  have hAopen : IsZariskiOpenIn A (A ∪ B) :=
    ⟨B, hB, by rw [union_sdiff_right, hAB.sdiff_eq_left]⟩
  have hBopen : IsZariskiOpenIn B (A ∪ B) :=
    ⟨A, hA, by rw [union_sdiff_left, hAB.symm.sdiff_eq_left]⟩
  refine IsRegularMap.of_zariskiOpenIn_cover (Uᵢ := Bool.rec B A) (Bool.rec hBopen hAopen)
    (fun _ hx ↦ hx.elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩) (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)) ?_
  rintro (_ | _)
  · exact hFB.congr fun x ↦ (hF_right x).symm
  · exact hFA.congr fun x ↦ (hF_left x).symm

/-- Existence form of piecewise regular gluing across two disjoint algebraic sets. -/
theorem IsAlgebraicSet.exists_isRegularMap_union_of_disjoint {K σ τ : Type*} [Field K]
    {A B : Set (σ → K)} (hA : IsAlgebraicSet K A) (hB : IsAlgebraicSet K B)
    (hAB : Disjoint A B) {T : Set (τ → K)} {FA : A → T} {FB : B → T}
    (hFA : IsRegularMap FA) (hFB : IsRegularMap FB) :
    ∃ F : ↑(A ∪ B) → T, IsRegularMap F ∧
      (∀ x : A, F ⟨x.val, Or.inl x.property⟩ = FA x) ∧
          (∀ x : B, F ⟨x.val, Or.inr x.property⟩ = FB x) := by
  classical
  let F : ↑(A ∪ B) → T := fun x ↦
    if hx : x.val ∈ A then FA ⟨x.val, hx⟩ else FB ⟨x.val, x.property.resolve_left hx⟩
  have hleft : ∀ x : A, F ⟨x.val, Or.inl x.property⟩ = FA x := fun x ↦ by simp [F, x.property]
  have hright : ∀ x : B, F ⟨x.val, Or.inr x.property⟩ = FB x := fun x ↦ by
    simp [F, hAB.notMem_of_mem_right x.property]
  exact ⟨F, hA.isRegularMap_piecewise_union_of_disjoint hB hAB hFA hFB hleft hright, hleft, hright⟩

/-! #### (d) Composition, Zariski continuity, Euclidean continuity, and real-analyticity -/

/-- Pullback of any multivariate polynomial along a regular map is a regular function. -/
theorem IsRegularMap.comp_mvPolynomial {K σ τ : Type*} [Field K] {U : Set (σ → K)}
    {V : Set (τ → K)} {F : U → V} (hF : IsRegularMap F) (p : MvPolynomial τ K) :
    IsRegularFunction (fun x : U ↦ eval (F x : τ → K) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using IsRegularFunction.const c
  | add _ _ hp hq => exact (hp.add hq).congr fun _ ↦ (map_add _ _ _).symm
  | mul_X _ j hp => exact (hp.mul (hF j)).congr fun _ ↦ by simp

private lemma exists_isZariskiOpenIn_mvPolynomial_ne_zero {K σ τ : Type*} [Field K]
    {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V} (hF : IsRegularMap F)
    {I : Ideal (MvPolynomial τ K)} {x₀ : U} (hx₀ : (F x₀ : τ → K) ∉ zeroLocus K I) :
    ∃ U₀ : Set (σ → K), IsZariskiOpenIn U₀ U ∧ x₀.val ∈ U₀ ∧
      ∀ y : U, y.val ∈ U₀ → (F y : τ → K) ∉ zeroLocus K I := by
  obtain ⟨H, hHI, hx₀H⟩ : ∃ H ∈ I, eval (F x₀ : τ → K) H ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx₀ (mem_zeroLocus_iff.mpr fun p hp ↦ by simpa using hall p hp)
  obtain ⟨U_H, P_H, Q_H, hUH, hx₀UH, hPQ_H⟩ := (hF.comp_mvPolynomial H) x₀
  refine ⟨U_H ∩ (U \ zeroLocus K (Ideal.span {P_H})),
    hUH.inter ⟨zeroLocus K (Ideal.span {P_H}), IsAlgebraicSet.zeroLocus _, rfl⟩,
    ⟨hx₀UH, x₀.property, fun hx₀Z ↦ ?_⟩, fun y hy hyZ ↦ ?_⟩
  · have hx₀PH : eval x₀.val P_H = 0 := by
      simpa using mem_zeroLocus_iff.mp hx₀Z P_H (Ideal.subset_span (mem_singleton P_H))
    obtain ⟨_, hfx₀⟩ := hPQ_H x₀ hx₀UH
    rw [hx₀PH, zero_div] at hfx₀
    exact hx₀H hfx₀
  · have hyH : eval (F y : τ → K) H = 0 := by simpa using mem_zeroLocus_iff.mp hyZ H hHI
    obtain ⟨hqH, hfyH⟩ := hPQ_H y hy.1
    dsimp only at hfyH
    rw [hyH] at hfyH
    have hyPH : eval y.val P_H = 0 := (div_eq_zero_iff.mp hfyH.symm).resolve_right hqH
    exact hy.2.2 (mem_zeroLocus_iff.mpr fun p hp ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hyPH])

/-- Pullback of a regular function along a regular map is a regular function. -/
theorem IsRegularFunction.comp_isRegularMap {K σ τ : Type*} [Field K] {U : Set (σ → K)}
    {V : Set (τ → K)} {f : V → K} {F : U → V} (hf : IsRegularFunction f)
    (hF : IsRegularMap F) : IsRegularFunction (f ∘ F) := by
  intro x₀
  obtain ⟨V', P_V, Q_V, ⟨W, hW, rfl⟩, hx₀V', hPQ_V⟩ := hf (F x₀)
  obtain ⟨I, rfl⟩ := isAlgebraicSet_iff.mp hW
  obtain ⟨U₁, hU₁, hx₀U₁, hnotZ⟩ := exists_isZariskiOpenIn_mvPolynomial_ne_zero hF hx₀V'.2
  have hV'mem : ∀ y : U, y.val ∈ U₁ → (F y : τ → K) ∈ V \ zeroLocus K I :=
    fun y hy ↦ ⟨(F y).property, hnotZ y hy⟩
  have hdiv : IsRegularFunction
      ((fun x : U ↦ eval (F x : τ → K) P_V) ∘ Set.inclusion hU₁.subset /
        ((fun x : U ↦ eval (F x : τ → K) Q_V) ∘ Set.inclusion hU₁.subset)) :=
    ((hF.comp_mvPolynomial P_V).restrict hU₁.subset).div
      ((hF.comp_mvPolynomial Q_V).restrict hU₁.subset)
      fun y ↦ (hPQ_V (F (Set.inclusion hU₁.subset y)) (hV'mem _ y.property)).1
  obtain ⟨U₂, P, Q, hU₂, hx₀U₂, hPQ⟩ := hdiv ⟨x₀.val, hx₀U₁⟩
  refine ⟨U₂, P, Q, hU₂.trans hU₁, hx₀U₂, fun y hyU₂ ↦ ?_⟩
  have hyU₁ : y.val ∈ U₁ := hU₂.subset hyU₂
  obtain ⟨hq, heq⟩ := hPQ ⟨y.val, hyU₁⟩ hyU₂
  exact ⟨hq, heq ▸ (hPQ_V (F y) (hV'mem y hyU₁)).2⟩

/-- Regular maps are closed under composition. -/
theorem IsRegularMap.comp {K σ τ μ : Type*} [Field K] {U : Set (σ → K)} {V : Set (τ → K)}
    {W : Set (μ → K)} {G : V → W} {F : U → V} (hG : IsRegularMap G) (hF : IsRegularMap F) :
    IsRegularMap (G ∘ F) := fun k ↦ (hG k).comp_isRegularMap hF

/-- Preimages of Zariski-open subsets under regular maps are Zariski-open. -/
theorem IsRegularMap.preimage_isZariskiOpenIn {K σ τ : Type*} [Field K] {U : Set (σ → K)}
    {V : Set (τ → K)} {F : U → V} (hF : IsRegularMap F) {V' : Set (τ → K)}
    (hV' : IsZariskiOpenIn V' V) :
    IsZariskiOpenIn (Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' V'))) U := by
  obtain ⟨W, hW, rfl⟩ := hV'
  obtain ⟨I, rfl⟩ := isAlgebraicSet_iff.mp hW
  have hpiece : ∀ x₀ : {x : U // (F x : τ → K) ∈ V \ zeroLocus K I},
      ∃ U₀ : Set (σ → K), IsZariskiOpenIn U₀ U ∧ x₀.val.val ∈ U₀ ∧
        U₀ ⊆ Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V \ zeroLocus K I))) := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨U₀, hU₀, hx₀U₀, hnotZ⟩ := exists_isZariskiOpenIn_mvPolynomial_ne_zero hF hx₀.2
    exact ⟨U₀, hU₀, hx₀U₀, fun y hy ↦
      ⟨⟨y, hU₀.subset hy⟩, ⟨(F ⟨y, hU₀.subset hy⟩).property, hnotZ ⟨y, hU₀.subset hy⟩ hy⟩, rfl⟩⟩
  choose U₀ hU₀ hx₀U₀ hsub using hpiece
  have heq : Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V \ zeroLocus K I))) = ⋃ x₀, U₀ x₀ := by
    refine subset_antisymm ?_ (iUnion_subset hsub)
    rintro _ ⟨x₀, hx₀, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, hx₀U₀ ⟨x₀, hx₀⟩⟩
  rw [heq]
  exact IsZariskiOpenIn.iUnion hU₀

/-- Every regular map is continuous with respect to the induced Zariski subspace topologies. -/
theorem IsRegularMap.continuous_zariskiTopology {K σ τ : Type*} [Field K] {U : Set (σ → K)}
    {V : Set (τ → K)} {F : U → V} (hF : IsRegularMap F) :
    @Continuous U V
      (TopologicalSpace.induced Subtype.val (zariskiTopology K σ))
      (TopologicalSpace.induced Subtype.val (zariskiTopology K τ)) F := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := zariskiTopology K τ
  rw [continuous_def]
  intro W_V hW_V
  obtain ⟨Ω, hΩ, hpre⟩ := isOpen_induced_iff.mp hW_V
  have hVΩ : IsZariskiOpenIn (V ∩ Ω) V :=
    isZariskiOpenIn_iff_exists_isOpen_zariskiTopology.mpr ⟨Ω, hΩ, rfl⟩
  have hpre_open := (isZariskiOpenIn_iff_isOpen_zariskiTopology.mp
    (hF.preimage_isZariskiOpenIn hVΩ)).2
  have hpre_eq : (Subtype.val : U → (σ → K)) ⁻¹'
      (Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V ∩ Ω)))) = F ⁻¹' W_V := by
    ext x; simp [← hpre]
  rwa [hpre_eq] at hpre_open

/-- Over a `T1` topological division ring, every regular function is continuous for the Euclidean
subspace topology on its domain. -/
theorem IsRegularFunction.continuous {K σ : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] {U : Set (σ → K)} {f : U → K}
    (hf : IsRegularFunction f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨V, P, Q, hV, hx₀V, hPQ⟩ := hf x₀
  have hcont : ContinuousAt (fun y : U ↦ eval y.val P / eval y.val Q) x₀ :=
    ((continuous_eval P).comp continuous_subtypeVal).continuousAt.div
      ((continuous_eval Q).comp continuous_subtypeVal).continuousAt (hPQ x₀ hx₀V).1
  exact hcont.congr
    (Eventually.mono (hV.isOpen_preimage_val.mem_nhds hx₀V) fun y hy ↦ (hPQ y hy).2.symm)

/-- Over a `T1` topological division ring, every regular map is continuous for the Euclidean
subspace topologies. -/
theorem IsRegularMap.continuous {K σ τ : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) : Continuous F :=
  continuous_induced_rng.2 (continuous_pi fun j ↦ (hF j).continuous)

/-- On an open subset `U ⊆ σ → ℝ` (`[Fintype σ]`), the zero extension of any regular function
`f : U → ℝ` is real-analytic on `U`. -/
theorem IsRegularFunction.analyticOnNhd {σ : Type*} [Fintype σ] {U : Set (σ → ℝ)}
    {f : U → ℝ} (hf : IsRegularFunction f) (hU : IsOpen U) :
    AnalyticOnNhd ℝ (Function.extend Subtype.val f 0) U := by
  intro x₀ hx₀
  obtain ⟨V, P, Q, hV, hx₀V, hPQ⟩ := hf ⟨x₀, hx₀⟩
  obtain ⟨Ω, hΩ, rfl⟩ := hV.exists_isOpen_inter
  have han : AnalyticAt ℝ (fun y : σ → ℝ ↦ eval y P / eval y Q) x₀ :=
    (AnalyticOnNhd.eval_mvPolynomial P x₀ (mem_univ x₀)).div
      (AnalyticOnNhd.eval_mvPolynomial Q x₀ (mem_univ x₀)) (hPQ ⟨x₀, hx₀⟩ hx₀V).1
  refine han.congr (Eventually.mono ((hU.inter hΩ).mem_nhds hx₀V) fun y hy ↦ ?_)
  rw [Subtype.val_injective.extend_apply f 0 ⟨y, hy.1⟩, (hPQ ⟨y, hy.1⟩ hy).2]

/-- Ambient-function form of `IsRegularFunction.analyticOnNhd`: any `g : (σ → ℝ) → ℝ` regular on
an open set `U` is real-analytic on `U`. -/
theorem IsRegularFunction.analyticOnNhd_ambient {σ : Type*} [Fintype σ] {U : Set (σ → ℝ)}
    {g : (σ → ℝ) → ℝ} (hg : IsRegularFunction (fun x : U ↦ g x.val)) (hU : IsOpen U) :
    AnalyticOnNhd ℝ g U :=
  (hg.analyticOnNhd hU).congr hU
    fun x hx ↦ Subtype.val_injective.extend_apply (fun y : U ↦ g y.val) 0 ⟨x, hx⟩

/-- On an open subset `U ⊆ σ → ℝ` (`[Fintype σ]`, `[Fintype τ]`), the zero extension of any
regular map `F : U → V` is real-analytic on `U`. -/
theorem IsRegularMap.analyticOnNhd {σ τ : Type*} [Fintype σ] [Fintype τ] {U : Set (σ → ℝ)}
    {V : Set (τ → ℝ)} {F : U → V} (hF : IsRegularMap F) (hU : IsOpen U) :
    AnalyticOnNhd ℝ (Function.extend Subtype.val (fun x : U ↦ (F x : τ → ℝ)) 0) U := by
  rw [analyticOnNhd_pi_iff]
  intro j
  refine ((hF j).analyticOnNhd hU).congr hU fun x hx ↦ ?_
  have h1 : Function.extend Subtype.val (fun y : U ↦ (F y : τ → ℝ) j) 0 x =
      (F ⟨x, hx⟩ : τ → ℝ) j :=
    Subtype.val_injective.extend_apply (fun y : U ↦ (F y : τ → ℝ) j) 0 ⟨x, hx⟩
  have h2 : Function.extend Subtype.val (fun y : U ↦ (F y : τ → ℝ)) 0 x j =
      (F ⟨x, hx⟩ : τ → ℝ) j :=
    congrFun (Subtype.val_injective.extend_apply (fun y : U ↦ (F y : τ → ℝ)) 0 ⟨x, hx⟩) j
  rw [h1, h2]

/-- Ambient-function form of `IsRegularMap.analyticOnNhd`: any ambient map
`G : (σ → ℝ) → (τ → ℝ)` mapping open `U` into `V` regularly is real-analytic on `U`. -/
theorem IsRegularMap.analyticOnNhd_ambient {σ τ : Type*} [Fintype σ] [Fintype τ]
    {U : Set (σ → ℝ)} {V : Set (τ → ℝ)} {G : (σ → ℝ) → (τ → ℝ)} (hG : ∀ x ∈ U, G x ∈ V)
    (hreg : IsRegularMap (fun x : U ↦ (⟨G x.val, hG x.val x.property⟩ : V))) (hU : IsOpen U) :
    AnalyticOnNhd ℝ G U :=
  (hreg.analyticOnNhd hU).congr hU fun x hx ↦
    Subtype.val_injective.extend_apply (fun y : U ↦
        (⟨G y.val, hG y.val y.property⟩ : V).val) 0 ⟨x, hx⟩

/-! #### (e) Separation / non-regularity witnesses -/

/-- Continuity of `x ↦ |x 0|` on `univ : Set (Fin 1 → ℝ)`. -/
theorem continuous_abs_fin_one :
    Continuous (fun x : (univ : Set (Fin 1 → ℝ)) ↦ |x.val 0|) :=
  ((continuous_apply 0).comp continuous_subtypeVal).abs

/-- Separation witness on `ℝ¹`: `x ↦ |x 0|` is continuous on `univ`, yet not regular. -/
theorem not_isRegularFunction_abs_fin_one :
    ¬ IsRegularFunction (fun x : (univ : Set (Fin 1 → ℝ)) ↦ |x.val 0|) := by
  intro hf
  have han := IsRegularFunction.analyticOnNhd_ambient (g := fun x : Fin 1 → ℝ ↦ |x 0|) hf
    isOpen_univ
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have habs : AnalyticOnNhd ℝ (abs : ℝ → ℝ) univ :=
    fun t _ ↦ (han (L t) (mem_univ _)).comp (L.analyticAt t)
  have heqOn := habs.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_univ
    (mem_univ (1 : ℝ)) (Eventually.mono (Ioi_mem_nhds one_pos) fun _ ht ↦ abs_of_pos ht)
  have hneg := heqOn (mem_univ (-1 : ℝ))
  norm_num at hneg

/-- Negative `[Nontrivial]` witness for `IsRegularMap`: `x ↦ (fun _ : Fin 1 ↦ |x.1 0|)` is not a
regular map. -/
theorem not_isRegularMap_abs_fin_one :
    ¬ IsRegularMap (fun x : (univ : Set (Fin 1 → ℝ)) ↦
      (⟨fun _ : Fin 1 ↦ |x.val 0|, mem_univ _⟩ : (univ : Set (Fin 1 → ℝ)))) :=
  fun h ↦ not_isRegularFunction_abs_fin_one (h 0)

/-- Continuity of `u ↦ |u 0|` on `TauCeti.unitSphereLocus 1`. -/
theorem continuous_abs_zero_unitSphereLocus_one :
    Continuous (fun u : TauCeti.unitSphereLocus 1 ↦ |u.val 0|) :=
  ((continuous_apply 0).comp continuous_subtypeVal).abs

/-- Separation witness on `S¹`: the coordinate absolute-value function `u ↦ |u 0|` is continuous
on `TauCeti.unitSphereLocus 1`, yet not regular. -/
theorem not_isRegularFunction_abs_zero_unitSphereLocus_one :
    ¬ IsRegularFunction (fun u : TauCeti.unitSphereLocus 1 ↦ |u.val 0|) := by
  intro hf
  let γ : ↥(univ : Set (Fin 1 → ℝ)) → TauCeti.unitSphereLocus 1 :=
    fun x ↦ ⟨TauCeti.stereoNorthInv 1 x.val, TauCeti.stereoNorthInv_mem_unitSphereLocus 1 x.val⟩
  have hdenom : ∀ x : (univ : Set (Fin 1 → ℝ)),
      eval x.val (X 0 ^ 2 + C 4 : MvPolynomial (Fin 1) ℝ) ≠ 0 := fun x ↦ by
    simp only [map_add, map_pow, eval_X, eval_C]; positivity
  have hγ : IsRegularMap γ := fun j ↦ by
    fin_cases j
    · exact (IsRegularFunction.div_mvPolynomial (P := X 0 ^ 2 - C 4) hdenom).congr
        fun x ↦ by simp [γ, TauCeti.stereoNorthInv_zero]
    · exact (IsRegularFunction.div_mvPolynomial (P := C 4 * X 0) hdenom).congr fun x ↦ by
        change _ = TauCeti.stereoNorthInv 1 x.val (Fin.succ 0)
        rw [TauCeti.stereoNorthInv_succ]; simp
  have hmul : IsRegularFunction (fun x : (univ : Set (Fin 1 → ℝ)) ↦ |x.val 0 ^ 2 - 4|) :=
    ((hf.comp_isRegularMap hγ).mul (IsRegularFunction.eval_mvPolynomial (X 0 ^ 2 + C 4))).congr
      fun x ↦ by
        have hpos : 0 < x.val 0 ^ 2 + 4 := by positivity
        simp [γ, TauCeti.stereoNorthInv_zero, abs_div, abs_of_pos hpos, hpos.ne']
  have han := IsRegularFunction.analyticOnNhd_ambient (g := fun x : Fin 1 → ℝ ↦ |x 0 ^ 2 - 4|)
    hmul isOpen_univ
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have h1d : AnalyticOnNhd ℝ (fun t : ℝ ↦ |t ^ 2 - 4|) univ :=
    fun t _ ↦ (han (L t) (mem_univ _)).comp (L.analyticAt t)
  have hpoly : AnalyticOnNhd ℝ (fun t : ℝ ↦ (4 : ℝ) - t ^ 2) univ :=
    analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)
  have heqOn := h1d.eqOn_of_preconnected_of_eventuallyEq hpoly isPreconnected_univ
    (mem_univ (0 : ℝ))
    (Eventually.mono (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun t ht ↦ by dsimp only; rw [abs_of_neg (by nlinarith [ht.1, ht.2] : t ^ 2 - 4 < 0)]; ring)
  have h3 := heqOn (mem_univ (3 : ℝ))
  norm_num at h3

end MainTheorem

end MvPolynomial
