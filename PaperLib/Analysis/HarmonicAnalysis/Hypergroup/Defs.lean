module

public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Locally Compact Hypergroups and Translation Operators

This module defines the Jewett / Bloom–Heyer typeclasses `Hypergroup` and `CommHypergroup` for
locally compact Hausdorff Borel hypergroups, develops the convolution evaluation and continuous
translation operator API on `C(X, ℂ)` with the compact-open topology, and constructs the canonical
locally compact abelian (LCA) group realization along with concrete real-line witnesses.

## Main declarations

* `Hypergroup`, `CommHypergroup`: locally compact Hausdorff Borel hypergroups and commutative
  hypergroups equipped with identity element `idElem`, continuous involution `inv`, and compactly
  supported probability convolution `conv : X → X → MeasureTheory.ProbabilityMeasure X`.
* `Hypergroup.integrable_of_continuous`: every continuous map `h : C(X, ℂ)` is integrable against
  `conv x y`.
* `Hypergroup.convEval`: convolution pairing `(h, x, y) ↦ ∫ t, h t ∂(conv x y : Measure X)` with
  unit, algebraic linearity, associativity, commutativity, and norm-bound APIs.
* `Hypergroup.translate`, `Hypergroup.translateLinearMap`, `Hypergroup.translateCLM`:
  translation operators on `C(X, ℂ)`, continuous in the compact-open topology via
  `PaperLib.ContinuousMap.withSeminorms_compactSeminorm`, with `Hypergroup.translateCLM_idElem`,
  `Hypergroup.translateCLM_comm`, `Hypergroup.convEval_translate`,
  `Hypergroup.continuous_translate`, `Hypergroup.translate_continuous_of_tendsto`, and
  `Hypergroup.continuous_translate_prod`.
* `Hypergroup.lcaCommHypergroup`, `Hypergroup.instCommHypergroupReal`,
  `Hypergroup.convEval_lcaCommHypergroup`, `Hypergroup.exists_nontrivial_commHypergroup`,
  `Hypergroup.not_hypergroup_nonAssoc`: canonical LCA group realization via Dirac convolution,
  real-line evaluation witness, and non-associative separation counterexample on `ℝ`.

## References

* Żywilla Fechner, Eszter Gselmann, László Székelyhidi, *Moment functions and exponential
  monomials on commutative hypergroups*, arXiv:2104.14295 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace PaperLib

/-- A locally compact Hausdorff Borel hypergroup in the sense of Jewett and Bloom–Heyer, equipped
with a distinguished identity element `idElem`, a continuous involutive inversion `inv`, and an
associative, weakly continuous, compactly supported probability convolution `conv`. -/
class Hypergroup (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] where
  /-- The identity element of the hypergroup. -/
  idElem : X
  /-- The hypergroup involution map. -/
  inv : X → X
  /-- Convolution of two point masses as a Borel probability measure. -/
  conv : X → X → MeasureTheory.ProbabilityMeasure X
  /-- Continuity of the hypergroup involution. -/
  continuous_inv : Continuous inv
  /-- The involution is self-inverse. -/
  inv_inv : ∀ x : X, inv (inv x) = x
  /-- The identity element is fixed by the involution. -/
  inv_idElem : inv idElem = idElem
  /-- Left unit law for convolution with the identity element. -/
  conv_idElem_left :
    ∀ x : X, (conv idElem x : MeasureTheory.Measure X) = MeasureTheory.Measure.dirac x
  /-- Right unit law for convolution with the identity element. -/
  conv_idElem_right :
    ∀ x : X, (conv x idElem : MeasureTheory.Measure X) = MeasureTheory.Measure.dirac x
  /-- Every point-mass convolution has compact topological support. -/
  isCompact_support_conv : ∀ x y : X, IsCompact ((conv x y : MeasureTheory.Measure X).support)
  /-- The topological support of each point-mass convolution has full measure. -/
  ae_mem_support_conv :
    ∀ x y : X, ∀ᵐ t ∂(conv x y : MeasureTheory.Measure X),
      t ∈ (conv x y : MeasureTheory.Measure X).support
  /-- Jointly compact subsets produce uniformly compactly supported convolutions. -/
  support_conv_compact_subset :
    ∀ K L : Set X, IsCompact K → IsCompact L →
      ∃ M : Set X, IsCompact M ∧
        ∀ x ∈ K, ∀ y ∈ L, (conv x y : MeasureTheory.Measure X).support ⊆ M
  /-- Weak continuity of convolution against every continuous function. -/
  continuous_integral_conv :
    ∀ h : C(X, ℂ),
      Continuous (fun p : X × X ↦ ∫ t, h t ∂(conv p.1 p.2 : MeasureTheory.Measure X))
  /-- Associativity of convolution in integral form. -/
  conv_assoc_integral :
    ∀ (h : C(X, ℂ)) (x y z : X),
      ∫ t, (∫ u, h u ∂(conv t z : MeasureTheory.Measure X))
          ∂(conv x y : MeasureTheory.Measure X) =
        ∫ s, (∫ u, h u ∂(conv x s : MeasureTheory.Measure X))
          ∂(conv y z : MeasureTheory.Measure X)
  /-- Anti-involution law for convolution under `inv`. -/
  conv_inv :
    ∀ x y : X,
      (conv (inv x) (inv y) : MeasureTheory.Measure X) =
        (conv y x : MeasureTheory.Measure X).map inv
  /-- Identity support characterization: `idElem ∈ supp(δ_x * δ_{y⁻})` iff `x = y`. -/
  idElem_mem_support_conv_iff :
    ∀ x y : X, idElem ∈ (conv x (inv y) : MeasureTheory.Measure X).support ↔ x = y

attribute [simp, grind =] Hypergroup.inv_inv Hypergroup.inv_idElem
  Hypergroup.conv_idElem_left Hypergroup.conv_idElem_right
  Hypergroup.idElem_mem_support_conv_iff
attribute [fun_prop] Hypergroup.continuous_inv

/-- A commutative locally compact hypergroup: a `Hypergroup` whose point-mass convolution is
symmetric. -/
class CommHypergroup (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] extends Hypergroup X where
  /-- Symmetry of point-mass convolution. -/
  conv_comm : ∀ x y : X, conv x y = conv y x

namespace Hypergroup

/-! ### Involution, integrability, and convolution evaluation -/

section ConvEval

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Hypergroup X]

/-- The involution `Hypergroup.inv` is injective. -/
theorem inv_injective : Function.Injective (inv : X → X) :=
  Function.Involutive.injective inv_inv

/-- The involution `Hypergroup.inv` is surjective. -/
theorem inv_surjective : Function.Surjective (inv : X → X) :=
  Function.Involutive.surjective inv_inv

/-- The involution `Hypergroup.inv` is bijective. -/
theorem inv_bijective : Function.Bijective (inv : X → X) :=
  ⟨inv_injective, inv_surjective⟩

/-- Involution equation equivalence: `inv x = y ↔ x = inv y`. -/
theorem inv_eq_iff (x y : X) : (inv x = y) ↔ (x = inv y) :=
  ⟨fun h ↦ by rw [← h, inv_inv], fun h ↦ by rw [h, inv_inv]⟩

@[simp, grind =]
theorem inv_inj (x y : X) : (inv x = inv y) ↔ (x = y) :=
  inv_injective.eq_iff

@[simp, grind =]
theorem inv_eq_idElem_iff (x : X) : (inv x = idElem) ↔ (x = idElem) := by
  rw [inv_eq_iff, inv_idElem]

/-- The identity element always belongs to the support of `conv x (inv x)`. -/
theorem idElem_mem_support_conv_self (x : X) :
    idElem ∈ (conv x (inv x) : Measure X).support :=
  (idElem_mem_support_conv_iff x x).mpr rfl

/-- Variant of `idElem_mem_support_conv_iff` with the involution in the first slot. -/
@[simp, grind =]
theorem idElem_mem_support_inv_conv_iff (x y : X) :
    idElem ∈ (conv (inv x) y : Measure X).support ↔ x = y := by
  have h := idElem_mem_support_conv_iff (inv x) (inv y)
  simpa [inv_inv, inv_inj] using h

/-- Every continuous complex-valued map on a locally compact hypergroup is integrable against each
point-mass convolution `conv x y`, because the support of `conv x y` is compact and conull. -/
theorem integrable_of_continuous (h : C(X, ℂ)) (x y : X) :
    Integrable h (conv x y : Measure X) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_support_conv x y).exists_bound_of_continuousOn h.continuous.continuousOn
  exact Integrable.of_bound h.continuous.aestronglyMeasurable C
    ((ae_mem_support_conv x y).mono fun t ht ↦ hC t ht)

/-- Convolution evaluation of a continuous function `h : C(X, ℂ)` at `(x, y)`, defined as the
Bochner integral `∫ t, h t ∂(conv x y : Measure X)`. -/
@[expose] noncomputable def convEval (h : C(X, ℂ)) (x y : X) : ℂ :=
  ∫ t, h t ∂(conv x y : Measure X)

/-- Definitional unfolding of `Hypergroup.convEval`. -/
theorem convEval_def (h : C(X, ℂ)) (x y : X) :
    convEval h x y = ∫ t, h t ∂(conv x y : Measure X) := rfl

@[simp, grind =]
theorem convEval_idElem_left (h : C(X, ℂ)) (x : X) :
    convEval h idElem x = h x := by
  rw [convEval_def, conv_idElem_left, integral_dirac]

@[simp, grind =]
theorem convEval_idElem_right (h : C(X, ℂ)) (x : X) :
    convEval h x idElem = h x := by
  rw [convEval_def, conv_idElem_right, integral_dirac]

@[simp, grind =]
theorem convEval_zero (x y : X) : convEval (0 : C(X, ℂ)) x y = 0 := by
  simp [convEval_def]

@[simp, grind =]
theorem convEval_add (h₁ h₂ : C(X, ℂ)) (x y : X) :
    convEval (h₁ + h₂) x y = convEval h₁ x y + convEval h₂ x y := by
  rw [convEval_def, convEval_def, convEval_def]
  simpa using integral_add (integrable_of_continuous h₁ x y) (integrable_of_continuous h₂ x y)

@[simp, grind =]
theorem convEval_sub (h₁ h₂ : C(X, ℂ)) (x y : X) :
    convEval (h₁ - h₂) x y = convEval h₁ x y - convEval h₂ x y := by
  rw [convEval_def, convEval_def, convEval_def]
  simpa using integral_sub (integrable_of_continuous h₁ x y) (integrable_of_continuous h₂ x y)

@[simp, grind =]
theorem convEval_neg (h : C(X, ℂ)) (x y : X) :
    convEval (-h) x y = -convEval h x y := by
  simp only [convEval_def, neg_apply, integral_neg]

@[simp, grind =]
theorem convEval_smul (c : ℂ) (h : C(X, ℂ)) (x y : X) :
    convEval (c • h) x y = c * convEval h x y := by
  rw [convEval_def, convEval_def]
  simpa [smul_eq_mul] using integral_smul c (fun t ↦ h t) (μ := (conv x y : Measure X))

@[simp, grind =]
theorem convEval_const (c : ℂ) (x y : X) :
    convEval (ContinuousMap.const X c) x y = c := by
  simp [convEval_def, Measure.real]

/-- Anti-involution formula for `convEval`. -/
theorem convEval_inv (h : C(X, ℂ)) (x y : X) :
    convEval h (inv x) (inv y) =
      convEval (h.comp ⟨inv, continuous_inv⟩) y x := by
  rw [convEval_def, conv_inv, integral_map continuous_inv.measurable.aemeasurable
    h.continuous.aestronglyMeasurable]
  rfl

/-- Associativity of `convEval` expressed as iterated Bochner integrals. -/
theorem convEval_assoc (h : C(X, ℂ)) (x y z : X) :
    ∫ t, convEval h t z ∂(conv x y : Measure X) =
      ∫ s, convEval h x s ∂(conv y z : Measure X) :=
  conv_assoc_integral h x y z

/-- Uniform support bound for `convEval h x y`: if `‖h t‖ ≤ C` on the support of `conv x y`,
then `‖convEval h x y‖ ≤ C`. -/
theorem norm_convEval_le_of_forall_mem_support {h : C(X, ℂ)} {x y : X} {C : ℝ}
    (hC : ∀ t ∈ (conv x y : Measure X).support, ‖h t‖ ≤ C) :
    ‖convEval h x y‖ ≤ C := by
  rw [convEval_def]
  calc
    ‖∫ t, h t ∂(conv x y : Measure X)‖
      ≤ ∫ t, ‖h t‖ ∂(conv x y : Measure X) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, C ∂(conv x y : Measure X) := by
        refine integral_mono_ae (integrable_of_continuous h x y).norm (integrable_const C) ?_
        exact (ae_mem_support_conv x y).mono fun t ht ↦ hC t ht
    _ = C := by simp [Measure.real]

end ConvEval

/-- Symmetry of `convEval` in a commutative hypergroup. -/
theorem convEval_comm {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X] (h : C(X, ℂ)) (x y : X) :
    convEval h x y = convEval h y x := by
  rw [convEval_def, convEval_def, CommHypergroup.conv_comm x y]

/-! ### Translation operators on `C(X, ℂ)` -/

section Translate

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [Hypergroup X]

/-- Hypergroup translation operator sending `h : C(X, ℂ)` to `x ↦ ∫ t, h t ∂(conv x y)`. -/
@[expose] noncomputable def translate (y : X) (h : C(X, ℂ)) : C(X, ℂ) where
  toFun x := convEval h x y
  continuous_toFun := (continuous_integral_conv h).comp (Continuous.prodMk_left y)

/-- Definitional unfolding of `Hypergroup.translate`. -/
theorem translate_def (y : X) (h : C(X, ℂ)) :
    translate y h =
      ⟨fun x ↦ convEval h x y, (continuous_integral_conv h).comp (Continuous.prodMk_left y)⟩ :=
  rfl

@[simp, grind =]
theorem translate_apply (y : X) (h : C(X, ℂ)) (x : X) :
    translate y h x = convEval h x y := rfl

@[simp, grind =]
theorem translate_idElem (h : C(X, ℂ)) : translate (idElem : X) h = h := by
  ext x
  simp

@[simp, grind =]
theorem translate_zero (y : X) : translate y (0 : C(X, ℂ)) = 0 := by
  ext x
  simp

@[simp, grind =]
theorem translate_add (y : X) (h₁ h₂ : C(X, ℂ)) :
    translate y (h₁ + h₂) = translate y h₁ + translate y h₂ := by
  ext x
  simp

@[simp, grind =]
theorem translate_sub (y : X) (h₁ h₂ : C(X, ℂ)) :
    translate y (h₁ - h₂) = translate y h₁ - translate y h₂ := by
  ext x
  simp

@[simp, grind =]
theorem translate_neg (y : X) (h : C(X, ℂ)) :
    translate y (-h) = -translate y h := by
  ext x
  simp

@[simp, grind =]
theorem translate_smul (y : X) (c : ℂ) (h : C(X, ℂ)) :
    translate y (c • h) = c • translate y h := by
  ext x
  simp

@[simp, grind =]
theorem translate_const (y : X) (c : ℂ) :
    translate y (ContinuousMap.const X c) = ContinuousMap.const X c := by
  ext x
  simp

/-- Integral of a translated continuous map expressed via associativity of convolution. -/
theorem convEval_translate (h : C(X, ℂ)) (x y z : X) :
    convEval (translate z h) x y = ∫ s, convEval h x s ∂(conv y z : Measure X) :=
  convEval_assoc h x y z

/-- Uniform compact-seminorm bound for `translate y` via `support_conv_compact_subset K {y}`. -/
theorem compactSeminorm_translate_le (y : X) (K : Compacts X) :
    ∃ M : Compacts X, ∀ h : C(X, ℂ),
      PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (translate y h) ≤
        PaperLib.ContinuousMap.compactSeminorm ℂ ℂ M h := by
  obtain ⟨M, hM, hsub⟩ :=
    support_conv_compact_subset (K : Set X) {y} K.isCompact isCompact_singleton
  let M' : Compacts X := ⟨M, hM⟩
  refine ⟨M', fun h ↦ ?_⟩
  rw [PaperLib.ContinuousMap.compactSeminorm_le_iff (apply_nonneg _ h)]
  intro x hx
  refine norm_convEval_le_of_forall_mem_support fun t ht ↦ ?_
  exact PaperLib.ContinuousMap.norm_apply_le_compactSeminorm h
    (hsub x hx y (Set.mem_singleton y) ht)

/-- Linear map version of hypergroup translation `translate y : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)`. -/
@[expose] noncomputable def translateLinearMap (y : X) : C(X, ℂ) →ₗ[ℂ] C(X, ℂ) where
  toFun := translate y
  map_add' := translate_add y
  map_smul' := translate_smul y

/-- Definitional unfolding of `Hypergroup.translateLinearMap`. -/
theorem translateLinearMap_def (y : X) :
    translateLinearMap y =
      { toFun := translate y
        map_add' := translate_add y
        map_smul' := translate_smul y } := rfl

@[simp, grind =]
theorem translateLinearMap_apply (y : X) (h : C(X, ℂ)) :
    translateLinearMap y h = translate y h := rfl

@[simp, grind =]
theorem translateLinearMap_idElem :
    translateLinearMap (idElem : X) = LinearMap.id := by
  ext h x
  simp

/-- Continuous linear operator `translateCLM y : C(X, ℂ) →L[ℂ] C(X, ℂ)` in the compact-open
topology, proved continuous via `PaperLib.ContinuousMap.withSeminorms_compactSeminorm` and
`WithSeminorms.continuous_of_isBounded`. -/
@[expose] noncomputable def translateCLM (y : X) : C(X, ℂ) →L[ℂ] C(X, ℂ) where
  toLinearMap := translateLinearMap y
  cont := by
    refine WithSeminorms.continuous_of_isBounded
      (PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ)
      (PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ)
      (translateLinearMap y) fun K ↦ ?_
    obtain ⟨M, hM⟩ := compactSeminorm_translate_le y K
    refine ⟨{M}, 1, fun h ↦ ?_⟩
    simpa using hM h

/-- Definitional unfolding of `Hypergroup.translateCLM`. -/
theorem translateCLM_def (y : X) :
    (translateCLM y : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)) = translateLinearMap y := rfl

@[simp, grind =]
theorem translateCLM_apply (y : X) (h : C(X, ℂ)) :
    translateCLM y h = translate y h := rfl

/-- Translation by the identity element is the identity operator on `C(X, ℂ)`. -/
@[simp, grind =]
theorem translateCLM_idElem :
    translateCLM (idElem : X) = ContinuousLinearMap.id ℂ C(X, ℂ) := by
  ext h x
  simp

/-- Translation by `y` depends continuously on `y : X` into `C(X, ℂ)` with the compact-open
topology. -/
theorem continuous_translate (h : C(X, ℂ)) :
    Continuous (fun y : X ↦ translate y h) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hcomp :
      (Function.uncurry fun y x ↦ (translate y h : X → ℂ) x) =
        (fun p : X × X ↦ ∫ t, h t ∂(conv p.1 p.2 : Measure X)) ∘ Prod.swap := by
    ext ⟨y, x⟩
    rfl
  rw [hcomp]
  exact (continuous_integral_conv h).comp continuous_swap

/-- Filter continuity of hypergroup translation: if `y i → y₀` along `F`, then
`translate (y i) h → translate y₀ h` in `C(X, ℂ)` with the compact-open topology. -/
theorem translate_continuous_of_tendsto {ι : Type*} {F : Filter ι} {y : ι → X} {y₀ : X}
    (h : C(X, ℂ)) (hy : Tendsto y F (𝓝 y₀)) :
    Tendsto (fun i ↦ translate (y i) h) F (𝓝 (translate y₀ h)) :=
  (continuous_translate h).continuousAt.tendsto.comp hy

/-- Joint continuity of `(y, h) ↦ translate y h` on `X × C(X, ℂ)` in the compact-open
topology. -/
theorem continuous_translate_prod :
    Continuous (fun p : X × C(X, ℂ) ↦ translate p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, h₀⟩
  rw [ContinuousAt, (PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ).tendsto_nhds _ _]
  intro K ε hε
  obtain ⟨L, hL_compact, hL_nhds⟩ := exists_compact_mem_nhds y₀
  obtain ⟨M, hM_compact, hsub⟩ :=
    support_conv_compact_subset (K : Set X) L K.isCompact hL_compact
  let M' : Compacts X := ⟨M, hM_compact⟩
  have hy_mem : ∀ᶠ p : X × C(X, ℂ) in 𝓝 (y₀, h₀), p.1 ∈ L :=
    continuousAt_fst.tendsto hL_nhds
  have hh_lt :
      ∀ᶠ p : X × C(X, ℂ) in 𝓝 (y₀, h₀),
        PaperLib.ContinuousMap.compactSeminorm ℂ ℂ M' (p.2 - h₀) < ε / 2 :=
    ((PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ).tendsto_nhds
      (Prod.snd : X × C(X, ℂ) → C(X, ℂ)) h₀).mp continuousAt_snd.tendsto M' (ε / 2)
      (half_pos hε)
  have ht_lt :
      ∀ᶠ p : X × C(X, ℂ) in 𝓝 (y₀, h₀),
        PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K
          (translate p.1 h₀ - translate y₀ h₀) < ε / 2 :=
    ((PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ).tendsto_nhds
      (fun p : X × C(X, ℂ) ↦ translate p.1 h₀) (translate y₀ h₀)).mp
      ((continuous_translate h₀).continuousAt.comp continuousAt_fst).tendsto K (ε / 2)
      (half_pos hε)
  filter_upwards [hy_mem, hh_lt, ht_lt] with p hpL hpM hpK
  have h1 :
      PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (translate p.1 p.2 - translate p.1 h₀) ≤
        PaperLib.ContinuousMap.compactSeminorm ℂ ℂ M' (p.2 - h₀) := by
    rw [← translate_sub, PaperLib.ContinuousMap.compactSeminorm_le_iff (apply_nonneg _ (p.2 - h₀))]
    intro x hx
    refine norm_convEval_le_of_forall_mem_support fun t ht ↦ ?_
    exact PaperLib.ContinuousMap.norm_apply_le_compactSeminorm (p.2 - h₀) (hsub x hx p.1 hpL ht)
  have htri :
      PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (translate p.1 p.2 - translate y₀ h₀) ≤
        PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (translate p.1 p.2 - translate p.1 h₀) +
          PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (translate p.1 h₀ - translate y₀ h₀) := by
    simpa [sub_add_sub_cancel] using
      map_add_le_add (PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K)
        (translate p.1 p.2 - translate p.1 h₀) (translate p.1 h₀ - translate y₀ h₀)
  linarith

/-- Joint filter convergence of hypergroup translation on `X × C(X, ℂ)`: if `y i → y₀` and
`h i → h₀` in the compact-open topology, then `translate (y i) (h i) → translate y₀ h₀`. -/
theorem tendsto_translate_prod {ι : Type*} {F : Filter ι} {y : ι → X} {y₀ : X}
    {h : ι → C(X, ℂ)} {h₀ : C(X, ℂ)} (hy : Tendsto y F (𝓝 y₀)) (hh : Tendsto h F (𝓝 h₀)) :
    Tendsto (fun i ↦ translate (y i) (h i)) F (𝓝 (translate y₀ h₀)) :=
  continuous_translate_prod.continuousAt.tendsto.comp (hy.prodMk_nhds hh)

end Translate

section CommTranslate

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]

/-- Pointwise commutativity of translation operators on a commutative hypergroup. -/
theorem translate_comm (y z : X) (h : C(X, ℂ)) :
    translate y (translate z h) = translate z (translate y h) := by
  ext x
  rw [translate_apply, convEval_translate, translate_apply, convEval_translate,
    CommHypergroup.conv_comm y z]

/-- Commutativity of linear translation operators on a commutative hypergroup. -/
theorem translateLinearMap_comm (y z : X) :
    (translateLinearMap y).comp (translateLinearMap z) =
      (translateLinearMap z).comp (translateLinearMap y) := by
  ext h x
  exact DFunLike.congr_fun (translate_comm y z h) x

/-- Commutativity of continuous translation operators on a commutative hypergroup. -/
theorem translateCLM_comm (y z : X) :
    (translateCLM y).comp (translateCLM z) = (translateCLM z).comp (translateCLM y) := by
  ext h x
  exact DFunLike.congr_fun (translate_comm y z h) x

/-- Pointwise commutativity of `translateCLM` on a commutative hypergroup. -/
theorem translateCLM_comm_apply (y z : X) (h : C(X, ℂ)) :
    translateCLM y (translateCLM z h) = translateCLM z (translateCLM y h) :=
  translate_comm y z h

end CommTranslate

/-! ### Canonical LCA group realization and concrete witnesses -/

section LCA

private lemma support_dirac_eq_singleton {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (a : G) :
    (Measure.dirac a).support = {a} := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_singleton ?_
    rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
    simp
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, haV⟩ := mem_nhds_iff.mp hU
    have hpos : (0 : ENNReal) < Measure.dirac a V := by
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem haV]
      exact zero_lt_one
    exact hpos.trans_le (measure_mono hVU)

/-- Canonical commutative locally compact hypergroup structure on any locally compact Hausdorff
abelian topological group `G`, with `idElem = 0`, `inv = (-·)`, and `conv x y = δ_{x + y}`. -/
@[expose, instance_reducible]
noncomputable def lcaCommHypergroup (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : CommHypergroup G where
  idElem := 0
  inv := (-·)
  conv x y := (Measure.dirac (x + y)).toProbabilityMeasure
  continuous_inv := continuous_neg
  inv_inv := neg_neg
  inv_idElem := neg_zero
  conv_idElem_left x := by simp
  conv_idElem_right x := by simp
  isCompact_support_conv x y := by
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton]
    exact isCompact_singleton
  ae_mem_support_conv x y := by
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton]
    simp
  support_conv_compact_subset K L hK hL := by
    refine ⟨(fun p : G × G ↦ p.1 + p.2) '' (K ×ˢ L), (hK.prod hL).image continuous_add, ?_⟩
    intro x hx y hy t ht
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton, Set.mem_singleton_iff] at ht
    subst ht
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  continuous_integral_conv h := by
    have hfun :
        (fun p : G × G ↦
          ∫ t, h t ∂((Measure.dirac (p.1 + p.2)).toProbabilityMeasure : Measure G)) =
          fun p : G × G ↦ h (p.1 + p.2) := by
      ext p
      simp [integral_dirac]
    rw [hfun]
    exact h.continuous.comp continuous_add
  conv_assoc_integral h x y z := by
    simp [integral_dirac, add_assoc]
  conv_inv x y := by
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      Measure.map_dirac' continuous_neg.measurable, neg_add_rev]
  idElem_mem_support_conv_iff x y := by
    rw [Measure.coe_toProbabilityMeasure, support_dirac_eq_singleton, Set.mem_singleton_iff,
      eq_comm, add_neg_eq_zero]
  conv_comm x y := by
    rw [add_comm]

@[simp, grind =]
theorem idElem_lcaCommHypergroup (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    (lcaCommHypergroup G).idElem = 0 := rfl

@[simp, grind =]
theorem inv_lcaCommHypergroup (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (x : G) :
    (lcaCommHypergroup G).inv x = -x := rfl

@[simp, grind =]
theorem conv_lcaCommHypergroup (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (x y : G) :
    ((lcaCommHypergroup G).conv x y : Measure G) = Measure.dirac (x + y) := rfl

/-- Convolution evaluation on an LCA group `lcaCommHypergroup G` is evaluation at `x + y`. -/
@[simp, grind =]
theorem convEval_lcaCommHypergroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (h : C(G, ℂ)) (x y : G) :
    @convEval G _ _ _ _ _ (lcaCommHypergroup G).toHypergroup h x y = h (x + y) := by
  rw [@convEval_def G _ _ _ _ _ (lcaCommHypergroup G).toHypergroup,
    conv_lcaCommHypergroup, integral_dirac]

/-- Translation on an LCA group `lcaCommHypergroup G` is precomposition with `(· + y)`. -/
@[simp, grind =]
theorem translate_lcaCommHypergroup {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (y : G) (h : C(G, ℂ)) :
    @translate G _ _ _ _ _ (lcaCommHypergroup G).toHypergroup y h =
      h.comp ⟨(· + y), continuous_id.add continuous_const⟩ := by
  ext x
  exact convEval_lcaCommHypergroup h x y

/-- Pointwise evaluation of `translate` on an LCA group `lcaCommHypergroup G`. -/
theorem translate_lcaCommHypergroup_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (y : G) (h : C(G, ℂ)) (x : G) :
    @translate G _ _ _ _ _ (lcaCommHypergroup G).toHypergroup y h x = h (x + y) :=
  convEval_lcaCommHypergroup h x y

/-- Scoped canonical commutative hypergroup instance on the real line `ℝ`. -/
noncomputable scoped instance instCommHypergroupReal : CommHypergroup ℝ :=
  lcaCommHypergroup ℝ

/-- Intended-domain inhabitation witness: `ℝ` carries a nontrivial `CommHypergroup` structure. -/
theorem exists_nontrivial_commHypergroup :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : LocallyCompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : CommHypergroup X),
      Nontrivial X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    instCommHypergroupReal, inferInstance⟩

/-- Concrete evaluation witness on `ℝ`: `convEval` of `t ↦ (t : ℂ)` at `(2, 3)` equals `5`. -/
private theorem convEval_real_witness :
    convEval ⟨fun t : ℝ ↦ (t : ℂ), Complex.continuous_ofReal⟩ (2 : ℝ) (3 : ℝ) = 5 := by
  simpa using (by norm_num : (((2 : ℝ) + 3 : ℝ) : ℂ) = 5)

/-- Negative witness demonstrating non-vacuity of the associativity axiom: even though
`(x, y) ↦ (x + y)(1 + x^2 y^2)` on `ℝ` is continuous, symmetric, unital at `0`, respects `(-·)`,
and satisfies `0 = x ⋆ (-y) ↔ x = y`, no `Hypergroup ℝ` instance can realize `δ_{x ⋆ y}`. -/
theorem not_hypergroup_nonAssoc :
    ¬ ∃ H : Hypergroup ℝ,
      ∀ x y : ℝ, (H.conv x y : Measure ℝ) = Measure.dirac ((x + y) * (1 + x ^ 2 * y ^ 2)) := by
  rintro ⟨H, hconv⟩
  let h : C(ℝ, ℂ) := ⟨fun t : ℝ ↦ (t : ℂ), Complex.continuous_ofReal⟩
  have hassoc := H.conv_assoc_integral h 1 1 2
  simp only [hconv, integral_dirac, h, ContinuousMap.coe_mk] at hassoc
  norm_num at hassoc

end LCA

end Hypergroup

end PaperLib
