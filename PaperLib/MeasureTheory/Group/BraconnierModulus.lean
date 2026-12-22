/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.AutomorphismModulus
public import PaperLib.Topology.Algebra.Group.BraconnierBasis

/-!
# Continuity, Measurability, Regularity, and Evaluations of the Automorphism Haar Modulus

Let `G` be a locally compact topological group equipped with its Borel `σ`-algebra. Every
topological group automorphism `φ : G ≃ₜ* G` (respectively `φ : G ≃ₜ+ G` in the additive case)
scales any regular left Haar measure `μ` by a positive factor `mulEquivHaarChar φ : ℝ≥0`
(respectively `addEquivAddHaarChar φ : ℝ≥0`). Equipping `G ≃ₜ* G` and `G ≃ₜ+ G` with the
Braconnier topology (`open scoped Braconnier`), this module proves all results unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Regularity on `σ`-compact groups**: Every left Haar measure `ν` on a `σ`-compact locally
   compact topological group `G` is regular (`regular_of_sigmaCompactSpace_of_isHaarMeasure`),
   established via `Measure.haarScalarFactor ν Measure.haar` and a disjointed compact-closure
   exhaustion.
2. **Continuity and homomorphism property of the Haar modulus**: `mulEquivHaarChar` and
   `addEquivAddHaarChar` are continuous group homomorphisms into `ℝ≥0`, proved without assuming
   `T2Space G` by expressing the modulus as the ratio of Bochner integrals
   `φ ↦ (∫ x, f (φ.symm x) ∂haar) / ∫ x, f x ∂haar` against a compactly supported continuous bump
   function `f` at the identity.
3. **Joint measurability of automorphism families**: when `G` is also second-countable, the
   Braconnier topology on `G ≃ₜ* G` (resp. `G ≃ₜ+ G`) is second-countable, so joint evaluation
   `(u, x) ↦ A u x` is jointly Borel measurable for every measurable family `A : Ω → (G ≃ₜ* G)`.
4. **Discrete groups**: every topological automorphism of a discrete group `G` preserves Haar
   measure and hence has modulus `1`.
5. **Inversion/negation and `GL_d(ℝ)` classification**: inversion `ContinuousMulEquiv.inv G`
   (resp. negation `ContinuousAddEquiv.neg G`) on any locally compact commutative topological group
   has Haar modulus `1`, and every continuous additive automorphism
   `φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)` is uniquely of the form `glMulVecContinuousAddEquiv A` for
   `A : Matrix.GeneralLinearGroup (Fin d) ℝ` with `addEquivAddHaarChar φ = ‖Matrix.det A.val‖₊`.
6. **Concrete evaluations**: continuity and evaluation `‖t‖₊` along real scalings
   `ContinuousAddEquiv.scaleReal t ht` on `{t : ℝ | t ≠ 0}`, trivial modulus of
   `ContinuousAddEquiv.negInt` on `ℤ`, trivial modulus of `ContinuousAddEquiv.neg` on
   `AddCircle (1 : ℝ)`, and planar `GL_2(ℝ)` examples.

All `@[simp]`/`@[fun_prop]`/`@[grind =]` attributes whose heads lie in `Mathlib`, `TauCeti`, or
`BraconnierBasis` are registered in `scoped[Braconnier]` to preserve global environment hygiene.

## Main definitions

* `MeasureTheory.mulEquivHaarCharHom`, `MeasureTheory.addEquivAddHaarCharHom`: bundled continuous
  group homomorphisms `(G ≃ₜ* G) →ₜ* ℝ≥0` and `(A ≃ₜ+ A) →ₜ* ℝ≥0` given by the Haar modulus.
* `ContinuousMulEquiv.inv`, `ContinuousAddEquiv.neg`: involutive inversion and negation
  automorphisms of a commutative topological group.
* `MeasureTheory.glMulVecContinuousAddAutHom`: injective group homomorphism
  `GL_n(K) →* ((Fin n → K) ≃ₜ+ (Fin n → K))`.

## Main results

* `MeasureTheory.regular_of_sigmaCompactSpace_of_isHaarMeasure`,
  `MeasureTheory.regular_of_sigmaCompactSpace_of_isAddHaarMeasure`: regularity of every left Haar
  measure on a `σ`-compact locally compact topological group.
* `MeasureTheory.mulEquivHaarChar_one`, `MeasureTheory.mulEquivHaarChar_mul`,
  `MeasureTheory.mulEquivHaarChar_inv`, `MeasureTheory.mulEquivHaarChar_eq_integral_div`,
  `MeasureTheory.continuous_mulEquivHaarChar`, `MeasureTheory.measurable_mulEquivHaarChar` (and
  additive counterparts): homomorphism laws, integral-ratio formula, Braconnier continuity, and
  Borel measurability of the Haar modulus.
* `MeasureTheory.measurable_eval_mulEquiv`,
  `MeasureTheory.measurable_uncurry_eval_of_measurable`,
  `MeasureTheory.measurable_comp_uncurry_eval_of_measurable` (and additive counterparts): joint
  Borel measurability of measurable automorphism families on second-countable locally compact
  groups.
* `MeasureTheory.mulEquivHaarChar_eq_one_of_discreteTopology`,
  `MeasureTheory.addEquivAddHaarChar_eq_one_of_discreteTopology`: triviality of the Haar modulus
  on discrete groups.
* `MeasureTheory.mulEquivHaarChar_continuousMulEquiv_inv`,
  `MeasureTheory.addEquivAddHaarChar_continuousAddEquiv_neg`,
  `MeasureTheory.glMulVecContinuousAddEquiv_injective`,
  `MeasureTheory.addEquivAddHaarChar_glMulVec_real`,
  `MeasureTheory.continuousAddEquiv_pi_real_eq_glMulVec`,
  `MeasureTheory.addEquivAddHaarChar_pi_real_existsUnique`: modulus of inversion/negation and
  unique `GL_d(ℝ)` determinant classification on `Fin d → ℝ`.
* `ContinuousAddEquiv.continuous_scaleReal`, `MeasureTheory.addEquivAddHaarChar_scaleReal`,
  `MeasureTheory.continuous_addEquivAddHaarChar_scaleReal`,
  `MeasureTheory.addEquivAddHaarChar_negInt`, `MeasureTheory.addEquivAddHaarChar_neg_unitAddCircle`,
  `MeasureTheory.int_discrete_modulus_witness`, `MeasureTheory.unitAddCircle_neg_modulus_witness`,
  `MeasureTheory.fin_two_real_gl_modulus_witness`: concrete evaluations on `ℝ`, `ℤ`,
  `AddCircle (1 : ℝ)`, and `Fin 2 → ℝ`.

## References

* J. Braconnier, *Sur les groupes topologiques localement compacts*, J. Math. Pures Appl. (9)
  **27** (1948), 1–85 (and C. R. Acad. Sci. Paris **220** (1945), 382–384).
* R. Arens, *Topologies for homeomorphism groups*, Amer. J. Math. **68** (1946), 593–610,
  `doi:10.2307/2371787`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, 2nd ed., Grundlehren der
  mathematischen Wissenschaften **115**, Springer-Verlag, New York, 1979, §26.21,
  `doi:10.1007/978-1-4419-8638-2`.
* N. Bourbaki, *Integration II*, Chapters 7–9, Elements of Mathematics, Springer-Verlag, Berlin,
  2004, `doi:10.1007/978-3-662-07931-7`.
* A. R. Mirotin, *Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue
  spaces*, arXiv:2506.14333 (2025) (source licensed under CC BY 4.0).

## Tags

Haar measure, automorphism modulus, Braconnier topology, locally compact group, joint measurability
-/

public section

open MeasureTheory.Measure Set
open scoped Braconnier ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Regularity of Haar measures on σ-compact groups -/

section SigmaCompactRegular

/-- Every left Haar measure on a `σ`-compact locally compact topological group is regular. -/
@[to_additive
  /-- Every left additive Haar measure on a `σ`-compact locally compact topological additive
  group is regular. -/]
theorem regular_of_sigmaCompactSpace_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] :
    ν.Regular := by
  have heq : ν = haarScalarFactor ν (Measure.haar : Measure G) • (Measure.haar : Measure G) := by
    ext s hs
    let t : ℕ → Set G := fun n ↦ s ∩ closure (compactCovering G n)
    let d : ℕ → Set G := disjointed t
    have hd_meas : ∀ n, MeasurableSet (d n) :=
      MeasurableSet.disjointed fun n ↦ hs.inter isClosed_closure.measurableSet
    have hd_eq : ⋃ n, d n = s := by
      rw [iUnion_disjointed]
      simp only [t, ← inter_iUnion, iUnion_closure_compactCovering, inter_univ]
    have hd_comp : ∀ n, IsCompact (closure (d n)) := fun n ↦
      (isCompact_compactCovering G n).closure.of_isClosed_subset isClosed_closure
        (closure_minimal ((disjointed_le t n).trans inter_subset_right) isClosed_closure)
    rw [← hd_eq, measure_iUnion (disjoint_disjointed t) hd_meas,
      measure_iUnion (disjoint_disjointed t) hd_meas]
    refine tsum_congr fun n ↦ ?_
    exact measure_isMulInvariant_eq_smul_of_isCompact_closure ν Measure.haar (hd_comp n)
  rw [heq]
  infer_instance

end SigmaCompactRegular

/-! ### 2. Homomorphism, integral-ratio formula, and continuity of the Haar modulus -/

section HomomorphismAndContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The identity automorphism `(1 : G ≃ₜ* G)` has Haar modulus `1`. -/
theorem mulEquivHaarChar_one : mulEquivHaarChar (1 : G ≃ₜ* G) = 1 :=
  mulEquivHaarChar_refl

/-- The identity additive automorphism `(1 : G ≃ₜ+ G)` has additive Haar modulus `1`. -/
theorem addEquivAddHaarChar_one {A : Type*} [AddGroup A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] :
    addEquivAddHaarChar (1 : A ≃ₜ+ A) = 1 :=
  addEquivAddHaarChar_refl

/-- `mulEquivHaarChar` respects group multiplication on `G ≃ₜ* G`. -/
theorem mulEquivHaarChar_mul (φ ψ : G ≃ₜ* G) :
    mulEquivHaarChar (φ * ψ) = mulEquivHaarChar φ * mulEquivHaarChar ψ := by
  change mulEquivHaarChar (ψ.trans φ) = _
  rw [mulEquivHaarChar_trans, mul_comm]

/-- `addEquivAddHaarChar` respects group multiplication on `A ≃ₜ+ A`. -/
theorem addEquivAddHaarChar_mul {A : Type*} [AddGroup A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] (φ ψ : A ≃ₜ+ A) :
    addEquivAddHaarChar (φ * ψ) = addEquivAddHaarChar φ * addEquivAddHaarChar ψ := by
  change addEquivAddHaarChar (ψ.trans φ) = _
  rw [addEquivAddHaarChar_trans, mul_comm]

/-- `mulEquivHaarChar` respects group inversion on `G ≃ₜ* G`. -/
theorem mulEquivHaarChar_inv (φ : G ≃ₜ* G) :
    mulEquivHaarChar φ⁻¹ = (mulEquivHaarChar φ)⁻¹ :=
  mulEquivHaarChar_symm

/-- `addEquivAddHaarChar` respects group inversion on `A ≃ₜ+ A`. -/
theorem addEquivAddHaarChar_inv {A : Type*} [AddGroup A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] (φ : A ≃ₜ+ A) :
    addEquivAddHaarChar φ⁻¹ = (addEquivAddHaarChar φ)⁻¹ :=
  addEquivAddHaarChar_symm

/-- A test function with nonzero integral against a regular Haar measure `μ` computes
`mulEquivHaarChar φ` as `(∫ x, f (φ.symm x) ∂μ) / ∫ x, f x ∂μ`. -/
@[to_additive addEquivAddHaarChar_eq_integral_div
  /-- A test function with nonzero integral against a regular additive Haar measure `μ` computes
  `addEquivAddHaarChar φ` as `(∫ x, f (φ.symm x) ∂μ) / ∫ x, f x ∂μ`. -/]
theorem mulEquivHaarChar_eq_integral_div (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℝ} (hfi : ∫ x, f x ∂μ ≠ 0) (φ : G ≃ₜ* G) :
    (mulEquivHaarChar φ : ℝ) = (∫ x, f (φ.symm x) ∂μ) / ∫ x, f x ∂μ := by
  have h := integral_comp_mulEquiv μ φ.symm f
  rw [mulEquivHaarChar_symm, NNReal.coe_inv, inv_inv, smul_eq_mul] at h
  exact (eq_div_iff hfi).mpr h.symm

/-- **Continuity of the automorphism Haar modulus**: on any locally compact topological group `G`,
the Haar modulus `mulEquivHaarChar : (G ≃ₜ* G) → ℝ≥0` is continuous with respect to the
Braconnier topology on `G ≃ₜ* G`. -/
@[to_additive
  /-- **Continuity of the additive automorphism Haar modulus**: on any locally compact topological
  additive group `G`, the additive Haar modulus `addEquivAddHaarChar : (G ≃ₜ+ G) → ℝ≥0` is
  continuous with respect to the Braconnier topology on `G ≃ₜ+ G`. -/]
theorem continuous_mulEquivHaarChar :
    Continuous (mulEquivHaarChar : (G ≃ₜ* G) → ℝ≥0) := by
  -- Step 1: Pick a nonnegative compactly supported bump function `f` with nonzero Haar integral.
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : G)
  have hfi : ∫ x, f x ∂(Measure.haar : Measure G) ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  -- Step 2: Show `φ ↦ ∫ x, f (φ.symm x) ∂haar` is continuous via local uniform compact support.
  have hint_cont :
      Continuous (fun φ : G ≃ₜ* G ↦ ∫ x, f (φ.symm x) ∂(Measure.haar : Measure G)) := by
    rw [continuous_iff_continuousAt]
    intro φ₀
    let k : Set G := tsupport f
    have hk : IsCompact k := hfc
    obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := exists_compact_superset (hk.image φ₀.continuous)
    let U : Set (G ≃ₜ* G) := {φ | MapsTo φ k (interior K₀)}
    have hU_open : IsOpen U :=
      (Homeomorph.isOpen_setOf_mapsTo hk isOpen_interior).preimage
        ContinuousMulEquiv.continuous_toHomeomorph
    have hφ₀U : φ₀ ∈ U := fun x hx ↦ hK₀_sub ⟨x, hx, rfl⟩
    have hcont_on :
        ContinuousOn (fun φ : G ≃ₜ* G ↦ ∫ x, f (φ.symm x) ∂(Measure.haar : Measure G)) U := by
      refine continuousOn_integral_of_compact_support hK₀_comp ?_ ?_
      · exact (f.continuous.comp (ContinuousMulEquiv.continuous_eval.comp
          (ContinuousMulEquiv.continuous_symm.prodMap continuous_id))).continuousOn
      · intro φ x hφU hxK₀
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hxK₀ ?_
        exact interior_subset (by simpa only [ContinuousMulEquiv.apply_symm_apply] using hφU hmem)
    exact hcont_on.continuousAt (hU_open.mem_nhds hφ₀U)
  -- Step 3: Divide by the nonzero constant integral and use the subspace topology on `ℝ≥0`.
  refine continuous_induced_rng.mpr
    ((hint_cont.div_const (∫ x, f x ∂(Measure.haar : Measure G))).congr fun φ ↦ ?_)
  exact (mulEquivHaarChar_eq_integral_div (Measure.haar : Measure G) hfi φ).symm

/-- `mulEquivHaarChar : (G ≃ₜ* G) → ℝ≥0` is Borel measurable with respect to the Braconnier
topology. -/
@[to_additive
  /-- `addEquivAddHaarChar : (G ≃ₜ+ G) → ℝ≥0` is Borel measurable with respect to the Braconnier
  topology. -/]
theorem measurable_mulEquivHaarChar :
    Measurable (mulEquivHaarChar : (G ≃ₜ* G) → ℝ≥0) :=
  continuous_mulEquivHaarChar.measurable

variable (G) in
/-- Bundled continuous group homomorphism `(G ≃ₜ* G) →ₜ* ℝ≥0` given by `mulEquivHaarChar`. -/
@[expose]
noncomputable def mulEquivHaarCharHom : (G ≃ₜ* G) →ₜ* ℝ≥0 where
  toFun := mulEquivHaarChar
  map_one' := mulEquivHaarChar_one
  map_mul' := mulEquivHaarChar_mul
  continuous_toFun := continuous_mulEquivHaarChar

/-- Definitional unfolding of `MeasureTheory.mulEquivHaarCharHom`. -/
theorem mulEquivHaarCharHom_def :
    (mulEquivHaarCharHom G : (G ≃ₜ* G) → ℝ≥0) = mulEquivHaarChar := rfl

/-- Evaluation of `MeasureTheory.mulEquivHaarCharHom`. -/
@[simp, grind =]
theorem mulEquivHaarCharHom_apply (φ : G ≃ₜ* G) :
    mulEquivHaarCharHom G φ = mulEquivHaarChar φ := rfl

end HomomorphismAndContinuity

section AdditiveHom

variable {A : Type*} [AddGroup A] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [IsTopologicalAddGroup A] [LocallyCompactSpace A]

variable (A) in
/-- Bundled continuous group homomorphism `(A ≃ₜ+ A) →ₜ* ℝ≥0` given by `addEquivAddHaarChar`. -/
@[expose]
noncomputable def addEquivAddHaarCharHom : (A ≃ₜ+ A) →ₜ* ℝ≥0 where
  toFun := addEquivAddHaarChar
  map_one' := addEquivAddHaarChar_one
  map_mul' := addEquivAddHaarChar_mul
  continuous_toFun := continuous_addEquivAddHaarChar

/-- Definitional unfolding of `MeasureTheory.addEquivAddHaarCharHom`. -/
theorem addEquivAddHaarCharHom_def :
    (addEquivAddHaarCharHom A : (A ≃ₜ+ A) → ℝ≥0) = addEquivAddHaarChar := rfl

/-- Evaluation of `MeasureTheory.addEquivAddHaarCharHom`. -/
@[simp, grind =]
theorem addEquivAddHaarCharHom_apply (φ : A ≃ₜ+ A) :
    addEquivAddHaarCharHom A φ = addEquivAddHaarChar φ := rfl

end AdditiveHom

end MeasureTheory

namespace Continuous

/-- Composition lemma for continuity of `MeasureTheory.mulEquivHaarChar`. -/
@[to_additive
  /-- Composition lemma for continuity of `MeasureTheory.addEquivAddHaarChar`. -/]
theorem mulEquivHaarChar {G α : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [TopologicalSpace α]
    {f : α → (G ≃ₜ* G)} (hf : Continuous f) :
    Continuous (fun a ↦ MeasureTheory.mulEquivHaarChar (f a)) :=
  MeasureTheory.continuous_mulEquivHaarChar.comp hf

end Continuous

namespace Measurable

/-- Composition lemma for Borel measurability of `MeasureTheory.mulEquivHaarChar`. -/
@[to_additive
  /-- Composition lemma for Borel measurability of `MeasureTheory.addEquivAddHaarChar`. -/]
theorem mulEquivHaarChar {G α : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace α]
    {f : α → (G ≃ₜ* G)} (hf : Measurable f) :
    Measurable (fun a ↦ MeasureTheory.mulEquivHaarChar (f a)) :=
  MeasureTheory.measurable_mulEquivHaarChar.comp hf

end Measurable

namespace MeasureTheory

/-! ### 3. Joint measurability of automorphism families -/

section JointMeasurability

/-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ* G) × G` is Borel measurable when `G` is locally
compact and second-countable. -/
@[to_additive
  /-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ+ G) × G` is Borel measurable when `G` is locally
  compact and second-countable. -/]
theorem measurable_eval_mulEquiv {G : Type*} [Mul G] [TopologicalSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    Measurable (fun p : (G ≃ₜ* G) × G ↦ p.1 p.2) :=
  ContinuousMulEquiv.continuous_eval.measurable

/-- Joint measurability of measurable automorphism families: for a measurable map
`A : Ω → (G ≃ₜ* G)` into the Braconnier Borel space of a locally compact second-countable
group `G`, the uncurried action `(u, x) ↦ A u x` is jointly measurable. -/
@[to_additive measurable_uncurry_add_eval_of_measurable
  /-- Joint measurability of measurable additive automorphism families: for a measurable map
  `A : Ω → (G ≃ₜ+ G)` into the Braconnier Borel space of a locally compact second-countable
  additive group `G`, the uncurried action `(u, x) ↦ A u x` is jointly measurable. -/]
theorem measurable_uncurry_eval_of_measurable {G Ω : Type*} [Mul G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Ω] {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    Measurable (Function.uncurry fun u x ↦ A u x) :=
  measurable_eval_mulEquiv.comp (hA.prodMap measurable_id)

/-- Composition of a jointly measurable automorphism evaluation `(u, x) ↦ A u x` with any
measurable map `f : G → α`. -/
@[to_additive measurable_comp_uncurry_add_eval_of_measurable
  /-- Composition of a jointly measurable additive automorphism evaluation `(u, x) ↦ A u x` with
  any measurable map `f : G → α`. -/]
theorem measurable_comp_uncurry_eval_of_measurable {G Ω α : Type*} [Mul G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Ω] [MeasurableSpace α] {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    {f : G → α} (hf : Measurable f) :
    Measurable (Function.uncurry fun u x ↦ f (A u x)) :=
  hf.comp (measurable_uncurry_eval_of_measurable hA)

end JointMeasurability

/-! ### 4. Discrete group Haar modulus -/

section Discrete

/-- Every topological group automorphism of a discrete group `G` preserves Haar measure and
therefore has `mulEquivHaarChar φ = 1`. -/
@[to_additive addEquivAddHaarChar_eq_one_of_discreteTopology
  /-- Every topological additive group automorphism of a discrete additive group `G` preserves
  Haar measure and therefore has `addEquivAddHaarChar φ = 1`. -/]
theorem mulEquivHaarChar_eq_one_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (φ : G ≃ₜ* G) :
    mulEquivHaarChar φ = 1 := by
  let μ : Measure G := Measure.haar
  have hpos : μ {(1 : G)} ≠ 0 :=
    ((isOpen_discrete {(1 : G)}).measure_pos μ ⟨1, rfl⟩).ne'
  have htop : μ {(1 : G)} ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hpre : φ ⁻¹' {(1 : G)} = {(1 : G)} := by
    ext x
    simp
  have hmeas := mulEquivHaarChar_smul_preimage μ (X := {(1 : G)}) φ
  rw [hpre, ENNReal.smul_def, smul_eq_mul] at hmeas
  have hmul : (mulEquivHaarChar φ : ℝ≥0∞) * μ {(1 : G)} =
      ((1 : ℝ≥0) : ℝ≥0∞) * μ {(1 : G)} := by
    simpa only [ENNReal.coe_one, one_mul] using hmeas
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos htop).mp hmul)

end Discrete

end MeasureTheory

/-! ### 5. Inversion/negation automorphisms and `GL_d(ℝ)` identification -/

namespace ContinuousMulEquiv

/-- Inversion `x ↦ x⁻¹` as a continuous multiplicative automorphism of a commutative topological
group. -/
@[expose, to_additive
  /-- Negation `x ↦ -x` as a continuous additive automorphism of a commutative topological
  additive group. -/]
def inv (G : Type*) [CommGroup G] [TopologicalSpace G] [ContinuousInv G] : G ≃ₜ* G where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

/-- Underlying function of `ContinuousMulEquiv.inv G` is `Inv.inv`. -/
@[to_additive
  /-- Underlying function of `ContinuousAddEquiv.neg G` is `Neg.neg`. -/]
theorem coe_inv (G : Type*) [CommGroup G] [TopologicalSpace G] [ContinuousInv G] :
    ⇑(inv G) = Inv.inv := rfl

/-- Evaluation of `ContinuousMulEquiv.inv G`. -/
@[to_additive (attr := simp, grind =) neg_apply
  /-- Evaluation of `ContinuousAddEquiv.neg G`. -/]
theorem inv_eval (G : Type*) [CommGroup G] [TopologicalSpace G] [ContinuousInv G] (x : G) :
    inv G x = x⁻¹ := rfl

/-- Inversion `ContinuousMulEquiv.inv G` is its own inverse. -/
@[to_additive (attr := simp) /-- Negation `ContinuousAddEquiv.neg G` is its own inverse. -/]
theorem inv_symm (G : Type*) [CommGroup G] [TopologicalSpace G] [ContinuousInv G] :
    (inv G).symm = inv G := rfl

end ContinuousMulEquiv

namespace MeasureTheory

section InvAndGL

/-- Inversion on any locally compact commutative topological group has Haar modulus `1`. -/
@[to_additive
  /-- Negation on any locally compact commutative topological additive group has additive Haar
  modulus `1`. -/]
theorem mulEquivHaarChar_continuousMulEquiv_inv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] :
    mulEquivHaarChar (ContinuousMulEquiv.inv G) = 1 := by
  have hsq : mulEquivHaarChar (ContinuousMulEquiv.inv G) ^ 2 = 1 := by
    rw [sq, ← mulEquivHaarChar_trans]
    have hcomp : (ContinuousMulEquiv.inv G).trans (ContinuousMulEquiv.inv G) =
        ContinuousMulEquiv.refl G := by
      ext x
      simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.inv_eval, inv_inv,
        ContinuousMulEquiv.refl_apply]
    rw [hcomp, mulEquivHaarChar_refl]
  exact (pow_eq_one_iff_of_nonneg (mulEquivHaarChar_pos _).le (by decide)).mp hsq

/-- `glMulVecContinuousAddEquiv` is injective on `Matrix.GeneralLinearGroup (Fin n) K`. -/
theorem glMulVecContinuousAddEquiv_injective {K : Type*} [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} :
    Function.Injective
      (glMulVecContinuousAddEquiv :
        Matrix.GeneralLinearGroup (Fin n) K → ((Fin n → K) ≃ₜ+ (Fin n → K))) := by
  intro A B hAB
  apply Units.ext
  ext i j
  have hev := congrArg (fun f : Fin n → K ↦ f i)
    (DFunLike.congr_fun hAB (Pi.single j (1 : K)))
  simpa only [glMulVecContinuousAddEquiv_apply, Matrix.mulVec_single, MulOpposite.op_one,
    one_smul, Matrix.col_apply] using hev

/-- Equality of `glMulVecContinuousAddEquiv` automorphisms is equivalent to matrix equality. -/
theorem glMulVecContinuousAddEquiv_inj {K : Type*} [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} {A B : Matrix.GeneralLinearGroup (Fin n) K} :
    glMulVecContinuousAddEquiv A = glMulVecContinuousAddEquiv B ↔ A = B :=
  glMulVecContinuousAddEquiv_injective.eq_iff

/-- Bundled injective group homomorphism `GL_n(K) →* ((Fin n → K) ≃ₜ+ (Fin n → K))` given by
`glMulVecContinuousAddEquiv`. -/
@[expose]
def glMulVecContinuousAddAutHom (K : Type*) [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) K →* ((Fin n → K) ≃ₜ+ (Fin n → K)) where
  toFun := glMulVecContinuousAddEquiv
  map_one' := glMulVecContinuousAddEquiv_one
  map_mul' A B := glMulVecContinuousAddEquiv_mul A B

/-- Definitional unfolding of `MeasureTheory.glMulVecContinuousAddAutHom`. -/
theorem glMulVecContinuousAddAutHom_def (K : Type*) [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] (n : ℕ) :
    (glMulVecContinuousAddAutHom K n :
      Matrix.GeneralLinearGroup (Fin n) K → ((Fin n → K) ≃ₜ+ (Fin n → K))) =
      glMulVecContinuousAddEquiv := rfl

/-- Evaluation of `MeasureTheory.glMulVecContinuousAddAutHom`. -/
@[simp, grind =]
theorem glMulVecContinuousAddAutHom_apply {K : Type*} [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) K) :
    glMulVecContinuousAddAutHom K n A = glMulVecContinuousAddEquiv A := rfl

/-- `MeasureTheory.glMulVecContinuousAddAutHom` is injective. -/
theorem glMulVecContinuousAddAutHom_injective (K : Type*) [Ring K] [TopologicalSpace K]
    [IsTopologicalRing K] (n : ℕ) :
    Function.Injective (glMulVecContinuousAddAutHom K n) :=
  glMulVecContinuousAddEquiv_injective

/-- Every `A : Matrix.GeneralLinearGroup (Fin d) ℝ` acts on `Fin d → ℝ` with additive Haar
modulus `‖Matrix.det A.val‖₊`. -/
theorem addEquivAddHaarChar_glMulVec_real {d : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    addEquivAddHaarChar (glMulVecContinuousAddEquiv A) = ‖Matrix.det A.val‖₊ := by
  rw [addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det, distribHaarChar_real]
  rfl

/-- Every continuous additive automorphism `φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)` is uniquely
represented as `glMulVecContinuousAddEquiv A` for an invertible matrix
`A : Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
theorem continuousAddEquiv_pi_real_eq_glMulVec {d : ℕ}
    (φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)) :
    ∃! A : Matrix.GeneralLinearGroup (Fin d) ℝ, φ = glMulVecContinuousAddEquiv A := by
  obtain ⟨A, hA⟩ := ContinuousAddEquiv.pi_real_exists_gl φ
  have hφ : φ = glMulVecContinuousAddEquiv A := ContinuousAddEquiv.ext hA
  refine ⟨A, hφ, fun B hB ↦ ?_⟩
  exact (glMulVecContinuousAddEquiv_injective (hφ ▸ hB)).symm

/-- Every continuous additive automorphism `φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)` is uniquely
represented by `A : Matrix.GeneralLinearGroup (Fin d) ℝ`, and satisfies
`addEquivAddHaarChar φ = ‖Matrix.det A.val‖₊`. -/
theorem addEquivAddHaarChar_pi_real_existsUnique {d : ℕ}
    (φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)) :
    ∃! A : Matrix.GeneralLinearGroup (Fin d) ℝ,
      φ = glMulVecContinuousAddEquiv A ∧ addEquivAddHaarChar φ = ‖Matrix.det A.val‖₊ := by
  obtain ⟨A, hφ, huniq⟩ := continuousAddEquiv_pi_real_eq_glMulVec φ
  refine ⟨A, ⟨hφ, ?_⟩, fun B hB ↦ huniq B hB.1⟩
  rw [hφ, addEquivAddHaarChar_glMulVec_real]

end InvAndGL

end MeasureTheory

/-! ### 6. Concrete witnesses on `ℝ`, `ℤ`, and `AddCircle (1 : ℝ)` -/

namespace ContinuousAddEquiv

/-- Continuity of the real scaling family `t ↦ ContinuousAddEquiv.scaleReal t.1 t.2` on
`{t : ℝ | t ≠ 0}` into `ℝ ≃ₜ+ ℝ` equipped with the Braconnier topology. -/
theorem continuous_scaleReal :
    Continuous (fun t : {t : ℝ | t ≠ 0} ↦ ContinuousAddEquiv.scaleReal t.val t.property) := by
  rw [ContinuousAddEquiv.isInducing_toHomeomorph.continuous_iff,
    Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · simp only [Function.comp_def, Homeomorph.bilateralEmbedding_fst]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hcont : Continuous (fun p : {t : ℝ | t ≠ 0} × ℝ ↦ p.1.val * p.2) :=
      (continuous_subtypeVal.comp continuous_fst).mul continuous_snd
    exact hcont.congr fun ⟨t, x⟩ ↦ by
      simp only [Function.uncurry_apply_pair, Homeomorph.toContinuousMap_apply]; rfl
  · simp only [Function.comp_def, Homeomorph.bilateralEmbedding_snd]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hcont : Continuous (fun p : {t : ℝ | t ≠ 0} × ℝ ↦ p.1.val⁻¹ * p.2) :=
      ((continuous_subtypeVal.comp continuous_fst).inv₀ fun p ↦ p.1.property).mul continuous_snd
    exact hcont.congr fun ⟨t, x⟩ ↦ by
      simp only [Function.uncurry_apply_pair, Homeomorph.toContinuousMap_apply]; rfl

end ContinuousAddEquiv

namespace MeasureTheory

section Witnesses

/-- Evaluation of the additive Haar modulus on the scaling automorphism
`ContinuousAddEquiv.scaleReal t ht : ℝ ≃ₜ+ ℝ`. -/
theorem addEquivAddHaarChar_scaleReal (t : ℝ) (ht : t ≠ 0) :
    addEquivAddHaarChar (ContinuousAddEquiv.scaleReal t ht) = ‖t‖₊ := by
  rw [addEquivAddHaarChar_continuousAddEquiv_real]
  simp only [ContinuousAddEquiv.scaleReal_apply, mul_one]

/-- Continuity of `t ↦ addEquivAddHaarChar (ContinuousAddEquiv.scaleReal t ht)` on
`{t : ℝ | t ≠ 0}` derived via Braconnier continuity of `addEquivAddHaarChar`. -/
theorem continuous_addEquivAddHaarChar_scaleReal :
    Continuous
      (fun t : {t : ℝ | t ≠ 0} ↦ addEquivAddHaarChar
          (ContinuousAddEquiv.scaleReal t.val t.property)) :=
  continuous_addEquivAddHaarChar.comp ContinuousAddEquiv.continuous_scaleReal

/-- Negation `ContinuousAddEquiv.negInt` on the discrete group `ℤ` has additive Haar modulus
`1`. -/
theorem addEquivAddHaarChar_negInt :
    addEquivAddHaarChar ContinuousAddEquiv.negInt = 1 :=
  addEquivAddHaarChar_eq_one_of_discreteTopology ContinuousAddEquiv.negInt

/-- Non-vacuous discrete witness on `ℤ`: `ContinuousAddEquiv.negInt ≠ 1` yet
`addEquivAddHaarChar ContinuousAddEquiv.negInt = 1`. -/
theorem int_discrete_modulus_witness :
    ContinuousAddEquiv.negInt ≠ 1 ∧ addEquivAddHaarChar ContinuousAddEquiv.negInt = 1 :=
  ⟨ContinuousAddEquiv.int_discrete_witness.1, addEquivAddHaarChar_negInt⟩

/-- Negation `ContinuousAddEquiv.neg (AddCircle (1 : ℝ))` on the unit circle has additive Haar
modulus `1`. -/
theorem addEquivAddHaarChar_neg_unitAddCircle :
    addEquivAddHaarChar (ContinuousAddEquiv.neg (AddCircle (1 : ℝ))) = 1 :=
  addEquivAddHaarChar_continuousAddEquiv_neg

/-- Non-vacuous compact circle witness on `AddCircle (1 : ℝ)`: `ContinuousAddEquiv.neg _` is a
nontrivial automorphism with additive Haar modulus `1`. -/
theorem unitAddCircle_neg_modulus_witness :
    ContinuousAddEquiv.neg (AddCircle (1 : ℝ)) ≠ 1 ∧
      addEquivAddHaarChar (ContinuousAddEquiv.neg (AddCircle (1 : ℝ))) = 1 := by
  refine ⟨fun h ↦ ?_, addEquivAddHaarChar_neg_unitAddCircle⟩
  have h1 := DFunLike.congr_fun h ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  simp only [ContinuousAddEquiv.neg_apply, ContinuousAddEquiv.one_apply] at h1
  have hsub : ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) - ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    sub_eq_zero.mpr (by simpa only [neg_div, AddCircle.coe_neg] using h1)
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  rw [zsmul_eq_mul, mul_one] at hk
  have hlt : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 0 := ⟨by linarith, by linarith⟩
  have hk_int : (-1 : ℤ) < k ∧ k < 0 := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
  omega

/-- Planar `GL_2(ℝ)` witness: the diagonal scaling `diag(2, 3)` acts on `Fin 2 → ℝ` with
additive Haar modulus `6 ≠ 1`, while the upper-triangular shear `[[1, 1], [0, 1]]` is a
nontrivial automorphism with additive Haar modulus `1`. -/
theorem fin_two_real_gl_modulus_witness :
    ∃ (φ ψ : (Fin 2 → ℝ) ≃ₜ+ (Fin 2 → ℝ)),
      addEquivAddHaarChar φ = 6 ∧ addEquivAddHaarChar φ ≠ 1 ∧
      ψ ≠ 1 ∧ addEquivAddHaarChar ψ = 1 := by
  -- Step 1: Build the diagonal scaling `diag(2, 3)` with determinant `6`.
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  have hdet₁ : M₁.det = 6 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  let A₁ : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M₁ (by rw [hdet₁]; norm_num)
  -- Step 2: Build the upper-triangular shear `[[1, 1], [0, 1]]` with determinant `1`.
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  have hdet₂ : M₂.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [M₂]
  let A₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M₂ (by rw [hdet₂]; exact one_ne_zero)
  -- Step 3: Evaluate both moduli via `addEquivAddHaarChar_glMulVec_real` and verify `ψ ≠ 1`.
  have hmod₁ : addEquivAddHaarChar (glMulVecContinuousAddEquiv A₁) = 6 := by
    rw [addEquivAddHaarChar_glMulVec_real]
    ext
    simp [A₁, hdet₁]
  refine ⟨glMulVecContinuousAddEquiv A₁, glMulVecContinuousAddEquiv A₂, hmod₁, ?_, ?_, ?_⟩
  · rw [hmod₁]
    norm_num
  · intro h
    have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0)
      (DFunLike.congr_fun h (fun j : Fin 2 ↦ if j = 1 then 1 else 0))
    simp only [glMulVecContinuousAddEquiv_apply, ContinuousAddEquiv.one_apply, A₂,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
    simp [M₂] at h0
  · rw [addEquivAddHaarChar_glMulVec_real]
    ext
    simp [A₂, hdet₂]

end Witnesses

end MeasureTheory

scoped[Braconnier] attribute [simp]
  MeasureTheory.mulEquivHaarChar_one MeasureTheory.addEquivAddHaarChar_one
  MeasureTheory.mulEquivHaarChar_mul MeasureTheory.addEquivAddHaarChar_mul
  MeasureTheory.mulEquivHaarChar_inv MeasureTheory.addEquivAddHaarChar_inv
  MeasureTheory.mulEquivHaarChar_eq_one_of_discreteTopology
  MeasureTheory.addEquivAddHaarChar_eq_one_of_discreteTopology
  MeasureTheory.mulEquivHaarChar_continuousMulEquiv_inv
  MeasureTheory.addEquivAddHaarChar_continuousAddEquiv_neg
  MeasureTheory.glMulVecContinuousAddEquiv_inj

scoped[Braconnier] attribute [simp, grind =]
  MeasureTheory.addEquivAddHaarChar_scaleReal

scoped[Braconnier] attribute [fun_prop]
  MeasureTheory.continuous_mulEquivHaarChar MeasureTheory.continuous_addEquivAddHaarChar
  Continuous.mulEquivHaarChar Continuous.addEquivAddHaarChar
  MeasureTheory.measurable_mulEquivHaarChar MeasureTheory.measurable_addEquivAddHaarChar
  Measurable.mulEquivHaarChar Measurable.addEquivAddHaarChar
  MeasureTheory.measurable_eval_mulEquiv MeasureTheory.measurable_eval_addEquiv
  ContinuousAddEquiv.continuous_scaleReal MeasureTheory.continuous_addEquivAddHaarChar_scaleReal
