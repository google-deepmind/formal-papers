module

public import TauCeti.GroupTheory.Amenable.WeakStar
public import TauCeti.MeasureTheory.Integral.ContinuousMap

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Furstenberg's Compact-Space Criterion, State Barycenters, and Day's Fixed-Point Theorem

This module formalizes the jointly continuous weak-$*$ translation action of a topological group
$G$ on its compact Hausdorff space $\mathfrak{M}(G)$ of means (`TauCeti.Mean G`), orbit pullbacks
into $\mathrm{UCB}(G)$ and $G$-invariant states on $C(X, \mathbb{R})$, Furstenberg's three-way
equivalence between amenability, $G$-invariant states on nonempty compact Hausdorff $G$-spaces, and
regular $G$-invariant Borel probability measures, existence and uniqueness of compact-convex state
barycenters in Hausdorff locally convex real topological vector spaces, Day's locally convex
fixed-point theorem, and the Markov–Kakutani fixed-point theorem.

## Main declarations

- `TauCeti.Mean.instSMul`, `TauCeti.Mean.instMulAction`, `TauCeti.Mean.instContinuousSMul`,
  `TauCeti.Mean.smul_def`, `TauCeti.Mean.smul_apply`,
  `TauCeti.Mean.toContinuousLinearMap_smul`, `TauCeti.Mean.toWeakDual_smul`,
  `TauCeti.Mean.forall_smul_eq_self_iff_isLeftInvariant`,
  `TauCeti.Mean.mem_fixedPoints_iff_isLeftInvariant`:
  jointly continuous left action of `G` on `Mean G` by `(g • m) f = m (UCB.leftTranslation g⁻¹ f)`
  and characterization of its fixed points as the left-invariant means.
- `TauCeti.UCB.orbitAlgHom`, `TauCeti.UCB.orbitAlgHom_def`, `TauCeti.UCB.orbitAlgHom_apply`,
  `TauCeti.UCB.orbitAlgHom_comp_smul`:
  the unital `ℝ`-algebra homomorphism `C(X, ℝ) →ₐ[ℝ] UCB G` sending `f` to `g ↦ f (g • x₀)` on a
  compact `G`-space `X`, and its equivariance under left translation.
- `ContinuousMap.IsInvariantState`, `ContinuousMap.isInvariantState_iff`,
  `ContinuousMap.boolUniformState`, `ContinuousMap.boolEvalState`,
  `ContinuousMap.isInvariantState_boolUniformState`,
  `ContinuousMap.not_isInvariantState_boolEvalState`:
  `G`-invariant states on `C(X, ℝ)` together with domain-authentic positive and negative witnesses
  on `Bool` under `Bool ≃ₜ Bool`.
- `TauCeti.Amenable.exists_isInvariantState`,
  `TauCeti.Amenable.exists_isProbabilityMeasure_regular_smulInvariantMeasure`,
  `TauCeti.furstenberg_tfae`, `TauCeti.amenable_iff_forall_compact_exists_isInvariantState`,
  `TauCeti.amenable_iff_forall_compact_borel_exists_invariant_probabilityMeasure`,
  `TauCeti.forall_compact_exists_isInvariantState_iff_exists_invariant_probabilityMeasure`:
  Furstenberg's universe-polymorphic forward theorems and three-way equivalence (`List.TFAE` and
  pairwise `iff`s).
- `ContinuousLinearMap.restrictContinuousMap`, `existsUnique_stateBarycenter`,
  `PositiveLinearMap.stateBarycenter`, `PositiveLinearMap.stateBarycenter_mem`,
  `PositiveLinearMap.apply_stateBarycenter`,
  `PositiveLinearMap.eq_stateBarycenter_of_forall_dual_eq`:
  existence, uniqueness, and extracted witness for compact-convex state barycenters in Hausdorff
  locally convex real topological vector spaces.
- `ContinuousAffineMap.IsContinuousAffineAction`,
  `TauCeti.Amenable.exists_fixedPoint_continuousAffineMap`,
  `TauCeti.Amenable.exists_fixedPoint_smul`,
  `TauCeti.amenable_iff_forall_locallyConvex_exists_fixedPoint`,
  `exists_fixedPoint_of_commGroup_continuousAffineMap`,
  `exists_fixedPoint_of_commGroup_smul`,
  `exists_fixedPoint_continuousAffineMap`,
  `exists_common_fixedPoint_commuting_continuousAffineMap`:
  Day's locally convex fixed-point theorem (universe-polymorphic forward directions and full `iff`
  characterization of amenability) and Markov–Kakutani fixed-point corollaries for commutative
  topological group actions, single continuous affine maps, and commuting families.
-/

public section

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction Pointwise CompactlySupported

universe u v

/-! ### Dual translation action of `G` on `Mean G` -/

namespace TauCeti.Mean

section DualAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left scalar action of a topological group `G` on `Mean G`, given by
`(g • m) f = m (UCB.leftTranslation g⁻¹ f)`. -/
noncomputable instance instSMul : SMul G (Mean G) where
  smul g m := mk₀
    (m.toPositiveLinearMap.toLinearMap ∘ₗ (UCB.leftTranslation g⁻¹).toLinearMap)
    (fun f hf ↦ map_nonneg m <| by
      rw [← map_zero (UCB.leftTranslation g⁻¹)]
      exact (UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹)).2 hf)
    (by change m (UCB.leftTranslation g⁻¹ 1) = 1; rw [UCB.leftTranslation_apply_one, m.map_one])

/-- Definitional formula for the left translation action of `G` on `Mean G` via `Mean.mk₀`. -/
theorem smul_def (g : G) (m : Mean G) :
    g • m = mk₀
      (m.toPositiveLinearMap.toLinearMap ∘ₗ (UCB.leftTranslation g⁻¹).toLinearMap)
      (fun f hf ↦ map_nonneg m <| by
        rw [← map_zero (UCB.leftTranslation g⁻¹)]
        exact (UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹)).2 hf)
      (by
        change m (UCB.leftTranslation g⁻¹ 1) = 1
        rw [UCB.leftTranslation_apply_one, m.map_one]) := by rfl

/-- Evaluation of the dual left translate `g • m` on a function `f : UCB G`. -/
@[simp, grind =]
theorem smul_apply (g : G) (m : Mean G) (f : UCB G) :
    (g • m) f = m (UCB.leftTranslation g⁻¹ f) := by
  rw [smul_def, mk₀_apply]; rfl

/-- Left multiplicative group action of `G` on `Mean G` dual to `UCB.leftTranslation`. -/
noncomputable instance instMulAction : MulAction G (Mean G) where
  one_smul m := ext fun f ↦ by simp
  mul_smul g h m := ext fun f ↦ by
    rw [smul_apply, smul_apply, smul_apply, mul_inv_rev, map_mul]; rfl

/-- The continuous linear functional underlying `g • m` is precomposition of `m` with left
translation by `g⁻¹`. -/
@[simp]
theorem toContinuousLinearMap_smul (g : G) (m : Mean G) :
    (g • m).toContinuousLinearMap =
      m.toContinuousLinearMap.comp
        (UCB.leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  ext f; simp [smul_apply]

/-- The weak-$*$ dual functional underlying `g • m` is precomposition of `m` with left translation
by `g⁻¹`. -/
@[simp]
theorem toWeakDual_smul (g : G) (m : Mean G) :
    (g • m).toWeakDual =
      StrongDual.toWeakDual
        (m.toContinuousLinearMap.comp
          (UCB.leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap) := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [toWeakDual_apply, smul_apply, StrongDual.toWeakDual_apply,
    ContinuousLinearMap.comp_apply, coe_toContinuousLinearMap]; rfl

/-- Pointwise evaluation of `(g • m)` at `eval G x` shifts the basepoint to `g * x`. -/
@[simp]
theorem smul_eval (g x : G) : g • eval G x = eval G (g * x) := by
  ext f; rw [smul_apply, eval_apply, eval_apply, UCB.leftTranslation_apply, inv_inv]

/-- The dual translation action `G × Mean G → Mean G` is jointly continuous for the weak-$*$
topology on `Mean G`. -/
instance instContinuousSMul : ContinuousSMul G (Mean G) where
  continuous_smul := by
    refine isEmbedding_toWeakDual.continuous_iff.2 (WeakDual.continuous_of_continuous_eval fun f ↦
      continuous_iff_continuousAt.2 fun ⟨g₀, m₀⟩ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    have hcont : ContinuousAt (fun g : G ↦ UCB.leftTranslation g⁻¹ f) g₀ :=
      ((UCB.continuous_leftTranslation_apply f).comp continuous_inv).continuousAt
    have hU : {g : G |
        dist (UCB.leftTranslation g⁻¹ f) (UCB.leftTranslation g₀⁻¹ f) < ε / 2} ∈ 𝓝 g₀ :=
      hcont (Metric.ball_mem_nhds _ (half_pos hε))
    have hW : {m : Mean G |
        dist (m (UCB.leftTranslation g₀⁻¹ f)) (m₀ (UCB.leftTranslation g₀⁻¹ f)) < ε / 2} ∈
        𝓝 m₀ :=
      (continuous_eval_const (UCB.leftTranslation g₀⁻¹ f)).continuousAt
        (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod hU hW] with ⟨g, m⟩ ⟨hg, hm⟩
    simp only [Set.mem_ofPred_eq, dist_eq_norm, Real.norm_eq_abs, Function.comp_apply,
      toWeakDual_apply, smul_apply] at hg hm ⊢
    have hlip := m.abs_apply_sub_apply_le (UCB.leftTranslation g⁻¹ f) (UCB.leftTranslation g₀⁻¹ f)
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (hlip.trans hg.le) hm).trans_eq
      (add_halves ε))

/-- A mean `m : Mean G` is fixed by every element of `G` under the dual action if and only if `m`
is left-invariant. -/
@[simp]
theorem forall_smul_eq_self_iff_isLeftInvariant {m : Mean G} :
    (∀ g : G, g • m = m) ↔ m.IsLeftInvariant := by
  refine ⟨fun h ↦ isLeftInvariant_iff.2 fun g f ↦ ?_, fun hm g ↦ ext fun f ↦ ?_⟩
  · simpa using DFunLike.congr_fun (h g⁻¹) f
  · rw [smul_apply, hm.apply_leftTranslation]

/-- Membership in `MulAction.fixedPoints G (Mean G)` is equivalent to `Mean.IsLeftInvariant`. -/
@[grind =]
theorem mem_fixedPoints_iff_isLeftInvariant {m : Mean G} :
    m ∈ MulAction.fixedPoints G (Mean G) ↔ m.IsLeftInvariant :=
  forall_smul_eq_self_iff_isLeftInvariant

end DualAction

end TauCeti.Mean

/-! ### Orbit pullbacks into `UCB G` and `G`-invariant states on `C(X, ℝ)` -/

namespace TauCeti.UCB

section OrbitAlgHom

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

private noncomputable def orbitBCF (x₀ : X) (f : C(X, ℝ)) : G →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨(· • x₀), continuous_id.smul continuous_const⟩

private theorem orbitBCF_mem_ucb (x₀ : X) (f : C(X, ℝ)) : orbitBCF (G := G) x₀ f ∈ ucb G := by
  rw [mem_ucb_iff]; intro ε hε
  obtain ⟨V, hV, hVspec⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun u y ↦ f (u • y)) (s := Set.univ) (q := (1 : G))
    (f.continuous.comp continuous_smul).continuousOn (Set.mem_univ _)
    (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hV
  filter_upwards [hV] with u hu x
  simpa [orbitBCF, mul_smul, Real.dist_eq, abs_sub_comm] using
    hVspec u hu (x • x₀) (Set.mem_univ _)

/-- The unital `ℝ`-algebra homomorphism `C(X, ℝ) →ₐ[ℝ] UCB G` sending `f` to its orbit function
`g ↦ f (g • x₀)` at a basepoint `x₀` of a compact `G`-space `X`. -/
noncomputable def orbitAlgHom (x₀ : X) : C(X, ℝ) →ₐ[ℝ] UCB G where
  toFun f := ⟨orbitBCF x₀ f, orbitBCF_mem_ucb x₀ f⟩
  map_one' := by ext g; simp [orbitBCF]
  map_mul' f₁ f₂ := by ext g; simp [orbitBCF]
  map_zero' := by ext g; simp [orbitBCF]
  map_add' f₁ f₂ := by ext g; simp [orbitBCF]
  commutes' c := by ext g; simp [orbitBCF, Algebra.algebraMap_eq_smul_one]

/-- Definitional underlying bounded continuous function of `UCB.orbitAlgHom x₀ f`. -/
theorem orbitAlgHom_def (x₀ : X) (f : C(X, ℝ)) :
    (orbitAlgHom (G := G) x₀ f : G →ᵇ ℝ) =
      (BoundedContinuousFunction.mkOfCompact f).compContinuous
        ⟨(· • x₀), continuous_id.smul continuous_const⟩ := by rfl

/-- Pointwise evaluation of `UCB.orbitAlgHom x₀ f` at `g : G`. -/
@[simp, grind =]
theorem orbitAlgHom_apply (x₀ : X) (f : C(X, ℝ)) (g : G) :
    (orbitAlgHom (G := G) x₀ f : G →ᵇ ℝ) g = f (g • x₀) := by rfl

/-- Monotonicity of `UCB.orbitAlgHom x₀` with respect to the pointwise orders on `C(X, ℝ)` and
`UCB G`. -/
theorem monotone_orbitAlgHom (x₀ : X) : Monotone (orbitAlgHom (G := G) x₀) :=
  fun _ _ hfg ↦ le_def.2 fun g ↦ hfg (g • x₀)

/-- Equivariance of `UCB.orbitAlgHom x₀`: precomposing `f : C(X, ℝ)` with `x ↦ g • x` corresponds
to applying `UCB.leftTranslation g⁻¹` to the orbit function. -/
@[simp]
theorem orbitAlgHom_comp_smul (x₀ : X) (f : C(X, ℝ)) (g : G) :
    orbitAlgHom (G := G) x₀ (f.comp ⟨(g • ·), continuous_const_smul g⟩) =
      leftTranslation g⁻¹ (orbitAlgHom (G := G) x₀ f) := by
  ext x; rw [orbitAlgHom_apply, leftTranslation_apply, orbitAlgHom_apply, inv_inv, mul_smul]; rfl

end OrbitAlgHom

end TauCeti.UCB

namespace ContinuousMap

section InvariantState

variable {X : Type*} [TopologicalSpace X]

/-- A positive `ℝ`-linear functional `Λ : C(X, ℝ) →ₚ[ℝ] ℝ` is a `G`-invariant state if it is
normalized by `Λ 1 = 1` and satisfies `Λ (f ∘ (g • ·)) = Λ f` for all `g : G` and `f : C(X, ℝ)`. -/
def IsInvariantState (G : Type*) [SMul G X] [ContinuousConstSMul G X]
    (Λ : C(X, ℝ) →ₚ[ℝ] ℝ) : Prop :=
  Λ 1 = 1 ∧ ∀ (g : G) (f : C(X, ℝ)), Λ (f.comp ⟨(g • ·), continuous_const_smul g⟩) = Λ f

/-- Equivalence characterization of `ContinuousMap.IsInvariantState`. -/
@[simp, grind =]
theorem isInvariantState_iff {G : Type*} [SMul G X] [ContinuousConstSMul G X]
    {Λ : C(X, ℝ) →ₚ[ℝ] ℝ} :
    IsInvariantState G Λ ↔
      Λ 1 = 1 ∧ ∀ (g : G) (f : C(X, ℝ)), Λ (f.comp ⟨(g • ·), continuous_const_smul g⟩) = Λ f :=
  Iff.rfl

/-- The normalized uniform state `f ↦ (f true + f false) / 2` on `C(Bool, ℝ)`. -/
noncomputable def boolUniformState : C(Bool, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (f true + f false) / 2
  map_add' f g := by simp only [add_apply]; ring
  map_smul' c f := by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  monotone' f g hfg := by have ht := hfg true; have hf := hfg false; dsimp at ht hf ⊢; linarith

/-- Evaluation of `ContinuousMap.boolUniformState` on `f : C(Bool, ℝ)`. -/
@[simp, grind =]
theorem boolUniformState_apply (f : C(Bool, ℝ)) :
    boolUniformState f = (f true + f false) / 2 := by rfl

/-- Point evaluation `f ↦ f b` at `b : Bool` as a positive linear functional on `C(Bool, ℝ)`. -/
def boolEvalState (b : Bool) : C(Bool, ℝ) →ₚ[ℝ] ℝ where
  toFun f := f b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ hfg := hfg b

/-- Evaluation of `ContinuousMap.boolEvalState b` on `f : C(Bool, ℝ)`. -/
@[simp, grind =]
theorem boolEvalState_apply (b : Bool) (f : C(Bool, ℝ)) : boolEvalState b f = f b := by rfl

/-- Non-vacuity witness: on the nontrivial two-point compact space `Bool`, the uniform state
`boolUniformState` is invariant under the full homeomorphism group `Bool ≃ₜ Bool`. -/
theorem isInvariantState_boolUniformState :
    IsInvariantState (Bool ≃ₜ Bool) boolUniformState := by
  refine ⟨by norm_num, fun τ f ↦ ?_⟩
  simp only [boolUniformState_apply, comp_apply, coe_mk, Homeomorph.smul_def]
  rcases h : τ true with _ | _
  · have hf : τ false = true := by
      rcases h' : τ false with _ | _
      · exact False.elim (Bool.noConfusion (τ.injective (h.trans h'.symm)))
      · rfl
    rw [hf]; ring
  · have hf : τ false = false := by
      rcases h' : τ false with _ | _
      · rfl
      · exact False.elim (Bool.noConfusion (τ.injective (h.trans h'.symm)))
    rw [hf]

/-- Non-tautology witness: on `Bool`, point evaluation `boolEvalState b` is normalized (`Λ 1 = 1`)
but is not invariant under `Bool ≃ₜ Bool` because swapping `true` and `false` moves `b`. -/
theorem not_isInvariantState_boolEvalState (b : Bool) :
    ¬ IsInvariantState (Bool ≃ₜ Bool) (boolEvalState b) := by
  intro h
  let τ : Bool ≃ₜ Bool := (Equiv.swap true false).toHomeomorphOfDiscrete
  let f : C(Bool, ℝ) := ⟨fun x ↦ if x = b then 1 else 0, continuous_of_discreteTopology⟩
  have hτ := h.2 τ f
  rcases b with _ | _ <;>
    simp [boolEvalState_apply, τ, f, Homeomorph.smul_def, Equiv.toHomeomorphOfDiscrete] at hτ

end InvariantState

end ContinuousMap

/-! ### Furstenberg's compact `G`-space state and Borel probability measure criteria -/

namespace TauCeti

section Furstenberg

/-- Pulling back a mean `m : Mean G` along `UCB.orbitAlgHom x₀` produces a positive linear
functional on `C(X, ℝ)` normalized at `1`. -/
noncomputable def Mean.pullbackOrbit {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] (m : Mean G) (x₀ : X) : C(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := m.toPositiveLinearMap.toLinearMap ∘ₗ (UCB.orbitAlgHom x₀).toLinearMap
  monotone' _ _ hfg := OrderHomClass.mono m (UCB.monotone_orbitAlgHom x₀ hfg)

/-- Evaluation of `Mean.pullbackOrbit m x₀` on `f : C(X, ℝ)`. -/
@[simp, grind =]
theorem Mean.pullbackOrbit_apply {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] (m : Mean G) (x₀ : X) (f : C(X, ℝ)) :
    m.pullbackOrbit x₀ f = m (UCB.orbitAlgHom x₀ f) := by rfl

/-- If `m : Mean G` is left-invariant, then `m.pullbackOrbit x₀` is a `G`-invariant state on
`C(X, ℝ)` for any basepoint `x₀ : X` of a compact `G`-space `X`. -/
theorem Mean.IsLeftInvariant.isInvariantState_pullbackOrbit {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] {m : Mean G} (hm : m.IsLeftInvariant) (x₀ : X) :
    ContinuousMap.IsInvariantState G (m.pullbackOrbit x₀) := by
  refine ⟨by simp, fun g f ↦ ?_⟩
  rw [Mean.pullbackOrbit_apply, UCB.orbitAlgHom_comp_smul, hm.apply_leftTranslation,
    Mean.pullbackOrbit_apply]

/-- Universe-polymorphic forward direction `(1) → (2)` of Furstenberg's criterion: every nonempty
compact space `X` with a jointly continuous action of an amenable topological group `G` admits a
`G`-invariant state on `C(X, ℝ)`. -/
theorem Amenable.exists_isInvariantState {G : Type u} (X : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Amenable G] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    ∃ Λ : C(X, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState G Λ := by
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨m.pullbackOrbit x₀, hm.isInvariantState_pullbackOrbit x₀⟩

/-- Riesz–Markov–Kakutani bridge `(2) → (3)`: every `G`-invariant state `Λ` on `C(X, ℝ)` over a
compact Hausdorff Borel `G`-space `X` is represented by a regular `G`-invariant Borel probability
measure `ν` satisfying `SMulInvariantMeasure G X ν` and `ν (g • B) = ν B` for all sets `B`. -/
theorem exists_isProbabilityMeasure_regular_of_isInvariantState {G : Type u}
    {X : Type v} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {Λ : C(X, ℝ) →ₚ[ℝ] ℝ} (hΛ : ContinuousMap.IsInvariantState G Λ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ SMulInvariantMeasure G X ν ∧
      (∀ h : C(X, ℝ), ∫ x, h x ∂ν = Λ h) ∧ ∀ (g : G) (B : Set X), ν (g • B) = ν B := by
  have h1 : 0 < Λ.toLinearMap 1 := by simp [hΛ.1]
  obtain ⟨ν, hprob, hreg, hν⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div Λ.toLinearMap h1
      (fun h hh ↦ map_nonneg Λ hh)
  have hν' : ∀ h : C(X, ℝ), ∫ x, h x ∂ν = Λ h := fun h ↦ by simpa [hΛ.1] using hν h
  have hmap_eq : ∀ g : G, Measure.map (g • ·) ν = ν := fun g ↦ by
    let τ : X ≃ₜ X := Homeomorph.smul g
    have hreg_map : (Measure.map τ ν).Regular := hreg.map τ
    refine @Measure.ext_of_integral_eq_on_compactlySupported X _ _ _ _
      (Measure.map τ ν) ν _ hreg_map hreg fun f ↦ ?_
    rw [τ.measurableEmbedding.integral_map]
    exact (hν' (f.toContinuousMap.comp ⟨τ, τ.continuous⟩)).trans
      ((hΛ.2 g f.toContinuousMap).trans (hν' f.toContinuousMap).symm)
  have hsmul : SMulInvariantMeasure G X ν := ⟨fun g s hs ↦ by
    have hm : Measurable (g • · : X → X) := (continuous_const_smul g).measurable
    simpa [Measure.map_apply hm hs] using congr_arg (fun μ : Measure X ↦ μ s) (hmap_eq g)⟩
  exact ⟨ν, hprob, hreg, hsmul, hν', fun g B ↦ measure_smul ν g B⟩

/-- Integration against a `G`-invariant Borel probability measure `ν` on a compact space `X`
defines a `G`-invariant state on `C(X, ℝ)`. -/
theorem isInvariantState_integralPositiveLinearMap (G : Type u) {X : Type v}
    [Group G] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] :
    ContinuousMap.IsInvariantState G (ContinuousMap.integralPositiveLinearMap ν) := by
  have : MeasurableConstSMul G X := ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  refine ⟨by simp, fun g f ↦ ?_⟩
  simp only [ContinuousMap.integralPositiveLinearMap_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  exact MeasureTheory.integral_smul_eq_self f

/-- Universe-polymorphic forward direction `(1) → (3)` of Furstenberg's criterion: every nonempty
compact Hausdorff Borel space `X` with a jointly continuous action of an amenable topological group
`G` admits a regular `G`-invariant Borel probability measure. -/
theorem Amenable.exists_isProbabilityMeasure_regular_smulInvariantMeasure {G : Type u}
    (X : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Amenable G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousSMul G X] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ SMulInvariantMeasure G X ν ∧
      ∀ (g : G) (B : Set X), ν (g • B) = ν B := by
  obtain ⟨Λ, hΛ⟩ := Amenable.exists_isInvariantState (G := G) X
  obtain ⟨ν, hprob, hreg, hsmul, -, hB⟩ :=
    exists_isProbabilityMeasure_regular_of_isInvariantState hΛ
  exact ⟨ν, hprob, hreg, hsmul, hB⟩

/-- Converse `(2) → (1)` on `X = Mean G`: any `G`-invariant state `Λ` on `C(Mean G, ℝ)` induces a
left-invariant mean on `UCB G` via `f ↦ Λ (m ↦ m f)`, hence `Amenable G`. -/
theorem Amenable.of_isInvariantState_mean {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Λ : C(Mean G, ℝ) →ₚ[ℝ] ℝ}
    (hΛ : ContinuousMap.IsInvariantState G Λ) : Amenable G := by
  let ev : UCB G →ₗ[ℝ] C(Mean G, ℝ) :=
    { toFun f := ⟨fun m ↦ m f, continuous_eval_const f⟩
      map_add' f₁ f₂ := by ext m; simp
      map_smul' c f := by ext m; simp }
  have hev_nonneg : ∀ f : UCB G, 0 ≤ f → 0 ≤ Λ (ev f) := fun f hf ↦
    map_nonneg Λ fun m ↦ map_nonneg m hf
  have hev_one : Λ (ev 1) = 1 := by
    have h1 : ev 1 = 1 := by ext m; simp [ev]
    rw [h1, hΛ.1]
  let m₀ : Mean G := Mean.mk₀ (Λ.toLinearMap ∘ₗ ev) hev_nonneg hev_one
  refine ⟨⟨m₀, Mean.isLeftInvariant_iff.2 fun g f ↦ ?_⟩⟩
  have hcomp : ev (UCB.leftTranslation g f) =
      (ev f).comp ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩ := by ext m; simp [ev]
  simp only [m₀, Mean.mk₀_apply, LinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap]
  rw [hcomp, hΛ.2 g⁻¹ (ev f)]

/-- **Furstenberg's compact `G`-space equivalence** (`List.TFAE` form): for a topological group
`G : Type u`, the following are equivalent:
1. `Amenable G`;
2. every nonempty compact Hausdorff `G`-space `X : Type u` admits a `G`-invariant state on
   `C(X, ℝ)`;
3. every nonempty compact Hausdorff Borel `G`-space `X : Type u` admits a regular `G`-invariant
   Borel probability measure `ν`. -/
theorem furstenberg_tfae (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    List.TFAE
      [Amenable G,
       ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
         [MulAction G X] [ContinuousSMul G X],
         ∃ Λ : C(X, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState G Λ,
       ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
         [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X],
         ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ SMulInvariantMeasure G X ν ∧
           ∀ (g : G) (B : Set X), MeasurableSet B → ν (g • B) = ν B] := by
  tfae_have 1 → 2 := fun h X _ _ _ _ _ _ ↦
    @Amenable.exists_isInvariantState G X _ _ _ h _ _ _ _ _
  tfae_have 2 → 3 := by
    intro h X _ _ _ _ _ _ _ _
    obtain ⟨Λ, hΛ⟩ := h X
    obtain ⟨ν, hprob, hreg, hsmul, -, hB⟩ :=
      exists_isProbabilityMeasure_regular_of_isInvariantState hΛ
    exact ⟨ν, hprob, hreg, hsmul, fun g B _ ↦ hB g B⟩
  tfae_have 3 → 1 := by
    intro h
    let : MeasurableSpace (Mean G) := borel (Mean G)
    have : BorelSpace (Mean G) := ⟨rfl⟩
    obtain ⟨ν, hprob, -, hsmul, -⟩ := h (Mean G)
    exact Amenable.of_isInvariantState_mean (isInvariantState_integralPositiveLinearMap G ν)
  tfae_finish

/-- Pairwise `iff` `(1) ↔ (2)` of Furstenberg's compact `G`-space theorem. -/
theorem amenable_iff_forall_compact_exists_isInvariantState {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    Amenable G ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousSMul G X],
        ∃ Λ : C(X, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState G Λ :=
  (furstenberg_tfae G).out 1 2

/-- Pairwise `iff` `(1) ↔ (3)` of Furstenberg's compact `G`-space theorem. -/
theorem amenable_iff_forall_compact_borel_exists_invariant_probabilityMeasure {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Amenable G ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X],
        ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ SMulInvariantMeasure G X ν ∧
          ∀ (g : G) (B : Set X), MeasurableSet B → ν (g • B) = ν B :=
  (furstenberg_tfae G).out 1 3

/-- Pairwise `iff` `(2) ↔ (3)` of Furstenberg's compact `G`-space theorem. -/
theorem forall_compact_exists_isInvariantState_iff_exists_invariant_probabilityMeasure
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousSMul G X],
        ∃ Λ : C(X, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState G Λ) ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X],
        ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧ SMulInvariantMeasure G X ν ∧
          ∀ (g : G) (B : Set X), MeasurableSet B → ν (g • B) = ν B :=
  (furstenberg_tfae G).out 2 3

end Furstenberg

end TauCeti

/-! ### Existence and uniqueness of compact-convex state barycenters -/

section StateBarycenter

/-- Restriction of a continuous linear functional `ℓ : E →L[ℝ] ℝ` to a subset `K : Set E` as an
element of `C(K, ℝ)`. -/
def ContinuousLinearMap.restrictContinuousMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (ℓ : StrongDual ℝ E) : C(K, ℝ) :=
  (ContinuousMap.mk ℓ ℓ.continuous).comp ⟨Subtype.val, continuous_subtypeVal⟩

/-- Definitional formula for `ContinuousLinearMap.restrictContinuousMap`. -/
theorem ContinuousLinearMap.restrictContinuousMap_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (ℓ : StrongDual ℝ E) :
    ℓ.restrictContinuousMap K =
      (ContinuousMap.mk ℓ ℓ.continuous).comp ⟨Subtype.val, continuous_subtypeVal⟩ := by rfl

/-- Pointwise evaluation of `ContinuousLinearMap.restrictContinuousMap K ℓ` at `x : K`. -/
@[simp, grind =]
theorem ContinuousLinearMap.restrictContinuousMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (ℓ : StrongDual ℝ E) (x : K) :
    ℓ.restrictContinuousMap K x = ℓ x.val := by rfl

/-- **Existence and uniqueness of compact-convex state barycenters**: for any nonempty compact
convex subset `K` of a Hausdorff locally convex real topological vector space `E` and any state
`Λ : C(K, ℝ) →ₚ[ℝ] ℝ` normalized by `Λ 1 = 1`, there exists a unique `x ∈ K` such that
`ℓ x = Λ (ℓ|_K)` for every `ℓ : StrongDual ℝ E`. -/
theorem existsUnique_stateBarycenter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1) :
    ∃! x : E, x ∈ K ∧
      ∀ ℓ : StrongDual ℝ E,
        ℓ x = Λ ((ContinuousMap.mk ℓ ℓ.continuous).comp ⟨Subtype.val, continuous_subtypeVal⟩) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have : Nonempty K := hKne.to_subtype
  let KF : Finset (StrongDual ℝ E) → Set K := fun F ↦
    {y : K | ∀ ℓ ∈ F, ℓ y.val = Λ (ℓ.restrictContinuousMap K)}
  have hKF_closed : ∀ F, IsClosed (KF F) := fun F ↦ by
    simp only [KF, Set.ofPred_forall]
    exact isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (ℓ.continuous.comp continuous_subtypeVal) continuous_const
  have hKF_nonempty : ∀ F : Finset (StrongDual ℝ E), (KF F).Nonempty := fun F ↦ by
    let Φ : E →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi fun ℓ : F ↦ (ℓ : StrongDual ℝ E)
    let v : F → ℝ := fun ℓ ↦ Λ (ℓ.val.restrictContinuousMap K)
    have hΦK_closed : IsClosed (Φ '' K) := (hKcomp.image Φ.continuous).isClosed
    have hΦK_conv : Convex ℝ (Φ '' K) := hKconv.linear_image Φ.toLinearMap
    by_contra hv_emp
    have hv_not_mem : v ∉ Φ '' K := fun ⟨y, hyK, hy⟩ ↦
      hv_emp ⟨⟨y, hyK⟩, fun ℓ hℓ ↦ congr_fun hy ⟨ℓ, hℓ⟩⟩
    obtain ⟨α, t, hαK, hαv⟩ :=
      geometric_hahn_banach_closed_point hΦK_conv hΦK_closed hv_not_mem
    let ℓ₀ : StrongDual ℝ E := ∑ i : F, α (Pi.single i 1) • i.val
    have hα_eq : ∀ w : F → ℝ, α w = ∑ i : F, α (Pi.single i 1) * w i := fun w ↦ by
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsingle : Pi.single i (w i) = w i • (Pi.single i 1 : F → ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
    have hℓ₀_le : ℓ₀.restrictContinuousMap K ≤ t • (1 : C(K, ℝ)) := fun y ↦ by
      have hy_lt : α (Φ y.val) < t := hαK (Φ y.val) ⟨y.val, y.property, rfl⟩
      rw [hα_eq] at hy_lt
      have hsum : (ℓ₀.restrictContinuousMap K) y = ∑ i : F, α (Pi.single i 1) * (Φ y.val i) := by
        simp [ℓ₀, Φ, smul_eq_mul]
      simpa [hsum] using hy_lt.le
    have hle : Λ (ℓ₀.restrictContinuousMap K) ≤ t := by
      simpa [map_smul, hΛ1] using OrderHomClass.mono Λ hℓ₀_le
    have hval : Λ (ℓ₀.restrictContinuousMap K) = α v := by
      have h1 : ℓ₀.restrictContinuousMap K =
          ∑ i : F, α (Pi.single i 1) • i.val.restrictContinuousMap K := by
        ext y; simp [ℓ₀, smul_eq_mul]
      rw [h1, map_sum, hα_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, map_smul, smul_eq_mul]
    linarith
  have hdir : Directed (· ⊇ ·) KF := fun F₁ F₂ ↦
    ⟨F₁ ∪ F₂, fun y hy ℓ hℓ ↦ hy ℓ (Finset.mem_union_left _ hℓ),
      fun y hy ℓ hℓ ↦ hy ℓ (Finset.mem_union_right _ hℓ)⟩
  obtain ⟨y₀, hy₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    KF hdir hKF_nonempty (fun F ↦ (hKF_closed F).isCompact) hKF_closed
  refine ⟨y₀.val, ⟨y₀.property, fun ℓ ↦ Set.mem_iInter.1 hy₀ {ℓ} ℓ (Finset.mem_singleton_self ℓ)⟩,
    fun z ⟨_, hz⟩ ↦ SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦
      (hz ℓ).trans (Set.mem_iInter.1 hy₀ {ℓ} ℓ (Finset.mem_singleton_self ℓ)).symm⟩

/-- The unique barycenter in `K` of a normalized positive linear functional `Λ : C(K, ℝ) →ₚ[ℝ] ℝ`
on a nonempty compact convex subset `K` of a Hausdorff locally convex real topological vector
space `E`. -/
noncomputable def PositiveLinearMap.stateBarycenter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1) : E :=
  (existsUnique_stateBarycenter hKne hKcomp hKconv Λ hΛ1).choose

/-- Definitional characterization of `PositiveLinearMap.stateBarycenter` via `Exists.choose`. -/
theorem PositiveLinearMap.stateBarycenter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1) :
    Λ.stateBarycenter hKne hKcomp hKconv hΛ1 =
      (existsUnique_stateBarycenter hKne hKcomp hKconv Λ hΛ1).choose := by rfl

/-- The state barycenter belongs to `K`. -/
theorem PositiveLinearMap.stateBarycenter_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1) :
    Λ.stateBarycenter hKne hKcomp hKconv hΛ1 ∈ K :=
  (existsUnique_stateBarycenter hKne hKcomp hKconv Λ hΛ1).choose_spec.1.1

/-- Every continuous linear functional `ℓ : StrongDual ℝ E` evaluates at `Λ.stateBarycenter` to
`Λ (ℓ.restrictContinuousMap K)`. -/
@[simp]
theorem PositiveLinearMap.apply_stateBarycenter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1)
    (ℓ : StrongDual ℝ E) :
    ℓ (Λ.stateBarycenter hKne hKcomp hKconv hΛ1) = Λ (ℓ.restrictContinuousMap K) :=
  (existsUnique_stateBarycenter hKne hKcomp hKconv Λ hΛ1).choose_spec.1.2 ℓ

/-- Uniqueness of `PositiveLinearMap.stateBarycenter`: any vector `z : E` satisfying
`ℓ z = Λ (ℓ.restrictContinuousMap K)` for all `ℓ : StrongDual ℝ E` equals `Λ.stateBarycenter`. -/
theorem PositiveLinearMap.eq_stateBarycenter_of_forall_dual_eq {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (Λ : C(K, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1)
    {z : E} (hz : ∀ ℓ : StrongDual ℝ E, ℓ z = Λ (ℓ.restrictContinuousMap K)) :
    z = Λ.stateBarycenter hKne hKcomp hKconv hΛ1 :=
  SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦
    (hz ℓ).trans (Λ.apply_stateBarycenter hKne hKcomp hKconv hΛ1 ℓ).symm

end StateBarycenter

/-! ### Day's locally convex fixed-point theorem and Markov–Kakutani corollaries -/

section DayAndMarkovKakutani

/-- Predicate asserting that `A : G → E →ᴬ[ℝ] E` is a left group action on `E` by continuous
affine maps (`A 1 = id` and `A (g * h) = (A g).comp (A h)`). -/
def ContinuousAffineMap.IsContinuousAffineAction {G E : Type*} [Monoid G] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] (A : G → E →ᴬ[ℝ] E) : Prop :=
  A 1 = .id ℝ E ∧ ∀ g h : G, A (g * h) = (A g).comp (A h)

/-- Equivalence characterization of `ContinuousAffineMap.IsContinuousAffineAction`. -/
@[simp, grind =]
theorem ContinuousAffineMap.isContinuousAffineAction_iff {G E : Type*} [Monoid G] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {A : G → E →ᴬ[ℝ] E} :
    ContinuousAffineMap.IsContinuousAffineAction A ↔
      A 1 = .id ℝ E ∧ ∀ g h : G, A (g * h) = (A g).comp (A h) := Iff.rfl

/-- Non-vacuity witness for `ContinuousAffineMap.IsContinuousAffineAction`: the additive integer
translation action `n ↦ (x ↦ x + n)` on `ℝ` is a continuous affine action of `Multiplicative ℤ`. -/
theorem ContinuousAffineMap.isContinuousAffineAction_zsmul_add :
    ContinuousAffineMap.IsContinuousAffineAction
      (fun g : Multiplicative ℤ ↦
        (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ ℝ ((Multiplicative.toAdd g : ℤ) : ℝ)) :=
  ⟨by ext x; simp, fun g h ↦ by ext x; simp [toAdd_mul, Int.cast_add]; ring⟩

/-- Non-tautology witness for `ContinuousAffineMap.IsContinuousAffineAction`: the constant family
sending every `g : Multiplicative ℤ` to the constant zero affine map on `ℝ` fails `A 1 = id`. -/
theorem ContinuousAffineMap.not_isContinuousAffineAction_zero :
    ¬ ContinuousAffineMap.IsContinuousAffineAction
      (fun _ : Multiplicative ℤ ↦ (0 : ℝ →ᴬ[ℝ] ℝ)) := fun h ↦ by
  have h1 := ContinuousAffineMap.congr_fun h.1 (1 : ℝ)
  simp at h1

namespace TauCeti

/-- **Day's locally convex fixed-point theorem** (universe-polymorphic forward direction): if
`G : Type u` is an amenable topological group acting by continuous affine maps `A : G → E →ᴬ[ℝ] E`
on a Hausdorff locally convex real topological vector space `E : Type v`, preserving a nonempty
compact convex subset `K ⊆ E` such that the restricted action `G × K → K` is jointly continuous,
then `K` contains a common fixed point `x` with `A g x = x` for all `g : G`. -/
theorem Amenable.exists_fixedPoint_continuousAffineMap {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Amenable G] {E : Type v} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (A : G → E →ᴬ[ℝ] E)
    (hA : ContinuousAffineMap.IsContinuousAffineAction A)
    (hAK : ∀ g : G, Set.MapsTo (A g) K K)
    (hAcont : Continuous (fun p : G × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K))) :
    ∃ x ∈ K, ∀ g : G, A g x = x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have : Nonempty K := hKne.to_subtype
  let actK : MulAction G K :=
    { smul g y := ⟨A g y.val, hAK g y.property⟩
      one_smul y := Subtype.ext (by change A 1 y.val = y.val; rw [hA.1]; rfl)
      mul_smul g h y := Subtype.ext (by change A (g * h) y.val = A g (A h y.val); rw [hA.2]; rfl) }
  have csmulK : @ContinuousSMul G K actK.toSMul _ _ := ⟨hAcont⟩
  obtain ⟨Λ, hΛ⟩ := @Amenable.exists_isInvariantState G K _ _ _ _ _ _ _ actK csmulK
  let x : E := Λ.stateBarycenter hKne hKcomp hKconv hΛ.1
  have hxspec := Λ.apply_stateBarycenter hKne hKcomp hKconv hΛ.1
  refine ⟨x, Λ.stateBarycenter_mem hKne hKcomp hKconv hΛ.1,
    fun g ↦ SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦ ?_⟩
  have hdecomp : ∀ y : E, ℓ (A g y) = (ℓ.comp (A g).contLinear) y + ℓ (A g 0) := fun y ↦ by
    have hd := congr_fun (A g).decomp y
    simp only [Pi.add_apply, Function.const_apply] at hd
    rw [hd, map_add, ContinuousLinearMap.comp_apply]
  have hcont_g : Continuous (fun y : K ↦ (⟨A g y.val, hAK g y.property⟩ : K)) :=
    hAcont.comp (continuous_const.prodMk continuous_id)
  have hfun : ContinuousLinearMap.restrictContinuousMap K (ℓ.comp (A g).contLinear) +
        ℓ (A g 0) • (1 : C(K, ℝ)) =
      (ℓ.restrictContinuousMap K).comp ⟨fun y : K ↦ ⟨A g y.val, hAK g y.property⟩, hcont_g⟩ := by
    ext y; simp [hdecomp y.val]
  calc ℓ (A g x) = (ℓ.comp (A g).contLinear) x + ℓ (A g 0) := hdecomp x
    _ = Λ (ContinuousLinearMap.restrictContinuousMap K (ℓ.comp (A g).contLinear) +
          ℓ (A g 0) • (1 : C(K, ℝ))) := by
        rw [map_add, map_smul, smul_eq_mul, hxspec (ℓ.comp (A g).contLinear), hΛ.1, mul_one]
    _ = Λ (ℓ.restrictContinuousMap K) := by rw [hfun]; exact hΛ.2 g (ℓ.restrictContinuousMap K)
    _ = ℓ x := (hxspec ℓ).symm

/-- Continuous linear specialization of Day's fixed-point theorem for a `DistribMulAction G E`
commuting with `ℝ`-scalars whose restriction to `K` is jointly continuous. -/
theorem Amenable.exists_fixedPoint_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Amenable G] {E : Type v} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [DistribMulAction G E] [SMulCommClass G ℝ E]
    [ContinuousConstSMul G E] {K : Set E} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hAK : ∀ g : G, Set.MapsTo (g • ·) K K)
    (hAcont : Continuous (fun p : G × K ↦ (⟨p.1 • p.2.val, hAK p.1 p.2.property⟩ : K))) :
    ∃ x ∈ K, ∀ g : G, g • x = x := by
  let L : G → E →L[ℝ] E := fun g ↦
    { toFun := (g • ·), map_add' := smul_add g, map_smul' c x := smul_comm g c x,
      cont := continuous_const_smul g }
  let A : G → E →ᴬ[ℝ] E := fun g ↦ (L g).toContinuousAffineMap
  have hA : ContinuousAffineMap.IsContinuousAffineAction A :=
    ⟨by ext x; exact one_smul G x, fun g h ↦ by ext x; exact mul_smul g h x⟩
  exact Amenable.exists_fixedPoint_continuousAffineMap hKne hKcomp hKconv A hA hAK hAcont

private noncomputable def UCB.weakDualLeftTranslation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) : WeakDual ℝ (UCB G) →L[ℝ] WeakDual ℝ (UCB G) where
  toFun φ := StrongDual.toWeakDual
    ((WeakDual.toStrongDual φ).comp
      (UCB.leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap)
  map_add' φ ψ := DFunLike.ext _ _ fun f ↦ by simp
  map_smul' c φ := DFunLike.ext _ _ fun f ↦ by simp
  cont := WeakDual.continuous_of_continuous_eval fun f ↦
    WeakDual.continuous_eval continuous_id (UCB.leftTranslation g⁻¹ f)

/-- **Day's locally convex fixed-point theorem** (two-way characterization): a topological group
`G : Type u` is amenable if and only if every continuous affine action of `G` on a Hausdorff
locally convex real topological vector space `E : Type u` preserving a nonempty compact convex
subset `K ⊆ E` with jointly continuous restriction `G × K → K` admits a common fixed point in
`K`. -/
theorem amenable_iff_forall_locallyConvex_exists_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    Amenable G ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E), K.Nonempty → IsCompact K → Convex ℝ K →
        ∀ (A : G → E →ᴬ[ℝ] E), ContinuousAffineMap.IsContinuousAffineAction A →
        ∀ (hAK : ∀ g : G, Set.MapsTo (A g) K K),
        Continuous (fun p : G × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K)) →
        ∃ x ∈ K, ∀ g : G, A g x = x := by
  refine ⟨fun _ E _ _ _ _ _ _ _ K hKne hKcomp hKconv A hA hAK hAcont ↦
    Amenable.exists_fixedPoint_continuousAffineMap hKne hKcomp hKconv A hA hAK hAcont, fun hfp ↦ ?_⟩
  let E := WeakDual ℝ (UCB G)
  let K : Set E := Set.range (Mean.toWeakDual : Mean G → E)
  have hKconv : Convex ℝ K := by
    have h_eq : K = StrongDual.toWeakDual '' Set.range (Mean.toContinuousLinearMap (G := G)) := by
      ext φ; simp only [K, Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m.toContinuousLinearMap, ⟨m, rfl⟩, hm ▸ DFunLike.ext _ _ fun f ↦ ?_⟩,
        fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨m, hm ▸ DFunLike.ext _ _ fun f ↦ ?_⟩⟩
      · rw [StrongDual.toWeakDual_apply, Mean.coe_toContinuousLinearMap, Mean.toWeakDual_apply]
      · rw [Mean.toWeakDual_apply, StrongDual.toWeakDual_apply, Mean.coe_toContinuousLinearMap]
    rw [h_eq]
    exact Mean.convex_range_toContinuousLinearMap.linear_image StrongDual.toWeakDual.toLinearMap
  let A : G → E →ᴬ[ℝ] E := fun g ↦ (UCB.weakDualLeftTranslation g).toContinuousAffineMap
  have hA_apply : ∀ (g : G) (φ : E) (f : UCB G), A g φ f = φ (UCB.leftTranslation g⁻¹ f) :=
    fun _ _ _ ↦ rfl
  have hA : ContinuousAffineMap.IsContinuousAffineAction A := by
    refine ⟨?_, fun g h ↦ ?_⟩
    · ext φ; exact DFunLike.ext _ _ fun f ↦ by rw [hA_apply, inv_one, map_one]; rfl
    · ext φ; exact DFunLike.ext _ _ fun f ↦ by
        change A (g * h) φ f = A g (A h φ) f
        rw [hA_apply, hA_apply, hA_apply, mul_inv_rev, map_mul]; rfl
  have hAK_intertwine : ∀ (g : G) (m : Mean G), A g m.toWeakDual = (g • m).toWeakDual :=
    fun g m ↦ DFunLike.ext _ _ fun f ↦ by
      rw [hA_apply, Mean.toWeakDual_apply, Mean.toWeakDual_apply, Mean.smul_apply]
  have hAK : ∀ g : G, Set.MapsTo (A g) K K := by
    rintro g _ ⟨m, rfl⟩; exact ⟨g • m, (hAK_intertwine g m).symm⟩
  have hAcont : Continuous (fun p : G × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K)) := by
    let e : Mean G ≃ₜ K := Mean.isEmbedding_toWeakDual.toHomeomorph
    have he : ∀ m : Mean G, (e m : E) = m.toWeakDual := fun _ ↦ rfl
    have h_eq : (fun p : G × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K)) =
        fun p : G × K ↦ e (p.1 • e.symm p.2) := by
      ext ⟨g, y⟩ : 1; apply Subtype.ext; change A g y.val = (e (g • e.symm y) : E)
      rw [he, ← hAK_intertwine, ← he, congr_arg Subtype.val (e.apply_symm_apply y)]
    rw [h_eq]
    exact e.continuous.comp (continuous_fst.smul (e.symm.continuous.comp continuous_snd))
  obtain ⟨φ, ⟨m, rfl⟩, hfix⟩ :=
    hfp E K (Set.range_nonempty _) Mean.isCompact_range_toWeakDual hKconv A hA hAK hAcont
  refine ⟨⟨m, Mean.forall_smul_eq_self_iff_isLeftInvariant.1 fun g ↦ ?_⟩⟩
  exact Mean.toWeakDual_injective ((hAK_intertwine g m).symm.trans (hfix g))

end TauCeti

/-- **Markov–Kakutani fixed-point theorem** (commutative topological group form): every continuous
affine action of a commutative topological group `G` on a Hausdorff locally convex real topological
vector space `E` preserving a nonempty compact convex subset `K ⊆ E` with jointly continuous
restriction `G × K → K` admits a common fixed point in `K`. -/
theorem exists_fixedPoint_of_commGroup_continuousAffineMap {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] {E : Type v} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (A : G → E →ᴬ[ℝ] E)
    (hA : ContinuousAffineMap.IsContinuousAffineAction A)
    (hAK : ∀ g : G, Set.MapsTo (A g) K K)
    (hAcont : Continuous (fun p : G × K ↦ (⟨A p.1 p.2.val, hAK p.1 p.2.property⟩ : K))) :
    ∃ x ∈ K, ∀ g : G, A g x = x :=
  TauCeti.Amenable.exists_fixedPoint_continuousAffineMap hKne hKcomp hKconv A hA hAK hAcont

/-- Continuous linear `DistribMulAction` specialization of the Markov–Kakutani fixed-point theorem
for a commutative topological group `G`. -/
theorem exists_fixedPoint_of_commGroup_smul {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [ContinuousConstSMul G E] {K : Set E}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hAK : ∀ g : G, Set.MapsTo (g • ·) K K)
    (hAcont : Continuous (fun p : G × K ↦ (⟨p.1 • p.2.val, hAK p.1 p.2.property⟩ : K))) :
    ∃ x ∈ K, ∀ g : G, g • x = x :=
  TauCeti.Amenable.exists_fixedPoint_smul hKne hKcomp hKconv hAK hAcont

/-- **Markov–Kakutani fixed-point theorem** (single continuous affine self-map): every continuous
affine map `T : E →ᴬ[ℝ] E` on a Hausdorff locally convex real topological vector space `E` mapping
a nonempty compact convex subset `K ⊆ E` into itself admits a fixed point `x ∈ K`. -/
theorem exists_fixedPoint_continuousAffineMap {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (T : E →ᴬ[ℝ] E) (hTK : Set.MapsTo T K K) :
    ∃ x ∈ K, T x = x := by
  obtain ⟨y₀, hy₀⟩ := hKne
  have hiter : ∀ k : ℕ, (⇑T)^[k] y₀ ∈ K := fun k ↦ (hTK.iterate k) hy₀
  let c : ℕ → E := fun n ↦
    (Finset.range (n + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun k ↦ (⇑T)^[k] y₀)
  have hc_mem : ∀ n, c n ∈ K := fun n ↦
    hKconv.centerMass_mem (fun _ _ ↦ zero_le_one)
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity)
      (fun k _ ↦ hiter k)
  obtain ⟨x, hxK, hcl⟩ := hKcomp.exists_mapClusterPt
    (f := atTop) (u := c) (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hc_mem)))
  refine ⟨x, hxK, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦ ?_⟩
  obtain ⟨m, -, hm_min⟩ := hKcomp.exists_isMinOn ⟨y₀, hy₀⟩ ℓ.continuous.continuousOn
  obtain ⟨M, -, hM_max⟩ := hKcomp.exists_isMaxOn ⟨y₀, hy₀⟩ ℓ.continuous.continuousOn
  let d : E → ℝ := fun y ↦ ℓ (T y - y)
  have hdiff_tendsto : Tendsto (d ∘ c) atTop (𝓝 0) := by
    have hmap_c : ∀ n : ℕ, T (c n) - c n = ((n + 1 : ℝ))⁻¹ • ((⇑T)^[n + 1] y₀ - y₀) := fun n ↦ by
      have hlin : ∀ v, T v = T.contLinear v + T 0 := fun v ↦ congr_fun T.decomp v
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      have hw_sum : ∑ _ ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹ = 1 := by
        simp [mul_inv_cancel₀ hpos]
      have hc_sum : c n = ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹ • (⇑T)^[k] y₀ := by
        simp [c, Finset.centerMass, Finset.smul_sum]
      have hTc : T (c n) = ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹ • (⇑T)^[k + 1] y₀ := by
        calc T (c n) = T.contLinear (c n) +
              (∑ _ ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹) • T 0 := by
              rw [hw_sum, one_smul]; exact hlin (c n)
          _ = ∑ k ∈ Finset.range (n + 1),
                ((n + 1 : ℝ))⁻¹ • (T.contLinear ((⇑T)^[k] y₀) + T 0) := by
              rw [hc_sum, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
              simp_rw [map_smul, smul_add]
          _ = ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℝ))⁻¹ • (⇑T)^[k + 1] y₀ :=
              Finset.sum_congr rfl fun k _ ↦ by rw [← hlin, Function.iterate_succ_apply']
      rw [hTc, hc_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← smul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k ↦ (⇑T)^[k] y₀) (n + 1), Function.iterate_zero_apply]
    have hbound : ∀ n : ℕ, ‖(d ∘ c) n‖ ≤ (ℓ M - ℓ m) * ((n + 1 : ℝ))⁻¹ := fun n ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs]; dsimp [d]
      rw [hmap_c n, map_smul, map_sub, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (Nat.cast_add_one_pos n).le), mul_comm]
      refine mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩)
        (inv_nonneg.2 (Nat.cast_add_one_pos n).le)
      · linarith [isMaxOn_iff.1 hM_max _ (hiter (n + 1)), isMinOn_iff.1 hm_min _ hy₀]
      · linarith [isMaxOn_iff.1 hM_max _ hy₀, isMinOn_iff.1 hm_min _ (hiter (n + 1))]
    have hlim : Tendsto (fun n : ℕ ↦ (ℓ M - ℓ m) * ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds))
    exact squeeze_zero_norm hbound hlim
  have hcont : Continuous d := ℓ.continuous.comp (T.continuous.sub continuous_id)
  have hzero : d x = 0 := eq_of_nhds_neBot
    (ClusterPt.mono (MapClusterPt.continuousAt_comp hcont.continuousAt hcl) hdiff_tendsto).neBot
  dsimp [d] at hzero; rwa [map_sub, sub_eq_zero] at hzero

/-- **Markov–Kakutani fixed-point theorem** (commuting family of continuous affine maps): any
pairwise commuting family `T : ι → E →ᴬ[ℝ] E` of continuous affine self-maps of a Hausdorff
locally convex real topological vector space `E` preserving a nonempty compact convex subset
`K ⊆ E` admits a common fixed point in `K`. -/
theorem exists_common_fixedPoint_commuting_continuousAffineMap {ι E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (T : ι → E →ᴬ[ℝ] E)
    (hTK : ∀ i, Set.MapsTo (T i) K K) (hcomm : ∀ i j, (T i).comp (T j) = (T j).comp (T i)) :
    ∃ x ∈ K, ∀ i, T i x = x := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have : Nonempty K := hKne.to_subtype
  let FixSub : Finset ι → Set K := fun s ↦ {y : K | ∀ i ∈ s, T i y.val = y.val}
  have hclosed : ∀ s, IsClosed (FixSub s) := fun s ↦ by
    simp only [FixSub, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((T i).continuous.comp continuous_subtypeVal) continuous_subtypeVal
  have hne : ∀ s : Finset ι, (FixSub s).Nonempty := fun s ↦ by
    refine Finset.induction_on s ⟨⟨hKne.some, hKne.some_mem⟩, by simp [FixSub]⟩ fun i s _ ih ↦ ?_
    let Ks : Set E := K ∩ {x : E | ∀ j ∈ s, T j x = x}
    have hKs_ne : Ks.Nonempty := let ⟨y, hy⟩ := ih; ⟨y.val, y.property, hy⟩
    have hKs_closed : IsClosed {x : E | ∀ j ∈ s, T j x = x} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (T j).continuous continuous_id
    have hKs_comp : IsCompact Ks := hKcomp.inter_right hKs_closed
    have hKs_conv : Convex ℝ Ks := hKconv.inter fun x hx y hy a b _ _ hab j hj ↦ by
      have haff : ∀ z, T j z = (T j).contLinear z + T j 0 := fun z ↦ congr_fun (T j).decomp z
      calc T j (a • x + b • y) = (T j).contLinear (a • x + b • y) + T j 0 := haff _
        _ = a • ((T j).contLinear x + T j 0) + b • ((T j).contLinear y + T j 0) := by
            rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm,
              ← add_smul, hab, one_smul]
        _ = a • x + b • y := by rw [← haff x, ← haff y, hx j hj, hy j hj]
    have hTi_maps : Set.MapsTo (T i) Ks Ks := fun x ⟨hxK, hxs⟩ ↦
      ⟨hTK i hxK, fun j hj ↦ by
        calc T j (T i x) = ((T j).comp (T i)) x := rfl
          _ = ((T i).comp (T j)) x := by rw [hcomm j i]
          _ = T i x := by change T i (T j x) = T i x; rw [hxs j hj]⟩
    obtain ⟨x, ⟨hxK, hxs⟩, hxi⟩ :=
      exists_fixedPoint_continuousAffineMap hKs_ne hKs_comp hKs_conv (T i) hTi_maps
    exact ⟨⟨x, hxK⟩, fun j hj ↦ (Finset.mem_insert.1 hj).elim (fun h ↦ h ▸ hxi) (hxs j)⟩
  have hdir : Directed (· ⊇ ·) FixSub := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂, fun y hy i hi ↦ hy i (Finset.mem_union_left _ hi),
      fun y hy i hi ↦ hy i (Finset.mem_union_right _ hi)⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    FixSub hdir hne (fun s ↦ (hclosed s).isCompact) hclosed
  exact ⟨y.val, y.property, fun i ↦ Set.mem_iInter.1 hy {i} i (Finset.mem_singleton_self i)⟩

end DayAndMarkovKakutani

end
