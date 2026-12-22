module

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Foelner
public import TauCeti.GroupTheory.FreeGroup.Paradoxical
public import TauCeti.MeasureTheory.Measure.AddContent.Basic

import PaperLib.GroupTheory.Coset.Equivariant
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Amenable Group Actions, Action Tarski Alternative, and Co-Amenable Subgroups

This module develops amenable left group actions (`MulAction.IsAmenable`) on arbitrary sets,
establishes the topology-free five-way equivalence between invariant finitely additive probability
contents, invariant normalized positive linear functionals on bounded functions `ℓ^∞(X, ℝ)`,
Reiter's `ℓ¹(X)` condition, Følner's finite-subset condition, and the Rosenblatt–Tarski
non-paradoxicality alternative, and formalizes Eymard's theory of co-amenable subgroups
(`Subgroup.IsCoamenable`) including permanence, isomorphism/conjugation transport, and Eymard's
transitivity theorem.

## Main declarations

* `lp.compRightInfty`, `lp.compRightInfty_def`, `lp.compRightInfty_apply`, `lp.ofForallNormLe`,
  `lp.ofForallNormLe_def`, `lp.ofForallNormLe_apply`:
  arbitrary-map pullback and norm-bounded constructor on `ℓ^∞(X, B)` (re-exporting
  `lp.instPartialOrder`, `lp.le_def`, `lp.nonneg_def` from `LpOrder`).
* `MulAction.IsAmenable`, `MulAction.isAmenable_def`, `MulAction.isAmenable_iff`,
  `MulAction.IsAmenable.nonempty`, `MulAction.not_isAmenable_of_isEmpty`,
  `MulAction.isAmenable_of_fixedPoint`, `MulAction.isAmenable_of_trivialAction`,
  `MulAction.isAmenable_of_finite`, `MulAction.IsAmenable.of_equivariant_surjective`,
  `MulAction.IsAmenable.of_equivariant`, `MulAction.IsAmenable.of_mulActionHom`,
  `MulAction.isAmenable_iff_of_equiv_surjective`, `MulAction.isAmenable_iff_of_equiv`:
  amenable group actions, fixed-point and finite-set amenability, equivariant pushforward, and
  equivariant bijection invariance.
* `MulAction.tfae_isAmenable`, `MulAction.isAmenable_iff_exists_positiveLinearMap`,
  `MulAction.isAmenable_iff_reiter`, `MulAction.isAmenable_iff_foelner`,
  `MulAction.isAmenable_iff_foelner_set`, `MulAction.isAmenable_iff_nonempty_and_not_paradoxical`,
  `MulAction.isAmenable_iff_not_paradoxical`, `MulAction.isAmenable_self_iff_hasFoelnerSets`,
  `MulAction.isAmenable_self_iff_amenable`:
  five-way equivalence for amenable group actions and pairwise characterizations.
* `MulAction.freeGroupTrivialActionFinTwo`, `MulAction.isAmenable_freeGroup_fin_two_trivial`,
  `MulAction.not_isAmenable_freeGroup_self`, `MulAction.exists_nontrivial_isAmenable`,
  `MulAction.exists_nontrivial_not_isAmenable`:
  `[Nontrivial]` positive and negative action witnesses on `FreeGroup (Fin 2)`.
* `Subgroup.IsCoamenable`, `Subgroup.isCoamenable_def`, `Subgroup.isCoamenable_iff`,
  `Subgroup.isCoamenable_bot_iff_hasFoelnerSets`, `Subgroup.isCoamenable_bot_iff_amenable`,
  `Subgroup.isCoamenable_top`, `Subgroup.isCoamenable_of_finiteIndex`,
  `Subgroup.isCoamenable_normal_iff_hasFoelnerSets`, `Subgroup.isCoamenable_normal_iff_amenable`,
  `Subgroup.IsCoamenable.mono`, `Subgroup.isCoamenable_map_mulEquiv_iff`,
  `Subgroup.isCoamenable_conj_smul_iff`:
  co-amenable subgroups, trivial/top/finite-index/normal criteria, upward monotonicity, and
  isomorphism and conjugation invariance.
* `Subgroup.IsCoamenable.inf_of_subgroupOf`, `Subgroup.IsCoamenable.trans`,
  `Subgroup.IsCoamenable.hasFoelnerSets_iff`, `Subgroup.IsCoamenable.amenable_iff`,
  `Subgroup.freeGroupParityHom`, `Subgroup.freeGroupParitySubgroup`,
  `Subgroup.isCoamenable_freeGroupParitySubgroup`, `Subgroup.not_isCoamenable_bot_freeGroup`,
  `Subgroup.exists_nontrivial_coamenable_not_hasFoelnerSets`,
  `Subgroup.exists_nontrivial_not_isCoamenable`:
  Eymard's transitivity theorem, Følner/amenability descent along co-amenable subgroups, and
  `[Nontrivial]` proper finite-index co-amenable vs non-co-amenable witnesses.

## References

* Mohammad F. Marashdeh, *A phase transition in the directional growth of lamplighter groups*,
  arXiv:2607.21658 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Set Finset Function MeasureTheory Filter
open scoped lp ENNReal Pointwise symmDiff BoundedContinuousFunction Topology

/-! ### 1. Pointwise order and topology-free pullbacks on `ℓ^∞(X, B)` -/

namespace lp

/-- Pullback `f ↦ f ∘ r` of a bounded function `f : ℓ^∞(X, B)` along an arbitrary map
`r : Y → X`, requiring no topology on `X` or `Y`. -/
def compRightInfty {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f : ℓ^∞(X, B)) : ℓ^∞(Y, B) :=
  ⟨fun y ↦ f (r y), by
    change Memℓp (fun y ↦ f (r y)) ∞
    rw [memℓp_infty_iff]
    exact (memℓp_infty_iff.mp f.memℓp).mono (Set.range_comp_subset_range r fun x ↦ ‖f x‖)⟩

/-- Definitional unfolding of `lp.compRightInfty`. -/
theorem compRightInfty_def {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f : ℓ^∞(X, B)) : (compRightInfty r f : Y → B) = fun y ↦ f (r y) := (rfl)

/-- Pointwise evaluation of `lp.compRightInfty r f`. -/
@[simp, grind =] theorem compRightInfty_apply {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f : ℓ^∞(X, B)) (y : Y) : compRightInfty r f y = f (r y) := (rfl)

/-- Precomposing an `ℓ^∞` function with `id` is the identity. -/
@[simp] theorem compRightInfty_id {X B : Type*} [NormedAddCommGroup B] (f : ℓ^∞(X, B)) :
    compRightInfty id f = f := lp.ext rfl

/-- Iterated precomposition along `r` and `s` equals precomposition along `r ∘ s`. -/
@[simp] theorem compRightInfty_comp {X Y Z B : Type*} [NormedAddCommGroup B] (s : Z → Y)
    (r : Y → X) (f : ℓ^∞(X, B)) :
    compRightInfty s (compRightInfty r f) = compRightInfty (r ∘ s) f := lp.ext rfl

/-- Precomposition along `r` preserves the zero element of `ℓ^∞`. -/
@[simp] theorem compRightInfty_zero {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X) :
    compRightInfty r (0 : ℓ^∞(X, B)) = 0 := lp.ext rfl

/-- Precomposition along `r` preserves the constant unit element `1` of `ℓ^∞`. -/
@[simp] theorem compRightInfty_one {X Y B : Type*} [NormedRing B] [NormOneClass B] (r : Y → X) :
    compRightInfty r (1 : ℓ^∞(X, B)) = 1 := lp.ext rfl

/-- Precomposition along `r` preserves addition on `ℓ^∞`. -/
@[simp] theorem compRightInfty_add {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f g : ℓ^∞(X, B)) : compRightInfty r (f + g) = compRightInfty r f + compRightInfty r g :=
  lp.ext rfl

/-- Precomposition along `r` preserves subtraction on `ℓ^∞`. -/
@[simp] theorem compRightInfty_sub {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f g : ℓ^∞(X, B)) : compRightInfty r (f - g) = compRightInfty r f - compRightInfty r g :=
  lp.ext rfl

/-- Precomposition along `r` preserves scalar multiplication on `ℓ^∞`. -/
@[simp] theorem compRightInfty_smul {X Y 𝕜 B : Type*} [NormedRing 𝕜] [NormedAddCommGroup B]
    [Module 𝕜 B] [IsBoundedSMul 𝕜 B] (r : Y → X) (c : 𝕜) (f : ℓ^∞(X, B)) :
    compRightInfty r (c • f) = c • compRightInfty r f := lp.ext rfl

/-- Precomposition along `r : Y → X` is monotone for the coordinatewise order on `ℓ^∞`. -/
theorem compRightInfty_mono {X Y B : Type*} [NormedAddCommGroup B] [PartialOrder B] (r : Y → X) :
    Monotone (compRightInfty r : ℓ^∞(X, B) → ℓ^∞(Y, B)) := fun _ _ h y ↦ h (r y)

/-- Precomposition along `r : Y → X` is norm-nonincreasing on `ℓ^∞`. -/
theorem norm_compRightInfty_le {X Y B : Type*} [NormedAddCommGroup B] (r : Y → X)
    (f : ℓ^∞(X, B)) : ‖compRightInfty r f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (lp.norm_nonneg' f) fun y ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (r y)

/-- Construct an element of `ℓ^∞(X, B)` from a function `f : X → B` and a uniform bound
`∀ x, ‖f x‖ ≤ C`. -/
def ofForallNormLe {X B : Type*} [NormedAddCommGroup B] (f : X → B) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : ℓ^∞(X, B) :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩

/-- Definitional unfolding of `lp.ofForallNormLe`. -/
theorem ofForallNormLe_def {X B : Type*} [NormedAddCommGroup B] (f : X → B) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) : (ofForallNormLe f C hC : X → B) = f := (rfl)

/-- Pointwise evaluation of `lp.ofForallNormLe f C hC`. -/
@[simp, grind =] theorem ofForallNormLe_apply {X B : Type*} [NormedAddCommGroup B] (f : X → B)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (x : X) : ofForallNormLe f C hC x = f x := (rfl)

end lp

/-! ### 2. Amenable group actions and equivariant functoriality -/

namespace MulAction

section Defs

variable (G X : Type*) [Group G] [MulAction G X]

/-- A left action of a group `G` on a set `X` is **amenable** if there exists a finitely additive
probability content `ν` on all subsets of `X` (`ν Set.univ = 1`) that is invariant under left
translation (`ν (g • A) = ν A` for all `g : G` and `A : Set X`). -/
def IsAmenable : Prop :=
  ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set X)),
    ν univ = 1 ∧ ∀ (g : G) (A : Set X), ν (g • A) = ν A

/-- Definitional characterization of `MulAction.IsAmenable`. -/
theorem isAmenable_def :
    IsAmenable G X =
      (∃ ν : AddContent ℝ≥0∞ (univ : Set (Set X)),
        ν univ = 1 ∧ ∀ (g : G) (A : Set X), ν (g • A) = ν A) := (rfl)

end Defs

section Basic

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

/-- Equivalence characterization of `MulAction.IsAmenable`. -/
@[simp, grind =] theorem isAmenable_iff :
    IsAmenable G X ↔ ∃ ν : AddContent ℝ≥0∞ (univ : Set (Set X)),
      ν univ = 1 ∧ ∀ (g : G) (A : Set X), ν (g • A) = ν A := Iff.rfl

/-- Every amenable left action acts on a nonempty carrier `X`. -/
theorem IsAmenable.nonempty (h : IsAmenable G X) : Nonempty X := by
  obtain ⟨ν, hν1, -⟩ := h
  by_contra hne
  have hemp : (univ : Set X) = ∅ := univ_eq_empty_iff.2 (not_nonempty_iff.1 hne)
  rw [hemp, addContent_empty] at hν1
  exact zero_ne_one hν1

/-- No group action on an empty carrier is amenable. -/
theorem not_isAmenable_of_isEmpty [IsEmpty X] : ¬ IsAmenable G X :=
  fun h ↦ isEmpty_iff.1 ‹_› h.nonempty.some

/-- Any action fixing a point `x : X` is amenable via the Dirac probability content at `x`. -/
theorem isAmenable_of_fixedPoint (x : X) (hx : ∀ g : G, g • x = x) : IsAmenable G X := by
  let ν : AddContent ℝ≥0∞ (univ : Set (Set X)) :=
    isSetRing_univ.addContent_of_union (fun A ↦ A.indicator 1 x) (by simp)
      fun _ _ hAB ↦ congrFun (Set.indicator_union_of_disjoint hAB 1) x
  have hν_apply (A : Set X) : ν A = A.indicator 1 x := rfl
  refine ⟨ν, by rw [hν_apply]; simp, fun g A ↦ ?_⟩
  rw [hν_apply, hν_apply]
  by_cases hmem : x ∈ A
  · have hmem' : x ∈ g • A := hx g ▸ smul_mem_smul_set hmem
    simp [hmem, hmem']
  · have hmem' : x ∉ g • A := by
      rw [mem_smul_set_iff_inv_smul_mem, hx g⁻¹]; exact hmem
    simp [hmem, hmem']

/-- Any trivial action on a nonempty type `X` (`∀ g x, g • x = x`) is amenable. -/
theorem isAmenable_of_trivialAction [Nonempty X] (htriv : ∀ (g : G) (x : X), g • x = x) :
    IsAmenable G X :=
  isAmenable_of_fixedPoint (Classical.arbitrary X) fun g ↦ htriv g _

/-- Pushforward of amenability along a map `f : X → Y` semi-equivariant with respect to a
surjective group homomorphism `σ : G →* H`. -/
theorem IsAmenable.of_equivariant_surjective {σ : G →* H} (hσ : Surjective σ)
    {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = σ g • f x)
    (h : IsAmenable G X) : IsAmenable H Y := by
  obtain ⟨ν, hν1, hν⟩ := h
  refine ⟨ν.map f fun _ _ ↦ mem_univ _, by rw [AddContent.map_apply, preimage_univ, hν1],
    fun k A ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hσ k
  rw [AddContent.map_apply, AddContent.map_apply]
  have hpre : f ⁻¹' (σ g • A) = g • (f ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, mem_smul_set_iff_inv_smul_mem, ← map_inv, ← hf]
  rw [hpre, hν g]

/-- Pushforward of amenability along any `G`-equivariant map `f : X → Y` (no surjectivity or
injectivity of `f` is required). -/
theorem IsAmenable.of_equivariant {Z : Type*} [MulAction G Z] {f : X → Z}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (h : IsAmenable G X) : IsAmenable G Z :=
  h.of_equivariant_surjective (σ := MonoidHom.id G) surjective_id hf

/-- Pushforward of amenability along a bundled `G`-equivariant map `f : F`
(`[MulActionHomClass F G X Z]`). -/
theorem IsAmenable.of_mulActionHom {Z F : Type*} [MulAction G Z]
    [FunLike F X Z] [MulActionHomClass F G X Z] (f : F) (h : IsAmenable G X) :
    IsAmenable G Z :=
  h.of_equivariant (map_smul f)

/-- Invariance of amenability under a bijection `e : X ≃ Y` semi-equivariant along a surjective
group homomorphism `σ : G →* H`. -/
theorem isAmenable_iff_of_equiv_surjective {σ : G →* H} (hσ : Surjective σ)
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = σ g • e x) :
    IsAmenable G X ↔ IsAmenable H Y := by
  refine ⟨fun h ↦ h.of_equivariant_surjective hσ he, fun ⟨ν, hν1, hν⟩ ↦ ?_⟩
  refine ⟨ν.map e.symm fun _ _ ↦ mem_univ _,
    by rw [AddContent.map_apply, preimage_univ, hν1], fun g A ↦ ?_⟩
  rw [AddContent.map_apply, AddContent.map_apply]
  have hpre : e.symm ⁻¹' (g • A) = σ g • (e.symm ⁻¹' A) := by
    ext y
    simp only [Set.mem_preimage, mem_smul_set_iff_inv_smul_mem]
    have hsymm : e.symm ((σ g)⁻¹ • y) = g⁻¹ • e.symm y := by
      apply e.injective
      rw [e.apply_symm_apply, he, map_inv, e.apply_symm_apply]
    rw [hsymm]
  rw [hpre, hν (σ g)]

/-- Invariance of amenability under a `G`-equivariant bijection `e : X ≃ Z`. -/
theorem isAmenable_iff_of_equiv {Z : Type*} [MulAction G Z]
    (e : X ≃ Z) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsAmenable G X ↔ IsAmenable G Z :=
  isAmenable_iff_of_equiv_surjective (σ := MonoidHom.id G) surjective_id e he

end Basic

/-! ### 3. Five-way equivalence for amenable group actions -/

section FiveWayEquivalence

variable {G X : Type*} [Group G] [MulAction G X]

private def actionTranslateSubSingle [DecidableEq X] (K : Finset G) (x : X) :
    K → lp (fun _ : X ↦ ℝ) 1 :=
  fun g ↦ lp.single 1 ((g : G) • x) 1 - lp.single 1 x 1

/-- `(1) ↔ (2)`: `G` acts amenably on `X` if and only if the space `ℓ^∞(X, ℝ)` of bounded
real-valued functions on `X` admits a `G`-invariant normalized positive `ℝ`-linear functional. -/
theorem isAmenable_iff_exists_positiveLinearMap :
    IsAmenable G X ↔
      ∃ m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ,
        m 1 = 1 ∧ ∀ (g : G) (f : ℓ^∞(X, ℝ)), m (lp.compRightInfty (g⁻¹ • ·) f) = m f := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let eL : ℓ^∞(X, ℝ) ≃ₗ[ℝ] (X →ᵇ ℝ) := (lpBCFₗᵢ ℝ ℝ).toLinearEquiv
  constructor
  · rintro ⟨ν, hν1, hν⟩
    have hfin : ∀ s ∈ (univ : Set (Set X)), ν s ≠ ∞ := fun s _ ↦
      addContent_ne_top_of_univ_ne_top (hν1.trans_ne ENNReal.one_ne_top) s
    let mBCF : (X →ᵇ ℝ) →ₚ[ℝ] ℝ :=
      (PositiveLinearMap.addContentEquiv X).symm ⟨ν.toReal hfin, AddContent.toReal_nonneg ν hfin⟩
    let m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ :=
      { toLinearMap := mBCF.toLinearMap.comp eL.toLinearMap
        monotone' := fun _ _ h ↦ mBCF.monotone' fun x ↦ h x }
    refine ⟨m, ?_, fun g f ↦ ?_⟩
    · change mBCF (eL 1) = 1
      have he1 : eL 1 = 1 := BoundedContinuousFunction.ext fun _ ↦ rfl
      rw [he1, PositiveLinearMap.addContentEquiv_symm_apply_one, AddContent.toReal_apply, hν1,
        ENNReal.toReal_one]
    · let rC : C(X, X) := ⟨(g⁻¹ • ·), continuous_of_discreteTopology⟩
      let pullL : (X →ᵇ ℝ) →ₗ[ℝ] (X →ᵇ ℝ) :=
        { toFun := fun φ ↦ φ.compContinuous rC
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let mBCF_g : (X →ᵇ ℝ) →ₚ[ℝ] ℝ :=
        { toLinearMap := mBCF.toLinearMap.comp pullL
          monotone' := fun _ _ h ↦ mBCF.monotone' fun x ↦ h (g⁻¹ • x) }
      have hm_eq : mBCF_g = mBCF := by
        apply (PositiveLinearMap.addContentEquiv X).injective
        ext s
        simp only [PositiveLinearMap.coe_addContentEquiv_apply, LinearMap.toAddContent_apply]
        change mBCF ((BoundedContinuousFunction.indicator s
          (isClopen_discrete s)).compContinuous rC) =
          mBCF (BoundedContinuousFunction.indicator s (isClopen_discrete s))
        rw [BoundedContinuousFunction.indicator_compContinuous]
        simp only [rC, ContinuousMap.coe_mk, preimage_smul_inv, mBCF,
          PositiveLinearMap.addContentEquiv_symm_apply_indicator, AddContent.toReal_apply, hν g s]
      exact DFunLike.congr_fun hm_eq (eL f)
  · rintro ⟨m, hm1, hm⟩
    let mBCF : (X →ᵇ ℝ) →ₚ[ℝ] ℝ :=
      { toLinearMap := m.toLinearMap.comp eL.symm.toLinearMap
        monotone' := fun _ _ h ↦ m.monotone' fun x ↦ h x }
    let νR := mBCF.toLinearMap.toAddContent
    have hνR0 : ∀ s ∈ (univ : Set (Set X)), 0 ≤ νR s := fun s _ ↦ mBCF.toAddContent_nonneg s
    refine ⟨νR.ofReal hνR0, ?_, fun g s ↦ ?_⟩
    · rw [AddContent.ofReal_apply, LinearMap.toAddContent_univ]
      have he1 : eL.symm 1 = 1 := lp.ext <| funext fun _ ↦ rfl
      change ENNReal.ofReal (m (eL.symm 1)) = 1
      rw [he1, hm1, ENNReal.ofReal_one]
    · rw [AddContent.ofReal_apply, AddContent.ofReal_apply]
      congr 1
      rw [LinearMap.toAddContent_apply, LinearMap.toAddContent_apply]
      change m (eL.symm (BoundedContinuousFunction.indicator (g • s) (isClopen_discrete _))) =
        m (eL.symm (BoundedContinuousFunction.indicator s (isClopen_discrete _)))
      have hind : eL.symm (BoundedContinuousFunction.indicator (g • s) (isClopen_discrete _)) =
          lp.compRightInfty (g⁻¹ • ·)
            (eL.symm (BoundedContinuousFunction.indicator s (isClopen_discrete _))) := by
        ext x
        change Set.indicator (g • s) (1 : X → ℝ) x = Set.indicator s (1 : X → ℝ) (g⁻¹ • x)
        by_cases hx : x ∈ g • s <;> simp_all [mem_smul_set_iff_inv_smul_mem]
      rw [hind, hm]

/-- `(2) → (3)`: Hahn–Banach separation in `K → ℓ¹(X)` deduces Reiter's `ℓ¹(X)` condition from a
`G`-invariant normalized positive linear functional on `ℓ^∞(X, ℝ)`. -/
private theorem reiter_of_exists_positiveLinearMap
    (hm_ex : ∃ m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ,
      m 1 = 1 ∧ ∀ (g : G) (f : ℓ^∞(X, ℝ)), m (lp.compRightInfty (g⁻¹ • ·) f) = m f)
    (K : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : X → ℝ, 0 ≤ p ∧ p.HasFiniteSupport ∧ ∑' x, p x = 1 ∧
      ∑ g ∈ K, ∑' x, |p (g⁻¹ • x) - p x| < ε := by
  classical
  obtain ⟨m, hm1, hm⟩ := hm_ex
  have hcl : (0 : K → lp (fun _ : X ↦ ℝ) 1) ∈
      closure (convexHull ℝ (Set.range (actionTranslateSubSingle K))) := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ0, hΛ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
    rw [map_zero] at hΛ0
    let f : K → X → ℝ := fun g y ↦ Λ (Pi.single g (lp.single 1 y 1))
    have hf (g : K) (y : X) : ‖f g y‖ ≤ ‖Λ‖ := by
      simpa [f, Pi.norm_single] using Λ.le_opNorm (Pi.single g (lp.single 1 y 1))
    have hv (x : X) : Λ (actionTranslateSubSingle K x) = ∑ g : K, (f g ((g : G) • x) - f g x) := by
      conv_lhs => rw [← Finset.univ_sum_single (actionTranslateSubSingle K x)]
      simp only [actionTranslateSubSingle, map_sum, Pi.single_sub, map_sub, sum_sub_distrib, f]
    let F (g : K) : ℓ^∞(X, ℝ) := lp.ofForallNormLe (f g) ‖Λ‖ (hf g)
    have h0 : m (∑ g : K, (lp.compRightInfty ((g : G) • ·) (F g) - F g)) = 0 := by
      have hinv (g : K) : m (lp.compRightInfty ((g : G) • ·) (F g)) = m (F g) := by
        simpa only [inv_inv] using hm (g : G)⁻¹ (F g)
      simp only [map_sum, map_sub, hinv, sub_self, sum_const_zero]
    have hpt : u • (1 : ℓ^∞(X, ℝ)) ≤ ∑ g : K, (lp.compRightInfty ((g : G) • ·) (F g) - F g) := by
      intro x
      have hx : u ≤ Λ (actionTranslateSubSingle K x) :=
        (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))).le
      rw [hv] at hx
      simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply,
        lp.compRightInfty_apply, lp.ofForallNormLe_apply, F] using hx
    have hu : u ≤ m (∑ g : K, (lp.compRightInfty ((g : G) • ·) (F g) - F g)) := by
      have hm_le : m (u • (1 : ℓ^∞(X, ℝ))) ≤
          m (∑ g : K, (lp.compRightInfty ((g : G) • ·) (F g) - F g)) := OrderHomClass.mono m hpt
      rwa [map_smul, hm1, smul_eq_mul, mul_one] at hm_le
    linarith
  obtain ⟨c, hc, hcε⟩ := Metric.mem_closure_iff.1 hcl (ε / (#K + 1)) (by positivity)
  rw [dist_zero_left] at hcε
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hc
  rw [affineCombination_eq_linear_combination _ _ _ hw1] at hcε
  let p : X → ℝ := fun y ↦ if y ∈ s then w y else 0
  have hcomp (g : K) :
      ⇑((∑ x ∈ s, w x • actionTranslateSubSingle K x) g) =
        fun y ↦ p ((g : G)⁻¹ • y) - p y := by
    ext y
    rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [actionTranslateSubSingle, Pi.smul_apply, FunLike.coe_smul, FunLike.coe_sub,
      lp.coeFn_single, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ← inv_smul_eq_iff, sum_ite_eq, p]
  have hnorm (g : K) : ∑' y, |p ((g : G)⁻¹ • y) - p y| ≤
      ‖∑ x ∈ s, w x • actionTranslateSubSingle K x‖ := by
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ g)
    rw [lp.norm_eq_tsum_rpow (by simp), hcomp]
    simp
  refine ⟨p, fun y ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hy : y ∈ s <;> simp [p, hy, hw0]
  · rw [HasFiniteSupport]
    refine s.finite_toSet.subset fun y hy ↦ ?_
    by_contra hys
    exact hy (ite_eq_right hys)
  · rw [tsum_eq_sum fun y hy ↦ ite_eq_right hy, ← hw1]
    exact sum_congr rfl fun y hy ↦ ite_eq_left hy
  · calc ∑ g ∈ K, ∑' y, |p (g⁻¹ • y) - p y|
        = ∑ g : K, ∑' y, |p ((g : G)⁻¹ • y) - p y| := (sum_coe_sort K _).symm
      _ ≤ ∑ _g : K, ‖∑ x ∈ s, w x • actionTranslateSubSingle K x‖ := sum_le_sum fun g _ ↦ hnorm g
      _ = #K * ‖∑ x ∈ s, w x • actionTranslateSubSingle K x‖ := by simp
      _ ≤ #K * (ε / (#K + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- `(4) → (1)`: Ultrafilter density limits of Følner finite subsets construct a `G`-invariant
finitely additive probability content on `Set X`. -/
private theorem isAmenable_of_foelner [DecidableEq X]
    (h : ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset X, F.Nonempty ∧ ∀ g ∈ K, (#((g • F) ∆ F) : ℝ) < ε * #F) :
    IsAmenable G X := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have : SMulInvariantMeasure G X (Measure.count : Measure X) :=
    ⟨fun g s _ ↦ by
      rw [preimage_smul, ← Set.image_smul,
        Measure.count_injective_image (MulAction.injective g⁻¹) s]⟩
  obtain ⟨F, -, hF⟩ := TauCeti.exists_isFoelner_atTop h
  have : (atTop : Filter (Finset G × ℕ)).NeBot := atTop_neBot
  let u : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have hu : (u : Filter (Finset G × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  have hFu : IsFoelner G (Measure.count : Measure X) (u : Filter (Finset G × ℕ))
      (fun i ↦ (F i : Set X)) := hF.mono hu
  exact ⟨hFu.addContent, hFu.addContent_univ, hFu.addContent_smul⟩

/-- `(5) → (4)`: Hall's marriage theorem and iterated boundary expansion construct a paradoxical
decomposition of `X` whenever Følner's condition fails on nonempty `X`. -/
private theorem foelner_of_nonempty_and_not_paradoxical [DecidableEq X]
    (h5 : Nonempty X ∧ ¬ TauCeti.Paradoxical G (univ : Set X)) :
    ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset X, F.Nonempty ∧ ∀ g ∈ K, (#((g • F) ∆ F) : ℝ) < ε * #F := by
  classical
  obtain ⟨hX, hnotP⟩ := h5
  by_contra hnotF
  push Not at hnotF
  obtain ⟨K, ε, hε, hK⟩ := hnotF
  have hexp1 : ∃ S : Finset G, ∃ c : ℝ, 1 < c ∧ ∀ F : Finset X, c * #F ≤ #(S • F) := by
    refine ⟨insert 1 K, 1 + ε / 2, by linarith, fun F ↦ ?_⟩
    obtain rfl | hF := F.eq_empty_or_nonempty
    · simp
    obtain ⟨g, hg, hgF⟩ := hK F hF
    have hsub : g • F ∪ F ⊆ insert 1 K • F :=
      union_subset (smul_finset_subset_smul (mem_insert_of_mem hg))
        (by simpa using smul_finset_subset_smul (t := F) (mem_insert_self 1 K))
    have hcard : (#(g • F \ F) : ℝ) + #F ≤ #(insert 1 K • F) := by
      exact_mod_cast (card_sdiff_add_card _ _).trans_le (card_le_card hsub)
    have hsd : ((#((g • F) ∆ F) : ℕ) : ℝ) = 2 * #(g • F \ F) := by
      exact_mod_cast card_smul_finset_symmDiff g F
    rw [hsd] at hgF
    linarith
  obtain ⟨S, c, hc, hS⟩ := hexp1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  have hD : ∀ F : Finset X, 2 * #F ≤ #((S ^ n) • F) := fun F ↦ by
    have hpow := pow_mul_card_le_card_pow_smul (zero_le_one.trans hc.le) hS n F
    exact_mod_cast (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _)).trans hpow
  obtain ⟨j, hj, hjD⟩ := exists_injective_of_mul_card_le_card_smul hD
  have hcopy (i : Fin 2) : TauCeti.Equidecomposable G (range fun x ↦ j (x, i)) univ := by
    rw [← image_univ]
    refine (Equidecomp.IsDecompOn.equidecomposable_image (S := S ^ n) (fun x _ ↦ ?_)
      fun x _ y _ hxy ↦ congrArg Prod.fst (hj hxy)).symm
    obtain ⟨d, hd, e⟩ := hjD (x, i)
    exact ⟨d, hd, e.symm⟩
  exact hnotP (TauCeti.paradoxical_iff_exists_subset.2
    ⟨univ_nonempty, _, subset_univ _, _, subset_univ _,
      disjoint_range_iff.2 fun x y hxy ↦ absurd (congrArg Prod.snd (hj hxy)) Fin.zero_ne_one,
      hcopy 0, hcopy 1⟩)

/-- **Five-Way Equivalence for Amenable Group Actions**: for any left action of a group `G` on a
type `X`, the following five conditions are equivalent:
1. `MulAction.IsAmenable G X` (`G`-invariant finitely additive probability content on `Set X`);
2. existence of a `G`-invariant normalized positive `ℝ`-linear functional on `ℓ^∞(X, ℝ)`;
3. **Reiter's `ℓ¹(X)` condition**: almost-invariant finitely supported probability densities;
4. **Følner's condition**: finite nonempty subsets `F ⊆ X` with `#((g • F) ∆ F) < ε * #F`;
5. **Rosenblatt–Tarski Alternative**: `Nonempty X ∧ ¬ TauCeti.Paradoxical G (Set.univ : Set X)`. -/
theorem tfae_isAmenable [DecidableEq X] :
    List.TFAE
      [IsAmenable G X,
        ∃ m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ,
          m 1 = 1 ∧ ∀ (g : G) (f : ℓ^∞(X, ℝ)), m (lp.compRightInfty (g⁻¹ • ·) f) = m f,
        ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
          ∃ p : X → ℝ, 0 ≤ p ∧ p.HasFiniteSupport ∧ ∑' x, p x = 1 ∧
            ∑ g ∈ K, ∑' x, |p (g⁻¹ • x) - p x| < ε,
        ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
          ∃ F : Finset X, F.Nonempty ∧ ∀ g ∈ K, (#((g • F) ∆ F) : ℝ) < ε * #F,
        Nonempty X ∧ ¬ TauCeti.Paradoxical G (univ : Set X)] := by
  tfae_have 1 ↔ 2 := isAmenable_iff_exists_positiveLinearMap
  tfae_have 2 → 3 := fun h K ε hε ↦ reiter_of_exists_positiveLinearMap h K hε
  tfae_have 3 → 4 := fun h K ε hε ↦ by
    obtain ⟨p, hp0, hpfin, hp1, hp⟩ := h K ε hε
    exact TauCeti.exists_finset_card_smul_symmDiff_lt_of_sum_tsum_lt hp0 hpfin
      (by simpa only [hp1, mul_one] using hp)
  tfae_have 4 → 5 := fun h ↦ by
    have h1 : IsAmenable G X := isAmenable_of_foelner h
    obtain ⟨ν, hν1, hν⟩ := h1
    exact ⟨IsAmenable.nonempty ⟨ν, hν1, hν⟩, TauCeti.not_paradoxical_univ_of_addContent hν hν1⟩
  tfae_have 5 → 4 := foelner_of_nonempty_and_not_paradoxical
  tfae_have 4 → 1 := isAmenable_of_foelner
  tfae_finish

/-- **Reiter's `ℓ¹(X)` criterion** for amenable group actions (requiring no `[DecidableEq X]`). -/
theorem isAmenable_iff_reiter :
    IsAmenable G X ↔
      ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
        ∃ p : X → ℝ, 0 ≤ p ∧ p.HasFiniteSupport ∧ ∑' x, p x = 1 ∧
          ∑ g ∈ K, ∑' x, |p (g⁻¹ • x) - p x| < ε := by
  classical
  exact (tfae_isAmenable (G := G) (X := X)).out 1 3

/-- **Følner's finite-subset criterion** (`Finset` form) for amenable group actions. -/
theorem isAmenable_iff_foelner [DecidableEq X] :
    IsAmenable G X ↔
      ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
        ∃ F : Finset X, F.Nonempty ∧ ∀ g ∈ K, (#((g • F) ∆ F) : ℝ) < ε * #F :=
  (tfae_isAmenable (G := G) (X := X)).out 1 4

/-- **Følner's finite-subset criterion** (`Set.Finite` / `Nat.card` form, free of
`[DecidableEq X]`) for amenable group actions. -/
theorem isAmenable_iff_foelner_set :
    IsAmenable G X ↔
      ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
        ∃ F : Set X, F.Finite ∧ F.Nonempty ∧
          ∀ g ∈ K, (Nat.card ((g • F) ∆ F : Set X) : ℝ) < ε * Nat.card F := by
  classical
  rw [isAmenable_iff_foelner]
  refine ⟨fun h K ε hε ↦ ?_, fun h K ε hε ↦ ?_⟩
  · obtain ⟨F, hne, hF⟩ := h K ε hε
    refine ⟨(F : Set X), F.finite_toSet, coe_nonempty.2 hne, fun g hg ↦ ?_⟩
    rw [← coe_smul_finset, ← coe_symmDiff, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hF g hg
  · obtain ⟨F, hfin, hne, hF⟩ := h K ε hε
    refine ⟨hfin.toFinset, hfin.toFinset_nonempty.2 hne, fun g hg ↦ ?_⟩
    have hcard := hF g hg
    rwa [← hfin.coe_toFinset, ← coe_smul_finset, ← coe_symmDiff, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard

/-- **Rosenblatt–Tarski Alternative** for group actions: `G` acts amenably on `X` if and only if
`X` is nonempty and not `G`-paradoxical. -/
theorem isAmenable_iff_nonempty_and_not_paradoxical :
    IsAmenable G X ↔ Nonempty X ∧ ¬ TauCeti.Paradoxical G (univ : Set X) := by
  classical
  exact (tfae_isAmenable (G := G) (X := X)).out 1 5

/-- On a nonempty carrier `X`, `G` acts amenably on `X` if and only if `X` is not
`G`-paradoxical. -/
theorem isAmenable_iff_not_paradoxical [Nonempty X] :
    IsAmenable G X ↔ ¬ TauCeti.Paradoxical G (univ : Set X) := by
  rw [isAmenable_iff_nonempty_and_not_paradoxical, and_iff_right ‹_›]

/-- Every action of a group `G` on a finite nonempty type `X` is amenable (witnessed by `F = univ`
with `(g • univ) ∆ univ = ∅` in Følner's condition). -/
theorem isAmenable_of_finite [Finite X] [Nonempty X] : IsAmenable G X := by
  classical
  have := Fintype.ofFinite X
  refine isAmenable_iff_foelner.2 fun _ ε hε ↦ ⟨Finset.univ, Finset.univ_nonempty, fun g _ ↦ ?_⟩
  have hsmul : g • (Finset.univ : Finset X) = Finset.univ := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_univ x,
      fun _ ↦ Finset.mem_smul_finset.2 ⟨g⁻¹ • x, Finset.mem_univ _, smul_inv_smul g x⟩⟩
  rw [hsmul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  exact mul_pos hε (Nat.cast_pos.2 Finset.univ_nonempty.card_pos)

/-- The left regular action of a group `G` on itself is amenable if and only if `G` admits
counting-measure Følner sets. -/
theorem isAmenable_self_iff_hasFoelnerSets :
    IsAmenable G G ↔ TauCeti.HasFoelnerSets G := by
  rw [isAmenable_iff_not_paradoxical, TauCeti.hasFoelnerSets_iff_not_paradoxical_univ]

/-- For a discrete group `G`, the left regular action of `G` on itself is amenable if and only if
`G` is an amenable topological group. -/
theorem isAmenable_self_iff_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] :
    IsAmenable G G ↔ TauCeti.Amenable G := by
  rw [isAmenable_self_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets]

end FiveWayEquivalence

/-! ### 4. `[Nontrivial]` action witnesses on `FreeGroup (Fin 2)` -/

section ActionWitnesses

/-- The trivial left action of `FreeGroup (Fin 2)` on the nontrivial two-element set `Fin 2`. -/
@[instance_reducible]
def freeGroupTrivialActionFinTwo : MulAction (FreeGroup (Fin 2)) (Fin 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `[Nontrivial]` positive witness: the trivial action of the non-amenable group
`FreeGroup (Fin 2)` on the nontrivial two-point space `Fin 2` is amenable. -/
theorem isAmenable_freeGroup_fin_two_trivial :
    @IsAmenable (FreeGroup (Fin 2)) (Fin 2) _ freeGroupTrivialActionFinTwo :=
  let _ : MulAction (FreeGroup (Fin 2)) (Fin 2) := freeGroupTrivialActionFinTwo
  isAmenable_of_trivialAction fun _ _ ↦ rfl

/-- `[Nontrivial]` negative witness: the left regular action of `FreeGroup α` (`[Nontrivial α]`,
e.g. `FreeGroup (Fin 2)`) on itself is not amenable. -/
theorem not_isAmenable_freeGroup_self {α : Type*} [Nontrivial α] :
    ¬ IsAmenable (FreeGroup α) (FreeGroup α) := by
  rw [isAmenable_iff_not_paradoxical, not_not]
  exact FreeGroup.paradoxical_univ

/-- Non-vacuity witness: there exist a `[Nontrivial]` group `G` and a `[Nontrivial]` `G`-set `X`
such that `MulAction.IsAmenable G X` holds. -/
theorem exists_nontrivial_isAmenable :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : Nontrivial X) (act : MulAction G X),
      @IsAmenable G X _ act :=
  ⟨FreeGroup (Fin 2), Fin 2, inferInstance,
    ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩, inferInstance,
    freeGroupTrivialActionFinTwo, isAmenable_freeGroup_fin_two_trivial⟩

/-- Non-tautology witness: there exist a `[Nontrivial]` group `G` and a `[Nontrivial]` `G`-set `X`
such that `¬ MulAction.IsAmenable G X` holds. -/
theorem exists_nontrivial_not_isAmenable :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : Nontrivial X) (act : MulAction G X),
      ¬ @IsAmenable G X _ act :=
  ⟨FreeGroup (Fin 2), FreeGroup (Fin 2), inferInstance,
    ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    inferInstance, not_isAmenable_freeGroup_self⟩

end ActionWitnesses

end MulAction

/-! ### 5. Co-amenable subgroups, permanence, and Eymard's transitivity theorem -/

namespace Subgroup

section Coamenable

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup `H ≤ G` is **co-amenable** in `G` if the canonical left translation action
`g • (x H) = (g * x) H` of `G` on the left coset space `G ⧸ H` is amenable. -/
def IsCoamenable (H : Subgroup G) : Prop := MulAction.IsAmenable G (G ⧸ H)

/-- Definitional characterization of `Subgroup.IsCoamenable`. -/
theorem isCoamenable_def (H : Subgroup G) :
    H.IsCoamenable = MulAction.IsAmenable G (G ⧸ H) := (rfl)

/-- Equivalence characterization of `Subgroup.IsCoamenable`. -/
@[simp, grind =] theorem isCoamenable_iff {H : Subgroup G} :
    H.IsCoamenable ↔ MulAction.IsAmenable G (G ⧸ H) := Iff.rfl

/-- `(a.1)` The trivial subgroup `⊥` is co-amenable in `G` if and only if `G` admits Følner
sets. -/
theorem isCoamenable_bot_iff_hasFoelnerSets :
    (⊥ : Subgroup G).IsCoamenable ↔ TauCeti.HasFoelnerSets G := by
  have hequiv : IsCoamenable (⊥ : Subgroup G) ↔ MulAction.IsAmenable G G :=
    MulAction.isAmenable_iff_of_equiv QuotientGroup.quotientBot.toEquiv fun g q ↦
      Quotient.inductionOn q fun x ↦ by
        change QuotientGroup.quotientBot ((g : G ⧸ (⊥ : Subgroup G)) * (x : G ⧸ (⊥ : Subgroup G))) =
          g * QuotientGroup.quotientBot (x : G ⧸ (⊥ : Subgroup G))
        rw [map_mul]; rfl
  exact hequiv.trans MulAction.isAmenable_self_iff_hasFoelnerSets

/-- For a discrete group `G`, `(⊥ : Subgroup G)` is co-amenable in `G` if and only if `G` is
amenable. -/
theorem isCoamenable_bot_iff_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] :
    (⊥ : Subgroup G).IsCoamenable ↔ TauCeti.Amenable G := by
  rw [isCoamenable_bot_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets]

/-- `(a.2)` The whole group `⊤` is co-amenable in `G`. -/
theorem isCoamenable_top : (⊤ : Subgroup G).IsCoamenable := MulAction.isAmenable_of_finite

/-- `(a.3)` Every finite-index subgroup `L ≤ G` (not assumed normal) is co-amenable in `G`. -/
theorem isCoamenable_of_finiteIndex (L : Subgroup G) [L.FiniteIndex] : L.IsCoamenable :=
  let _ : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  MulAction.isAmenable_of_finite

/-- `(a.4)` A normal subgroup `N ⊴ G` is co-amenable in `G` if and only if the quotient group
`G ⧸ N` admits Følner sets. -/
theorem isCoamenable_normal_iff_hasFoelnerSets (N : Subgroup G) [N.Normal] :
    N.IsCoamenable ↔ TauCeti.HasFoelnerSets (G ⧸ N) := by
  have hfactor : N.IsCoamenable ↔ MulAction.IsAmenable (G ⧸ N) (G ⧸ N) :=
    MulAction.isAmenable_iff_of_equiv_surjective (QuotientGroup.mk'_surjective N)
      (Equiv.refl (G ⧸ N)) fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl
  exact hfactor.trans MulAction.isAmenable_self_iff_hasFoelnerSets

/-- A normal subgroup `N ⊴ G` is co-amenable in `G` if and only if the discrete quotient group
`G ⧸ N` is amenable. -/
theorem isCoamenable_normal_iff_amenable (N : Subgroup G) [N.Normal] [TopologicalSpace (G ⧸ N)]
    [IsTopologicalGroup (G ⧸ N)] [DiscreteTopology (G ⧸ N)] :
    N.IsCoamenable ↔ TauCeti.Amenable (G ⧸ N) := by
  rw [isCoamenable_normal_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets]

/-- `(b.1)` **Upward monotonicity of co-amenability**: if `K ≤ H` and `K` is co-amenable in `G`,
then `H` is co-amenable in `G`. -/
theorem IsCoamenable.mono {K H : Subgroup G} (hKH : K ≤ H) (hK : K.IsCoamenable) :
    H.IsCoamenable :=
  hK.of_equivariant (f := Subgroup.quotientMapOfLE hKH) fun _ q ↦
    Quotient.inductionOn q fun _ ↦ rfl

/-- `(b.2)` **Isomorphism transport of co-amenability**: for any group isomorphism `e : G ≃* G'`,
`H.map e` is co-amenable in `G'` if and only if `H` is co-amenable in `G`. -/
theorem isCoamenable_map_mulEquiv_iff (e : G ≃* G') (H : Subgroup G) :
    (H.map (e : G →* G')).IsCoamenable ↔ H.IsCoamenable :=
  (MulAction.isAmenable_iff_of_equiv_surjective (σ := (e : G →* G')) e.surjective
    (Subgroup.quotientCongr e rfl) (Subgroup.quotientCongr_smul e rfl)).symm

/-- `(b.3)` **Conjugation invariance of co-amenability**: `(MulAut.conj g • H)` is co-amenable in
`G` if and only if `H` is co-amenable in `G`. -/
theorem isCoamenable_conj_smul_iff (g : G) (H : Subgroup G) :
    (MulAut.conj g • H).IsCoamenable ↔ H.IsCoamenable :=
  isCoamenable_map_mulEquiv_iff (MulAut.conj g) H

/-! ### 6. Eymard's transitivity theorem and Følner descent -/

private def eymardSlice (K H : Subgroup G) (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ)) (x : G) :
    ℓ^∞(H ⧸ K.subgroupOf H, ℝ) :=
  lp.compRightInfty
    (Quotient.map' (fun h : H ↦ x * (h : G)) fun h₁ h₂ hh ↦ by
      rw [QuotientGroup.leftRel_apply] at hh ⊢
      have heq : (x * (h₁ : G))⁻¹ * (x * (h₂ : G)) = ((h₁⁻¹ * h₂ : H) : G) := by
        simp [mul_assoc]
      exact heq ▸ ⟨(h₁⁻¹ * h₂ : H).property, Subgroup.mem_subgroupOf.mp hh⟩)
    f

private theorem eymardSlice_apply_mk (K H : Subgroup G) (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ))
    (x : G) (h : H) :
    eymardSlice K H f x (h : H ⧸ K.subgroupOf H) = f ((x * (h : G) : G) : G ⧸ (H ⊓ K)) :=
  (rfl)

private theorem eymardSlice_mul_mem (K H : Subgroup G) (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ))
    (x : G) (h₀ : H) :
    eymardSlice K H f (x * (h₀ : G)) =
      lp.compRightInfty (fun q : H ⧸ K.subgroupOf H ↦ h₀ • q) (eymardSlice K H f x) := by
  ext q
  refine Quotient.inductionOn q fun h ↦ ?_
  change f ((x * (h₀ : G) * (h : G) : G) : G ⧸ (H ⊓ K)) =
    eymardSlice K H f x ((h₀ * h : H) : H ⧸ K.subgroupOf H)
  rw [eymardSlice_apply_mk, Subgroup.coe_mul, mul_assoc]

private theorem eymardSlice_comp_smul (K H : Subgroup G) (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ))
    (g x : G) :
    eymardSlice K H (lp.compRightInfty (fun p : G ⧸ (H ⊓ K) ↦ g⁻¹ • p) f) x =
      eymardSlice K H f (g⁻¹ * x) := by
  ext q
  refine Quotient.inductionOn q fun h ↦ ?_
  change f ((g⁻¹ * (x * (h : G)) : G) : G ⧸ (H ⊓ K)) =
    f ((g⁻¹ * x * (h : G) : G) : G ⧸ (H ⊓ K))
  rw [mul_assoc]

private theorem abs_apply_le_norm_of_map_one {X : Type*} (m : ℓ^∞(X, ℝ) →ₚ[ℝ] ℝ)
    (hm1 : m 1 = 1) (f : ℓ^∞(X, ℝ)) : |m f| ≤ ‖f‖ := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have hle : (-‖f‖) • (1 : ℓ^∞(X, ℝ)) ≤ f := fun x ↦ by
      have hx : |f x| ≤ ‖f‖ :=
        Real.norm_eq_abs (f x) ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero f x
      simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] using neg_le_of_abs_le hx
    have hm_le : m ((-‖f‖) • (1 : ℓ^∞(X, ℝ))) ≤ m f := OrderHomClass.mono m hle
    rwa [map_smul, hm1, smul_eq_mul, mul_one] at hm_le
  · have hle : f ≤ ‖f‖ • (1 : ℓ^∞(X, ℝ)) := fun x ↦ by
      have hx : |f x| ≤ ‖f‖ :=
        Real.norm_eq_abs (f x) ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero f x
      simpa only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] using le_of_abs_le hx
    have hm_le : m f ≤ m (‖f‖ • (1 : ℓ^∞(X, ℝ))) := OrderHomClass.mono m hle
    rwa [map_smul, hm1, smul_eq_mul, mul_one] at hm_le

/-- Intersection form of Eymard's transitivity theorem: if `H` is co-amenable in `G` and
`K.subgroupOf H` is co-amenable in `H`, then `H ⊓ K` is co-amenable in `G`. -/
theorem IsCoamenable.inf_of_subgroupOf {K H : Subgroup G}
    (hH : H.IsCoamenable) (hK : (K.subgroupOf H).IsCoamenable) :
    (H ⊓ K).IsCoamenable := by
  rw [isCoamenable_iff, MulAction.isAmenable_iff_exists_positiveLinearMap] at hH hK ⊢
  obtain ⟨mG, hmG1, hmG⟩ := hH
  obtain ⟨mH, hmH1, hmH⟩ := hK
  let Φfun (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ)) : G ⧸ H → ℝ := fun p ↦
    Quotient.liftOn' p (fun x ↦ mH (eymardSlice K H f x)) fun x y hxy ↦ by
      have hmem : x⁻¹ * y ∈ H := QuotientGroup.leftRel_apply.mp hxy
      let h₀ : H := ⟨x⁻¹ * y, hmem⟩
      have hy : y = x * (h₀ : G) := (mul_inv_cancel_left x y).symm
      rw [hy, eymardSlice_mul_mem]
      simpa only [inv_inv] using (hmH h₀⁻¹ (eymardSlice K H f x)).symm
  have hΦbound (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ)) (p : G ⧸ H) : ‖Φfun f p‖ ≤ ‖f‖ :=
    Quotient.inductionOn p fun _ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_norm_of_map_one mH hmH1 _).trans (lp.norm_compRightInfty_le _ f)
  let Φ (f : ℓ^∞(G ⧸ (H ⊓ K), ℝ)) : ℓ^∞(G ⧸ H, ℝ) :=
    lp.ofForallNormLe (Φfun f) ‖f‖ (hΦbound f)
  let M : ℓ^∞(G ⧸ (H ⊓ K), ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ mG (Φ f)
      map_add' := fun f₁ f₂ ↦ by
        have hadd : Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := by
          ext p; refine Quotient.inductionOn p fun x ↦ ?_
          exact map_add mH (eymardSlice K H f₁ x) (eymardSlice K H f₂ x)
        rw [hadd, map_add]
      map_smul' := fun c f ↦ by
        have hsmul : Φ (c • f) = c • Φ f := by
          ext p; refine Quotient.inductionOn p fun x ↦ ?_
          exact map_smul mH c (eymardSlice K H f x)
        simpa only [RingHom.id_apply, smul_eq_mul] using
          (congrArg mG hsmul).trans (map_smul mG c (Φ f))
      monotone' := fun _ _ h12 ↦ OrderHomClass.mono mG fun p ↦
        Quotient.inductionOn p fun _ ↦ OrderHomClass.mono mH fun _ ↦ h12 _ }
  refine ⟨M, ?_, fun g f ↦ ?_⟩
  · have hΦ1 : Φ 1 = 1 := by
      ext p; exact Quotient.inductionOn p fun _ ↦ hmH1
    exact (congrArg mG hΦ1).trans hmG1
  · have hΦg : Φ (lp.compRightInfty (g⁻¹ • ·) f) = lp.compRightInfty (g⁻¹ • ·) (Φ f) := by
      ext p; refine Quotient.inductionOn p fun x ↦ ?_
      change mH (eymardSlice K H (lp.compRightInfty (g⁻¹ • ·) f) x) =
        mH (eymardSlice K H f (g⁻¹ * x))
      rw [eymardSlice_comp_smul]
    exact (congrArg mG hΦg).trans (hmG g (Φ f))

/-- `(c.1)` **Eymard's Transitivity Theorem**: for subgroups `K ≤ H ≤ G`, if `H` is co-amenable in
`G` and `K` (viewed as `K.subgroupOf H`) is co-amenable in `H`, then `K` is co-amenable in `G`. -/
theorem IsCoamenable.trans {K H : Subgroup G} (hKH : K ≤ H)
    (hH : H.IsCoamenable) (hK : (K.subgroupOf H).IsCoamenable) :
    K.IsCoamenable :=
  inf_of_le_right hKH ▸ hH.inf_of_subgroupOf hK

/-- `(c.2)` **Følner equivalence along a co-amenable subgroup**: whenever `H ≤ G` is co-amenable
in `G`, `G` admits Følner sets if and only if `H` admits Følner sets. -/
theorem IsCoamenable.hasFoelnerSets_iff {H : Subgroup G} (hH : H.IsCoamenable) :
    TauCeti.HasFoelnerSets G ↔ TauCeti.HasFoelnerSets H := by
  refine ⟨fun hG ↦ ?_, fun hFH ↦ ?_⟩
  · let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let _ : TopologicalSpace H := ⊥
    have : DiscreteTopology H := ⟨rfl⟩
    have : IsTopologicalGroup H :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    have : TauCeti.Amenable G := .of_hasFoelnerSets hG
    have : TauCeti.Amenable H := TauCeti.Amenable.of_injective H.subtype H.subtype_injective
    exact TauCeti.Amenable.hasFoelnerSets
  · rw [← isCoamenable_bot_iff_hasFoelnerSets] at hFH ⊢
    exact hH.trans bot_le (H.bot_subgroupOf.symm ▸ hFH)

/-- For a discrete group `G` and a co-amenable subgroup `H ≤ G`, `G` is amenable if and only if
`H` is amenable. -/
theorem IsCoamenable.amenable_iff [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] {H : Subgroup G} [TopologicalSpace H] [IsTopologicalGroup H]
    [DiscreteTopology H] (hH : H.IsCoamenable) :
    TauCeti.Amenable G ↔ TauCeti.Amenable H := by
  rw [TauCeti.amenable_iff_hasFoelnerSets, TauCeti.amenable_iff_hasFoelnerSets,
    hH.hasFoelnerSets_iff]

end Coamenable

/-! ### 7. `[Nontrivial]` separation witnesses for co-amenable subgroups in `FreeGroup (Fin 2)` -/

section Witnesses

/-- Word-length parity homomorphism `FreeGroup (Fin 2) →* Multiplicative (ZMod 2)` sending each
generator to the nontrivial element `ofAdd 1`. -/
def freeGroupParityHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)

/-- Definitional unfolding of `Subgroup.freeGroupParityHom`. -/
theorem freeGroupParityHom_def :
    freeGroupParityHom = FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 2) := (rfl)

/-- Value of `Subgroup.freeGroupParityHom` on each generator `FreeGroup.of i`. -/
@[simp, grind =] theorem freeGroupParityHom_of (i : Fin 2) :
    freeGroupParityHom (FreeGroup.of i) = Multiplicative.ofAdd (1 : ZMod 2) :=
  FreeGroup.lift_apply_of

private theorem freeGroupParityHom_surjective : Surjective freeGroupParityHom := fun y ↦ by
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases k
  · exact ⟨1, map_one freeGroupParityHom⟩
  · exact ⟨FreeGroup.of 0, freeGroupParityHom_of 0⟩

/-- The index-`2` word-length parity subgroup of `FreeGroup (Fin 2)`, kernel of
`Subgroup.freeGroupParityHom`. -/
def freeGroupParitySubgroup : Subgroup (FreeGroup (Fin 2)) := freeGroupParityHom.ker

/-- Definitional unfolding of `Subgroup.freeGroupParitySubgroup`. -/
theorem freeGroupParitySubgroup_def : freeGroupParitySubgroup = freeGroupParityHom.ker := (rfl)

/-- Membership characterization for `Subgroup.freeGroupParitySubgroup`. -/
@[simp, grind =] theorem mem_freeGroupParitySubgroup_iff {w : FreeGroup (Fin 2)} :
    w ∈ freeGroupParitySubgroup ↔ freeGroupParityHom w = 1 := Iff.rfl

/-- `Subgroup.freeGroupParitySubgroup` has finite index in `FreeGroup (Fin 2)`. -/
instance instFiniteIndexFreeGroupParitySubgroup : freeGroupParitySubgroup.FiniteIndex :=
  Subgroup.finiteIndex_ker freeGroupParityHom

/-- `Subgroup.freeGroupParitySubgroup` has exact index `2` in `FreeGroup (Fin 2)`. -/
@[simp] theorem index_freeGroupParitySubgroup : freeGroupParitySubgroup.index = 2 := by
  rw [freeGroupParitySubgroup_def, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ freeGroupParityHom_surjective, Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

/-- `Subgroup.freeGroupParitySubgroup` is a proper nontrivial subgroup (`≠ ⊥` and `≠ ⊤`) of
`FreeGroup (Fin 2)`. -/
theorem freeGroupParitySubgroup_ne_bot_and_ne_top :
    freeGroupParitySubgroup ≠ ⊥ ∧ freeGroupParitySubgroup ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) ∈ freeGroupParitySubgroup := by
      rw [mem_freeGroupParitySubgroup_iff, map_mul, freeGroupParityHom_of, freeGroupParityHom_of,
        ← ofAdd_add]
      rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have hlen := congrArg (fun w ↦ w.toWord.length) hmem
    simp [FreeGroup.toWord_mul] at hlen
  · have hmem : FreeGroup.of (0 : Fin 2) ∈ freeGroupParitySubgroup := htop ▸ Subgroup.mem_top _
    rw [mem_freeGroupParitySubgroup_iff, freeGroupParityHom_of] at hmem
    exact absurd (Multiplicative.ofAdd.injective hmem) (by decide)

/-- The index-`2` parity subgroup `freeGroupParitySubgroup` is co-amenable in
`FreeGroup (Fin 2)`. -/
theorem isCoamenable_freeGroupParitySubgroup : freeGroupParitySubgroup.IsCoamenable :=
  isCoamenable_of_finiteIndex freeGroupParitySubgroup

/-- The trivial subgroup `⊥` of `FreeGroup α` (`[Nontrivial α]`) is not co-amenable. -/
theorem not_isCoamenable_bot_freeGroup {α : Type*} [Nontrivial α] :
    ¬ (⊥ : Subgroup (FreeGroup α)).IsCoamenable := by
  rw [isCoamenable_bot_iff_hasFoelnerSets, TauCeti.hasFoelnerSets_iff_not_paradoxical_univ,
    not_not]
  exact FreeGroup.paradoxical_univ

/-- `[Nontrivial]` separation witness: `FreeGroup (Fin 2)` does not admit Følner sets, yet admits a
proper nontrivial subgroup (`freeGroupParitySubgroup`, of index `2`) that is co-amenable while `⊥`
is not co-amenable. -/
theorem exists_nontrivial_coamenable_not_hasFoelnerSets :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ H.IsCoamenable ∧ ¬ (⊥ : Subgroup G).IsCoamenable ∧
        ¬ TauCeti.HasFoelnerSets G := by
  have hnot : ¬ (⊥ : Subgroup (FreeGroup (Fin 2))).IsCoamenable := not_isCoamenable_bot_freeGroup
  exact ⟨FreeGroup (Fin 2), inferInstance,
    ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩, freeGroupParitySubgroup,
    freeGroupParitySubgroup_ne_bot_and_ne_top.1,
    freeGroupParitySubgroup_ne_bot_and_ne_top.2,
    isCoamenable_freeGroupParitySubgroup,
    hnot, mt isCoamenable_bot_iff_hasFoelnerSets.2 hnot⟩

/-- `[Nontrivial]` negative witness for `Subgroup.IsCoamenable`: there exist a `[Nontrivial]` group
`G` and a subgroup `H ≤ G` that is not co-amenable in `G`. -/
theorem exists_nontrivial_not_isCoamenable :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G), ¬ H.IsCoamenable :=
  ⟨FreeGroup (Fin 2), inferInstance, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    ⊥, not_isCoamenable_bot_freeGroup⟩

end Witnesses

end Subgroup
