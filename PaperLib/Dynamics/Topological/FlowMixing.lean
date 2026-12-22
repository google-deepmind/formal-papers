module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Topological Transitivity, Mixing, and Quotient Lifting for Continuous Flows

This module develops topological transitivity, topological mixing, dense forward orbits, and
cover/quotient lifting for continuous real flows `φ : Flow ℝ X` on topological spaces. It proves
Eberlein's Baire-category equivalences between topological transitivity and residual existence of
dense forward orbits, establishes invariance under topological conjugacy and positive time
rescaling, constructs orbit-quotient flows `Flow.quotient` for commuting continuous group actions,
proves cover-lifting equivalences for transitivity and mixing, and supplies concrete `[Nontrivial]`
witnesses separating dense two-sided orbits, topological transitivity, and topological mixing.

## Main declarations

- `Flow.rescale`, `Flow.quotient`: time-rescaled real flows and induced quotient flows on
  `MulAction.orbitRel.Quotient Γ X`.
- `Dynamics.HasDenseForwardOrbit`, `Dynamics.HasDenseOrbit`,
  `Dynamics.IsTopologicallyTransitiveFlow`, `Dynamics.IsTopologicallyMixingFlow`: dense-orbit,
  transitivity, and mixing predicates for `φ : Flow ℝ X`, together with
  `Dynamics.inter_flow_image_nonempty_iff`,
  `Dynamics.isTopologicallyTransitiveFlow_iff_exists_tendsto_atTop`,
  `Dynamics.isTopologicallyMixingFlow_iff_exists_pos_lt`, and
  `Dynamics.IsTopologicallyMixingFlow.isTopologicallyTransitiveFlow`.
- `Dynamics.HasDenseForwardOrbit.dense_range_Ici`,
  `Dynamics.HasDenseForwardOrbit.isTopologicallyTransitiveFlow`,
  `Dynamics.IsTopologicallyTransitiveFlow.isGδ_and_dense_hasDenseForwardOrbit`,
  `Dynamics.isTopologicallyTransitiveFlow_tfae`: Eberlein's characterization of topological
  transitivity via dense forward orbits on second-countable Baire spaces.
- `Homeomorph.isTopologicallyTransitiveFlow_iff`, `Homeomorph.isTopologicallyMixingFlow_iff`,
  `Dynamics.isTopologicallyTransitiveFlow_rescale_iff`,
  `Dynamics.isTopologicallyMixingFlow_rescale_iff`: conjugacy and positive time-rescaling
  invariance.
- `Dynamics.IsCoverTopologicallyTransitiveFlow`, `Dynamics.IsCoverTopologicallyMixingFlow`,
  `Dynamics.isTopologicallyTransitiveFlow_iff_isCoverTopologicallyTransitiveFlow`,
  `Dynamics.isTopologicallyMixingFlow_iff_isCoverTopologicallyMixingFlow`,
  `Dynamics.isTopologicallyTransitiveFlow_quotient_iff`,
  `Dynamics.isTopologicallyMixingFlow_quotient_iff`: cover formulations and quotient-lifting
  equivalences.
- `Dynamics.realTranslationFlow`, `Dynamics.addCircleFlow`,
  `Dynamics.not_isTopologicallyTransitiveFlow_id_real`,
  `Dynamics.not_isTopologicallyTransitiveFlow_add_real`,
  `Dynamics.isTopologicallyTransitiveFlow_addCircle`,
  `Dynamics.not_isTopologicallyMixingFlow_addCircle`,
  `Dynamics.isCoverTopologicallyMixingFlow_id_real_realUnits`,
  `Dynamics.isTopologicallyMixingFlow_quotient_id_real_realUnits`: concrete `[Nontrivial]`
  witnesses.
-/

public section

open Filter Set Topology

/-! ### Flow constructions: time rescaling and orbit-quotient flows -/

namespace Flow

section Rescale

variable {X : Type*} [TopologicalSpace X]

/-- Time-rescaling of a continuous real flow `φ : Flow ℝ X` by a real constant `c`:
`(φ.rescale c) t x = φ (c * t) x`. -/
@[expose]
def rescale (φ : Flow ℝ X) (c : ℝ) : Flow ℝ X where
  toFun t x := φ (c * t) x
  cont' := φ.cont'.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  map_add' t₁ t₂ x := by rw [mul_add, φ.map_add]
  map_zero' x := by rw [mul_zero, φ.map_zero_apply]

lemma rescale_def (φ : Flow ℝ X) (c : ℝ) :
    (φ.rescale c : ℝ → X → X) = fun t x ↦ φ (c * t) x := rfl

@[simp, grind =]
lemma rescale_apply (φ : Flow ℝ X) (c t : ℝ) (x : X) : φ.rescale c t x = φ (c * t) x := rfl

@[simp]
lemma rescale_one (φ : Flow ℝ X) : φ.rescale 1 = φ := by
  ext t x; simp

@[simp]
lemma rescale_zero (φ : Flow ℝ X) : φ.rescale 0 = Flow.id ℝ X := by
  ext t x; simp

/-- Iterated time-rescalings multiply their scaling constants. -/
lemma rescale_rescale (φ : Flow ℝ X) (c₁ c₂ : ℝ) :
    (φ.rescale c₁).rescale c₂ = φ.rescale (c₁ * c₂) := by
  ext t x; simp [mul_assoc]

end Rescale

section Quotient

variable {X : Type*} [TopologicalSpace X]

/-- Induced continuous real flow on the orbit quotient `MulAction.orbitRel.Quotient Γ X` for a
continuous group action of `Γ` on `X` commuting with `φ : Flow ℝ X`. -/
@[expose]
def quotient (φ : Flow ℝ X) (Γ : Type*) [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (hcomm : ∀ (γ : Γ) (t : ℝ) (x : X), φ t (γ • x) = γ • φ t x) :
    Flow ℝ (MulAction.orbitRel.Quotient Γ X) where
  toFun t := Quotient.map' (φ t) fun x₁ x₂ h ↦ by
    rcases h with ⟨γ, rfl⟩
    exact ⟨γ, (hcomm γ t x₂).symm⟩
  cont' := by
    let π : X → MulAction.orbitRel.Quotient Γ X := Quotient.mk (MulAction.orbitRel Γ X)
    have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
    have hprod : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) π) :=
      ⟨Function.surjective_id.prodMap hπ.surjective, continuous_id.prodMap hπ.continuous,
        IsOpenMap.id.prodMap hπ.isOpenMap⟩
    rw [← hprod.continuous_comp_iff]
    have hcomp :
        (Function.uncurry fun t ↦ Quotient.map' (φ t) fun x₁ x₂ h ↦ by
            rcases h with ⟨γ, rfl⟩
            exact ⟨γ, (hcomm γ t x₂).symm⟩) ∘ Prod.map id π =
          π ∘ Function.uncurry (fun t x ↦ φ t x) := by
      ext ⟨t, x⟩; rfl
    rw [hcomp]
    exact hπ.continuous.comp φ.cont'
  map_add' t₁ t₂ q := Quotient.inductionOn q fun x ↦ congrArg
    (Quotient.mk (MulAction.orbitRel Γ X)) (φ.map_add t₁ t₂ x)
  map_zero' q := Quotient.inductionOn q fun x ↦ congrArg
    (Quotient.mk (MulAction.orbitRel Γ X)) (φ.map_zero_apply x)

lemma quotient_def (φ : Flow ℝ X) (Γ : Type*) [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (hcomm : ∀ (γ : Γ) (t : ℝ) (x : X), φ t (γ • x) = γ • φ t x) (t : ℝ) (x : X) :
    φ.quotient Γ hcomm t (Quotient.mk (MulAction.orbitRel Γ X) x) =
      Quotient.mk (MulAction.orbitRel Γ X) (φ t x) := rfl

@[simp, grind =]
lemma quotient_apply (φ : Flow ℝ X) (Γ : Type*) [Group Γ] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (hcomm : ∀ (γ : Γ) (t : ℝ) (x : X), φ t (γ • x) = γ • φ t x)
    (t : ℝ) (x : X) :
    φ.quotient Γ hcomm t (Quotient.mk (MulAction.orbitRel Γ X) x) =
      Quotient.mk (MulAction.orbitRel Γ X) (φ t x) := rfl

end Quotient

end Flow

/-! ### Core definitions and equivalences for flows -/

namespace Dynamics

section CoreDefs

variable {X : Type*} [TopologicalSpace X]

/-- A point `x : X` has a dense forward orbit under `φ : Flow ℝ X` if `{φ t x | 0 ≤ t}` is dense
in `X`. -/
@[expose]
def HasDenseForwardOrbit (φ : Flow ℝ X) (x : X) : Prop :=
  Dense (Set.range fun t : Set.Ici (0 : ℝ) ↦ φ t.val x)

lemma hasDenseForwardOrbit_def (φ : Flow ℝ X) (x : X) :
    HasDenseForwardOrbit φ x = Dense (Set.range fun t : Set.Ici (0 : ℝ) ↦ φ t.val x) := rfl

lemma hasDenseForwardOrbit_iff {φ : Flow ℝ X} {x : X} :
    HasDenseForwardOrbit φ x ↔ Dense (Set.range fun t : Set.Ici (0 : ℝ) ↦ φ t.val x) := Iff.rfl

/-- A point `x : X` has a dense two-sided orbit under `φ : Flow ℝ X` if `{φ t x | t : ℝ}` is dense
in `X`. -/
@[expose]
def HasDenseOrbit (φ : Flow ℝ X) (x : X) : Prop :=
  Dense (Set.range fun t : ℝ ↦ φ t x)

lemma hasDenseOrbit_def (φ : Flow ℝ X) (x : X) :
    HasDenseOrbit φ x = Dense (Set.range fun t : ℝ ↦ φ t x) := rfl

lemma hasDenseOrbit_iff {φ : Flow ℝ X} {x : X} :
    HasDenseOrbit φ x ↔ Dense (Set.range fun t : ℝ ↦ φ t x) := Iff.rfl

/-- A dense forward orbit is in particular a dense two-sided orbit. -/
theorem HasDenseForwardOrbit.hasDenseOrbit {φ : Flow ℝ X} {x : X}
    (hx : HasDenseForwardOrbit φ x) : HasDenseOrbit φ x := by
  rw [hasDenseForwardOrbit_iff] at hx
  rw [hasDenseOrbit_iff]
  refine hx.mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨t.val, rfl⟩

/-- A continuous real flow `φ : Flow ℝ X` is topologically transitive if for all nonempty open sets
`U, V ⊆ X` and every threshold `T : ℝ`, there exists `t > T` with `(U ∩ φ t '' V).Nonempty`. -/
@[expose]
def IsTopologicallyTransitiveFlow (φ : Flow ℝ X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ T : ℝ, ∃ t : ℝ, T < t ∧ (U ∩ φ t '' V).Nonempty

lemma isTopologicallyTransitiveFlow_def (φ : Flow ℝ X) :
    IsTopologicallyTransitiveFlow φ =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∀ T : ℝ, ∃ t : ℝ, T < t ∧ (U ∩ φ t '' V).Nonempty) := rfl

lemma isTopologicallyTransitiveFlow_iff {φ : Flow ℝ X} :
    IsTopologicallyTransitiveFlow φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∀ T : ℝ, ∃ t : ℝ, T < t ∧ (U ∩ φ t '' V).Nonempty := Iff.rfl

/-- A continuous real flow `φ : Flow ℝ X` is topologically mixing if for all nonempty open sets
`U, V ⊆ X`, there exists `T : ℝ` such that `(U ∩ φ t '' V).Nonempty` for all `t ≥ T`. -/
@[expose]
def IsTopologicallyMixingFlow (φ : Flow ℝ X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → (U ∩ φ t '' V).Nonempty

lemma isTopologicallyMixingFlow_def (φ : Flow ℝ X) :
    IsTopologicallyMixingFlow φ =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → (U ∩ φ t '' V).Nonempty) := rfl

lemma isTopologicallyMixingFlow_iff {φ : Flow ℝ X} :
    IsTopologicallyMixingFlow φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → (U ∩ φ t '' V).Nonempty := Iff.rfl

/-- Time-reversal symmetry of flow intersections: `U` meets `φ t '' V` if and only if `φ (-t) '' U`
meets `V`. -/
theorem inter_flow_image_nonempty_iff (φ : Flow ℝ X) (t : ℝ) (U V : Set X) :
    (U ∩ φ t '' V).Nonempty ↔ (φ (-t) '' U ∩ V).Nonempty := by
  constructor
  · rintro ⟨y, hyU, x, hxV, rfl⟩
    exact ⟨x, ⟨φ t x, hyU, by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]⟩, hxV⟩
  · rintro ⟨x, ⟨y, hyU, rfl⟩, hxV⟩
    exact ⟨y, hyU, φ (-t) y, hxV, by rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]⟩

/-- Sequential characterization of `Dynamics.IsTopologicallyTransitiveFlow`: `φ` is topologically
transitive if and only if for all nonempty open `U, V`, there exists `t : ℕ → ℝ` tending to `+∞`
with `(U ∩ φ (t n) '' V).Nonempty` for every `n : ℕ`. -/
theorem isTopologicallyTransitiveFlow_iff_exists_tendsto_atTop {φ : Flow ℝ X} :
    IsTopologicallyTransitiveFlow φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n : ℕ, (U ∩ φ (t n) '' V).Nonempty := by
  constructor
  · intro hφ U V hU hUne hV hVne
    choose t ht_gt ht_ne using fun n : ℕ ↦ hφ U V hU hUne hV hVne (n : ℝ)
    exact ⟨t, tendsto_atTop_mono (fun n ↦ (ht_gt n).le) tendsto_natCast_atTop_atTop, ht_ne⟩
  · intro h U V hU hUne hV hVne T
    obtain ⟨t, ht_top, ht_ne⟩ := h U V hU hUne hV hVne
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht_top (T + 1)).exists
    exact ⟨t n, by linarith, ht_ne n⟩

/-- Strict positive-threshold characterization of `Dynamics.IsTopologicallyMixingFlow`: `φ` is
topologically mixing if and only if for all nonempty open `U, V`, there exists `T > 0` such that
`(U ∩ φ t '' V).Nonempty` for all `t > T`. -/
theorem isTopologicallyMixingFlow_iff_exists_pos_lt {φ : Flow ℝ X} :
    IsTopologicallyMixingFlow φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t → (U ∩ φ t '' V).Nonempty := by
  constructor
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1),
      fun t ht ↦ hT t ((le_max_left T 1).trans ht.le)⟩
  · intro h U V hU hUne hV hVne
    obtain ⟨T, _, hT⟩ := h U V hU hUne hV hVne
    exact ⟨T + 1, fun t ht ↦ hT t (by linarith)⟩

/-- Every topologically mixing flow is topologically transitive. -/
theorem IsTopologicallyMixingFlow.isTopologicallyTransitiveFlow {φ : Flow ℝ X}
    (hφ : IsTopologicallyMixingFlow φ) : IsTopologicallyTransitiveFlow φ := by
  intro U V hU hUne hV hVne T
  obtain ⟨T₀, hT₀⟩ := hφ U V hU hUne hV hVne
  exact ⟨max T T₀ + 1, lt_of_le_of_lt (le_max_left T T₀) (lt_add_one _),
    hT₀ _ ((le_max_right T T₀).trans (le_add_of_nonneg_right zero_le_one))⟩

end CoreDefs

/-! ### Eberlein's Baire-category equivalences for topological transitivity -/

section Eberlein

variable {X : Type*} [TopologicalSpace X]

/-- If `x` has a dense forward orbit under `φ : Flow ℝ X`, then every forward tail
`{φ t x | T ≤ t}` (`T : ℝ`) is dense in `X`. -/
theorem HasDenseForwardOrbit.dense_range_Ici {φ : Flow ℝ X} {x : X}
    (hx : HasDenseForwardOrbit φ x) (T : ℝ) :
    Dense (Set.range fun t : Set.Ici T ↦ φ t.val x) := by
  have hEq :
      (Set.range fun t : Set.Ici T ↦ φ t.val x) =
        (φ.toHomeomorph T) '' (Set.range fun s : Set.Ici (0 : ℝ) ↦ φ s.val x) := by
    ext y
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      refine ⟨φ (t - T) x, ⟨⟨t - T, sub_nonneg.mpr ht⟩, rfl⟩, ?_⟩
      simp only [Flow.toHomeomorph_apply, ← φ.map_add, add_sub_cancel]
    · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
      refine ⟨⟨T + s, le_add_of_nonneg_right hs⟩, ?_⟩
      simp only [Flow.toHomeomorph_apply, ← φ.map_add]
  rw [hEq]
  exact (φ.toHomeomorph T).surjective.denseRange.dense_of_mapsTo (φ.toHomeomorph T).continuous hx
    (mapsTo_image _ _)

/-- Existence of a point with a dense forward orbit implies topological transitivity of the flow. -/
theorem HasDenseForwardOrbit.isTopologicallyTransitiveFlow {φ : Flow ℝ X} {x : X}
    (hx : HasDenseForwardOrbit φ x) : IsTopologicallyTransitiveFlow φ := by
  intro U V hU hUne hV hVne T
  obtain ⟨_, hsV, ⟨s, _⟩, rfl⟩ := hx.inter_open_nonempty V hV hVne
  obtain ⟨_, hrU, ⟨r, hr⟩, rfl⟩ :=
    (hx.dense_range_Ici (T + s + 1)).inter_open_nonempty U hU hUne
  refine ⟨r - s, by linarith [mem_Ici.mp hr], φ r x, hrU, φ s x, hsV, ?_⟩
  rw [← φ.map_add, sub_add_cancel]

/-- On a second-countable Baire space, the set of points with dense forward orbit under a
topologically transitive real flow is a dense `Gδ` subset. -/
theorem IsTopologicallyTransitiveFlow.isGδ_and_dense_hasDenseForwardOrbit
    [SecondCountableTopology X] [BaireSpace X] {φ : Flow ℝ X}
    (hφ : IsTopologicallyTransitiveFlow φ) :
    IsGδ {x : X | HasDenseForwardOrbit φ x} ∧ Dense {x : X | HasDenseForwardOrbit φ x} := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let B' : Set (Set X) := {U ∈ B | U.Nonempty}
  have hB'_count : B'.Countable := hB_count.mono fun _ hU ↦ hU.1
  let W : Set X → Set X := fun U ↦ ⋃ t ∈ Set.Ici (0 : ℝ), φ t ⁻¹' U
  have hEq : {x : X | HasDenseForwardOrbit φ x} = ⋂ U ∈ B', W U := by
    ext x
    simp only [mem_ofPred_eq, hasDenseForwardOrbit_iff, dense_iff_inter_open, mem_iInter, W,
      mem_iUnion, mem_Ici, mem_preimage]
    constructor
    · intro hx U hU
      obtain ⟨y, hyU, ⟨t, ht⟩, rfl⟩ := hx U (hB_basis.isOpen hU.1) hU.2
      exact ⟨t, ht, hyU⟩
    · intro hx O hO ⟨y, hyO⟩
      obtain ⟨U, hUB, hyU, hUO⟩ := hB_basis.exists_subset_of_mem_open hyO hO
      obtain ⟨t, ht, htxU⟩ := hx U ⟨hUB, ⟨y, hyU⟩⟩
      exact ⟨φ t x, hUO htxU, ⟨t, ht⟩, rfl⟩
  have hW_open : ∀ U ∈ B', IsOpen (W U) := fun U hU ↦
    isOpen_biUnion fun t _ ↦ (hB_basis.isOpen hU.1).preimage (φ.continuous_toFun t)
  have hW_dense : ∀ U ∈ B', Dense (W U) := fun U hU ↦ dense_iff_inter_open.mpr fun V hV hVne ↦ by
    obtain ⟨t, ht_pos, y, hyU, v, hvV, rfl⟩ := hφ U V (hB_basis.isOpen hU.1) hU.2 hV hVne 0
    exact ⟨v, hvV, mem_biUnion ht_pos.le hyU⟩
  rw [hEq]
  refine ⟨IsGδ.biInter hB'_count fun U hU ↦ (hW_open U hU).isGδ, ?_⟩
  rw [← sInter_image]
  exact dense_sInter_of_isOpen (by rintro _ ⟨U, hU, rfl⟩; exact hW_open U hU)
    (hB'_count.image W) (by rintro _ ⟨U, hU, rfl⟩; exact hW_dense U hU)

/-- Eberlein's characterization of topological transitivity on a nonempty second-countable Baire
space: topological transitivity, existence of a dense forward orbit, and residuality (dense `Gδ`)
of the set of points with dense forward orbit are equivalent. -/
theorem isTopologicallyTransitiveFlow_tfae [SecondCountableTopology X] [BaireSpace X] [Nonempty X]
    (φ : Flow ℝ X) :
    List.TFAE [
      IsTopologicallyTransitiveFlow φ,
      ∃ x : X, HasDenseForwardOrbit φ x,
      IsGδ {x : X | HasDenseForwardOrbit φ x} ∧ Dense {x : X | HasDenseForwardOrbit φ x}
    ] := by
  tfae_have 1 → 3 := fun hφ ↦ hφ.isGδ_and_dense_hasDenseForwardOrbit
  tfae_have 3 → 2 := fun ⟨_, hd⟩ ↦ hd.nonempty
  tfae_have 2 → 1 := fun ⟨_, hx⟩ ↦ hx.isTopologicallyTransitiveFlow
  tfae_finish

end Eberlein

end Dynamics

/-! ### Conjugacy invariance of transitivity and mixing -/

namespace Homeomorph

section FlowConjugacy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma symm_conj {h : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : ∀ t x, h (φ t x) = ψ t (h x)) (t : ℝ) (y : Y) :
    h.symm (ψ t y) = φ t (h.symm y) := by
  have h1 := hconj t (h.symm y)
  rw [h.apply_symm_apply] at h1
  exact h.injective (by rw [h.apply_symm_apply, h1])

private lemma isTopologicallyTransitiveFlow_of_conj (h : X ≃ₜ Y) {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : ∀ t x, h (φ t x) = ψ t (h x)) (hφ : Dynamics.IsTopologicallyTransitiveFlow φ) :
    Dynamics.IsTopologicallyTransitiveFlow ψ := by
  intro U V hU hUne hV hVne T
  obtain ⟨t, ht, x, hxU, v, hvV, rfl⟩ :=
    hφ (h ⁻¹' U) (h ⁻¹' V) (hU.preimage h.continuous) (hUne.preimage h.surjective)
      (hV.preimage h.continuous) (hVne.preimage h.surjective) T
  exact ⟨t, ht, h (φ t v), hxU, h v, hvV, (hconj t v).symm⟩

/-- Topological conjugacy preserves topological transitivity of real flows. -/
theorem isTopologicallyTransitiveFlow_iff (h : X ≃ₜ Y) {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : ∀ t x, h (φ t x) = ψ t (h x)) :
    Dynamics.IsTopologicallyTransitiveFlow φ ↔ Dynamics.IsTopologicallyTransitiveFlow ψ :=
  ⟨h.isTopologicallyTransitiveFlow_of_conj hconj,
    h.symm.isTopologicallyTransitiveFlow_of_conj (symm_conj hconj)⟩

private lemma isTopologicallyMixingFlow_of_conj (h : X ≃ₜ Y) {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : ∀ t x, h (φ t x) = ψ t (h x)) (hφ : Dynamics.IsTopologicallyMixingFlow φ) :
    Dynamics.IsTopologicallyMixingFlow ψ := by
  intro U V hU hUne hV hVne
  obtain ⟨T, hT⟩ :=
    hφ (h ⁻¹' U) (h ⁻¹' V) (hU.preimage h.continuous) (hUne.preimage h.surjective)
      (hV.preimage h.continuous) (hVne.preimage h.surjective)
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨x, hxU, v, hvV, rfl⟩ := hT t ht
  exact ⟨h (φ t v), hxU, h v, hvV, (hconj t v).symm⟩

/-- Topological conjugacy preserves topological mixing of real flows. -/
theorem isTopologicallyMixingFlow_iff (h : X ≃ₜ Y) {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : ∀ t x, h (φ t x) = ψ t (h x)) :
    Dynamics.IsTopologicallyMixingFlow φ ↔ Dynamics.IsTopologicallyMixingFlow ψ :=
  ⟨h.isTopologicallyMixingFlow_of_conj hconj,
    h.symm.isTopologicallyMixingFlow_of_conj (symm_conj hconj)⟩

end FlowConjugacy

end Homeomorph

/-! ### Positive time-rescaling invariance and cover/quotient lifting -/

namespace Dynamics

section RescaleInvariance

variable {X : Type*} [TopologicalSpace X]

private lemma rescale_div_eq {φ : Flow ℝ X} {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    (φ.rescale c) (s / c) = φ s :=
  funext fun x ↦ by simp [Flow.rescale_apply, mul_div_cancel₀ _ hc]

/-- Positive time-rescaling preserves topological transitivity of real flows. -/
theorem isTopologicallyTransitiveFlow_rescale_iff {φ : Flow ℝ X} {c : ℝ} (hc : 0 < c) :
    IsTopologicallyTransitiveFlow (φ.rescale c) ↔ IsTopologicallyTransitiveFlow φ := by
  constructor
  · intro hφ U V hU hUne hV hVne T
    obtain ⟨t, ht, hne⟩ := hφ U V hU hUne hV hVne (T / c)
    exact ⟨c * t, (div_lt_iff₀' hc).mp ht, hne⟩
  · intro hφ U V hU hUne hV hVne T
    obtain ⟨s, hs, hne⟩ := hφ U V hU hUne hV hVne (c * T)
    exact ⟨s / c, (lt_div_iff₀' hc).mpr hs, by rwa [rescale_div_eq hc.ne' s]⟩

/-- Positive time-rescaling preserves topological mixing of real flows. -/
theorem isTopologicallyMixingFlow_rescale_iff {φ : Flow ℝ X} {c : ℝ} (hc : 0 < c) :
    IsTopologicallyMixingFlow (φ.rescale c) ↔ IsTopologicallyMixingFlow φ := by
  constructor
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    refine ⟨c * T, fun s hs ↦ ?_⟩
    simpa only [rescale_div_eq hc.ne' s] using hT (s / c) ((le_div_iff₀' hc).mpr hs)
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    exact ⟨T / c, fun t ht ↦ hT (c * t) ((div_le_iff₀' hc).mp ht)⟩

end RescaleInvariance

section CoverLifting

variable {X : Type*} [TopologicalSpace X]

/-- Cover topological transitivity of a continuous real flow `φ : Flow ℝ X` modulo an action of
`Γ` on `X`: for all nonempty open `U, V ⊆ X` and every `T : ℝ`, there exist `t > T` and `γ : Γ`
such that `((γ • ·) '' U ∩ φ t '' V).Nonempty`. -/
@[expose]
def IsCoverTopologicallyTransitiveFlow (Γ : Type*) [SMul Γ X] (φ : Flow ℝ X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ T : ℝ, ∃ t : ℝ, T < t ∧ ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty

lemma isCoverTopologicallyTransitiveFlow_def (Γ : Type*) [SMul Γ X] (φ : Flow ℝ X) :
    IsCoverTopologicallyTransitiveFlow Γ φ =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∀ T : ℝ, ∃ t : ℝ, T < t ∧ ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty) := rfl

lemma isCoverTopologicallyTransitiveFlow_iff {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X} :
    IsCoverTopologicallyTransitiveFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∀ T : ℝ, ∃ t : ℝ, T < t ∧ ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty := Iff.rfl

/-- Cover topological mixing of a continuous real flow `φ : Flow ℝ X` modulo an action of `Γ` on
`X`: for all nonempty open `U, V ⊆ X`, there exists `T : ℝ` such that for every `t ≥ T`, some
`γ : Γ` satisfies `((γ • ·) '' U ∩ φ t '' V).Nonempty`. -/
@[expose]
def IsCoverTopologicallyMixingFlow (Γ : Type*) [SMul Γ X] (φ : Flow ℝ X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty

lemma isCoverTopologicallyMixingFlow_def (Γ : Type*) [SMul Γ X] (φ : Flow ℝ X) :
    IsCoverTopologicallyMixingFlow Γ φ =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty) := rfl

lemma isCoverTopologicallyMixingFlow_iff {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X} :
    IsCoverTopologicallyMixingFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty := Iff.rfl

/-- Cover topological mixing implies cover topological transitivity. -/
theorem IsCoverTopologicallyMixingFlow.isCoverTopologicallyTransitiveFlow {Γ : Type*} [SMul Γ X]
    {φ : Flow ℝ X} (hφ : IsCoverTopologicallyMixingFlow Γ φ) :
    IsCoverTopologicallyTransitiveFlow Γ φ := by
  intro U V hU hUne hV hVne T
  obtain ⟨T₀, hT₀⟩ := hφ U V hU hUne hV hVne
  exact ⟨max T T₀ + 1, lt_of_le_of_lt (le_max_left T T₀) (lt_add_one _),
    hT₀ _ ((le_max_right T T₀).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- Sequential characterization of `Dynamics.IsCoverTopologicallyTransitiveFlow`. -/
theorem isCoverTopologicallyTransitiveFlow_iff_exists_tendsto_atTop {Γ : Type*} [SMul Γ X]
    {φ : Flow ℝ X} :
    IsCoverTopologicallyTransitiveFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          ∀ n : ℕ, ∃ γ : Γ, ((γ • ·) '' U ∩ φ (t n) '' V).Nonempty := by
  constructor
  · intro hφ U V hU hUne hV hVne
    choose t ht_gt ht_ne using fun n : ℕ ↦ hφ U V hU hUne hV hVne (n : ℝ)
    exact ⟨t, tendsto_atTop_mono (fun n ↦ (ht_gt n).le) tendsto_natCast_atTop_atTop, ht_ne⟩
  · intro h U V hU hUne hV hVne T
    obtain ⟨t, ht_top, ht_ne⟩ := h U V hU hUne hV hVne
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht_top (T + 1)).exists
    exact ⟨t n, by linarith, ht_ne n⟩

/-- Orbit-union characterization of `Dynamics.IsCoverTopologicallyTransitiveFlow`. -/
theorem isCoverTopologicallyTransitiveFlow_iff_iUnion {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X} :
    IsCoverTopologicallyTransitiveFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∀ T : ℝ, ∃ t : ℝ, T < t ∧ ((⋃ γ : Γ, (γ • ·) '' U) ∩ φ t '' V).Nonempty := by
  simp only [isCoverTopologicallyTransitiveFlow_iff, iUnion_inter, nonempty_iUnion]

/-- Strict positive-threshold characterization of `Dynamics.IsCoverTopologicallyMixingFlow`. -/
theorem isCoverTopologicallyMixingFlow_iff_exists_pos_lt {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X} :
    IsCoverTopologicallyMixingFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t → ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty := by
  constructor
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1),
      fun t ht ↦ hT t ((le_max_left T 1).trans ht.le)⟩
  · intro h U V hU hUne hV hVne
    obtain ⟨T, _, hT⟩ := h U V hU hUne hV hVne
    exact ⟨T + 1, fun t ht ↦ hT t (by linarith)⟩

/-- Orbit-union characterization of `Dynamics.IsCoverTopologicallyMixingFlow`. -/
theorem isCoverTopologicallyMixingFlow_iff_iUnion {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X} :
    IsCoverTopologicallyMixingFlow Γ φ ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ((⋃ γ : Γ, (γ • ·) '' U) ∩ φ t '' V).Nonempty := by
  simp only [isCoverTopologicallyMixingFlow_iff, iUnion_inter, nonempty_iUnion]

/-- Positive time-rescaling preserves cover topological transitivity. -/
theorem isCoverTopologicallyTransitiveFlow_rescale_iff {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X}
    {c : ℝ} (hc : 0 < c) :
    IsCoverTopologicallyTransitiveFlow Γ (φ.rescale c) ↔
      IsCoverTopologicallyTransitiveFlow Γ φ := by
  constructor
  · intro hφ U V hU hUne hV hVne T
    obtain ⟨t, ht, hne⟩ := hφ U V hU hUne hV hVne (T / c)
    exact ⟨c * t, (div_lt_iff₀' hc).mp ht, hne⟩
  · intro hφ U V hU hUne hV hVne T
    obtain ⟨s, hs, hne⟩ := hφ U V hU hUne hV hVne (c * T)
    exact ⟨s / c, (lt_div_iff₀' hc).mpr hs, by rwa [rescale_div_eq hc.ne' s]⟩

/-- Positive time-rescaling preserves cover topological mixing. -/
theorem isCoverTopologicallyMixingFlow_rescale_iff {Γ : Type*} [SMul Γ X] {φ : Flow ℝ X}
    {c : ℝ} (hc : 0 < c) :
    IsCoverTopologicallyMixingFlow Γ (φ.rescale c) ↔ IsCoverTopologicallyMixingFlow Γ φ := by
  constructor
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    refine ⟨c * T, fun s hs ↦ ?_⟩
    simpa only [rescale_div_eq hc.ne' s] using hT (s / c) ((le_div_iff₀' hc).mpr hs)
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ U V hU hUne hV hVne
    exact ⟨T / c, fun t ht ↦ hT (c * t) ((div_le_iff₀' hc).mp ht)⟩

private lemma quotient_inter_nonempty_iff {Y Γ : Type*} [TopologicalSpace Y] [SMul Γ X]
    {φ : Flow ℝ X} {ψ : Flow ℝ Y} {π : X → Y}
    (hπ_equiv : ∀ t x, π (φ t x) = ψ t (π x))
    (hπ_fibers : ∀ x₁ x₂, π x₁ = π x₂ ↔ ∃ γ : Γ, γ • x₁ = x₂)
    (t : ℝ) (U V : Set X) :
    (π '' U ∩ ψ t '' (π '' V)).Nonempty ↔ ∃ γ : Γ, ((γ • ·) '' U ∩ φ t '' V).Nonempty := by
  constructor
  · rintro ⟨y, ⟨u, huU, rfl⟩, z, ⟨v, hvV, rfl⟩, hzv⟩
    obtain ⟨γ, hγ⟩ := (hπ_fibers u (φ t v)).mp (by rw [hπ_equiv, hzv])
    exact ⟨γ, φ t v, ⟨u, huU, hγ⟩, v, hvV, rfl⟩
  · rintro ⟨γ, _, ⟨u, huU, rfl⟩, v, hvV, hv_eq⟩
    have hEq : π u = π (φ t v) := (hπ_fibers u (φ t v)).mpr ⟨γ, hv_eq.symm⟩
    exact ⟨π u, ⟨u, huU, rfl⟩, π v, ⟨v, hvV, rfl⟩, by rw [← hπ_equiv, ← hEq]⟩

/-- Quotient equivalence for topological transitivity: if `π : X → Y` is a continuous, open,
surjective equivariant map whose fibers are `Γ`-orbits, then `ψ` is topologically transitive on `Y`
if and only if `φ` is cover topologically transitive modulo `Γ` on `X`. -/
theorem isTopologicallyTransitiveFlow_iff_isCoverTopologicallyTransitiveFlow
    {Y Γ : Type*} [TopologicalSpace Y] [SMul Γ X] {φ : Flow ℝ X} {ψ : Flow ℝ Y} {π : X → Y}
    (hπ_cont : Continuous π) (hπ_open : IsOpenMap π) (hπ_surj : Function.Surjective π)
    (hπ_equiv : ∀ t x, π (φ t x) = ψ t (π x))
    (hπ_fibers : ∀ x₁ x₂, π x₁ = π x₂ ↔ ∃ γ : Γ, γ • x₁ = x₂) :
    IsTopologicallyTransitiveFlow ψ ↔ IsCoverTopologicallyTransitiveFlow Γ φ := by
  constructor
  · intro hψ U V hU hUne hV hVne T
    obtain ⟨t, ht, hne⟩ := hψ (π '' U) (π '' V) (hπ_open U hU) (hUne.image π)
      (hπ_open V hV) (hVne.image π) T
    exact ⟨t, ht, (quotient_inter_nonempty_iff hπ_equiv hπ_fibers t U V).mp hne⟩
  · intro hφ U V hU hUne hV hVne T
    obtain ⟨t, ht, hne⟩ := hφ (π ⁻¹' U) (π ⁻¹' V) (hU.preimage hπ_cont) (hUne.preimage hπ_surj)
      (hV.preimage hπ_cont) (hVne.preimage hπ_surj) T
    have hne' := (quotient_inter_nonempty_iff hπ_equiv hπ_fibers t (π ⁻¹' U) (π ⁻¹' V)).mpr hne
    rw [image_preimage_eq U hπ_surj, image_preimage_eq V hπ_surj] at hne'
    exact ⟨t, ht, hne'⟩

/-- Quotient equivalence for topological mixing: if `π : X → Y` is a continuous, open, surjective
equivariant map whose fibers are `Γ`-orbits, then `ψ` is topologically mixing on `Y` if and only if
`φ` is cover topologically mixing modulo `Γ` on `X`. -/
theorem isTopologicallyMixingFlow_iff_isCoverTopologicallyMixingFlow
    {Y Γ : Type*} [TopologicalSpace Y] [SMul Γ X] {φ : Flow ℝ X} {ψ : Flow ℝ Y} {π : X → Y}
    (hπ_cont : Continuous π) (hπ_open : IsOpenMap π) (hπ_surj : Function.Surjective π)
    (hπ_equiv : ∀ t x, π (φ t x) = ψ t (π x))
    (hπ_fibers : ∀ x₁ x₂, π x₁ = π x₂ ↔ ∃ γ : Γ, γ • x₁ = x₂) :
    IsTopologicallyMixingFlow ψ ↔ IsCoverTopologicallyMixingFlow Γ φ := by
  constructor
  · intro hψ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hψ (π '' U) (π '' V) (hπ_open U hU) (hUne.image π)
      (hπ_open V hV) (hVne.image π)
    exact ⟨T, fun t ht ↦ (quotient_inter_nonempty_iff hπ_equiv hπ_fibers t U V).mp (hT t ht)⟩
  · intro hφ U V hU hUne hV hVne
    obtain ⟨T, hT⟩ := hφ (π ⁻¹' U) (π ⁻¹' V) (hU.preimage hπ_cont) (hUne.preimage hπ_surj)
      (hV.preimage hπ_cont) (hVne.preimage hπ_surj)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hne' :=
      (quotient_inter_nonempty_iff hπ_equiv hπ_fibers t (π ⁻¹' U) (π ⁻¹' V)).mpr (hT t ht)
    rwa [image_preimage_eq U hπ_surj, image_preimage_eq V hπ_surj] at hne'

omit [TopologicalSpace X] in
private lemma orbitRel_quotient_fibers {Γ : Type*} [Group Γ] [MulAction Γ X] (x₁ x₂ : X) :
    Quotient.mk (MulAction.orbitRel Γ X) x₁ = Quotient.mk (MulAction.orbitRel Γ X) x₂ ↔
      ∃ γ : Γ, γ • x₁ = x₂ := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, hγ ▸ inv_smul_smul γ x₂⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, hγ ▸ inv_smul_smul γ x₁⟩⟩

/-- Specialization of the quotient equivalence for topological transitivity to the orbit quotient
`MulAction.orbitRel.Quotient Γ X`. -/
theorem isTopologicallyTransitiveFlow_quotient_iff {Γ : Type*} [Group Γ] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {φ : Flow ℝ X}
    (hcomm : ∀ (γ : Γ) (t : ℝ) (x : X), φ t (γ • x) = γ • φ t x) :
    IsTopologicallyTransitiveFlow (φ.quotient Γ hcomm) ↔
      IsCoverTopologicallyTransitiveFlow Γ φ :=
  isTopologicallyTransitiveFlow_iff_isCoverTopologicallyTransitiveFlow
    continuous_quot_mk isOpenMap_quotient_mk'_mul Quot.mk_surjective
    (fun _ _ ↦ rfl) (orbitRel_quotient_fibers (X := X))

/-- Specialization of the quotient equivalence for topological mixing to the orbit quotient
`MulAction.orbitRel.Quotient Γ X`. -/
theorem isTopologicallyMixingFlow_quotient_iff {Γ : Type*} [Group Γ] [MulAction Γ X]
    [ContinuousConstSMul Γ X] {φ : Flow ℝ X}
    (hcomm : ∀ (γ : Γ) (t : ℝ) (x : X), φ t (γ • x) = γ • φ t x) :
    IsTopologicallyMixingFlow (φ.quotient Γ hcomm) ↔ IsCoverTopologicallyMixingFlow Γ φ :=
  isTopologicallyMixingFlow_iff_isCoverTopologicallyMixingFlow
    continuous_quot_mk isOpenMap_quotient_mk'_mul Quot.mk_surjective
    (fun _ _ ↦ rfl) (orbitRel_quotient_fibers (X := X))

end CoverLifting

/-! ### Concrete positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- The unit-speed additive translation flow `(t, x) ↦ t + x` on `ℝ`. -/
@[expose]
def realTranslationFlow : Flow ℝ ℝ where
  toFun t x := t + x
  cont' := continuous_fst.add continuous_snd
  map_add' t₁ t₂ x := add_assoc t₁ t₂ x
  map_zero' x := zero_add x

lemma realTranslationFlow_def : (realTranslationFlow : ℝ → ℝ → ℝ) = fun t x ↦ t + x := rfl

@[simp, grind =]
lemma realTranslationFlow_apply (t x : ℝ) : realTranslationFlow t x = t + x := rfl

/-- The unit-speed rotation flow `(t, x) ↦ (t : AddCircle (1 : ℝ)) + x` on `AddCircle (1 : ℝ)`. -/
@[expose]
noncomputable def addCircleFlow : Flow ℝ (AddCircle (1 : ℝ)) where
  toFun t x := (t : AddCircle (1 : ℝ)) + x
  cont' := ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add continuous_snd
  map_add' t₁ t₂ x := by
    change ((t₁ + t₂ : ℝ) : AddCircle (1 : ℝ)) + x =
      (t₁ : AddCircle (1 : ℝ)) + ((t₂ : AddCircle (1 : ℝ)) + x)
    rw [AddCircle.coe_add, add_assoc]
  map_zero' x := by
    change ((0 : ℝ) : AddCircle (1 : ℝ)) + x = x
    rw [AddCircle.coe_zero, zero_add]

lemma addCircleFlow_def :
    (addCircleFlow : ℝ → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
      fun (t : ℝ) (x : AddCircle (1 : ℝ)) ↦ (t : AddCircle (1 : ℝ)) + x := rfl

@[simp, grind =]
lemma addCircleFlow_apply (t : ℝ) (x : AddCircle (1 : ℝ)) :
    addCircleFlow t x = (t : AddCircle (1 : ℝ)) + x := rfl

/-- Negative witness: the identity flow on `ℝ` is not topologically transitive. -/
theorem not_isTopologicallyTransitiveFlow_id_real :
    ¬ IsTopologicallyTransitiveFlow (Flow.id ℝ ℝ) := by
  intro h
  obtain ⟨_, _, z, hzU, w, hwV, hzw⟩ := h (Ioo (0 : ℝ) 1) (Ioo (2 : ℝ) 3) isOpen_Ioo
    ⟨1 / 2, by norm_num⟩ isOpen_Ioo ⟨5 / 2, by norm_num⟩ 0
  have hEq : w = z := hzw
  linarith [hzU.2, hwV.1]

/-- Negative witness: no point has a dense two-sided orbit under the identity flow on `ℝ`. -/
theorem not_hasDenseOrbit_id_real (x : ℝ) : ¬ HasDenseOrbit (Flow.id ℝ ℝ) x := by
  intro hx
  obtain ⟨_, hne, _, rfl⟩ :=
    hx.inter_open_nonempty {y : ℝ | y ≠ x} isOpen_ne ⟨x + 1, fun h ↦ by linarith⟩
  exact hne rfl

/-- Negative witness: no point has a dense forward orbit under the identity flow on `ℝ`. -/
theorem not_hasDenseForwardOrbit_id_real (x : ℝ) : ¬ HasDenseForwardOrbit (Flow.id ℝ ℝ) x :=
  fun hx ↦ not_hasDenseOrbit_id_real x hx.hasDenseOrbit

/-- Positive witness for `Dynamics.HasDenseOrbit`: every point has a dense (in fact full)
two-sided orbit under `realTranslationFlow` on `ℝ`. -/
theorem hasDenseOrbit_realTranslationFlow (x : ℝ) : HasDenseOrbit realTranslationFlow x := by
  rw [hasDenseOrbit_iff]
  have hrange : (Set.range fun t : ℝ ↦ realTranslationFlow t x) = Set.univ := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y - x, sub_add_cancel y x⟩⟩
  rw [hrange]
  exact dense_univ

/-- Negative witness separating dense two-sided orbits from topological transitivity:
`realTranslationFlow` on `ℝ` is not topologically transitive. -/
theorem not_isTopologicallyTransitiveFlow_add_real :
    ¬ IsTopologicallyTransitiveFlow realTranslationFlow := by
  intro h
  obtain ⟨t, ht, y, hyU, v, hvV, htv⟩ :=
    h (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1 / 2, by norm_num⟩
      isOpen_Ioo ⟨1 / 2, by norm_num⟩ 2
  rw [realTranslationFlow_apply] at htv
  linarith [hyU.2, hvV.1]

/-- Positive witness for `Dynamics.HasDenseForwardOrbit`: every point has a dense (in fact full)
forward orbit under `addCircleFlow` on `AddCircle (1 : ℝ)`. -/
theorem hasDenseForwardOrbit_addCircleFlow (x : AddCircle (1 : ℝ)) :
    HasDenseForwardOrbit addCircleFlow x := by
  rw [hasDenseForwardOrbit_iff]
  have hrange : (Set.range fun t : Set.Ici (0 : ℝ) ↦ addCircleFlow t.val x) = Set.univ := by
    ext y
    simp only [mem_range, addCircleFlow_apply, mem_univ, iff_true]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y - x)
    refine ⟨⟨Int.fract r, Int.fract_nonneg r⟩, ?_⟩
    have hcoe : ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
      rw [Int.fract, AddCircle.coe_sub, ← mul_one (⌊r⌋ : ℝ), ← zsmul_eq_mul,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    rw [hcoe]
    change (QuotientAddGroup.mk r : AddCircle (1 : ℝ)) + x = y
    rw [hr, sub_add_cancel]
  rw [hrange]
  exact dense_univ

/-- Positive witness for `Dynamics.IsTopologicallyTransitiveFlow`: the rotation flow on
`AddCircle (1 : ℝ)` is topologically transitive. -/
theorem isTopologicallyTransitiveFlow_addCircle :
    IsTopologicallyTransitiveFlow addCircleFlow :=
  (hasDenseForwardOrbit_addCircleFlow 0).isTopologicallyTransitiveFlow

/-- No uniformly periodic real flow on a nontrivial Hausdorff space is topologically mixing. -/
theorem not_isTopologicallyMixingFlow_of_periodic {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nontrivial X] {φ : Flow ℝ X} {p : ℝ} (hp : 0 < p) (hper : ∀ x : X, φ p x = x) :
    ¬ IsTopologicallyMixingFlow φ := by
  intro hmix
  have hnat : ∀ (n : ℕ) (x : X), φ ((n : ℝ) * p) x = x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Nat.cast_succ, add_mul, one_mul, φ.map_add, hper, ih]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨T, hT⟩ := hmix U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (T / p)
  obtain ⟨z, hzU, w, hwV, hzw⟩ := hT ((n : ℝ) * p) ((div_lt_iff₀ hp).mp hn).le
  rw [hnat n w] at hzw
  subst hzw
  exact hUV.le_bot ⟨hzU, hwV⟩

/-- Negative witness separating topological transitivity from topological mixing: the rotation
flow on `AddCircle (1 : ℝ)` is not topologically mixing. -/
theorem not_isTopologicallyMixingFlow_addCircle :
    ¬ IsTopologicallyMixingFlow addCircleFlow := by
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := by
    refine ⟨0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
    have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by simpa using h
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)] at h0
    · norm_num at h0
    · norm_num
    · norm_num
  exact not_isTopologicallyMixingFlow_of_periodic (p := 1) zero_lt_one fun x ↦ by
    simp [addCircleFlow_apply, AddCircle.coe_period]

private lemma exists_mem_ne_zero_of_isOpen {S : Set ℝ} (hS : IsOpen S) (hSne : S.Nonempty) :
    ∃ x ∈ S, x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hSne
  by_cases h0 : x₀ = 0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x₀ hx₀
    refine ⟨x₀ + ε / 2, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · exact ⟨x₀, hx₀, h0⟩

/-- Positive witness for `Dynamics.IsCoverTopologicallyMixingFlow`: under the multiplicative action
of `ℝˣ` on `ℝ`, the identity flow `Flow.id ℝ ℝ` is cover topologically mixing. -/
theorem isCoverTopologicallyMixingFlow_id_real_realUnits :
    IsCoverTopologicallyMixingFlow ℝˣ (Flow.id ℝ ℝ) := by
  intro U V hU hUne hV hVne
  refine ⟨0, fun _ _ ↦ ?_⟩
  obtain ⟨u, huU, hu0⟩ := exists_mem_ne_zero_of_isOpen hU hUne
  obtain ⟨v, hvV, hv0⟩ := exists_mem_ne_zero_of_isOpen hV hVne
  refine ⟨Units.mk0 (v / u) (div_ne_zero hv0 hu0), v, ⟨u, huU, ?_⟩, v, hvV, rfl⟩
  change (v / u) * u = v
  exact div_mul_cancel₀ v hu0

/-- Positive witness for `Dynamics.IsCoverTopologicallyTransitiveFlow` on `ℝ`. -/
theorem isCoverTopologicallyTransitiveFlow_id_real_realUnits :
    IsCoverTopologicallyTransitiveFlow ℝˣ (Flow.id ℝ ℝ) :=
  isCoverTopologicallyMixingFlow_id_real_realUnits.isCoverTopologicallyTransitiveFlow

/-- Negative witness for `Dynamics.IsCoverTopologicallyTransitiveFlow` on `ℝ` under the trivial
subgroup `(⊥ : Subgroup ℝˣ)`. -/
theorem not_isCoverTopologicallyTransitiveFlow_id_real_bot :
    ¬ IsCoverTopologicallyTransitiveFlow (⊥ : Subgroup ℝˣ) (Flow.id ℝ ℝ) := by
  intro h
  apply not_isTopologicallyTransitiveFlow_id_real
  intro U V hU hUne hV hVne T
  obtain ⟨t, ht, ⟨γ, hγ⟩, z, ⟨u, huU, hzu⟩, v, hvV, hzv⟩ := h U V hU hUne hV hVne T
  have hu_eq : u = z := by
    have h1 : γ = 1 := Subgroup.mem_bot.mp hγ
    simpa [h1] using hzu
  exact ⟨t, ht, z, hu_eq ▸ huU, v, hvV, hzv⟩

/-- Negative witness for `Dynamics.IsCoverTopologicallyMixingFlow` on `ℝ` under the trivial
subgroup `(⊥ : Subgroup ℝˣ)`. -/
theorem not_isCoverTopologicallyMixingFlow_id_real_bot :
    ¬ IsCoverTopologicallyMixingFlow (⊥ : Subgroup ℝˣ) (Flow.id ℝ ℝ) :=
  fun h ↦ not_isCoverTopologicallyTransitiveFlow_id_real_bot h.isCoverTopologicallyTransitiveFlow

/-- The orbit quotient `MulAction.orbitRel.Quotient ℝˣ ℝ` is nontrivial. -/
theorem nontrivial_quotient_realUnits_real :
    Nontrivial (MulAction.orbitRel.Quotient ℝˣ ℝ) := by
  refine ⟨Quotient.mk (MulAction.orbitRel ℝˣ ℝ) 0, Quotient.mk (MulAction.orbitRel ℝˣ ℝ) 1,
    fun h ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := (orbitRel_quotient_fibers (X := ℝ) 0 1).mp h
  have h0 : γ • (0 : ℝ) = 0 := smul_zero γ
  rw [h0] at hγ
  exact zero_ne_one hγ

/-- Positive `[Nontrivial]` witness for `Dynamics.IsTopologicallyMixingFlow`: the quotient flow of
`Flow.id ℝ ℝ` on the nontrivial orbit space `MulAction.orbitRel.Quotient ℝˣ ℝ` is topologically
mixing. -/
theorem isTopologicallyMixingFlow_quotient_id_real_realUnits :
    IsTopologicallyMixingFlow ((Flow.id ℝ ℝ).quotient ℝˣ fun _ _ _ ↦ rfl) :=
  (isTopologicallyMixingFlow_quotient_iff (X := ℝ) (Γ := ℝˣ) (φ := Flow.id ℝ ℝ)
    fun _ _ _ ↦ rfl).mpr isCoverTopologicallyMixingFlow_id_real_realUnits

end Witnesses

end Dynamics
