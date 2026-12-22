module

public import PaperLib.Analysis.Normed.AsymptoticConvexity.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Point of Continuity Property, Weak Fragmentability, and Asymptotic Uniform Convexity

This module develops weak fragmentability (`IsWeaklyFragmentable`), the Point of Continuity
Property (`HasPointOfContinuityProperty`, `PCP`), the Baire--Banach--Alaoglu characterization of
`PCP` via weak fragmentability of nonempty bounded closed subsets on real Banach spaces, renorming
invariance of `PCP` under continuous linear equivalences on real seminormed spaces, the small
relatively weakly open subsets characterization of asymptotic uniform convexity (`AUC`) on the
closed unit ball, the implication `AUC → PCP` on real Banach spaces together with non-isomorphism
obstructions, and concrete positive and negative witnesses on `ℓ²(ℕ; ℝ)`, `∅`, and `C₀(ℕ, ℝ)`
under standard Lean axioms. All public declarations live in
`namespace PaperLib.NormedSpace.AsymptoticConvexity`.

## Main definitions

* `IsWeaklyFragmentable`: predicate asserting that a subset $C \subseteq E$ admits nonempty
  norm-bounded relatively weakly open subsets of arbitrarily small norm diameter.
* `weakToNormSubtype`: the canonical identity map $(C, \mathrm{weak}) \to (C, \mathrm{norm})$ on a
  subset $C \subseteq E$.
* `HasPointOfContinuityProperty`: typeclass asserting that every nonempty bounded closed subset of
  $E$ admits a point of continuity for `weakToNormSubtype`.

## Main results

* `IsWeaklyFragmentable.mono`, `isWeaklyFragmentable_of_closure`: dense-subset monotonicity and
  inheritance of weak fragmentability from the norm closure.
* `coe_weakToNormSubtype`, `continuousAt_weakToNormSubtype_iff`: basic API and continuity
  characterization for `weakToNormSubtype`.
* `hasPointOfContinuityProperty_iff_forall_isWeaklyFragmentable`: a real Banach space has `PCP` if
  and only if every nonempty bounded closed subset is weakly fragmentable.
* `HasPointOfContinuityProperty.of_continuousLinearEquiv`, `hasPointOfContinuityProperty_congr`:
  preservation and invariance of `PCP` under continuous linear equivalences between real seminormed
  spaces.
* `isAsymptoticallyUniformlyConvex_iff_small_weaklyOpen_closedBall`: a real normed space is `AUC`
  if and only if points of the closed unit ball sufficiently close to the unit sphere admit
  relatively weakly open neighborhoods in the closed unit ball of arbitrarily small diameter.
* `IsAsymptoticallyUniformlyConvex.toHasPointOfContinuityProperty`,
  `not_isAsymptoticallyUniformlyConvex_of_not_hasPointOfContinuityProperty`,
  `not_continuousLinearEquiv_of_not_hasPointOfContinuityProperty_of_isAsymptoticallyUniformlyConvex`
  : every `AUC` real Banach space has `PCP`, and no real normed space failing `PCP` is continuously
  linearly isomorphic to an `AUC` real Banach space.
* `hasPointOfContinuityProperty_lp_two_nat`, `not_isWeaklyFragmentable_empty`,
  `not_isWeaklyFragmentable_univ`, `not_isWeaklyFragmentable_closedBall_c0`,
  `not_hasPointOfContinuityProperty_c0`: concrete `PCP` witness on `ℓ²(ℕ; ℝ)` and negative
  witnesses on `∅`, `Set.univ` (in infinite dimensions), and `C₀(ℕ, ℝ)`.

## References

* G. Edgar and R. Wheeler, *Topological properties of Banach spaces*, Pacific J. Math. **115**
  (1984), 317–350, `doi:10.2140/pjm.1984.115.317`.
* E. Odell and Th. Schlumprecht, *Asymptotic properties of Banach spaces under renormings*,
  J. Amer. Math. Soc. **11** (1998), no. 1, 175–188, `doi:10.1090/s0894-0347-98-00251-3`.
* W. B. Johnson, J. Lindenstrauss, D. Preiss, and G. Schechtman, *Almost Fréchet differentiability
  of Lipschitz mappings between infinite-dimensional Banach spaces*, Proc. London Math. Soc. (3)
  **84** (2002), no. 3, 711–746, `doi:10.1112/s0024611502013400`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Springer, 2016,
  `doi:10.1007/978-3-319-48520-1`.
* Florent P. Baudier, *The Kadets--Werner modification of Bourgain--Rosenthal space is
  asymptotically midpoint uniformly convex*, arXiv:2609.21283 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Bornology Filter Metric NormedSpace Set Submodule Topology
open scoped ZeroAtInfty

namespace PaperLib.NormedSpace.AsymptoticConvexity

/-! ### 1. Weak fragmentability -/

section WeakFragmentability

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `C : Set E` is *weakly fragmentable* if for every `ε > 0` there exists a weakly open
set `U : Set (WeakSpace ℝ E)` such that `(toWeakSpace ℝ E ⁻¹' U ∩ C).Nonempty`,
`Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ C)`, and
`Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ C) ≤ ε`. -/
@[expose] def IsWeaklyFragmentable (C : Set E) : Prop :=
  ∀ ε > 0, ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ (toWeakSpace ℝ E ⁻¹' U ∩ C).Nonempty ∧
    Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ C) ∧
    Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ C) ≤ ε

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.IsWeaklyFragmentable`. -/
theorem isWeaklyFragmentable_def (C : Set E) :
    IsWeaklyFragmentable E C =
      (∀ ε > 0, ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ (toWeakSpace ℝ E ⁻¹' U ∩ C).Nonempty ∧
        Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ C) ∧
        Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ C) ≤ ε) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.AsymptoticConvexity.IsWeaklyFragmentable`. -/
@[grind =]
theorem isWeaklyFragmentable_iff (C : Set E) :
    IsWeaklyFragmentable E C ↔
      ∀ ε > 0, ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ (toWeakSpace ℝ E ⁻¹' U ∩ C).Nonempty ∧
        Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ C) ∧
        Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ C) ≤ ε :=
  Iff.rfl

end WeakFragmentability

section WeakFragmentabilityAPI

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weak fragmentability passes from a set `C` to any subset `A ⊆ C` that is dense in `C`
(`C ⊆ closure A`). -/
theorem IsWeaklyFragmentable.mono {A C : Set E} (hC : IsWeaklyFragmentable E C)
    (hAC : A ⊆ C) (hCA : C ⊆ closure A) : IsWeaklyFragmentable E A := by
  intro ε hε
  obtain ⟨U, hU, hne, hbdd, hdiam⟩ := hC ε hε
  let V : Set E := toWeakSpace ℝ E ⁻¹' U
  have hV : IsOpen V := hU.preimage (toWeakSpaceCLM ℝ E).continuous
  refine ⟨U, hU, ?_, hbdd.subset (Set.inter_subset_inter_right V hAC),
    (Metric.diam_mono (Set.inter_subset_inter_right V hAC) hbdd).trans hdiam⟩
  obtain ⟨x, hxV, hxC⟩ := hne
  exact mem_closure_iff.1 (hCA hxC) V hV hxV

/-- Every subset `A` of `E` is weakly fragmentable whenever its norm closure `closure A` is weakly
fragmentable. -/
theorem isWeaklyFragmentable_of_closure {A : Set E}
    (hcl : IsWeaklyFragmentable E (closure A)) : IsWeaklyFragmentable E A :=
  hcl.mono subset_closure Subset.rfl

end WeakFragmentabilityAPI

/-! ### 2. Point of Continuity Property and renorming invariance -/

section PointOfContinuityProperty

/-- The canonical identity map `(C, weak) → (C, norm)` on a subset `C : Set E`. -/
@[expose] noncomputable def weakToNormSubtype {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (C : Set E) (w : toWeakSpace ℝ E '' C) : C :=
  ⟨(toWeakSpace ℝ E).symm w.val, by
    rcases w with ⟨_, ⟨x, hx, rfl⟩⟩
    rw [LinearEquiv.symm_apply_apply]
    exact hx⟩

/-- Underlying element in `E` of
`PaperLib.NormedSpace.AsymptoticConvexity.weakToNormSubtype C w`. -/
@[simp]
theorem coe_weakToNormSubtype {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (w : toWeakSpace ℝ E '' C) :
    ((weakToNormSubtype C w : C) : E) = (toWeakSpace ℝ E).symm w.val :=
  rfl

/-- Characterization of continuity of
`PaperLib.NormedSpace.AsymptoticConvexity.weakToNormSubtype C` at a point
`w : toWeakSpace ℝ E '' C`. -/
theorem continuousAt_weakToNormSubtype_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (w : toWeakSpace ℝ E '' C) :
    ContinuousAt (weakToNormSubtype C) w ↔
      ∀ ε > 0, ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ w.val ∈ U ∧
        ∀ y ∈ toWeakSpace ℝ E ⁻¹' U ∩ C, ‖y - (toWeakSpace ℝ E).symm w.val‖ < ε := by
  rw [ContinuousAt, (nhds_basis_opens w).tendsto_iff Metric.nhds_basis_ball]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨V, ⟨hwV, hV⟩, hball⟩ := h ε hε
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
    refine ⟨U, hU, hwV, fun y ⟨hyU, hyC⟩ ↦ ?_⟩
    have hz := hball (⟨toWeakSpace ℝ E y, ⟨y, hyC, rfl⟩⟩ : toWeakSpace ℝ E '' C) hyU
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hz
  · obtain ⟨U, hU, hwU, hball⟩ := h ε hε
    refine ⟨Subtype.val ⁻¹' U, ⟨hwU, hU.preimage continuous_subtypeVal⟩, fun z hzU ↦ ?_⟩
    rcases z.property with ⟨y, hyC, hyz⟩
    have hyU : y ∈ toWeakSpace ℝ E ⁻¹' U := by simpa [Set.mem_preimage, hyz] using hzU
    have hlt := hball y ⟨hyU, hyC⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_weakToNormSubtype,
      coe_weakToNormSubtype, ← hyz, LinearEquiv.symm_apply_apply]
    exact hlt

/-- A real seminormed space `E` has the *Point of Continuity Property* (`PCP`) if for every
nonempty bounded closed subset `C : Set E`, the identity map `weakToNormSubtype C` from the weak
topology to the norm topology has at least one point of continuity. -/
class HasPointOfContinuityProperty (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : Prop where
  /-- Every nonempty bounded closed subset of `E` admits a point of continuity for
  `weakToNormSubtype`. -/
  exists_continuousAt :
    ∀ C : Set E, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      ∃ w : toWeakSpace ℝ E '' C, ContinuousAt (weakToNormSubtype C) w

/-- Definitional formula for
`PaperLib.NormedSpace.AsymptoticConvexity.HasPointOfContinuityProperty`. -/
theorem hasPointOfContinuityProperty_def (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasPointOfContinuityProperty E =
      (∀ C : Set E, C.Nonempty → Bornology.IsBounded C → IsClosed C →
        ∃ w : toWeakSpace ℝ E '' C, ContinuousAt (weakToNormSubtype C) w) :=
  propext ⟨fun h ↦ h.exists_continuousAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of
`PaperLib.NormedSpace.AsymptoticConvexity.HasPointOfContinuityProperty`. -/
@[grind =]
theorem hasPointOfContinuityProperty_iff (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasPointOfContinuityProperty E ↔
      ∀ C : Set E, C.Nonempty → Bornology.IsBounded C → IsClosed C →
        ∃ w : toWeakSpace ℝ E '' C, ContinuousAt (weakToNormSubtype C) w :=
  ⟨fun h ↦ h.exists_continuousAt, fun h ↦ ⟨h⟩⟩

end PointOfContinuityProperty

section BaireCharacterization

private lemma isWeaklyFragmentable_of_hasPointOfContinuityProperty
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hPCP : HasPointOfContinuityProperty E) {C : Set E}
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCcl : IsClosed C) :
    IsWeaklyFragmentable E C := by
  obtain ⟨w, hw⟩ := hPCP.exists_continuousAt C hCne hCbdd hCcl
  let x : E := (weakToNormSubtype C w : E)
  have hxC : x ∈ C := (weakToNormSubtype C w).property
  have hwx : toWeakSpace ℝ E x = w.val := (toWeakSpace ℝ E).apply_symm_apply w.val
  intro ε hε
  obtain ⟨U, hU, hwU, hball⟩ :=
    (continuousAt_weakToNormSubtype_iff w).1 hw (ε / 2) (half_pos hε)
  have hsub : toWeakSpace ℝ E ⁻¹' U ∩ C ⊆ Metric.closedBall x (ε / 2) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hball y hy).le
  refine ⟨U, hU, ⟨x, ?_, hxC⟩, Metric.isBounded_closedBall.subset hsub,
    (Metric.diam_le_of_subset_closedBall (half_pos hε).le hsub).trans_eq (by ring)⟩
  change toWeakSpace ℝ E x ∈ U
  rw [hwx]
  exact hwU

private lemma isCompact_closure_bidual_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hCbdd : Bornology.IsBounded C) :
    IsCompact (closure (inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' C))) := by
  obtain ⟨r, hr⟩ := hCbdd.subset_closedBall 0
  have hsub : inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' C) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) r := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [Set.mem_preimage, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))]
    exact (double_dual_bound ℝ E x).trans (mem_closedBall_zero_iff.1 (hr hx))
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) r).of_isClosed_subset
    isClosed_closure (closure_minimal hsub (WeakDual.isClosed_closedBall _ _))

/-- **Baire--Banach--Alaoglu characterization of PCP**: a real Banach space `E` has the Point of
Continuity Property if and only if every nonempty bounded closed subset of `E` is weakly
fragmentable. -/
theorem hasPointOfContinuityProperty_iff_forall_isWeaklyFragmentable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    HasPointOfContinuityProperty E ↔
      ∀ C : Set E, C.Nonempty → Bornology.IsBounded C → IsClosed C →
        IsWeaklyFragmentable E C := by
  refine ⟨fun hPCP C hCne hCbdd hCcl ↦
    isWeaklyFragmentable_of_hasPointOfContinuityProperty hPCP hCne hCbdd hCcl, fun hfrag ↦ ⟨?_⟩⟩
  intro C hCne hCbdd hCcl
  have hAfrag : ∀ A : Set E, A.Nonempty → Bornology.IsBounded A → IsWeaklyFragmentable E A :=
    fun A hAne hAbdd ↦ isWeaklyFragmentable_of_closure
      (hfrag (closure A) hAne.closure hAbdd.closure isClosed_closure)
  let J : WeakSpace ℝ E →L[ℝ] WeakDual ℝ (StrongDual ℝ E) := inclusionInDoubleDualWeak ℝ E
  let j : E → WeakDual ℝ (StrongDual ℝ E) := fun x ↦ J (toWeakSpace ℝ E x)
  have hj_img : j '' C = J '' (toWeakSpace ℝ E '' C) := (Set.image_image J _ C).symm
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) := closure (j '' C)
  have hK_compact : IsCompact K := by
    dsimp only [K]
    rw [hj_img]
    exact isCompact_closure_bidual_image hCbdd
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have : RegularSpace K := inferInstance
  obtain ⟨x₀, hx₀C⟩ := hCne
  have hK_ne : Nonempty K := ⟨⟨j x₀, subset_closure ⟨x₀, hx₀C, rfl⟩⟩⟩
  let U : ℕ → Set K := fun n ↦
    {φ : K | ∃ V : Set (WeakDual ℝ (StrongDual ℝ E)),
      IsOpen V ∧ φ.val ∈ V ∧ Metric.diam (C ∩ j ⁻¹' V) ≤ 1 / ((n : ℝ) + 1)}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_iff_mem_nhds.2 fun φ ⟨V, hV, hφV, hdiam⟩ ↦
    mem_nhds_iff.2 ⟨(Subtype.val : K → _) ⁻¹' V, fun _ hψV ↦ ⟨V, hV, hψV, hdiam⟩,
      hV.preimage continuous_subtypeVal, hφV⟩
  have hU_dense : ∀ n, Dense (U n) := fun n ↦ dense_iff_inter_open.2 fun W hW ⟨φ₀, hφ₀W⟩ ↦ by
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨_, hy₀O, ⟨y₀, hy₀C, rfl⟩⟩ := mem_closure_iff.1 φ₀.property O hO hφ₀W
    let C₀ : Set E := C ∩ j ⁻¹' O
    have hC₀_ne : C₀.Nonempty := ⟨y₀, hy₀C, hy₀O⟩
    have hC₀_bdd : Bornology.IsBounded C₀ := hCbdd.subset Set.inter_subset_left
    obtain ⟨U₀, hU₀, hne₀, _, hdiam₀⟩ :=
      hAfrag C₀ hC₀_ne hC₀_bdd (1 / ((n : ℝ) + 1)) (by positivity)
    have hU₀' : IsOpen[TopologicalSpace.induced J inferInstance] U₀ := by
      rwa [(isEmbedding_inclusionInDoubleDualWeak ℝ E).isInducing.eq_induced] at hU₀
    obtain ⟨V₀, hV₀, rfl⟩ := isOpen_induced_iff.1 hU₀'
    obtain ⟨y₁, hy₁U₀, hy₁C, hy₁O⟩ := hne₀
    let V : Set (WeakDual ℝ (StrongDual ℝ E)) := O ∩ V₀
    have hC_eq : C ∩ j ⁻¹' V = toWeakSpace ℝ E ⁻¹' (J ⁻¹' V₀) ∩ C₀ := by
      ext z
      simp only [V, C₀, j, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    refine ⟨⟨j y₁, subset_closure ⟨y₁, hy₁C, rfl⟩⟩, hy₁O, ⟨V, hO.inter hV₀, ⟨hy₁O, hy₁U₀⟩, ?_⟩⟩
    rw [hC_eq]
    exact hdiam₀
  obtain ⟨φ, hφ⟩ := (dense_iInter_of_isOpen_nat hU_open hU_dense).nonempty
  have hV_ex : ∀ n : ℕ, ∃ V : Set (WeakDual ℝ (StrongDual ℝ E)),
      IsOpen V ∧ φ.val ∈ V ∧ Metric.diam (C ∩ j ⁻¹' V) ≤ 1 / ((n : ℝ) + 1) :=
    fun n ↦ Set.mem_iInter.1 hφ n
  choose V hV_open hV_mem hV_diam using hV_ex
  have hc_ex : ∀ n : ℕ, ∃ c ∈ C, ∀ k ≤ n, j c ∈ V k := fun n ↦ by
    let W : Set (WeakDual ℝ (StrongDual ℝ E)) := ⋂ k ∈ Finset.Iic n, V k
    have hW_open : IsOpen W := isOpen_biInter_finset fun k _ ↦ hV_open k
    have hφW : φ.val ∈ W := Set.mem_iInter₂.2 fun k _ ↦ hV_mem k
    obtain ⟨_, hcW, ⟨c, hcC, rfl⟩⟩ := mem_closure_iff.1 φ.property W hW_open hφW
    exact ⟨c, hcC, fun k hk ↦ Set.mem_iInter₂.1 hcW k (Finset.mem_Iic.2 hk)⟩
  choose c hcC hcV using hc_ex
  have hc_cauchy : CauchySeq c := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbddN : Bornology.IsBounded (C ∩ j ⁻¹' V N) := hCbdd.subset Set.inter_subset_left
    have hcm : c m ∈ C ∩ j ⁻¹' V N := ⟨hcC m, hcV m N hm⟩
    have hcn : c n ∈ C ∩ j ⁻¹' V N := ⟨hcC n, hcV n N hn⟩
    exact (Metric.dist_le_diam_of_mem hbddN hcm hcn).trans_lt ((hV_diam N).trans_lt hN)
  obtain ⟨x, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  have hxC : x ∈ C := hCcl.mem_of_tendsto hx_tendsto (Eventually.of_forall hcC)
  have hjx : j x = φ.val := by
    refine DFunLike.ext _ _ fun f ↦ ?_
    have hj_eval : ∀ z : E, j z f = f z := fun z ↦
      inclusionInDoubleDualWeak_apply_apply ℝ E (toWeakSpace ℝ E z) f
    by_contra hne
    let δ : ℝ := |f x - φ.val f| / 2
    have hδ : 0 < δ := half_pos (abs_pos.2 (sub_ne_zero.2 (by simpa [hj_eval] using hne)))
    let δ' : ℝ := δ / (2 * ‖f‖ + 2)
    have hδ' : 0 < δ' := by positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ'
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hx_tendsto δ' hδ'
    let m : ℕ := max n M
    have hnm : n ≤ m := le_max_left n M
    have hMm : M ≤ m := le_max_right n M
    let Wf : Set (WeakDual ℝ (StrongDual ℝ E)) :=
      {ψ : WeakDual ℝ (StrongDual ℝ E) | |ψ f - φ.val f| < δ'}
    have hWf_open : IsOpen Wf :=
      isOpen_lt (continuous_abs.comp
        ((LinearMap.IsWeak.continuous_eval (WeakDual.pairing ℝ (StrongDual ℝ E)) f).sub
          continuous_const)) continuous_const
    have hφWf : φ.val ∈ Wf := by simp [Wf, hδ']
    obtain ⟨_, ⟨hdVn, hdWf⟩, ⟨d, hdC, rfl⟩⟩ :=
      mem_closure_iff.1 φ.property (V n ∩ Wf) ((hV_open n).inter hWf_open) ⟨hV_mem n, hφWf⟩
    have hbddn : Bornology.IsBounded (C ∩ j ⁻¹' V n) := hCbdd.subset Set.inter_subset_left
    have hcmd : dist (c m) d < δ' :=
      (Metric.dist_le_diam_of_mem hbddn ⟨hcC m, hcV m n hnm⟩ ⟨hdC, hdVn⟩).trans_lt
        ((hV_diam n).trans_lt hn)
    have hcmx : dist (c m) x < δ' := hM m hMm
    have h1 : |f x - f (c m)| ≤ ‖f‖ * δ' := by
      rw [← map_sub, ← Real.norm_eq_abs]
      refine (f.le_opNorm (x - c m)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
      rw [← dist_eq_norm, dist_comm]
      exact hcmx.le
    have h2 : |f (c m) - f d| ≤ ‖f‖ * δ' := by
      rw [← map_sub, ← Real.norm_eq_abs]
      refine (f.le_opNorm (c m - d)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
      rw [← dist_eq_norm]
      exact hcmd.le
    have h3 : |f d - φ.val f| < δ' := by
      have hdWf' : |j d f - φ.val f| < δ' := hdWf
      rwa [hj_eval d] at hdWf'
    have htri : |f x - φ.val f| ≤ |f x - f (c m)| + |f (c m) - f d| + |f d - φ.val f| := by
      have heq : f x - φ.val f = (f x - f (c m)) + (f (c m) - f d) + (f d - φ.val f) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hle : |f x - φ.val f| ≤ (2 * ‖f‖ + 1) * δ' := by linarith
    have hmul : (2 * ‖f‖ + 1) * δ' ≤ δ := by
      dsimp only [δ']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg f]
    have hlt : |f x - φ.val f| < δ := by linarith
    have hnonneg : 0 ≤ |f x - φ.val f| := abs_nonneg _
    dsimp only [δ] at hlt
    linarith
  refine ⟨⟨toWeakSpace ℝ E x, ⟨x, hxC, rfl⟩⟩,
    (continuousAt_weakToNormSubtype_iff _).2 fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨J ⁻¹' V n, (hV_open n).preimage J.continuous, ?_, fun y ⟨hyU, hyC⟩ ↦ ?_⟩
  · simp only [Set.mem_preimage]
    change j x ∈ V n
    rw [hjx]
    exact hV_mem n
  · have hbddn : Bornology.IsBounded (C ∩ j ⁻¹' V n) := hCbdd.subset Set.inter_subset_left
    have hx_mem : x ∈ C ∩ j ⁻¹' V n := ⟨hxC, by change j x ∈ V n; rw [hjx]; exact hV_mem n⟩
    have hy_mem : y ∈ C ∩ j ⁻¹' V n := ⟨hyC, hyU⟩
    rw [LinearEquiv.symm_apply_apply, ← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hbddn hy_mem hx_mem).trans_lt ((hV_diam n).trans_lt hn)

end BaireCharacterization

section RenormingInvariance

private noncomputable def weakHomeomorphOfContinuousLinearEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    WeakSpace ℝ E ≃ₜ WeakSpace ℝ F where
  toFun := WeakSpace.map (e : E →L[ℝ] F)
  invFun := WeakSpace.map (e.symm : F →L[ℝ] E)
  left_inv w := by
    change toWeakSpace ℝ E
      (e.symm ((toWeakSpace ℝ F).symm (toWeakSpace ℝ F (e ((toWeakSpace ℝ E).symm w))))) = w
    simp
  right_inv w := by
    change toWeakSpace ℝ F
      (e ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E (e.symm ((toWeakSpace ℝ F).symm w))))) = w
    simp
  continuous_toFun := (WeakSpace.map (e : E →L[ℝ] F)).continuous
  continuous_invFun := (WeakSpace.map (e.symm : F →L[ℝ] E)).continuous

/-- The Point of Continuity Property is preserved by continuous linear equivalences. -/
theorem HasPointOfContinuityProperty.of_continuousLinearEquiv
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : HasPointOfContinuityProperty E) (e : E ≃L[ℝ] F) :
    HasPointOfContinuityProperty F := by
  refine ⟨fun C hCne hCbdd hCcl ↦ ?_⟩
  let C₀ : Set E := e ⁻¹' C
  have hC₀_ne : C₀.Nonempty := by
    obtain ⟨y, hy⟩ := hCne
    exact ⟨e.symm y, by simp [C₀, hy]⟩
  have hC₀_bdd : Bornology.IsBounded C₀ := by
    have himg : C₀ = e.symm '' C := by
      ext x
      simp [C₀, Set.mem_image, e.symm_apply_eq]
    rw [himg]
    exact (e.symm : F →L[ℝ] E).lipschitzWith.isBounded_image hCbdd
  have hC₀_cl : IsClosed C₀ := hCcl.preimage e.continuous
  obtain ⟨w₀, hw₀⟩ := hE.exists_continuousAt C₀ hC₀_ne hC₀_bdd hC₀_cl
  let x₀ : E := (weakToNormSubtype C₀ w₀ : E)
  have hx₀ : x₀ ∈ C₀ := (weakToNormSubtype C₀ w₀).property
  have hy₀ : e x₀ ∈ C := hx₀
  let w₁ : toWeakSpace ℝ F '' C := ⟨toWeakSpace ℝ F (e x₀), ⟨e x₀, hy₀, rfl⟩⟩
  refine ⟨w₁, (continuousAt_weakToNormSubtype_iff w₁).2 fun ε hε ↦ ?_⟩
  have he_cont : ContinuousAt (fun x : E ↦ e x) x₀ := e.continuous.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 he_cont ε hε
  obtain ⟨U₀, hU₀, hw₀U₀, hU₀_ball⟩ :=
    (continuousAt_weakToNormSubtype_iff w₀).1 hw₀ δ hδ
  let φ := weakHomeomorphOfContinuousLinearEquiv e
  refine ⟨φ '' U₀, φ.isOpen_image.2 hU₀, ?_, fun y ⟨hyU, hyC⟩ ↦ ?_⟩
  · have hwx₀ : toWeakSpace ℝ E x₀ = w₀.val := (toWeakSpace ℝ E).apply_symm_apply w₀.val
    refine ⟨w₀.val, hw₀U₀, ?_⟩
    rw [← hwx₀]
    exact congrArg (toWeakSpace ℝ F ∘ e) ((toWeakSpace ℝ E).symm_apply_apply x₀)
  · simp only [Set.mem_preimage, Set.mem_image] at hyU
    obtain ⟨w, hwU₀, hwy⟩ := hyU
    have heyw : e.symm y = (toWeakSpace ℝ E).symm w := by
      have h1 : e ((toWeakSpace ℝ E).symm w) = y := by
        have h2 := congrArg (toWeakSpace ℝ F).symm hwy
        change (toWeakSpace ℝ F).symm (toWeakSpace ℝ F (e ((toWeakSpace ℝ E).symm w))) =
          (toWeakSpace ℝ F).symm (toWeakSpace ℝ F y) at h2
        simpa only [LinearEquiv.symm_apply_apply] using h2
      rw [← h1, e.symm_apply_apply]
    have hey_mem : e.symm y ∈ toWeakSpace ℝ E ⁻¹' U₀ ∩ C₀ := by
      refine ⟨?_, by simp [C₀, hyC]⟩
      simpa [Set.mem_preimage, heyw] using hwU₀
    have hdist_x : dist (e.symm y) x₀ < δ := by
      dsimp only [x₀]
      rw [dist_eq_norm, coe_weakToNormSubtype]
      exact hU₀_ball (e.symm y) hey_mem
    have hdist_y : dist (e (e.symm y)) (e x₀) < ε := hδ_ball hdist_x
    simpa [w₁, dist_eq_norm] using hdist_y

/-- The Point of Continuity Property is invariant under continuous linear equivalences. -/
theorem hasPointOfContinuityProperty_congr
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    HasPointOfContinuityProperty E ↔ HasPointOfContinuityProperty F :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

end RenormingInvariance

/-! ### 3. Small relatively weakly open subsets characterization of AUC and `AUC → PCP` -/

section AUCWeaklyOpen

private lemma exists_finset_pos_subset_of_isOpen_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) (hxU : toWeakSpace ℝ E x ∈ U) :
    ∃ (F : Finset (StrongDual ℝ E)) (r : ℝ), 0 < r ∧
      ∀ z : E, (∀ f ∈ F, |f z - f x| < r) → toWeakSpace ℝ E z ∈ U := by
  let p : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
    (WeakSpace.pairing ℝ E).toSeminormFamily
  have hp : WithSeminorms p := LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ E)
  have hU_zero : (fun w : WeakSpace ℝ E ↦ w + toWeakSpace ℝ E x) ⁻¹' U ∈
      𝓝 (0 : WeakSpace ℝ E) := by
    refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
    simpa only [Pi.add_apply, id_eq, zero_add] using hU.mem_nhds hxU
  obtain ⟨V, hV_mem, hV_sub⟩ := hp.hasBasis.mem_iff.mp hU_zero
  obtain ⟨F, r, hr_pos, hV_eq⟩ := p.basisSets_iff.mp hV_mem
  refine ⟨F, r, hr_pos, fun z hz ↦ ?_⟩
  have hmem : (toWeakSpace ℝ E z - toWeakSpace ℝ E x : WeakSpace ℝ E) ∈ V := by
    rw [hV_eq, Seminorm.ball_finset_sup_eq_iInter _ _ _ hr_pos]
    simp only [Set.mem_iInter, Seminorm.mem_ball_zero]
    intro f hf
    have hval : p f (toWeakSpace ℝ E z - toWeakSpace ℝ E x) = |f z - f x| := by
      change ‖f ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E z - toWeakSpace ℝ E x))‖ = _
      rw [map_sub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_sub,
        Real.norm_eq_abs]
    rw [hval]
    exact hz f hf
  simpa only [Set.mem_preimage, sub_add_cancel] using hV_sub hmem

private lemma isAsymptoticallyUniformlyConvex_of_small_weaklyOpen_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) 1, 1 - δ ≤ ‖x‖ →
      ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ x ∈ toWeakSpace ℝ E ⁻¹' U ∧
        Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) ≤ ε) :
    IsAsymptoticallyUniformlyConvex ℝ E := by
  refine ⟨fun t ht ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := h (t / 4) (by positivity)
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hδ'_le_δ : δ' ≤ δ := min_le_left δ (1 / 2)
  let r₀ : ℝ := min δ' t
  have hr₀_pos : 0 < r₀ := lt_min hδ'_pos ht
  refine hr₀_pos.trans_le (le_aucModulus_of_forall ht.le (min_le_right δ' t) fun x ↦ ?_)
  have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  let x₀ : E := (1 - δ') • (x : E)
  have hx₀_norm : ‖x₀‖ = 1 - δ' := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hx1, mul_one]
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, hx₀_norm]
    linarith
  have hx₀_ge : 1 - δ ≤ ‖x₀‖ := by linarith
  obtain ⟨U, hU, hx₀U, hdiam⟩ := hball x₀ hx₀_ball hx₀_ge
  obtain ⟨F, r, hr, hF_sub⟩ := exists_finset_pos_subset_of_isOpen_toWeakSpace hU hx₀U
  let Y : Submodule ℝ E := ⨅ f : F, LinearMap.ker (f.val : E →ₗ[ℝ] ℝ)
  have hY : IsClosedFiniteCodim ℝ Y :=
    isClosedFiniteCodim_iInf fun f ↦ isClosedFiniteCodim_ker f.val
  refine ⟨Y, hY, fun y ↦ ?_⟩
  have hy1 : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  let z : E := (1 - δ') • ((x : E) + t • (y : E))
  have hz_eq : z = x₀ + ((1 - δ') * t) • (y : E) := by
    simp only [z, x₀, smul_add, smul_smul]
  have hzU : z ∈ toWeakSpace ℝ E ⁻¹' U := by
    refine hF_sub z fun f hf ↦ ?_
    have hfy : f (y : E) = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 y.val.property ⟨f, hf⟩)
    have hfz : f z = f x₀ := by
      simp only [hz_eq, map_add, map_smul, smul_eq_mul, hfy, mul_zero, add_zero]
    change |f z - f x₀| < r
    rw [hfz, sub_self, abs_zero]
    exact hr
  have hz_not_ball : z ∉ Metric.closedBall (0 : E) 1 := by
    intro hz_ball
    have hbdd : Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) :=
      Metric.isBounded_closedBall.subset Set.inter_subset_right
    have hdist_le : dist z x₀ ≤ t / 4 :=
      (Metric.dist_le_diam_of_mem hbdd ⟨hzU, hz_ball⟩ ⟨hx₀U, hx₀_ball⟩).trans hdiam
    have hdist_eq : dist z x₀ = (1 - δ') * t := by
      rw [hz_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (by linarith) ht.le), hy1, mul_one]
    have hhalf_le : t / 2 ≤ (1 - δ') * t := by nlinarith
    linarith
  rw [mem_closedBall_zero_iff, not_le] at hz_not_ball
  have hnorm_z : ‖z‖ = (1 - δ') * ‖(x : E) + t • (y : E)‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1_lt : 1 < (1 - δ') * ‖(x : E) + t • (y : E)‖ := hnorm_z ▸ hz_not_ball
  have h_le : 1 + δ' ≤ ‖(x : E) + t • (y : E)‖ := by nlinarith
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact (min_le_left δ' t).trans (by linarith)

private lemma small_weaklyOpen_closedBall_of_isAsymptoticallyUniformlyConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsAsymptoticallyUniformlyConvex ℝ E] :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) 1, 1 - δ ≤ ‖x‖ →
      ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ x ∈ toWeakSpace ℝ E ⁻¹' U ∧
        Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) ≤ ε := by
  intro ε hε
  by_cases hfin : FiniteDimensional ℝ E
  · refine ⟨1, zero_lt_one, fun x _ _ ↦ ?_⟩
    let U : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' Metric.ball x (ε / 2)
    have hU : IsOpen U :=
      NormedSpace.isOpen_toWeakSpace_image_iff_of_finiteDimensional.2 Metric.isOpen_ball
    have hpre : toWeakSpace ℝ E ⁻¹' U = Metric.ball x (ε / 2) :=
      Set.preimage_image_eq _ (toWeakSpace ℝ E).injective
    refine ⟨U, hU, ?_, ?_⟩
    · rw [hpre]
      exact Metric.mem_ball_self (half_pos hε)
    · rw [hpre]
      have hsub : Metric.ball x (ε / 2) ∩ Metric.closedBall (0 : E) 1 ⊆
          Metric.closedBall x (ε / 2) :=
        Set.inter_subset_left.trans Metric.ball_subset_closedBall
      exact (Metric.diam_le_of_subset_closedBall (half_pos hε).le hsub).trans_eq (by ring)
  · let t : ℝ := ε / 4
    have ht : 0 < t := by positivity
    let d : ℝ := aucModulus ℝ E t
    have hd : 0 < d := IsAsymptoticallyUniformlyConvex.aucModulus_pos (𝕜 := ℝ) (E := E) ht
    let δ : ℝ := min (1 / 4) (min (d / 4) (ε / 8))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_d : δ ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine ⟨δ, hδ, fun x hx_ball hx_ge ↦ ?_⟩
    have hx_norm_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx_ball
    have hx_pos : 0 < ‖x‖ := by linarith
    let xhat : E := ‖x‖⁻¹ • x
    have hxhat_norm : ‖xhat‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hxhat_sub : ‖xhat - x‖ ≤ δ := by
      have hsub : xhat - x = (‖x‖⁻¹ - 1) • x := by
        dsimp only [xhat]
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hnonneg : 0 ≤ ‖x‖⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hx_pos).2 hx_norm_le)
      rw [abs_of_nonneg hnonneg, sub_mul, inv_mul_cancel₀ hx_pos.ne', one_mul]
      linarith
    obtain ⟨Y, hY, hY_gt⟩ := exists_isClosedFiniteCodim_lt_of_lt_aucModulus ht.le (half_lt_self hd)
      ⟨xhat, mem_sphere_zero_iff_norm.2 hxhat_norm⟩
    have : IsClosed (Y : Set E) := hY.1
    have : FiniteDimensional ℝ (E ⧸ Y) := hY.2
    let k : ℕ := Module.finrank ℝ (E ⧸ Y)
    let b : Module.Basis (Fin k) ℝ (E ⧸ Y) := Module.finBasis ℝ (E ⧸ Y)
    let f : Fin k → StrongDual ℝ E := fun i ↦
      { toLinearMap := (b.coord i).comp Y.mkQ
        cont := (b.coord i).continuous_of_finiteDimensional.comp Y.continuous_mkQ }
    let η : ℝ := min (d / 4) (ε / 8)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hη_d : η ≤ d / 4 := min_le_left _ _
    have hη_eps : η ≤ ε / 8 := min_le_right _ _
    let M : ℝ := ∑ i : Fin k, ‖b i‖ + 1
    have hM : 0 < M :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) zero_lt_one
    let r : ℝ := η / (((k : ℝ) + 1) * M)
    have hr : 0 < r := by positivity
    let U : Set (WeakSpace ℝ E) :=
      ⋂ i : Fin k, {w : WeakSpace ℝ E | |f i ((toWeakSpace ℝ E).symm w) - f i x| < r}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp
        ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (f i)).sub continuous_const))
        continuous_const
    have hxU : x ∈ toWeakSpace ℝ E ⁻¹' U := by
      simp [U, hr]
    refine ⟨U, hU, hxU, ?_⟩
    have hsub_ball : toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1 ⊆
        Metric.closedBall x ((3 / 8 : ℝ) * ε) := by
      intro w ⟨hwU, hw_ball⟩
      have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw_ball
      have hmk_lt : ‖Y.mkQ (w - x)‖ < η := by
        have hrepr : Y.mkQ (w - x) = ∑ i : Fin k, (f i (w - x)) • b i := by
          simpa [f, b] using (b.sum_repr (Y.mkQ (w - x))).symm
        rw [hrepr]
        calc ‖∑ i : Fin k, (f i (w - x)) • b i‖
            ≤ ∑ i : Fin k, ‖(f i (w - x)) • b i‖ := norm_sum_le _ _
          _ = ∑ i : Fin k, |f i (w - x)| * ‖b i‖ := by
              simp [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin k, r * M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hfi_lt : |f i (w - x)| < r := by
                have hi : |f i ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E w)) - f i x| < r :=
                  Set.mem_iInter.1 hwU i
                simpa only [LinearEquiv.symm_apply_apply, map_sub] using hi
              have hbi_le : ‖b i‖ ≤ M := by
                have hle : ‖b i‖ ≤ ∑ j : Fin k, ‖b j‖ :=
                  Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
                linarith
              exact mul_le_mul hfi_lt.le hbi_le (norm_nonneg _) hr.le
          _ = (k : ℝ) * r * M := by simp [mul_assoc]
          _ < η := by
              dsimp only [r]
              have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              calc (k : ℝ) * (η / (((k : ℝ) + 1) * M)) * M
                  = ((k : ℝ) / ((k : ℝ) + 1)) * η := by field_simp
                _ < 1 * η := by
                    refine mul_lt_mul_of_pos_right ?_ hη
                    rw [div_lt_one hk1]
                    linarith
                _ = η := one_mul η
      obtain ⟨m, hm_mk, hm_lt⟩ := Submodule.Quotient.norm_mk_lt (Y.mkQ (w - x)) (sub_pos.2 hmk_lt)
      let y : E := (w - x) - m
      have hyY : y ∈ Y := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.Quotient.mk ((w - x) - m) = 0
        rw [Submodule.Quotient.mk_sub, hm_mk, ← Submodule.mkQ_apply, sub_self]
      have hwy : ‖w - x - y‖ < η := by
        have hsub : w - x - y = m := by simp [y]
        rw [hsub]
        linarith
      have hy_le_t : ‖y‖ ≤ t := by
        by_contra! ht_lt
        have hy_pos : 0 < ‖y‖ := ht.trans ht_lt
        let yhat : Y := (‖y‖⁻¹ : ℝ) • ⟨y, hyY⟩
        have hyhat_norm : ‖yhat‖ = 1 := by
          change ‖(‖y‖⁻¹ : ℝ) • y‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
        have hgt := hY_gt ⟨yhat, mem_sphere_zero_iff_norm.2 hyhat_norm⟩
        have hconv_eq : xhat + t • (yhat : E) =
            (1 - t / ‖y‖) • xhat + (t / ‖y‖) • (xhat + y) := by
          have h1 : (yhat : E) = ‖y‖⁻¹ • y := rfl
          rw [h1, smul_smul, sub_smul, one_smul, smul_add, smul_smul, div_eq_mul_inv]
          abel
        have hts_nonneg : 0 ≤ t / ‖y‖ := div_nonneg ht.le hy_pos.le
        have hts_lt_one : t / ‖y‖ < 1 := (div_lt_one hy_pos).2 ht_lt
        have hconv_le : ‖xhat + t • (yhat : E)‖ ≤
            (1 - t / ‖y‖) + (t / ‖y‖) * ‖xhat + y‖ := by
          rw [hconv_eq]
          calc ‖(1 - t / ‖y‖) • xhat + (t / ‖y‖) • (xhat + y)‖
              ≤ ‖(1 - t / ‖y‖) • xhat‖ + ‖(t / ‖y‖) • (xhat + y)‖ := norm_add_le _ _
            _ = (1 - t / ‖y‖) * ‖xhat‖ + (t / ‖y‖) * ‖xhat + y‖ := by
                rw [norm_smul (1 - t / ‖y‖) xhat, norm_smul (t / ‖y‖) (xhat + y),
                  Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hts_nonneg]
            _ = (1 - t / ‖y‖) + (t / ‖y‖) * ‖xhat + y‖ := by rw [hxhat_norm, mul_one]
        have hxy_lt : ‖xhat + y‖ < 1 + d / 2 := by
          have hsplit : xhat + y = (xhat - x) + w - (w - x - y) := by abel
          rw [hsplit]
          calc ‖(xhat - x) + w - (w - x - y)‖
              ≤ ‖(xhat - x) + w‖ + ‖w - x - y‖ := norm_sub_le _ _
            _ ≤ ‖xhat - x‖ + ‖w‖ + ‖w - x - y‖ := add_le_add_left (norm_add_le _ _) _
            _ < δ + 1 + η := by linarith
            _ ≤ 1 + d / 2 := by linarith
        have hmul_lt : (t / ‖y‖) * (‖xhat + y‖ - 1) < d / 2 := by
          have hpos_ty : 0 < t / ‖y‖ := div_pos ht hy_pos
          calc (t / ‖y‖) * (‖xhat + y‖ - 1)
              ≤ (t / ‖y‖) * (d / 2) := mul_le_mul_of_nonneg_left (by linarith) hts_nonneg
            _ < 1 * (d / 2) := mul_lt_mul_of_pos_right hts_lt_one (half_pos hd)
            _ = d / 2 := one_mul _
        change d / 2 < ‖xhat + t • (yhat : E)‖ - 1 at hgt
        linarith
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hwx_eq : w - x = (w - x - y) + y := (sub_add_cancel (w - x) y).symm
      calc ‖w - x‖ = ‖(w - x - y) + y‖ := congrArg norm hwx_eq
        _ ≤ ‖w - x - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ η + t := add_le_add hwy.le hy_le_t
        _ ≤ (3 / 8 : ℝ) * ε := by dsimp only [t]; linarith
    exact (Metric.diam_le_of_subset_closedBall (by positivity) hsub_ball).trans (by linarith)

/-- **Small relatively weakly open subsets characterization of AUC**: a real normed space `E` is
asymptotically uniformly convex if and only if for every `ε > 0` there exists `δ > 0` such that
every point `x` in the closed unit ball with `1 - δ ≤ ‖x‖` admits a weakly open neighborhood `U`
whose intersection with the closed unit ball has norm diameter at most `ε`. -/
theorem isAsymptoticallyUniformlyConvex_iff_small_weaklyOpen_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAsymptoticallyUniformlyConvex ℝ E ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) 1, 1 - δ ≤ ‖x‖ →
        ∃ U : Set (WeakSpace ℝ E), IsOpen U ∧ x ∈ toWeakSpace ℝ E ⁻¹' U ∧
          Metric.diam (toWeakSpace ℝ E ⁻¹' U ∩ Metric.closedBall (0 : E) 1) ≤ ε :=
  ⟨fun _ ↦ small_weaklyOpen_closedBall_of_isAsymptoticallyUniformlyConvex,
    isAsymptoticallyUniformlyConvex_of_small_weaklyOpen_closedBall⟩

/-- Every asymptotically uniformly convex real Banach space has the Point of Continuity Property. -/
instance (priority := 100) IsAsymptoticallyUniformlyConvex.toHasPointOfContinuityProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsAsymptoticallyUniformlyConvex ℝ E] :
    HasPointOfContinuityProperty E := by
  rw [hasPointOfContinuityProperty_iff_forall_isWeaklyFragmentable]
  intro C hCne hCbdd _ ε hε
  by_cases hdiam : Metric.diam C ≤ ε
  · exact ⟨Set.univ, isOpen_univ, by simpa using hCne, by simpa using hCbdd, by simpa using hdiam⟩
  · push Not at hdiam
    obtain ⟨c₀, hc₀⟩ := hCne
    let S : Set ℝ := (fun c : E ↦ ‖c - c₀‖) '' C
    have hSne : S.Nonempty := ⟨‖c₀ - c₀‖, ⟨c₀, hc₀, rfl⟩⟩
    obtain ⟨M, hM⟩ := hCbdd.subset_closedBall 0
    have hSbdd : BddAbove S := ⟨M + ‖c₀‖, by
      rintro _ ⟨c, hc, rfl⟩
      have hcM : ‖c‖ ≤ M := mem_closedBall_zero_iff.1 (hM hc)
      exact (norm_sub_le c c₀).trans (add_le_add_left hcM _)⟩
    let R : ℝ := sSup S
    have hR_pos : 0 < R := by
      by_contra! hR_nonpos
      have hsub0 : C ⊆ Metric.closedBall c₀ 0 := fun c hc ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (le_csSup hSbdd ⟨c, hc, rfl⟩).trans hR_nonpos
      have hdiam0 : Metric.diam C ≤ 0 :=
        (Metric.diam_le_of_subset_closedBall le_rfl hsub0).trans_eq (by ring)
      linarith
    obtain ⟨δ, hδ, hball⟩ :=
      (isAsymptoticallyUniformlyConvex_iff_small_weaklyOpen_closedBall.1 ‹_›)
        (ε / (2 * R)) (by positivity)
    have hlt_R : R * (1 - δ) < R := by nlinarith
    obtain ⟨_, ⟨c₁, hc₁C, rfl⟩, hc₁_gt⟩ := exists_lt_of_lt_csSup hSne hlt_R
    let x : E := R⁻¹ • (c₁ - c₀)
    have hscale_ball : ∀ c ∈ C, R⁻¹ • (c - c₀) ∈ Metric.closedBall (0 : E) 1 := fun c hc ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
        inv_mul_eq_div, div_le_one hR_pos]
      exact le_csSup hSbdd ⟨c, hc, rfl⟩
    have hx_ge : 1 - δ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
        inv_mul_eq_div, le_div_iff₀' hR_pos]
      exact hc₁_gt.le
    obtain ⟨U₀, hU₀, hxU₀, hU₀_diam⟩ := hball x (hscale_ball c₁ hc₁C) hx_ge
    let T : WeakSpace ℝ E → WeakSpace ℝ E := fun w ↦ R⁻¹ • (w - toWeakSpace ℝ E c₀)
    have hT_cont : Continuous T :=
      continuous_const_smul R⁻¹ |>.comp (continuous_id.sub continuous_const)
    have hT_eq : ∀ c : E, T (toWeakSpace ℝ E c) = toWeakSpace ℝ E (R⁻¹ • (c - c₀)) := fun c ↦ by
      simp [T]
    refine ⟨T ⁻¹' U₀, hU₀.preimage hT_cont, ⟨c₁, ?_, hc₁C⟩,
      hCbdd.subset Set.inter_subset_right, ?_⟩
    · simpa [Set.mem_preimage, hT_eq, x] using hxU₀
    · refine Metric.diam_le_of_forall_dist_le hε.le fun a ha b hb ↦ ?_
      have ha' : R⁻¹ • (a - c₀) ∈ toWeakSpace ℝ E ⁻¹' U₀ ∩ Metric.closedBall (0 : E) 1 :=
        ⟨by simpa [Set.mem_preimage, hT_eq] using ha.1, hscale_ball a ha.2⟩
      have hb' : R⁻¹ • (b - c₀) ∈ toWeakSpace ℝ E ⁻¹' U₀ ∩ Metric.closedBall (0 : E) 1 :=
        ⟨by simpa [Set.mem_preimage, hT_eq] using hb.1, hscale_ball b hb.2⟩
      have hbdd₀ : Bornology.IsBounded (toWeakSpace ℝ E ⁻¹' U₀ ∩ Metric.closedBall (0 : E) 1) :=
        Metric.isBounded_closedBall.subset Set.inter_subset_right
      have hdist_ab' : dist (R⁻¹ • (a - c₀)) (R⁻¹ • (b - c₀)) ≤ ε / (2 * R) :=
        (Metric.dist_le_diam_of_mem hbdd₀ ha' hb').trans hU₀_diam
      have hdist_eq : dist (R⁻¹ • (a - c₀)) (R⁻¹ • (b - c₀)) = R⁻¹ * dist a b := by
        have hsub : R⁻¹ • (a - c₀) - R⁻¹ • (b - c₀) = R⁻¹ • (a - b) := by
          rw [← smul_sub]
          abel_nf
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
          dist_eq_norm]
      rw [hdist_eq, inv_mul_eq_div, div_le_iff₀' hR_pos] at hdist_ab'
      have hdist_le_mul : dist a b ≤ R * (ε / (2 * R)) := hdist_ab'
      calc dist a b ≤ R * (ε / (2 * R)) := hdist_le_mul
        _ = ε / 2 := by field_simp
        _ ≤ ε := half_le_self hε.le

/-- Any real Banach space failing the Point of Continuity Property fails asymptotic uniform
convexity. -/
theorem not_isAsymptoticallyUniformlyConvex_of_not_hasPointOfContinuityProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ¬ HasPointOfContinuityProperty E) :
    ¬ IsAsymptoticallyUniformlyConvex ℝ E :=
  fun _ ↦ h IsAsymptoticallyUniformlyConvex.toHasPointOfContinuityProperty

/-- A real normed space failing the Point of Continuity Property cannot be continuously linearly
isomorphic to any asymptotically uniformly convex real Banach space. -/
theorem
    not_continuousLinearEquiv_of_not_hasPointOfContinuityProperty_of_isAsymptoticallyUniformlyConvex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hE : ¬ HasPointOfContinuityProperty E) [IsAsymptoticallyUniformlyConvex ℝ F] :
    ¬ Nonempty (E ≃L[ℝ] F) :=
  fun ⟨e⟩ ↦ hE ((hasPointOfContinuityProperty_congr e).mpr
    IsAsymptoticallyUniformlyConvex.toHasPointOfContinuityProperty)

end AUCWeaklyOpen

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive infinite-dimensional witness: the real Hilbert sequence space `ℓ²(ℕ; ℝ)` has the
Point of Continuity Property. -/
theorem hasPointOfContinuityProperty_lp_two_nat :
    HasPointOfContinuityProperty (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  exact IsAsymptoticallyUniformlyConvex.toHasPointOfContinuityProperty

/-- Negative witness: the empty set is not weakly fragmentable. -/
theorem not_isWeaklyFragmentable_empty (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : ¬ IsWeaklyFragmentable E ∅ := by
  intro h
  obtain ⟨_, _, ⟨_, _, hmem⟩, _, _⟩ := h 1 zero_lt_one
  exact hmem

private noncomputable def c0Single (n : ℕ) : C₀(ℕ, ℝ) where
  toContinuousMap := ⟨fun k ↦ if k = n then 1 else 0, continuous_of_discreteTopology⟩
  zero_at_infty' := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.cocompact_eq_cofinite, Filter.eventually_cofinite]
    refine (Set.finite_singleton n).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq] at hk
    by_contra hkn
    exact hk (ite_eq_right_iff.2 fun h ↦ absurd h hkn)

@[simp]
private lemma c0Single_apply (n k : ℕ) : c0Single n k = if k = n then 1 else 0 :=
  rfl

private lemma sum_c0Single_apply (s : ℕ → ℝ) (k : ℕ) :
    ∀ M : ℕ, (∑ n ∈ Finset.range M, s n • c0Single n) k = if k < M then s k else 0
  | 0 => by simp
  | M + 1 => by
      rw [Finset.sum_range_succ]
      change (∑ n ∈ Finset.range M, s n • c0Single n) k + s M * c0Single M k = _
      rw [sum_c0Single_apply s k M, c0Single_apply]
      by_cases hkM : k < M
      · have hne : k ≠ M := Nat.ne_of_lt hkM
        have hkM1 : k < M + 1 := Nat.lt_succ_of_lt hkM
        simp [hkM, hne, hkM1]
      · by_cases heq : k = M
        · subst heq
          simp
        · have hkM1 : ¬ k < M + 1 := by omega
          simp [hkM, heq, hkM1]

private lemma norm_sum_c0Single_le (N : ℕ) (s : ℕ → ℝ) (hs : ∀ n, |s n| ≤ 1) :
    ‖∑ n ∈ Finset.range N, s n • c0Single n‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  have hval : (∑ n ∈ Finset.range N, s n • c0Single n).toBCF k =
      if k < N then s k else 0 := sum_c0Single_apply s k N
  rw [hval]
  split_ifs
  · rw [Real.norm_eq_abs]
    exact hs k
  · simp

private lemma tendsto_strongDual_c0Single (f : StrongDual ℝ C₀(ℕ, ℝ)) :
    Tendsto (fun n ↦ f (c0Single n)) atTop (𝓝 0) := by
  have hbdd : BddAbove (Set.range fun N : ℕ ↦ ∑ n ∈ Finset.range N, |f (c0Single n)|) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    let s : ℕ → ℝ := fun n ↦ if 0 ≤ f (c0Single n) then 1 else -1
    have hs : ∀ n, |s n| ≤ 1 := fun n ↦ by
      dsimp only [s]
      split_ifs <;> norm_num
    have hsum : ∑ n ∈ Finset.range N, |f (c0Single n)| =
        f (∑ n ∈ Finset.range N, s n • c0Single n) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [s]
      split_ifs with hfn
      · rw [one_mul, abs_of_nonneg hfn]
      · push Not at hfn
        rw [neg_one_mul, abs_of_neg hfn]
    dsimp only
    rw [hsum]
    exact (le_abs_self _).trans ((f.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg f) (norm_sum_c0Single_le N s hs)))
  exact (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ f (c0Single n))).2
    ((summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
      (fun N ↦ le_csSup hbdd ⟨N, rfl⟩)).tendsto_atTop_zero)

/-- Negative infinite-dimensional witness: the closed unit ball of `C₀(ℕ, ℝ)` is not weakly
fragmentable. -/
theorem not_isWeaklyFragmentable_closedBall_c0 :
    ¬ IsWeaklyFragmentable C₀(ℕ, ℝ) (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := by
  intro hfrag
  obtain ⟨U, hU, ⟨x, hxU, hx_ball⟩, hbdd, hdiam⟩ := hfrag (1 / 4) (by norm_num)
  obtain ⟨F, r, hr, hF_sub⟩ := exists_finset_pos_subset_of_isOpen_toWeakSpace hU hxU
  have hx0 : Tendsto (fun n ↦ |x n|) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ x n)).1
      (x.zero_at_infty'.mono_left atTop_le_cocompact)
  have h1 : ∀ᶠ n in atTop, |x n| < 1 / 4 := hx0.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ f ∈ F, ∀ᶠ n in atTop, |f (c0Single n)| < r := fun f _ ↦
    ((tendsto_zero_iff_abs_tendsto_zero (fun n ↦ f (c0Single n))).1
      (tendsto_strongDual_c0Single f)).eventually (gt_mem_nhds hr)
  obtain ⟨n, hxn, hFn⟩ := (h1.and ((eventually_all_finset F).2 h2)).exists
  let z : C₀(ℕ, ℝ) := x + (1 / 2 : ℝ) • c0Single n
  have hz_ball : z ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 := by
    rw [mem_closedBall_zero_iff, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro k
    have hx_le : ‖x.toBCF‖ ≤ 1 := mem_closedBall_zero_iff.1 hx_ball
    by_cases hkn : k = n
    · subst hkn
      have hzk : z.toBCF k = x k + 1 / 2 := by simp [z]
      rw [hzk]
      exact (abs_add_le _ _).trans (by linarith [abs_lt.1 hxn])
    · have hzk : z.toBCF k = x.toBCF k := by simp [z, hkn]
      rw [hzk]
      exact (BoundedContinuousFunction.norm_coe_le_norm x.toBCF k).trans hx_le
  have hzU : z ∈ toWeakSpace ℝ C₀(ℕ, ℝ) ⁻¹' U := by
    refine hF_sub z fun f hf ↦ ?_
    have hfz : f z - f x = (1 / 2 : ℝ) * f (c0Single n) := by
      simp [z]
    rw [hfz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hFn f hf]
  have hdist_le : dist z x ≤ 1 / 4 :=
    (Metric.dist_le_diam_of_mem hbdd ⟨hzU, hz_ball⟩ ⟨hxU, hx_ball⟩).trans hdiam
  have hdist_ge : 1 / 2 ≤ dist z x := by
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    have hzx : (z - x).toBCF = ((1 / 2 : ℝ) • c0Single n).toBCF := by simp [z]
    rw [hzx]
    have hle := BoundedContinuousFunction.norm_coe_le_norm ((1 / 2 : ℝ) • c0Single n).toBCF n
    simpa using hle
  linarith

/-- Negative infinite-dimensional witness: `C₀(ℕ, ℝ)` fails the Point of Continuity Property
(and hence admits no equivalent `AUC` norm). -/
theorem not_hasPointOfContinuityProperty_c0 :
    ¬ HasPointOfContinuityProperty C₀(ℕ, ℝ) := fun hPCP ↦
  not_isWeaklyFragmentable_closedBall_c0
    ((hasPointOfContinuityProperty_iff_forall_isWeaklyFragmentable.1 hPCP)
      (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      Metric.isBounded_closedBall
      Metric.isClosed_closedBall)

/-- Negative witness: in any infinite-dimensional real normed space, the whole space `Set.univ`
is not weakly fragmentable. -/
theorem not_isWeaklyFragmentable_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) : ¬ IsWeaklyFragmentable E Set.univ := by
  intro hfrag
  obtain ⟨U, hU, ⟨x, hxU, -⟩, hbdd, -⟩ := hfrag 1 zero_lt_one
  rw [Set.inter_univ] at hbdd
  exact NormedSpace.not_isBounded_preimage_of_mem_nhds_toWeakSpace hinf x
    (hU.mem_nhds hxU) hbdd

end Witnesses

end PaperLib.NormedSpace.AsymptoticConvexity
