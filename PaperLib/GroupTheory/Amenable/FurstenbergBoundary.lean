module

public import PaperLib.Analysis.VonNeumannAlgebra.Kuratowski
public import PaperLib.GroupTheory.Amenable.AmenableRadical
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Subgroup

/-!
# Furman's Separation Theorem, the Universal Furstenberg Boundary, and the BDL Lemma

Building on `PaperLib.GroupTheory.Amenable.AmenableRadical`, this module proves three major
theorems in topological boundary theory for discrete groups under standard Lean axioms, together
with subsingleton and nontrivial boundary characterizations for amenable and non-amenable groups:

1. **Furman's Separation Theorem** (`Group.exists_boundary_not_mem_ker`,
   `Group.exists_metrizable_boundary_not_mem_ker`): for any group `G` and any element
   `s ∉ Group.amenableRadical G`, there exists a compact Hausdorff `G`-boundary `X` (which is
   metrizable and second countable whenever `Countable G`) on which `s` acts nontrivially. The
   proof combines extreme-point rigidity for compact-convex state barycenters, Hahn–Banach
   extension on a shift orbit closure, Zorn's lemma for minimal invariant closed convex sets of
   probability states, and Milman's converse
   (`TauCeti.extremePoints_closure_convexHull_subset_closure`).
2. **Universal Furstenberg Boundary and Furman's Kernel Theorem** (`Group.FurstenbergBoundary`,
   `Group.isBoundaryAction_furstenbergBoundary`,
   `Group.FurstenbergBoundary.exists_continuous_equivariant_surjective`,
   `Group.ker_furstenbergBoundary_eq_amenableRadical`): products of strongly proximal compact
   Hausdorff `G`-spaces are strongly proximal (`MulAction.isStronglyProximal_pi`). Taking a
   minimal closed `G`-invariant subset of the product of all `G`-boundary quotients of
   `Ultrafilter G` produces the universal Furstenberg boundary `Group.FurstenbergBoundary G` in the
   same universe as `G`, mapping continuously, `G`-equivariantly, and surjectively onto every
   compact Hausdorff `G`-boundary in any universe, with kernel `Group.amenableRadical G`.
3. **Bader–Duchesne–Lécureux Lemma**
   (`MulAction.IsBoundaryAction.ae_eq_probStateSet_of_invariant_measure`,
   `MulAction.IsBoundaryAction.ae_eq_top_of_invariant_measure_compactConvexProbStates`): on a
   compact metrizable `G`-boundary `X`, any measurable `G`-equivariant family of nonempty closed
   convex subsets of `ProbState X` over a `G`-invariant probability space equals `probStateSet X`
   almost surely.
4. **Amenable vs. non-amenable boundary dichotomy**
   (`Group.subsingleton_furstenbergBoundary_of_hasFoelnerSets`,
   `Group.subsingleton_furstenbergBoundary_multiplicative_int`,
   `Group.nontrivial_furstenbergBoundary_of_not_hasFoelnerSets`,
   `Group.nontrivial_furstenbergBoundary_freeGroup_two`): `Group.FurstenbergBoundary G` is a
   singleton if `G` is amenable and nontrivial if `G` is non-amenable.

## Main declarations

- `Group.exists_boundary_not_mem_ker`, `Group.exists_metrizable_boundary_not_mem_ker`
- `MulAction.isStronglyProximal_pi`
- `Group.FurstenbergBoundary`, `Group.isBoundaryAction_furstenbergBoundary`,
  `Group.FurstenbergBoundary.exists_continuous_equivariant_surjective`,
  `Group.ker_furstenbergBoundary_eq_amenableRadical`
- `MulAction.IsBoundaryAction.ae_eq_probStateSet_of_invariant_measure`,
  `MulAction.IsBoundaryAction.ae_eq_top_of_invariant_measure_compactConvexProbStates`
- `Group.subsingleton_furstenbergBoundary_of_hasFoelnerSets`,
  `Group.subsingleton_furstenbergBoundary_multiplicative_int`,
  `Group.nontrivial_furstenbergBoundary_of_not_hasFoelnerSets`,
  `Group.nontrivial_furstenbergBoundary_freeGroup_two`

## References

* Tattwamasi Amrutam, Yair Hartman, Hanna Oppelmayer, *On the amenable subalgebras of group von
  Neumann algebras*, arXiv:2309.10494 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology MeasureTheory
open scoped Pointwise BoundedContinuousFunction

universe u v

/-! ### Section 1: Extreme-Point Barycenter Rigidity and Furman's Separation Theorem -/

section FurmanSeparation

/-- Extreme-point rigidity for state barycenters: if `K` is a nonempty compact convex subset of a
Hausdorff locally convex real vector space `E`, `e ∈ K.extremePoints ℝ`, and `ν : ProbState K`
has barycenter `e`, then `ν = diracState ⟨e, ...⟩`. -/
private theorem probState_eq_diracState_of_stateBarycenter_mem_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} [CompactSpace K] (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    {e : E} (he : e ∈ K.extremePoints ℝ) (ν : ContinuousMap.ProbState K)
    (hbar : ν.toPositiveLinearMap.stateBarycenter hKne hKcomp hKconv ν.property.2 = e) :
    ν = ContinuousMap.diracState ⟨e, extremePoints_subset he⟩ := by
  have hbar_apply : ∀ ℓ : StrongDual ℝ E, ℓ e = ν.val (ℓ.restrictContinuousMap K) := fun ℓ ↦ by
    rw [← hbar]
    exact ν.toPositiveLinearMap.apply_stateBarycenter hKne hKcomp hKconv ν.property.2 ℓ
  have hzero_outside_halfspace : ∀ (ℓ : StrongDual ℝ E) (u : ℝ), u < ℓ e →
      ∀ g : C(K, ℝ), 0 ≤ g → (∀ y : K, u < ℓ y.val → g y = 0) → ν.val g = 0 := by
    intro ℓ u hu g hg0 hgsupp
    let M : ℝ := ‖g‖ + 1
    have hMpos : 0 < M := by positivity
    let h : C(K, ℝ) := (M⁻¹ : ℝ) • g
    have hh0 : 0 ≤ h := fun y ↦ mul_nonneg (inv_nonneg.2 hMpos.le) (hg0 y)
    have hh1 : h ≤ 1 := fun y ↦ by
      change M⁻¹ * g y ≤ 1
      have hgy : g y ≤ ‖g‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g y)
      rw [inv_mul_le_iff₀ hMpos, mul_one]; linarith
    have hhsupp : ∀ y : K, u < ℓ y.val → h y = 0 := fun y hy ↦ by
      change M⁻¹ * g y = 0; rw [hgsupp y hy, mul_zero]
    have hνh_nonneg : 0 ≤ ν.val h := ν.property.1 h hh0
    have hνh_le_one : ν.val h ≤ 1 := by
      simpa [ν.property.2] using ContinuousMap.probStateSet_monotone ν.property hh1
    suffices hνh0 : ν.val h = 0 by
      have hval : ν.val h = M⁻¹ * ν.val g := map_smul ν.val M⁻¹ g
      rw [hνh0] at hval
      exact (mul_eq_zero.1 hval.symm).resolve_left (inv_ne_zero hMpos.ne')
    by_contra hνh_ne
    have hνh_pos : 0 < ν.val h := lt_of_le_of_ne hνh_nonneg (Ne.symm hνh_ne)
    by_cases hνh_eq1 : ν.val h = 1
    · have hℓ_bound : ∀ y : K, ℓ y.val ≤ u + (‖ℓ.restrictContinuousMap K‖ + |u|) * (1 - h y) := by
        intro y
        by_cases hy : u < ℓ y.val
        · rw [hhsupp y hy, sub_zero, mul_one]
          have h1 : ℓ y.val ≤ ‖ℓ.restrictContinuousMap K‖ := by
            have := ContinuousMap.norm_coe_le_norm (ℓ.restrictContinuousMap K) y
            rw [Real.norm_eq_abs, ContinuousLinearMap.restrictContinuousMap_apply] at this
            exact (le_abs_self _).trans this
          linarith [neg_le_abs u]
        · push Not at hy
          have h3 : 0 ≤ (‖ℓ.restrictContinuousMap K‖ + |u|) * (1 - h y) :=
            mul_nonneg (by positivity) (sub_nonneg.2 (hh1 y))
          linarith
      let rhs : C(K, ℝ) := u • (1 : C(K, ℝ)) +
        (‖ℓ.restrictContinuousMap K‖ + |u|) • ((1 : C(K, ℝ)) - h)
      have hle : ℓ.restrictContinuousMap K ≤ rhs := fun y ↦ by
        change (ℓ.restrictContinuousMap K) y ≤
          u * 1 + (‖ℓ.restrictContinuousMap K‖ + |u|) * (1 - h y)
        rw [ContinuousLinearMap.restrictContinuousMap_apply, mul_one]
        exact hℓ_bound y
      have hνle := ContinuousMap.probStateSet_monotone ν.property hle
      have hrhs : ν.val rhs = u := by simp [rhs, map_add, map_sub, map_smul, ν.property.2, hνh_eq1]
      rw [← hbar_apply ℓ, hrhs] at hνle
      linarith
    · set t : ℝ := ν.val h
      have ht0 : 0 < t := hνh_pos
      have ht1 : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne hνh_le_one hνh_eq1)
      let Λ₁ : C(K, ℝ) →ₚ[ℝ] ℝ :=
        { toFun f := t⁻¹ * ν.val (h * f)
          map_add' f₁ f₂ := by rw [mul_add, map_add, mul_add]
          map_smul' c f := by
            change t⁻¹ * ν.val (h * (c • f)) = c * (t⁻¹ * ν.val (h * f))
            rw [mul_smul_comm, map_smul, smul_eq_mul]; ring
          monotone' f₁ f₂ hle := mul_le_mul_of_nonneg_left
            (ContinuousMap.probStateSet_monotone ν.property fun y ↦
              mul_le_mul_of_nonneg_left (hle y) (hh0 y)) (inv_nonneg.2 ht0.le) }
      let Λ₂ : C(K, ℝ) →ₚ[ℝ] ℝ :=
        { toFun f := (1 - t)⁻¹ * ν.val ((1 - h) * f)
          map_add' f₁ f₂ := by rw [mul_add, map_add, mul_add]
          map_smul' c f := by
            change (1 - t)⁻¹ * ν.val ((1 - h) * (c • f)) = c * ((1 - t)⁻¹ * ν.val ((1 - h) * f))
            rw [mul_smul_comm, map_smul, smul_eq_mul]; ring
          monotone' f₁ f₂ hle := mul_le_mul_of_nonneg_left
            (ContinuousMap.probStateSet_monotone ν.property fun y ↦
              mul_le_mul_of_nonneg_left (hle y) (sub_nonneg.2 (hh1 y))) (inv_nonneg.2 ht1.le) }
      have hΛ₁1 : Λ₁ 1 = 1 := by
        change t⁻¹ * ν.val (h * 1) = 1; rw [mul_one]; exact inv_mul_cancel₀ ht0.ne'
      have hΛ₂1 : Λ₂ 1 = 1 := by
        change (1 - t)⁻¹ * ν.val ((1 - h) * 1) = 1
        rw [mul_one, map_sub, ν.property.2]; exact inv_mul_cancel₀ ht1.ne'
      let x₁ : E := Λ₁.stateBarycenter hKne hKcomp hKconv hΛ₁1
      let x₂ : E := Λ₂.stateBarycenter hKne hKcomp hKconv hΛ₂1
      have hcomb : t • x₁ + (1 - t) • x₂ = e := by
        refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun φ ↦ ?_
        rw [map_add, map_smul, map_smul,
          Λ₁.apply_stateBarycenter hKne hKcomp hKconv hΛ₁1 φ,
          Λ₂.apply_stateBarycenter hKne hKcomp hKconv hΛ₂1 φ, hbar_apply φ]
        change t * (t⁻¹ * ν.val (h * φ.restrictContinuousMap K)) +
          (1 - t) * ((1 - t)⁻¹ * ν.val ((1 - h) * φ.restrictContinuousMap K)) =
            ν.val (φ.restrictContinuousMap K)
        rw [mul_inv_cancel_left₀ ht0.ne', mul_inv_cancel_left₀ ht1.ne', ← map_add, ← add_mul,
          add_sub_cancel, one_mul]
      have hx₁_eq : x₁ = e := he.2 (Λ₁.stateBarycenter_mem hKne hKcomp hKconv hΛ₁1)
        (Λ₂.stateBarycenter_mem hKne hKcomp hKconv hΛ₂1) ⟨t, 1 - t, ht0, ht1, by ring, hcomb⟩
      have hℓx₁ : ℓ x₁ ≤ u := by
        rw [Λ₁.apply_stateBarycenter hKne hKcomp hKconv hΛ₁1 ℓ]
        change t⁻¹ * ν.val (h * ℓ.restrictContinuousMap K) ≤ u
        have hpt : h * ℓ.restrictContinuousMap K ≤ u • h := fun y ↦ by
          change h y * (ℓ.restrictContinuousMap K) y ≤ u * h y
          rw [ContinuousLinearMap.restrictContinuousMap_apply]
          by_cases hy : u < ℓ y.val
          · rw [hhsupp y hy, zero_mul, mul_zero]
          · push Not at hy; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy (hh0 y)
        have hmon := ContinuousMap.probStateSet_monotone ν.property hpt
        rw [map_smul, smul_eq_mul] at hmon
        calc t⁻¹ * ν.val (h * ℓ.restrictContinuousMap K)
            ≤ t⁻¹ * (u * t) := mul_le_mul_of_nonneg_left hmon (inv_nonneg.2 ht0.le)
          _ = u := by field_simp [ht0.ne']
      rw [hx₁_eq] at hℓx₁; linarith
  refine Subtype.ext (DFunLike.ext _ _ fun f ↦ ?_)
  suffices hε : ∀ ε > 0, |ν.val f - f ⟨e, extremePoints_subset he⟩| ≤ ε by
    have h0 : |ν.val f - f ⟨e, extremePoints_subset he⟩| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε' ↦ by simpa using hε ε hε') (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  intro ε hε
  let g : C(K, ℝ) := ⟨fun y ↦ max (|f y - f ⟨e, extremePoints_subset he⟩| - ε) 0,
    ((f.continuous.sub continuous_const).abs.sub continuous_const).max continuous_const⟩
  let S : Set K := {y : K | ε ≤ |f y - f ⟨e, extremePoints_subset he⟩|}
  have hS_comp : IsCompact S :=
    (isClosed_le continuous_const (f.continuous.sub continuous_const).abs).isCompact
  have he_not_S : ⟨e, extremePoints_subset he⟩ ∉ S := by simp [S, hε]
  have hcover : ∀ y ∈ S, ∃ (ℓ : StrongDual ℝ E) (u : ℝ), u < ℓ e ∧ ℓ y.val < u := by
    intro y hy
    have hne : y.val ≠ e := fun h ↦ he_not_S (by rwa [show y = ⟨e, extremePoints_subset he⟩ from
      Subtype.ext h] at hy)
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne.symm)
    rw [map_sub] at hℓ
    rcases lt_or_gt_of_ne (sub_ne_zero.1 hℓ) with hlt | hgt
    · refine ⟨-ℓ, (-ℓ e + -ℓ y.val) / 2, ?_, ?_⟩ <;> simp <;> linarith
    · refine ⟨ℓ, (ℓ e + ℓ y.val) / 2, ?_, ?_⟩ <;> linarith
  choose ℓ u hu_e hu_y using hcover
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover
    (fun y : S ↦ {z : K | ℓ y.val y.property z.val < u y.val y.property})
    (fun y ↦ isOpen_lt ((ℓ y.val y.property).continuous.comp continuous_subtypeVal)
        continuous_const)
    (fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, hu_y y hy⟩)
  let φ : S → C(K, ℝ) := fun i ↦
    ⟨fun z ↦ max (u i.val i.property - ℓ i.val i.property z.val) 0,
      (continuous_const.sub ((ℓ i.val i.property).continuous.comp continuous_subtypeVal)).max
        continuous_const⟩
  have hφ_pos : ∀ z ∈ S, 0 < ∑ i ∈ F, φ i z := fun z hz ↦ by
    obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.1 (hF hz)
    exact Finset.sum_pos' (fun j _ ↦ le_max_right _ _) ⟨i, hiF, lt_max_of_lt_left (sub_pos.2 hzi)⟩
  have hνg : ν.val g = 0 := by
    by_cases hSne : S.Nonempty
    · have hsum_cont : Continuous (fun z : K ↦ ∑ i ∈ F, φ i z) :=
        (∑ i ∈ F, φ i).continuous.congr fun z ↦ by simp
      obtain ⟨z₀, hz₀S, hz₀_min⟩ := hS_comp.exists_isMinOn hSne hsum_cont.continuousOn
      set δ : ℝ := ∑ i ∈ F, φ i z₀
      have hδpos : 0 < δ := hφ_pos z₀ hz₀S
      have hdom : g ≤ (‖g‖ / δ) • ∑ i ∈ F, φ i := by
        intro z
        change g z ≤ (‖g‖ / δ) * (∑ i ∈ F, φ i) z
        rw [show (∑ i ∈ F, φ i) z = ∑ i ∈ F, φ i z by simp]
        by_cases hzS : z ∈ S
        · have hgz : g z ≤ ‖g‖ := (le_abs_self _).trans
            (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g z)
          calc g z ≤ ‖g‖ := hgz
            _ = (‖g‖ / δ) * δ := by field_simp [hδpos.ne']
            _ ≤ (‖g‖ / δ) * ∑ i ∈ F, φ i z :=
                mul_le_mul_of_nonneg_left (hz₀_min hzS) (div_nonneg (norm_nonneg g) hδpos.le)
        · rw [show g z = 0 from max_eq_right
            (by linarith [not_le.1 (show ¬ ε ≤ |f z - f ⟨e, extremePoints_subset he⟩| from hzS)])]
          exact mul_nonneg (div_nonneg (norm_nonneg g) hδpos.le)
            (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)
      have hνφ : ∀ i ∈ F, ν.val (φ i) = 0 := fun i _ ↦
        hzero_outside_halfspace (ℓ i.val i.property) (u i.val i.property) (hu_e i.val i.property)
            (φ i)
          (fun z ↦ le_max_right _ _) fun z hz ↦ max_eq_right (by linarith)
      have hsum0 : ν.val ((‖g‖ / δ) • ∑ i ∈ F, φ i) = 0 := by
        rw [map_smul, map_sum, Finset.sum_eq_zero hνφ, smul_zero]
      exact le_antisymm (hsum0 ▸ ContinuousMap.probStateSet_monotone ν.property hdom)
        (ν.property.1 g fun y ↦ le_max_right _ _)
    · have hg_zero : g = 0 := by
        ext z
        have hz : ¬ ε ≤ |f z - f ⟨e, extremePoints_subset he⟩| := fun h ↦ hSne ⟨z, h⟩
        exact max_eq_right (by linarith [not_le.1 hz])
      rw [hg_zero, map_zero]
  have hbound_hi : f - f ⟨e, extremePoints_subset he⟩ • (1 : C(K, ℝ)) ≤
      g + ε • (1 : C(K, ℝ)) := fun y ↦ by
    change f y - f ⟨e, extremePoints_subset he⟩ * 1 ≤
      max (|f y - f ⟨e, extremePoints_subset he⟩| - ε) 0 + ε * 1
    linarith [le_abs_self (f y - f ⟨e, extremePoints_subset he⟩),
      le_max_left (|f y - f ⟨e, extremePoints_subset he⟩| - ε) 0]
  have hbound_lo : -(g + ε • (1 : C(K, ℝ))) ≤
      f - f ⟨e, extremePoints_subset he⟩ • (1 : C(K, ℝ)) := fun y ↦ by
    change -(max (|f y - f ⟨e, extremePoints_subset he⟩| - ε) 0 + ε * 1) ≤
      f y - f ⟨e, extremePoints_subset he⟩ * 1
    linarith [neg_abs_le (f y - f ⟨e, extremePoints_subset he⟩),
      le_max_left (|f y - f ⟨e, extremePoints_subset he⟩| - ε) 0]
  have hhi := ContinuousMap.probStateSet_monotone ν.property hbound_hi
  have hlo := ContinuousMap.probStateSet_monotone ν.property hbound_lo
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, ν.property.2, mul_one, hνg, zero_add]
    at hhi hlo
  exact abs_le.2 ⟨hlo, hhi⟩

/-- Invariance of `closure (K₀.extremePoints ℝ)` under the weak-$*$ action when `K₀` is
`G`-invariant. -/
private lemma weakDualSMul_mem_closure_extremePoints
    {G Z : Type*} [Group G] [TopologicalSpace Z] [CompactSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z] {K₀ : Set (WeakDual ℝ C(Z, ℝ))}
    (hK₀inv : ∀ g : G, ContinuousMap.weakDualSMul g '' K₀ ⊆ K₀) (g : G)
    {x : WeakDual ℝ C(Z, ℝ)} (hx : x ∈ closure (K₀.extremePoints ℝ)) :
    ContinuousMap.weakDualSMul g x ∈ closure (K₀.extremePoints ℝ) := by
  have hext : ContinuousMap.weakDualSMul g '' (K₀.extremePoints ℝ) ⊆ K₀.extremePoints ℝ := by
    rintro _ ⟨e, he, rfl⟩
    refine ⟨hK₀inv g ⟨e, extremePoints_subset he, rfl⟩, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb' : a • ContinuousMap.weakDualSMul g⁻¹ x₁ +
        b • ContinuousMap.weakDualSMul g⁻¹ x₂ = e := by
      rw [← ContinuousMap.weakDualSMul_smul_real, ← ContinuousMap.weakDualSMul_smul_real,
        ← ContinuousMap.weakDualSMul_add, hcomb, ← ContinuousMap.weakDualSMul_mul,
        inv_mul_cancel, ContinuousMap.weakDualSMul_one]
    have h1 := he.2 (hK₀inv g⁻¹ ⟨x₁, hx₁, rfl⟩) (hK₀inv g⁻¹ ⟨x₂, hx₂, rfl⟩)
      ⟨a, b, ha, hb, hab, hcomb'⟩
    calc x₁ = ContinuousMap.weakDualSMul g (ContinuousMap.weakDualSMul g⁻¹ x₁) := by
          rw [← ContinuousMap.weakDualSMul_mul, mul_inv_cancel, ContinuousMap.weakDualSMul_one]
      _ = ContinuousMap.weakDualSMul g e := by rw [h1]
  exact (closure_mono hext) (image_closure_subset_closure_image
    (ContinuousMap.continuous_weakDualSMul g) ⟨x, hx, rfl⟩)

/-- Minimal nonempty compact convex `G`-invariant subset `K₀ ⊆ probStateSet Z` yields a
`G`-boundary on `X = closure (K₀.extremePoints ℝ)`. -/
private theorem isBoundaryAction_closure_extremePoints_of_minimal_convex
    {G Z : Type*} [Group G] [TopologicalSpace Z] [CompactSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z]
    {K₀ : Set (WeakDual ℝ C(Z, ℝ))} (hK₀sub : K₀ ⊆ ContinuousMap.probStateSet Z)
    (hK₀ne : K₀.Nonempty) (hK₀cl : IsClosed K₀) (hK₀conv : Convex ℝ K₀)
    (hK₀inv : ∀ g : G, ContinuousMap.weakDualSMul g '' K₀ ⊆ K₀)
    (hK₀min : ∀ L ⊆ K₀, L.Nonempty → IsClosed L → Convex ℝ L →
      (∀ g : G, ContinuousMap.weakDualSMul g '' L ⊆ L) → L = K₀) :
    let X : Type _ := closure (K₀.extremePoints ℝ)
    let actX : MulAction G X :=
      { smul g x := ⟨ContinuousMap.weakDualSMul g x.val,
          weakDualSMul_mem_closure_extremePoints hK₀inv g x.property⟩
        one_smul x := Subtype.ext (ContinuousMap.weakDualSMul_one x.val)
        mul_smul g h x := Subtype.ext (ContinuousMap.weakDualSMul_mul g h x.val) }
    have hK₀comp : IsCompact K₀ :=
      ContinuousMap.isCompact_probStateSet.of_isClosed_subset hK₀cl hK₀sub
    have hXsub : closure (K₀.extremePoints ℝ) ⊆ K₀ := closure_minimal extremePoints_subset hK₀cl
    have _ : CompactSpace X :=
      isCompact_iff_compactSpace.mp (hK₀comp.of_isClosed_subset isClosed_closure hXsub)
    have _ : @ContinuousConstSMul G X _ actX.toSMul :=
      ⟨fun g ↦ continuous_induced_rng.2
        ((ContinuousMap.continuous_weakDualSMul g).comp continuous_subtypeVal)⟩
    @MulAction.IsBoundaryAction G X _ _ _ actX _ := by
  intro X actX hK₀comp hXsub _ _
  let _ : MulAction G X := actX
  have hXne : Nonempty X := by
    obtain ⟨e, he⟩ := hK₀comp.extremePoints_nonempty hK₀ne
    exact ⟨⟨e, subset_closure he⟩⟩
  refine ⟨hXne, fun ν y ↦ ?_⟩
  let ι : C(X, K₀) :=
      ⟨fun x ↦ ⟨x.val, hXsub x.property⟩, continuous_induced_rng.2 continuous_subtypeVal⟩
  have hι_inj : Function.Injective ι := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (Subtype.val : K₀ → _) h)
  have _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀comp
  let β : ContinuousMap.ProbState X → WeakDual ℝ C(Z, ℝ) := fun μ ↦
    (ContinuousMap.ProbState.map ι μ).toPositiveLinearMap.stateBarycenter hK₀ne hK₀comp hK₀conv
      (ContinuousMap.ProbState.map ι μ).property.2
  have hβ_mem : ∀ μ : ContinuousMap.ProbState X, β μ ∈ K₀ := fun μ ↦
    (ContinuousMap.ProbState.map ι μ).toPositiveLinearMap.stateBarycenter_mem hK₀ne hK₀comp
      hK₀conv (ContinuousMap.ProbState.map ι μ).property.2
  have hβ_eval : ∀ (μ : ContinuousMap.ProbState X) (ℓ : StrongDual ℝ (WeakDual ℝ C(Z, ℝ))),
      ℓ (β μ) = μ.val ((ℓ.restrictContinuousMap K₀).comp ι) := fun μ ℓ ↦
    (ContinuousMap.ProbState.map ι μ).toPositiveLinearMap.apply_stateBarycenter hK₀ne hK₀comp
      hK₀conv (ContinuousMap.ProbState.map ι μ).property.2 ℓ
  have hβ_cont : Continuous β := by
    refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
    let ℓ : StrongDual ℝ (WeakDual ℝ C(Z, ℝ)) :=
      { toFun := fun φ ↦ φ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := WeakDual.continuous_eval (𝕜 := ℝ) continuous_id f }
    have heq : (fun μ ↦ β μ f) = fun μ ↦ μ.val ((ℓ.restrictContinuousMap K₀).comp ι) := by
      ext μ; exact hβ_eval μ ℓ
    rw [heq]
    exact WeakDual.continuous_eval (𝕜 := ℝ) continuous_subtypeVal
      ((ℓ.restrictContinuousMap K₀).comp ι)
  have hβ_smul : ∀ (g : G) (μ : ContinuousMap.ProbState X),
      β (g • μ) = ContinuousMap.weakDualSMul g (β μ) := fun g μ ↦ by
    refine SeparatingDual.eq_iff_forall_dual_eq (R := ℝ).2 fun ℓ ↦ ?_
    rw [hβ_eval (g • μ) ℓ]
    let ℓg : StrongDual ℝ (WeakDual ℝ C(Z, ℝ)) := ℓ.comp (ContinuousMap.weakDualSMulCLM g)
    have hcomp : ((ℓ.restrictContinuousMap K₀).comp ι).comp ⟨(g • ·), continuous_const_smul g⟩ =
        (ℓg.restrictContinuousMap K₀).comp ι := by
      ext x
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousLinearMap.restrictContinuousMap_apply, ℓg, ContinuousLinearMap.comp_apply,
        ContinuousMap.weakDualSMulCLM_apply, ι]
      rfl
    rw [ContinuousMap.probState_smul_apply, hcomp, ← hβ_eval μ ℓg]; rfl
  let O : Set (ContinuousMap.ProbState X) := closure (MulAction.orbit G ν)
  have hO_comp : IsCompact O := isClosed_closure.isCompact
  let C : Set (WeakDual ℝ C(Z, ℝ)) := closure (convexHull ℝ (β '' O))
  have hC_sub : C ⊆ K₀ := closure_minimal
    (convexHull_min (by rintro _ ⟨μ, -, rfl⟩; exact hβ_mem μ) hK₀conv) hK₀cl
  have hC_ne : C.Nonempty := ⟨β ν, subset_closure (subset_convexHull ℝ _
    ⟨ν, subset_closure (MulAction.mem_orbit_self ν), rfl⟩)⟩
  have hC_inv : ∀ g : G, ContinuousMap.weakDualSMul g '' C ⊆ C := fun g ↦ by
    have h1 : ContinuousMap.weakDualSMul g '' (β '' O) ⊆ β '' O := by
      rintro _ ⟨_, ⟨μ, hμO, rfl⟩, rfl⟩
      exact ⟨g • μ, smul_closure_orbit_subset g ν ⟨μ, hμO, rfl⟩, hβ_smul g μ⟩
    have h2 : ContinuousMap.weakDualSMul g '' convexHull ℝ (β '' O) ⊆ convexHull ℝ (β '' O) := by
      have himg : ContinuousMap.weakDualSMul g '' convexHull ℝ (β '' O) =
          convexHull ℝ (ContinuousMap.weakDualSMul g '' (β '' O)) :=
        (ContinuousMap.weakDualSMulCLM g).toLinearMap.image_convexHull (β '' O)
      rw [himg]
      exact convexHull_mono h1
    exact (image_closure_subset_closure_image (ContinuousMap.continuous_weakDualSMul g)).trans
      (closure_mono h2)
  have hC_eq : C = K₀ :=
    hK₀min C hC_sub hC_ne isClosed_closure (convex_convexHull ℝ _).closure hC_inv
  have hβO_cl : IsClosed (β '' O) := (hO_comp.image hβ_cont).isClosed
  have hext_sub : K₀.extremePoints ℝ ⊆ β '' O := by
    have hC_comp : IsCompact C := hK₀comp.of_isClosed_subset isClosed_closure hC_sub
    have hsubC : C.extremePoints ℝ ⊆ β '' O :=
      (TauCeti.extremePoints_closure_convexHull_subset_closure hC_comp).trans hβO_cl.closure_eq.le
    intro e he
    exact hsubC (hC_eq.symm ▸ he)
  have hdirac_ext : ∀ e : WeakDual ℝ C(Z, ℝ), (he : e ∈ K₀.extremePoints ℝ) →
      ContinuousMap.diracState (⟨e, subset_closure he⟩ : X) ∈ O := fun e he ↦ by
    obtain ⟨μ, hμO, hβμ⟩ := hext_sub he
    have hmap_eq : ContinuousMap.ProbState.map ι μ =
        ContinuousMap.diracState (ι ⟨e, subset_closure he⟩) :=
      probState_eq_diracState_of_stateBarycenter_mem_extremePoints hK₀ne hK₀comp hK₀conv he
        (ContinuousMap.ProbState.map ι μ) hβμ
    rwa [← ContinuousMap.ProbState.eq_diracState_of_map_eq_diracState hι_inj hmap_eq]
  have hpre : IsClosed ((ContinuousMap.diracState (X := X)) ⁻¹' O) :=
    isClosed_closure.preimage ContinuousMap.continuous_diracState
  have hdense : Dense {x : X | x.val ∈ K₀.extremePoints ℝ} := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x; rw [mem_closure_iff]; intro U hUo hxU
    obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.1 hUo
    subst hVU
    obtain ⟨e, heV, heExt⟩ := mem_closure_iff.1 x.property V hVo hxU
    exact ⟨⟨e, subset_closure heExt⟩, heV, heExt⟩
  have hall : (Set.univ : Set X) ⊆ (ContinuousMap.diracState (X := X)) ⁻¹' O := by
    rw [← hdense.closure_eq]
    exact closure_minimal (fun x hx ↦ hdirac_ext x.val hx) hpre
  exact hall (Set.mem_univ y)

/-- Existence of a minimal nonempty weak-$*$ closed convex `G`-invariant subset of `probStateSet Z`
via Zorn's lemma and compactness. -/
private theorem exists_minimal_closed_convex_invariant_probStateSet
    {G Z : Type*} [Group G] [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [MulAction G Z] [ContinuousConstSMul G Z] :
    ∃ K₀ ⊆ ContinuousMap.probStateSet Z, K₀.Nonempty ∧ IsClosed K₀ ∧ Convex ℝ K₀ ∧
      (∀ g : G, ContinuousMap.weakDualSMul g '' K₀ ⊆ K₀) ∧
      ∀ L ⊆ K₀, L.Nonempty → IsClosed L → Convex ℝ L →
        (∀ g : G, ContinuousMap.weakDualSMul g '' L ⊆ L) → L = K₀ := by
  let S : Set (Set (WeakDual ℝ C(Z, ℝ))) :=
    {L | L ⊆ ContinuousMap.probStateSet Z ∧ L.Nonempty ∧ IsClosed L ∧ Convex ℝ L ∧
      ∀ g : G, ContinuousMap.weakDualSMul g '' L ⊆ L}
  have htop : ContinuousMap.probStateSet Z ∈ S :=
    ⟨Set.Subset.rfl, ContinuousMap.nonempty_probStateSet, ContinuousMap.isClosed_probStateSet,
      ContinuousMap.convex_probStateSet, fun g ↦ by
        rintro _ ⟨Λ, hΛ, rfl⟩; exact ContinuousMap.weakDualSMul_mem_probStateSet g hΛ⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have _ : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set (WeakDual ℝ C(Z, ℝ)))) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Set.Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Set.Subset.rfl⟩
    have hne : (⋂ s : c, (s : Set (WeakDual ℝ C(Z, ℝ)))).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ s.val) hdir (fun s ↦ (hcS s.property).2.1)
        (fun s ↦ ContinuousMap.isCompact_probStateSet.of_isClosed_subset
          (hcS s.property).2.2.1 (hcS s.property).1)
        (fun s ↦ (hcS s.property).2.2.1)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(Set.biInter_subset_of_mem hs₀).trans (hcS hs₀).1,
      by rwa [Set.biInter_eq_iInter], isClosed_biInter fun s hs ↦ (hcS hs).2.2.1,
      convex_iInter fun s ↦ convex_iInter fun hs ↦ (hcS hs).2.2.2.1, fun g ↦ ?_⟩,
      fun s hs ↦ Set.biInter_subset_of_mem hs⟩
    rintro _ ⟨Λ, hΛ, rfl⟩
    rw [Set.mem_iInter₂] at hΛ ⊢
    exact fun s hs ↦ (hcS hs).2.2.2.2 g ⟨Λ, hΛ s hs, rfl⟩
  obtain ⟨K₀, hK₀sub, hK₀min⟩ := zorn_superset_nonempty S hzorn (ContinuousMap.probStateSet Z) htop
  rcases hK₀min.prop with ⟨_, hKne, hKcl, hKconv, hKinv⟩
  refine ⟨K₀, hK₀sub, hKne, hKcl, hKconv, hKinv, fun L hLK hLne hLcl hLconv hLinv ↦ ?_⟩
  exact Set.Subset.antisymm hLK
    (hK₀min.le_of_le ⟨hLK.trans hK₀sub, hLne, hLcl, hLconv, hLinv⟩ hLK)

/-- If `N` is a non-amenable subgroup of a discrete group `G`, there exists a finite family
`(n_i, f_i)` (`i : Fin k`) with `n_i ∈ N` and `f_i : G →ᵇ ℝ` such that no mean on `G` satisfies
`m (L_{n_i} f_i) = m f_i` for all `i`. -/
private theorem exists_finset_no_mean_invariant_of_not_hasFoelnerSets
    {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {N : Subgroup G} (hN : ¬ TauCeti.HasFoelnerSets N) :
    ∃ (k : ℕ) (n : Fin k → N) (f : Fin k → (G →ᵇ ℝ)),
      ∀ m : TauCeti.Mean G, ∃ i : Fin k,
        m (TauCeti.UCB.leftTranslation (n i : G) ((TauCeti.UCB.discreteAlgEquiv G).symm (f i))) ≠
          m ((TauCeti.UCB.discreteAlgEquiv G).symm (f i)) := by
  have hN_not_amen : ¬ TauCeti.Amenable N := fun h ↦
    hN (TauCeti.amenable_iff_hasFoelnerSets.1 h)
  have hno : ¬ ∃ m : TauCeti.Mean G, ∀ (a : N) (f : TauCeti.UCB G),
      m (TauCeti.UCB.leftTranslation (a : G) f) = m f := by
    rintro ⟨m, hm⟩
    obtain ⟨T, hT, -⟩ := N.exists_isComplement_right 1
    let r : G → N := fun x ↦ (hT.equiv x).1
    have hr : ∀ (a : N) (x : G), r ((a : G) * x) = a * r x := fun a x ↦ by
      simp [r, hT.equiv_mul_left_of_mem a.property]
    have hinv : (m.mapOfDiscrete r).IsLeftInvariant := by
      rw [TauCeti.Mean.isLeftInvariant_iff]
      intro a f
      rw [TauCeti.Mean.mapOfDiscrete_apply, TauCeti.Mean.mapOfDiscrete_apply,
        TauCeti.UCB.compRightAlgHomOfDiscrete_leftTranslation N.subtype hr]
      exact hm a _
    exact hN_not_amen ⟨⟨m.mapOfDiscrete r, hinv⟩⟩
  have hfin : ∃ s : Finset (N × TauCeti.UCB G),
      ∀ m : TauCeti.Mean G, ∃ p ∈ s,
        m (TauCeti.UCB.leftTranslation (p.1 : G) p.2) ≠ m p.2 := by
    by_contra hall
    push Not at hall
    obtain ⟨m, -, hm⟩ := isCompact_univ.inter_iInter_nonempty
      (fun p : N × TauCeti.UCB G ↦
        {m : TauCeti.Mean G | m (TauCeti.UCB.leftTranslation (p.1 : G) p.2) = m p.2})
      (fun p ↦ TauCeti.Mean.isClosed_setOf_apply_leftTranslation_eq (p.1 : G) p.2)
      (fun s ↦ let ⟨m, hm⟩ := hall s; ⟨m, trivial, Set.mem_iInter₂.2 hm⟩)
    exact hno ⟨m, fun a f ↦ Set.mem_iInter.1 hm (a, f)⟩
  rcases hfin with ⟨s, hs⟩
  classical
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i ↦ (e i).val.1,
    fun i ↦ TauCeti.UCB.discreteAlgEquiv G (e i).val.2, fun m ↦ ?_⟩
  obtain ⟨p, hps, hne⟩ := hs m
  refine ⟨e.symm ⟨p, hps⟩, ?_⟩
  have hsymm : (TauCeti.UCB.discreteAlgEquiv G).symm
      (TauCeti.UCB.discreteAlgEquiv G (e (e.symm ⟨p, hps⟩)).val.2) = p.2 := by
    rw [e.apply_symm_apply, AlgEquiv.symm_apply_apply]
  have hfst : ((e (e.symm ⟨p, hps⟩)).val.1 : G) = (p.1 : G) := by rw [e.apply_symm_apply]
  rw [hsymm, hfst]
  exact hne

/-- Shared core of Furman's separation theorem: given `s ∉ Group.amenableRadical G`, builds a
compact Hausdorff `G`-boundary `X : Type u` moving `s` that is metrizable whenever `Countable G`. -/
private theorem exists_boundary_core {G : Type u} [Group G] {s : G}
    (hs : s ∉ Group.amenableRadical G) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
      MulAction.IsBoundaryAction G X ∧ (∃ x : X, s • x ≠ x) ∧
      (Countable G → TopologicalSpace.MetrizableSpace X) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let N : Subgroup G := Subgroup.normalClosure ({s} : Set G)
  have hN_not_foelner : ¬ TauCeti.HasFoelnerSets N := fun hF ↦
    hs (Group.le_amenableRadical_of_normal_of_hasFoelnerSets hF (Subgroup.subset_normalClosure rfl))
  obtain ⟨k, n, f, hno_mean⟩ :=
    exists_finset_no_mean_invariant_of_not_hasFoelnerSets hN_not_foelner
  let M : ℝ := (∑ i : Fin k, ‖f i‖) + 1
  have hM : ∀ (i : Fin k) (x : G), f i x ∈ Set.Icc (-M) M := fun i x ↦ by
    have h1 : |f i x| ≤ ‖f i‖ := by simpa [Real.norm_eq_abs] using (f i).norm_coe_le_norm x
    have h2 : ‖f i‖ ≤ ∑ j : Fin k, ‖f j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)
    exact abs_le.1 (h1.trans (h2.trans (by linarith)))
  let I : Type := Set.Icc (-M) M
  let Ω : Type u := G × Fin k → I
  let Φ : G → Ω := fun x p ↦ ⟨f p.2 (p.1⁻¹ * x), hM p.2 (p.1⁻¹ * x)⟩
  let shift : G → Ω → Ω := fun h ω p ↦ ω (h⁻¹ * p.1, p.2)
  have hshift_cont : ∀ h : G, Continuous (shift h) := fun h ↦
    continuous_pi fun p ↦ continuous_apply (h⁻¹ * p.1, p.2)
  have hshift_one : ∀ ω : Ω, shift 1 ω = ω := fun ω ↦ by ext p; simp [shift]
  have hshift_mul : ∀ (g h : G) (ω : Ω), shift (g * h) ω = shift g (shift h ω) := fun g h ω ↦ by
    ext p; simp [shift, mul_inv_rev, mul_assoc]
  have hΦ_equiv : ∀ (h x : G), shift h (Φ x) = Φ (h * x) := fun h x ↦ by
    ext p; simp [shift, Φ, mul_assoc]
  let Z : Type u := closure (Set.range Φ)
  have hZinv : ∀ h : G, shift h '' closure (Set.range Φ) ⊆ closure (Set.range Φ) := fun h ↦
    (image_closure_subset_closure_image (hshift_cont h)).trans <| closure_mono <| by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨h * x, (hΦ_equiv h x).symm⟩
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have _ : Nonempty Z := ⟨⟨Φ 1, subset_closure ⟨1, rfl⟩⟩⟩
  let actZ : MulAction G Z :=
    { smul h z := ⟨shift h z.val, hZinv h ⟨z.val, z.property, rfl⟩⟩
      one_smul z := Subtype.ext (hshift_one z.val)
      mul_smul g h z := Subtype.ext (hshift_mul g h z.val) }
  have _ : @ContinuousConstSMul G Z _ actZ.toSMul :=
    ⟨fun h ↦ continuous_induced_rng.2 ((hshift_cont h).comp continuous_subtypeVal)⟩
  have hno_state : ∀ ν : ContinuousMap.ProbState Z,
      ∃ a : N, ContinuousMap.weakDualSMul (G := G) (a : G) ν.val ≠ ν.val := by
    intro ν
    by_contra hall
    push Not at hall
    let ΦZ : G → Z := fun x ↦ ⟨Φ x, subset_closure ⟨x, rfl⟩⟩
    let ι : C(Z, ℝ) →ₗ[ℝ] (G →ᵇ ℝ) :=
      { toFun := fun ψ ↦ (BoundedContinuousFunction.mkOfCompact ψ).compContinuous
          ⟨ΦZ, continuous_of_discreteTopology⟩
        map_add' := fun _ _ ↦ by ext x; rfl
        map_smul' := fun _ _ ↦ by ext x; rfl }
    have hι_norm : ∀ ψ : C(Z, ℝ), ‖ι ψ‖ = ‖ψ‖ := fun ψ ↦ by
      refine le_antisymm ?_ ?_
      · rw [BoundedContinuousFunction.norm_le (norm_nonneg ψ)]
        intro x; exact ContinuousMap.norm_coe_le_norm ψ (ΦZ x)
      · rw [ContinuousMap.norm_le _ (norm_nonneg (ι ψ))]
        intro z
        have hdense : DenseRange ΦZ := by
          rw [denseRange_iff_closure_range]
          refine Set.eq_univ_of_forall fun w ↦ mem_closure_iff.2 fun U hUo hwU ↦ ?_
          obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.1 hUo
          subst hVU
          obtain ⟨_, hV, ⟨x, rfl⟩⟩ := mem_closure_iff.1 w.property V hVo hwU
          exact ⟨ΦZ x, hV, ⟨x, rfl⟩⟩
        have hcl : IsClosed {w : Z | ‖ψ w‖ ≤ ‖ι ψ‖} :=
          isClosed_le (continuous_norm.comp ψ.continuous) continuous_const
        have hsub : Set.range ΦZ ⊆ {w : Z | ‖ψ w‖ ≤ ‖ι ψ‖} := by
          rintro _ ⟨x, rfl⟩; exact (ι ψ).norm_coe_le_norm x
        exact closure_minimal hsub hcl (by rw [hdense.closure_eq]; trivial)
    have hι_inj : Function.Injective ι := fun ψ₁ ψ₂ h ↦
      sub_eq_zero.1 (norm_eq_zero.1 (by rw [← hι_norm, map_sub, h, sub_self, norm_zero]))
    let p : Submodule ℝ (G →ᵇ ℝ) := LinearMap.range ι
    let eι : C(Z, ℝ) ≃ₗ[ℝ] p := LinearEquiv.ofInjective ι hι_inj
    let Λ₀ : (G →ᵇ ℝ) →ₗ.[ℝ] ℝ :=
      ⟨p, (WeakDual.toStrongDual ν.val).toLinearMap.comp eι.symm.toLinearMap⟩
    have hΛ₀_le : ∀ u : Λ₀.domain, Λ₀ u ≤ ‖(u : G →ᵇ ℝ)‖ := fun u ↦ by
      have hu : ι (eι.symm u) = u.val := congrArg Subtype.val (eι.apply_symm_apply u)
      have hnorm_u : ‖(u : G →ᵇ ℝ)‖ = ‖eι.symm u‖ := by rw [← hu, hι_norm]
      rw [hnorm_u]
      exact (le_abs_self _).trans (ContinuousMap.probStateSet_abs_apply_le_norm ν.property
          (eι.symm u))
    obtain ⟨Λ, hΛext, hΛle⟩ := exists_extension_of_le_sublinear Λ₀ (fun u : G →ᵇ ℝ ↦ ‖u‖)
      (fun c hc u ↦ by rw [norm_smul, Real.norm_of_nonneg hc.le]) norm_add_le hΛ₀_le
    have hΛ1 : Λ 1 = 1 := by
      have h1mem : (1 : G →ᵇ ℝ) ∈ p := ⟨1, by ext x; rfl⟩
      have h1eq : eι.symm ⟨1, h1mem⟩ = (1 : C(Z, ℝ)) :=
        eι.injective (by rw [eι.apply_symm_apply]; exact Subtype.ext (by ext x; rfl))
      simpa [Λ₀, h1eq, ν.property.2] using hΛext ⟨1, h1mem⟩
    have hΛpos : ∀ u : G →ᵇ ℝ, 0 ≤ u → 0 ≤ Λ u := fun u hu ↦ by
      let c : ℝ := ‖u‖
      have hnorm_sub : ‖c • (1 : G →ᵇ ℝ) - u‖ ≤ c := by
        rw [BoundedContinuousFunction.norm_le (norm_nonneg u)]
        intro x
        rw [Real.norm_eq_abs]
        have hu0 : 0 ≤ u x := hu x
        have huc : u x ≤ c := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm x)
        have hval : (c • (1 : G →ᵇ ℝ) - u) x = c - u x := by simp
        rw [hval, abs_of_nonneg (sub_nonneg.2 huc)]
        linarith
      have hle_c : Λ (c • (1 : G →ᵇ ℝ) - u) ≤ c := (hΛle _).trans hnorm_sub
      rw [map_sub, map_smul, smul_eq_mul, hΛ1, mul_one] at hle_c
      linarith
    let m : TauCeti.Mean G := (TauCeti.Mean.boundedContinuousFunctionEquiv G).symm
      ⟨PositiveLinearMap.mk₀ Λ hΛpos, hΛ1⟩
    obtain ⟨i, hi⟩ := hno_mean m
    let ev_i : C(Z, ℝ) := ⟨fun z ↦ (z.val (1, i) : ℝ),
      continuous_subtypeVal.comp ((continuous_apply (1, i)).comp continuous_subtypeVal)⟩
    have hι_ev : ι ev_i = f i := by ext x; simp [ι, ev_i, ΦZ, Φ]
    have hι_shift : ι (ev_i.comp ⟨((n i : G)⁻¹ • ·), continuous_const_smul (n i : G)⁻¹⟩) =
        (TauCeti.UCB.leftTranslation (n i : G)
          ((TauCeti.UCB.discreteAlgEquiv G).symm (f i)) : G →ᵇ ℝ) := by
      ext x
      rw [TauCeti.UCB.leftTranslation_apply, TauCeti.UCB.coe_discreteAlgEquiv_symm]
      change ((shift (n i : G)⁻¹ (Φ x)) (1, i) : ℝ) = f i ((n i : G)⁻¹ * x)
      simp [shift, Φ]
    have hm_apply_ι : ∀ ψ : C(Z, ℝ), Λ (ι ψ) = ν.val ψ := fun ψ ↦ by
      have h1 : Λ (eι ψ : G →ᵇ ℝ) = Λ₀ (eι ψ) := hΛext (eι ψ)
      have h2 : (eι ψ : G →ᵇ ℝ) = ι ψ := rfl
      rw [h2] at h1
      simpa [Λ₀, eι.symm_apply_apply] using h1
    have hinv_i := congrArg (fun ρ : WeakDual ℝ C(Z, ℝ) ↦ ρ ev_i) (hall (n i)⁻¹)
    rw [ContinuousMap.weakDualSMul_apply] at hinv_i
    have hm_eq : m (TauCeti.UCB.leftTranslation (n i : G)
        ((TauCeti.UCB.discreteAlgEquiv G).symm (f i))) =
        m ((TauCeti.UCB.discreteAlgEquiv G).symm (f i)) := by
      rw [TauCeti.Mean.boundedContinuousFunctionEquiv_symm_apply,
        TauCeti.Mean.boundedContinuousFunctionEquiv_symm_apply]
      change Λ (TauCeti.UCB.leftTranslation (n i : G)
        ((TauCeti.UCB.discreteAlgEquiv G).symm (f i)) : G →ᵇ ℝ) =
        Λ ((TauCeti.UCB.discreteAlgEquiv G).symm (f i) : G →ᵇ ℝ)
      rw [TauCeti.UCB.coe_discreteAlgEquiv_symm, ← hι_shift, ← hι_ev, hm_apply_ι, hm_apply_ι]
      exact hinv_i
    exact hi hm_eq
  obtain ⟨K₀, hK₀sub, hK₀ne, hK₀cl, hK₀conv, hK₀inv, hK₀min⟩ :=
    exists_minimal_closed_convex_invariant_probStateSet (G := G) (Z := Z)
  have hK₀comp : IsCompact K₀ :=
    ContinuousMap.isCompact_probStateSet.of_isClosed_subset hK₀cl hK₀sub
  have hXsub : closure (K₀.extremePoints ℝ) ⊆ K₀ := closure_minimal extremePoints_subset hK₀cl
  let X : Type u := closure (K₀.extremePoints ℝ)
  let actX : MulAction G X :=
    { smul g x := ⟨ContinuousMap.weakDualSMul g x.val,
        weakDualSMul_mem_closure_extremePoints hK₀inv g x.property⟩
      one_smul x := Subtype.ext (ContinuousMap.weakDualSMul_one x.val)
      mul_smul g h x := Subtype.ext (ContinuousMap.weakDualSMul_mul g h x.val) }
  have hXcomp : IsCompact (closure (K₀.extremePoints ℝ)) :=
    hK₀comp.of_isClosed_subset isClosed_closure hXsub
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  have _ : @ContinuousConstSMul G X _ actX.toSMul :=
    ⟨fun g ↦ continuous_induced_rng.2
      ((ContinuousMap.continuous_weakDualSMul g).comp continuous_subtypeVal)⟩
  have hbd : @MulAction.IsBoundaryAction G X _ _ _ actX _ :=
    isBoundaryAction_closure_extremePoints_of_minimal_convex
      hK₀sub hK₀ne hK₀cl hK₀conv hK₀inv hK₀min
  refine ⟨X, inferInstance, inferInstance, inferInstance, actX, inferInstance, hbd, ?_, ?_⟩
  · let _ : MulAction G X := actX
    by_contra htriv
    push Not at htriv
    let kerX : Subgroup G :=
      { carrier := {g : G | ∀ x : X, g • x = x}
        mul_mem' := fun ha hb x ↦ by rw [mul_smul, hb x, ha x]
        one_mem' := fun x ↦ one_smul G x
        inv_mem' := fun {a} ha x ↦ by
          have h1 := ha (a⁻¹ • x)
          rw [← mul_smul, mul_inv_cancel, one_smul] at h1
          exact h1.symm }
    have hkerX_norm : kerX.Normal := ⟨fun a ha g x ↦ by
      rw [mul_smul, mul_smul, ha _, ← mul_smul, mul_inv_cancel, one_smul]⟩
    have hN_le : N ≤ kerX := Subgroup.normalClosure_le_normal fun y hy ↦ by
      rw [Set.mem_singleton_iff.1 hy]; exact htriv
    obtain ⟨x₀⟩ := hbd.1
    let ν₀ : ContinuousMap.ProbState Z := ⟨x₀.val, hK₀sub (hXsub x₀.property)⟩
    obtain ⟨a, ha⟩ := hno_state ν₀
    exact ha (congrArg Subtype.val (hN_le a.property x₀))
  · intro _
    have _ : SecondCountableTopology Z := inferInstance
    exact WeakDual.metrizable_of_isCompact ℝ C(Z, ℝ) (closure (K₀.extremePoints ℝ)) hXcomp

/-- **Furman's Separation Theorem (general discrete groups)**: for any group `G` and any element
`s ∉ Group.amenableRadical G`, there exists a compact Hausdorff `G`-boundary `X` in the same
universe on which `s` acts nontrivially. -/
theorem Group.exists_boundary_not_mem_ker {G : Type u} [Group G] {s : G}
    (hs : s ∉ Group.amenableRadical G) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
      MulAction.IsBoundaryAction G X ∧ ∃ x : X, s • x ≠ x := by
  obtain ⟨X, _, _, _, _, _, hbd, hsx, -⟩ := exists_boundary_core hs
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hbd, hsx⟩

/-- **Furman's Separation Theorem (countable groups)**: for a countable group `G` and any
`s ∉ Group.amenableRadical G`, there exists a compact **metrizable** (second countable)
`G`-boundary `X` on which `s` acts nontrivially. -/
theorem Group.exists_metrizable_boundary_not_mem_ker {G : Type u} [Group G] [Countable G] {s : G}
    (hs : s ∉ Group.amenableRadical G) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : SecondCountableTopology X) (_ : TopologicalSpace.MetrizableSpace X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
      MulAction.IsBoundaryAction G X ∧ ∃ x : X, s • x ≠ x := by
  obtain ⟨X, _, _, _, _, _, hbd, hsx, hmet⟩ := exists_boundary_core hs
  have _ : TopologicalSpace.MetrizableSpace X := hmet inferInstance
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hbd, hsx⟩

end FurmanSeparation

/-! ### Section 2: Products of Strongly Proximal Spaces and Universal Furstenberg Boundary -/

section UniversalFurstenbergBoundary

/-- Any arbitrary product of compact Hausdorff strongly proximal `G`-spaces is strongly proximal
under the coordinatewise `G`-action. -/
theorem MulAction.isStronglyProximal_pi {G ι : Type*} [Group G] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MulAction G (X i)] [∀ i, ContinuousConstSMul G (X i)]
    (hsp : ∀ i, MulAction.IsStronglyProximal G (X i)) :
    MulAction.IsStronglyProximal G (∀ i, X i) := by
  intro ν
  let P := ∀ i, X i
  -- Find a minimal closed `G`-invariant subset `M ⊆ closure (orbit G ν)` via Birkhoff.
  obtain ⟨M, hMsub, hMmin⟩ := MulAction.exists_isMinimalSet_of_isCompact (M := G)
    ⟨ν, subset_closure (MulAction.mem_orbit_self ν)⟩ isClosed_closure.isCompact
    (fun g ↦ smul_closure_orbit_subset g ν)
  obtain ⟨ρ, hρM⟩ := hMmin.nonempty
  -- For every coordinate `i`, every element of `M` pushes forward to a Dirac state on `X i`.
  have hcoord : ∀ i : ι, ∃ x : X i,
      ContinuousMap.ProbState.map ⟨fun p : P ↦ p i, continuous_apply i⟩ ρ =
        ContinuousMap.diracState x := by
    intro i
    let π : C(P, X i) := ⟨fun p ↦ p i, continuous_apply i⟩
    let Mi : Set (ContinuousMap.ProbState P) :=
      {μ ∈ M | ∃ y : X i, ContinuousMap.ProbState.map π μ = ContinuousMap.diracState y}
    have hMi_sub : Mi ⊆ M := fun _ h ↦ h.1
    have hMi_cl : IsClosed Mi := by
      have heq : Mi = M ∩ (ContinuousMap.ProbState.map π) ⁻¹'
          Set.range (ContinuousMap.diracState (X := X i)) := by
        ext μ; simp [Mi, eq_comm]
      rw [heq]
      exact hMmin.isClosed.inter <|
        (isCompact_range ContinuousMap.continuous_diracState).isClosed.preimage
          (ContinuousMap.ProbState.continuous_map π)
    have hMi_inv : ∀ g : G, g • Mi ⊆ Mi := by
      rintro g _ ⟨μ, ⟨hμM, y, hμy⟩, rfl⟩
      refine ⟨hMmin.smul_mem g hμM, g • y, ?_⟩
      rw [ContinuousMap.ProbState.map_smul π (fun _ _ ↦ rfl), hμy, ContinuousMap.diracState_smul]
    have hMi_ne : Mi.Nonempty := by
      obtain ⟨z, hz⟩ := hsp i (ContinuousMap.ProbState.map π ρ)
      have hM_eq : closure (MulAction.orbit G ρ) = M := hMmin.closure_orbit_eq hρM
      have himg_cl : IsClosed (ContinuousMap.ProbState.map π '' M) :=
        (hMmin.isClosed.isCompact.image (ContinuousMap.ProbState.continuous_map π)).isClosed
      have horb_sub : MulAction.orbit G (ContinuousMap.ProbState.map π ρ) ⊆
          ContinuousMap.ProbState.map π '' M := by
        rintro _ ⟨g, rfl⟩
        exact ⟨g • ρ, hMmin.smul_mem g hρM,
          ContinuousMap.ProbState.map_smul π (fun _ _ ↦ rfl) g ρ⟩
      rcases closure_minimal horb_sub himg_cl hz with ⟨μ, hμM, hμz⟩
      exact ⟨μ, hμM, z, hμz⟩
    have hMi_eq : Mi = M := hMmin.eq_of_subset hMi_sub hMi_ne hMi_cl hMi_inv
    exact (hMi_eq.symm ▸ hρM).2
  choose x hx using hcoord
  refine ⟨x, hMsub ?_⟩
  -- Prove `ρ = diracState x` by Urysohn on finite coordinate neighborhoods of `x`.
  suffices hρ_eq : ρ = ContinuousMap.diracState x by rwa [← hρ_eq]
  refine Subtype.ext (DFunLike.ext _ _ fun f ↦ ?_)
  suffices hε : ∀ ε > 0, |ρ.val f - f x| ≤ ε by
    have h0 : |ρ.val f - f x| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε' ↦ by simpa using hε ε hε') (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  intro ε hε
  have hnbhd : {y : P | |f y - f x| < ε} ∈ 𝓝 x :=
    (isOpen_lt (f.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hε)
  rw [nhds_pi, Filter.mem_pi'] at hnbhd
  obtain ⟨F, t, ht, hFt⟩ := hnbhd
  have hU_ex : ∀ i : ι, ∃ U : Set (X i), U ⊆ t i ∧ IsOpen U ∧ x i ∈ U := fun i ↦
    mem_nhds_iff.1 (ht i)
  choose U hUt hUo hxU using hU_ex
  have hg_ex : ∀ i : ι, ∃ g : C(X i, ℝ),
      Set.EqOn g 0 {x i} ∧ Set.EqOn g 1 (U i)ᶜ ∧ ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x i)) (hUo i).isClosed_compl
      (Set.disjoint_singleton_left.2 (Set.notMem_compl_iff.2 (hxU i)))
  choose g hg0 hg1 hgIcc using hg_ex
  let π : ∀ i, C(P, X i) := fun i ↦ ⟨fun p ↦ p i, continuous_apply i⟩
  let H : C(P, ℝ) := ∑ i ∈ F, (g i).comp (π i)
  have hρH : ρ.val H = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 := congrArg (fun μ : ContinuousMap.ProbState (X i) ↦ μ.val (g i)) (hx i)
    have h2 : g i (x i) = 0 := hg0 i (Set.mem_singleton (x i))
    simpa [ContinuousMap.ProbState.map_apply, h2] using h1
  let C₁ : ℝ := 2 * ‖f‖ + 1
  have hC₁ : 0 ≤ C₁ := by positivity
  have hbound : ∀ y : P, |f y - f x| ≤ C₁ * H y + ε := fun y ↦ by
    have hHval : H y = ∑ i ∈ F, g i (y i) := by simp [H, π]
    have hHnn : 0 ≤ H y := hHval ▸ Finset.sum_nonneg fun i _ ↦ (hgIcc i (y i)).1
    by_cases hy : ∀ i ∈ F, y i ∈ U i
    · have hy_mem : y ∈ Set.pi (F : Set ι) t := fun i hi ↦ hUt i (hy i hi)
      have hlt : |f y - f x| < ε := hFt hy_mem
      linarith [mul_nonneg hC₁ hHnn]
    · push Not at hy
      obtain ⟨i₀, hi₀F, hyi₀⟩ := hy
      have hHge1 : 1 ≤ H y := by
        rw [hHval]
        calc (1 : ℝ) = g i₀ (y i₀) := (hg1 i₀ hyi₀).symm
          _ ≤ ∑ i ∈ F, g i (y i) := Finset.single_le_sum (fun i _ ↦ (hgIcc i (y i)).1) hi₀F
      have hfy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y
      have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
      have habs : |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
      nlinarith
  have hhi : f - f x • (1 : C(P, ℝ)) ≤ C₁ • H + ε • (1 : C(P, ℝ)) := fun y ↦ by
    change f y - f x * 1 ≤ C₁ * H y + ε * 1
    linarith [le_abs_self (f y - f x), hbound y]
  have hlo : -(C₁ • H + ε • (1 : C(P, ℝ))) ≤ f - f x • (1 : C(P, ℝ)) := fun y ↦ by
    change -(C₁ * H y + ε * 1) ≤ f y - f x * 1
    linarith [neg_abs_le (f y - f x), hbound y]
  have h1 := ContinuousMap.probStateSet_monotone ρ.property hhi
  have h2 := ContinuousMap.probStateSet_monotone ρ.property hlo
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, ρ.property.2, mul_one, hρH,
    mul_zero, zero_add] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- Continuity of `Ultrafilter.map f` via Stone–Čech extension `Ultrafilter.extend (pure ∘ f)`. -/
private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) := by
  have heq : Ultrafilter.map f = Ultrafilter.extend (pure ∘ f) := funext fun u ↦ by
    symm
    rw [ultrafilter_extend_eq_iff]
    change (((u.map f).map (pure : β → Ultrafilter β) : Ultrafilter (Ultrafilter β)) :
      Filter (Ultrafilter β)) ≤ 𝓝 (u.map f)
    exact ultrafilter_converges_iff.mpr (bind_pure _).symm
  rw [heq]
  exact continuous_ultrafilter_extend (pure ∘ f)

/-- Transporting `MulAction.IsBoundaryAction` along a `G`-equivariant homeomorphism. -/
private theorem isBoundaryAction_of_homeomorph {G Y Z : Type*} [Group G]
    [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    [TopologicalSpace Z] [CompactSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    (e : Y ≃ₜ Z) (he : ∀ (g : G) (y : Y), e (g • y) = g • e y)
    (hY : MulAction.IsBoundaryAction G Y) : MulAction.IsBoundaryAction G Z := by
  let eC : C(Y, Z) := ⟨e, e.continuous⟩
  let eSymmC : C(Z, Y) := ⟨e.symm, e.symm.continuous⟩
  refine ⟨⟨e hY.1.some⟩, fun ν z ↦ ?_⟩
  let μ : ContinuousMap.ProbState Y := ContinuousMap.ProbState.map eSymmC ν
  have hmem : ContinuousMap.diracState (e.symm z) ∈ closure (MulAction.orbit G μ) :=
    hY.2 μ (e.symm z)
  have hcont := ContinuousMap.ProbState.continuous_map eC
  have himg := image_closure_subset_closure_image hcont ⟨_, hmem, rfl⟩
  rw [ContinuousMap.ProbState.map_diracState] at himg
  change ContinuousMap.diracState (e (e.symm z)) ∈ _ at himg
  rw [e.apply_symm_apply] at himg
  have hmap_id : ContinuousMap.ProbState.map eC μ = ν :=
    Subtype.ext (DFunLike.ext _ _ fun f ↦ by
      have hcomp : (f.comp eC).comp eSymmC = f := by ext w; simp [eC, eSymmC]
      rw [ContinuousMap.ProbState.map_apply, ContinuousMap.ProbState.map_apply, hcomp])
  have hsub : ContinuousMap.ProbState.map eC '' MulAction.orbit G μ ⊆ MulAction.orbit G ν := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by rw [ContinuousMap.ProbState.map_smul eC he, hmap_id]⟩
  exact closure_mono hsub himg

namespace Group.FurstenbergBoundary

/-- Left `G`-action on a `G`-compatible quotient of `Ultrafilter G`. -/
@[instance_reducible]
def quotientAction {G : Type u} [Group G] (s : Setoid (Ultrafilter G))
    (hs : ∀ (g : G) (u v : Ultrafilter G), s.r u v → s.r (u.map (g * ·)) (v.map (g * ·))) :
    MulAction G (Quotient s) where
  smul g := Quotient.lift (fun u ↦ Quotient.mk s (u.map (g * ·)))
    (fun _ _ huv ↦ Quotient.sound (hs g _ _ huv))
  one_smul q := Quotient.inductionOn q fun u ↦ by
    change Quotient.mk s (u.map ((1 : G) * ·)) = Quotient.mk s u
    congr 1; simp [one_mul]
  mul_smul g h q := Quotient.inductionOn q fun u ↦ by
    change Quotient.mk s (u.map ((g * h) * ·)) = Quotient.mk s ((u.map (h * ·)).map (g * ·))
    congr 1
    rw [Ultrafilter.map_map]
    congr 1; ext x; exact mul_assoc g h x

/-- Pointwise continuity of the left `G`-action on a `G`-compatible quotient of `Ultrafilter G`. -/
lemma continuousConstSMul_quotientAction {G : Type u} [Group G]
    (s : Setoid (Ultrafilter G))
    (hs : ∀ (g : G) (u v : Ultrafilter G), s.r u v → s.r (u.map (g * ·)) (v.map (g * ·))) :
    @ContinuousConstSMul G (Quotient s) _ (quotientAction s hs).toSMul := by
  let _ : MulAction G (Quotient s) := quotientAction s hs
  exact ⟨fun g ↦
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_ultrafilter_map (g * ·)))⟩

/-- Small indexing type (in `Type u`) of all compact Hausdorff `G`-boundary quotients of
`Ultrafilter G`. -/
structure BoundaryQuotient (G : Type u) [Group G] : Type u where
  /-- The equivalence relation on `Ultrafilter G`. -/
  setoid : Setoid (Ultrafilter G)
  /-- Hausdorffness of the quotient topology. -/
  t2 : T2Space (Quotient setoid)
  /-- Compatibility of the equivalence relation with left translation on `Ultrafilter G`. -/
  smul_compat : ∀ (g : G) (u v : Ultrafilter G),
    setoid.r u v → setoid.r (u.map (g * ·)) (v.map (g * ·))
  /-- The quotient carries a `G`-boundary action. -/
  boundary :
    @MulAction.IsBoundaryAction G (Quotient setoid) _ _ Quotient.compactSpace
      (quotientAction setoid smul_compat)
      (continuousConstSMul_quotientAction setoid smul_compat)

instance instT2SpaceBoundaryQuotient {G : Type u} [Group G] (i : BoundaryQuotient G) :
    T2Space (Quotient i.setoid) := i.t2

instance instMulActionBoundaryQuotient {G : Type u} [Group G] (i : BoundaryQuotient G) :
    MulAction G (Quotient i.setoid) := quotientAction i.setoid i.smul_compat

instance instContinuousConstSMulBoundaryQuotient {G : Type u} [Group G] (i : BoundaryQuotient G) :
    ContinuousConstSMul G (Quotient i.setoid) :=
  continuousConstSMul_quotientAction i.setoid i.smul_compat

/-- Product of all `G`-boundary quotients of `Ultrafilter G`, living in `Type u`. -/
abbrev BoundaryProd (G : Type u) [Group G] : Type u :=
  ∀ i : BoundaryQuotient G, Quotient i.setoid

/-- `BoundaryProd G` is nonempty, witnessed by the class of `pure 1` in every factor. -/
lemma nonempty_boundaryProd (G : Type u) [Group G] : Nonempty (BoundaryProd G) :=
  ⟨fun i ↦ Quotient.mk i.setoid (pure 1)⟩

/-- A chosen minimal closed `G`-invariant subset of `BoundaryProd G` (via Birkhoff's theorem). -/
noncomputable def minimalSet (G : Type u) [Group G] : Set (BoundaryProd G) :=
  have _ : Nonempty (BoundaryProd G) := nonempty_boundaryProd G
  (MulAction.exists_isMinimalSet_univ G (BoundaryProd G)).choose

/-- `Group.FurstenbergBoundary.minimalSet G` is a minimal closed `G`-invariant subset of
`BoundaryProd G`. -/
lemma isMinimalSet_minimalSet (G : Type u) [Group G] :
    MulAction.IsMinimalSet G (minimalSet G) :=
  have _ : Nonempty (BoundaryProd G) := nonempty_boundaryProd G
  (MulAction.exists_isMinimalSet_univ G (BoundaryProd G)).choose_spec

end Group.FurstenbergBoundary

/-- The **universal Furstenberg boundary** `Group.FurstenbergBoundary G` of a discrete group
`G : Type u`, constructed in the same universe `Type u` as a minimal closed `G`-invariant subset
of the product of all compact Hausdorff `G`-boundary quotients of `Ultrafilter G`. -/
abbrev Group.FurstenbergBoundary (G : Type u) [Group G] : Type u :=
  Group.FurstenbergBoundary.minimalSet G

namespace Group.FurstenbergBoundary

variable {G : Type u} [Group G]

instance instCompactSpace : CompactSpace (Group.FurstenbergBoundary G) :=
  isCompact_iff_compactSpace.mp (isMinimalSet_minimalSet G).isClosed.isCompact

instance instNonempty : Nonempty (Group.FurstenbergBoundary G) :=
  (isMinimalSet_minimalSet G).nonempty.to_subtype

instance instMulAction : MulAction G (Group.FurstenbergBoundary G) where
  smul g x := ⟨g • x.val, (isMinimalSet_minimalSet G).smul_mem g x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

/-- The `G`-action on `Group.FurstenbergBoundary G` is the restriction of the coordinatewise
action on `BoundaryProd G`. -/
@[simp, grind =]
lemma smul_val (g : G) (x : Group.FurstenbergBoundary G) : (g • x).val = g • x.val := rfl

instance instContinuousConstSMul : ContinuousConstSMul G (Group.FurstenbergBoundary G) where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_subtypeVal)

end Group.FurstenbergBoundary

/-- The universal Furstenberg boundary `Group.FurstenbergBoundary G` is a `G`-boundary. -/
theorem Group.isBoundaryAction_furstenbergBoundary (G : Type u) [Group G] :
    MulAction.IsBoundaryAction G (Group.FurstenbergBoundary G) := by
  rw [MulAction.isBoundaryAction_iff_isMinimal_and_isStronglyProximal]
  refine ⟨inferInstance, ?_, ?_⟩
  · refine ⟨fun x ↦ dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun y ↦ ?_)⟩
    have hy : y.val ∈ closure (MulAction.orbit G x.val) := by
      rw [(Group.FurstenbergBoundary.isMinimalSet_minimalSet G).closure_orbit_eq x.property]
      exact y.property
    rw [mem_closure_iff]
    intro U hUo hyU
    obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.1 hUo
    subst hVU
    obtain ⟨_, hV, ⟨g, rfl⟩⟩ := mem_closure_iff.1 hy V hVo hyU
    exact ⟨g • x, hV, ⟨g, rfl⟩⟩
  · intro ν
    let ι : C(Group.FurstenbergBoundary G, Group.FurstenbergBoundary.BoundaryProd G) :=
      ⟨Subtype.val, continuous_subtypeVal⟩
    have hsp_prod : MulAction.IsStronglyProximal G (Group.FurstenbergBoundary.BoundaryProd G) :=
      MulAction.isStronglyProximal_pi fun i ↦ i.boundary.isStronglyProximal
    obtain ⟨x, hx⟩ := hsp_prod (ContinuousMap.ProbState.map ι ν)
    have himg_cl : IsClosed (ContinuousMap.ProbState.map ι '' closure (MulAction.orbit G ν)) :=
      (isClosed_closure.isCompact.image (ContinuousMap.ProbState.continuous_map ι)).isClosed
    have horb_sub : MulAction.orbit G (ContinuousMap.ProbState.map ι ν) ⊆
        ContinuousMap.ProbState.map ι '' closure (MulAction.orbit G ν) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g • ν, subset_closure ⟨g, rfl⟩,
        ContinuousMap.ProbState.map_smul ι (fun _ _ ↦ rfl) g ν⟩
    obtain ⟨ρ, hρcl, hρmap⟩ := closure_minimal horb_sub himg_cl hx
    have hxM : x ∈ Group.FurstenbergBoundary.minimalSet G := by
      by_contra hnot
      obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
        (Group.FurstenbergBoundary.isMinimalSet_minimalSet G).isClosed (isClosed_singleton (x := x))
        (Set.disjoint_singleton_right.2 hnot)
      have hcomp0 : g.comp ι = 0 := by ext z; exact hg0 z.property
      have hval := congrArg (fun μ : ContinuousMap.ProbState
        (Group.FurstenbergBoundary.BoundaryProd G) ↦ μ.val g) hρmap
      rw [ContinuousMap.ProbState.map_apply, hcomp0, map_zero, ContinuousMap.diracState_apply,
        hg1 (Set.mem_singleton x)] at hval
      exact zero_ne_one hval
    have hρeq : ρ = ContinuousMap.diracState (⟨x, hxM⟩ : Group.FurstenbergBoundary G) :=
      ContinuousMap.ProbState.eq_diracState_of_map_eq_diracState Subtype.val_injective hρmap
    exact ⟨⟨x, hxM⟩, hρeq ▸ hρcl⟩

/-- **Universality of the Furstenberg boundary** (universe-polymorphic): for any compact Hausdorff
`G`-boundary `Y : Type v`, there exists a continuous `G`-equivariant surjection
`Group.FurstenbergBoundary G → Y`. -/
theorem Group.FurstenbergBoundary.exists_continuous_equivariant_surjective
    {G : Type u} [Group G] {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (hY : MulAction.IsBoundaryAction G Y) :
    ∃ φ : Group.FurstenbergBoundary G → Y, Continuous φ ∧
      (∀ (g : G) (x : Group.FurstenbergBoundary G), φ (g • x) = g • φ x) ∧
      Function.Surjective φ := by
  obtain ⟨y₀⟩ := hY.1
  let ψ : Ultrafilter G → Y := Ultrafilter.extend fun g : G ↦ g • y₀
  have hψ_cont : Continuous ψ := continuous_ultrafilter_extend _
  have hψ_equiv : ∀ (g : G) (u : Ultrafilter G), ψ (u.map (g * ·)) = g • ψ u := fun g u ↦ by
    have h1 : Continuous (fun v : Ultrafilter G ↦ ψ (v.map (g * ·))) :=
      hψ_cont.comp (continuous_ultrafilter_map (g * ·))
    have h2 : Continuous (fun v : Ultrafilter G ↦ g • ψ v) :=
      (continuous_const_smul g).comp hψ_cont
    have heq_pure : Set.EqOn (fun v : Ultrafilter G ↦ ψ (v.map (g * ·)))
        (fun v : Ultrafilter G ↦ g • ψ v) (Set.range pure) := by
      rintro _ ⟨x, rfl⟩
      change ψ ((pure x : Ultrafilter G).map (g * ·)) = g • ψ (pure x)
      rw [Ultrafilter.map_pure]
      dsimp only [ψ]
      rw [ultrafilter_extend_pure, ultrafilter_extend_pure, mul_smul]
    exact congrFun (h1.ext_on denseRange_pure h2 heq_pure) u
  have hψ_surj : Function.Surjective ψ := by
    rw [← Set.range_eq_univ]
    have hmin_univ : MulAction.IsMinimalSet G (Set.univ : Set Y) :=
      MulAction.isMinimalSet_univ_iff.2 ⟨hY.1, hY.isMinimal⟩
    refine hmin_univ.eq_of_subset (Set.subset_univ _) ⟨y₀, pure 1, by simp [ψ]⟩
      (isCompact_range hψ_cont).isClosed fun g ↦ ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u.map (g * ·), hψ_equiv g u⟩
  let s : Setoid (Ultrafilter G) := Setoid.ker ψ
  have hs_compat : ∀ (g : G) (u v : Ultrafilter G),
      s.r u v → s.r (u.map (g * ·)) (v.map (g * ·)) := fun g u v huv ↦ by
    change ψ (u.map (g * ·)) = ψ (v.map (g * ·))
    rw [hψ_equiv, hψ_equiv, huv]
  let e : Quotient s ≃ Y := Setoid.quotientKerEquivOfSurjective ψ hψ_surj
  have he_cont : Continuous e := continuous_quot_lift _ hψ_cont
  let he_homeo : Quotient s ≃ₜ Y := he_cont.homeoOfEquivCompactToT2
  have _ : T2Space (Quotient s) := he_homeo.isEmbedding.t2Space
  let _ : MulAction G (Quotient s) := quotientAction s hs_compat
  have _ : ContinuousConstSMul G (Quotient s) := continuousConstSMul_quotientAction s hs_compat
  have he_equiv : ∀ (g : G) (q : Quotient s), he_homeo (g • q) = g • he_homeo q := fun g q ↦
    Quotient.inductionOn q fun u ↦ hψ_equiv g u
  have he_symm_equiv : ∀ (g : G) (y : Y), he_homeo.symm (g • y) = g • he_homeo.symm y := fun g y ↦
    he_homeo.injective (by rw [he_homeo.apply_symm_apply, he_equiv, he_homeo.apply_symm_apply])
  have hQ_bd : MulAction.IsBoundaryAction G (Quotient s) :=
    isBoundaryAction_of_homeomorph he_homeo.symm he_symm_equiv hY
  let i₀ : BoundaryQuotient G := ⟨s, inferInstance, hs_compat, hQ_bd⟩
  let φ : Group.FurstenbergBoundary G → Y := fun x ↦ he_homeo (x.val i₀)
  have hφ_cont : Continuous φ :=
    he_homeo.continuous.comp ((continuous_apply i₀).comp continuous_subtypeVal)
  have hφ_equiv : ∀ (g : G) (x : Group.FurstenbergBoundary G), φ (g • x) = g • φ x := fun g x ↦
    he_equiv g (x.val i₀)
  have hφ_surj : Function.Surjective φ := by
    rw [← Set.range_eq_univ]
    have hmin_univ : MulAction.IsMinimalSet G (Set.univ : Set Y) :=
      MulAction.isMinimalSet_univ_iff.2 ⟨hY.1, hY.isMinimal⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Group.FurstenbergBoundary G))
    refine hmin_univ.eq_of_subset (Set.subset_univ _) ⟨φ x₀, x₀, rfl⟩
      (isCompact_range hφ_cont).isClosed fun g ↦ ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨g • x, hφ_equiv g x⟩
  exact ⟨φ, hφ_cont, hφ_equiv, hφ_surj⟩

/-- **Furman's Kernel Theorem**: the kernel of the action of any discrete group `G` on its
universal Furstenberg boundary `Group.FurstenbergBoundary G` equals its amenable radical
`Group.amenableRadical G`. -/
theorem Group.ker_furstenbergBoundary_eq_amenableRadical (G : Type u) [Group G] (g : G) :
    (∀ x : Group.FurstenbergBoundary G, g • x = x) ↔ g ∈ Group.amenableRadical G := by
  refine ⟨fun hfix ↦ ?_, fun hg x ↦
    (Group.isBoundaryAction_furstenbergBoundary G).amenableRadical_le_ker hg x⟩
  by_contra hnot
  obtain ⟨Y, _, _, _, _, _, hYbd, y, hgy⟩ := Group.exists_boundary_not_mem_ker hnot
  obtain ⟨φ, -, hφ_equiv, hφ_surj⟩ :=
    Group.FurstenbergBoundary.exists_continuous_equivariant_surjective hYbd
  obtain ⟨x, rfl⟩ := hφ_surj y
  exact hgy (by rw [← hφ_equiv, hfix x])

end UniversalFurstenbergBoundary

/-! ### Section 3: The Bader–Duchesne–Lécureux Lemma -/

section BaderDuchesneLecureux

/-- **Bader–Duchesne–Lécureux Lemma (general measurable family form)**: let `X` be a compact
metrizable (second countable Hausdorff) `G`-boundary, let `(Ω, μ)` be a `G`-invariant probability
space, and let `K : Ω → Set (WeakDual ℝ C(X, ℝ))` be a `μ`-a.e. `G`-equivariant map taking values
in nonempty weak-$*$ closed convex subsets of `probStateSet X` whose support functions
`ω ↦ sSup ((· f) '' K ω)` are measurable for all `f : C(X, ℝ)`. Then `K ω = probStateSet X` for
`μ`-almost every `ω`. -/
theorem MulAction.IsBoundaryAction.ae_eq_probStateSet_of_invariant_measure
    {G X Ω : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X]
    (hbd : MulAction.IsBoundaryAction G X)
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [SMulInvariantMeasure G Ω μ]
    (K : Ω → Set (WeakDual ℝ C(X, ℝ)))
    (hK_ae : ∀ᵐ ω ∂μ, K ω ⊆ ContinuousMap.probStateSet X ∧ (K ω).Nonempty ∧
      IsClosed (K ω) ∧ Convex ℝ (K ω))
    (hK_equiv : ∀ g : G, ∀ᵐ ω ∂μ, K (g • ω) = ContinuousMap.weakDualSMul g '' K ω)
    (hK_meas : ∀ f : C(X, ℝ),
      Measurable (fun ω : Ω ↦ sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' K ω))) :
    ∀ᵐ ω ∂μ, K ω = ContinuousMap.probStateSet X := by
  have _ : Nonempty X := hbd.1
  -- Support function `h f ω = sup_{Λ ∈ K ω} Λ f`.
  let h : C(X, ℝ) → Ω → ℝ := fun f ω ↦ sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' K ω)
  have hbdd : ∀ (f : C(X, ℝ)) (ω : Ω), K ω ⊆ ContinuousMap.probStateSet X →
      BddAbove ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' K ω) := fun f ω hsub ↦
    ⟨‖f‖, by
      rintro _ ⟨Λ, hΛ, rfl⟩
      exact (le_abs_self _).trans (ContinuousMap.probStateSet_abs_apply_le_norm (hsub hΛ) f)⟩
  have h_le_norm : ∀ (f : C(X, ℝ)), ∀ᵐ ω ∂μ, |h f ω| ≤ ‖f‖ := fun f ↦ by
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    refine abs_le.2 ⟨?_, ?_⟩
    · obtain ⟨Λ₀, hΛ₀⟩ := hne
      have h1 : -‖f‖ ≤ Λ₀ f := neg_le_of_abs_le
        (ContinuousMap.probStateSet_abs_apply_le_norm (hsub hΛ₀) f)
      exact h1.trans (le_csSup (hbdd f ω hsub) ⟨Λ₀, hΛ₀, rfl⟩)
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨Λ, hΛ, rfl⟩
      exact (le_abs_self _).trans (ContinuousMap.probStateSet_abs_apply_le_norm (hsub hΛ) f)
  have h_int : ∀ f : C(X, ℝ), Integrable (h f) μ := fun f ↦
    Integrable.of_bound (hK_meas f).aestronglyMeasurable ‖f‖ <| by
      filter_upwards [h_le_norm f] with ω hω
      rwa [Real.norm_eq_abs]
  let p : C(X, ℝ) → ℝ := fun f ↦ ∫ ω, h f ω ∂μ
  have hp_add : ∀ f₁ f₂ : C(X, ℝ), p (f₁ + f₂) ≤ p f₁ + p f₂ := fun f₁ f₂ ↦ by
    rw [← integral_add (h_int f₁) (h_int f₂)]
    refine integral_mono_ae (h_int (f₁ + f₂)) ((h_int f₁).add (h_int f₂)) ?_
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    dsimp only
    rw [map_add]
    exact add_le_add (le_csSup (hbdd f₁ ω hsub) ⟨Λ, hΛ, rfl⟩)
      (le_csSup (hbdd f₂ ω hsub) ⟨Λ, hΛ, rfl⟩)
  have hp_smul : ∀ (c : ℝ), 0 < c → ∀ f : C(X, ℝ), p (c • f) = c * p f := fun c hc f ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨Λ, hΛ, rfl⟩
      dsimp only
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd f ω hsub) ⟨Λ, hΛ, rfl⟩) hc.le
    · rw [← le_div_iff₀' hc]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨Λ, hΛ, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc]
      have hmem : c * Λ f ∈ (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ (c • f)) '' K ω :=
        ⟨Λ, hΛ, by dsimp only; rw [map_smul, smul_eq_mul]⟩
      exact le_csSup (hbdd (c • f) ω hsub) hmem
  have hp_le_norm : ∀ f : C(X, ℝ), p f ≤ ‖f‖ := fun f ↦ by
    have hconst : ∫ _ : Ω, (‖f‖ : ℝ) ∂μ = ‖f‖ := by simp
    rw [← hconst]
    refine integral_mono_ae (h_int f) (integrable_const _) ?_
    filter_upwards [h_le_norm f] with ω hω
    exact (le_abs_self _).trans hω
  have hp_one : p 1 = 1 := by
    have hconst : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by simp
    rw [← hconst]
    refine integral_congr_ae ?_
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    have himg : (fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ 1) '' K ω = {1} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨Λ, hΛ, hr⟩ ↦ hr ▸ (hsub hΛ).2,
        fun hr ↦ let ⟨Λ, hΛ⟩ := hne; ⟨Λ, hΛ, hr ▸ (hsub hΛ).2⟩⟩
    change sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ 1) '' K ω) = 1
    rw [himg, csSup_singleton]
  have hp_neg_one : p (-1) = -1 := by
    have hconst : ∫ _ : Ω, (-1 : ℝ) ∂μ = -1 := by simp
    rw [← hconst]
    refine integral_congr_ae ?_
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    have himg : (fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ (-1)) '' K ω = {-1} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨Λ, hΛ, hr⟩ ↦ ?_, fun hr ↦ let ⟨Λ, hΛ⟩ := hne; ⟨Λ, hΛ, ?_⟩⟩
      · rw [← hr, map_neg, (hsub hΛ).2]
      · rw [hr, map_neg, (hsub hΛ).2]
    change sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ (-1)) '' K ω) = -1
    rw [himg, csSup_singleton]
  have hp_nonpos : ∀ f : C(X, ℝ), f ≤ 0 → p f ≤ 0 := fun f hf ↦ by
    have hconst : ∫ _ : Ω, (0 : ℝ) ∂μ = 0 := by simp
    rw [← hconst]
    refine integral_mono_ae (h_int f) (integrable_const _) ?_
    filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    have := ContinuousMap.probStateSet_monotone (hsub hΛ) hf
    rwa [map_zero] at this
  have hp_inv : ∀ (g : G) (f : C(X, ℝ)),
      p (f.comp ⟨(g • ·), continuous_const_smul g⟩) = p f := fun g f ↦ by
    have hae : ∀ᵐ ω ∂μ, h (f.comp ⟨(g • ·), continuous_const_smul g⟩) ω = h f (g • ω) := by
      filter_upwards [hK_equiv g] with ω hω
      simp only [h, hω, Set.image_image, ContinuousMap.weakDualSMul_apply]
    calc p (f.comp ⟨(g • ·), continuous_const_smul g⟩)
        = ∫ ω, h f (g • ω) ∂μ := integral_congr_ae hae
      _ = ∫ ω, h f ω ∂μ := MeasureTheory.integral_smul_eq_self (h f)
  let Kbar : Set (WeakDual ℝ C(X, ℝ)) :=
    {Λ ∈ ContinuousMap.probStateSet X | ∀ f : C(X, ℝ), Λ f ≤ p f}
  have hKbar_ne : Kbar.Nonempty := by
    let Λ₀ : C(X, ℝ) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
    have hΛ₀_le : ∀ u : Λ₀.domain, Λ₀ u ≤ p u.val := fun u ↦ by
      have hu : u.val = 0 := (Submodule.mem_bot ℝ).1 u.property
      have hp0 : p 0 = 0 := by
        have h1 : p 0 ≤ 0 := hp_nonpos 0 le_rfl
        have h2 : p 0 ≤ p 0 + p 0 := by simpa using hp_add 0 0
        linarith
      simp [Λ₀, hu, hp0]
    obtain ⟨Λ, -, hΛle⟩ := exists_extension_of_le_sublinear Λ₀ p hp_smul hp_add hΛ₀_le
    have hΛ_bd : ∀ f : C(X, ℝ), ‖Λ f‖ ≤ 1 * ‖f‖ := fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      refine abs_le.2 ⟨?_, (hΛle f).trans (hp_le_norm f)⟩
      have hneg := (hΛle (-f)).trans (hp_le_norm (-f))
      rw [map_neg, norm_neg] at hneg
      linarith
    let clm : StrongDual ℝ C(X, ℝ) := LinearMap.mkContinuous Λ 1 hΛ_bd
    have hclm1 : clm 1 = 1 := by
      have h1 : clm 1 ≤ 1 := (hΛle 1).trans hp_one.le
      have h2 : -clm 1 ≤ -1 := by simpa [clm, map_neg, hp_neg_one] using hΛle (-1)
      linarith
    have hclm_pos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ clm f := fun f hf ↦ by
      have hneg : -f ≤ 0 := fun x ↦ neg_nonpos.2 (hf x)
      have h1 := (hΛle (-f)).trans (hp_nonpos (-f) hneg)
      rw [map_neg] at h1
      change 0 ≤ Λ f; linarith
    exact ⟨StrongDual.toWeakDual clm, ⟨hclm_pos, hclm1⟩, hΛle⟩
  have hKbar_cl : IsClosed Kbar := by
    have heq : Kbar = ContinuousMap.probStateSet X ∩
        ⋂ f : C(X, ℝ), {Λ : WeakDual ℝ C(X, ℝ) | Λ f ≤ p f} := by ext Λ; simp [Kbar]
    rw [heq]
    exact ContinuousMap.isClosed_probStateSet.inter <| isClosed_iInter fun f ↦
      isClosed_le (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id f) continuous_const
  have hKbar_conv : Convex ℝ Kbar := by
    rintro Λ₁ ⟨h₁, hp₁⟩ Λ₂ ⟨h₂, hp₂⟩ a b ha hb hab
    refine ⟨ContinuousMap.convex_probStateSet h₁ h₂ ha hb hab, fun f ↦ ?_⟩
    change a * Λ₁ f + b * Λ₂ f ≤ p f
    have h1 := mul_le_mul_of_nonneg_left (hp₁ f) ha
    have h2 := mul_le_mul_of_nonneg_left (hp₂ f) hb
    linarith [show a * p f + b * p f = p f by linear_combination hab * p f]
  have hKbar_inv : ∀ g : G, ContinuousMap.weakDualSMul g '' Kbar ⊆ Kbar := by
    rintro g _ ⟨Λ, ⟨hΛ, hΛp⟩, rfl⟩
    refine ⟨ContinuousMap.weakDualSMul_mem_probStateSet g hΛ, fun f ↦ ?_⟩
    rw [ContinuousMap.weakDualSMul_apply, ← hp_inv g f]
    exact hΛp _
  have hKbar_eq : Kbar = ContinuousMap.probStateSet X :=
    hbd.eq_probStateSet_of_isClosed_convex_invariant (fun _ h ↦ h.1)
      hKbar_ne hKbar_cl hKbar_conv hKbar_inv
  have h_ae_max : ∀ f : C(X, ℝ), ∀ᵐ ω ∂μ, h f ω = sSup (Set.range f) := fun f ↦ by
    obtain ⟨x₀, -, hx₀_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
    have hmax_eq : sSup (Set.range f) = f x₀ := by
      refine le_antisymm
        (csSup_le (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hx₀_max trivial))
        (le_csSup ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hx₀_max trivial⟩ ⟨x₀, rfl⟩)
    have hle_ae : ∀ᵐ ω ∂μ, h f ω ≤ f x₀ := by
      filter_upwards [hK_ae] with ω ⟨hsub, hne, _, _⟩
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨Λ, hΛ, rfl⟩
      have hfle : f ≤ f x₀ • (1 : C(X, ℝ)) := fun x ↦ by simpa using hx₀_max (Set.mem_univ x)
      simpa [map_smul, (hsub hΛ).2] using ContinuousMap.probStateSet_monotone (hsub hΛ) hfle
    have hge_int : f x₀ ≤ p f := by
      have hxK : (ContinuousMap.diracState x₀).val ∈ Kbar := by
        rw [hKbar_eq]; exact (ContinuousMap.diracState x₀).property
      simpa using hxK.2 f
    have hdiff_nn : 0 ≤ᵐ[μ] fun ω ↦ f x₀ - h f ω := by
      filter_upwards [hle_ae] with ω hω; exact sub_nonneg.2 hω
    have hdiff_int : Integrable (fun ω ↦ f x₀ - h f ω) μ :=
      (integrable_const (f x₀)).sub (h_int f)
    have hdiff_zero : ∫ ω, (f x₀ - h f ω) ∂μ = 0 := by
      have h1 : ∫ ω, (f x₀ - h f ω) ∂μ = f x₀ - p f := by
        rw [integral_sub (integrable_const _) (h_int f)]; simp [p]
      have h2 : 0 ≤ ∫ ω, (f x₀ - h f ω) ∂μ := integral_nonneg_of_ae hdiff_nn
      linarith
    have hae0 : (fun ω ↦ f x₀ - h f ω) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).1 hdiff_zero
    filter_upwards [hae0] with ω hω
    rw [hmax_eq]
    exact (sub_eq_zero.1 hω).symm
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  have hD_ae : ∀ᵐ ω ∂μ, ∀ f ∈ D, h f ω = sSup (Set.range f) :=
    (ae_ball_iff hD_count).2 fun f _ ↦ h_ae_max f
  filter_upwards [hK_ae, hD_ae] with ω ⟨hsub, hne, hcl, hconv⟩ hωD
  refine Set.Subset.antisymm hsub fun Λ hΛ ↦ ?_
  by_contra hnot
  obtain ⟨ℓ, u, hKlt, hΛu⟩ := geometric_hahn_banach_closed_point hconv hcl hnot
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply ℓ
  have hKcomp : IsCompact (K ω) := ContinuousMap.isCompact_probStateSet.of_isClosed_subset hcl hsub
  obtain ⟨Λ₀, hΛ₀K, hΛ₀max⟩ := hKcomp.exists_isMaxOn hne
    (WeakDual.continuous_eval (𝕜 := ℝ) continuous_id f).continuousOn
  have hh_lt : h f ω < u := by
    have hheq : h f ω = Λ₀ f := le_antisymm
      (csSup_le (hne.image _) (by rintro _ ⟨φ, hφ, rfl⟩; exact hΛ₀max hφ))
      (le_csSup (hbdd f ω hsub) ⟨Λ₀, hΛ₀K, rfl⟩)
    rw [hheq, ← hf Λ₀]; exact hKlt Λ₀ hΛ₀K
  have hu_le : u < sSup (Set.range f) := by
    obtain ⟨x₀, -, hx₀_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
    have hΛle : Λ f ≤ f x₀ := by
      have hfle : f ≤ f x₀ • (1 : C(X, ℝ)) := fun x ↦ by simpa using hx₀_max (Set.mem_univ x)
      simpa [map_smul, hΛ.2] using ContinuousMap.probStateSet_monotone hΛ hfle
    have hfx₀ : f x₀ ≤ sSup (Set.range f) :=
      le_csSup ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hx₀_max trivial⟩ ⟨x₀, rfl⟩
    rw [hf Λ] at hΛu
    linarith
  let δ : ℝ := (sSup (Set.range f) - h f ω) / 3
  have hδdef : δ = (sSup (Set.range f) - h f ω) / 3 := rfl
  have hδpos : 0 < δ := by linarith
  obtain ⟨g, hgD, hgf⟩ := Metric.mem_closure_iff.1 (hD_dense f) δ hδpos
  rw [dist_eq_norm, norm_sub_rev] at hgf
  have hhg : h g ω ≤ h f ω + δ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hdiff : φ g - φ f ≤ ‖g - f‖ := by
      rw [← map_sub]
      exact (le_abs_self _).trans (ContinuousMap.probStateSet_abs_apply_le_norm (hsub hφ) (g - f))
    have hφf : φ f ≤ h f ω := le_csSup (hbdd f ω hsub) ⟨φ, hφ, rfl⟩
    linarith
  have hsup_f : sSup (Set.range f) ≤ sSup (Set.range g) + δ := by
    obtain ⟨x₀, -, hx₀_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
    obtain ⟨y₀, -, hy₀_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
    have hsup_f_eq : sSup (Set.range f) ≤ f x₀ :=
      csSup_le (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hx₀_max trivial)
    have hsup_g_ge : g x₀ ≤ sSup (Set.range g) :=
      le_csSup ⟨g y₀, by rintro _ ⟨y, rfl⟩; exact hy₀_max trivial⟩ ⟨x₀, rfl⟩
    have hdiff : f x₀ - g x₀ ≤ ‖g - f‖ := by
      have := ContinuousMap.norm_coe_le_norm (g - f) x₀
      rw [Real.norm_eq_abs] at this
      have h1 : -(g x₀ - f x₀) ≤ |g x₀ - f x₀| := neg_le_abs _
      change |g x₀ - f x₀| ≤ ‖g - f‖ at this
      linarith
    linarith
  have heq_g := hωD g hgD
  linarith

/-- **Bader–Duchesne–Lécureux Lemma (hyperspace measure form)**: on a compact metrizable
`G`-boundary `X`, every `G`-invariant Borel probability measure `μ` on
`ContinuousMap.CompactConvexProbStates X` is concentrated at the full state space
`CompactConvexProbStates.top`. -/
theorem MulAction.IsBoundaryAction.ae_eq_top_of_invariant_measure_compactConvexProbStates
    {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X]
    (hbd : MulAction.IsBoundaryAction G X)
    [MeasurableSpace (ContinuousMap.CompactConvexProbStates X)]
    [BorelSpace (ContinuousMap.CompactConvexProbStates X)]
    (μ : Measure (ContinuousMap.CompactConvexProbStates X))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G (ContinuousMap.CompactConvexProbStates X) μ] :
    have _ : Nonempty X := hbd.1
    ∀ᵐ K ∂μ, K = ContinuousMap.CompactConvexProbStates.top := by
  have _ : Nonempty X := hbd.1
  have _ : MeasurableConstSMul G (ContinuousMap.CompactConvexProbStates X) :=
    ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  have hae := hbd.ae_eq_probStateSet_of_invariant_measure μ
    (fun K : ContinuousMap.CompactConvexProbStates X ↦ K.carrier)
    (Eventually.of_forall fun K ↦ ⟨K.subset_probStateSet, K.nonempty, K.isClosed, K.convex⟩)
    (fun g ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun f ↦ (ContinuousMap.CompactConvexProbStates.continuous_supportFun f).measurable)
  filter_upwards [hae] with K hK
  exact ContinuousMap.CompactConvexProbStates.ext hK

end BaderDuchesneLecureux

/-! ### Section 4: Amenable vs. Non-Amenable Furstenberg Boundary Benchmarks -/

section Benchmarks

/-- If a discrete group `G` admits counting-measure Følner sets (i.e. is amenable), then its
universal Furstenberg boundary `Group.FurstenbergBoundary G` is a subsingleton (hence a singleton
by nonemptiness). -/
theorem Group.subsingleton_furstenbergBoundary_of_hasFoelnerSets {G : Type u} [Group G]
    (hG : TauCeti.HasFoelnerSets G) :
    Subsingleton (Group.FurstenbergBoundary G) := by
  have hrad : Group.amenableRadical G = ⊤ := Group.amenableRadical_eq_top_iff_hasFoelnerSets.2 hG
  have hfix : ∀ (g : G) (x : Group.FurstenbergBoundary G), g • x = x := fun g x ↦
    (Group.ker_furstenbergBoundary_eq_amenableRadical G g).2 (hrad ▸ Subgroup.mem_top g) x
  have hmin : MulAction.IsMinimal G (Group.FurstenbergBoundary G) :=
    (Group.isBoundaryAction_furstenbergBoundary G).isMinimal
  refine ⟨fun x y ↦ ?_⟩
  have horb : MulAction.orbit G x = {x} := by
    ext z
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hfix g x, fun hz ↦ ⟨1, hz ▸ one_smul G x⟩⟩
  have hy : y ∈ closure (MulAction.orbit G x) := (hmin.dense_orbit x) y
  rw [horb, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hy
  exact hy.symm

/-- The universal Furstenberg boundary of `Multiplicative ℤ` is a subsingleton. -/
theorem Group.subsingleton_furstenbergBoundary_multiplicative_int :
    Subsingleton (Group.FurstenbergBoundary (Multiplicative ℤ)) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  exact Group.subsingleton_furstenbergBoundary_of_hasFoelnerSets
    (TauCeti.amenable_iff_hasFoelnerSets.1 inferInstance)

/-- If a discrete group `G` fails to admit counting-measure Følner sets (i.e. is non-amenable),
then its universal Furstenberg boundary `Group.FurstenbergBoundary G` is nontrivial. -/
theorem Group.nontrivial_furstenbergBoundary_of_not_hasFoelnerSets {G : Type u} [Group G]
    (hG : ¬ TauCeti.HasFoelnerSets G) :
    Nontrivial (Group.FurstenbergBoundary G) := by
  have hne_top : Group.amenableRadical G ≠ ⊤ := fun h ↦
    hG (Group.amenableRadical_eq_top_iff_hasFoelnerSets.1 h)
  have hex : ∃ g : G, g ∉ Group.amenableRadical G := by
    by_contra h
    push Not at h
    exact hne_top (eq_top_iff.2 fun g _ ↦ h g)
  obtain ⟨g, hg⟩ := hex
  have hnot : ¬ ∀ x : Group.FurstenbergBoundary G, g • x = x := fun hfix ↦
    hg ((Group.ker_furstenbergBoundary_eq_amenableRadical G g).1 hfix)
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  exact ⟨⟨g • x, x, hx⟩⟩

/-- The universal Furstenberg boundary of the non-abelian free group `FreeGroup (Fin 2)` is
nontrivial. -/
theorem Group.nontrivial_furstenbergBoundary_freeGroup_two :
    Nontrivial (Group.FurstenbergBoundary (FreeGroup (Fin 2))) := by
  let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  exact Group.nontrivial_furstenbergBoundary_of_not_hasFoelnerSets fun hF ↦
    TauCeti.not_amenable_freeGroup (TauCeti.amenable_iff_hasFoelnerSets.2 hF)

end Benchmarks

