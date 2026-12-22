/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
public import PaperLib.MeasureTheory.Measure.DiracCombination

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite-Atomic Richter Moment Representation on Arbitrary Measurable Spaces

Establishes Richter's finite-atomic moment representation theorem under standard Lean axioms on an
arbitrary measurable space `(X, Σ)` without topological, countability, or regularity assumptions on
`X` or the measure `μ`.

Given a finite family of `μ`-integrable real-valued functions `Φ : X → ι → ℝ` (or a Bochner
`μ`-integrable map `Φ : X → E` into a finite-dimensional real normed space `E`), we first prove by
induction on `Module.finrank ℝ (Submodule.span ℝ (Set.range Φ))` and finite-dimensional geometric
Hahn–Banach separation from the interior of the spanning pointed cone that the moment vector lies
in `PointedCone.hull ℝ (Set.range Φ)`. Combining this membership theorem with the conic
Carathéodory theorem (`PointedCone.exists_linearIndependent_pos_sum_of_mem_hull`) yields at most
`Fintype.card ι` (or `Module.finrank ℝ E`) nodes in `X` with strictly positive weights and linearly
independent evaluations matching all `μ`-integrals. Specializing to finite-dimensional subspaces
`V : Submodule ℝ (X → ℝ)` identifies the truncated moment cone with the pointed conic hull of point
evaluations and provides concrete positive and `k = 0` sharpness witnesses.

## Main definitions

- `MeasureTheory.RepresentsSubspaceMoments`: predicate that a measure `μ` integrates every function
  in a subspace `V : Submodule ℝ (X → ℝ)` and matches a functional `L : Module.Dual ℝ V`.
- `MeasureTheory.realQuadPolySubspace`, `MeasureTheory.unitIntervalQuadMomentFunctional`,
  `MeasureTheory.boolSignSubspace`: concrete polynomial and discrete sign benchmark subspaces and
  moment functionals witnessing positive quadrature and `k = 0` sharpness.

## Main results

- `MeasureTheory.integral_mem_pointedCone_hull_range`,
  `MeasureTheory.integral_mem_pointedCone_hull_range_of_finiteDimensional`: conic-hull membership of
  coordinatewise and finite-dimensional Bochner integrals.
- `MeasureTheory.exists_pos_sum_eval_of_integrable`, `MeasureTheory.exists_pos_sum_of_integrable`:
  Richter's finite-atomic moment representation theorem in coordinate and finite-dimensional
  Bochner forms.
- `MeasureTheory.exists_pos_sum_eval_of_representsSubspaceMoments`,
  `MeasureTheory.exists_weightedDiracSum_of_representsSubspaceMoments`,
  `MeasureTheory.exists_weightedDiracSum_of_representsSubspaceMoments_of_measurableSingleton`,
  `MeasureTheory.setOf_exists_representsSubspaceMoments_eq_hull`: Richter's subspace theorem,
  finite weighted Dirac realizations, and characterization of the truncated moment cone as the
  pointed conic hull of point evaluations.
- `MeasureTheory.exists_pos_quadrature_unitIntervalQuadPoly`,
  `MeasureTheory.eq_zero_of_pos_linearIndependent_eval_boolSignSubspace_zero`: concrete positive
  quadrature witness on `[0, 1]` and `k = 0` sharpness witness on `Bool`.

## References

- Hans Richter, *Parameterfreie Abschätzung und Realisierung von Erwartungswerten*,
  Blätter der DGVFM (1957), doi:10.1007/bf02808864.
- W. W. Rogosinski, *Moments of non-negative mass*,
  Proc. R. Soc. Lond. A (1958), doi:10.1098/rspa.1958.0062.
- Konrad Schmüdgen, *The Moment Problem*, Springer (2017), doi:10.1007/978-3-319-64546-9.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  doi:10.1515/9781400873173.
- V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag (2007),
  ISBN 978-3-540-34513-8, doi:10.1007/978-3-540-34514-5.
* Philipp J. di Dio, *Absolutely Continuous Representing Measures of Moment Sequences with an
  Emphasis on the Regularity of the Densities*, arXiv:2411.03145 (2024) (source licensed under
  CC BY 4.0).

## Tags

Richter theorem, Tchakaloff quadrature, truncated moment problem, conic hull, Dirac measure
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Spanning pointed cones and coordinate integral membership -/

section ConicHull

/-- Every linear functional on `ι → ℝ` commutes with coordinatewise Bochner integration. -/
private lemma linearMap_apply_pi_integral {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (μ : Measure X) {Φ : X → ι → ℝ} (hΦ : ∀ i, Integrable (fun x ↦ Φ x i) μ)
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun x ↦ ℓ (Φ x)) μ ∧
      ℓ (fun i ↦ ∫ x, Φ x i ∂μ) = ∫ x, ℓ (Φ x) ∂μ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hexpand : ∀ w : ι → ℝ, ℓ w = ∑ i : ι, w i * ℓ (Pi.single i 1) := fun w ↦ by
    have hw : w = ∑ i : ι, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hfun : (fun x ↦ ℓ (Φ x)) = fun x ↦ ∑ i : ι, Φ x i * ℓ (Pi.single i 1) :=
    funext fun x ↦ hexpand (Φ x)
  have hint : Integrable (fun x ↦ ℓ (Φ x)) μ := by
    rw [hfun]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hΦ i).mul_const _
  refine ⟨hint, ?_⟩
  rw [hexpand, hfun, integral_finsetSum Finset.univ fun i _ ↦ (hΦ i).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const]

/-- The coordinatewise integral vector `(fun i ↦ ∫ x, Φ x i ∂μ)` lies in the linear span of
`Set.range Φ`. -/
private lemma integral_mem_span_range {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (μ : Measure X) {Φ : X → ι → ℝ} (hΦ : ∀ i, Integrable (fun x ↦ Φ x i) μ) :
    (fun i ↦ ∫ x, Φ x i ∂μ) ∈ Submodule.span ℝ (Set.range Φ) := by
  by_contra hv₀
  obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_notMem hv₀
  have hℓ_zero : ∀ x : X, ℓ (Φ x) = 0 := fun x ↦
    hℓ_ker (Submodule.subset_span ⟨x, rfl⟩)
  have hcomm := (linearMap_apply_pi_integral μ hΦ ℓ).2
  simp only [hℓ_zero, integral_zero] at hcomm
  exact hℓ_ne hcomm

/-- An `ℝ`-linear map carries `PointedCone.hull ℝ (Set.range Φ)` into
`PointedCone.hull ℝ (Set.range Ψ)` whenever it intertwines `Φ` and `Ψ`. -/
private lemma linearMap_mem_pointedCone_hull_range {X E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {Φ : X → E} {Ψ : X → F} (hcomp : ∀ x, T (Φ x) = Ψ x)
    {u : E} (hu : u ∈ PointedCone.hull ℝ (Set.range Φ)) :
    T u ∈ PointedCone.hull ℝ (Set.range Ψ) := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨x, rfl⟩
    rw [hcomp]
    exact PointedCone.subset_hull ⟨x, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add z₁ z₂ _ _ hz₁ hz₂ =>
    rw [map_add]
    exact (PointedCone.hull ℝ (Set.range Ψ)).add_mem hz₁ hz₂
  | smul r z _ hz =>
    change T ((r : ℝ) • z) ∈ PointedCone.hull ℝ (Set.range Ψ)
    rw [map_smul]
    exact (PointedCone.hull ℝ (Set.range Ψ)).smul_mem r.val_nonneg hz

/-- Base case: if `Submodule.span ℝ (Set.range Φ)` has dimension `0`, the moment vector is `0` and
hence lies in `PointedCone.hull ℝ (Set.range Φ)`. -/
private lemma integral_mem_pointedCone_hull_of_finrank_eq_zero {X ι : Type*} [MeasurableSpace X]
    [Finite ι] (μ : Measure X) {Φ : X → ι → ℝ} (hΦ : ∀ i, Integrable (fun x ↦ Φ x i) μ)
    (hzero : Module.finrank ℝ (Submodule.span ℝ (Set.range Φ)) = 0) :
    (fun i ↦ ∫ x, Φ x i ∂μ) ∈ PointedCone.hull ℝ (Set.range Φ) := by
  have hv₀_W := integral_mem_span_range μ hΦ
  rw [Submodule.finrank_eq_zero.mp hzero, Submodule.mem_bot] at hv₀_W
  rw [hv₀_W]
  exact Submodule.zero_mem _

/-- If `S` spans a finite-dimensional real normed vector space `W`, then `PointedCone.hull ℝ S`
has nonempty topological interior in `W`. -/
private lemma nonempty_interior_pointedCone_hull_of_span_eq_top {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Set W}
    (hspan : Submodule.span ℝ S = ⊤) :
    (interior (PointedCone.hull ℝ S : Set W)).Nonempty := by
  obtain ⟨B, hBS, hspanB, hliB⟩ := exists_linearIndependent ℝ S
  rw [hspan] at hspanB
  have hfinB : B.Finite := hliB.finite
  let _ : Fintype B := hfinB.fintype
  have hspan_coe : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : B → W)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact hspanB.ge
  let b : Module.Basis B ℝ W := Module.Basis.mk hliB hspan_coe
  let e : (B → ℝ) ≃L[ℝ] W := b.equivFun.symm.toContinuousLinearEquiv
  let U : Set (B → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hone_U : (fun _ : B ↦ (1 : ℝ)) ∈ U := fun _ _ ↦ zero_lt_one
  have himg_open : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU_open
  have himg_sub : e '' U ⊆ (PointedCone.hull ℝ S : Set W) := by
    rintro _ ⟨α, hα, rfl⟩
    have hrepr : e α = ∑ j : B, α j • b j := by
      change b.equivFun.symm α = ∑ j : B, α j • b j
      rw [Module.Basis.equivFun_symm_apply]
    rw [hrepr]
    refine Submodule.sum_mem (PointedCone.hull ℝ S) fun j _ ↦ ?_
    have hbj : b j ∈ S := by
      rw [Module.Basis.mk_apply]
      exact hBS j.property
    exact (PointedCone.hull ℝ S).smul_mem (le_of_lt (hα j (Set.mem_univ j)))
      (PointedCone.subset_hull hbj)
  exact ⟨e (fun _ ↦ 1), mem_interior.mpr ⟨e '' U, himg_sub, himg_open, ⟨_, hone_U, rfl⟩⟩⟩

/-- Boundary Hahn–Banach separation for a spanning pointed cone in a real normed space: any vector
outside `interior C` can be separated by a nonzero continuous linear functional that is nonpositive
at `v` and nonnegative on `C`. -/
private lemma exists_clm_nonpos_nonneg_of_notMem_interior_cone {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : PointedCone ℝ W} (hint_ne : (interior (C : Set W)).Nonempty)
    {v : W} (hv : v ∉ interior (C : Set W)) :
    ∃ f : StrongDual ℝ W,
      (∃ u₁ : W, f u₁ ≠ 0) ∧ f v ≤ 0 ∧ ∀ w ∈ C, 0 ≤ f w := by
  -- Step 1: Separate `v` from the open convex set `interior C` via geometric Hahn–Banach.
  have hconv_C : Convex ℝ (C : Set W) := ConvexCone.convex (C : ConvexCone ℝ W)
  obtain ⟨f, hf_sep⟩ :=
    geometric_hahn_banach_point_open hconv_C.interior isOpen_interior hv
  rcases hint_ne with ⟨u₀, hu₀⟩
  have hfu₀ : f v < f u₀ := hf_sep u₀ hu₀
  have hne : ∃ u₁ : W, f u₁ ≠ 0 := ⟨u₀ - v, by rw [map_sub]; linarith⟩
  -- Step 2: Deduce `f v ≤ 0` by positive scaling of `u₀ ∈ interior C`.
  have hfv_nonpos : f v ≤ 0 := by
    by_contra hfv_pos
    push Not at hfv_pos
    rcases le_or_gt (f u₀) 0 with hfu₀_le | hfu₀_pos
    · linarith
    · let t : ℝ := f v / (2 * f u₀)
      have ht_pos : 0 < t := div_pos hfv_pos (mul_pos zero_lt_two hfu₀_pos)
      have htu₀_int : t • u₀ ∈ interior (C : Set W) := by
        rw [mem_interior] at hu₀ ⊢
        rcases hu₀ with ⟨O, hOC, hO_open, hu₀O⟩
        let hm : W ≃ₜ W := Homeomorph.smulOfNeZero t ht_pos.ne'
        refine ⟨hm '' O, ?_, hm.isOpenMap O hO_open, ⟨u₀, hu₀O, rfl⟩⟩
        rintro _ ⟨z, hzO, rfl⟩
        exact C.smul_mem ht_pos.le (hOC hzO)
      have hlt := hf_sep (t • u₀) htu₀_int
      rw [map_smul, smul_eq_mul] at hlt
      have hcalc : t * f u₀ = f v / 2 := by
        dsimp [t]
        field_simp [hfu₀_pos.ne']
      linarith
  -- Step 3: Deduce `0 ≤ f w` for all `w ∈ C` by translating `u₀` along rays `R • w`.
  have hfw_nonneg : ∀ w ∈ C, 0 ≤ f w := by
    intro w hw
    by_contra hfw_neg
    push Not at hfw_neg
    have hnum_pos : 0 < f u₀ - f v + 1 := by linarith
    let R : ℝ := (f u₀ - f v + 1) / (-f w)
    have hR_pos : 0 < R := div_pos hnum_pos (neg_pos.mpr hfw_neg)
    have hshift_int : u₀ + R • w ∈ interior (C : Set W) := by
      rw [mem_interior] at hu₀ ⊢
      rcases hu₀ with ⟨O, hOC, hO_open, hu₀O⟩
      let ht := Homeomorph.addRight (R • w)
      refine ⟨ht '' O, ?_, ht.isOpenMap O hO_open, ⟨u₀, hu₀O, rfl⟩⟩
      rintro _ ⟨z, hzO, rfl⟩
      exact C.add_mem (hOC hzO) (C.smul_mem hR_pos.le hw)
    have hlt := hf_sep (u₀ + R • w) hshift_int
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hcalc : R * f w = -(f u₀ - f v + 1) := by
      dsimp [R]
      rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hfw_neg.ne]
    linarith
  exact ⟨f, hne, hfv_nonpos, hfw_nonneg⟩

/-- Inductive engine on span dimension for `integral_mem_pointedCone_hull_range`. -/
private lemma integral_mem_pointedCone_hull_range_aux {X ι : Type*} [MeasurableSpace X]
    [Finite ι] (μ : Measure X) :
    ∀ (m : ℕ) {Φ : X → ι → ℝ},
      (∀ i, Integrable (fun x ↦ Φ x i) μ) →
      Module.finrank ℝ (Submodule.span ℝ (Set.range Φ)) ≤ m →
      (fun i ↦ ∫ x, Φ x i ∂μ) ∈ PointedCone.hull ℝ (Set.range Φ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro m
  induction m with
  | zero =>
    intro Φ hΦ hdim
    exact integral_mem_pointedCone_hull_of_finrank_eq_zero μ hΦ (Nat.eq_zero_of_le_zero hdim)
  | succ m ih =>
    intro Φ hΦ hdim
    let W : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (Set.range Φ)
    let v₀ : ι → ℝ := fun i ↦ ∫ x, Φ x i ∂μ
    have hv₀_W : v₀ ∈ W := integral_mem_span_range μ hΦ
    by_cases hW_zero : Module.finrank ℝ W = 0
    · exact integral_mem_pointedCone_hull_of_finrank_eq_zero μ hΦ hW_zero
    · -- Step 1: Work inside the spanning subspace `W` where `C = cone(Ψ(X))` has nonempty interior.
      let Ψ : X → W := fun x ↦ ⟨Φ x, Submodule.subset_span ⟨x, rfl⟩⟩
      let C : PointedCone ℝ W := PointedCone.hull ℝ (Set.range Ψ)
      let v : W := ⟨v₀, hv₀_W⟩
      have hspan_Ψ : Submodule.span ℝ (Set.range Ψ) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨w, hw⟩ -
        have hmem_map : w ∈ (Submodule.span ℝ (Set.range Ψ)).map W.subtype := by
          refine Submodule.span_le.mpr ?_ hw
          rintro _ ⟨x, rfl⟩
          exact ⟨Ψ x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
        rcases hmem_map with ⟨u, hu, hu_eq⟩
        exact (Subtype.ext hu_eq : u = ⟨w, hw⟩) ▸ hu
      have hint_C : (interior (C : Set W)).Nonempty :=
        nonempty_interior_pointedCone_hull_of_span_eq_top hspan_Ψ
      by_cases hv_int : v ∈ interior (C : Set W)
      · exact linearMap_mem_pointedCone_hull_range W.subtype (fun _ ↦ rfl) (interior_subset hv_int)
      · -- Step 2: Separate `v ∉ interior C` by `f ∈ W*` and deduce `f ∘ Ψ = 0` `μ`-a.e.
        obtain ⟨f, ⟨u₁, hu₁_ne⟩, hfv_nonpos, hfw_nonneg⟩ :=
          exists_clm_nonpos_nonneg_of_notMem_interior_cone hint_C hv_int
        obtain ⟨F, hF_ext⟩ := f.toLinearMap.exists_extend
        have hF_apply : ∀ u : W, F (u : ι → ℝ) = f u := fun u ↦
          congr($hF_ext u)
        let g : X → ℝ := fun x ↦ F (Φ x)
        have hg_eq : ∀ x : X, g x = f (Ψ x) := fun x ↦ hF_apply (Ψ x)
        have hg_nonneg : 0 ≤ g := fun x ↦ by
          rw [Pi.zero_apply, hg_eq x]
          exact hfw_nonneg (Ψ x) (PointedCone.subset_hull ⟨x, rfl⟩)
        obtain ⟨hg_int, hg_integral⟩ := linearMap_apply_pi_integral μ hΦ F
        have hint_le : ∫ x, g x ∂μ ≤ 0 := by
          have hv_eq : F v₀ = f v := hF_apply v
          linarith [hg_integral]
        have hint_zero : ∫ x, g x ∂μ = 0 := le_antisymm hint_le (integral_nonneg hg_nonneg)
        have hg_ae : g =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint_zero
        have hnull : μ {x : X | g x ≠ 0} = 0 := ae_iff.mp hg_ae
        -- Step 3: Restrict `Φ` to a measurable full-measure subset `S₀` where `f (Ψ x) = 0`.
        let N : Set X := toMeasurable μ {x : X | g x ≠ 0}
        let S₀ : Set X := Nᶜ
        have hS₀_meas : MeasurableSet S₀ := (measurableSet_toMeasurable μ _).compl
        have hS₀_compl : μ S₀ᶜ = 0 := by
          rw [compl_compl, measure_toMeasurable, hnull]
        have hS₀_zero : ∀ x ∈ S₀, f (Ψ x) = 0 := by
          intro x hxS₀
          rw [← hg_eq x]
          by_contra hgx
          exact hxS₀ (subset_toMeasurable μ {y : X | g y ≠ 0} hgx)
        let Φ' : X → ι → ℝ := S₀.indicator Φ
        have hΦ'_coord : ∀ x i, Φ' x i = S₀.indicator (fun y ↦ Φ y i) x := fun x i ↦ by
          by_cases hx : x ∈ S₀ <;> simp [Φ', hx]
        have hΦ'_int : ∀ i, Integrable (fun x ↦ Φ' x i) μ := fun i ↦ by
          simp_rw [hΦ'_coord]
          exact (hΦ i).indicator hS₀_meas
        have hΦ'_integral : (fun i ↦ ∫ x, Φ' x i ∂μ) = v₀ := by
          ext i
          refine integral_congr_ae ?_
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx ↦ ?_) hS₀_compl
          intro hxS₀
          apply hx
          rw [hΦ'_coord, Set.indicator_of_mem hxS₀]
        -- Step 4: Drop the span dimension into `ker f < W` and apply the induction hypothesis.
        let K : Submodule ℝ (ι → ℝ) := (LinearMap.ker f.toLinearMap).map W.subtype
        have hspan_le_K : Submodule.span ℝ (Set.range Φ') ≤ K := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨x, rfl⟩
          dsimp [Φ']
          by_cases hx : x ∈ S₀
          · rw [Set.indicator_of_mem hx]
            exact ⟨Ψ x, hS₀_zero x hx, rfl⟩
          · rw [Set.indicator_of_notMem hx]
            exact K.zero_mem
        have hK_lt_W : K < W := by
          refine lt_of_le_of_ne (Submodule.map_subtype_le W _) fun hKW ↦ ?_
          have hu₁_K : (u₁ : ι → ℝ) ∈ K := hKW.symm ▸ u₁.property
          rcases hu₁_K with ⟨z, hz_ker, hz_eq⟩
          have hzu₁ : z = u₁ := Subtype.ext hz_eq
          rw [hzu₁] at hz_ker
          exact hu₁_ne hz_ker
        have hdim' : Module.finrank ℝ (Submodule.span ℝ (Set.range Φ')) ≤ m := by
          have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range Φ')) < Module.finrank ℝ W :=
            (Submodule.finrank_mono hspan_le_K).trans_lt
              (Submodule.finrank_lt_finrank_of_lt hK_lt_W)
          exact Nat.le_of_lt_succ (hlt.trans_le hdim)
        have hmem' : (fun i ↦ ∫ x, Φ' x i ∂μ) ∈ PointedCone.hull ℝ (Set.range Φ') :=
          ih hΦ'_int hdim'
        rw [hΦ'_integral] at hmem'
        have hhull_le : PointedCone.hull ℝ (Set.range Φ') ≤ PointedCone.hull ℝ (Set.range Φ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨x, rfl⟩
          dsimp [Φ']
          by_cases hx : x ∈ S₀
          · rw [Set.indicator_of_mem hx]
            exact PointedCone.subset_hull ⟨x, rfl⟩
          · rw [Set.indicator_of_notMem hx]
            exact Submodule.zero_mem _
        exact hhull_le hmem'

/-- **Conic-hull membership of moment vectors**: for any measurable space `X`, measure `μ`, finite
index type `ι`, and map `Φ : X → ι → ℝ` with `μ`-integrable coordinates, the moment vector
`(fun i ↦ ∫ x, Φ x i ∂μ)` belongs to `PointedCone.hull ℝ (Set.range Φ)`. -/
theorem integral_mem_pointedCone_hull_range {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (μ : Measure X) {Φ : X → ι → ℝ} (hΦ : ∀ i, Integrable (fun x ↦ Φ x i) μ) :
    (fun i ↦ ∫ x, Φ x i ∂μ) ∈ PointedCone.hull ℝ (Set.range Φ) :=
  integral_mem_pointedCone_hull_range_aux μ _ hΦ le_rfl

/-- **Bochner conic-hull membership in finite dimensions**: for any measurable space `X`, measure
`μ`, finite-dimensional real normed space `E`, and Bochner `μ`-integrable map `Φ : X → E`, the
integral `∫ x, Φ x ∂μ` belongs to `PointedCone.hull ℝ (Set.range Φ)`. -/
theorem integral_mem_pointedCone_hull_range_of_finiteDimensional {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) {Φ : X → E} (hΦ : Integrable Φ μ) :
    (∫ x, Φ x ∂μ) ∈ PointedCone.hull ℝ (Set.range Φ) := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let proj : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) i).comp
      (e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
  have hcoord_int : ∀ i, Integrable (fun x ↦ e (Φ x) i) μ :=
    fun i ↦ (proj i).integrable_comp hΦ
  have hmem_coord :
      (fun i ↦ ∫ x, e (Φ x) i ∂μ) ∈ PointedCone.hull ℝ (Set.range fun x ↦ e (Φ x)) :=
    integral_mem_pointedCone_hull_range μ hcoord_int
  have hcomm : e (∫ x, Φ x ∂μ) = fun i ↦ ∫ x, e (Φ x) i ∂μ := by
    ext i
    exact ((proj i).integral_comp_comm hΦ).symm
  rw [← hcomm] at hmem_coord
  simpa using
    linearMap_mem_pointedCone_hull_range e.symm.toLinearMap
      (fun x ↦ e.symm_apply_apply (Φ x)) hmem_coord

end ConicHull

/-! ### 2. Richter's theorem: coordinate and finite-dimensional vector forms -/

section RichterVector

/-- **Richter's theorem (coordinate form)**: for any measurable space `X`, measure `μ`, finite
index type `ι`, and coordinatewise `μ`-integrable map `Φ : X → ι → ℝ`, there exist
`k ≤ Fintype.card ι`, nodes `x : Fin k → X`, and strictly positive weights `c : Fin k → ℝ` with
`LinearIndependent ℝ (Φ ∘ x)` such that `∫ y, Φ y i ∂μ = ∑ j, c j * Φ (x j) i` for all `i : ι`. -/
theorem exists_pos_sum_eval_of_integrable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) {Φ : X → ι → ℝ} (hΦ : ∀ i, Integrable (fun x ↦ Φ x i) μ) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card ι) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧ LinearIndependent ℝ (Φ ∘ x) ∧
        ∀ i, ∫ y, Φ y i ∂μ = ∑ j, c j * Φ (x j) i := by
  have hmem := integral_mem_pointedCone_hull_range μ hΦ
  obtain ⟨k, hk_le, c, v, hc_pos, hv_mem, hli, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hmem
  rw [Module.finrank_pi] at hk_le
  choose x hx using hv_mem
  have hvx : Φ ∘ x = v := funext hx
  refine ⟨k, hk_le, x, c, hc_pos, hvx.symm ▸ hli, fun i ↦ ?_⟩
  have hi := congr_fun hsum.symm i
  simpa [hx] using hi

/-- **Richter's theorem (Bochner vector form)**: for any measurable space `X`, measure `μ`,
finite-dimensional real normed space `E`, and Bochner `μ`-integrable map `Φ : X → E`, there exist
`k ≤ Module.finrank ℝ E`, nodes `x : Fin k → X`, and strictly positive weights `c : Fin k → ℝ`
with `LinearIndependent ℝ (Φ ∘ x)` such that `∫ y, Φ y ∂μ = ∑ j, c j • Φ (x j)`. -/
theorem exists_pos_sum_of_integrable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) {Φ : X → E} (hΦ : Integrable Φ μ) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧ LinearIndependent ℝ (Φ ∘ x) ∧
        ∫ y, Φ y ∂μ = ∑ j, c j • Φ (x j) := by
  have hmem := integral_mem_pointedCone_hull_range_of_finiteDimensional μ hΦ
  obtain ⟨k, hk_le, c, v, hc_pos, hv_mem, hli, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hmem
  choose x hx using hv_mem
  have hvx : Φ ∘ x = v := funext hx
  refine ⟨k, hk_le, x, c, hc_pos, hvx.symm ▸ hli, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]

end RichterVector

/-! ### 3. Truncated subspace moment functionals and Richter's subspace theorem -/

section RichterSubspace

/-- Rewrite a pointwise quadrature identity on `V` as an equality in `Module.Dual ℝ V`. -/
private lemma eq_sum_smul_proj_comp_subtype {X ι : Type*} [Fintype ι]
    {V : Submodule ℝ (X → ℝ)} {L : Module.Dual ℝ V} {x : ι → X} {c : ι → ℝ}
    (hsum : ∀ f : V, L f = ∑ j, c j * (f : X → ℝ) (x j)) :
    L = ∑ j : ι, c j • ((LinearMap.proj (x j)).comp V.subtype) := by
  ext f
  simpa [LinearMap.sum_apply, smul_eq_mul] using hsum f

variable {X : Type*} [MeasurableSpace X]

/-- A measure `μ` on `X` represents the truncated moment functional `L : Module.Dual ℝ V` on a
subspace `V : Submodule ℝ (X → ℝ)` if every function in `V` is `μ`-integrable and `L` evaluates to
its Bochner integral against `μ`. -/
def RepresentsSubspaceMoments (V : Submodule ℝ (X → ℝ)) (μ : Measure X)
    (L : Module.Dual ℝ V) : Prop :=
  (∀ f : V, Integrable (f : X → ℝ) μ) ∧ ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ

/-- Definitional expansion of `RepresentsSubspaceMoments`. -/
theorem representsSubspaceMoments_def (V : Submodule ℝ (X → ℝ)) (μ : Measure X)
    (L : Module.Dual ℝ V) :
    RepresentsSubspaceMoments V μ L =
      ((∀ f : V, Integrable (f : X → ℝ) μ) ∧ ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ) :=
  id rfl

/-- Logical characterization of `RepresentsSubspaceMoments`. -/
theorem representsSubspaceMoments_iff {V : Submodule ℝ (X → ℝ)} {μ : Measure X}
    {L : Module.Dual ℝ V} :
    RepresentsSubspaceMoments V μ L ↔
      (∀ f : V, Integrable (f : X → ℝ) μ) ∧ ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ :=
  Iff.rfl

/-- The zero measure represents the zero moment functional on every subspace `V`. -/
theorem representsSubspaceMoments_zero (V : Submodule ℝ (X → ℝ)) :
    RepresentsSubspaceMoments V 0 0 :=
  ⟨fun _ ↦ integrable_zero_measure, fun _ ↦ by simp⟩

/-- `RepresentsSubspaceMoments` is closed under addition of measures and functionals. -/
theorem RepresentsSubspaceMoments.add {V : Submodule ℝ (X → ℝ)} {μ₁ μ₂ : Measure X}
    {L₁ L₂ : Module.Dual ℝ V} (h₁ : RepresentsSubspaceMoments V μ₁ L₁)
    (h₂ : RepresentsSubspaceMoments V μ₂ L₂) :
    RepresentsSubspaceMoments V (μ₁ + μ₂) (L₁ + L₂) :=
  ⟨fun f ↦ (h₁.1 f).add_measure (h₂.1 f), fun f ↦ by
    rw [LinearMap.add_apply, h₁.2 f, h₂.2 f, integral_add_measure (h₁.1 f) (h₂.1 f)]⟩

/-- `RepresentsSubspaceMoments` is closed under nonnegative real scaling of measures and
functionals. -/
theorem RepresentsSubspaceMoments.smul {V : Submodule ℝ (X → ℝ)} {μ : Measure X}
    {L : Module.Dual ℝ V} {c : ℝ} (hc : 0 ≤ c) (h : RepresentsSubspaceMoments V μ L) :
    RepresentsSubspaceMoments V (ENNReal.ofReal c • μ) (c • L) :=
  ⟨fun f ↦ (h.1 f).smul_measure ENNReal.ofReal_ne_top, fun f ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, h.2 f, integral_smul_measure,
      ENNReal.toReal_ofReal hc, smul_eq_mul]⟩

/-- When every function in `V` is measurable, `weightedDiracSum x c` with nonnegative weights `c`
represents `∑ j, c j • ((LinearMap.proj (x j)).comp V.subtype)` on `V`. -/
theorem representsSubspaceMoments_weightedDiracSum {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (X → ℝ)) (hmeas : ∀ f : V, Measurable (f : X → ℝ))
    (x : ι → X) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    RepresentsSubspaceMoments V (weightedDiracSum x c)
      (∑ j : ι, c j • ((LinearMap.proj (x j)).comp V.subtype)) := by
  refine ⟨fun f ↦ integrable_weightedDiracSum' x c (hmeas f).stronglyMeasurable, fun f ↦ ?_⟩
  rw [integral_weightedDiracSum_of_nonneg' x hc (hmeas f).stronglyMeasurable]
  simp [LinearMap.sum_apply, smul_eq_mul]

/-- When all singletons in `X` are measurable, `weightedDiracSum x c` with nonnegative weights `c`
represents `∑ j, c j • ((LinearMap.proj (x j)).comp V.subtype)` on `V` without any measurability
assumption on `V`. -/
theorem representsSubspaceMoments_weightedDiracSum_of_measurableSingleton
    [MeasurableSingletonClass X] {ι : Type*} [Fintype ι] (V : Submodule ℝ (X → ℝ))
    (x : ι → X) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    RepresentsSubspaceMoments V (weightedDiracSum x c)
      (∑ j : ι, c j • ((LinearMap.proj (x j)).comp V.subtype)) := by
  refine ⟨fun f ↦ integrable_weightedDiracSum x c (f : X → ℝ), fun f ↦ ?_⟩
  rw [integral_weightedDiracSum_of_nonneg x hc (f : X → ℝ)]
  simp [LinearMap.sum_apply, smul_eq_mul]

/-- **Richter's theorem for finite-dimensional function subspaces**: if `V : Submodule ℝ (X → ℝ)`
is finite-dimensional and `RepresentsSubspaceMoments V μ L`, then there exist
`k ≤ Module.finrank ℝ V`, nodes `x : Fin k → X`, and strictly positive weights `c : Fin k → ℝ`
with linearly independent restricted point evaluations on `V` such that
`L f = ∑ j, c j * (f : X → ℝ) (x j)` for every `f : V`. -/
theorem exists_pos_sum_eval_of_representsSubspaceMoments {V : Submodule ℝ (X → ℝ)}
    [FiniteDimensional ℝ V] {μ : Measure X} {L : Module.Dual ℝ V}
    (hL : RepresentsSubspaceMoments V μ L) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ V) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧
        LinearIndependent ℝ (fun j : Fin k ↦ (LinearMap.proj (x j)).comp V.subtype) ∧
        ∀ f : V, L f = ∑ j, c j * (f : X → ℝ) (x j) := by
  let b := Module.finBasis ℝ V
  let Φ : X → Fin (Module.finrank ℝ V) → ℝ := fun y i ↦ (b i : X → ℝ) y
  have hΦ : ∀ i, Integrable (fun y ↦ Φ y i) μ := fun i ↦ hL.1 (b i)
  obtain ⟨k, hk_le, x, c, hc_pos, hli_coord, hint_coord⟩ :=
    exists_pos_sum_eval_of_integrable μ hΦ
  rw [Fintype.card_fin] at hk_le
  have hli_eval : LinearIndependent ℝ (fun j : Fin k ↦ (LinearMap.proj (x j)).comp V.subtype) := by
    rw [Fintype.linearIndependent_iff] at hli_coord ⊢
    intro a ha
    refine hli_coord a ?_
    ext i
    have hi := congr($ha (b i))
    simpa [Φ, LinearMap.sum_apply, smul_eq_mul] using hi
  have heq : L = ∑ j : Fin k, c j • ((LinearMap.proj (x j)).comp V.subtype) := by
    refine b.ext fun i ↦ ?_
    rw [hL.2 (b i), hint_coord i]
    simp [Φ, LinearMap.sum_apply, smul_eq_mul]
  refine ⟨k, hk_le, x, c, hc_pos, hli_eval, fun f ↦ ?_⟩
  have hf := congr($heq f)
  simpa [LinearMap.sum_apply, smul_eq_mul] using hf

/-- **Richter's theorem with finite weighted Dirac realization (measurable subspace)**: when every
function in `V` is measurable and `RepresentsSubspaceMoments V μ L`, there exist
`k ≤ Module.finrank ℝ V`, nodes `x : Fin k → X`, and strictly positive weights `c : Fin k → ℝ`
with linearly independent restricted point evaluations such that `weightedDiracSum x c` represents
`L` on `V`. -/
theorem exists_weightedDiracSum_of_representsSubspaceMoments {V : Submodule ℝ (X → ℝ)}
    [FiniteDimensional ℝ V] (hmeas : ∀ f : V, Measurable (f : X → ℝ))
    {μ : Measure X} {L : Module.Dual ℝ V} (hL : RepresentsSubspaceMoments V μ L) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ V) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧
        LinearIndependent ℝ (fun j : Fin k ↦ (LinearMap.proj (x j)).comp V.subtype) ∧
        RepresentsSubspaceMoments V (weightedDiracSum x c) L := by
  obtain ⟨k, hk_le, x, c, hc_pos, hli, hsum⟩ :=
    exists_pos_sum_eval_of_representsSubspaceMoments hL
  refine ⟨k, hk_le, x, c, hc_pos, hli, ?_⟩
  rw [eq_sum_smul_proj_comp_subtype hsum]
  exact representsSubspaceMoments_weightedDiracSum V hmeas x fun j ↦ (hc_pos j).le

/-- **Richter's theorem with finite weighted Dirac realization (measurable singletons)**: when all
singletons in `X` are measurable and `RepresentsSubspaceMoments V μ L`, there exist
`k ≤ Module.finrank ℝ V`, nodes `x : Fin k → X`, and strictly positive weights `c : Fin k → ℝ`
with linearly independent restricted point evaluations such that `weightedDiracSum x c` represents
`L` on `V` without any measurability hypothesis on `V`. -/
theorem exists_weightedDiracSum_of_representsSubspaceMoments_of_measurableSingleton
    [MeasurableSingletonClass X] {V : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ V]
    {μ : Measure X} {L : Module.Dual ℝ V} (hL : RepresentsSubspaceMoments V μ L) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ V) (x : Fin k → X) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧
        LinearIndependent ℝ (fun j : Fin k ↦ (LinearMap.proj (x j)).comp V.subtype) ∧
        RepresentsSubspaceMoments V (weightedDiracSum x c) L := by
  obtain ⟨k, hk_le, x, c, hc_pos, hli, hsum⟩ :=
    exists_pos_sum_eval_of_representsSubspaceMoments hL
  refine ⟨k, hk_le, x, c, hc_pos, hli, ?_⟩
  rw [eq_sum_smul_proj_comp_subtype hsum]
  exact representsSubspaceMoments_weightedDiracSum_of_measurableSingleton V x fun j ↦ (hc_pos j).le

/-- **Truncated moment cone characterization**: for any finite-dimensional subspace
`V : Submodule ℝ (X → ℝ)` consisting of measurable functions, the set of linear functionals on `V`
representable by a measure on `X` equals the pointed conic hull of restricted point evaluations
`{x ↦ (LinearMap.proj x).comp V.subtype}`. -/
theorem setOf_exists_representsSubspaceMoments_eq_hull (V : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ V] (hmeas : ∀ f : V, Measurable (f : X → ℝ)) :
    {L : Module.Dual ℝ V | ∃ μ : Measure X, RepresentsSubspaceMoments V μ L} =
      (PointedCone.hull ℝ
        (Set.range (fun x : X ↦ (LinearMap.proj x).comp V.subtype)) :
          Set (Module.Dual ℝ V)) := by
  apply Set.Subset.antisymm
  · rintro L ⟨μ, hL⟩
    obtain ⟨k, _, x, c, hc_pos, _, hsum⟩ :=
      exists_pos_sum_eval_of_representsSubspaceMoments hL
    rw [eq_sum_smul_proj_comp_subtype hsum]
    refine Submodule.sum_mem (PointedCone.hull ℝ _) fun j _ ↦ ?_
    exact (PointedCone.hull ℝ _).smul_mem (hc_pos j).le (PointedCone.subset_hull ⟨x j, rfl⟩)
  · intro L hL
    induction hL using Submodule.span_induction with
    | mem ℓ hℓ =>
      rcases hℓ with ⟨x, rfl⟩
      refine ⟨Measure.dirac x, fun f ↦ integrable_dirac' (hmeas f).stronglyMeasurable eNorm_lt_top,
        fun f ↦ ?_⟩
      exact (integral_dirac' (f : X → ℝ) x (hmeas f).stronglyMeasurable).symm
    | zero =>
      exact ⟨0, representsSubspaceMoments_zero V⟩
    | add ℓ₁ ℓ₂ _ _ h₁ h₂ =>
      rcases h₁ with ⟨μ₁, hμ₁⟩
      rcases h₂ with ⟨μ₂, hμ₂⟩
      exact ⟨μ₁ + μ₂, hμ₁.add hμ₂⟩
    | smul r ℓ _ h =>
      rcases h with ⟨μ, hμ⟩
      exact ⟨ENNReal.ofReal (r : ℝ) • μ, hμ.smul r.val_nonneg⟩

end RichterSubspace

/-! ### 4. Concrete positive quadrature and `k = 0` sharpness witnesses -/

section Witnesses

/-- The `3`-dimensional quadratic polynomial subspace `span {1, id, fun x ↦ x ^ 2}` in
`ℝ → ℝ`. -/
def realQuadPolySubspace : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {1, id, fun x : ℝ ↦ x ^ 2}

/-- Definitional expansion of `realQuadPolySubspace`. -/
theorem realQuadPolySubspace_def :
    realQuadPolySubspace = Submodule.span ℝ {1, id, fun x : ℝ ↦ x ^ 2} := id rfl

/-- Membership characterization for `realQuadPolySubspace`. -/
theorem mem_realQuadPolySubspace_iff {f : ℝ → ℝ} :
    f ∈ realQuadPolySubspace ↔ f ∈ Submodule.span ℝ {1, id, fun x : ℝ ↦ x ^ 2} := Iff.rfl

private lemma linearIndependent_quadPolyBasis :
    LinearIndependent ℝ ![(1 : ℝ → ℝ), id, fun x : ℝ ↦ x ^ 2] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have hm1 := congr_fun hc (-1)
  simp [Fin.sum_univ_three] at h0 h1 hm1
  intro i; fin_cases i <;> dsimp <;> linarith

/-- Every function in `realQuadPolySubspace` is continuous on `ℝ`. -/
theorem continuous_coe_realQuadPolySubspace (f : realQuadPolySubspace) :
    Continuous (f : ℝ → ℝ) := by
  rcases f with ⟨g, hg⟩; change Continuous g; rw [realQuadPolySubspace_def] at hg
  induction hg using Submodule.span_induction with
  | mem _ hh =>
    rcases hh with rfl | rfl | rfl
    · exact continuous_const
    · exact continuous_id
    · exact continuous_pow 2
  | zero => exact continuous_const
  | add _ _ _ _ hf₁ hf₂ => exact hf₁.add hf₂
  | smul _ _ _ hf₁ => exact continuous_const.smul hf₁

/-- `realQuadPolySubspace` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalRealQuadPolySubspace :
    FiniteDimensional ℝ realQuadPolySubspace := by
  rw [realQuadPolySubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

/-- `realQuadPolySubspace` has dimension `3` over `ℝ`. -/
theorem finrank_realQuadPolySubspace : Module.finrank ℝ realQuadPolySubspace = 3 := by
  have hrange :
      Set.range ![(1 : ℝ → ℝ), id, fun x : ℝ ↦ x ^ 2] = {1, id, fun x : ℝ ↦ x ^ 2} := by
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [realQuadPolySubspace_def, ← hrange, finrank_span_eq_card linearIndependent_quadPolyBasis,
    Fintype.card_fin]

/-- The truncated Lebesgue moment functional `f ↦ ∫ t in Set.Icc 0 1, f t` on
`realQuadPolySubspace`. -/
def unitIntervalQuadMomentFunctional : Module.Dual ℝ realQuadPolySubspace where
  toFun f := ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t
  map_add' f g :=
    integral_add (continuous_coe_realQuadPolySubspace f).integrableOn_Icc
      (continuous_coe_realQuadPolySubspace g).integrableOn_Icc
  map_smul' c f := by
    change ∫ t in Set.Icc (0 : ℝ) 1, c • (f : ℝ → ℝ) t =
      c • ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t
    exact integral_smul c (f : ℝ → ℝ)

/-- Definitional expansion of `unitIntervalQuadMomentFunctional`. -/
theorem unitIntervalQuadMomentFunctional_def (f : realQuadPolySubspace) :
    unitIntervalQuadMomentFunctional f = ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t := id rfl

/-- Evaluation of `unitIntervalQuadMomentFunctional`. -/
@[simp, grind =]
theorem unitIntervalQuadMomentFunctional_apply (f : realQuadPolySubspace) :
    unitIntervalQuadMomentFunctional f = ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t := id rfl

/-- Restricted Lebesgue measure `volume.restrict (Set.Icc 0 1)` represents
`unitIntervalQuadMomentFunctional` on `realQuadPolySubspace`. -/
theorem representsSubspaceMoments_unitIntervalQuadMomentFunctional :
    RepresentsSubspaceMoments realQuadPolySubspace (volume.restrict (Set.Icc (0 : ℝ) 1))
      unitIntervalQuadMomentFunctional :=
  ⟨fun f ↦ (continuous_coe_realQuadPolySubspace f).integrableOn_Icc, fun _ ↦ rfl⟩

/-- **Positive witness on `[0, 1]`**: restricted Lebesgue measure on `Set.Icc (0 : ℝ) 1` over
`realQuadPolySubspace` admits a positive quadrature representation with `1 ≤ k ≤ 3` nodes, strictly
positive weights, linearly independent point evaluations, and realization by `weightedDiracSum`. -/
theorem exists_pos_quadrature_unitIntervalQuadPoly :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 3) (x : Fin k → ℝ) (c : Fin k → ℝ),
      (∀ j, 0 < c j) ∧
        LinearIndependent ℝ
          (fun j : Fin k ↦ (LinearMap.proj (x j)).comp realQuadPolySubspace.subtype) ∧
        RepresentsSubspaceMoments realQuadPolySubspace (weightedDiracSum x c)
          unitIntervalQuadMomentFunctional ∧
        ∀ f : realQuadPolySubspace,
          ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t = ∑ j, c j * (f : ℝ → ℝ) (x j) := by
  have hmeas : ∀ f : realQuadPolySubspace, Measurable (f : ℝ → ℝ) :=
    fun f ↦ (continuous_coe_realQuadPolySubspace f).measurable
  obtain ⟨k, hk_le, x, c, hc_pos, hli, hrep⟩ :=
    exists_weightedDiracSum_of_representsSubspaceMoments hmeas
      representsSubspaceMoments_unitIntervalQuadMomentFunctional
  rw [finrank_realQuadPolySubspace] at hk_le
  have hsum : ∀ f : realQuadPolySubspace,
      ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → ℝ) t = ∑ j, c j * (f : ℝ → ℝ) (x j) := fun f ↦ by
    have h1 := hrep.2 f
    rw [unitIntervalQuadMomentFunctional_apply,
      integral_weightedDiracSum_of_nonneg' x (fun j ↦ (hc_pos j).le)
        (hmeas f).stronglyMeasurable] at h1
    simpa [smul_eq_mul] using h1
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0
    let oneMem : realQuadPolySubspace :=
      ⟨1, by rw [realQuadPolySubspace_def]; exact Submodule.subset_span (Set.mem_insert _ _)⟩
    have hone := hsum oneMem
    simp [oneMem, Real.volume_real_Icc_of_le zero_le_one] at hone
  exact ⟨k, hk_pos, hk_le, x, c, hc_pos, hli, hrep, hsum⟩

/-- The `1`-dimensional sign subspace `span {fun b : Bool ↦ if b then 1 else -1}` on `Bool`. -/
def boolSignSubspace : Submodule ℝ (Bool → ℝ) :=
  Submodule.span ℝ {fun b : Bool ↦ if b then (1 : ℝ) else -1}

/-- Definitional expansion of `boolSignSubspace`. -/
theorem boolSignSubspace_def :
    boolSignSubspace = Submodule.span ℝ {fun b : Bool ↦ if b then (1 : ℝ) else -1} := id rfl

/-- Membership characterization for `boolSignSubspace`. -/
theorem mem_boolSignSubspace_iff {f : Bool → ℝ} :
    f ∈ boolSignSubspace ↔ ∃ a : ℝ, a • (fun b : Bool ↦ if b then (1 : ℝ) else -1) = f := by
  rw [boolSignSubspace_def, Submodule.mem_span_singleton]

/-- `boolSignSubspace` has dimension `1` over `ℝ`. -/
theorem finrank_boolSignSubspace : Module.finrank ℝ boolSignSubspace = 1 := by
  rw [boolSignSubspace_def]
  exact finrank_span_singleton fun h0 ↦ by have ht := congr_fun h0 true; norm_num at ht

/-- On `Bool`, the nonzero symmetric measure `Measure.dirac true + Measure.dirac false` represents
`0 : Module.Dual ℝ boolSignSubspace`. -/
theorem representsSubspaceMoments_boolSignSubspace_zero :
    RepresentsSubspaceMoments boolSignSubspace (Measure.dirac true + Measure.dirac false) 0 := by
  refine ⟨fun f ↦ (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top),
    fun f ↦ ?_⟩
  rcases f with ⟨f, hf⟩
  rw [mem_boolSignSubspace_iff] at hf
  rcases hf with ⟨a, rfl⟩
  rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  simp

/-- The empty (`k = 0`) weighted Dirac sum represents `0 : Module.Dual ℝ boolSignSubspace`. -/
theorem representsSubspaceMoments_boolSignSubspace_weightedDiracSum_zero :
    RepresentsSubspaceMoments boolSignSubspace
      (weightedDiracSum (Fin.elim0 : Fin 0 → Bool) Fin.elim0) 0 := by
  simpa using
    representsSubspaceMoments_weightedDiracSum_of_measurableSingleton boolSignSubspace
      (Fin.elim0 : Fin 0 → Bool) (c := Fin.elim0) (fun j ↦ j.elim0)

/-- **Zero-atom (`k = 0`) sharpness witness**: no single point `x : Bool` with strictly positive
weight `c > 0` represents `0 : Module.Dual ℝ boolSignSubspace`. -/
theorem not_exists_single_pos_eval_boolSignSubspace_zero :
    ¬∃ (x : Bool) (c : ℝ),
      0 < c ∧
        ∀ f : boolSignSubspace,
          (0 : Module.Dual ℝ boolSignSubspace) f = c * (f : Bool → ℝ) x := by
  rintro ⟨x, c, hc_pos, heval⟩
  let σ : boolSignSubspace :=
    ⟨fun b : Bool ↦ if b then (1 : ℝ) else -1,
      by rw [boolSignSubspace_def]; exact Submodule.subset_span rfl⟩
  have hσ := heval σ
  cases x <;> simp [σ] at hσ <;> linarith

/-- Every linearly independent positive quadrature representation of
`0 : Module.Dual ℝ boolSignSubspace` has `k = 0` nodes. -/
theorem eq_zero_of_pos_linearIndependent_eval_boolSignSubspace_zero {k : ℕ}
    {x : Fin k → Bool} {c : Fin k → ℝ} (hc : ∀ j, 0 < c j)
    (hli : LinearIndependent ℝ
      (fun j : Fin k ↦ (LinearMap.proj (x j)).comp boolSignSubspace.subtype))
    (hsum : ∀ f : boolSignSubspace,
      (0 : Module.Dual ℝ boolSignSubspace) f = ∑ j, c j * (f : Bool → ℝ) (x j)) :
    k = 0 := by
  have hk_le : k ≤ 1 := by
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_boolSignSubspace] at hcard
    exact hcard
  interval_cases k
  · rfl
  · exfalso
    refine not_exists_single_pos_eval_boolSignSubspace_zero ⟨x 0, c 0, hc 0, fun f ↦ ?_⟩
    simpa using hsum f

end Witnesses

end MeasureTheory
