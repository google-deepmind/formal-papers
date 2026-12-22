module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurable Gram–Schmidt Projections and Bilinear Orthogonal Subspace Swaps

This module develops measure-theoretic tools for sequential orthogonal projections in finite-
dimensional real Euclidean spaces `EuclideanSpace ℝ (Fin d)`:

1. **Measurable Gram–Schmidt projection** (`PaperLib.InnerProductSpace.gramSchmidtProj`): an
   explicit measurable realization of the orthogonal projection onto `(Submodule.span ℝ vs)ᗮ`,
   equal pointwise to `Submodule.starProjection` (`gramSchmidtProj_eq_starProjection`) and jointly
   measurable in the spanning vectors and input (`measurable_gramSchmidtProj_map`).
2. **Coordinate transfer of Lebesgue null sets** (`ae_starProjection_iff_linearEquiv`): for any
   linear isomorphism `e : (Fin p → ℝ) ≃ₗ[ℝ] W` onto a subspace `W ≤ EuclideanSpace ℝ (Fin d)`,
   a predicate holds for `volume`-almost every projection `W.starProjection x` if and only if it
   holds for `volume`-almost every coordinate vector `y : Fin p → ℝ`.
3. **Bilinear orthogonal swap** (`ae_swap_subspaces`): whenever two subspaces `U_a, U_b` of
   `EuclideanSpace ℝ (Fin d)` satisfy `2 ≤ Module.finrank ℝ (U_a ⊓ U_b)`, sampling `v_a ∈ U_a`
   followed by `v_b ∈ U_b ∩ v_aᗮ` has the same measurable null sets as sampling `v_b ∈ U_b`
   followed by `v_a ∈ U_a ∩ v_bᗮ`.

## Main definitions

- `PaperLib.InnerProductSpace.gramSchmidtProj`: explicit measurable orthogonal projection onto
  `(Submodule.span ℝ {w | w ∈ vs})ᗮ`.

## Main results

- `PaperLib.InnerProductSpace.gramSchmidtProj_eq_starProjection`: pointwise agreement with
  `Submodule.starProjection`.
- `PaperLib.InnerProductSpace.measurable_gramSchmidtProj_map`: joint measurability of
  `gramSchmidtProj` in a list of measurable vector fields and a measurable input.
- `PaperLib.InnerProductSpace.measurableSet_ae_right`: measurability of Fubini almost-everywhere
  fibers for `SFinite` measures.
- `PaperLib.InnerProductSpace.ae_not_mem_proper_submodule`: a proper subspace of
  `EuclideanSpace ℝ (Fin d)` has Lebesgue measure zero.
- `PaperLib.InnerProductSpace.ae_starProjection_iff_linearEquiv`: Lebesgue null-set equivalence
  between ambient orthogonal projection onto `W` and any linear coordinate chart `Fin p → ℝ ≃ₗ W`.
- `PaperLib.InnerProductSpace.ae_swap_subspaces`: ordering invariance of measurable null sets
  for two sequentially orthogonally projected vectors when `2 ≤ finrank (U_a ⊓ U_b)`.

## References

* L. Lovász, M. Saks, and A. Schrijver, *Orthogonal representations and connectivity of graphs*,
  Linear Algebra Appl. 114/115 (1989), 439–454. doi:10.1016/0024-3795(89)90475-8
* L. Lovász, M. Saks, and A. Schrijver, *A correction: "Orthogonal representations and connectivity
  of graphs"*, Linear Algebra Appl. 313 (2000), 101–105. doi:10.1016/S0024-3795(00)00107-5
* Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*,
  arXiv:2610.34273 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.InnerProductSpace

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Explicit Measurable Gram–Schmidt Projection -/

/-- Remove components along a list `os` of vectors in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def projOffOrtho {d : ℕ} (os : List (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  os.foldl (fun acc w ↦ if w = 0 then acc else acc - (⟪w, acc⟫ / ⟪w, w⟫) • w) x

/-- Unnormalized Gram–Schmidt orthogonalization of a list of vectors in
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def gramSchmidtList {d : ℕ} :
    List (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d))
  | [] => []
  | v :: vs =>
      let os := gramSchmidtList vs
      projOffOrtho os v :: os

/-- Explicit measurable orthogonal projection onto `(Submodule.span ℝ {w | w ∈ vs})ᗮ` via
unnormalized Gram–Schmidt orthogonalization (no linear-independence assumption required). -/
noncomputable def gramSchmidtProj {d : ℕ} (vs : List (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  projOffOrtho (gramSchmidtList vs) x

private theorem inner_projOffOrtho_of_inner_zero {d : ℕ}
    (os : List (EuclideanSpace ℝ (Fin d))) {u x : EuclideanSpace ℝ (Fin d)}
    (hu_os : ∀ w ∈ os, ⟪u, w⟫ = 0) (hu_x : ⟪u, x⟫ = 0) :
    ⟪u, projOffOrtho os x⟫ = 0 := by
  induction os generalizing x with
  | nil => exact hu_x
  | cons w ws ih =>
    dsimp only [projOffOrtho, List.foldl_cons]
    refine ih (fun y hy ↦ hu_os y (List.mem_cons_of_mem w hy)) ?_
    split_ifs with hw
    · exact hu_x
    · rw [inner_sub_right, inner_smul_right, hu_x, hu_os w (List.mem_cons_self ..), mul_zero,
        sub_zero]

private theorem inner_projOffOrtho_eq_zero {d : ℕ}
    {os : List (EuclideanSpace ℝ (Fin d))}
    (horth : os.Pairwise fun a b ↦ ⟪a, b⟫ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ w ∈ os, ⟪w, projOffOrtho os x⟫ = 0 := by
  induction os generalizing x with
  | nil => intro w hw; cases hw
  | cons w ws ih =>
    rw [List.pairwise_cons] at horth
    intro u hu
    dsimp only [projOffOrtho, List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hu_ws
    · refine inner_projOffOrtho_of_inner_zero ws horth.1 ?_
      split_ifs with hu0
      · subst hu0; simp
      · have huu : ⟪u, u⟫ ≠ 0 := fun h ↦ hu0 (inner_self_eq_zero.mp h)
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ huu, sub_self]
    · exact ih horth.2 _ u hu_ws

private theorem sub_projOffOrtho_mem_span {d : ℕ}
    (os : List (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    x - projOffOrtho os x ∈ Submodule.span ℝ {w | w ∈ os} := by
  induction os generalizing x with
  | nil => simp [projOffOrtho]
  | cons w ws ih =>
    set y := if w = 0 then x else x - (⟪w, x⟫ / ⟪w, w⟫) • w
    have hfold : projOffOrtho (w :: ws) x = projOffOrtho ws y := rfl
    rw [hfold]
    have hxy : x - y ∈ Submodule.span ℝ {u | u ∈ w :: ws} := by
      dsimp only [y]
      split_ifs
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [sub_sub_cancel]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_cons_self ..))
    have hyz : y - projOffOrtho ws y ∈ Submodule.span ℝ {u | u ∈ w :: ws} :=
      Submodule.span_mono (fun u hu ↦ List.mem_cons_of_mem w hu) (ih y)
    have hadd := Submodule.add_mem _ hxy hyz
    rwa [sub_add_sub_cancel] at hadd

private theorem gramSchmidtList_spec {d : ℕ} (vs : List (EuclideanSpace ℝ (Fin d))) :
    (gramSchmidtList vs).Pairwise (fun a b ↦ ⟪a, b⟫ = 0) ∧
      Submodule.span ℝ {w | w ∈ gramSchmidtList vs} = Submodule.span ℝ {w | w ∈ vs} := by
  induction vs with
  | nil => simp [gramSchmidtList]
  | cons v vs ih =>
    obtain ⟨horth, hspan⟩ := ih
    dsimp only [gramSchmidtList]
    set os := gramSchmidtList vs
    set w := projOffOrtho os v
    refine ⟨List.pairwise_cons.mpr ⟨fun u hu ↦ ?_, horth⟩, ?_⟩
    · rw [real_inner_comm]
      exact inner_projOffOrtho_eq_zero horth v u hu
    · have hvw : v - w ∈ Submodule.span ℝ {u | u ∈ os} := sub_projOffOrtho_mem_span os v
      apply le_antisymm
      · rw [Submodule.span_le]
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_os
        · have hv_mem : v ∈ Submodule.span ℝ {x | x ∈ v :: vs} :=
            Submodule.subset_span (List.mem_cons_self ..)
          have hsub_mem : v - w ∈ Submodule.span ℝ {x | x ∈ v :: vs} := by
            rw [hspan] at hvw
            exact Submodule.span_mono (fun x hx ↦ List.mem_cons_of_mem v hx) hvw
          have hsub := Submodule.sub_mem _ hv_mem hsub_mem
          rwa [sub_sub_cancel] at hsub
        · have hu_mem : u ∈ Submodule.span ℝ {x | x ∈ vs} :=
            hspan ▸ Submodule.subset_span hu_os
          exact Submodule.span_mono (fun x hx ↦ List.mem_cons_of_mem v hx) hu_mem
      · rw [Submodule.span_le]
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_vs
        · have hw_mem : w ∈ Submodule.span ℝ {x | x ∈ w :: os} :=
            Submodule.subset_span (List.mem_cons_self ..)
          have hsub_mem : u - w ∈ Submodule.span ℝ {x | x ∈ w :: os} :=
            Submodule.span_mono (fun x hx ↦ List.mem_cons_of_mem w hx) hvw
          have hadd := Submodule.add_mem _ hsub_mem hw_mem
          rwa [sub_add_cancel] at hadd
        · have hu_mem : u ∈ Submodule.span ℝ {x | x ∈ os} :=
            hspan.symm ▸ Submodule.subset_span hu_vs
          exact Submodule.span_mono (fun x hx ↦ List.mem_cons_of_mem w hx) hu_mem

/-- Pointwise agreement between `gramSchmidtProj vs` and `Submodule.starProjection` onto
`(Submodule.span ℝ {w | w ∈ vs})ᗮ`, holding unconditionally without assuming linear
independence of `vs`. -/
theorem gramSchmidtProj_eq_starProjection {d : ℕ}
    (vs : List (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    gramSchmidtProj vs x = (Submodule.span ℝ {w | w ∈ vs})ᗮ.starProjection x := by
  obtain ⟨horth, hspan⟩ := gramSchmidtList_spec vs
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal, ← hspan]
    intro u hu
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, gramSchmidtProj vs x⟫ = 0)
      ?_ ?_ ?_ ?_ hu
    · intro w hw
      exact inner_projOffOrtho_eq_zero horth x w hw
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro r a _ ha; rw [inner_smul_left]; simp [ha]
  · have hmem : x - gramSchmidtProj vs x ∈ Submodule.span ℝ {w | w ∈ vs} :=
      hspan ▸ sub_projOffOrtho_mem_span (gramSchmidtList vs) x
    exact Submodule.le_orthogonal_orthogonal _ hmem

private theorem measurable_projOffOrtho {α : Type*} [MeasurableSpace α] {d : ℕ}
    {m : ℕ} {f : Fin m → α → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Measurable (f i))
    {x : α → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable fun a ↦ projOffOrtho (List.ofFn fun i ↦ f i a) (x a) := by
  induction m generalizing x with
  | zero => simpa [projOffOrtho] using hx
  | succ m ih =>
    have hcons : ∀ a, List.ofFn (fun i : Fin (m + 1) ↦ f i a) =
        f 0 a :: List.ofFn (fun i : Fin m ↦ f i.succ a) := fun a ↦ List.ofFn_succ
    simp_rw [hcons, projOffOrtho, List.foldl_cons]
    refine ih (f := fun i ↦ f i.succ) (fun i ↦ hf i.succ) ?_
    have hmeas_eq : MeasurableSet {a : α | f 0 a = 0} :=
      (hf 0) (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))
    have hstep : Measurable fun a ↦
        x a - (⟪f 0 a, x a⟫ / ⟪f 0 a, f 0 a⟫) • f 0 a := by
      have h1 : Measurable fun a ↦ ⟪f 0 a, x a⟫ :=
        continuous_inner.measurable.comp ((hf 0).prodMk hx)
      have h2 : Measurable fun a ↦ ⟪f 0 a, f 0 a⟫ :=
        continuous_inner.measurable.comp ((hf 0).prodMk (hf 0))
      exact hx.sub ((h1.div h2).smul (hf 0))
    exact Measurable.ite hmeas_eq hx hstep

private theorem measurable_gramSchmidtList_ofFn {α : Type*} [MeasurableSpace α] {d : ℕ}
    {m : ℕ} {f : Fin m → α → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Measurable (f i)) :
    ∃ g : Fin m → α → EuclideanSpace ℝ (Fin d),
      (∀ i, Measurable (g i)) ∧ ∀ a, gramSchmidtList (List.ofFn fun i ↦ f i a) =
        List.ofFn fun i ↦ g i a := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp [gramSchmidtList]⟩
  | succ m ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := ih (f := fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    let g0 : α → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ projOffOrtho (List.ofFn fun i ↦ g i a) (f 0 a)
    have hg0_meas : Measurable g0 := measurable_projOffOrtho hg_meas (hf 0)
    refine ⟨Fin.cons g0 g, fun i ↦ Fin.cases hg0_meas hg_meas i, fun a ↦ ?_⟩
    rw [List.ofFn_succ, gramSchmidtList, hg_eq a, List.ofFn_succ]
    simp [g0]

/-- Joint measurability of `gramSchmidtProj (vs.map (u a)) (x a)` in `a`. -/
theorem measurable_gramSchmidtProj_map {α V : Type*} [MeasurableSpace α] {d : ℕ}
    (vs : List V) {u : α → V → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ v, Measurable fun a ↦ u a v) {x : α → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable fun a ↦ gramSchmidtProj (vs.map (u a)) (x a) := by
  let f : Fin vs.length → α → EuclideanSpace ℝ (Fin d) := fun i a ↦ u a (vs.get i)
  have hf : ∀ i, Measurable (f i) := fun i ↦ hu (vs.get i)
  obtain ⟨g, hg_meas, hg_eq⟩ := measurable_gramSchmidtList_ofFn hf
  have heq : ∀ a, gramSchmidtProj (vs.map (u a)) (x a) =
      projOffOrtho (List.ofFn fun i ↦ g i a) (x a) := fun a ↦ by
    have hmap : vs.map (u a) = List.ofFn fun i ↦ f i a := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp [f]
    rw [gramSchmidtProj, hmap, hg_eq a]
  simp_rw [heq]
  exact measurable_projOffOrtho hg_meas hx

/-! ### Measure-Zero Equivalence for Projections and Bilinear Swaps -/

/-- For a measurable subset `S ⊆ α × β` and an `SFinite` measure `ν` on `β`, the set of
`a : α` whose fiber holds `ν`-almost everywhere is measurable. -/
theorem measurableSet_ae_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    MeasurableSet {a : α | ∀ᵐ b ∂ν, (a, b) ∈ S} := by
  have hmeas : Measurable fun a : α ↦
      ∫⁻ b : β, Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ν := by
    have hind : Measurable (Function.uncurry fun a b ↦
        Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) :=
      measurable_const.indicator hS.compl
    exact hind.lintegral_prod_right
  have heq : {a : α | ∀ᵐ b ∂ν, (a, b) ∈ S} =
      (fun a : α ↦ ∫⁻ b : β, Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ν) ⁻¹' {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ae_iff]
    have hval : ∫⁻ b : β, Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂ν =
        ν {b : β | (a, b) ∉ S} := by
      have hslice : (fun b : β ↦ Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) =
          (Prod.mk a ⁻¹' Sᶜ).indicator 1 := by
        funext b
        by_cases hb : (a, b) ∈ S <;> simp [Set.indicator, hb]
      rw [hslice, lintegral_indicator_one (hS.compl.preimage measurable_prodMk_left)]
      rfl
    rw [hval]
  rw [heq]
  exact hmeas (measurableSet_singleton 0)

private theorem ae_iff_of_measurePreserving_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (hmp : MeasurePreserving e μ ν) {P : β → Prop} :
    (∀ᵐ x ∂μ, P (e x)) ↔ ∀ᵐ y ∂ν, P y := by
  refine ⟨fun h ↦ ?_, fun h ↦ hmp.quasiMeasurePreserving.ae h⟩
  have hsymm : MeasurePreserving e.symm ν μ := hmp.symm e
  simpa using hsymm.quasiMeasurePreserving.ae h

private theorem ae_linearEquiv_self_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E ≃ₗ[ℝ] E) {P : E → Prop} :
    (∀ᵐ x ∂μ, P (f x)) ↔ ∀ᵐ y ∂μ, P y := by
  simp only [ae_iff]
  change μ (f ⁻¹' {y | ¬ P y}) = 0 ↔ μ {y | ¬ P y} = 0
  rw [Measure.addHaar_preimage_linearEquiv μ f]
  have hdet : LinearMap.det (f.symm : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' f.symm).ne_zero
  have hpos : ENNReal.ofReal |LinearMap.det (f.symm : E →ₗ[ℝ] E)| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  simp [hpos]

private theorem ae_affine_real_iff {a b : ℝ} (ha : a ≠ 0) {P : ℝ → Prop} :
    (∀ᵐ t : ℝ ∂volume, P (a * t + b)) ↔ ∀ᵐ s : ℝ ∂volume, P s := by
  have hshift : (∀ᵐ u : ℝ ∂volume, P (u + b)) ↔ ∀ᵐ s : ℝ ∂volume, P s := by
    simp only [ae_iff]
    change volume ((fun u : ℝ ↦ u + b) ⁻¹' {s | ¬ P s}) = 0 ↔ volume {s | ¬ P s} = 0
    have h := measure_preimage_add_right (volume : Measure ℝ) b {s | ¬ P s}
    simpa [add_comm] using congrArg (· = 0) h
  let mulEquiv : ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ a * t
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r x ↦ by simp [mul_left_comm]
      invFun := fun t ↦ a⁻¹ * t
      left_inv := fun t ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      right_inv := fun t ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] }
  exact (ae_linearEquiv_self_iff (volume : Measure ℝ) mulEquiv (P := fun u ↦ P (u + b))).trans
    hshift

/-- Almost-everywhere projection equivalence: for any linear isomorphism
`e : (Fin p → ℝ) ≃ₗ[ℝ] W` onto a subspace `W ≤ EuclideanSpace ℝ (Fin d)`, a predicate holds for
`volume`-almost every `W.starProjection x` if and only if it holds for `volume`-almost every
coordinate vector `y : Fin p → ℝ`. -/
theorem ae_starProjection_iff_linearEquiv {d p : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (e : (Fin p → ℝ) ≃ₗ[ℝ] W) {P : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, P (W.starProjection x)) ↔
      ∀ᵐ y : Fin p → ℝ ∂volume, P (e y : EuclideanSpace ℝ (Fin d)) := by
  have hp_eq : Module.finrank ℝ W = p := by
    rw [← LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
  set q := Module.finrank ℝ Wᗮ
  let bW : OrthonormalBasis (Fin p) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hp_eq)
  let bWp : OrthonormalBasis (Fin q) ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let eW : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] W := bW.repr.symm
  let eWp : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] Wᗮ := bWp.repr.symm
  let iso : WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦
        (eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) + (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))
      map_add' := fun z₁ z₂ ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r z ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul,
          RingHom.id_apply, smul_add]
      invFun := fun x ↦ WithLp.toLp 2
        (eW.symm (W.orthogonalProjectionOnto x), eWp.symm (Wᗮ.orthogonalProjectionOnto x))
      left_inv := fun z ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · change eW.symm (W.orthogonalProjectionOnto
            ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
              (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d)))) = z.ofLp.1
          have hproj : W.starProjection
              ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
                (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))) =
              (eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) :=
            Submodule.eq_starProjection_of_mem_orthogonal (eW z.ofLp.1).property
              (by simp)
          have honto : W.orthogonalProjectionOnto
              ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
                (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))) =
              eW z.ofLp.1 := Subtype.ext hproj
          rw [honto, eW.symm_apply_apply]
        · change eWp.symm (Wᗮ.orthogonalProjectionOnto
            ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
              (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d)))) = z.ofLp.2
          have hproj : Wᗮ.starProjection
              ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
                (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))) =
              (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d)) :=
            Submodule.eq_starProjection_of_mem_orthogonal (eWp z.ofLp.2).property (by simp)
          have honto : Wᗮ.orthogonalProjectionOnto
              ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
                (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))) =
              eWp z.ofLp.2 := Subtype.ext hproj
          rw [honto, eWp.symm_apply_apply]
      right_inv := fun x ↦ by
        dsimp only
        rw [eW.apply_symm_apply, eWp.apply_symm_apply]
        exact Submodule.starProjection_add_starProjection_orthogonal x
      norm_map' := fun z ↦ by
        change ‖(eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
            (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))‖ = ‖z‖
        have horth : ⟪(eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)),
            (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
          (eWp z.ofLp.2).property _ (eW z.ofLp.1).property
        have hsq : ‖(eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) +
            (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq]
          change ‖eW z.ofLp.1‖ ^ 2 + ‖eWp z.ofLp.2‖ ^ 2 = ‖z‖ ^ 2
          rw [eW.norm_map, eWp.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl
        have hnn1 := norm_nonneg
          ((eW z.ofLp.1 : EuclideanSpace ℝ (Fin d)) + (eWp z.ofLp.2 : EuclideanSpace ℝ (Fin d)))
        have hnn2 := norm_nonneg z
        nlinarith }
  let L_prod : ((Fin p → ℝ) × (Fin q → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.prodCongr
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm).trans
      ((WithLp.linearEquiv 2 ℝ _).symm.trans iso.toLinearEquiv)
  let e_prod : ((Fin p → ℝ) × (Fin q → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    { toEquiv := L_prod.toEquiv
      measurable_toFun := L_prod.toLinearMap.continuous_of_finiteDimensional.measurable
      measurable_invFun := L_prod.symm.toLinearMap.continuous_of_finiteDimensional.measurable }
  have hmp_iso : MeasurePreserving iso volume volume := iso.measurePreserving
  have hmp_toLp : MeasurePreserving
      (WithLp.toLp 2 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) →
        WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) volume volume :=
    WithLp.volume_preserving_toLp _ _
  have hmp_prod : MeasurePreserving e_prod volume volume :=
    hmp_iso.comp (hmp_toLp.comp
      ((PiLp.volume_preserving_toLp (Fin p)).prod (PiLp.volume_preserving_toLp (Fin q))))
  have hstep1 : (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, P (W.starProjection x)) ↔
      ∀ᵐ u : (Fin p → ℝ) × (Fin q → ℝ) ∂volume,
        P (eW (WithLp.toLp 2 u.1) : EuclideanSpace ℝ (Fin d)) := by
    have hcomp := ae_iff_of_measurePreserving_equiv e_prod hmp_prod
      (P := fun x ↦ P (W.starProjection x))
    refine hcomp.symm.trans ?_
    refine Filter.eventually_congr (.of_forall fun u ↦ ?_)
    have hproj : W.starProjection (e_prod u) =
        (eW (WithLp.toLp 2 u.1) : EuclideanSpace ℝ (Fin d)) :=
      Submodule.eq_starProjection_of_mem_orthogonal (eW (WithLp.toLp 2 u.1)).property
        (by simp [e_prod, L_prod, iso])
    rw [hproj]
  have hstep2 : (∀ᵐ u : (Fin p → ℝ) × (Fin q → ℝ) ∂volume,
      P (eW (WithLp.toLp 2 u.1) : EuclideanSpace ℝ (Fin d))) ↔
      ∀ᵐ y : Fin p → ℝ ∂volume, P (eW (WithLp.toLp 2 y) : EuclideanSpace ℝ (Fin d)) := by
    simp only [ae_iff]
    have hset : {u : (Fin p → ℝ) × (Fin q → ℝ) | ¬ P (eW (WithLp.toLp 2 u.1) : _)} =
        {y : Fin p → ℝ | ¬ P (eW (WithLp.toLp 2 y) : _)} ×ˢ Set.univ := by
      ext ⟨y, z⟩; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
    have hne : (volume : Measure (Fin q → ℝ)) Set.univ ≠ 0 := by
      have h1 : (volume : Measure (Fin q → ℝ)) (Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 1)) = 1 := by
        simp [Real.volume_Icc_pi]
      have hpos : (0 : ℝ≥0∞) < volume (Set.Icc (0 : Fin q → ℝ) (fun _ ↦ 1)) := by
        rw [h1]; exact zero_lt_one
      exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _)))
    simp [hne]
  let f : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) :=
    e.trans (eW.toLinearEquiv.symm.trans (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)))
  have hf_apply : ∀ y : Fin p → ℝ,
      (eW (WithLp.toLp 2 (f y)) : EuclideanSpace ℝ (Fin d)) =
        (e y : EuclideanSpace ℝ (Fin d)) :=
    fun y ↦ by simp [f]
  rw [hstep1, hstep2, ← ae_linearEquiv_self_iff (volume : Measure (Fin p → ℝ)) f]
  exact Filter.eventually_congr (.of_forall fun y ↦ by rw [hf_apply y])

/-- Every proper subspace of `EuclideanSpace ℝ (Fin d)` has Lebesgue measure zero
(an `∀ᵐ` convenience form of `Measure.addHaar_submodule`). -/
theorem ae_not_mem_proper_submodule {d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hS : S ≠ ⊤) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x ∉ S := by
  rw [ae_iff]
  simpa using Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) S hS

private theorem ae_coord_ne_zero {m : ℕ} (i : Fin m) :
    ∀ᵐ x : Fin m → ℝ ∂volume, x i ≠ 0 := by
  let S : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (LinearMap.proj i)
  have hS : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S] at hmem
  rw [ae_iff]
  have hset : {x : Fin m → ℝ | ¬ x i ≠ 0} = (S : Set (Fin m → ℝ)) := by
    ext x; simp [S]
  rw [hset]
  exact Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) S hS

private abbrev insR {m : ℕ} (i : Fin (m + 1)) (v : ℝ) (f : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ ↦ ℝ) i v f

private theorem insR_apply_same {m : ℕ} (i : Fin (m + 1)) (v : ℝ) (f : Fin m → ℝ) :
    insR i v f i = v :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i v f

private noncomputable def bilinKer {p' q' r : ℕ} (hrp : r ≤ p' + 1) (hrq : r ≤ q' + 1)
    (x : Fin (p' + 1) → ℝ) : Submodule ℝ (Fin (q' + 1) → ℝ) :=
  LinearMap.ker
    ({ toFun := fun y ↦ ∑ j : Fin r, x (Fin.castLE hrp j) * y (Fin.castLE hrq j)
       map_add' := fun y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun c y ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring } : (Fin (q' + 1) → ℝ) →ₗ[ℝ] ℝ)

/-- Canonical bilinear coordinate solver in `Fin (q' + 1) → ℝ`: solves
`∑ j : Fin r, x (castLE j) * y (castLE j) = 0` for coordinate `k` given the remaining coordinates
`y' : Fin q' → ℝ`. -/
private noncomputable def solveBilinY {p' q' r : ℕ} (hrp : r ≤ p' + 1) (hrq : r ≤ q' + 1)
    (k : Fin r) (x : Fin (p' + 1) → ℝ) (y' : Fin q' → ℝ) : Fin (q' + 1) → ℝ :=
  insR (Fin.castLE hrq k)
    (-(x (Fin.castLE hrp k))⁻¹ *
      ∑ j ∈ Finset.univ.erase k,
        x (Fin.castLE hrp j) * (insR (Fin.castLE hrq k) 0 y') (Fin.castLE hrq j))
    y'

private theorem castLE_ne_of_ne {r m : ℕ} (hr : r ≤ m) {j k : Fin r} (hjk : j ≠ k) :
    Fin.castLE hr j ≠ Fin.castLE hr k := by
  intro h
  exact hjk (Fin.ext (by simpa using congrArg Fin.val h))

private theorem solveBilinY_sum_zero {p' q' r : ℕ} (hrp : r ≤ p' + 1) (hrq : r ≤ q' + 1)
    (k : Fin r) {x : Fin (p' + 1) → ℝ} (hx : x (Fin.castLE hrp k) ≠ 0) (y' : Fin q' → ℝ) :
    ∑ j : Fin r, x (Fin.castLE hrp j) * solveBilinY hrp hrq k x y' (Fin.castLE hrq j) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∀ j ∈ Finset.univ.erase k,
      solveBilinY hrp hrq k x y' (Fin.castLE hrq j) =
        (insR (Fin.castLE hrq k) 0 y') (Fin.castLE hrq j) := fun j hj ↦ by
    have hne := castLE_ne_of_ne hrq (Finset.ne_of_mem_erase hj)
    obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hne
    rw [← hidx]
    simp [solveBilinY, insR]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hrest j hj]]
  simp only [solveBilinY, insR, Fin.insertNth_apply_same]
  field_simp [hx]
  ring

private noncomputable def solveBilinY_linearEquiv {p' q' r : ℕ} (hrp : r ≤ p' + 1)
    (hrq : r ≤ q' + 1) (k : Fin r) {x : Fin (p' + 1) → ℝ} (hx : x (Fin.castLE hrp k) ≠ 0) :
    (Fin q' → ℝ) ≃ₗ[ℝ] bilinKer hrp hrq x where
  toFun := fun y' ↦ ⟨solveBilinY hrp hrq k x y', solveBilinY_sum_zero hrp hrq k hx y'⟩
  map_add' := fun y₁ y₂ ↦ by
    apply Subtype.ext
    funext i
    by_cases hi : i = Fin.castLE hrq k
    · subst hi
      have hlin : ∀ j ∈ Finset.univ.erase k,
          (insR (Fin.castLE hrq k) 0 (y₁ + y₂)) (Fin.castLE hrq j) =
            (insR (Fin.castLE hrq k) 0 y₁) (Fin.castLE hrq j) +
            (insR (Fin.castLE hrq k) 0 y₂) (Fin.castLE hrq j) := fun j hj ↦ by
        have hne := castLE_ne_of_ne hrq (Finset.ne_of_mem_erase hj)
        obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hne
        rw [← hidx]; simp [insR]
      simp only [solveBilinY, Submodule.coe_add, Pi.add_apply, insR_apply_same]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hlin j hj, mul_add],
        Finset.sum_add_distrib, mul_add]
    · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [solveBilinY, insR]
  map_smul' := fun c y' ↦ by
    apply Subtype.ext
    funext i
    by_cases hi : i = Fin.castLE hrq k
    · subst hi
      have hlin : ∀ j ∈ Finset.univ.erase k,
          (insR (Fin.castLE hrq k) 0 (c • y')) (Fin.castLE hrq j) =
            c * (insR (Fin.castLE hrq k) 0 y') (Fin.castLE hrq j) := fun j hj ↦ by
        have hne := castLE_ne_of_ne hrq (Finset.ne_of_mem_erase hj)
        obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hne
        rw [← hidx]; simp [insR]
      simp only [solveBilinY, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        insR_apply_same]
      have hsum_c : ∑ j ∈ Finset.univ.erase k,
          x (Fin.castLE hrp j) * (insR (Fin.castLE hrq k) 0 (c • y')) (Fin.castLE hrq j) =
          c * ∑ j ∈ Finset.univ.erase k,
            x (Fin.castLE hrp j) * (insR (Fin.castLE hrq k) 0 y') (Fin.castLE hrq j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hlin j hj]; ring
      rw [hsum_c]
      ring
    · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [solveBilinY, insR]
  invFun := fun y ↦ y.val ∘ (Fin.castLE hrq k).succAbove
  left_inv := fun y' ↦ by funext i; simp [solveBilinY, insR]
  right_inv := fun y ↦ by
    apply Subtype.ext
    funext i
    by_cases hi : i = Fin.castLE hrq k
    · subst hi
      have hsum : ∑ j : Fin r, x (Fin.castLE hrp j) * y.val (Fin.castLE hrq j) = 0 := y.property
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
      have hrest : ∀ j ∈ Finset.univ.erase k,
          (insR (Fin.castLE hrq k) 0 (y.val ∘ (Fin.castLE hrq k).succAbove))
            (Fin.castLE hrq j) = y.val (Fin.castLE hrq j) := fun j hj ↦ by
        have hne := castLE_ne_of_ne hrq (Finset.ne_of_mem_erase hj)
        obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hne
        rw [← hidx]; simp [insR]
      simp only [solveBilinY, insR_apply_same]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hrest j hj]]
      have h1 : x (Fin.castLE hrp k) * y.val (Fin.castLE hrq k) =
          -(∑ j ∈ Finset.univ.erase k, x (Fin.castLE hrp j) * y.val (Fin.castLE hrq j)) := by
        linarith
      have h2 := congrArg ((x (Fin.castLE hrp k))⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul, mul_neg] at h2
      rw [neg_mul]
      exact h2.symm
    · obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [solveBilinY, insR]

private theorem ae_swap_canonical_bilinear {p' q' r : ℕ} (hr2 : 2 ≤ r)
    (hrp : r ≤ p' + 1) (hrq : r ≤ q' + 1)
    {Q : (Fin (p' + 1) → ℝ) → (Fin (q' + 1) → ℝ) → Prop}
    (hQ : MeasurableSet {z : (Fin (p' + 1) → ℝ) × (Fin (q' + 1) → ℝ) | Q z.1 z.2})
    (hlhs : ∀ k : Fin r,
      ∀ᵐ x : Fin (p' + 1) → ℝ ∂volume, x (Fin.castLE hrp k) ≠ 0 →
        ∀ᵐ y' : Fin q' → ℝ ∂volume, Q x (solveBilinY hrp hrq k x y')) :
    ∀ ℓ : Fin r,
      ∀ᵐ y : Fin (q' + 1) → ℝ ∂volume, y (Fin.castLE hrq ℓ) ≠ 0 →
        ∀ᵐ x' : Fin p' → ℝ ∂volume, Q (solveBilinY hrq hrp ℓ y x') y := by
  intro ℓ
  let k : Fin r := if ℓ.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hkℓ : k ≠ ℓ := by
    dsimp [k]; split_ifs with h0
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; exact h0 (congrArg Fin.val h).symm
  let kP : Fin (p' + 1) := Fin.castLE hrp k
  let ℓP : Fin (p' + 1) := Fin.castLE hrp ℓ
  let kQ : Fin (q' + 1) := Fin.castLE hrq k
  let ℓQ : Fin (q' + 1) := Fin.castLE hrq ℓ
  have hkℓP : kP ≠ ℓP := castLE_ne_of_ne hrp hkℓ
  have hkℓQ : kQ ≠ ℓQ := castLE_ne_of_ne hrq hkℓ
  obtain ⟨kP_idx, hkP_idx⟩ := Fin.exists_succAbove_eq hkℓP
  obtain ⟨ℓQ_idx, hℓQ_idx⟩ := Fin.exists_succAbove_eq hkℓQ.symm
  have h1 := hlhs k
  let eqP := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p' + 1) ↦ ℝ) ℓP
  let eqQ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q' + 1) ↦ ℝ) kQ
  have hmp_p : MeasurePreserving eqP volume volume := volume_preserving_piFinSuccAbove _ ℓP
  have hmp_q : MeasurePreserving eqQ volume volume := volume_preserving_piFinSuccAbove _ kQ
  have hmeas_lhs : MeasurableSet
      {w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) |
        (insR ℓP w.1.1 w.1.2) kP ≠ 0 →
          Q (insR ℓP w.1.1 w.1.2) (solveBilinY hrp hrq k (insR ℓP w.1.1 w.1.2) w.2)} := by
    have hins_x : Measurable fun w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) ↦
        insR ℓP w.1.1 w.1.2 := eqP.symm.measurable.comp measurable_fst
    have hxk_meas : Measurable fun w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) ↦
        (insR ℓP w.1.1 w.1.2) kP := (measurable_pi_apply kP).comp hins_x
    have hsol_meas : Measurable fun w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) ↦
        solveBilinY hrp hrq k (insR ℓP w.1.1 w.1.2) w.2 := by
      have hval : Measurable fun w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) ↦
          -((insR ℓP w.1.1 w.1.2) kP)⁻¹ *
            ∑ j ∈ Finset.univ.erase k,
              (insR ℓP w.1.1 w.1.2) (Fin.castLE hrp j) *
                (insR kQ 0 w.2) (Fin.castLE hrq j) := by
        refine (hxk_meas.inv.neg).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
        have h1m := (measurable_pi_apply (Fin.castLE hrp j)).comp hins_x
        have h2m : Measurable fun w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) ↦
            (insR kQ 0 w.2) (Fin.castLE hrq j) :=
          (measurable_pi_apply (Fin.castLE hrq j)).comp
            (eqQ.symm.measurable.comp (measurable_const.prodMk measurable_snd))
        exact h1m.mul h2m
      exact eqQ.symm.measurable.comp (hval.prodMk measurable_snd)
    have hQ_pre : MeasurableSet
        {w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) |
          Q (insR ℓP w.1.1 w.1.2) (solveBilinY hrp hrq k (insR ℓP w.1.1 w.1.2) w.2)} :=
      (hins_x.prodMk hsol_meas) hQ
    have hzero : MeasurableSet
        {w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) | (insR ℓP w.1.1 w.1.2) kP = 0} :=
      hxk_meas (measurableSet_singleton 0)
    have heq : {w : (ℝ × (Fin p' → ℝ)) × (Fin q' → ℝ) |
        (insR ℓP w.1.1 w.1.2) kP ≠ 0 →
          Q (insR ℓP w.1.1 w.1.2) (solveBilinY hrp hrq k (insR ℓP w.1.1 w.1.2) w.2)} =
        {w | (insR ℓP w.1.1 w.1.2) kP = 0} ∪
          {w | Q (insR ℓP w.1.1 w.1.2) (solveBilinY hrp hrq k (insR ℓP w.1.1 w.1.2) w.2)} := by
      ext w; simp [imp_iff_not_or]
    rw [heq]
    exact hzero.union hQ_pre
  have h1' : ∀ᵐ tx' : ℝ × (Fin p' → ℝ) ∂volume, ∀ᵐ y' : Fin q' → ℝ ∂volume,
      (insR ℓP tx'.1 tx'.2) kP ≠ 0 →
        Q (insR ℓP tx'.1 tx'.2) (solveBilinY hrp hrq k (insR ℓP tx'.1 tx'.2) y') := by
    have htr := (ae_iff_of_measurePreserving_equiv eqP.symm (hmp_p.symm eqP)
      (P := fun x ↦ x kP ≠ 0 →
        ∀ᵐ y' : Fin q' → ℝ ∂volume, Q x (solveBilinY hrp hrq k x y'))).mpr h1
    refine htr.mono fun tx' htx' ↦ ?_
    have hval : eqP.symm tx' = insR ℓP tx'.1 tx'.2 := rfl
    rw [hval] at htx'
    by_cases h0 : (insR ℓP tx'.1 tx'.2) kP = 0
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h0 hne
    · exact (htx' h0).mono fun y' hy' _ ↦ hy'
  rw [Measure.volume_eq_prod] at h1'
  have h_inner : ∀ᵐ y' : Fin q' → ℝ ∂volume, ∀ᵐ x' : Fin p' → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
      x' kP_idx ≠ 0 →
        Q (insR ℓP t x') (solveBilinY hrp hrq k (insR ℓP t x') y') := by
    have hcomm1 : ∀ᵐ y' : Fin q' → ℝ ∂volume,
        ∀ᵐ tx' : ℝ × (Fin p' → ℝ) ∂(volume.prod volume),
          (insR ℓP tx'.1 tx'.2) kP ≠ 0 →
            Q (insR ℓP tx'.1 tx'.2) (solveBilinY hrp hrq k (insR ℓP tx'.1 tx'.2) y') :=
      (Measure.ae_ae_comm hmeas_lhs).mp h1'
    refine hcomm1.mono fun y' hy' ↦ ?_
    have hslice_meas : MeasurableSet
        {tx' : ℝ × (Fin p' → ℝ) |
          (insR ℓP tx'.1 tx'.2) kP ≠ 0 →
            Q (insR ℓP tx'.1 tx'.2) (solveBilinY hrp hrq k (insR ℓP tx'.1 tx'.2) y')} :=
      hmeas_lhs.preimage measurable_prodMk_right
    have hy'' := (Measure.ae_prod_iff_ae_ae hslice_meas).mp hy'
    have hsw := (Measure.ae_ae_comm hslice_meas).mp hy''
    refine hsw.mono fun x' hx' ↦ hx'.mono fun t ht hxk ↦ ?_
    have hval : (insR ℓP t x') kP = x' kP_idx := by rw [← hkP_idx]; simp [insR]
    exact ht (by rwa [hval])
  have h_swapped : ∀ᵐ y' : Fin q' → ℝ ∂volume, y' ℓQ_idx ≠ 0 →
      ∀ᵐ x' : Fin p' → ℝ ∂volume, x' kP_idx ≠ 0 →
        ∀ᵐ s : ℝ ∂volume,
          Q (solveBilinY hrq hrp ℓ (insR kQ s y') x') (insR kQ s y') := by
    refine h_inner.mono fun y' hy' hyℓ ↦ hy'.mono fun x' hx' hxk ↦ ?_
    let a : ℝ := -(y' ℓQ_idx / x' kP_idx)
    let C : ℝ := -(x' kP_idx)⁻¹ *
      ∑ j ∈ (Finset.univ.erase k).erase ℓ,
        (insR ℓP 0 x') (Fin.castLE hrp j) * (insR kQ 0 y') (Fin.castLE hrq j)
    have ha_ne : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero hyℓ hxk)
    rw [← ae_affine_real_iff ha_ne (b := C)]
    refine hx'.mono fun t ht ↦ ?_
    have hQ_t := ht hxk
    have hy_eq : solveBilinY hrp hrq k (insR ℓP t x') y' = insR kQ (a * t + C) y' := by
      have hxk_eq : (insR ℓP t x') kP = x' kP_idx := by rw [← hkP_idx]; simp [insR]
      have hyℓ_eq : (insR kQ 0 y') ℓQ = y' ℓQ_idx := by rw [← hℓQ_idx]; simp [insR]
      dsimp only [solveBilinY]
      congr 1
      have hℓ_mem : ℓ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_univ ℓ⟩
      rw [← Finset.add_sum_erase _ _ hℓ_mem]
      have hrest : ∀ j ∈ (Finset.univ.erase k).erase ℓ,
          (insR ℓP t x') (Fin.castLE hrp j) = (insR ℓP 0 x') (Fin.castLE hrp j) := by
        intro j hj
        have hne : Fin.castLE hrp j ≠ ℓP := castLE_ne_of_ne hrp (Finset.ne_of_mem_erase hj)
        obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hne
        rw [← hidx]; simp [insR]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hrest j hj]]
      change -((insR ℓP t x') kP)⁻¹ *
          ((insR ℓP t x') ℓP * (insR kQ 0 y') ℓQ +
            ∑ j ∈ (Finset.univ.erase k).erase ℓ,
              (insR ℓP 0 x') (Fin.castLE hrp j) * (insR kQ 0 y') (Fin.castLE hrq j)) =
        a * t + C
      rw [hxk_eq, hyℓ_eq, insR, Fin.insertNth_apply_same]
      dsimp only [a, C]
      field_simp [hxk]
      ring
    have hx_eq : solveBilinY hrq hrp ℓ (insR kQ (a * t + C) y') x' = insR ℓP t x' := by
      have hxk_ne : (insR ℓP t x') kP ≠ 0 := by rw [← hkP_idx]; simpa [insR] using hxk
      have hyℓ_ne : (insR kQ (a * t + C) y') ℓQ ≠ 0 := by
        rw [← hℓQ_idx]; simpa [insR] using hyℓ
      have hsum0 := solveBilinY_sum_zero hrp hrq k hxk_ne y'
      rw [hy_eq] at hsum0
      have hsum0' : ∑ j : Fin r, (insR kQ (a * t + C) y') (Fin.castLE hrq j) *
          (insR ℓP t x') (Fin.castLE hrp j) = 0 := by
        simpa [mul_comm] using hsum0
      let eX := solveBilinY_linearEquiv hrq hrp ℓ hyℓ_ne
      have hrinv := congrArg Subtype.val
        (eX.right_inv ⟨insR ℓP t x', hsum0'⟩)
      have hcomp : (insR ℓP t x') ∘ (Fin.castLE hrp ℓ).succAbove = x' := by
        funext i; change (insR ℓP t x') (ℓP.succAbove i) = x' i; simp [insR]
      simpa [eX, solveBilinY_linearEquiv, hcomp] using hrinv
    rw [hx_eq, ← hy_eq]
    exact hQ_t
  have hmeas_rhs : MeasurableSet
      {w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) |
        (insR kQ w.1.1 w.1.2) ℓQ ≠ 0 →
          Q (solveBilinY hrq hrp ℓ (insR kQ w.1.1 w.1.2) w.2) (insR kQ w.1.1 w.1.2)} := by
    have hins_y : Measurable fun w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) ↦
        insR kQ w.1.1 w.1.2 := eqQ.symm.measurable.comp measurable_fst
    have hyℓ_meas : Measurable fun w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) ↦
        (insR kQ w.1.1 w.1.2) ℓQ := (measurable_pi_apply ℓQ).comp hins_y
    have hsol_meas : Measurable fun w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) ↦
        solveBilinY hrq hrp ℓ (insR kQ w.1.1 w.1.2) w.2 := by
      have hval : Measurable fun w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) ↦
          -((insR kQ w.1.1 w.1.2) ℓQ)⁻¹ *
            ∑ j ∈ Finset.univ.erase ℓ,
              (insR kQ w.1.1 w.1.2) (Fin.castLE hrq j) *
                (insR ℓP 0 w.2) (Fin.castLE hrp j) := by
        refine (hyℓ_meas.inv.neg).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
        have h1m := (measurable_pi_apply (Fin.castLE hrq j)).comp hins_y
        have h2m : Measurable fun w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) ↦
            (insR ℓP 0 w.2) (Fin.castLE hrp j) :=
          (measurable_pi_apply (Fin.castLE hrp j)).comp
            (eqP.symm.measurable.comp (measurable_const.prodMk measurable_snd))
        exact h1m.mul h2m
      exact eqP.symm.measurable.comp (hval.prodMk measurable_snd)
    have hQ_pre : MeasurableSet
        {w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) |
          Q (solveBilinY hrq hrp ℓ (insR kQ w.1.1 w.1.2) w.2) (insR kQ w.1.1 w.1.2)} :=
      (hsol_meas.prodMk hins_y) hQ
    have hzero : MeasurableSet
        {w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) | (insR kQ w.1.1 w.1.2) ℓQ = 0} :=
      hyℓ_meas (measurableSet_singleton 0)
    have heq : {w : (ℝ × (Fin q' → ℝ)) × (Fin p' → ℝ) |
        (insR kQ w.1.1 w.1.2) ℓQ ≠ 0 →
          Q (solveBilinY hrq hrp ℓ (insR kQ w.1.1 w.1.2) w.2) (insR kQ w.1.1 w.1.2)} =
        {w | (insR kQ w.1.1 w.1.2) ℓQ = 0} ∪
          {w | Q (solveBilinY hrq hrp ℓ (insR kQ w.1.1 w.1.2) w.2) (insR kQ w.1.1 w.1.2)} := by
      ext w; simp [imp_iff_not_or]
    rw [heq]
    exact hzero.union hQ_pre
  have h2 : ∀ᵐ sy' : ℝ × (Fin q' → ℝ) ∂volume, ∀ᵐ x' : Fin p' → ℝ ∂volume,
      (insR kQ sy'.1 sy'.2) ℓQ ≠ 0 →
        Q (solveBilinY hrq hrp ℓ (insR kQ sy'.1 sy'.2) x') (insR kQ sy'.1 sy'.2) := by
    rw [Measure.volume_eq_prod]
    have h_yxs : ∀ᵐ y' : Fin q' → ℝ ∂volume, ∀ᵐ x' : Fin p' → ℝ ∂volume, ∀ᵐ s : ℝ ∂volume,
        (insR kQ s y') ℓQ ≠ 0 →
          Q (solveBilinY hrq hrp ℓ (insR kQ s y') x') (insR kQ s y') := by
      refine h_swapped.mono fun y' hy' ↦ ?_
      by_cases hy0 : y' ℓQ_idx = 0
      · refine Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun s hne ↦ ?_
        have hval : (insR kQ s y') ℓQ = y' ℓQ_idx := by rw [← hℓQ_idx]; simp [insR]
        exact absurd (hval.trans hy0) hne
      · refine ((ae_coord_ne_zero kP_idx).and (hy' hy0)).mono fun x' ⟨hxk, hs⟩ ↦
          (hs hxk).mono fun s hq _ ↦ hq
    have h_ysx : ∀ᵐ y' : Fin q' → ℝ ∂volume, ∀ᵐ s : ℝ ∂volume, ∀ᵐ x' : Fin p' → ℝ ∂volume,
        (insR kQ s y') ℓQ ≠ 0 →
          Q (solveBilinY hrq hrp ℓ (insR kQ s y') x') (insR kQ s y') := by
      refine h_yxs.mono fun y' hy' ↦ ?_
      have hslice_meas : MeasurableSet
          {p : (Fin p' → ℝ) × ℝ |
            (insR kQ p.2 y') ℓQ ≠ 0 →
              Q (solveBilinY hrq hrp ℓ (insR kQ p.2 y') p.1) (insR kQ p.2 y')} :=
        hmeas_rhs.preimage ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
      exact (Measure.ae_ae_comm hslice_meas).mp hy'
    have h_syx : ∀ᵐ s : ℝ ∂volume, ∀ᵐ y' : Fin q' → ℝ ∂volume, ∀ᵐ x' : Fin p' → ℝ ∂volume,
        (insR kQ s y') ℓQ ≠ 0 →
          Q (solveBilinY hrq hrp ℓ (insR kQ s y') x') (insR kQ s y') := by
      have hmeas_sy : MeasurableSet
          {p : (Fin q' → ℝ) × ℝ | ∀ᵐ x' : Fin p' → ℝ ∂volume,
            (insR kQ p.2 p.1) ℓQ ≠ 0 →
              Q (solveBilinY hrq hrp ℓ (insR kQ p.2 p.1) x') (insR kQ p.2 p.1)} := by
        have hperm : MeasurableSet
            {w : ((Fin q' → ℝ) × ℝ) × (Fin p' → ℝ) |
              (insR kQ w.1.2 w.1.1) ℓQ ≠ 0 →
                Q (solveBilinY hrq hrp ℓ (insR kQ w.1.2 w.1.1) w.2)
                  (insR kQ w.1.2 w.1.1)} :=
          hmeas_rhs.preimage ((measurable_snd.comp measurable_fst |>.prodMk
            (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
        exact measurableSet_ae_right hperm
      exact (Measure.ae_ae_comm hmeas_sy).mp h_ysx
    have hmeas_sy' : MeasurableSet
        {p : ℝ × (Fin q' → ℝ) | ∀ᵐ x' : Fin p' → ℝ ∂volume,
          (insR kQ p.1 p.2) ℓQ ≠ 0 →
            Q (solveBilinY hrq hrp ℓ (insR kQ p.1 p.2) x') (insR kQ p.1 p.2)} :=
      measurableSet_ae_right hmeas_rhs
    exact (Measure.ae_prod_iff_ae_ae hmeas_sy').mpr h_syx
  refine (ae_iff_of_measurePreserving_equiv eqQ.symm (hmp_q.symm eqQ)
    (P := fun y ↦ y ℓQ ≠ 0 →
      ∀ᵐ x' : Fin p' → ℝ ∂volume, Q (solveBilinY hrq hrp ℓ y x') y)).mp ?_
  refine h2.mono fun sy' hsy' hne ↦ ?_
  have hval : eqQ.symm sy' = insR kQ sy'.1 sy'.2 := rfl
  rw [hval] at hne ⊢
  exact hsy'.mono fun x' hx' ↦ hx' hne

private theorem exists_dual_bases_inner_eq {d : ℕ}
    (U_a U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hinter : 2 ≤ Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) :
    ∃ (p q r : ℕ) (_ : 2 ≤ r) (hrp : r ≤ p) (hrq : r ≤ q)
      (e_a : (Fin p → ℝ) ≃ₗ[ℝ] U_a) (e_b : (Fin q → ℝ) ≃ₗ[ℝ] U_b),
      ∀ (x : Fin p → ℝ) (y : Fin q → ℝ),
        ⟪(e_a x : EuclideanSpace ℝ (Fin d)), (e_b y : EuclideanSpace ℝ (Fin d))⟫ =
          ∑ i : Fin r, x (Fin.castLE hrp i) * y (Fin.castLE hrq i) := by
  let L : U_a →ₗ[ℝ] U_b := U_b.orthogonalProjectionOnto.toLinearMap.comp U_a.subtype
  set p := Module.finrank ℝ U_a
  set q := Module.finrank ℝ U_b
  set r := Module.finrank ℝ (LinearMap.range L)
  have hker_le : Module.finrank ℝ (LinearMap.ker L) +
      Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ _) ≤ p := by
    let K₁ : Submodule ℝ U_a := LinearMap.ker L
    let K₂ : Submodule ℝ U_a := U_b.comap U_a.subtype
    have hdisj : Disjoint K₁ K₂ := by
      rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have h0 : U_b.orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin d)) = 0 := hv1
      have hmem : (v : EuclideanSpace ℝ (Fin d)) ∈ U_b := hv2
      have heq : (U_b.orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d)) = (v : EuclideanSpace ℝ (Fin d)) :=
        Submodule.eq_starProjection_of_mem_orthogonal hmem (by simp)
      rw [h0] at heq
      exact Subtype.ext heq.symm
    have hfrK₂ : Module.finrank ℝ K₂ =
        Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      let eqv : K₂ ≃ₗ[ℝ] (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
        { toFun := fun v ↦ ⟨(v.val : EuclideanSpace ℝ (Fin d)), v.val.property, v.property⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, w.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact eqv.finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfrK₂] at h1
    exact h1.symm.trans_le (Submodule.finrank_le _)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hr2 : 2 ≤ r := by dsimp only [r, p] at *; omega
  have hrp : r ≤ p := by dsimp only [r, p] at *; omega
  have hrq : r ≤ q := Submodule.finrank_le (LinearMap.range L)
  let bR : OrthonormalBasis (Fin r) ℝ (LinearMap.range L) := stdOrthonormalBasis ℝ _
  have hsum_q : r + Module.finrank ℝ (LinearMap.range L)ᗮ = q := by
    simpa [r, q] using Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
  have hqr : Module.finrank ℝ (LinearMap.range L)ᗮ = q - r := by omega
  let bRp : OrthonormalBasis (Fin (q - r)) ℝ (LinearMap.range L)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.range L)ᗮ).reindex (finCongr hqr)
  let e_b_fun : (Fin q → ℝ) →ₗ[ℝ] U_b :=
    { toFun := fun y ↦
        (∑ i : Fin r, y (Fin.castLE hrq i) • (bR i : U_b)) +
        (∑ j : Fin (q - r), y ⟨r + j.val, by omega⟩ • (bRp j : U_b))
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          smul_smul] }
  have heb_inj : Function.Injective e_b_fun := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    set s₁ : U_b := ∑ i : Fin r, y (Fin.castLE hrq i) • (bR i : U_b)
    set s₂ : U_b := ∑ j : Fin (q - r), y ⟨r + j.val, by omega⟩ • (bRp j : U_b)
    have hs12 : s₁ = 0 ∧ s₂ = 0 := by
      have hmem1 : s₁ ∈ LinearMap.range L :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bR i).property
      have hmem2 : s₂ ∈ (LinearMap.range L)ᗮ :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bRp j).property
      have horth : ⟪s₁, s₂⟫ = 0 := hmem2 _ hmem1
      have hsq : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 = 0 := by
        rw [sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_real horth]
        have hadd0 : s₁ + s₂ = 0 := hy
        rw [hadd0, norm_zero, mul_zero]
      have hn1 : 0 ≤ ‖s₁‖ ^ 2 := sq_nonneg _
      have hn2 : 0 ≤ ‖s₂‖ ^ 2 := sq_nonneg _
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
    funext idx
    by_cases hlt : idx.val < r
    · let i : Fin r := ⟨idx.val, hlt⟩
      have hli := bR.orthonormal.linearIndependent
      have h0 : ∑ a : Fin r, y (Fin.castLE hrq a) • bR a = 0 := by
        apply Subtype.ext; simpa [s₁] using hs12.1
      exact (linearIndependent_iff'.mp hli) Finset.univ (fun a ↦ y (Fin.castLE hrq a)) h0 i
        (Finset.mem_univ i)
    · let j : Fin (q - r) := ⟨idx.val - r, by omega⟩
      have hli := bRp.orthonormal.linearIndependent
      have h0 : ∑ a : Fin (q - r), y ⟨r + a.val, by omega⟩ • bRp a = 0 := by
        apply Subtype.ext; simpa [s₂] using hs12.2
      have hres := (linearIndependent_iff'.mp hli) Finset.univ
        (fun a ↦ y ⟨r + a.val, by omega⟩) h0 j (Finset.mem_univ j)
      have hj_eq : (⟨r + j.val, by omega⟩ : Fin q) = idx := Fin.ext (by dsimp [j]; omega)
      rwa [hj_eq] at hres
  let e_b : (Fin q → ℝ) ≃ₗ[ℝ] U_b :=
    LinearEquiv.ofInjectiveOfFinrankEq e_b_fun heb_inj (by rw [Module.finrank_pi, Fintype.card_fin])
  choose v hv using fun i : Fin r ↦ (bR i).property
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = p - r := by omega
  let bK : Module.Basis (Fin (p - r)) ℝ (LinearMap.ker L) :=
    (Module.finBasis ℝ (LinearMap.ker L)).reindex (finCongr hker_dim)
  let e_a_fun : (Fin p → ℝ) →ₗ[ℝ] U_a :=
    { toFun := fun x ↦
        (∑ i : Fin r, x (Fin.castLE hrp i) • v i) +
        (∑ j : Fin (p - r), x ⟨r + j.val, by omega⟩ • (bK j : U_a))
      map_add' := fun x₁ x₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          smul_smul] }
  have hea_inj : Function.Injective e_a_fun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLx : L (e_a_fun x) = 0 := by rw [hx, map_zero]
    have hLsum : L (e_a_fun x) = ∑ i : Fin r, x (Fin.castLE hrp i) • (bR i : U_b) := by
      simp only [e_a_fun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, hv]
      have hker0 : ∑ j : Fin (p - r), x ⟨r + j.val, by omega⟩ • L (bK j : U_a) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(bK j).property, smul_zero]
      rw [hker0, add_zero]
    rw [hLsum] at hLx
    have hx_first : ∀ i : Fin r, x (Fin.castLE hrp i) = 0 := fun i ↦ by
      have h0 : ∑ a : Fin r, x (Fin.castLE hrp a) • bR a = 0 := by
        apply Subtype.ext; simpa using hLx
      exact (linearIndependent_iff'.mp bR.orthonormal.linearIndependent) Finset.univ
        (fun a ↦ x (Fin.castLE hrp a)) h0 i (Finset.mem_univ i)
    have hsum_v0 : ∑ i : Fin r, x (Fin.castLE hrp i) • v i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hx_first i, zero_smul]
    have hsum_k0 : ∑ j : Fin (p - r), x ⟨r + j.val, by omega⟩ • bK j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul]
      have hx' : (∑ i : Fin r, x (Fin.castLE hrp i) • v i) +
          (∑ j : Fin (p - r), x ⟨r + j.val, by omega⟩ • (bK j : U_a)) = 0 := hx
      rwa [hsum_v0, zero_add] at hx'
    funext idx
    by_cases hlt : idx.val < r
    · exact hx_first ⟨idx.val, hlt⟩
    · let j : Fin (p - r) := ⟨idx.val - r, by omega⟩
      have hres := (linearIndependent_iff'.mp bK.linearIndependent) Finset.univ
        (fun a ↦ x ⟨r + a.val, by omega⟩) hsum_k0 j (Finset.mem_univ j)
      have hj_eq : (⟨r + j.val, by omega⟩ : Fin p) = idx := Fin.ext (by dsimp [j]; omega)
      rwa [hj_eq] at hres
  let e_a : (Fin p → ℝ) ≃ₗ[ℝ] U_a :=
    LinearEquiv.ofInjectiveOfFinrankEq e_a_fun hea_inj (by rw [Module.finrank_pi, Fintype.card_fin])
  refine ⟨p, q, r, hr2, hrp, hrq, e_a, e_b, fun x y ↦ ?_⟩
  have hinner_L : ⟪(e_a x : EuclideanSpace ℝ (Fin d)), (e_b y : EuclideanSpace ℝ (Fin d))⟫ =
      ⟪L (e_a x), e_b y⟫ := by
    rw [real_inner_comm, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e_b y)
      (e_a x : EuclideanSpace ℝ (Fin d)), real_inner_comm]
    rfl
  rw [hinner_L]
  have hLa : L (e_a x) = ∑ i : Fin r, x (Fin.castLE hrp i) • (bR i : U_b) := by
    change L (e_a_fun x) = _
    simp only [e_a_fun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, hv]
    have hker0 : ∑ j : Fin (p - r), x ⟨r + j.val, by omega⟩ • L (bK j : U_a) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(bK j).property, smul_zero]
    rw [hker0, add_zero]
  rw [hLa]
  change ⟪∑ i : Fin r, x (Fin.castLE hrp i) • (bR i : U_b),
    (∑ i' : Fin r, y (Fin.castLE hrq i') • (bR i' : U_b)) +
    (∑ j : Fin (q - r), y ⟨r + j.val, by omega⟩ • (bRp j : U_b))⟫ = _
  rw [inner_add_right]
  have horth_part : ⟪∑ i : Fin r, x (Fin.castLE hrp i) • (bR i : U_b),
      ∑ j : Fin (q - r), y ⟨r + j.val, by omega⟩ • (bRp j : U_b)⟫ = 0 := by
    have hmem1 : ∑ i : Fin r, x (Fin.castLE hrp i) • (bR i : U_b) ∈ LinearMap.range L :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bR i).property
    have hmem2 : ∑ j : Fin (q - r), y ⟨r + j.val, by omega⟩ • (bRp j : U_b) ∈
        (LinearMap.range L)ᗮ :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bRp j).property
    exact hmem2 _ hmem1
  rw [horth_part, add_zero, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right]
    have h1 : ⟪(bR i : U_b), (bR i : U_b)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖bR i‖ ^ 2 = 1
      rw [bR.orthonormal.1 i, one_pow]
    rw [h1, mul_one, starRingEnd_apply, star_trivial, mul_comm]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right]
    have h0 : ⟪(bR i : U_b), (bR j : U_b)⟫ = 0 := by
      simpa using bR.orthonormal.2 hji.symm
    simp [h0]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem ae_swap_subspaces_imp {d : ℕ}
    (U_a U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hinter : 2 ≤ Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d))))
    {P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hP : MeasurableSet P)
    (hlhs : ∀ᵐ x_a : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
        (U_a.starProjection x_a,
          (U_b ⊓ (ℝ ∙ U_a.starProjection x_a)ᗮ).starProjection x_b) ∈ P) :
    ∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ x_a : EuclideanSpace ℝ (Fin d) ∂volume,
        ((U_a ⊓ (ℝ ∙ U_b.starProjection x_b)ᗮ).starProjection x_a,
          U_b.starProjection x_b) ∈ P := by
  obtain ⟨p, q, r, hr2, hrp, hrq, e_a, e_b, hinner⟩ := exists_dual_bases_inner_eq U_a U_b hinter
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  let Q : (Fin (p' + 1) → ℝ) → (Fin (q' + 1) → ℝ) → Prop :=
    fun x y ↦ ((e_a x : EuclideanSpace ℝ (Fin d)), (e_b y : EuclideanSpace ℝ (Fin d))) ∈ P
  have hQ_meas : MeasurableSet {z : (Fin (p' + 1) → ℝ) × (Fin (q' + 1) → ℝ) | Q z.1 z.2} := by
    have hca : Continuous fun x : Fin (p' + 1) → ℝ ↦ (e_a x : EuclideanSpace ℝ (Fin d)) :=
      (U_a.subtype.comp e_a.toLinearMap).continuous_of_finiteDimensional
    have hcb : Continuous fun y : Fin (q' + 1) → ℝ ↦ (e_b y : EuclideanSpace ℝ (Fin d)) :=
      (U_b.subtype.comp e_b.toLinearMap).continuous_of_finiteDimensional
    exact ((hca.measurable.comp measurable_fst).prodMk (hcb.measurable.comp measurable_snd)) hP
  have hlhs_coords : ∀ᵐ x : Fin (p' + 1) → ℝ ∂volume,
      ∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
        ((e_a x : EuclideanSpace ℝ (Fin d)),
          (U_b ⊓ (ℝ ∙ (e_a x : EuclideanSpace ℝ (Fin d)))ᗮ).starProjection x_b) ∈ P :=
    (ae_starProjection_iff_linearEquiv U_a e_a
      (P := fun z ↦ ∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
        (z, (U_b ⊓ (ℝ ∙ z)ᗮ).starProjection x_b) ∈ P)).mp hlhs
  have hlhs_k : ∀ k : Fin r,
      ∀ᵐ x : Fin (p' + 1) → ℝ ∂volume, x (Fin.castLE hrp k) ≠ 0 →
        ∀ᵐ y' : Fin q' → ℝ ∂volume, Q x (solveBilinY hrp hrq k x y') := by
    intro k
    refine hlhs_coords.mono fun x hx hxk ↦ ?_
    let eY_sub := solveBilinY_linearEquiv hrp hrq k hxk
    let eY : (Fin q' → ℝ) ≃ₗ[ℝ]
        (U_b ⊓ (ℝ ∙ (e_a x : EuclideanSpace ℝ (Fin d)))ᗮ :
          Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      { toFun := fun y' ↦
          ⟨(e_b (eY_sub y').val : EuclideanSpace ℝ (Fin d)), (e_b _).property, by
            rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hinner]
            exact (eY_sub y').property⟩
        map_add' := fun y₁ y₂ ↦ by apply Subtype.ext; simp [map_add]
        map_smul' := fun c y' ↦ by apply Subtype.ext; simp [map_smul]
        invFun := fun v ↦
          eY_sub.symm ⟨e_b.symm ⟨v.val, v.property.1⟩, by
            have h0 : ⟪(e_a x : EuclideanSpace ℝ (Fin d)), v.val⟫ = 0 :=
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property.2
            have heq : (e_b (e_b.symm ⟨v.val, v.property.1⟩) : EuclideanSpace ℝ (Fin d)) =
              v.val := by simp
            rw [← heq, hinner] at h0
            exact h0⟩
        left_inv := fun y' ↦ by simp
        right_inv := fun v ↦ by apply Subtype.ext; simp }
    exact (ae_starProjection_iff_linearEquiv _ eY
      (P := fun w ↦ ((e_a x : EuclideanSpace ℝ (Fin d)), w) ∈ P)).mp hx
  have hrhs_ℓ := ae_swap_canonical_bilinear hr2 hrp hrq hQ_meas hlhs_k
  rw [ae_starProjection_iff_linearEquiv U_b e_b
    (P := fun z ↦ ∀ᵐ x_a : EuclideanSpace ℝ (Fin d) ∂volume,
      ((U_a ⊓ (ℝ ∙ z)ᗮ).starProjection x_a, z) ∈ P)]
  let ℓ₀ : Fin r := ⟨0, by omega⟩
  refine ((ae_coord_ne_zero (Fin.castLE hrq ℓ₀)).and (hrhs_ℓ ℓ₀)).mono fun y ⟨hy0, hy⟩ ↦ ?_
  let eX_sub := solveBilinY_linearEquiv hrq hrp ℓ₀ hy0
  let eX : (Fin p' → ℝ) ≃ₗ[ℝ]
      (U_a ⊓ (ℝ ∙ (e_b y : EuclideanSpace ℝ (Fin d)))ᗮ :
        Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun x' ↦
        ⟨(e_a (eX_sub x').val : EuclideanSpace ℝ (Fin d)), (e_a _).property, by
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, hinner]
          have hx0 : ∑ i : Fin r, y (Fin.castLE hrq i) *
              (eX_sub x').val (Fin.castLE hrp i) = 0 := (eX_sub x').property
          rw [← hx0]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩
      map_add' := fun x₁ x₂ ↦ by apply Subtype.ext; simp [map_add]
      map_smul' := fun c x' ↦ by apply Subtype.ext; simp [map_smul]
      invFun := fun v ↦
        eX_sub.symm ⟨e_a.symm ⟨v.val, v.property.1⟩, by
          have h0 : ⟪v.val, (e_b y : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property.2
          have heq : (e_a (e_a.symm ⟨v.val, v.property.1⟩) : EuclideanSpace ℝ (Fin d)) = v.val := by
            simp
          rw [← heq, hinner] at h0
          change ∑ i : Fin r, y (Fin.castLE hrq i) *
            e_a.symm ⟨v.val, v.property.1⟩ (Fin.castLE hrp i) = 0
          rw [← h0]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩
      left_inv := fun x' ↦ by simp
      right_inv := fun v ↦ by apply Subtype.ext; simp }
  exact (ae_starProjection_iff_linearEquiv _ eX
    (P := fun w ↦ (w, (e_b y : EuclideanSpace ℝ (Fin d))) ∈ P)).mpr (hy hy0)

/-- **Bilinear orthogonal swap**: if two subspaces `U_a, U_b ≤ EuclideanSpace ℝ (Fin d)` satisfy
`2 ≤ Module.finrank ℝ (U_a ⊓ U_b)`, then for any measurable predicate `P` on pairs of vectors,
sampling `U_a.starProjection x_a` followed by `(U_b ⊓ (ℝ ∙ ·)ᗮ).starProjection x_b` holds almost
everywhere if and only if sampling `U_b` first and then `U_a ⊓ (ℝ ∙ ·)ᗮ` holds almost everywhere. -/
theorem ae_swap_subspaces {d : ℕ}
    (U_a U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hinter : 2 ≤ Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d))))
    {P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hP : MeasurableSet P) :
    (∀ᵐ x_a : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
        (U_a.starProjection x_a,
          (U_b ⊓ (ℝ ∙ U_a.starProjection x_a)ᗮ).starProjection x_b) ∈ P) ↔
    (∀ᵐ x_b : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ x_a : EuclideanSpace ℝ (Fin d) ∂volume,
        ((U_a ⊓ (ℝ ∙ U_b.starProjection x_b)ᗮ).starProjection x_a,
          U_b.starProjection x_b) ∈ P) := by
  refine ⟨ae_swap_subspaces_imp U_a U_b hinter hP, fun hrhs ↦ ?_⟩
  have hP_swap : MeasurableSet (Prod.swap ⁻¹' P) := measurable_swap hP
  have hinter' : 2 ≤ Module.finrank ℝ (U_b ⊓ U_a : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    rwa [inf_comm]
  exact ae_swap_subspaces_imp U_b U_a hinter' hP_swap hrhs

end PaperLib.InnerProductSpace
