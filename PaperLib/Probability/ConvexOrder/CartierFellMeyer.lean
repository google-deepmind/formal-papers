/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ChoquetRepresentation
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Cartier–Fell–Meyer Dilation Kernel Disintegration Theorem

This module develops Choquet barycentric inequalities and the Cartier–Fell–Meyer /
Davidson–Kennedy dilation kernel disintegration theorem on compact convex subsets of Hausdorff
locally convex real topological vector spaces:

1. **Uniform epigraph Hahn–Banach approximation & complex weak-dual representation**:
   * `ProbabilityTheory.exists_finset_strongDual_sup_sub_lt` and
     `ProbabilityTheory.exists_finset_strongDual_sup_sub_lt_of_convexOn`:
     every continuous convex function `F` on a compact convex subset `K` of a Hausdorff locally
     convex real topological vector space is uniformly approximated from strictly below within any
     `ε > 0` by a finite supremum of restrictions of continuous affine functionals `l_i x + c_i`
     (`l_i : StrongDual ℝ E`).
   * `WeakDual.exists_forall_apply_eq_re_apply`: every real-linear weak-star continuous
     functional `Λ : StrongDual ℝ (WeakDual ℂ F)` on the weak dual of a complex topological vector
     space is the real part of evaluation at a point `a : F`.

2. **Barycenters and Jensen's inequality on compact convex subsets**:
   * `ProbabilityTheory.exists_mem_convex_integral_strongDual_eq`: every Borel probability measure
     `μ` on a compact convex subset `K` of a locally convex real topological vector space admits a
     barycenter `b : K` satisfying `∫ y : K, l y.1 ∂μ = l b.1` for all `l : StrongDual ℝ E`.
   * `ProbabilityTheory.integral_le_of_continuous_convexOn` and
     `ProbabilityTheory.integral_le_of_continuousOn_convexOn`: Jensen's inequality
     `F b ≤ ∫ y : K, F y ∂μ` for continuous convex functions on `K`.
   * `ProbabilityTheory.integral_eq_of_continuous_affine` and
     `ProbabilityTheory.integral_eq_of_continuous_convex_concave`: barycentric equality
     `∫ y : K, f y ∂μ = f b` for continuous affine (or simultaneously convex and concave)
     functions on `K`.

3. **Cartier–Fell–Meyer / Davidson–Kennedy dilation kernel disintegration theorem**:
   * `ProbabilityTheory.exists_markovKernel_barycenter_of_convexOrder`,
     `ProbabilityTheory.exists_markovKernel_affine_barycenter_of_convexOrder`, and
     `ProbabilityTheory.exists_markovKernel_barycenter_of_convexOn`: given Borel probability
     measures `μ, ν` on a compact convex second-countable subset `K` dominating in the continuous
     convex order (`∫ F ∂μ ≤ ∫ F ∂ν`), there exists a Markov kernel `κ : Kernel K K` with
     `κ ∘ₘ μ = ν` and pointwise barycenter `∫ y : K, l y.1 ∂(κ x) = l x.1` for all `x : K` and
     `l : StrongDual ℝ E` (and hence `∫ y : K, f y ∂(κ x) = f x` for all continuous affine
     `f : K → ℝ`).
   * `ProbabilityTheory.convexOrder_of_markovKernel_barycenter` and
     `ProbabilityTheory.convexOrder_iff_exists_markovKernel_barycenter`: converse Jensen dominance
     and equivalence with the existence of a barycentric Markov dilation kernel.

4. **Non-vacuity and sharpness witnesses**:
   * `ProbabilityTheory.exists_ne_markovKernel_barycenter_unitInterval`: active witness on
     `Set.Icc (0 : ℝ) 1` coupling `Measure.dirac (1 / 2)` to
     `(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 1` via a non-identity dilation kernel.
   * `ProbabilityTheory.not_exists_markovKernel_barycenter_dirac_zero_one`: sharpness witness
     showing `Measure.dirac 0` and `Measure.dirac 1` on `Set.Icc (0 : ℝ) 1` fail convex order and
     admit no barycentric Markov dilation kernel.

## Main declarations

* `ProbabilityTheory.exists_finset_strongDual_sup_sub_lt`,
  `ProbabilityTheory.exists_finset_strongDual_sup_sub_lt_of_convexOn`,
  `WeakDual.exists_forall_apply_eq_re_apply`.
* `ProbabilityTheory.exists_mem_convex_integral_strongDual_eq`,
  `ProbabilityTheory.integral_le_of_continuous_convexOn`,
  `ProbabilityTheory.integral_le_of_continuousOn_convexOn`,
  `ProbabilityTheory.integral_eq_of_continuous_affine`,
  `ProbabilityTheory.integral_eq_of_continuous_convex_concave`.
* `ProbabilityTheory.exists_markovKernel_barycenter_of_convexOrder`,
  `ProbabilityTheory.exists_markovKernel_affine_barycenter_of_convexOrder`,
  `ProbabilityTheory.exists_markovKernel_barycenter_of_convexOn`,
  `ProbabilityTheory.integral_comp_continuous_of_markovKernel`,
  `ProbabilityTheory.convexOrder_of_markovKernel_barycenter`,
  `ProbabilityTheory.convexOrder_iff_exists_markovKernel_barycenter`.
* `ProbabilityTheory.exists_ne_markovKernel_barycenter_unitInterval`,
  `ProbabilityTheory.not_exists_markovKernel_barycenter_dirac_zero_one`.

## References

* Hridoyananda Saikia, *Choquet-Type Relations and a State Space Level Amendment of Arveson's
  Hyperrigidity Conjecture*, arXiv:2608.17868 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Section 1: Epigraph Hahn–Banach Approximation and Weak-Dual Representation -/

namespace ProbabilityTheory

section EpigraphApproximation

private lemma convex_subtype_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {F : K → ℝ}
    (hF_conv : ∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) :
    Convex ℝ { p : E × ℝ | ∃ hx : p.1 ∈ K, F ⟨p.1, hx⟩ ≤ p.2 } := by
  rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ a b ha hb hab
  refine ⟨hK_conv hx₁ hx₂ ha hb hab, ?_⟩
  have hle := hF_conv (x := ⟨x₁, hx₁⟩) (y := ⟨x₂, hx₂⟩) ha hb hab
  change F ⟨a • x₁ + b • x₂, hK_conv hx₁ hx₂ ha hb hab⟩ ≤ a * r₁ + b * r₂
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
    (mul_le_mul_of_nonneg_left hr₂ hb))

private lemma isClosed_subtype_epigraph {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK_comp : IsCompact K) {F : K → ℝ} (hF_cont : Continuous F) :
    IsClosed { p : E × ℝ | ∃ hx : p.1 ∈ K, F ⟨p.1, hx⟩ ≤ p.2 } := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x₀, r₀⟩ hmem
  have hx₀ : x₀ ∈ K := by
    rw [← hK_comp.isClosed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨⟨x, _⟩, ⟨hxU, _⟩, hxK, _⟩ :=
      mem_closure_iff_nhds.mp hmem (U ×ˢ univ) (prod_mem_nhds hU univ_mem)
    exact ⟨x, hxU, hxK⟩
  refine ⟨hx₀, ?_⟩
  by_contra hlt
  push Not at hlt
  dsimp only at hlt
  let m : ℝ := (r₀ + F ⟨x₀, hx₀⟩) / 2
  have hm₁ : r₀ < m := by dsimp only [m]; linarith
  have hm₂ : m < F ⟨x₀, hx₀⟩ := by dsimp only [m]; linarith
  have hnhds : { z : K | m < F z } ∈ 𝓝 (⟨x₀, hx₀⟩ : K) :=
    (hF_cont.tendsto ⟨x₀, hx₀⟩) (Ioi_mem_nhds hm₂)
  rw [nhds_subtype_eq_comap] at hnhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hnhds
  have hprod_nhds : U ×ˢ Iio m ∈ 𝓝 (x₀, r₀) := prod_mem_nhds hU_nhds (Iio_mem_nhds hm₁)
  obtain ⟨⟨x, r⟩, ⟨hxU, hr_lt⟩, hx_mem, hFx_le⟩ :=
    mem_closure_iff_nhds.mp hmem (U ×ˢ Iio m) hprod_nhds
  have hm_lt : m < F ⟨x, hx_mem⟩ := hU_sub hxU
  have hr_lt' : r < m := hr_lt
  linarith

private lemma exists_strongDual_strict_sep_at {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {F : K → ℝ} (hF_cont : Continuous F)
    (hF_conv : ∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y)
    {ε : ℝ} (hε : 0 < ε) (y : K) :
    ∃ (l : StrongDual ℝ E) (c : ℝ),
      F y - ε < l y.val + c ∧ ∀ x : K, l x.val + c < F x := by
  let epi : Set (E × ℝ) := { p : E × ℝ | ∃ hx : p.1 ∈ K, F ⟨p.1, hx⟩ ≤ p.2 }
  have hp_not : (y.val, F y - ε) ∉ epi := by
    rintro ⟨hy, hle⟩
    have hy_eq : (⟨y.val, hy⟩ : K) = y := Subtype.ext rfl
    rw [hy_eq] at hle
    linarith
  obtain ⟨Λ, u, hΛ_lt, hu_lt⟩ := geometric_hahn_banach_point_closed
    (convex_subtype_epigraph hK_conv hF_conv) (isClosed_subtype_epigraph hK_comp hF_cont) hp_not
  let Λ₁ : StrongDual ℝ E := Λ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α : ℝ := Λ (0, 1)
  have hΛ_eq : ∀ (x : E) (r : ℝ), Λ (x, r) = Λ₁ x + α * r := fun x r ↦ by
    have hdecomp : ((x, r) : E × ℝ) = (x, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm r (Λ (0, 1))]
    simp only [Λ₁, α, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hy_epi : (y.val, F y) ∈ epi := ⟨y.property, le_rfl⟩
  have hu_y : u < Λ (y.val, F y) := hu_lt _ hy_epi
  rw [hΛ_eq] at hΛ_lt hu_y
  have hα_pos : 0 < α := by
    have hmul : 0 < α * ε := by linarith
    exact pos_of_mul_pos_left hmul hε.le
  refine ⟨(-α⁻¹) • Λ₁, α⁻¹ * u, ?_, fun x ↦ ?_⟩
  · simp only [smul_apply, smul_eq_mul]
    have h1 : α * (F y - ε) < -Λ₁ y.val + u := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα_pos)
    have hinv : α⁻¹ * (α * (F y - ε)) = F y - ε := inv_mul_cancel_left₀ hα_pos.ne' _
    linarith
  · have hu_x : u < Λ (x.val, F x) := hu_lt _ ⟨x.property, le_rfl⟩
    rw [hΛ_eq] at hu_x
    simp only [smul_apply, smul_eq_mul]
    have h1 : -Λ₁ x.val + u < α * F x := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα_pos)
    have hinv : α⁻¹ * (α * F x) = F x := inv_mul_cancel_left₀ hα_pos.ne' _
    linarith

/-- Uniform epigraph Hahn–Banach approximation: on a compact convex subset `K` of a Hausdorff
locally convex real topological vector space `E`, every continuous convex function `F : K → ℝ`
is uniformly approximated from strictly below within any `ε > 0` by a finite supremum of
restrictions `x ↦ l_i x + c_i` of continuous affine functionals. -/
theorem exists_finset_strongDual_sup_sub_lt
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {F : K → ℝ} (hF_cont : Continuous F)
    (hF_conv : ∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (s : Finset ι) (hs : s.Nonempty) (l : ι → StrongDual ℝ E) (c : ι → ℝ),
      ∀ x : K, F x - ε < s.sup' hs (fun i ↦ l i x.val + c i) ∧
        s.sup' hs (fun i ↦ l i x.val + c i) < F x := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨Fin 1, Finset.univ, ⟨0, Finset.mem_univ _⟩, fun _ ↦ 0, fun _ ↦ 0, fun x ↦ ?_⟩
    exact False.elim (notMem_empty x.val x.property)
  have hpoint : ∀ y : K, ∃ (l : StrongDual ℝ E) (c : ℝ),
      F y - ε < l y.val + c ∧ ∀ x : K, l x.val + c < F x :=
    fun y ↦ exists_strongDual_strict_sep_at hK_comp hK_conv hF_cont hF_conv hε y
  choose l₀ c₀ hy_gt hx_lt using hpoint
  let U : K → Set K := fun y ↦ { x : K | F x - ε < l₀ y x.val + c₀ y }
  have hU_open : ∀ y : K, IsOpen (U y) := fun y ↦ by
    have hcont₁ : Continuous (fun x : K ↦ F x - ε) := hF_cont.sub continuous_const
    have hcont₂ : Continuous (fun x : K ↦ l₀ y x.val + c₀ y) :=
      ((l₀ y).continuous.comp continuous_subtypeVal).add continuous_const
    exact isOpen_lt hcont₁ hcont₂
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ y : K, U y := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hy_gt y⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have ht_ne : t.Nonempty := by
    have hmem := ht_cover (Set.mem_univ (⟨x₀, hx₀⟩ : K))
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, hy⟩
  let n : ℕ := t.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ht_ne
  let e : t ≃ Fin n := t.equivFin
  let s : Finset (Fin n) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let l : Fin n → StrongDual ℝ E := fun i ↦ l₀ (e.symm i).val
  let c : Fin n → ℝ := fun i ↦ c₀ (e.symm i).val
  refine ⟨Fin n, s, hs, l, c, fun x ↦ ⟨?_, ?_⟩⟩
  · have hmem := ht_cover (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    let i : Fin n := e ⟨y, hy⟩
    have hxy_mem : F x - ε < l₀ y x.val + c₀ y := hxy
    have hxy' : F x - ε < l i x.val + c i := by simpa [l, c, i, e] using hxy_mem
    exact hxy'.trans_le (Finset.le_sup' (fun j ↦ l j x.val + c j) (Finset.mem_univ i))
  · exact (Finset.sup'_lt_iff hs).mpr fun j _ ↦ hx_lt (e.symm j).val x

/-- Uniform epigraph Hahn–Banach approximation for `ConvexOn ℝ K F` on a compact convex subset `K`
of a Hausdorff locally convex real topological vector space `E`. -/
theorem exists_finset_strongDual_sup_sub_lt_of_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {F : E → ℝ} (hF_cont : ContinuousOn F K) (hF_conv : ConvexOn ℝ K F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (s : Finset ι) (hs : s.Nonempty) (l : ι → StrongDual ℝ E) (c : ι → ℝ),
      ∀ x ∈ K, F x - ε < s.sup' hs (fun i ↦ l i x + c i) ∧
        s.sup' hs (fun i ↦ l i x + c i) < F x := by
  have hF_sub : Continuous (fun x : K ↦ F x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hF_cont
  obtain ⟨ι, s, hs, l, c, hlc⟩ := exists_finset_strongDual_sup_sub_lt hK_comp hK_conv hF_sub
    (fun x y _ _ ha hb hab ↦ hF_conv.2 x.property y.property ha hb hab) hε
  exact ⟨ι, s, hs, l, c, fun x hx ↦ hlc ⟨x, hx⟩⟩

end EpigraphApproximation

end ProbabilityTheory

namespace WeakDual

/-- Every real-linear weak-star continuous functional `Λ : StrongDual ℝ (WeakDual ℂ F)` on the weak
dual of a complex topological vector space `F` is the real part of evaluation at some point
`a : F`. -/
theorem exists_forall_apply_eq_re_apply {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] (Λ : StrongDual ℝ (WeakDual ℂ F)) :
    ∃ a : F, ∀ φ : WeakDual ℂ F, Λ φ = (φ a).re := by
  let L : StrongDual ℂ (WeakDual ℂ F) :=
    { toFun := fun φ ↦ (Λ φ : ℂ) - Complex.I * (Λ (Complex.I • φ) : ℂ)
      map_add' := fun φ ψ ↦ by
        rw [smul_add, Λ.map_add, Λ.map_add]
        push_cast
        ring
      map_smul' := fun c φ ↦ by
        have hdecomp : c • φ = c.re • φ + c.im • (Complex.I • φ) := by
          rw [WeakDual.real_smul_eq_coe_smul, WeakDual.real_smul_eq_coe_smul, smul_smul,
            ← add_smul]
          congr 1
          simpa [mul_comm] using (Complex.re_add_im c).symm
        have hdecompI : Complex.I • (c • φ) =
            (-c.im) • φ + c.re • (Complex.I • φ) := by
          rw [WeakDual.real_smul_eq_coe_smul, WeakDual.real_smul_eq_coe_smul, smul_smul,
            smul_smul, ← add_smul]
          congr 1
          calc Complex.I * c = Complex.I * ((c.re : ℂ) + (c.im : ℂ) * Complex.I) := by
                rw [Complex.re_add_im c]
            _ = (c.im : ℂ) * (Complex.I * Complex.I) + (c.re : ℂ) * Complex.I := by ring
            _ = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
                  rw [Complex.I_mul_I]; push_cast; ring
        have h1 : Λ (c • φ) = c.re * Λ φ + c.im * Λ (Complex.I • φ) := by
          rw [hdecomp, Λ.map_add, Λ.map_smul, Λ.map_smul, smul_eq_mul, smul_eq_mul]
        have h2 : Λ (Complex.I • (c • φ)) = -c.im * Λ φ + c.re * Λ (Complex.I • φ) := by
          rw [hdecompI, Λ.map_add, Λ.map_smul, Λ.map_smul, smul_eq_mul, smul_eq_mul]
        change ((Λ (c • φ) : ℝ) : ℂ) - Complex.I * ((Λ (Complex.I • (c • φ)) : ℝ) : ℂ) =
          c * ((Λ φ : ℂ) - Complex.I * (Λ (Complex.I • φ) : ℂ))
        rw [h1, h2]
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc ((c.re : ℂ) * (Λ φ : ℂ) + (c.im : ℂ) * (Λ (Complex.I • φ) : ℂ)) -
              Complex.I * ((-(c.im : ℂ)) * (Λ φ : ℂ) + (c.re : ℂ) * (Λ (Complex.I • φ) : ℂ))
            = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
                ((Λ φ : ℂ) - Complex.I * (Λ (Complex.I • φ) : ℂ)) +
              (c.im : ℂ) * (Complex.I * Complex.I + 1) * (Λ (Complex.I • φ) : ℂ) := by ring
          _ = c * ((Λ φ : ℂ) - Complex.I * (Λ (Complex.I • φ) : ℂ)) := by
                rw [hI, Complex.re_add_im c]; ring
      cont := by
        have h1 : Continuous (fun φ : WeakDual ℂ F ↦ (Λ φ : ℂ)) :=
          Complex.continuous_ofReal.comp Λ.continuous
        have h2 : Continuous (fun φ : WeakDual ℂ F ↦
            Complex.I * (Λ (Complex.I • φ) : ℂ)) :=
          continuous_const.mul (Complex.continuous_ofReal.comp
            (Λ.continuous.comp (continuous_const_smul Complex.I)))
        exact h1.sub h2 }
  obtain ⟨a, ha⟩ := WeakDual.exists_forall_apply_eq_apply L
  refine ⟨a, fun φ ↦ ?_⟩
  have hre := congrArg Complex.re (ha φ)
  simpa [L] using hre

end WeakDual

/-! ### Section 2: Barycenters and Jensen's Inequality on Compact Convex Subsets -/

namespace ProbabilityTheory

section BarycenterAndJensen

private lemma integrable_of_continuous_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma exists_finset_open_cover_strongDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) [CompactSpace K] (S : Finset (StrongDual ℝ E))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → K),
      ∀ z : K, ∃ k : Fin m, ∀ l ∈ S, |l z.val - l (c k).val| < δ := by
  let U : K → Set K := fun y ↦ { z : K | ∀ l ∈ S, |l z.val - l y.val| < δ }
  have hU_open : ∀ y : K, IsOpen (U y) := fun y ↦ by
    have heq : U y = ⋂ l ∈ S, { z : K | |l z.val - l y.val| < δ } := by
      ext z; simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun l _ ↦ ?_
    exact isOpen_lt (continuous_abs.comp
      ((l.continuous.comp continuous_subtypeVal).sub continuous_const)) continuous_const
  have hU_cover : (Set.univ : Set K) ⊆ ⋃ y : K, U y := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, fun l _ ↦ by simpa using hδ⟩
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let e : t ≃ Fin t.card := t.equivFin
  refine ⟨t.card, fun k ↦ (e.symm k).val, fun z ↦ ?_⟩
  have hmem := ht_cover (Set.mem_univ z)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨y, hy, hzy⟩ := hmem
  exact ⟨e ⟨y, hy⟩, by simpa [U, e] using hzy⟩

private lemma exists_measurable_partition_strongDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (S : Finset (StrongDual ℝ E)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (B : Fin m → Set K),
      (∀ k : Fin m, MeasurableSet (B k)) ∧
      (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      (⋃ k : Fin m, B k) = Set.univ ∧
      ∀ (k : Fin m) (y₁ y₂ : K), y₁ ∈ B k → y₂ ∈ B k →
        ∀ l ∈ S, |l y₁.val - l y₂.val| < 2 * δ := by
  classical
  obtain ⟨m, c, hcov⟩ := exists_finset_open_cover_strongDual K S hδ
  let U : Fin m → Set K := fun k ↦ { z : K | ∀ l ∈ S, |l z.val - l (c k).val| < δ }
  have hU_open : ∀ k : Fin m, IsOpen (U k) := fun k ↦ by
    have heq : U k = ⋂ l ∈ S, { z : K | |l z.val - l (c k).val| < δ } := by
      ext z; simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun l _ ↦ ?_
    exact isOpen_lt (continuous_abs.comp
      ((l.continuous.comp continuous_subtypeVal).sub continuous_const)) continuous_const
  let B : Fin m → Set K := fun k ↦ U k ∩ ⋂ j : Fin m, ⋂ (_ : j < k), (U j)ᶜ
  refine ⟨m, B, fun k ↦ ?_, fun j k hjk ↦ ?_, ?_, fun k y₁ y₂ hy₁ hy₂ l hl ↦ ?_⟩
  · exact (hU_open k).measurableSet.inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hU_open j).measurableSet.compl)
  · dsimp only
    rw [Set.disjoint_left]
    intro z hzj hzk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact (Set.mem_iInter₂.mp hzk.2 j hlt) hzj.1
    · exact (Set.mem_iInter₂.mp hzj.2 k hgt) hzk.1
  · refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    let T : Finset (Fin m) := Finset.univ.filter (fun k ↦ z ∈ U k)
    have hT_ne : T.Nonempty := by
      obtain ⟨k, hk⟩ := hcov z
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin m := T.min' hT_ne
    have hk₀_mem : k₀ ∈ T := Finset.min'_mem T hT_ne
    refine Set.mem_iUnion.mpr ⟨k₀, (Finset.mem_filter.mp hk₀_mem).2, ?_⟩
    refine Set.mem_iInter₂.mpr fun j hj hzj ↦ ?_
    have hj_not_lt : ¬ j < k₀ := not_lt.mpr
      (Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩))
    exact hj_not_lt hj
  · have h1 := hy₁.1 l hl
    have h2 := hy₂.1 l hl
    calc |l y₁.val - l y₂.val| = |(l y₁.val - l (c k).val) + (l (c k).val - l y₂.val)| := by ring_nf
      _ ≤ |l y₁.val - l (c k).val| + |l (c k).val - l y₂.val| := abs_add_le _ _
      _ = |l y₁.val - l (c k).val| + |l y₂.val - l (c k).val| := by
        rw [abs_sub_comm (l (c k).val) (l y₂.val)]
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring

private lemma integral_sub_sum_partition_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    {m : ℕ} {B : Fin m → Set K} (hB_meas : ∀ k : Fin m, MeasurableSet (B k))
    (hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hB_univ : (⋃ k : Fin m, B k) = Set.univ)
    (y_rep : Fin m → K) (hy_rep : ∀ k : Fin m, (B k).Nonempty → y_rep k ∈ B k)
    (l : StrongDual ℝ E) {η : ℝ} (_hη : 0 ≤ η)
    (hdiam : ∀ (k : Fin m) (y₁ y₂ : K), y₁ ∈ B k → y₂ ∈ B k → |l y₁.val - l y₂.val| ≤ η) :
    |∫ y : K, l y.val ∂μ - l (∑ k : Fin m, (μ.real (B k)) • (y_rep k).val)| ≤ η := by
  let g : K → ℝ := fun y ↦ l y.val
  have hg_cont : Continuous g := l.continuous.comp continuous_subtypeVal
  have hg_int : Integrable g μ := integrable_of_continuous_compactSpace μ hg_cont
  have hl_sum : l (∑ k : Fin m, (μ.real (B k)) • (y_rep k).val) =
      ∑ k : Fin m, μ.real (B k) * g (y_rep k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hint_sum : ∫ y : K, g y ∂μ = ∑ k : Fin m, ∫ y in B k, g y ∂μ := by
    rw [← setIntegral_univ, ← hB_univ,
      integral_iUnion hB_meas hB_disj hg_int.integrableOn, tsum_fintype]
  have hpiece : ∀ k : Fin m,
      |∫ y in B k, g y ∂μ - μ.real (B k) * g (y_rep k)| ≤ η * μ.real (B k) := fun k ↦ by
    by_cases hk : (B k).Nonempty
    · have hconst_int : IntegrableOn (fun _ : K ↦ g (y_rep k)) (B k) μ :=
        integrableOn_const (C := g (y_rep k)) (hs := measure_ne_top μ (B k))
      have hconst_val : ∫ _ in B k, g (y_rep k) ∂μ = μ.real (B k) * g (y_rep k) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst_val, ← integral_sub hg_int.integrableOn hconst_int]
      refine abs_integral_le_integral_abs.trans ?_
      have hmono : ∫ y in B k, |g y - g (y_rep k)| ∂μ ≤ ∫ _ in B k, η ∂μ := by
        refine setIntegral_mono_on (hg_int.integrableOn.sub hconst_int).abs
          (integrableOn_const (C := η) (hs := measure_ne_top μ (B k))) (hB_meas k)
          fun y hy ↦ hdiam k y (y_rep k) hy (hy_rep k hk)
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    · rw [Set.not_nonempty_iff_eq_empty] at hk
      simp [hk]
  have hμ_sum : (∑ k : Fin m, μ.real (B k)) = 1 := by
    simp_rw [measureReal_def]
    have hmeas : μ (⋃ k, B k) = ∑ k, μ (B k) :=
      (measure_iUnion hB_disj hB_meas).trans (tsum_fintype _)
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (B k)),
      ← hmeas, hB_univ, measure_univ, ENNReal.toReal_one]
  rw [hl_sum, hint_sum, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin m, (∫ y in B k, g y ∂μ - μ.real (B k) * g (y_rep k))|
      ≤ ∑ k : Fin m, |∫ y in B k, g y ∂μ - μ.real (B k) * g (y_rep k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, η * μ.real (B k) := Finset.sum_le_sum fun k _ ↦ hpiece k
    _ = η * ∑ k : Fin m, μ.real (B k) := (Finset.mul_sum _ _ _).symm
    _ = η := by rw [hμ_sum, mul_one]

/-- Existence of barycenters for Borel probability measures on compact convex subsets `K` of a
locally convex real topological vector space `E`: there exists `b : K` such that
`∫ y : K, l y.val ∂μ = l b.val` for every continuous linear functional `l : StrongDual ℝ E`. -/
theorem exists_mem_convex_integral_strongDual_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] :
    ∃ b : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ = l b.val := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := nonempty_of_isProbabilityMeasure μ
  let ι := Finset (StrongDual ℝ E) × ℕ
  have h_part : ∀ idx : ι,
      ∃ (m : ℕ) (B : Fin m → Set K),
        (∀ k : Fin m, MeasurableSet (B k)) ∧
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
        (⋃ k : Fin m, B k) = Set.univ ∧
        ∀ (k : Fin m) (y₁ y₂ : K), y₁ ∈ B k → y₂ ∈ B k →
          ∀ l ∈ idx.1, |l y₁.val - l y₂.val| < 2 * (1 / ((idx.2 : ℝ) + 1)) :=
    fun idx ↦ exists_measurable_partition_strongDual K idx.1 (by positivity)
  choose m B hB_meas hB_disj hB_univ hB_diam using h_part
  let y_rep : ∀ idx : ι, Fin (m idx) → K := fun idx k ↦
    if hk : (B idx k).Nonempty then hk.some else Classical.arbitrary K
  have hy_rep : ∀ (idx : ι) (k : Fin (m idx)), (B idx k).Nonempty → y_rep idx k ∈ B idx k :=
    fun idx k hk ↦ by
      change (if hk' : (B idx k).Nonempty then hk'.some else Classical.arbitrary K) ∈ B idx k
      rw [dite_eq_left hk]
      exact hk.some_mem
  let z_pt : ι → E := fun idx ↦ ∑ k : Fin (m idx), (μ.real (B idx k)) • (y_rep idx k).val
  have hz_mem : ∀ idx : ι, z_pt idx ∈ K := fun idx ↦ by
    refine hK_conv.sum_mem (fun k _ ↦ measureReal_nonneg) ?_ (fun k _ ↦ (y_rep idx k).property)
    simp_rw [measureReal_def]
    have hmeas : μ (⋃ k, B idx k) = ∑ k, μ (B idx k) :=
      (measure_iUnion (hB_disj idx) (hB_meas idx)).trans (tsum_fintype _)
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (B idx k)),
      ← hmeas, hB_univ idx, measure_univ, ENNReal.toReal_one]
  have : IsDirected ι (· ≤ ·) := ⟨fun a b ↦ ⟨(a.1 ∪ b.1, max a.2 b.2),
    ⟨Finset.subset_union_left, le_max_left _ _⟩,
    ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  obtain ⟨b_val, hb_mem, hb_clust⟩ := hK_comp.exists_clusterPt (f := Filter.map z_pt atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hz_mem)))
  refine ⟨⟨b_val, hb_mem⟩, fun l ↦ ?_⟩
  have htend : Tendsto (fun idx : ι ↦ l (z_pt idx)) atTop (𝓝 (∫ y : K, l y.val ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨({l}, N), fun idx hidx ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hη_nonneg : 0 ≤ 2 * (1 / ((idx.2 : ℝ) + 1)) := by positivity
    have hle := integral_sub_sum_partition_le K μ (hB_meas idx) (hB_disj idx) (hB_univ idx)
      (y_rep idx) (hy_rep idx) l hη_nonneg (fun k y₁ y₂ hy₁ hy₂ ↦
        (hB_diam idx k y₁ y₂ hy₁ hy₂ l (hidx.1 (Finset.mem_singleton_self l))).le)
    have hN_le : (N : ℝ) ≤ (idx.2 : ℝ) := Nat.cast_le.mpr hidx.2
    have hdiv_le : 1 / ((idx.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hclust_l : ClusterPt (l b_val) (Filter.map (fun idx : ι ↦ l (z_pt idx)) atTop) :=
    hb_clust.map l.continuous.continuousAt (tendsto_map' le_rfl)
  obtain ⟨U, hUle, hUtend⟩ := clusterPt_iff_ultrafilter.mp hclust_l
  exact (tendsto_nhds_unique hUtend (hUle.trans htend)).symm

/-- **Jensen's inequality on compact convex sets**: for any Borel probability measure `μ` on a
compact convex subset `K` of a Hausdorff locally convex real topological vector space `E` with
barycenter `b : K`, and any continuous convex function `F : K → ℝ`, `F b ≤ ∫ y : K, F y ∂μ`. -/
theorem integral_le_of_continuous_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {b : K} (hb : ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ = l b.val)
    {F : K → ℝ} (hF_cont : Continuous F)
    (hF_conv : ∀ ⦃x y : K⦄ ⦃a b' : ℝ⦄ (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1),
      F ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩ ≤ a * F x + b' * F y) :
    F b ≤ ∫ y : K, F y ∂μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hF_int : Integrable F μ := integrable_of_continuous_compactSpace μ hF_cont
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ι, s, hs, l, c, hlc⟩ :=
    exists_finset_strongDual_sup_sub_lt hK_comp hK_conv hF_cont hF_conv hε
  let g : K → ℝ := fun y ↦ s.sup' hs (fun i ↦ l i y.val + c i)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply hs fun i _ ↦
      ((l i).continuous.comp continuous_subtypeVal).add continuous_const
  have hg_int : Integrable g μ := integrable_of_continuous_compactSpace μ hg_cont
  have hg_le_F : ∫ y : K, g y ∂μ ≤ ∫ y : K, F y ∂μ :=
    integral_mono hg_int hF_int fun y ↦ (hlc y).2.le
  have hb_le_g : g b ≤ ∫ y : K, g y ∂μ := by
    refine (Finset.sup'_le_iff hs (fun i ↦ l i b.val + c i)).mpr fun i hi ↦ ?_
    have hi_cont : Continuous (fun y : K ↦ l i y.val + c i) :=
      ((l i).continuous.comp continuous_subtypeVal).add continuous_const
    have hi_int : Integrable (fun y : K ↦ l i y.val + c i) μ :=
      integrable_of_continuous_compactSpace μ hi_cont
    have hl_int : Integrable (fun y : K ↦ l i y.val) μ :=
      integrable_of_continuous_compactSpace μ ((l i).continuous.comp continuous_subtypeVal)
    have hint_eq : ∫ y : K, (l i y.val + c i) ∂μ = l i b.val + c i := by
      rw [integral_add hl_int (integrable_const (c i)), hb (l i), integral_const, probReal_univ,
        one_smul]
    rw [← hint_eq]
    exact integral_mono hi_int hg_int fun y ↦ Finset.le_sup' (fun j ↦ l j y.val + c j) hi
  linarith [(hlc b).1]

/-- Jensen's inequality for `ConvexOn ℝ K F` on a compact convex subset `K` of a Hausdorff locally
convex real topological vector space `E`. -/
theorem integral_le_of_continuousOn_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {b : K} (hb : ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ = l b.val)
    {F : E → ℝ} (hF_cont : ContinuousOn F K) (hF_conv : ConvexOn ℝ K F) :
    F b.val ≤ ∫ y : K, F y.val ∂μ :=
  integral_le_of_continuous_convexOn hK_comp hK_conv μ hb
    (continuousOn_iff_continuous_domRestrict.mp hF_cont)
    (fun x y _ _ ha hb' hab ↦ hF_conv.2 x.property y.property ha hb' hab)

/-- Barycentric equality for continuous affine functions on a compact convex subset `K` of a
Hausdorff locally convex real topological vector space `E`. -/
theorem integral_eq_of_continuous_affine
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {b : K} (hb : ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ = l b.val)
    {f : K → ℝ} (hf_cont : Continuous f)
    (hf_aff : ∀ ⦃x y : K⦄ ⦃a b' : ℝ⦄ (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1),
      f ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩ = a * f x + b' * f y) :
    ∫ y : K, f y ∂μ = f b := by
  have hle₁ : f b ≤ ∫ y : K, f y ∂μ :=
    integral_le_of_continuous_convexOn hK_comp hK_conv μ hb hf_cont
      (fun x y _ _ ha hb' hab ↦ (hf_aff ha hb' hab).le)
  have hle₂ : (-f) b ≤ ∫ y : K, (-f) y ∂μ :=
    integral_le_of_continuous_convexOn hK_comp hK_conv μ hb hf_cont.neg
      (fun x y a b' ha hb' hab ↦ by
        change -(f ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩) ≤
          a * (-(f x)) + b' * (-(f y))
        rw [hf_aff ha hb' hab]
        linarith)
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₂ hle₁

/-- Barycentric equality for continuous functions on `K` that are simultaneously convex and
concave on `K`. -/
theorem integral_eq_of_continuous_convex_concave
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]
    {b : K} (hb : ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂μ = l b.val)
    {f : K → ℝ} (hf_cont : Continuous f)
    (hf_conv : ∀ ⦃x y : K⦄ ⦃a b' : ℝ⦄ (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1),
      f ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩ ≤ a * f x + b' * f y)
    (hf_conc : ∀ ⦃x y : K⦄ ⦃a b' : ℝ⦄ (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1),
      (-f) ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩ ≤
        a * (-f) x + b' * (-f) y) :
    ∫ y : K, f y ∂μ = f b :=
  integral_eq_of_continuous_affine hK_comp hK_conv μ hb hf_cont
    (fun x y a b' ha hb' hab ↦ le_antisymm (hf_conv ha hb' hab)
      (by
        have h := @hf_conc x y a b' ha hb' hab
        change -(f ⟨a • x.val + b' • y.val, hK_conv x.property y.property ha hb' hab⟩) ≤
          a * (-(f x)) + b' * (-(f y)) at h
        linarith))

end BarycenterAndJensen

/-! ### Section 3: Cartier–Fell–Meyer / Davidson–Kennedy Dilation Kernel Disintegration -/

section CartierFellMeyer

private noncomputable def dualProjCLM {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (u : ℕ → StrongDual ℝ E) (N : ℕ) :
    E →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N ↦ u i)

private lemma convexOrder_map_dualProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ∀ F : K → ℝ, Continuous F →
      (∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) →
      ∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν)
    (u : ℕ → StrongDual ℝ E) (N : ℕ) :
    let πN : K → EuclideanSpace ℝ (Fin N) := fun x ↦ dualProjCLM u N x.val
    ConvexOrder (μ.map πN) (ν.map πN) := by
  dsimp only
  let πN : K → EuclideanSpace ℝ (Fin N) := fun x ↦ dualProjCLM u N x.val
  have hπN_cont : Continuous πN := (dualProjCLM u N).continuous.comp continuous_subtypeVal
  have hπN_meas : Measurable πN := hπN_cont.measurable
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hint_id : ∀ η : Measure K, IsProbabilityMeasure η →
      Integrable (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (η.map πN) := by
    intro η _
    rw [integrable_map_measure aestronglyMeasurable_id hπN_meas.aemeasurable]
    exact hπN_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace πN)
  refine convexOrder_iff.mpr
    ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hint_id μ inferInstance⟩,
     hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hint_id ν inferInstance⟩,
     fun f hf_conv hf_cont _ _ ↦ ?_⟩
  let F : K → ℝ := fun x ↦ f (πN x)
  have hF_cont : Continuous F := hf_cont.comp hπN_cont
  have hF_conv : ∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y := by
    intro x y a b ha hb hab
    have hlin : πN ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ =
        a • πN x + b • πN y := by
      simp [πN, map_add, map_smul]
    change f (πN ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩) ≤
      a * f (πN x) + b * f (πN y)
    rw [hlin]
    exact hf_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [integral_map hπN_meas.aemeasurable hf_cont.aestronglyMeasurable,
    integral_map hπN_meas.aemeasurable hf_cont.aestronglyMeasurable]
  exact hcx F hF_cont hF_conv

private lemma ae_condKernel_eq_of_map_prodMk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂((μ.map fun x ↦ (x, f x)).condKernel x), y = f x := by
  let α : Measure (X × Y) := μ.map fun x ↦ (x, f x)
  have hα : TauCeti.IsCoupling α μ (μ.map f) :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id μ)
      (hf.measurePreserving μ)
  have hS : MeasurableSet { p : X × Y | p.2 = f p.1 } :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hae_α : ∀ᵐ p ∂α, p.2 = f p.1 := by
    rw [ae_iff]
    change α { p : X × Y | p.2 = f p.1 }ᶜ = 0
    rw [Measure.map_apply (measurable_id'.prodMk hf) hS.compl]
    have hpre : (fun x : X ↦ (x, f x)) ⁻¹' { p : X × Y | p.2 = f p.1 }ᶜ = ∅ := by
      ext x; simp
    simp [hpre]
  rw [← hα.compProd_condKernel] at hae_α
  exact Measure.ae_ae_of_ae_compProd hae_α

private lemma ae_condKernel_snd_eq_of_map_prodMk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    [StandardBorelSpace Y] [Nonempty Y] (ν : Measure Y)
    [IsFiniteMeasure ν] {g : Y → X} (hg : Measurable g) :
    ∀ᵐ x ∂(ν.map g), ∀ᵐ y ∂((ν.map fun y ↦ (g y, y)).condKernel x), x = g y := by
  let β : Measure (X × Y) := ν.map fun y ↦ (g y, y)
  have hβ : TauCeti.IsCoupling β (ν.map g) ν :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (hg.measurePreserving ν)
      (MeasurePreserving.id ν)
  have hS : MeasurableSet { q : X × Y | q.1 = g q.2 } :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hae_β : ∀ᵐ q ∂β, q.1 = g q.2 := by
    rw [ae_iff]
    change β { q : X × Y | q.1 = g q.2 }ᶜ = 0
    rw [Measure.map_apply (hg.prodMk measurable_id') hS.compl]
    have hpre : (fun y : Y ↦ (g y, y)) ⁻¹' { q : X × Y | q.1 = g q.2 }ᶜ = ∅ := by
      ext y; simp
    simp [hpre]
  rw [← hβ.compProd_condKernel] at hae_β
  exact Measure.ae_ae_of_ae_compProd hae_β

private noncomputable def liftedMarkovKernel {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} [MeasurableSpace K]
    [StandardBorelSpace K] [Nonempty K] (μ ν : Measure K) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (u : ℕ → StrongDual ℝ E) (N : ℕ)
    (γ : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (hγ : IsMartingaleCouplingMeasure γ
      (μ.map fun x : K ↦ dualProjCLM u N x.val)
      (ν.map fun y : K ↦ dualProjCLM u N y.val)) : Kernel K K :=
  let πN : K → EuclideanSpace ℝ (Fin N) := fun x ↦ dualProjCLM u N x.val
  let α : Measure (K × EuclideanSpace ℝ (Fin N)) := μ.map fun x ↦ (x, πN x)
  let β : Measure (EuclideanSpace ℝ (Fin N) × K) := ν.map fun y ↦ (πN y, y)
  have : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  (β.condKernel ∘ₖ γ.condKernel) ∘ₖ α.condKernel

private lemma isMarkovKernel_and_coupling_liftedMarkovKernel {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {K : Set E} [MeasurableSpace K] [BorelSpace K]
    [StandardBorelSpace K] [Nonempty K] (μ ν : Measure K) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (u : ℕ → StrongDual ℝ E) (N : ℕ)
    {γ : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}
    (hγ : IsMartingaleCouplingMeasure γ
      (μ.map fun x : K ↦ dualProjCLM u N x.val)
      (ν.map fun y : K ↦ dualProjCLM u N y.val)) :
    IsMarkovKernel (liftedMarkovKernel μ ν u N γ hγ) ∧
      TauCeti.IsCoupling (μ ⊗ₘ liftedMarkovKernel μ ν u N γ hγ) μ ν := by
  let πN : K → EuclideanSpace ℝ (Fin N) := fun x ↦ dualProjCLM u N x.val
  let α : Measure (K × EuclideanSpace ℝ (Fin N)) := μ.map fun x ↦ (x, πN x)
  let β : Measure (EuclideanSpace ℝ (Fin N) × K) := ν.map fun y ↦ (πN y, y)
  have hπN_meas : Measurable πN :=
    ((dualProjCLM u N).continuous.comp continuous_subtypeVal).measurable
  have hα : TauCeti.IsCoupling α μ (μ.map πN) :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id μ)
      (hπN_meas.measurePreserving μ)
  have hβ : TauCeti.IsCoupling β (ν.map πN) ν :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (hπN_meas.measurePreserving ν)
      (MeasurePreserving.id ν)
  have : IsProbabilityMeasure α := hα.isProbabilityMeasure
  have : IsProbabilityMeasure β := hβ.isProbabilityMeasure
  have : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have hmk : IsMarkovKernel (liftedMarkovKernel μ ν u N γ hγ) := by
    unfold liftedMarkovKernel
    infer_instance
  refine ⟨hmk, ?_⟩
  rw [TauCeti.isCoupling_compProd_iff]
  unfold liftedMarkovKernel
  calc ((β.condKernel ∘ₖ γ.condKernel) ∘ₖ α.condKernel) ∘ₘ μ
      = (β.condKernel ∘ₖ γ.condKernel) ∘ₘ (α.condKernel ∘ₘ μ) := Measure.comp_assoc.symm
    _ = β.condKernel ∘ₘ (γ.condKernel ∘ₘ (α.condKernel ∘ₘ μ)) := Measure.comp_assoc.symm
    _ = ν := by
        rw [hα.condKernel_comp, hγ.isCoupling.condKernel_comp, hβ.condKernel_comp]

private lemma ae_integral_lifted_kernel_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK_comp : IsCompact K)
    [MeasurableSpace K] [BorelSpace K] [StandardBorelSpace K] [Nonempty K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : ℕ → StrongDual ℝ E) (N : ℕ)
    {γ : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}
    (hγ : IsMartingaleCouplingMeasure γ
      (μ.map fun x : K ↦ dualProjCLM u N x.val)
      (ν.map fun y : K ↦ dualProjCLM u N y.val))
    {j : ℕ} (hj : j < N) :
    ∀ᵐ x ∂μ, ∫ y : K, u j y.val ∂(liftedMarkovKernel μ ν u N γ hγ x) = u j x.val := by
  let EN := EuclideanSpace ℝ (Fin N)
  let πN : K → EN := fun x ↦ dualProjCLM u N x.val
  let α : Measure (K × EN) := μ.map fun x ↦ (x, πN x)
  let β : Measure (EN × K) := ν.map fun y ↦ (πN y, y)
  have hπN_cont : Continuous πN := (dualProjCLM u N).continuous.comp continuous_subtypeVal
  have hπN_meas : Measurable πN := hπN_cont.measurable
  have hα : TauCeti.IsCoupling α μ (μ.map πN) :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id μ)
      (hπN_meas.measurePreserving μ)
  have hβ : TauCeti.IsCoupling β (ν.map πN) ν :=
    TauCeti.isCoupling_map_prodMk_of_measurePreserving (hπN_meas.measurePreserving ν)
      (MeasurePreserving.id ν)
  have : IsProbabilityMeasure α := hα.isProbabilityMeasure
  have : IsProbabilityMeasure β := hβ.isProbabilityMeasure
  have : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have hae_α : ∀ᵐ x ∂μ, ∀ᵐ z ∂(α.condKernel x), z = πN x :=
    ae_condKernel_eq_of_map_prodMk μ hπN_meas
  have hae_β : ∀ᵐ w ∂(ν.map πN), ∀ᵐ y ∂(β.condKernel w), w = πN y :=
    ae_condKernel_snd_eq_of_map_prodMk ν hπN_meas
  have hae_β' : ∀ᵐ z ∂(μ.map πN), ∀ᵐ w ∂(γ.condKernel z),
      ∀ᵐ y ∂(β.condKernel w), w = πN y := by
    rw [← hγ.isCoupling.condKernel_comp] at hae_β
    exact Measure.ae_ae_of_ae_comp hae_β
  have hae_β'' : ∀ᵐ x ∂μ, ∀ᵐ z ∂(α.condKernel x), ∀ᵐ w ∂(γ.condKernel z),
      ∀ᵐ y ∂(β.condKernel w), w = πN y := by
    rw [← hα.condKernel_comp] at hae_β'
    exact Measure.ae_ae_of_ae_comp hae_β'
  have hae_γ_mean : ∀ᵐ x ∂μ, ∀ᵐ z ∂(α.condKernel x), ∫ w : EN, w ∂(γ.condKernel z) = z := by
    have hmean := hγ.ae_integral_condKernel_eq
    rw [← hα.condKernel_comp] at hmean
    exact Measure.ae_ae_of_ae_comp hmean
  have hae_γ_int : ∀ᵐ x ∂μ, ∀ᵐ z ∂(α.condKernel x), Integrable (id : EN → EN) (γ.condKernel z) := by
    have hsnd : Integrable (Prod.snd : EN × EN → EN) γ := hγ.integrable_snd
    rw [← hγ.isCoupling.compProd_condKernel, Measure.integrable_compProd_iff
      hsnd.aestronglyMeasurable] at hsnd
    have hint := hsnd.1
    rw [← hα.condKernel_comp] at hint
    exact Measure.ae_ae_of_ae_comp hint
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let fj : K → ℝ := fun y ↦ u j y.val
  have hfj_cont : Continuous fj := (u j).continuous.comp continuous_subtypeVal
  let jN : Fin N := ⟨j, hj⟩
  let pj : EN →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) jN
  filter_upwards [hae_α, hae_β'', hae_γ_mean, hae_γ_int] with x hxα hxβ hxγm hxγi
  unfold liftedMarkovKernel
  rw [Kernel.comp_apply, Measure.comp_eq_comp_const_apply]
  have hint_comp1 : Integrable fj (((β.condKernel ∘ₖ γ.condKernel) ∘ₖ
      Kernel.const Unit (α.condKernel x)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact integrable_of_continuous_compactSpace _ hfj_cont
  rw [Kernel.integral_comp hint_comp1, Kernel.const_apply]
  have houter : ∀ᵐ z ∂(α.condKernel x),
      (∫ y : K, fj y ∂((β.condKernel ∘ₖ γ.condKernel) z)) = (πN x) jN := by
    filter_upwards [hxα, hxβ, hxγm, hxγi] with z hzx hzw hzm hzi
    have hint_bg : Integrable fj ((β.condKernel ∘ₖ γ.condKernel) z) :=
      integrable_of_continuous_compactSpace _ hfj_cont
    rw [Kernel.integral_comp hint_bg]
    have hmid : ∀ᵐ w ∂(γ.condKernel z), (∫ y : K, fj y ∂(β.condKernel w)) = pj w := by
      filter_upwards [hzw] with w hwy
      have heq_w : ∀ᵐ y ∂(β.condKernel w), fj y = pj w := by
        filter_upwards [hwy] with y hy
        change u j y.val = w jN
        rw [hy]
        rfl
      have hprob_β : IsProbabilityMeasure (β.condKernel w) :=
        IsMarkovKernel.isProbabilityMeasure w
      rw [integral_congr_ae heq_w, integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hmid]
    exact (pj.integral_comp_comm hzi).trans (by dsimp only [id_eq]; rw [hzm, hzx]; rfl)
  have hprob_α : IsProbabilityMeasure (α.condKernel x) :=
    IsMarkovKernel.isProbabilityMeasure x
  rw [integral_congr_ae houter, integral_const, probReal_univ, one_smul]
  rfl

private noncomputable def projBCF {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (u : ℕ → StrongDual ℝ E) (M : ℕ)
    (ψ : EuclideanSpace ℝ (Fin M) →ᵇ ℝ) : C(K, ℝ) where
  toFun x := ψ (dualProjCLM u M x.val)
  continuous_toFun := ψ.continuous.comp ((dualProjCLM u M).continuous.comp continuous_subtypeVal)

private noncomputable def restrictEuclideanPiLp (M N : ℕ) (h : M ≤ N) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) :=
  fun z ↦ WithLp.toLp 2 (fun i : Fin M ↦ z (Fin.castLE h i))

private lemma continuous_restrictEuclideanPiLp (M N : ℕ) (h : M ≤ N) :
    Continuous (restrictEuclideanPiLp M N h) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) (Fin.castLE h i))

private lemma restrictEuclideanPiLp_dualProjCLM {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (u : ℕ → StrongDual ℝ E) (M N : ℕ) (h : M ≤ N) (x : E) :
    restrictEuclideanPiLp M N h (dualProjCLM u N x) = dualProjCLM u M x := by
  ext i
  rfl

private noncomputable def bcfCombine {M₁ M₂ : ℕ} (op : ℝ → ℝ → ℝ)
    (hop_cont : Continuous fun p : ℝ × ℝ ↦ op p.1 p.2) (C : ℝ)
    (ψ₁ : EuclideanSpace ℝ (Fin M₁) →ᵇ ℝ) (ψ₂ : EuclideanSpace ℝ (Fin M₂) →ᵇ ℝ)
    (hbd : ∀ v : EuclideanSpace ℝ (Fin (max M₁ M₂)),
      |op (ψ₁ (restrictEuclideanPiLp M₁ (max M₁ M₂) (le_max_left M₁ M₂) v))
        (ψ₂ (restrictEuclideanPiLp M₂ (max M₁ M₂) (le_max_right M₁ M₂) v))| ≤ C) :
    EuclideanSpace ℝ (Fin (max M₁ M₂)) →ᵇ ℝ :=
  { toFun := fun z ↦
      op (ψ₁ (restrictEuclideanPiLp M₁ (max M₁ M₂) (le_max_left M₁ M₂) z))
        (ψ₂ (restrictEuclideanPiLp M₂ (max M₁ M₂) (le_max_right M₁ M₂) z))
    continuous_toFun := hop_cont.comp
      ((ψ₁.continuous.comp (continuous_restrictEuclideanPiLp _ _ _)).prodMk
        (ψ₂.continuous.comp (continuous_restrictEuclideanPiLp _ _ _)))
    map_bounded' := ⟨2 * C, fun z w ↦ by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hbd z, hbd w])⟩ }

private noncomputable def projSubalgebra {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (u : ℕ → StrongDual ℝ E) : Subalgebra ℝ C(K, ℝ) where
  carrier := { f : C(K, ℝ) | ∃ (M : ℕ) (ψ : EuclideanSpace ℝ (Fin M) →ᵇ ℝ), f = projBCF K u M ψ }
  mul_mem' := by
    rintro _ _ ⟨M₁, ψ₁, rfl⟩ ⟨M₂, ψ₂, rfl⟩
    refine ⟨max M₁ M₂, bcfCombine (· * ·) continuous_mul (‖ψ₁‖ * ‖ψ₂‖)
      ψ₁ ψ₂ (fun v ↦ ?_), ContinuousMap.ext fun x ↦ ?_⟩
    · rw [abs_mul]
      exact mul_le_mul (ψ₁.norm_coe_le_norm _) (ψ₂.norm_coe_le_norm _)
        (abs_nonneg _) (norm_nonneg _)
    · change ψ₁ (dualProjCLM u M₁ x.val) * ψ₂ (dualProjCLM u M₂ x.val) =
        ψ₁ (restrictEuclideanPiLp M₁ (max M₁ M₂) (le_max_left M₁ M₂)
          (dualProjCLM u (max M₁ M₂) x.val)) *
          ψ₂ (restrictEuclideanPiLp M₂ (max M₁ M₂) (le_max_right M₁ M₂)
            (dualProjCLM u (max M₁ M₂) x.val))
      rw [restrictEuclideanPiLp_dualProjCLM, restrictEuclideanPiLp_dualProjCLM]
  one_mem' := ⟨0, 1, ContinuousMap.ext fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨M₁, ψ₁, rfl⟩ ⟨M₂, ψ₂, rfl⟩
    refine ⟨max M₁ M₂, bcfCombine (· + ·) continuous_add (‖ψ₁‖ + ‖ψ₂‖)
      ψ₁ ψ₂ (fun v ↦ ?_), ContinuousMap.ext fun x ↦ ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (ψ₁.norm_coe_le_norm _) (ψ₂.norm_coe_le_norm _))
    · change ψ₁ (dualProjCLM u M₁ x.val) + ψ₂ (dualProjCLM u M₂ x.val) =
        ψ₁ (restrictEuclideanPiLp M₁ (max M₁ M₂) (le_max_left M₁ M₂)
          (dualProjCLM u (max M₁ M₂) x.val)) +
          ψ₂ (restrictEuclideanPiLp M₂ (max M₁ M₂) (le_max_right M₁ M₂)
            (dualProjCLM u (max M₁ M₂) x.val))
      rw [restrictEuclideanPiLp_dualProjCLM, restrictEuclideanPiLp_dualProjCLM]
  zero_mem' := ⟨0, 0, ContinuousMap.ext fun _ ↦ rfl⟩
  algebraMap_mem' r := ⟨0, BoundedContinuousFunction.const _ r, ContinuousMap.ext fun _ ↦ rfl⟩

private lemma separatesPoints_projSubalgebra {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) (u : ℕ → StrongDual ℝ E)
    (hu_bound : ∀ n : ℕ, ∀ x ∈ K, |u n x| ≤ 1)
    (hu_sep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ n : ℕ, u n x ≠ u n y) :
    (projSubalgebra K u).SeparatesPoints := by
  intro x y hxy
  obtain ⟨k, hk⟩ := hu_sep x.val x.property y.val y.property (Subtype.coe_ne_coe.mpr hxy)
  let kM : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let ψ : EuclideanSpace ℝ (Fin (k + 1)) →ᵇ ℝ :=
    { toFun := fun z ↦ max (-1 : ℝ) (min (1 : ℝ) (z kM))
      continuous_toFun := continuous_const.max (continuous_const.min
        (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) kM))
      map_bounded' := ⟨2, fun z w ↦ by
        have hbd : ∀ v : EuclideanSpace ℝ (Fin (k + 1)),
            |max (-1 : ℝ) (min (1 : ℝ) (v kM))| ≤ 1 := fun v ↦
          abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hbd z, hbd w])⟩ }
  refine ⟨projBCF K u (k + 1) ψ, ⟨projBCF K u (k + 1) ψ, ⟨k + 1, ψ, rfl⟩, rfl⟩, ?_⟩
  have hclamp : ∀ z : K, projBCF K u (k + 1) ψ z = u k z.val := fun z ↦ by
    have hz_bd : |u k z.val| ≤ 1 := hu_bound k z.val z.property
    rw [abs_le] at hz_bd
    change max (-1 : ℝ) (min (1 : ℝ) (u k z.val)) = u k z.val
    rw [min_eq_right hz_bd.2, max_eq_right hz_bd.1]
  rw [hclamp x, hclamp y]
  exact hk

private lemma ae_nonpos_of_withDensity_eq {K : Type*} [MeasurableSpace K]
    (μ : Measure K) {p q : K → ℝ}
    (hp_meas : Measurable p) (_hq_meas : Measurable q)
    (_hp_nn : ∀ x, 0 ≤ p x) (_hq_nn : ∀ x, 0 ≤ q x)
    (heq : μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))
    (hpq : ∀ x, 0 < p x → q x = 0) :
    ∀ᵐ x ∂μ, p x ≤ 0 := by
  let s : Set K := { x : K | 0 < p x }
  have hs : MeasurableSet s := measurableSet_lt measurable_const hp_meas
  have hμq : μ.withDensity (fun x ↦ ENNReal.ofReal (q x)) s = 0 := by
    rw [withDensity_apply _ hs]
    refine setLIntegral_eq_zero hs fun x hx ↦ ?_
    rw [hpq x hx, ENNReal.ofReal_zero]
    rfl
  have hμp : μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) s = 0 := heq ▸ hμq
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hp_meas.ennreal_ofReal] at hμp
  have hae_imp : ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (p x) = 0 :=
    (ae_restrict_iff' hs).mp hμp
  filter_upwards [hae_imp] with x hx
  by_contra hpos
  push Not at hpos
  have hzero : ENNReal.ofReal (p x) = 0 := hx hpos
  rw [ENNReal.ofReal_eq_zero] at hzero
  exact hpos.not_ge hzero

private lemma ae_zero_of_forall_continuousMap_integral_mul_eq_zero {K : Type*}
    [TopologicalSpace K] [TopologicalSpace.PseudoMetrizableSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    {φ : K → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ μ)
    (hint : ∀ f : C(K, ℝ), ∫ x : K, f x * φ x ∂μ = 0) :
    φ =ᵐ[μ] 0 := by
  let posPart : K → ℝ := fun x ↦ max (φ x) 0
  let negPart : K → ℝ := fun x ↦ max (-φ x) 0
  have hpos_meas : Measurable posPart := hφ_meas.max measurable_const
  have hneg_meas : Measurable negPart := hφ_meas.neg.max measurable_const
  have hpos_nn : ∀ x, 0 ≤ posPart x := fun _ ↦ le_max_right _ _
  have hneg_nn : ∀ x, 0 ≤ negPart x := fun _ ↦ le_max_right _ _
  have hpos_int : Integrable posPart μ := hφ_int.pos_part
  have hneg_int : Integrable negPart μ := hφ_int.neg.pos_part
  let μ₁ : Measure K := μ.withDensity fun x ↦ ENNReal.ofReal (posPart x)
  let μ₂ : Measure K := μ.withDensity fun x ↦ ENNReal.ofReal (negPart x)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
  have h_wd : ∀ (q : K → ℝ) (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (h : K →ᵇ ℝ),
      ∫ x : K, h x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (q x)) =
        ∫ x : K, h x * q x ∂μ := fun q hq_meas hq_nn h ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all μ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul, mul_comm])
  have hμ_eq : μ₁ = μ₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ by
    have hmul_pos : Integrable (fun x : K ↦ h x * posPart x) μ :=
      hpos_int.bdd_mul h.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ h.norm_coe_le_norm x)
    have hmul_neg : Integrable (fun x : K ↦ h x * negPart x) μ :=
      hneg_int.bdd_mul h.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ h.norm_coe_le_norm x)
    rw [h_wd posPart hpos_meas hpos_nn h, h_wd negPart hneg_meas hneg_nn h, ← sub_eq_zero,
      ← integral_sub hmul_pos hmul_neg]
    have hsub_eq : (fun x : K ↦ h x * posPart x - h x * negPart x) =
        fun x : K ↦ h.toContinuousMap x * φ x := funext fun x ↦ by
      change h x * max (φ x) 0 - h x * max (-(φ x)) 0 = h x * φ x
      rcases le_total 0 (φ x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    rw [hsub_eq]
    exact hint h.toContinuousMap
  have hle_zero : ∀ᵐ x ∂μ, posPart x ≤ 0 :=
    ae_nonpos_of_withDensity_eq μ hpos_meas hneg_meas hpos_nn hneg_nn hμ_eq fun x hx ↦ by
      have hφ_pos : 0 < φ x := by simpa [posPart] using hx
      exact max_eq_right (neg_nonpos.mpr hφ_pos.le)
  have hge_zero : ∀ᵐ x ∂μ, negPart x ≤ 0 :=
    ae_nonpos_of_withDensity_eq μ hneg_meas hpos_meas hneg_nn hpos_nn hμ_eq.symm fun x hx ↦ by
      have hφ_neg : 0 < -(φ x) := by simpa [negPart] using hx
      exact max_eq_right (neg_nonneg.mp hφ_neg.le)
  filter_upwards [hle_zero, hge_zero] with x hx1 hx2
  exact le_antisymm ((le_max_left (φ x) 0).trans hx1)
    (neg_nonpos.mp ((le_max_left (-(φ x)) 0).trans hx2))

/-- **Cartier–Fell–Meyer / Davidson–Kennedy Dilation Kernel Disintegration Theorem**:
Let `K` be a compact, convex, second-countable subset of a Hausdorff locally convex real
topological vector space `E`, and let `μ, ν : Measure K` be Borel probability measures such that
`∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν` for every continuous convex function `F : K → ℝ`.
Then there exists a Markov kernel `κ : Kernel K K` (`IsMarkovKernel κ`) such that:
1. `κ ∘ₘ μ = ν`, and
2. `∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val`. -/
theorem exists_markovKernel_barycenter_of_convexOrder
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ∀ F : K → ℝ, Continuous F →
      (∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) →
      ∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν) :
    ∃ κ : Kernel K K,
      IsMarkovKernel κ ∧
      κ ∘ₘ μ = ν ∧
      ∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := nonempty_of_isProbabilityMeasure μ
  have : TopologicalSpace.MetrizableSpace K :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable K
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have : PolishSpace K := inferInstance
  have : StandardBorelSpace K := inferInstance
  obtain ⟨u, hu_bound, hu_sep⟩ := Convex.exists_separating_strongDual_seq hK_comp
  have hγ_exists : ∀ N : ℕ, ∃ γ : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)),
      IsMartingaleCouplingMeasure γ
        (μ.map fun x : K ↦ dualProjCLM u N x.val)
        (ν.map fun y : K ↦ dualProjCLM u N y.val) := fun N ↦
    exists_isMartingaleCouplingMeasure_of_convexOrder
      (convexOrder_map_dualProj hK_comp hK_conv μ ν hcx u N)
  choose γ hγ using hγ_exists
  let πN : ∀ N : ℕ, K → EuclideanSpace ℝ (Fin N) := fun N x ↦ dualProjCLM u N x.val
  let κN : ℕ → Kernel K K := fun N ↦ liftedMarkovKernel μ ν u N (γ N) (hγ N)
  have hκN_prop : ∀ N : ℕ, IsMarkovKernel (κN N) ∧ TauCeti.IsCoupling (μ ⊗ₘ κN N) μ ν :=
    fun N ↦ isMarkovKernel_and_coupling_liftedMarkovKernel μ ν u N (hγ N)
  let π_meas : ℕ → Measure (K × K) := fun N ↦ μ ⊗ₘ κN N
  let π_prob : ℕ → ProbabilityMeasure (K × K) := fun N ↦
    ⟨π_meas N, (hκN_prop N).2.isProbabilityMeasure⟩
  let C : Set (ProbabilityMeasure (K × K)) :=
    { π : ProbabilityMeasure (K × K) | TauCeti.IsCoupling π.toMeasure μ ν }
  have hC_comp : IsCompact C :=
    TauCeti.isCompact_setOfPred_isCoupling_of_compactSpace ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩
  have hmem : ∀ᶠ N in (atTop : Filter ℕ), π_prob N ∈ C :=
    Eventually.of_forall fun N ↦ (hκN_prop N).2
  obtain ⟨πLim, hπLimC, hπLim_clust⟩ := hC_comp.exists_mapClusterPt_of_frequently hmem.frequently
  obtain ⟨U, hUle, hUtend⟩ := mapClusterPt_iff_ultrafilter.mp hπLim_clust
  have hπLim_proj : ∀ (j M : ℕ) (ψ : EuclideanSpace ℝ (Fin M) →ᵇ ℝ),
      ∫ p : K × K, ψ (πN M p.1) * (u j p.2.val - u j p.1.val) ∂πLim.toMeasure = 0 := by
    intro j M ψ
    let G_cont : C(K × K, ℝ) :=
      { toFun := fun p ↦ ψ (πN M p.1) * (u j p.2.val - u j p.1.val)
        continuous_toFun :=
          (ψ.continuous.comp (((dualProjCLM u M).continuous.comp continuous_subtypeVal).comp
            continuous_fst)).mul
            (((u j).continuous.comp (continuous_subtypeVal.comp continuous_snd)).sub
              ((u j).continuous.comp (continuous_subtypeVal.comp continuous_fst))) }
    let G : (K × K) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact G_cont
    have htend_G : Tendsto (fun N : ℕ ↦ ∫ p : K × K, G p ∂(π_prob N).toMeasure) U
        (𝓝 (∫ p : K × K, G p ∂πLim.toMeasure)) :=
      (ProbabilityMeasure.continuous_integral G).continuousAt.tendsto.comp hUtend
    have hev_zero : ∀ᶠ N in U, ∫ p : K × K, G p ∂(π_prob N).toMeasure = 0 := by
      refine hUle (eventually_atTop.mpr ⟨j + 1, fun N hN ↦ ?_⟩)
      have : IsMarkovKernel (κN N) := (hκN_prop N).1
      have : IsProbabilityMeasure (π_meas N) := (hκN_prop N).2.isProbabilityMeasure
      have hG_int : Integrable G (π_meas N) := G.integrable (π_meas N)
      change ∫ p : K × K, G p ∂(μ ⊗ₘ κN N) = 0
      rw [Measure.integral_compProd hG_int]
      have hae_j : ∀ᵐ x ∂μ, ∫ y : K, u j y.val ∂(κN N x) = u j x.val :=
        ae_integral_lifted_kernel_eq hK_comp μ ν u N (hγ N) (Nat.succ_le_iff.mp hN)
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_j] with x hx
      have hprob_x : IsProbabilityMeasure (κN N x) := IsMarkovKernel.isProbabilityMeasure x
      have huj_int : Integrable (fun y : K ↦ u j y.val) (κN N x) :=
        integrable_of_continuous_compactSpace (κN N x)
          ((u j).continuous.comp continuous_subtypeVal)
      have hG_eq : ∀ p : K × K, G p = ψ (πN M p.1) * (u j p.2.val - u j p.1.val) := fun _ ↦ rfl
      simp_rw [hG_eq]
      rw [integral_const_mul, integral_sub huj_int (integrable_const (u j x.val)), hx,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
      rfl
    exact tendsto_nhds_unique htend_G
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hπLim_cont : ∀ (j : ℕ) (f : C(K, ℝ)),
      ∫ p : K × K, f p.1 * (u j p.2.val - u j p.1.val) ∂πLim.toMeasure = 0 := by
    intro j f
    let H_cont : C(K × K, ℝ) :=
      { toFun := fun p ↦ f p.1 * (u j p.2.val - u j p.1.val)
        continuous_toFun := (f.continuous.comp continuous_fst).mul
          (((u j).continuous.comp (continuous_subtypeVal.comp continuous_snd)).sub
            ((u j).continuous.comp (continuous_subtypeVal.comp continuous_fst))) }
    have : IsProbabilityMeasure πLim.toMeasure := πLim.prop
    have hH_int : Integrable H_cont πLim.toMeasure :=
      integrable_of_continuous_compactSpace πLim.toMeasure H_cont.continuous
    rw [← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    have hsep := separatesPoints_projSubalgebra K u hu_bound hu_sep
    obtain ⟨⟨g, M, ψ, rfl⟩, hgf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (projSubalgebra K u) hsep f (ε / 3) (by positivity)
    let G_cont : C(K × K, ℝ) :=
      { toFun := fun p ↦ projBCF K u M ψ p.1 * (u j p.2.val - u j p.1.val)
        continuous_toFun := ((projBCF K u M ψ).continuous.comp continuous_fst).mul
          (((u j).continuous.comp (continuous_subtypeVal.comp continuous_snd)).sub
            ((u j).continuous.comp (continuous_subtypeVal.comp continuous_fst))) }
    have hG_int : Integrable G_cont πLim.toMeasure :=
      integrable_of_continuous_compactSpace πLim.toMeasure G_cont.continuous
    have hG_zero : ∫ p : K × K, G_cont p ∂πLim.toMeasure = 0 := hπLim_proj j M ψ
    change |∫ p : K × K, H_cont p ∂πLim.toMeasure| ≤ 0 + ε
    rw [← sub_zero (∫ p : K × K, H_cont p ∂πLim.toMeasure), ← hG_zero,
      ← integral_sub hH_int hG_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ p : K × K, |H_cont p - G_cont p| ≤ (ε / 3) * 2 := fun p ↦ by
      have hdiff : H_cont p - G_cont p =
          (f p.1 - projBCF K u M ψ p.1) * (u j p.2.val - u j p.1.val) := by
        dsimp only [H_cont, G_cont, ContinuousMap.coe_mk]
        ring
      have h1 : |f p.1 - projBCF K u M ψ p.1| ≤ ε / 3 := by
        rw [abs_sub_comm]
        exact (ContinuousMap.norm_coe_le_norm (projBCF K u M ψ - f) p.1).trans hgf.le
      have h2 : |u j p.2.val - u j p.1.val| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [hu_bound j p.1.val p.1.property, hu_bound j p.2.val p.2.property])
      rw [hdiff, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hmono : ∫ p : K × K, |H_cont p - G_cont p| ∂πLim.toMeasure ≤
        ∫ _ : K × K, (ε / 3) * 2 ∂πLim.toMeasure :=
      integral_mono (hH_int.sub hG_int).abs (integrable_const _) hpt
    have hconst : ∫ _ : K × K, (ε / 3) * 2 ∂πLim.toMeasure = (ε / 3) * 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  let κ₀ : Kernel K K := πLim.toMeasure.condKernel
  have : IsProbabilityMeasure πLim.toMeasure := πLim.prop
  have hκ₀_markov : IsMarkovKernel κ₀ := inferInstance
  have hκ₀_comp : κ₀ ∘ₘ μ = ν := hπLimC.condKernel_comp
  have hae_κ₀ : ∀ᵐ x ∂μ, ∀ j : ℕ, ∫ y : K, u j y.val ∂(κ₀ x) = u j x.val := by
    rw [ae_all_iff]
    intro j
    let φ : K → ℝ := fun x ↦ (∫ y : K, u j y.val ∂(κ₀ x)) - u j x.val
    have huj_cont : Continuous (fun y : K ↦ u j y.val) :=
      (u j).continuous.comp continuous_subtypeVal
    have hφ_meas : Measurable φ :=
      (huj_cont.stronglyMeasurable.integral_kernel.measurable).sub huj_cont.measurable
    have hφ_int : Integrable φ μ := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) hφ_meas.aestronglyMeasurable
        (ae_of_all μ fun x ↦ ?_)
      have hprob_x : IsProbabilityMeasure (κ₀ x) := IsMarkovKernel.isProbabilityMeasure x
      have hint_x : Integrable (fun y : K ↦ u j y.val) (κ₀ x) :=
        integrable_of_continuous_compactSpace (κ₀ x) huj_cont
      have hbd1 : |∫ y : K, u j y.val ∂(κ₀ x)| ≤ 1 := by
        refine abs_integral_le_integral_abs.trans ?_
        have hle : ∫ y : K, |u j y.val| ∂(κ₀ x) ≤ ∫ _ : K, (1 : ℝ) ∂(κ₀ x) :=
          integral_mono hint_x.abs (integrable_const 1) fun y ↦ hu_bound j y.val y.property
        simpa [integral_const, probReal_univ] using hle
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hu_bound j x.val x.property])
    have hφ_zero : φ =ᵐ[μ] 0 := by
      refine ae_zero_of_forall_continuousMap_integral_mul_eq_zero μ hφ_meas hφ_int fun f ↦ ?_
      let H : (K × K) → ℝ := fun p ↦ f p.1 * (u j p.2.val - u j p.1.val)
      have hH_cont : Continuous H := (f.continuous.comp continuous_fst).mul
        ((huj_cont.comp continuous_snd).sub (huj_cont.comp continuous_fst))
      have hH_int : Integrable H (μ ⊗ₘ κ₀) := by
        rw [hπLimC.compProd_condKernel]
        exact integrable_of_continuous_compactSpace πLim.toMeasure hH_cont
      have h0 := hπLim_cont j f
      rw [← hπLimC.compProd_condKernel, Measure.integral_compProd hH_int] at h0
      rw [← h0]
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      have hprob_x : IsProbabilityMeasure (κ₀ x) := IsMarkovKernel.isProbabilityMeasure x
      have hint_x : Integrable (fun y : K ↦ u j y.val) (κ₀ x) :=
        integrable_of_continuous_compactSpace (κ₀ x) huj_cont
      dsimp only [H, φ]
      rw [integral_const_mul, integral_sub hint_x (integrable_const (u j x.val)),
        integral_const, probReal_univ, one_smul]
    filter_upwards [hφ_zero] with x hx
    exact sub_eq_zero.mp hx
  let G : Set K := { x : K | ∀ j : ℕ, ∫ y : K, u j y.val ∂(κ₀ x) = u j x.val }
  have hG_meas : MeasurableSet G := by
    have heq : G = ⋂ j : ℕ, { x : K | ∫ y : K, u j y.val ∂(κ₀ x) = u j x.val } := by
      ext x; simp [G]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have huj_cont : Continuous (fun y : K ↦ u j y.val) :=
      (u j).continuous.comp continuous_subtypeVal
    exact measurableSet_eq_fun huj_cont.stronglyMeasurable.integral_kernel.measurable
      huj_cont.measurable
  let κ : Kernel K K := Kernel.piecewise hG_meas κ₀ Kernel.id
  refine ⟨κ, inferInstance, ?_, fun x l ↦ ?_⟩
  · have hcongr : κ =ᵐ[μ] κ₀ := by
      filter_upwards [hae_κ₀] with x hx
      rw [Kernel.piecewise_apply]
      split_ifs with hx'
      · rfl
      · exact False.elim (hx' hx)
    rw [Measure.comp_congr hcongr, hκ₀_comp]
  · rw [Kernel.piecewise_apply]
    split_ifs with hx
    · have hprob_x : IsProbabilityMeasure (κ₀ x) := IsMarkovKernel.isProbabilityMeasure x
      obtain ⟨b, hb⟩ := exists_mem_convex_integral_strongDual_eq hK_comp hK_conv (κ₀ x)
      have hbx : b = x := by
        by_contra hne
        obtain ⟨j, hj⟩ := hu_sep b.val b.property x.val x.property (Subtype.coe_ne_coe.mpr hne)
        exact hj ((hb (u j)).symm.trans (hx j))
      rw [hb l, hbx]
    · rw [Kernel.id_apply, integral_dirac]

/-- Disintegration formula for continuous functions under `κ ∘ₘ μ = ν` on a compact Borel
space. -/
theorem integral_comp_continuous_of_markovKernel {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ ν : Measure K} [IsFiniteMeasure μ]
    (κ : Kernel K K) [IsMarkovKernel κ] (hκ : κ ∘ₘ μ = ν)
    {f : K → ℝ} (hf : Continuous f) :
    ∫ y : K, f y ∂ν = ∫ x : K, (∫ y : K, f y ∂(κ x)) ∂μ := by
  have hf_int : Integrable f (κ ∘ₘ μ) := integrable_of_continuous_compactSpace (κ ∘ₘ μ) hf
  have hf_comp : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  rw [← hκ, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_comp, Kernel.const_apply]

/-- **Cartier–Fell–Meyer / Davidson–Kennedy Dilation Kernel Disintegration Theorem (affine form)**:
produces a Markov kernel `κ : Kernel K K` with `κ ∘ₘ μ = ν` that preserves the barycenter of
every `l : StrongDual ℝ E` as well as every continuous affine function `f : K → ℝ`. -/
theorem exists_markovKernel_affine_barycenter_of_convexOrder
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ∀ F : K → ℝ, Continuous F →
      (∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) →
      ∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν) :
    ∃ κ : Kernel K K,
      IsMarkovKernel κ ∧
      κ ∘ₘ μ = ν ∧
      (∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val) ∧
      (∀ x : K, ∀ f : K → ℝ, Continuous f →
        (∀ ⦃y₁ y₂ : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          f ⟨a • y₁.val + b • y₂.val, hK_conv y₁.property y₂.property ha hb hab⟩ =
            a * f y₁ + b * f y₂) →
        ∫ y : K, f y ∂(κ x) = f x) := by
  obtain ⟨κ, hκ_markov, hκ_comp, hκ_bary⟩ :=
    exists_markovKernel_barycenter_of_convexOrder hK_comp hK_conv μ ν hcx
  refine ⟨κ, hκ_markov, hκ_comp, hκ_bary, fun x f hf_cont hf_aff ↦ ?_⟩
  have hprob_x : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  exact integral_eq_of_continuous_affine hK_comp hK_conv (κ x) (hκ_bary x) hf_cont hf_aff

/-- Cartier–Fell–Meyer dilation kernel disintegration stated for ambient `ConvexOn ℝ K F`
functions `F : E → ℝ`. -/
theorem exists_markovKernel_barycenter_of_convexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcx : ∀ F : E → ℝ, ContinuousOn F K → ConvexOn ℝ K F →
      ∫ x : K, F x.val ∂μ ≤ ∫ x : K, F x.val ∂ν) :
    ∃ κ : Kernel K K,
      IsMarkovKernel κ ∧
      κ ∘ₘ μ = ν ∧
      ∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val := by
  classical
  refine exists_markovKernel_barycenter_of_convexOrder hK_comp hK_conv μ ν
    fun F hF_cont hF_conv ↦ ?_
  let F_amb : E → ℝ := fun x ↦ if hx : x ∈ K then F ⟨x, hx⟩ else 0
  have hF_eq : ∀ x : K, F_amb x.val = F x := fun x ↦ dite_eq_left x.property
  have hF_cont_amb : ContinuousOn F_amb K :=
    continuousOn_iff_continuous_domRestrict.mpr (hF_cont.congr fun x ↦ (hF_eq x).symm)
  have hF_conv_amb : ConvexOn ℝ K F_amb := by
    refine ⟨hK_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [hF_eq ⟨x, hx⟩, hF_eq ⟨y, hy⟩, hF_eq ⟨a • x + b • y, hK_conv hx hy ha hb hab⟩]
    simpa only [smul_eq_mul] using @hF_conv ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab
  simpa only [hF_eq] using hcx F_amb hF_cont_amb hF_conv_amb

/-- **Converse of Cartier–Fell–Meyer**: if `κ : Kernel K K` is a Markov kernel with `κ ∘ₘ μ = ν`
and pointwise barycenter `∫ y : K, l y.val ∂(κ x) = l x.val` for all `x : K` and
`l : StrongDual ℝ E`,
then `∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν` for every continuous convex `F : K → ℝ`. -/
theorem convexOrder_of_markovKernel_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [MeasurableSpace K] [BorelSpace K]
    {μ ν : Measure K} [IsProbabilityMeasure μ]
    (κ : Kernel K K) [IsMarkovKernel κ]
    (hκ_comp : κ ∘ₘ μ = ν)
    (hκ_bary : ∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val)
    {F : K → ℝ} (hF_cont : Continuous F)
    (hF_conv : ∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) :
    ∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hFμ : Integrable F μ := integrable_of_continuous_compactSpace μ hF_cont
  have hF_outer : Integrable (fun x : K ↦ ∫ y : K, F y ∂(κ x)) μ := by
    have hF_comp : Integrable F ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact integrable_of_continuous_compactSpace (κ ∘ₘ μ) hF_cont
    simpa [Kernel.const_apply] using hF_comp.integral_comp
  rw [integral_comp_continuous_of_markovKernel κ hκ_comp hF_cont]
  refine integral_mono hFμ hF_outer fun x ↦ ?_
  have hprob_x : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
  exact integral_le_of_continuous_convexOn hK_comp hK_conv (κ x) (hκ_bary x) hF_cont hF_conv

/-- Equivalence between continuous convex order and existence of a barycentric Markov dilation
kernel on a compact convex second-countable subset `K` of a Hausdorff locally convex real
topological vector space `E`. -/
theorem convexOrder_iff_exists_markovKernel_barycenter
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ F : K → ℝ, Continuous F →
      (∀ ⦃x y : K⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, hK_conv x.property y.property ha hb hab⟩ ≤ a * F x + b * F y) →
      ∫ x : K, F x ∂μ ≤ ∫ x : K, F x ∂ν) ↔
    ∃ κ : Kernel K K,
      IsMarkovKernel κ ∧
      κ ∘ₘ μ = ν ∧
      ∀ x : K, ∀ l : StrongDual ℝ E, ∫ y : K, l y.val ∂(κ x) = l x.val :=
  ⟨exists_markovKernel_barycenter_of_convexOrder hK_comp hK_conv μ ν,
   fun ⟨κ, _, hκ_comp, hκ_bary⟩ _ hF_cont hF_conv ↦
     convexOrder_of_markovKernel_barycenter hK_comp hK_conv κ hκ_comp hκ_bary hF_cont hF_conv⟩

end CartierFellMeyer

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active non-vacuity witness on `K = Set.Icc (0 : ℝ) 1`: `Measure.dirac (1 / 2)` and
`(1 / 2) • Measure.dirac 0 + (1 / 2) • Measure.dirac 1` are distinct Borel probability measures
on `K` ordered by continuous convex functions and linked by a non-identity barycentric Markov
dilation kernel `κ : Kernel K K`. -/
theorem exists_ne_markovKernel_barycenter_unitInterval :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac ⟨1 / 2, by norm_num⟩
    let ν : Measure (Set.Icc (0 : ℝ) 1) :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨0, by norm_num⟩ +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨1, by norm_num⟩
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      ∃ κ : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1),
        IsMarkovKernel κ ∧ κ ≠ Kernel.id ∧ κ ∘ₘ μ = ν ∧
        ∀ x : Set.Icc (0 : ℝ) 1, ∀ l : StrongDual ℝ ℝ,
          ∫ y : Set.Icc (0 : ℝ) 1, l y.val ∂(κ x) = l x.val := by
  dsimp only
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let a₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b₀ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac x₀
  let ν : Measure (Set.Icc (0 : ℝ) 1) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac a₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b₀
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hne : μ ≠ ν := by
    intro heq
    have hval :=
      congrArg (fun m : Measure (Set.Icc (0 : ℝ) 1) ↦ m ({x₀} : Set (Set.Icc (0 : ℝ) 1))) heq
    have hxa : x₀ ≠ a₀ := fun h ↦ by have := congrArg Subtype.val h; norm_num [x₀, a₀] at this
    have hxb : x₀ ≠ b₀ := fun h ↦ by have := congrArg Subtype.val h; norm_num [x₀, b₀] at this
    simp [μ, ν, Measure.dirac_apply' _ (measurableSet_singleton _), hxa, hxb] at hval
  have hcx : ∀ F : Set.Icc (0 : ℝ) 1 → ℝ, Continuous F →
      (∀ ⦃x y : Set.Icc (0 : ℝ) 1⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, (convex_Icc (0 : ℝ) 1) x.property y.property ha hb hab⟩ ≤
          a * F x + b * F y) →
      ∫ x : Set.Icc (0 : ℝ) 1, F x ∂μ ≤ ∫ x : Set.Icc (0 : ℝ) 1, F x ∂ν := by
    intro F _ hF_conv
    have ha_int : Integrable F ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a₀) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hb_int : Integrable F ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b₀) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_dirac, integral_add_measure ha_int hb_int, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf_toReal : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_toReal]
    have hmid : (⟨(1 / 2 : ℝ) • a₀.val + (1 / 2 : ℝ) • b₀.val,
        (convex_Icc (0 : ℝ) 1) a₀.property b₀.property (by norm_num) (by norm_num) (by norm_num)⟩ :
        Set.Icc (0 : ℝ) 1) = x₀ := Subtype.ext (by norm_num [a₀, b₀, x₀])
    have hle := hF_conv (x := a₀) (y := b₀) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [hmid] at hle
    exact hle
  obtain ⟨κ, hκ_markov, hκ_comp, hκ_bary⟩ :=
    exists_markovKernel_barycenter_of_convexOrder isCompact_Icc (convex_Icc (0 : ℝ) 1) μ ν hcx
  have hκ_ne : κ ≠ Kernel.id := by
    intro hid
    rw [hid, Measure.id_comp] at hκ_comp
    exact hne hκ_comp
  exact ⟨inferInstance, hν_prob, hne, κ, hκ_markov, hκ_ne, hκ_comp, hκ_bary⟩

/-- Sharpness / negative witness on `K = Set.Icc (0 : ℝ) 1`: `Measure.dirac 0` and
`Measure.dirac 1` have distinct barycenters, fail the continuous convex order on `K`, and admit no
barycentric Markov kernel `κ : Kernel K K` satisfying `κ ∘ₘ Measure.dirac 0 = Measure.dirac 1`. -/
theorem not_exists_markovKernel_barycenter_dirac_zero_one :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac ⟨0, by norm_num⟩
    let ν : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac ⟨1, by norm_num⟩
    ¬ (∀ F : Set.Icc (0 : ℝ) 1 → ℝ, Continuous F →
        (∀ ⦃x y : Set.Icc (0 : ℝ) 1⦄ ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          F ⟨a • x.val + b • y.val, (convex_Icc (0 : ℝ) 1) x.property y.property ha hb hab⟩ ≤
            a * F x + b * F y) →
        ∫ x : Set.Icc (0 : ℝ) 1, F x ∂μ ≤ ∫ x : Set.Icc (0 : ℝ) 1, F x ∂ν) ∧
      ¬ ∃ κ : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1),
        IsMarkovKernel κ ∧ κ ∘ₘ μ = ν ∧
        ∀ x : Set.Icc (0 : ℝ) 1, ∀ l : StrongDual ℝ ℝ,
          ∫ y : Set.Icc (0 : ℝ) 1, l y.val ∂(κ x) = l x.val := by
  dsimp only
  let a₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b₀ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac a₀
  let ν : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac b₀
  refine ⟨?_, ?_⟩
  · intro hcx
    let F : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ -x.val
    have hF_conv : ∀ ⦃x y : Set.Icc (0 : ℝ) 1⦄ ⦃a b : ℝ⦄
        (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        F ⟨a • x.val + b • y.val, (convex_Icc (0 : ℝ) 1) x.property y.property ha hb hab⟩ ≤
          a * F x + b * F y := by
      intro x y a b _ _ _
      change -(a * x.val + b * y.val) ≤ a * (-x.val) + b * (-y.val)
      linarith
    have hle := hcx F continuous_subtypeVal.neg hF_conv
    have hle' : (0 : ℝ) ≤ -1 := by simpa [μ, ν, F, a₀, b₀] using hle
    linarith
  · rintro ⟨κ, _, hκ_comp, hκ_bary⟩
    let l : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    have h1 : ∫ y : Set.Icc (0 : ℝ) 1, l y.val ∂ν = (1 : ℝ) := by simp [ν, l, b₀]
    have hcomp := integral_comp_continuous_of_markovKernel κ hκ_comp
      (f := fun y : Set.Icc (0 : ℝ) 1 ↦ l y.val) (l.continuous.comp continuous_subtypeVal)
    have h2 : ∫ y : Set.Icc (0 : ℝ) 1, l y.val ∂ν = (0 : ℝ) := by
      rw [hcomp]
      simp_rw [hκ_bary]
      simp [l]
    linarith

end Witnesses

end ProbabilityTheory
