/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryC1Holder
public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenRepresentation
import PaperLib.Analysis.Holder.BoundaryTrace
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.ClosureC1Holder
import PaperLib.Analysis.Holder.DomainOperations
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointCompactness
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DomainComponentDecomposition
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DoubleLayerSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenIdentity
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerSchauder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Topology.ConnectedComponents

/-!
# Perturbed Double-Layer Solvability of Interior and Exterior Dirichlet Problems

This module constructs finite-rank compact perturbations of the boundary double-layer operators
`±(1/2) I + W_{∂Ω}` on `C^{1,α}(∂Ω)` for arbitrary bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`,
`0 < α < 1`), without assuming connectedness of `Ω` or `(closure Ω)ᶜ`, proving global interior
and exterior `C^{1,α}` Dirichlet solvability (`exists_interior_dirichlet_harmonic`,
`exists_exterior_dirichlet_harmonic`) together with supporting solid-angle, component-frontier,
and Neumann rigidity lemmas under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `harmonicClosureC1Holder_eq_const_of_normalDeriv_eq_zero`:

  constancy of `C^{1,α}_{harm}(\overline{Ω})` functions with zero normal derivative on connected
  bounded `C^{1,α}` domains.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_interior_dirichlet_harmonic`: existence of
  `u₊ ∈ C^{1,α}_{harm}(\overline{Ω})` with prescribed `C^{1,α}(∂Ω)` trace on any bounded `C^{1,α}`
  domain.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_exterior_dirichlet_harmonic`:
  existence of an exterior
  harmonic function `u₋` harmonic at infinity and shell extension `u₋^{sh}` with prescribed
  `C^{1,α}(∂Ω)` trace on any bounded `C^{1,α}` domain.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino, *Singularly Perturbed Boundary Value
  Problems: A Functional Analytic Approach*, Springer, Cham, 2021, Chapters 4–6.
* G. C. Verchota, *Layer potentials and regularity for the Dirichlet problem for Laplace's equation
  in Lipschitz domains*, J. Funct. Anal. 59 (1984), 572–611.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped NNReal Pointwise RealInnerProductSpace

section Helpers

private lemma harmonicClosureC1Holder_sum_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ≥0} {U : Set E} {ι : Type*}
    (s : Finset ι) (f : ι → HolderPotential.HarmonicClosureC1Holder α U) (z : closure U) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma boundaryC1Holder_sum_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    (f : ι → HolderPotential.BoundaryC1Holder α Ω) (z : frontier Ω) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma toClosureC1Holder_constCLM {n : ℕ} {α : ℝ≥0}
    {W : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ) :
    (HolderPotential.HarmonicClosureC1Holder.constCLM (α := α) (U := W) c).toClosureC1Holder =
      HolderPotential.ClosureC1Holder.constCLM c := by
  apply HolderPotential.ClosureC1Holder.ext; intro w
  rw [HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply,
    HolderPotential.HarmonicClosureC1Holder.constCLM_apply,
    HolderPotential.ClosureC1Holder.constCLM_apply]

/-- Normal derivative of a constant harmonic function on `closure W` vanishes identically on
`frontier W`. -/
lemma normalDerivCLM_constCLM_eq_zero {n : ℕ} {α : ℝ≥0}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W) (c : ℝ) :
    HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW
      (HolderPotential.HarmonicClosureC1Holder.constCLM c) = 0 := by
  apply TauCeti.HolderSpace.ext; intro z
  rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
    HolderPotential.HarmonicClosureC1Holder.gradHolder_eq, toClosureC1Holder_constCLM,
    HolderPotential.ClosureC1Holder.gradHolder_constCLM, TauCeti.HolderSpace.zero_apply,
    zero_apply, TauCeti.HolderSpace.zero_apply]

private lemma restrictCLM_gradHolder {n : ℕ} {α : ℝ≥0}
    {V U : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : HolderPotential.HarmonicClosureC1Holder α U) (z : closure V) :
    (HolderPotential.HarmonicClosureC1Holder.restrictCLM hV hVU u).gradHolder z =
      u.gradHolder ⟨z.val, closure_mono hVU z.property⟩ := by
  let w := HolderPotential.HarmonicClosureC1Holder.restrictCLM hV hVU u
  have hint : ∀ y (hy : y ∈ V), w.gradHolder ⟨y, subset_closure hy⟩ =
      u.gradHolder ⟨y, closure_mono hVU (subset_closure hy)⟩ := fun y hy ↦ by
    have hev : (fun x ↦ w.toClosureC1Holder.extZero x) =ᶠ[𝓝 y]
        fun x ↦ u.toClosureC1Holder.extZero x :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hy) fun x hx ↦ by
        rw [HolderPotential.ClosureC1Holder.extZero_of_mem _ (subset_closure hx),
          HolderPotential.ClosureC1Holder.extZero_of_mem _ (subset_closure (hVU hx)),
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply,
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply,
          HolderPotential.HarmonicClosureC1Holder.restrictCLM_apply]
    have hdw0 := (w.toClosureC1Holder.hasFDerivAt_extZero
      (hV.interior_eq.symm ▸ hy)).congr_of_eventuallyEq hev.symm
    have hdu0 := u.toClosureC1Holder.hasFDerivAt_extZero
      ((interior_mono hVU) (hV.interior_eq.symm ▸ hy))
    rw [← HolderPotential.HarmonicClosureC1Holder.gradHolder_eq] at hdw0 hdu0
    exact hdw0.unique hdu0
  by_contra hne
  let φ : closure V → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun q ↦ w.gradHolder q - u.gradHolder ⟨q.val, closure_mono hVU q.property⟩
  have hφ_cont : Continuous φ := w.gradHolder.continuous.sub
    (u.gradHolder.continuous.comp (continuous_inclusion (closure_mono hVU)))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt
    ‖φ z‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  obtain ⟨y, hyV, hyd⟩ := Metric.mem_closure_iff.mp z.property δ hδ
  have hd := hball (x := ⟨y, subset_closure hyV⟩) (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  have hy0 : φ ⟨y, subset_closure hyV⟩ = 0 := sub_eq_zero.mpr (hint y hyV)
  rw [hy0, dist_zero_left] at hd
  exact lt_irrefl _ hd

private lemma eq_const_on_closure_of_eqOn {n : ℕ} {α : ℝ≥0}
    {V S : Set (EuclideanSpace ℝ (Fin n))} (w : HolderPotential.HarmonicClosureC1Holder α V)
    (hSV : S ⊆ V) {c : ℝ} (hw : ∀ y (hy : y ∈ S), w ⟨y, subset_closure (hSV hy)⟩ = c)
    {z : closure V} (hz : z.val ∈ closure S) : w z = c := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    w.toClosureC1Holder.valHolder.continuous.continuousAt
    |w z - c| (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨y, hyS, hyd⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hd :=
    hball (x := ⟨y, subset_closure (hSV hyS)⟩) (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  simp only [HolderPotential.ClosureC1Holder.valHolder_apply,
    HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply] at hd
  rw [hw y hyS, Real.dist_eq, abs_sub_comm] at hd; exact (lt_irrefl _ hd).elim

private lemma isHarmonicAtInfinity_of_eqOn_compl_ball {n : ℕ}
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : HolderPotential.IsHarmonicAtInfinity u) (heq : ∀ x, R < ‖x‖ → f x = u x) :
    HolderPotential.IsHarmonicAtInfinity f := by
  obtain ⟨v, hv_harm, hv_eq⟩ := HolderPotential.isHarmonicAtInfinity_iff.mp hu
  refine HolderPotential.isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm, ?_⟩
  filter_upwards [hv_eq, nhdsWithin_le_nhds (ball_mem_nhds 0 (inv_pos.mpr hR)),
    self_mem_nhdsWithin] with y hyv hyb hy0
  have hy_ne : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy0
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hR_lt : R < ‖(‖y‖ ^ 2)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hyn.ne', mul_one]
    exact (lt_inv_comm₀ hyn hR).mp (by simpa [mem_ball, dist_zero_right] using hyb)
  rw [hyv, InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hy_ne,
    InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq f hy_ne, heq _ hR_lt]

private lemma contDiffOn_laplaceFundamentalSolution_sub {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 2 (fun x ↦ HolderPotential.laplaceFundamentalSolution n (x - p)) ({p}ᶜ) := by
  intro x hx
  have hxp : x - p ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx)
  have h1 : ContDiffAt ℝ 2 (HolderPotential.laplaceFundamentalSolution n) (x - p) :=
    ((HolderPotential.analyticOnNhd_laplaceFundamentalSolution n (x - p) hxp).contDiffAt).of_le
      le_top
  exact (h1.comp x (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

private lemma fderiv_laplaceFundamentalSolution_sub_eq {n : ℕ} (hn : n ≠ 2)
    {p x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ p) :
    fderiv ℝ (fun y ↦ HolderPotential.laplaceFundamentalSolution n (y - p)) x =
      fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x - p) := by
  have hd := (HolderPotential.hasFDerivAt_laplaceFundamentalSolution hn
    (sub_ne_zero.mpr hx)).comp x ((hasFDerivAt_id x).sub_const p)
  rw [show (fun y ↦ HolderPotential.laplaceFundamentalSolution n (y - p)) =
      HolderPotential.laplaceFundamentalSolution n ∘ (fun y ↦ id y - p) from rfl,
    hd.fderiv, (HolderPotential.hasFDerivAt_laplaceFundamentalSolution hn
      (sub_ne_zero.mpr hx)).fderiv]
  ext v; simp

private lemma exists_fundamentalShiftHarmonic {n : ℕ} {α : ℝ≥0} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) {V : Set (EuclideanSpace ℝ (Fin n))} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∉ closure V) :
    ∃ G : HolderPotential.HarmonicClosureC1Holder α V,
      (∀ z : closure V, G z = HolderPotential.laplaceFundamentalSolution n (z.val - p)) ∧
      (∀ z : closure V, G.gradHolder z =
        fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (z.val - p)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ HolderPotential.laplaceFundamentalSolution n (x - p)
  have hV_comp : IsCompact (closure V) := hV_bdd.isCompact_closure
  have hVU : closure V ⊆ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx hxp ↦ hp ((Set.mem_singleton_iff.mp hxp) ▸ hx)
  have hcd2 := contDiffOn_laplaceFundamentalSolution_sub (n := n) p
  have hcd1 : ContDiffOn ℝ 1 g ({p}ᶜ) := hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcd1_fd : ContDiffOn ℝ 1 (fderiv ℝ g) ({p}ᶜ) :=
    hcd2.fderiv_of_isOpen isOpen_compl_singleton (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hα_pos : 0 < α := NNReal.coe_pos.mp hα₀
  have hα_le : α ≤ 1 := NNReal.coe_le_coe.mp hα₁.le
  obtain ⟨_, hCv⟩ := hcd1.exists_holderOnWith_of_isOpen isOpen_compl_singleton hα_le hV_comp hVU
  obtain ⟨_, hCg⟩ := hcd1_fd.exists_holderOnWith_of_isOpen isOpen_compl_singleton hα_le hV_comp hVU
  let valH := TauCeti.HolderSpace.ofHolderOnWith hα_pos hV_comp.isBounded hCv
  let gradH := TauCeti.HolderSpace.ofHolderOnWith hα_pos hV_comp.isBounded hCg
  have hvalH : ∀ z : closure V, valH z = g z.val :=
    TauCeti.HolderSpace.ofHolderOnWith_apply hα_pos hV_comp.isBounded hCv
  have hgradH : ∀ z : closure V, gradH z = fderiv ℝ g z.val :=
    TauCeti.HolderSpace.ofHolderOnWith_apply hα_pos hV_comp.isBounded hCg
  let uC1 : HolderPotential.ClosureC1Holder α V ℝ :=
    HolderPotential.ClosureC1Holder.mkOfHolder g valH gradH hvalH
      (fun x hx ↦ by
        rw [hgradH]
        exact ((hcd1.contDiffAt (isOpen_compl_singleton.mem_nhds
          (hVU (subset_closure (interior_subset hx))))).differentiableAt
          (by norm_num)).hasFDerivAt)
      (fun z hz ↦ by rw [hV_open.interior_eq] at hz; exact absurd z.property hz)
  refine ⟨HolderPotential.HarmonicClosureC1Holder.mkOfHarmonic uC1 ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hV_open.interior_eq]
    intro x hx
    have hev : uC1.extZero =ᶠ[𝓝 x] g :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hx) fun y hy ↦ by
        rw [uC1.extZero_of_mem (subset_closure hy),
          ← HolderPotential.ClosureC1Holder.valHolder_apply,
          HolderPotential.ClosureC1Holder.valHolder_mkOfHolder, hvalH]
    exact (harmonicAt_congr_nhds hev).mpr (HolderPotential.harmonicAt_laplaceFundamentalSolution_sub
      n (Set.mem_compl_singleton_iff.mp (hVU (subset_closure hx))))
  · rw [HolderPotential.HarmonicClosureC1Holder.mkOfHarmonic_apply,
      ← HolderPotential.ClosureC1Holder.valHolder_apply,
      HolderPotential.ClosureC1Holder.valHolder_mkOfHolder, hvalH]
  · rw [HolderPotential.HarmonicClosureC1Holder.gradHolder_mkOfHarmonic,
      HolderPotential.ClosureC1Holder.gradHolder_mkOfHolder, hgradH]
    exact fderiv_laplaceFundamentalSolution_sub_eq (by omega) fun h ↦ hp (h ▸ z.property)

private lemma exists_fundamentalShiftBoundary {n : ℕ} {α : ℝ≥0} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (p : EuclideanSpace ℝ (Fin n)) (hp : p ∉ frontier Ω) :
    ∃ hB : HolderPotential.BoundaryC1Holder α Ω,
      ∀ z : frontier Ω, hB z = HolderPotential.laplaceFundamentalSolution n (z.val - p) := by
  have hΩc1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hn₀ : 0 < n := by omega
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ HolderPotential.laplaceFundamentalSolution n (x - p)
  have hK_comp : IsCompact (frontier Ω) := hΩc1.isCompact_frontier
  have hKU : frontier Ω ⊆ ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx hxp ↦ hp ((Set.mem_singleton_iff.mp hxp) ▸ hx)
  have hcd2 := contDiffOn_laplaceFundamentalSolution_sub (n := n) p
  have hcd1 : ContDiffOn ℝ 1 g ({p}ᶜ) := hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hcd1_fd : ContDiffOn ℝ 1 (fderiv ℝ g) ({p}ᶜ) :=
    hcd2.fderiv_of_isOpen isOpen_compl_singleton (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hα_pos : 0 < α := NNReal.coe_pos.mp hα₀
  have hα_le : α ≤ 1 := NNReal.coe_le_coe.mp hα₁.le
  obtain ⟨_, hCv⟩ := hcd1.exists_holderOnWith_of_isOpen isOpen_compl_singleton hα_le hK_comp hKU
  obtain ⟨_, hCg⟩ := hcd1_fd.exists_holderOnWith_of_isOpen isOpen_compl_singleton hα_le hK_comp hKU
  let valH := TauCeti.HolderSpace.ofHolderOnWith hα_pos hK_comp.isBounded hCv
  let fdH := TauCeti.HolderSpace.ofHolderOnWith hα_pos hK_comp.isBounded hCg
  have hvalH : ∀ z : frontier Ω, valH z = g z.val :=
    TauCeti.HolderSpace.ofHolderOnWith_apply hα_pos hK_comp.isBounded hCv
  have hfdH : ∀ z : frontier Ω, fdH z = fderiv ℝ g z.val :=
    TauCeti.HolderSpace.ofHolderOnWith_apply hα_pos hK_comp.isBounded hCg
  let νH := HolderPotential.c1OutwardNormalHolder hα₁.le hΩ
  let G0 := TauCeti.HolderSpace.compLeftL (X := frontier Ω) (α := α)
    (InnerProductSpace.toDualSymmL : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] _) fdH
  let gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    G0 - ((ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂.flip νH).comp
      ((innerSL ℝ).compHolder₂.flip νH) G0
  have hgradH : ∀ z : frontier Ω, gradH z =
      InnerProductSpace.toDualSymmL (fderiv ℝ g z.val) -
        ⟪InnerProductSpace.toDualSymmL (fderiv ℝ g z.val),
          TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val⟫_ℝ • TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val := by
    intro z
    have hG0 : G0 z = InnerProductSpace.toDualSymmL (fderiv ℝ g z.val) := by
      dsimp [G0]; rw [TauCeti.HolderSpace.compLeftL_apply, hfdH z]
    dsimp [gradH, νH]
    rw [TauCeti.HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
      HolderPotential.c1OutwardNormalHolder_apply hα₁.le hΩ z, innerSL_apply_apply ℝ, hG0]
  refine ⟨HolderPotential.BoundaryC1Holder.mkOfDomain hΩ valH gradH (fun z ↦ ?_) hvalH (fun z ↦ ?_),
    fun z ↦ ?_⟩
  · rw [hgradH z, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      TauCeti.PDE.norm_c1OutwardNormal hΩc1 z.property, one_pow, mul_one, sub_self]
  · have hgrad : innerSL ℝ (gradH z) = fderiv ℝ g z.val -
        ⟪InnerProductSpace.toDualSymmL (fderiv ℝ g z.val),
          TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val⟫_ℝ •
          innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val) := by
      rw [hgradH z, map_sub, map_smul, InnerProductSpace.toDualSymmL_apply,
        InnerProductSpace.innerSL_toDual_symm]
    have h1 : HasFDerivWithinAt g (fderiv ℝ g z.val) (frontier Ω) z.val :=
      ((hcd1.contDiffAt (isOpen_compl_singleton.mem_nhds (hKU z.property))).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    let sc : ℝ := ⟪InnerProductSpace.toDualSymmL (fderiv ℝ g z.val),
      TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val⟫_ℝ
    have h0 : HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
        (sc • innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn₀ Ω z.val)) (frontier Ω) z.val :=
      ((HolderPotential.hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ z.property).const_smul
        sc).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp)
    rw [hgrad]
    exact (h1.sub h0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (sub_zero _).symm)
      (sub_zero _).symm
  · rw [← HolderPotential.BoundaryC1Holder.valHolder_apply,
      HolderPotential.BoundaryC1Holder.valHolder_mkOfDomain, hvalH]

private lemma isHarmonicAtInfinity_laplaceFundamentalSolution_sub {n : ℕ} (hn : 3 ≤ n)
    (q : EuclideanSpace ℝ (Fin n)) :
    HolderPotential.IsHarmonicAtInfinity
      (fun x ↦ HolderPotential.laplaceFundamentalSolution n (x - q)) := by
  have hn₀ : 0 < n := by omega
  have hsn : 0 < HolderPotential.unitSphereArea n := HolderPotential.unitSphereArea_pos (by omega)
  let c₀ : ℝ := ((2 - (n : ℝ)) * HolderPotential.unitSphereArea n)⁻¹
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 - 2 * ⟪y, q⟫_ℝ + ⟪y, y⟫_ℝ * ‖q‖ ^ 2
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c₀ * (φ y) ^ ((2 - (n : ℝ)) / 2)
  have hφ_cd : ContDiff ℝ ⊤ φ := by
    have h1 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, q⟫_ℝ) :=
      ContDiff.inner ℝ contDiff_id contDiff_const
    have h2 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, y⟫_ℝ) :=
      ContDiff.inner ℝ contDiff_id contDiff_id
    exact (contDiff_const.sub (contDiff_const.mul h1)).add (h2.mul contDiff_const)
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hv_cd3 : ContDiffAt ℝ 3 v 0 := by
    have hr := (hφ_cd.contDiffAt (x := (0 : EuclideanSpace ℝ (Fin n)))).rpow_const_of_ne
      (p := (2 - (n : ℝ)) / 2) (by rw [hφ0]; exact one_ne_zero)
    exact (contDiffAt_const.mul hr).of_le le_top
  obtain ⟨r₁, hr₁, hφ_pos⟩ := Metric.continuousAt_iff.mp hφ_cd.continuous.continuousAt
    (1 / 2 : ℝ) (by norm_num)
  let r : ℝ := min r₁ ((‖q‖ + 1)⁻¹)
  have hr : 0 < r := lt_min hr₁ (by positivity)
  let u : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ HolderPotential.laplaceFundamentalSolution n (x - q)
  have hveq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0},
      v y = InnerProductSpace.kelvinTransform u y := by
    intro y hy
    have hy0 : y ≠ 0 := hy.2
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyr₁ : dist y 0 < r₁ := (mem_ball.mp hy.1).trans_le (min_le_left _ _)
    have hφy : 0 < φ y := by
      have hdy := (hφ_pos hyr₁).le
      rw [Real.dist_eq, hφ0] at hdy; linarith [(abs_le.mp hdy).1]
    have hinv_norm : ‖(‖y‖ ^ 2)⁻¹ • y‖ = ‖y‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ hyn.ne', mul_one]
    have hsq : ‖(‖y‖ ^ 2)⁻¹ • y - q‖ ^ 2 = ‖y‖ ^ (-2 : ℝ) * φ y := by
      rw [norm_sub_sq_real, hinv_norm, real_inner_smul_left, inv_pow]
      have hrm2 : ‖y‖ ^ (-2 : ℝ) = (‖y‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hyn.le]; norm_cast
      rw [hrm2]; dsimp [φ]
      have : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hyn.ne'
      rw [real_inner_self_eq_norm_sq]; field_simp
    have hpow_eq : ‖(‖y‖ ^ 2)⁻¹ • y - q‖ ^ (2 - (n : ℝ)) =
        ‖y‖ ^ ((n : ℝ) - 2) * (φ y) ^ ((2 - (n : ℝ)) / 2) := by
      have h12 : ‖(‖y‖ ^ 2)⁻¹ • y - q‖ =
          (‖(‖y‖ ^ 2)⁻¹ • y - q‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        conv_rhs => rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [h12, ← Real.rpow_mul (sq_nonneg _), show (1 : ℝ) / 2 * (2 - (n : ℝ)) =
        (2 - (n : ℝ)) / 2 by ring, hsq, Real.mul_rpow (Real.rpow_nonneg hyn.le _) hφy.le,
        ← Real.rpow_mul hyn.le]
      congr 2; ring
    rw [InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hy0, smul_eq_mul,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by simp]
    dsimp [u, v, c₀]
    rw [HolderPotential.laplaceFundamentalSolution_eq_rpow_div, hpow_eq]
    have hy_cancel : ‖y‖ ^ (2 - (n : ℝ)) * ‖y‖ ^ ((n : ℝ) - 2) = 1 := by
      rw [← Real.rpow_add hyn, show 2 - (n : ℝ) + ((n : ℝ) - 2) = 0 by ring, Real.rpow_zero]
    have h2n : (2 - (n : ℝ)) ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (2 - (n : ℝ)) * HolderPotential.unitSphereArea n ≠ 0 :=
      mul_ne_zero h2n hsn.ne'
    field_simp
    rw [hy_cancel]
  have hv_harm_punc : HarmonicOnNhd v (ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0}) := by
    intro y hy
    have hy_inv_ne : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 y ≠ q := by
      intro heq
      have hnorm_inv : ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 y‖ =
          ‖y‖⁻¹ := by
        simp [EuclideanGeometry.inversion, dist_zero_right, norm_smul, sq, mul_assoc,
          inv_mul_cancel₀ (norm_pos_iff.mpr hy.2).ne']
      have hlt : ‖y‖ < (‖q‖ + 1)⁻¹ := (mem_ball_zero_iff.mp hy.1).trans_le (min_le_right _ _)
      have hgt : ‖q‖ + 1 < ‖y‖⁻¹ := (lt_inv_comm₀ (norm_pos_iff.mpr hy.2) (by positivity)).mp hlt
      rw [← hnorm_inv, heq] at hgt; linarith
    have hev : v =ᶠ[𝓝 y] InnerProductSpace.kelvinTransform u :=
      Filter.eventuallyEq_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy)
        (fun w hw ↦ hveq w hw)
    exact (harmonicAt_congr_nhds hev).mpr (InnerProductSpace.HarmonicAt.kelvinTransform hy.2
      (HolderPotential.harmonicOnNhd_laplaceFundamentalSolution_sub n q _ hy_inv_ne))
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hv_diff_fderiv : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      DifferentiableAt ℝ (fderiv ℝ v) y :=
    ((hv_cd3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).eventually
      (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hv_lap_cont : ContinuousAt (Laplacian.laplacian v) 0 := by
    have hev : Laplacian.laplacian v =ᶠ[𝓝 0]
        fun y ↦ ∑ i, (fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y) (b i) :=
      hv_diff_fderiv.mono fun y hy ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hy
    rw [continuousAt_congr hev]
    have hsum : ∀ s : Finset (Fin _),
        ContinuousAt (fun y ↦ ∑ i ∈ s, (fderiv ℝ (fun z ↦ fderiv ℝ v z (b i)) y) (b i)) 0 := by
      intro s; induction s using Finset.induction with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hcd2 : ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ v z (b a)) 0 :=
            (hv_cd3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
              contDiffAt_const
          exact ((hcd2.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).add ih
    exact hsum Finset.univ
  have hv_lap0 : Laplacian.laplacian v 0 = 0 := by
    let seq : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ (min (r / 2) 1 / ((k : ℝ) + 1)) • EuclideanSpace.single (⟨0, hn₀⟩ : Fin n) 1
    have hseq_lim : Tendsto seq atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ min (r / 2) 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using h0.smul_const (EuclideanSpace.single (⟨0, hn₀⟩ : Fin n) (1 : ℝ))
    have hseq_mem : ∀ k : ℕ, seq k ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0} := fun k ↦ by
      have hpos : 0 < min (r / 2) 1 / ((k : ℝ) + 1) := by positivity
      have hnorm : ‖seq k‖ = min (r / 2) 1 / ((k : ℝ) + 1) := by
        simp [seq, norm_smul, Real.norm_of_nonneg hpos.le]
      refine ⟨mem_ball_zero_iff.mpr ?_, fun h ↦ by rw [h, norm_zero] at hnorm; linarith⟩
      rw [hnorm]
      have hle : min (r / 2) 1 / ((k : ℝ) + 1) ≤ min (r / 2) 1 :=
        div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
      linarith [min_le_left (r / 2) 1]
    have h0_seq : Tendsto (fun k ↦ Laplacian.laplacian v (seq k)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ ((hv_harm_punc _ (hseq_mem k)).2.eq_of_nhds).symm
    exact tendsto_nhds_unique (hv_lap_cont.tendsto.comp hseq_lim) h0_seq
  refine HolderPotential.isHarmonicAtInfinity_iff.mpr
    ⟨v, ⟨hv_cd3.of_le (by norm_num), ?_⟩, ?_⟩
  · filter_upwards [ball_mem_nhds 0 hr] with y hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hv_lap0
    · exact (hv_harm_punc y ⟨hy, hy0⟩).2.eq_of_nhds
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with y hy hy0
    exact hveq y ⟨hy, Set.mem_compl_singleton_iff.mp hy0⟩

end Helpers

section SolidAngleAndComponents

/-- The surface integral of the outward normal derivative of any harmonic `C^{1,α}(\overline{W})`
function vanishes on `frontier W`. -/
lemma integral_normalDeriv_eq_zero_of_harmonic {n : ℕ} {α : ℝ≥0}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W)
    (u : HolderPotential.HarmonicClosureC1Holder α W) :
    ∫ y, HolderPotential.extFrontierFun W
        (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW u w) y
      ∂(TauCeti.PDE.euclideanSurfaceMeasure W) = 0 := by
  let c1 : HolderPotential.HarmonicClosureC1Holder α W :=
    HolderPotential.HarmonicClosureC1Holder.constCLM 1
  have hg := greenFirstIdentity_interior hW u c1
  rw [setIntegral_congr_fun hW.isOpen.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      classical
      rw [dite_eq_left hx, HolderPotential.HarmonicClosureC1Holder.gradHolder_eq (u := c1)]
      dsimp only [c1]
      rw [toClosureC1Holder_constCLM, HolderPotential.ClosureC1Holder.gradHolder_constCLM,
        TauCeti.HolderSpace.zero_apply, map_zero, inner_zero_right],
    integral_zero] at hg
  refine Eq.trans (integral_congr_ae ?_) hg.symm
  rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
    ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Filter.Eventually.of_forall fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
      HolderPotential.HarmonicClosureC1Holder.constCLM_apply, one_mul]

private lemma integral_fderiv_laplaceFundamentalSolution_sub_eq_one {n : ℕ} {α : ℝ≥0}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ W) :
    ∫ y, fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (y - p)
        (TauCeti.PDE.c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) W y)
      ∂(TauCeti.PDE.euclideanSurfaceMeasure W) = 1 := by
  have hrep := (green_representation_ckHolder hn hα₀ hα₁ hW
    (HolderPotential.HarmonicClosureC1Holder.constCLM 1) p).1 hp
  have hnd := normalDerivCLM_constCLM_eq_zero hW 1
  have hsl : HolderPotential.singleLayerPotential W
      (HolderPotential.extFrontierFun W fun z ↦
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW
          (HolderPotential.HarmonicClosureC1Holder.constCLM 1) z) p = 0 := by
    rw [HolderPotential.singleLayerPotential_def]
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      rw [HolderPotential.extFrontierFun_of_mem _ hy, hnd, TauCeti.HolderSpace.zero_apply,
        mul_zero, Pi.zero_apply]
  rw [hsl, sub_zero, HolderPotential.HarmonicClosureC1Holder.constCLM_apply,
    HolderPotential.doubleLayerPotential_def, ← integral_neg] at hrep
  refine (integral_congr_ae ?_).trans hrep
  rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
    ae_restrict_iff' isClosed_frontier.measurableSet]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  simp_rw [HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    HolderPotential.HarmonicClosureC1Holder.constCLM_apply]
  rw [HolderPotential.extFrontierFun_of_mem _ hy, mul_one,
    show p - y = -(y - p) by abel,
    HolderPotential.fderiv_laplaceFundamentalSolution_neg (by omega),
    neg_apply, neg_neg]

private lemma integral_fderiv_laplaceFundamentalSolution_sub_eq_zero {n : ℕ} {α : ℝ≥0}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∉ closure W) :
    ∫ y, fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (y - p)
        (TauCeti.PDE.c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) W y)
      ∂(TauCeti.PDE.euclideanSurfaceMeasure W) = 0 := by
  obtain ⟨G, _, hG_grad⟩ := exists_fundamentalShiftHarmonic hn hα₀ hα₁ hW.isOpen hW.isBounded p hp
  have h0 := integral_normalDeriv_eq_zero_of_harmonic hW G
  rw [← h0]
  refine integral_congr_ae ?_
  rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
    ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Filter.Eventually.of_forall fun y hy ↦ by
    rw [HolderPotential.extFrontierFun_of_mem _ hy,
      HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply, hG_grad]

private lemma eq_zero_of_normalDeriv_eq_sum_fundamental {n : ℕ} {α : ℝ≥0} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W)
    (u : HolderPotential.HarmonicClosureC1Holder α W)
    (p : ι → EuclideanSpace ℝ (Fin n)) (j : ι) (hp_in : p j ∈ W)
    (hp_out : ∀ i, i ≠ j → p i ∉ closure W) (hp_fr : ∀ i, p i ∉ frontier W)
    (a : ι → ℝ)
    (hnd : ∀ y (hy : y ∈ frontier W),
      HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW u ⟨y, hy⟩ =
        -∑ i : ι, a i * fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (y - p i)
          (TauCeti.PDE.c1OutwardNormal (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) W y)) :
    a j = 0 := by
  classical
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  have hW_int0 := integral_normalDeriv_eq_zero_of_harmonic hW u
  have hterm_int (i : ι) :
      ∫ y, HolderPotential.extFrontierFun W (fun w ↦ a i *
          fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (w.val - p i)
            (TauCeti.PDE.c1OutwardNormal hn₀ W w.val)) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure W) =
        a i * (if i = j then (1 : ℝ) else 0) := by
    have haeq : (fun y ↦ HolderPotential.extFrontierFun W (fun w ↦ a i *
          fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (w.val - p i)
            (TauCeti.PDE.c1OutwardNormal hn₀ W w.val)) y) =ᵐ[
          TauCeti.PDE.euclideanSurfaceMeasure W]
        fun y ↦ a i * fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (y - p i)
          (TauCeti.PDE.c1OutwardNormal hn₀ W y) := by
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Filter.Eventually.of_forall fun y hy ↦ HolderPotential.extFrontierFun_of_mem _ hy
    rw [integral_congr_ae haeq, integral_const_mul]
    congr 1
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      exact integral_fderiv_laplaceFundamentalSolution_sub_eq_one hn hα₀ hα₁ hW hp_in
    · rw [ite_eq_right hij]
      exact integral_fderiv_laplaceFundamentalSolution_sub_eq_zero hn hα₀ hα₁ hW (hp_out i hij)
  have h_int_v (i : ι) : Integrable (fun y ↦
      HolderPotential.extFrontierFun W (fun w ↦ a i *
        fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (w.val - p i)
          (TauCeti.PDE.c1OutwardNormal hn₀ W w.val)) y)
      (TauCeti.PDE.euclideanSurfaceMeasure W) := by
    refine integrable_extFrontierFun_of_continuous hW
      (continuous_const.mul (Continuous.clm_apply ?_ ?_))
    · exact continuousOn_iff_continuous_domRestrict.mp
        ((HolderPotential.analyticOnNhd_fderiv_laplaceFundamentalSolution n).continuousOn.comp
          (continuousOn_id.sub continuousOn_const) fun y hy h0 ↦ by
            have h : y = p i := sub_eq_zero.mp h0; exact hp_fr i (h ▸ hy))
    · exact continuousOn_iff_continuous_domRestrict.mp
        (TauCeti.PDE.continuousOn_c1OutwardNormal
          (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hW))
  have hfun_ae : (fun y ↦ HolderPotential.extFrontierFun W (fun w ↦
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW u w) y) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure W]
      fun y ↦ -∑ i : ι, HolderPotential.extFrontierFun W (fun w ↦ a i *
        fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (w.val - p i)
          (TauCeti.PDE.c1OutwardNormal hn₀ W w.val)) y := by
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [HolderPotential.extFrontierFun_of_mem _ hy, hnd y hy, neg_inj]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [HolderPotential.extFrontierFun_of_mem _ hy]
  rw [integral_congr_ae hfun_ae, integral_neg, neg_eq_zero,
    integral_finsetSum Finset.univ fun i _ ↦ h_int_v i] at hW_int0
  simp_rw [hterm_int] at hW_int0
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using hW_int0

/-- On a connected bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ`, every `u ∈ C^{1,α}_{harm}(\overline{Ω})`
with vanishing outward normal derivative is constant on `closure Ω`. -/
lemma harmonicClosureC1Holder_eq_const_of_normalDeriv_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_conn : IsPreconnected Ω) (u : HolderPotential.HarmonicClosureC1Holder α Ω)
    (hnd : HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ u = 0) :
    ∃ c : ℝ, ∀ z : closure Ω, u z = c := by
  have hg := greenFirstIdentity_interior hΩ u u
  have hsurf0 : ∫ x, HolderPotential.extFrontierFun Ω
      (fun w ↦ u ⟨w.val, frontier_subset_closure w.property⟩)
      x * HolderPotential.extFrontierFun Ω
        (fun w ↦ HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      rw [HolderPotential.extFrontierFun_of_mem _ hy, HolderPotential.extFrontierFun_of_mem _ hy,
        hnd, TauCeti.HolderSpace.zero_apply, mul_zero, Pi.zero_apply]
  rw [hsurf0] at hg
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    by classical exact if hx : x ∈ closure Ω then ‖u.gradHolder ⟨x, hx⟩‖ ^ 2 else 0
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet (g := g₀) fun x hx ↦ by
    dsimp only [g₀]; classical rw [dite_eq_left hx, dite_eq_left (subset_closure hx),
      real_inner_self_eq_norm_sq, InnerProductSpace.toDualSymmL_apply,
      LinearIsometryEquiv.norm_map]] at hg
  have hg₀_cont : ContinuousOn g₀ (closure Ω) := continuousOn_iff_continuous_domRestrict.mpr
    ((u.gradHolder.continuous.norm.pow 2).congr fun z ↦ by
      change ‖u.gradHolder z‖ ^ 2 =
          g₀ z.val; dsimp only [g₀]; classical rw [dite_eq_left z.property])
  have hint_g := (hg₀_cont.integrableOn_compact (μ := volume)
    hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hae_g := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ by
    dsimp only [g₀]; split_ifs <;> positivity) hint_g).mp hg
  have hgrad_zero : ∀ x (hx : x ∈ Ω), u.gradHolder ⟨x, subset_closure hx⟩ = 0 := fun x hx ↦ by
    have h0 := Measure.eqOn_open_of_ae_eq hae_g hΩ.isOpen (hg₀_cont.mono subset_closure)
      continuousOn_const hx
    dsimp only [g₀] at h0; classical rw [dite_eq_left (subset_closure hx)] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  refine ⟨u ⟨x₀, subset_closure hx₀⟩, fun z ↦ eq_const_on_closure_of_eqOn u Subset.rfl
    (fun x hx ↦ ?_) z.property⟩
  have hceq := hΩ.isOpen.is_const_of_fderiv_eq_zero hΩ_conn (fun y hy ↦
    (u.toClosureC1Holder.hasFDerivAt_extZero
      (hΩ.isOpen.interior_eq.symm ▸ hy)).differentiableAt.differentiableWithinAt) (fun y hy ↦ by
    have hd := u.toClosureC1Holder.hasFDerivAt_extZero (hΩ.isOpen.interior_eq.symm ▸ hy)
    rw [← HolderPotential.HarmonicClosureC1Holder.gradHolder_eq, hgrad_zero y hy] at hd
    exact hd.fderiv) hx hx₀
  rwa [u.toClosureC1Holder.extZero_of_mem (subset_closure hx), u.toClosureC1Holder.extZero_of_mem
    (subset_closure hx₀), HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply,
    HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply] at hceq

private def frontierSubsetIntegralCLM {n : ℕ} {α : ℝ≥0}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W) (hW_fr : frontier W ⊆ frontier Ω) :
    HolderPotential.BoundaryC1Holder α Ω →L[ℝ] ℝ :=
  (HolderPotential.holderBoundaryIntegralCLM
      (TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
        hW.isBoundedLipschitzDomain)).comp
    ((TauCeti.HolderSpace.compLipschitzL (Set.inclusion hW_fr)
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by simp [Subtype.dist_eq])).comp
      HolderPotential.BoundaryC1Holder.valHolderCLM)

private lemma frontierSubsetIntegralCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W) (hW_fr : frontier W ⊆ frontier Ω)
    (μ : HolderPotential.BoundaryC1Holder α Ω) :
    frontierSubsetIntegralCLM hW hW_fr μ =
      ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ μ w) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure W) := by
  dsimp only [frontierSubsetIntegralCLM, ContinuousLinearMap.comp_apply]
  refine HolderPotential.holderBoundaryIntegralCLM_eq_integral_of_eqOn _ _ fun z ↦ ?_
  rw [HolderPotential.extFrontierFun_of_mem _ (hW_fr z.property),
    TauCeti.HolderSpace.compLipschitzL_apply, HolderPotential.BoundaryC1Holder.valHolderCLM_apply,
    HolderPotential.BoundaryC1Holder.valHolder_apply]

private lemma eq_zero_of_const_frontierSubsetIntegral_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) W) (hW_fr : frontier W ⊆ frontier Ω)
    (μ : HolderPotential.BoundaryC1Holder α Ω) {c : ℝ}
    (hc : ∀ z : frontier W, μ ⟨z.val, hW_fr z.property⟩ = c)
    (hzero : frontierSubsetIntegralCLM hW hW_fr μ = 0) : c = 0 := by
  rw [frontierSubsetIntegralCLM_apply] at hzero
  have hint : ∫ x, HolderPotential.extFrontierFun Ω (fun w ↦ μ w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure W) =
      c * (TauCeti.PDE.euclideanSurfaceMeasure W univ).toReal := by
    rw [mul_comm, ← smul_eq_mul, ← MeasureTheory.Measure.real_def, ← integral_const]
    refine integral_congr_ae ?_
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      rw [HolderPotential.extFrontierFun_of_mem _ (hW_fr hy), hc ⟨y, hy⟩]
  rw [hint] at hzero
  have hfin := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hW.isBoundedLipschitzDomain
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    hW.isBoundedLipschitzDomain hW.nonempty
  have hreal_pos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure W univ).toReal := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply W isClosed_frontier.measurableSet, inter_self]
      at hpos hfin
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  exact (mul_eq_zero.mp hzero).resolve_right hreal_pos.ne'

private lemma compl_closedBall_subset_component_of_unbounded {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R₀ : ℝ} (hcl₀ : closure Ω ⊆ ball 0 R₀)
    {x : EuclideanSpace ℝ (Fin n)} (_hx : x ∈ (closure Ω)ᶜ)
    (hU_unbdd : ¬ Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ) :
    connectedComponentIn (closure Ω)ᶜ x = connectedComponentIn (closure Ω)ᶜ y₀ := by
  have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n))
    (0 : EuclideanSpace ℝ (Fin n)) R₀
  obtain ⟨q, hqU, hqCB⟩ : ∃ q ∈ connectedComponentIn (closure Ω)ᶜ x,
      q ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ := by
    by_contra h; push Not at h; exact hU_unbdd (isBounded_closedBall.subset h)
  have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ (closure Ω)ᶜ :=
    fun _ hw hcl ↦ hw (ball_subset_closedBall (hcl₀ hcl))
  have hy₀U : y₀ ∈ connectedComponentIn (closure Ω)ᶜ x := by
    rw [connectedComponentIn_eq hqU]
    exact hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hqCB hsub hy₀
  exact connectedComponentIn_eq hy₀U

private lemma subset_shell_of_bounded_compl_closure_component {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R₀ : ℝ} (hcl₀ : closure Ω ⊆ ball 0 R₀)
    {x : EuclideanSpace ℝ (Fin n)} (_hx : x ∈ (closure Ω)ᶜ)
    (hU_bdd : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)) :
    connectedComponentIn (closure Ω)ᶜ x ⊆ ball 0 (R₀ + 1) \ closure Ω := by
  intro y hy
  refine ⟨mem_ball_zero_iff.mpr ?_, connectedComponentIn_subset _ _ hy⟩
  by_contra hnot
  have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ (closure Ω)ᶜ :=
    fun _ hw hcl ↦ hw (ball_subset_closedBall (hcl₀ hcl))
  have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n))
    (0 : EuclideanSpace ℝ (Fin n)) R₀
  have hy_cb : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := fun hcb ↦
    hnot ((mem_closedBall_zero_iff.mp hcb).trans_lt (by linarith))
  have hcomp_sup : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆
      connectedComponentIn (closure Ω)ᶜ x := by
    rw [connectedComponentIn_eq hy]
    exact hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hy_cb hsub
  obtain ⟨M, hM⟩ := hU_bdd.subset_closedBall 0
  let p : EuclideanSpace ℝ (Fin n) :=
    (max (max M R₀) 0 + 1) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hp_norm : ‖p‖ = max (max M R₀) 0 + 1 := by
    simp [p, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max (max M R₀) 0 + 1)]
  have hp_mem : p ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := fun hcb ↦ by
    have := mem_closedBall_zero_iff.mp hcb
    linarith [hp_norm, le_max_right M R₀, le_max_left (max M R₀) 0]
  have hp_bd := mem_closedBall_zero_iff.mp (hM (hcomp_sup hp_mem))
  linarith [hp_norm, le_max_left M R₀, le_max_left (max M R₀) 0]

/-- The unbounded connected component of `(closure Ω)ᶜ` containing `y₀` has nonempty frontier
contained in `frontier Ω`. -/
lemma unbounded_compl_closure_component_frontier {n : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 γ Ω)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ (closure Ω)ᶜ) :
    let U := connectedComponentIn (closure Ω)ᶜ y₀
    (frontier U).Nonempty ∧ frontier U ⊆ frontier Ω := by
  intro U
  have hne : U.Nonempty := ⟨y₀, mem_connectedComponentIn hy₀⟩
  have hnu : U ≠ univ := fun h ↦ by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    have hxU : x₀ ∈ connectedComponentIn (closure Ω)ᶜ y₀ := by
      dsimp [U] at h; rw [h]; exact mem_univ x₀
    exact (connectedComponentIn_subset (closure Ω)ᶜ y₀ hxU) (subset_closure hx₀)
  have hfr_ne : (frontier U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h
    exact h.elim (fun he ↦ hne.ne_empty he) hnu
  have hfr_sub : frontier U ⊆ frontier Ω := fun z hz ↦ by
    have hfr_compl : z ∈ (closure Ω)ᶜᶜ :=
      TauCeti.frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl y₀ hz
    refine ⟨by simpa using hfr_compl, ?_⟩
    rw [hΩ.isOpen.interior_eq]
    exact (closure_minimal ((connectedComponentIn_subset _ _).trans
      (compl_subset_compl.mpr subset_closure)) hΩ.isOpen.isClosed_compl) hz.1
  exact ⟨hfr_ne, hfr_sub⟩

/-- A function constant on an exterior region containing `(closedBall 0 R₀)ᶜ` and tending to `0` at
infinity vanishes on that region. -/
lemma eq_zero_of_tendsto_zero_on_compl_closedBall {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hlim : Tendsto u (cocompact _) (𝓝 0))
    {R₀ c : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆ U)
    (hc : ∀ x ∈ U, u x = c) : c = 0 := by
  by_contra hne
  obtain ⟨K, hK_comp, hK⟩ := hasBasis_cocompact.eventually_iff.mp
    (Metric.tendsto_nhds.mp hlim (|c| / 2) (half_pos (abs_pos.mpr hne)))
  obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let q : EuclideanSpace ℝ (Fin n) := (max (max M R₀) 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hq_norm : ‖q‖ = max (max M R₀) 0 + 1 := by
    simp [q, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max (max M R₀) 0 + 1)]
  have hq_cb : q ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := fun hcb ↦ by
    have := mem_closedBall_zero_iff.mp hcb; linarith [le_max_right M R₀, le_max_left (max M R₀) 0]
  have hq_K : q ∉ K := fun hqK ↦ by
    have := mem_closedBall_zero_iff.mp (hM hqK)
    linarith [le_max_left M R₀, le_max_left (max M R₀) 0]
  have hdist := hK hq_K
  rw [Real.dist_eq, sub_zero, hc q (hsub hq_cb)] at hdist
  linarith [abs_pos.mpr hne]

end SolidAngleAndComponents

section InteriorAndExteriorDirichlet

/-- Global solvability of the interior `C^{1,α}` Dirichlet problem for arbitrary bounded `C^{1,α}`
domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), without assuming connectedness of `Ω` or `(closure Ω)ᶜ`.
-/
theorem exists_interior_dirichlet_harmonic {n : ℕ} {α : ℝ≥0} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (φ : HolderPotential.BoundaryC1Holder α Ω) :
    ∃ uPlus : HolderPotential.HarmonicClosureC1Holder α Ω,
      HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ uPlus = φ := by
  classical
  have hn₀ : 0 < n := by omega
  have hΩc1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨R₀, hR₀, hcl₀⟩ := exists_ball_containing_closure hΩ.isBounded
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by linarith
  have hcl : closure Ω ⊆ ball 0 R := hcl₀.trans (ball_subset_ball (by linarith))
  have hBR := TauCeti.PDE.isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl
    hα₀.le hα₁.le hR 0
  have hBRc1 := TauCeti.PDE.isC1Domain_ball hn₀ (0 : EuclideanSpace ℝ (Fin n)) hR
  have hΩsh := HolderPotential.isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨wPlus, hwPlus, hwP⟩ := doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨wMinusShell, hwMinus⟩ :=
    doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh wPlus
      fun μ z hz ↦ (hwPlus μ z).1 hz
  obtain ⟨Wop, hWop_comp, hWop_apply⟩ := doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ
  have : Finite { U : Set (EuclideanSpace ℝ (Fin n)) //
      ∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x } :=
    (finite_connectedComponents_interior_and_compl_closure hΩ).2
  let BddExtComp := { U : { U : Set (EuclideanSpace ℝ (Fin n)) //
      ∃ x ∈ (closure Ω)ᶜ, U = connectedComponentIn (closure Ω)ᶜ x } // Bornology.IsBounded U.val }
  have : Fintype BddExtComp := Fintype.ofFinite BddExtComp
  let pU (U : BddExtComp) : EuclideanSpace ℝ (Fin n) := U.val.property.choose
  have hxU (U : BddExtComp) : pU U ∈ (closure Ω)ᶜ := U.val.property.choose_spec.1
  have hUeq (U : BddExtComp) : U.val.val = connectedComponentIn (closure Ω)ᶜ (pU U) :=
    U.val.property.choose_spec.2
  have hU_bdd (U : BddExtComp) : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ (pU U)) :=
    hUeq U ▸ U.property
  have hU_props (U : BddExtComp) :=
    isBoundedCkHolderDomain_connectedComponent_compl_closure hΩ (hxU U) (hU_bdd U)
  have hpU_mem (U : BddExtComp) : pU U ∈ U.val.val := by
    rw [hUeq U]; exact mem_connectedComponentIn (hxU U)
  have hpU_not_cl (U : BddExtComp) : pU U ∉ closure Ω := hxU U
  have hpU_not_fr (U : BddExtComp) : pU U ∉ frontier Ω :=
    fun hf ↦ hxU U (frontier_subset_closure hf)
  choose G_U _hG_val hG_grad using fun U : BddExtComp ↦
    exists_fundamentalShiftHarmonic (α := α) hn hα₀ hα₁ hΩ.isOpen hΩ.isBounded (pU U)
      (hpU_not_cl U)
  let g_U (U : BddExtComp) : HolderPotential.BoundaryC1Holder α Ω :=
    HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ (G_U U)
  let c_U (U : BddExtComp) : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] ℝ :=
    frontierSubsetIntegralCLM (hU_props U).1 (hU_props U).2.2.1
  let K_pert : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] HolderPotential.BoundaryC1Holder α Ω :=
    Wop + ∑ U : BddExtComp, (c_U U).smulRight (g_U U)
  have hK_comp : IsCompactOperator K_pert := hWop_comp.add
    (Submodule.sum_mem (compactOperator (RingHom.id ℝ) _ _) fun U _ ↦
      (isCompactOperator_of_locallyCompactSpace_dom (c_U U)).continuous_comp
        (continuous_id.smul continuous_const))
  let T_plus : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] HolderPotential.BoundaryC1Holder α Ω :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderPotential.BoundaryC1Holder α Ω) + K_pert
  have hT_tr (μ : HolderPotential.BoundaryC1Holder α Ω) :
      HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ
        (wPlus μ + ∑ U : BddExtComp, c_U U μ • G_U U) = T_plus μ := by
    have htr_w : HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM hΩ (wPlus μ) =
        (2 : ℝ)⁻¹ • μ + Wop μ := by
      apply HolderPotential.BoundaryC1Holder.ext; intro z
      rw [HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply,
        (hwPlus μ ⟨z.val, frontier_subset_closure z.property⟩).2 z.property,
        HolderPotential.BoundaryC1Holder.add_apply, HolderPotential.BoundaryC1Holder.smul_apply,
        smul_eq_mul, hWop_apply]
    dsimp [T_plus, K_pert]
    rw [map_add, map_sum, htr_w]
    simp only [map_smul, g_U, add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply]
    abel
  have hT_inj : Function.Injective T_plus := by
    rw [injective_iff_map_eq_zero]
    intro μ hμ
    let a (U : BddExtComp) : ℝ := c_U U μ
    let uPlus : HolderPotential.HarmonicClosureC1Holder α Ω :=
      wPlus μ + ∑ U : BddExtComp, a U • G_U U
    have huPlus_zero : uPlus = 0 :=
      HolderPotential.harmonicClosureC1Holder_eq_zero_of_boundaryTrace_eq_zero hΩ
        ((hT_tr μ).trans hμ)
    have hnd_wPlus : ∀ z : frontier Ω,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) z +
          ∑ U : BddExtComp, a U *
            HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (G_U U) z = 0 := by
      intro z
      have h0 := congrArg (fun f : TauCeti.HolderSpace α (frontier Ω) ℝ ↦ f z)
        (congrArg (HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ) huPlus_zero)
      rw [map_zero, TauCeti.HolderSpace.zero_apply] at h0
      dsimp [uPlus] at h0
      simpa only [map_add, map_sum, map_smul, TauCeti.HolderSpace.add_apply,
        TauCeti.HolderSpace.sum_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul] using h0
    have ha_zero : ∀ V : BddExtComp, a V = 0 := fun V ↦ by
      have hV_shell : V.val.val ⊆ ball 0 R \ closure Ω := by
        rw [hUeq V]
        exact subset_shell_of_bounded_compl_closure_component hn hcl₀ (hxU V) (hU_bdd V)
      have hV_open : IsOpen V.val.val := by
        rw [hUeq V]; exact isClosed_closure.isOpen_compl.connectedComponentIn
      have hV_dom := (hU_props V).1
      rw [← hUeq V] at hV_dom
      let wM := wMinusShell μ
      let uV := HolderPotential.HarmonicClosureC1Holder.restrictCLM hV_open hV_shell wM
      have hV_fr_sub : frontier V.val.val ⊆ frontier Ω := by
        rw [hUeq V]; exact (hU_props V).2.2.1
      have hV_norm (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ frontier V.val.val) :
          TauCeti.PDE.c1OutwardNormal hn₀ V.val.val y = -TauCeti.PDE.c1OutwardNormal hn₀ Ω y := by
        rw [hUeq V]; exact (hU_props V).2.2.2.1 y (hUeq V ▸ hy)
      refine eq_zero_of_normalDeriv_eq_sum_fundamental hn hα₀ hα₁ hV_dom uV pU V (hpU_mem V)
        (fun U hUV hpcl ↦ by
          rw [closure_eq_self_union_frontier] at hpcl
          rcases hpcl with hpV | hp_fr
          · apply hUV; apply Subtype.ext; apply Subtype.ext
            rw [hUeq U, hUeq V]
            exact (connectedComponentIn_eq (hUeq V ▸ hpV)).symm
          · exact hpU_not_fr U (hV_fr_sub hp_fr))
        (fun U hq ↦ hpU_not_fr U (hV_fr_sub hq)) a (fun y hy ↦ ?_)
      have hy_Ω : y ∈ frontier Ω := hV_fr_sub hy
      have hy_sh : y ∈ frontier (ball 0 R \ closure Ω) :=
        (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
          Set.mem_union_right _ hy_Ω
      have hlt := (hwMinus μ).2 ⟨y, hy_Ω⟩
      have hw_match : HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hV_dom uV ⟨y, hy⟩ =
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh wM ⟨y, hy_sh⟩ := by
        rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
          restrictCLM_gradHolder hV_open hV_shell wM, hV_norm y hy,
          HolderPotential.c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hcl hy_Ω]
      have hnd_wp : HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) ⟨y, hy_Ω⟩ =
          -∑ U : BddExtComp, a U *
            HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (G_U U) ⟨y, hy_Ω⟩ := by
        linarith [hnd_wPlus ⟨y, hy_Ω⟩]
      rw [hw_match, show HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh wM ⟨y, hy_sh⟩ =
          -HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) ⟨y, hy_Ω⟩ by
          linarith, hnd_wp, neg_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply, hG_grad U, hV_norm y hy,
        ContinuousLinearMap.map_neg, mul_neg, neg_neg]
    have huPlus_w : wPlus μ = 0 := by
      have hsum0 : ∑ U : BddExtComp, a U • G_U U = 0 :=
        Finset.sum_eq_zero fun U _ ↦ by rw [ha_zero U, zero_smul]
      simpa [uPlus, hsum0] using huPlus_zero
    have hnd_shell_zero : ∀ z : frontier Ω,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh (wMinusShell μ)
          ⟨z.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
            Set.mem_union_right _ z.property⟩ = 0 := fun z ↦ by
      have hlt := (hwMinus μ).2 z
      rwa [huPlus_w, map_zero, TauCeti.HolderSpace.zero_apply, zero_add] at hlt
    let wM := wMinusShell μ
    let u :=
      HolderPotential.doubleLayerPotential hn₀ Ω (HolderPotential.extFrontierFun Ω fun w ↦ μ w)
    let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if x ∈ (closure Ω)ᶜ then u x else wM.toClosureC1Holder.extZero x
    have huExt_compl : ∀ x ∈ (closure Ω)ᶜ, uExt x = u x := fun x hx ↦ ite_eq_left hx
    have huExt_harm : InnerProductSpace.HarmonicOnNhd uExt (closure Ω)ᶜ := fun x hx ↦
      (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hx) huExt_compl)).mpr
        ((hwP μ).1 x fun hf ↦ hx (frontier_subset_closure hf))
    have huExt_inf : HolderPotential.IsHarmonicAtInfinity uExt :=
      isHarmonicAtInfinity_of_eqOn_compl_ball hR (hwP μ).2 fun x hx ↦
        huExt_compl x fun hm ↦ by have := mem_ball_zero_iff.mp (hcl hm); linarith
    have huExt_eq : ∀ z : closure (ball 0 R \ closure Ω), wM z = uExt z.val := fun z ↦ by
      by_cases hzc : z.val ∈ (closure Ω)ᶜ
      · rw [huExt_compl z.val hzc]; exact ((hwMinus μ).1 z).1 hzc
      · rw [show uExt z.val = wM.toClosureC1Holder.extZero z.val from ite_eq_right hzc,
          wM.toClosureC1Holder.extZero_of_mem z.property,
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply]
    obtain ⟨hint, hint_eq⟩ := greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh
      uExt wM huExt_harm huExt_inf huExt_eq
    have hI_zero : ∫ x in (closure Ω)ᶜ, ‖fderiv ℝ uExt x‖ ^ 2 = 0 := by
      rw [hint_eq]
      refine integral_eq_zero_of_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Filter.Eventually.of_forall fun y hy ↦ by
        rw [HolderPotential.extFrontierFun_of_mem _ hy,
          HolderPotential.extFrontierFun_of_mem _ hy, hnd_shell_zero ⟨y, hy⟩, mul_zero,
          Pi.zero_apply]
    have hcont_fd : ContinuousOn (fun x ↦ ‖fderiv ℝ uExt x‖ ^ 2) (closure Ω)ᶜ := fun x hx ↦
      (((huExt_harm x hx).1.fderiv_right (m := 1)
        (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
    have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hI_zero
    have hfd_zero : ∀ x ∈ (closure Ω)ᶜ, fderiv ℝ u x = 0 := fun x hx ↦ by
      have hev : u =ᶠ[𝓝 x] uExt :=
        Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
          fun y hy ↦ (huExt_compl y hy).symm
      rw [hev.fderiv_eq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (Measure.eqOn_open_of_ae_eq hae_zero isClosed_closure.isOpen_compl hcont_fd
          continuousOn_const hx))
    have hcompl_const : ∀ x ∈ (closure Ω)ᶜ, ∃ c : ℝ,
        ∀ y ∈ connectedComponentIn (closure Ω)ᶜ x, u y = c := fun x hx ↦
      isClosed_closure.isOpen_compl.connectedComponentIn.exists_is_const_of_fderiv_eq_zero
        isPreconnected_connectedComponentIn
        (fun z hz ↦ ((hwP μ).1 z fun hf ↦ (connectedComponentIn_subset _ _ hz)
          (frontier_subset_closure hf)).1.differentiableAt (by norm_num) |>.differentiableWithinAt)
        (fun z hz ↦ hfd_zero z (connectedComponentIn_subset _ _ hz))
    have hwP_0 (z : frontier Ω) : (2 : ℝ)⁻¹ * μ z +
        HolderPotential.doubleLayerBoundaryOp hn₀ Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val = 0 := by
      have h1 := (hwPlus μ ⟨z.val, frontier_subset_closure z.property⟩).2 z.property
      have h2 := congrArg (fun f : HolderPotential.HarmonicClosureC1Holder α Ω ↦
        f ⟨z.val, frontier_subset_closure z.property⟩) huPlus_w
      rw [HolderPotential.HarmonicClosureC1Holder.zero_apply] at h2
      exact h1.symm.trans h2
    have h_bdd_ext : ∀ (V : BddExtComp) (z : frontier Ω), z.val ∈ frontier V.val.val → μ z = 0 := by
      intro V z hzV
      obtain ⟨c, hc⟩ := hcompl_const (pU V) (hxU V)
      have hV_sub : V.val.val ⊆ ball 0 R \ closure Ω := by
        rw [hUeq V]
        exact subset_shell_of_bounded_compl_closure_component hn hcl₀ (hxU V) (hU_bdd V)
      have hV_fr : frontier V.val.val ⊆ frontier Ω := by rw [hUeq V]; exact (hU_props V).2.2.1
      have hμ_const : ∀ z' : frontier V.val.val, μ ⟨z'.val, hV_fr z'.property⟩ = -c := fun z' ↦ by
        have hz'_sh := frontier_subset_closure_sdiff_closure hΩ hcl (hV_fr z'.property)
        have hwM_c := eq_const_on_closure_of_eqOn wM (fun y hy ↦ hV_sub hy)
          (fun y hy ↦ by
            rw [((hwMinus μ).1 ⟨y, subset_closure (hV_sub hy)⟩).1 (hV_sub hy).2]
            exact hc y (hUeq V ▸ hy))
          (z := ⟨z'.val, hz'_sh⟩) z'.property.1
        rw [((hwMinus μ).1 ⟨z'.val, hz'_sh⟩).2 (hV_fr z'.property)] at hwM_c
        linarith [hwP_0 ⟨z'.val, hV_fr z'.property⟩]
      have hneg_c0 : -c = 0 := eq_zero_of_const_frontierSubsetIntegral_eq_zero
        (hU_props V).1 (hU_props V).2.2.1 μ
        (fun z' ↦ hμ_const ⟨z'.val, by rw [hUeq V]; exact z'.property⟩)
        (by simpa [a, c_U] using ha_zero V)
      have hz_eq := hμ_const ⟨z.val, hzV⟩
      linarith
    let y₀ : EuclideanSpace ℝ (Fin n) := (R₀ + 1) • EuclideanSpace.single ⟨0, hn₀⟩ 1
    have hy₀_cb : y₀ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ := fun hcb ↦ by
      have := mem_closedBall_zero_iff.mp hcb
      simp [y₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R₀ + 1)] at this
      linarith
    have hy₀_compl : y₀ ∈ (closure Ω)ᶜ := fun hcl_m ↦ hy₀_cb (ball_subset_closedBall (hcl₀ hcl_m))
    have h_unbdd_ext : ∀ (z : frontier Ω), z.val ∈ frontier (connectedComponentIn (closure Ω)ᶜ y₀) →
        μ z = 0 := by
      intro z hzU
      obtain ⟨c, hc⟩ := hcompl_const y₀ hy₀_compl
      have hpc_ext := TauCeti.isPathConnected_compl_closedBall (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n))
        (0 : EuclideanSpace ℝ (Fin n)) R₀
      have hsub_ext : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ ⊆
          connectedComponentIn (closure Ω)ᶜ y₀ :=
        hpc_ext.isConnected.isPreconnected.subset_connectedComponentIn hy₀_cb
          fun _ hw hcl_m ↦ hw (ball_subset_closedBall (hcl₀ hcl_m))
      have hc0 : c = 0 := eq_zero_of_tendsto_zero_on_compl_closedBall hn₀
        ((hwP μ).2.tendsto_zero hn) hsub_ext hc
      have hz_sh := frontier_subset_closure_sdiff_closure hΩ hcl z.property
      have hcl_int : z.val ∈ closure (ball 0 R ∩ connectedComponentIn (closure Ω)ᶜ y₀) := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hzU.1 (min δ (R - ‖z.val‖))
          (lt_min hδ (by linarith [mem_ball_zero_iff.mp (hcl
              (frontier_subset_closure z.property))]))
        refine ⟨y, ⟨mem_ball_zero_iff.mpr ?_, hyU⟩, hyd.trans_le (min_le_left _ _)⟩
        have htri := norm_add_le (y - z.val) z.val
        rw [sub_add_cancel] at htri
        have hdist : ‖y - z.val‖ < R - ‖z.val‖ := by
          rw [norm_sub_rev]
          simpa [dist_eq_norm] using hyd.trans_le (min_le_right _ _)
        linarith
      have hwM_0 : wM ⟨z.val, hz_sh⟩ = 0 := eq_const_on_closure_of_eqOn wM
        (S := ball 0 R ∩ connectedComponentIn (closure Ω)ᶜ y₀)
        (fun _ hy ↦ ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩)
        (fun y hy ↦ by
          rw [((hwMinus μ).1 ⟨y, subset_closure ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩⟩).1
            (connectedComponentIn_subset _ _ hy.2)]
          exact (hc y hy.2).trans hc0)
        hcl_int
      rw [((hwMinus μ).1 ⟨z.val, hz_sh⟩).2 z.property] at hwM_0
      linarith [hwP_0 z]
    apply HolderPotential.BoundaryC1Holder.ext; intro z
    rw [HolderPotential.BoundaryC1Holder.zero_apply]
    obtain ⟨x, hx, hzx⟩ :=
        (disjoint_frontier_connectedComponent_compl_closure hΩ).2 z.val z.property
    by_cases hxb : Bornology.IsBounded (connectedComponentIn (closure Ω)ᶜ x)
    · exact h_bdd_ext ⟨⟨connectedComponentIn (closure Ω)ᶜ x, ⟨x, hx, rfl⟩⟩, hxb⟩ z hzx
    · rw [compl_closedBall_subset_component_of_unbounded hn hcl₀ hx hxb hy₀_cb] at hzx
      exact h_unbdd_ext z hzx
  have hFred := isFredholm_halfId_add_smul_adjointDoubleLayerCLM
    (E := HolderPotential.BoundaryC1Holder α Ω) (c := (2 : ℝ)⁻¹) (τ := 1) (by norm_num) hK_comp
  have hT_eq : (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderPotential.BoundaryC1Holder α Ω) +
      (1 : ℝ) • K_pert = T_plus := by rw [one_smul]
  rw [hT_eq] at hFred
  obtain ⟨T_inv, hT_inv⟩ := hFred.1.isInvertible_of_injective_of_index_eq_zero hT_inj hFred.2
  let μ := T_inv.symm φ
  refine ⟨wPlus μ + ∑ U : BddExtComp, c_U U μ • G_U U, (hT_tr μ).trans ?_⟩
  rw [show T_plus μ = T_inv μ by rw [← ContinuousLinearEquiv.coe_coe, hT_inv]]
  exact T_inv.apply_symm_apply φ

/-- Global solvability of the exterior `C^{1,α}` Dirichlet problem for arbitrary bounded `C^{1,α}`
domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), returning `uExt` harmonic on `(closure Ω)ᶜ` and harmonic
at infinity together with its shell realization `uShell` with boundary trace `φ`. -/
theorem exists_exterior_dirichlet_harmonic {n : ℕ} {α : ℝ≥0} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ ball 0 R)
    (φ : HolderPotential.BoundaryC1Holder α Ω) :
    ∃ (uExt : EuclideanSpace ℝ (Fin n) → ℝ)
      (uShell : HolderPotential.HarmonicClosureC1Holder α (ball 0 R \ closure Ω)),
      InnerProductSpace.HarmonicOnNhd uExt (closure Ω)ᶜ ∧
      HolderPotential.IsHarmonicAtInfinity uExt ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball 0 R \ closure Ω),
        uShell ⟨x, subset_closure hx⟩ = uExt x) ∧
      (∀ z : frontier Ω, uShell ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl z.property⟩ =
          φ z) := by
  classical
  have hn₀ : 0 < n := by omega
  have hΩc1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hBR := TauCeti.PDE.isBoundedCkHolderDomain_ball (d := n) (k := 1) (by omega) le_rfl
    hα₀.le hα₁.le hR 0
  have hBRc1 := TauCeti.PDE.isC1Domain_ball hn₀ (0 : EuclideanSpace ℝ (Fin n)) hR
  have hΩsh := HolderPotential.isBoundedCkHolderDomain_sdiff_closure hBR hΩ hcl
  obtain ⟨wPlus, hwPlus, hwP⟩ := doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨wMinusShell, hwMinus⟩ :=
    doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh wPlus
      fun μ z hz ↦ (hwPlus μ z).1 hz
  obtain ⟨Wop, hWop_comp, hWop_apply⟩ := doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ
  let IntComp := { V : Set (EuclideanSpace ℝ (Fin n)) // ∃ x ∈ Ω, V = connectedComponentIn Ω x }
  have : Finite IntComp := (finite_connectedComponents_interior_and_compl_closure hΩ).1
  have : Fintype IntComp := Fintype.ofFinite IntComp
  let qV (V : IntComp) : EuclideanSpace ℝ (Fin n) := V.property.choose
  have hxV (V : IntComp) : qV V ∈ Ω := V.property.choose_spec.1
  have hVeq (V : IntComp) : V.val = connectedComponentIn Ω (qV V) := V.property.choose_spec.2
  have hV_props (V : IntComp) := isBoundedCkHolderDomain_connectedComponent_interior hΩ (hxV V)
  have hqV_mem (V : IntComp) : qV V ∈ V.val := by
      rw [hVeq V]; exact mem_connectedComponentIn (hxV V)
  have hqV_not_sh (V : IntComp) : qV V ∉ closure (ball 0 R \ closure Ω) := by
    have hcl_sh : closure (ball 0 R \ closure Ω) = closedBall 0 R \ Ω := by
      simpa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne'] using
        HolderPotential.closure_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl
    rw [hcl_sh]; exact fun h ↦ h.2 (hxV V)
  have hqV_not_fr (V : IntComp) : qV V ∉ frontier Ω :=
    fun hf ↦ hf.2 (hΩ.isOpen.interior_eq.symm ▸ hxV V)
  choose H_V hH_val hH_grad using fun V : IntComp ↦
    exists_fundamentalShiftHarmonic (α := α) hn hα₀ hα₁ hΩsh.isOpen hΩsh.isBounded (qV V)
      (hqV_not_sh V)
  choose h_V hh_val using fun V : IntComp ↦
    exists_fundamentalShiftBoundary (α := α) hn hα₀ hα₁ hΩ (qV V) (hqV_not_fr V)
  let c'_V (V : IntComp) : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] ℝ :=
    frontierSubsetIntegralCLM (hV_props V).1 (hV_props V).2.2.1
  let K_pert : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] HolderPotential.BoundaryC1Holder α Ω :=
    Wop + ∑ V : IntComp, (c'_V V).smulRight (h_V V)
  have hK_comp : IsCompactOperator K_pert := hWop_comp.add
    (Submodule.sum_mem (compactOperator (RingHom.id ℝ) _ _) fun V _ ↦
      (isCompactOperator_of_locallyCompactSpace_dom (c'_V V)).continuous_comp
        (continuous_id.smul continuous_const))
  let T_minus : HolderPotential.BoundaryC1Holder α Ω →L[ℝ] HolderPotential.BoundaryC1Holder α Ω :=
    -(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderPotential.BoundaryC1Holder α Ω) + K_pert
  have h_harm_ext (μ : HolderPotential.BoundaryC1Holder α Ω) (b : IntComp → ℝ) :
      let u := fun x ↦ HolderPotential.doubleLayerPotential hn₀ Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) x +
        ∑ V : IntComp, b V * HolderPotential.laplaceFundamentalSolution n (x - qV V)
      InnerProductSpace.HarmonicOnNhd u (closure Ω)ᶜ ∧
        HolderPotential.IsHarmonicAtInfinity u := by
    intro u
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have h1 := (hwP μ).1 x fun hf ↦ hx (frontier_subset_closure hf)
      have h2 : InnerProductSpace.HarmonicAt (fun y ↦ ∑ V : IntComp, b V *
          HolderPotential.laplaceFundamentalSolution n (y - qV V)) x := by
        rw [show (fun y ↦ ∑ V : IntComp, b V *
            HolderPotential.laplaceFundamentalSolution n (y - qV V)) =
            ∑ V : IntComp, fun y ↦ b V •
              HolderPotential.laplaceFundamentalSolution n (y - qV V) from by ext y; simp]
        refine Finset.sum_induction (p := fun f ↦ InnerProductSpace.HarmonicAt f x) _
          (fun _ _ hfa hfb ↦ hfa.add hfb) (InnerProductSpace.harmonicAt_const 0) fun V _ ↦ ?_
        exact (HolderPotential.harmonicOnNhd_laplaceFundamentalSolution_sub n (qV V) x
          fun hq ↦ hx (subset_closure (hq ▸ hxV V))).const_smul
      exact h1.add h2
    · have h1 := (hwP μ).2
      have h2 : HolderPotential.IsHarmonicAtInfinity (fun y ↦ ∑ V : IntComp, b V *
          HolderPotential.laplaceFundamentalSolution n (y - qV V)) := by
        rw [show (fun y ↦ ∑ V : IntComp, b V *
            HolderPotential.laplaceFundamentalSolution n (y - qV V)) =
            ∑ V : IntComp, b V • fun y ↦
              HolderPotential.laplaceFundamentalSolution n (y - qV V) from by ext y; simp]
        exact Finset.sum_induction (p := HolderPotential.IsHarmonicAtInfinity) _
          (fun _ _ ha hb ↦ ha.add hb) (HolderPotential.isHarmonicAtInfinity_zero n) fun V _ ↦
          (isHarmonicAtInfinity_laplaceFundamentalSolution_sub hn (qV V)).smul (b V)
      exact h1.add h2
  have hT_bdry (μ : HolderPotential.BoundaryC1Holder α Ω) (z : frontier Ω) :
      (wMinusShell μ + ∑ V : IntComp, c'_V V μ • H_V V)
        ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl z.property⟩ = T_minus μ z := by
    rw [HolderPotential.HarmonicClosureC1Holder.add_apply,
      ((hwMinus μ).1 ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl z.property⟩).2 z.property,
      harmonicClosureC1Holder_sum_apply]
    have h_eq : ∀ V : IntComp, (c'_V V μ • H_V V)
          ⟨z.val, frontier_subset_closure_sdiff_closure hΩ hcl z.property⟩ =
        c'_V V μ * h_V V z := fun V ↦ by
      rw [HolderPotential.HarmonicClosureC1Holder.smul_apply, smul_eq_mul, hH_val V, hh_val V]
    simp_rw [h_eq]
    dsimp [T_minus, K_pert]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, HolderPotential.BoundaryC1Holder.add_apply,
      HolderPotential.BoundaryC1Holder.smul_apply, smul_eq_mul, hWop_apply,
      boundaryC1Holder_sum_apply, Subtype.coe_eta]
    ring
  have hT_inj : Function.Injective T_minus := by
    rw [injective_iff_map_eq_zero]
    intro μ hμ
    let b (V : IntComp) : ℝ := c'_V V μ
    let uShell : HolderPotential.HarmonicClosureC1Holder α (ball 0 R \ closure Ω) :=
      wMinusShell μ + ∑ V : IntComp, b V • H_V V
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      HolderPotential.doubleLayerPotential hn₀ Ω (HolderPotential.extFrontierFun Ω fun w ↦ μ w) x +
        ∑ V : IntComp, b V * HolderPotential.laplaceFundamentalSolution n (x - qV V)
    let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if x ∈ (closure Ω)ᶜ then u x else uShell.toClosureC1Holder.extZero x
    have huExt_compl : ∀ x ∈ (closure Ω)ᶜ, uExt x = u x := fun x hx ↦ ite_eq_left hx
    have hu_eq_sh : ∀ z : closure (ball 0 R \ closure Ω), uShell z = uExt z.val := fun z ↦ by
      by_cases hzc : z.val ∈ (closure Ω)ᶜ
      · rw [huExt_compl z.val hzc]; dsimp [uShell, u]
        rw [HolderPotential.HarmonicClosureC1Holder.add_apply, ((hwMinus μ).1 z).1 hzc,
          harmonicClosureC1Holder_sum_apply, add_right_inj]
        exact Finset.sum_congr rfl fun V _ ↦ by
          rw [HolderPotential.HarmonicClosureC1Holder.smul_apply, smul_eq_mul, hH_val V]
      · rw [show uExt z.val = uShell.toClosureC1Holder.extZero z.val from ite_eq_right hzc,
          uShell.toClosureC1Holder.extZero_of_mem z.property,
          HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply]
    have hu_harm : InnerProductSpace.HarmonicOnNhd uExt (closure Ω)ᶜ := fun x hx ↦
      (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hx) huExt_compl)).mpr ((h_harm_ext μ b).1 x hx)
    have hu_inf : HolderPotential.IsHarmonicAtInfinity uExt :=
      isHarmonicAtInfinity_of_eqOn_compl_ball hR (h_harm_ext μ b).2 fun x hx ↦
        huExt_compl x fun hm ↦ by have := mem_ball_zero_iff.mp (hcl hm); linarith
    have hu_cont : ContinuousOn uExt Ωᶜ := fun x hx ↦ by
      by_cases hxc : x ∈ (closure Ω)ᶜ
      · exact (hu_harm x hxc).1.continuousAt.continuousWithinAt
      · have hfr : x ∈ frontier Ω := ⟨not_not.mp hxc, hΩ.isOpen.interior_eq.symm ▸ hx⟩
        have hcont : ContinuousOn uExt (closure (ball 0 R \ closure Ω)) :=
          continuousOn_iff_continuous_domRestrict.mpr
            (uShell.toClosureC1Holder.valHolder.continuous.congr fun q ↦ by
              change uShell.toClosureC1Holder.valHolder q = uExt q.val
              rw [HolderPotential.ClosureC1Holder.valHolder_apply,
                HolderPotential.HarmonicClosureC1Holder.toClosureC1Holder_apply, hu_eq_sh q])
        refine (hcont x (frontier_subset_closure_sdiff_closure hΩ hcl hfr)).mono_left
          (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
            (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (hcl (frontier_subset_closure hfr))))
            fun y ⟨hyc, hyb⟩ ↦ by
              by_cases hy_comp : y ∈ (closure Ω)ᶜ
              · exact subset_closure ⟨hyb, hy_comp⟩
              · exact frontier_subset_closure_sdiff_closure hΩ hcl
                  ⟨not_not.mp hy_comp, hΩ.isOpen.interior_eq.symm ▸ hyc⟩))
    have hu_bdry : EqOn uExt 0 (frontier Ω) := fun x hx ↦ by
      rw [← hu_eq_sh ⟨x, frontier_subset_closure_sdiff_closure hΩ hcl hx⟩]
      change uShell _ = 0
      rw [hT_bdry μ ⟨x, hx⟩, hμ, HolderPotential.BoundaryC1Holder.zero_apply]
    have hu_zero : EqOn uExt (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ωᶜ :=
      HolderPotential.eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity hn hΩ.isOpen hΩ.isBounded
        hu_cont continuousOn_const hu_harm (fun _ _ ↦ InnerProductSpace.harmonicAt_const 0) hu_inf
        (HolderPotential.isHarmonicAtInfinity_zero n) hu_bdry
    have huShell_zero : uShell = 0 := by
      apply HolderPotential.HarmonicClosureC1Holder.ext; intro z
      rw [HolderPotential.HarmonicClosureC1Holder.zero_apply]
      exact eq_const_on_closure_of_eqOn uShell Subset.rfl (fun y hy ↦ by
        rw [hu_eq_sh ⟨y, subset_closure hy⟩]; exact hu_zero fun ho ↦ hy.2
            (subset_closure ho)) z.property
    have hnd_wPlus : ∀ z : frontier Ω,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) z =
          ∑ V : IntComp, b V *
            HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh (H_V V)
              ⟨z.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
                Set.mem_union_right _ z.property⟩ := fun z ↦ by
      have h0 := congrArg (fun f : TauCeti.HolderSpace α (frontier (ball 0 R \ closure Ω)) ℝ ↦
        f ⟨z.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain hBRc1 hΩc1 hcl).symm ▸
          Set.mem_union_right _ z.property⟩)
        (congrArg (HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh) huShell_zero)
      rw [map_zero, TauCeti.HolderSpace.zero_apply] at h0; dsimp [uShell] at h0
      simp only [map_add, map_sum, map_smul, TauCeti.HolderSpace.add_apply,
        TauCeti.HolderSpace.sum_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul] at h0
      linarith [(hwMinus μ).2 z]
    have hb_zero : ∀ W : IntComp, b W = 0 := fun W ↦ by
      have hW_sub : W.val ⊆ Ω := by rw [hVeq W]; exact connectedComponentIn_subset _ _
      have hW_open : IsOpen W.val := by rw [hVeq W]; exact hΩ.isOpen.connectedComponentIn
      have hW_dom := (hV_props W).1; rw [← hVeq W] at hW_dom
      let wW := HolderPotential.HarmonicClosureC1Holder.restrictCLM hW_open hW_sub (wPlus μ)
      have hW_fr : frontier W.val ⊆ frontier Ω := by rw [hVeq W]; exact (hV_props W).2.2.1
      have hW_norm (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ frontier W.val) :
          TauCeti.PDE.c1OutwardNormal hn₀ W.val y = TauCeti.PDE.c1OutwardNormal hn₀ Ω y := by
        rw [hVeq W]; exact (hV_props W).2.2.2.1 y (hVeq W ▸ hy)
      refine eq_zero_of_normalDeriv_eq_sum_fundamental hn hα₀ hα₁ hW_dom wW qV W (hqV_mem W)
        (fun V hVW hqcl ↦ by
          rw [closure_eq_self_union_frontier] at hqcl
          rcases hqcl with hqW | hq_fr
          · apply hVW; apply Subtype.ext; rw [hVeq V, hVeq W]
            exact (connectedComponentIn_eq (hVeq W ▸ hqW)).symm
          · exact hqV_not_fr V (hW_fr hq_fr))
        (fun V hq ↦ hqV_not_fr V (hW_fr hq)) b (fun y hy ↦ ?_)
      have hy_Ω : y ∈ frontier Ω := hW_fr hy
      rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
        restrictCLM_gradHolder hW_open hW_sub (wPlus μ), hW_norm y hy,
        ← HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply hΩ (wPlus μ) ⟨y, hy_Ω⟩,
        hnd_wPlus ⟨y, hy_Ω⟩, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun V _ ↦ by
        rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply, hH_grad V,
          HolderPotential.c1OutwardNormal_sdiff_closure_inner hBRc1 hΩc1 hcl hy_Ω,
          ContinuousLinearMap.map_neg, mul_neg]
    have hwM_zero : wMinusShell μ = 0 := by
      have hsum0 : ∑ V : IntComp, b V • H_V V = 0 :=
        Finset.sum_eq_zero fun V _ ↦ by rw [hb_zero V, zero_smul]
      simpa [uShell, hsum0] using huShell_zero
    have hnd_wPlus_zero : ∀ z : frontier Ω,
        HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) z = 0 := fun z ↦ by
      rw [hnd_wPlus z]; exact Finset.sum_eq_zero fun V _ ↦ by rw [hb_zero V, zero_mul]
    have h_int_comp : ∀ (W : IntComp) (z : frontier Ω), z.val ∈ frontier W.val → μ z = 0 := by
      intro W z hzW
      have hW_sub : W.val ⊆ Ω := by rw [hVeq W]; exact connectedComponentIn_subset _ _
      have hW_open : IsOpen W.val := by rw [hVeq W]; exact hΩ.isOpen.connectedComponentIn
      have hW_dom := (hV_props W).1; rw [← hVeq W] at hW_dom
      have hW_conn : IsPreconnected W.val := by
          rw [hVeq W]; exact isPreconnected_connectedComponentIn
      let wW := HolderPotential.HarmonicClosureC1Holder.restrictCLM hW_open hW_sub (wPlus μ)
      have hW_fr : frontier W.val ⊆ frontier Ω := by rw [hVeq W]; exact (hV_props W).2.2.1
      have hnd_wW : HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hW_dom wW = 0 := by
        apply TauCeti.HolderSpace.ext; intro y
        have hW_norm_y :=
            (hV_props W).2.2.2.1 y.val (hVeq W ▸ y.property); rw [← hVeq W] at hW_norm_y
        rw [HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply,
          restrictCLM_gradHolder hW_open hW_sub (wPlus μ), hW_norm_y,
          ← HolderPotential.HarmonicClosureC1Holder.normalDerivCLM_apply
            hΩ (wPlus μ) ⟨y.val, hW_fr y.property⟩,
          hnd_wPlus_zero ⟨y.val, hW_fr y.property⟩, TauCeti.HolderSpace.zero_apply]
      obtain ⟨c, hc⟩ := harmonicClosureC1Holder_eq_const_of_normalDeriv_eq_zero hW_dom hW_conn wW
        hnd_wW
      have hμ_const : ∀ z' : frontier W.val, μ ⟨z'.val, hW_fr z'.property⟩ = c := fun z' ↦ by
        have hz'_Ω := hW_fr z'.property; have hz'_sh :=
            frontier_subset_closure_sdiff_closure hΩ hcl hz'_Ω
        have hwP_val : wPlus μ ⟨z'.val, frontier_subset_closure hz'_Ω⟩ = c := by
          simpa [wW, HolderPotential.HarmonicClosureC1Holder.restrictCLM_apply] using
            hc ⟨z'.val, frontier_subset_closure z'.property⟩
        have hwM_val : wMinusShell μ ⟨z'.val, hz'_sh⟩ = 0 := by
          rw [hwM_zero, HolderPotential.HarmonicClosureC1Holder.zero_apply]
        rw [(hwPlus μ ⟨z'.val, frontier_subset_closure hz'_Ω⟩).2 hz'_Ω] at hwP_val
        rw [((hwMinus μ).1 ⟨z'.val, hz'_sh⟩).2 hz'_Ω] at hwM_val; linarith
      have hc0 : c = 0 := eq_zero_of_const_frontierSubsetIntegral_eq_zero
        (hV_props W).1 (hV_props W).2.2.1 μ
        (fun z' ↦ hμ_const ⟨z'.val, by rw [hVeq W]; exact z'.property⟩)
            (by simpa [b, c'_V] using hb_zero W)
      linarith [hμ_const ⟨z.val, hzW⟩]
    apply HolderPotential.BoundaryC1Holder.ext; intro z
    rw [HolderPotential.BoundaryC1Holder.zero_apply]
    obtain ⟨x, hx, hzx⟩ := (disjoint_frontier_connectedComponent_interior hΩ).2 z.val z.property
    exact h_int_comp ⟨connectedComponentIn Ω x, x, hx, rfl⟩ z hzx
  have hFred := isFredholm_halfId_add_smul_adjointDoubleLayerCLM
    (E := HolderPotential.BoundaryC1Holder α Ω) (c := -(2 : ℝ)⁻¹) (τ := 1) (by norm_num) hK_comp
  rw [show (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderPotential.BoundaryC1Holder α Ω) +
      (1 : ℝ) • K_pert) = T_minus from by rw [one_smul]] at hFred
  obtain ⟨T_inv, hT_inv⟩ := hFred.1.isInvertible_of_injective_of_index_eq_zero hT_inj hFred.2
  let μ := T_inv.symm φ
  refine ⟨fun x ↦ HolderPotential.doubleLayerPotential hn₀ Ω
      (HolderPotential.extFrontierFun Ω fun w ↦ μ w) x +
      ∑ V : IntComp, c'_V V μ * HolderPotential.laplaceFundamentalSolution n (x - qV V),
    wMinusShell μ + ∑ V : IntComp, c'_V V μ • H_V V,
    (h_harm_ext μ fun V ↦ c'_V V μ).1, (h_harm_ext μ fun V ↦ c'_V V μ).2,
    fun x hx ↦ by
      rw [HolderPotential.HarmonicClosureC1Holder.add_apply,
        ((hwMinus μ).1 ⟨x, subset_closure hx⟩).1 hx.2, harmonicClosureC1Holder_sum_apply,
        add_right_inj]
      exact Finset.sum_congr rfl fun V _ ↦ by
        rw [HolderPotential.HarmonicClosureC1Holder.smul_apply, smul_eq_mul, hH_val V],
    fun z ↦ by
      rw [hT_bdry μ z, show T_minus μ = T_inv μ by rw [← ContinuousLinearEquiv.coe_coe, hT_inv]]
      exact congrArg (fun f : HolderPotential.BoundaryC1Holder α Ω ↦ f z)
        (T_inv.apply_symm_apply φ)⟩

end InteriorAndExteriorDirichlet

/-! ### Non-Vacuity Witness on the Unit Ball in `ℝ³` -/

example :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    let α : ℝ≥0 := ⟨2⁻¹, by norm_num⟩
    ∃ (uPlus : HolderPotential.HarmonicClosureC1Holder α B)
      (uExt : EuclideanSpace ℝ (Fin 3) → ℝ)
      (uShell : HolderPotential.HarmonicClosureC1Holder α
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closure B)),
      uPlus ≠ 0 ∧
      (∀ z : frontier B, uPlus ⟨z.val, frontier_subset_closure z.property⟩ = 1) ∧
      InnerProductSpace.HarmonicOnNhd uExt (closure B)ᶜ ∧
      HolderPotential.IsHarmonicAtInfinity uExt ∧
      (∀ z : frontier B, uShell ⟨z.val, frontier_subset_closure_sdiff_closure
        (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := (α : ℝ))
          (by norm_num) le_rfl (by change (0 : ℝ) ≤ 2⁻¹; norm_num)
          (by change (2⁻¹ : ℝ) ≤ 1; norm_num) one_pos 0)
        (by rw [closure_ball _ one_ne_zero]; exact closedBall_subset_ball one_lt_two)
        z.property⟩ = 1) := by
  intro B α
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 2⁻¹; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) le_rfl hα₀.le hα₁.le one_pos 0
  have hcl : closure B ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [closure_ball _ one_ne_zero]; exact closedBall_subset_ball one_lt_two
  obtain ⟨uPlus, huPlus⟩ := exists_interior_dirichlet_harmonic (le_refl 3) hα₀ hα₁ hB
    (HolderPotential.BoundaryC1Holder.constCLM 1)
  obtain ⟨uExt, uShell, hu_harm, hu_inf, _, hu_bdry⟩ :=
    exists_exterior_dirichlet_harmonic (le_refl 3) hα₀ hα₁ hB two_pos hcl
      (HolderPotential.BoundaryC1Holder.constCLM 1)
  have hu_ne : uPlus ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : HolderPotential.BoundaryC1Holder α B ↦
      f ⟨EuclideanSpace.single 0 1, by
        rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩) huPlus
    rw [h, map_zero, HolderPotential.BoundaryC1Holder.zero_apply,
      HolderPotential.BoundaryC1Holder.constCLM_apply] at h1
    norm_num at h1
  refine ⟨uPlus, uExt, uShell, hu_ne, fun z ↦ ?_, hu_harm, hu_inf, fun z ↦ ?_⟩
  · rw [← HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM_apply hB uPlus z, huPlus,
      HolderPotential.BoundaryC1Holder.constCLM_apply]
  · rw [hu_bdry z, HolderPotential.BoundaryC1Holder.constCLM_apply]

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
