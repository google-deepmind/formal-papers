/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Unbounded Multiplication Operators on $L^2(\mu, \mathbb{C})$ and $\ell^2(\iota, \mathbb{C})$

Theory of maximal multiplication operators $M_\varphi f = \varphi f$ on $L^2(\mu, \mathbb{C})$ for
an almost everywhere measurable complex multiplier $\varphi : \alpha \to \mathbb{C}$, together with
discrete diagonal operators $D_\Lambda (a_i) = (\Lambda_i a_i)$ on $\ell^2(\iota, \mathbb{C})$ over
an arbitrary index type $\iota$.

For any measure $\mu$ and `AEMeasurable φ μ`, the maximal domain
$\mathcal{D}(M_\varphi) = \{f \in L^2(\mu) \mid \varphi f \in L^2(\mu)\}$ is dense in
$L^2(\mu, \mathbb{C})$, $M_\varphi$ is closed, and its Hilbert-space adjoint is precisely
$M_\varphi^\dagger = M_{\overline{\varphi}}$. Consequently, $M_\varphi$ is self-adjoint whenever
$\varphi$ is almost everywhere real-valued, and under `[SigmaFinite μ]` this condition is also
necessary (`isSelfAdjoint_l2MultOp_iff`). For nonreal $z \in \mathbb{C} \setminus \mathbb{R}$ and
almost everywhere real-valued $\varphi$, the resolvent $(z I - M_\varphi)^{-1}$ is multiplication
by $(z - \varphi)^{-1}$.

On $\ell^2(\iota, \mathbb{C})$ over an arbitrary index type $\iota$ (with no countability or
nonemptiness restriction), the diagonal operator `lpDiagonalOp Λ` is densely defined, closed,
satisfies `(lpDiagonalOp Λ)† = lpDiagonalOp (star ∘ Λ)`, and is self-adjoint if and only if
`∀ i, (Λ i).im = 0`. Combining these results with unitary conjugation (`LinearPMap.conj`)
yields self-adjointness characterizations for unitarily equivalent multiplication and
Hilbert-basis diagonal operators.

## Main declarations

* `MeasureTheory.l2MultOpDomain`, `MeasureTheory.l2MultOp`: maximal domain submodule and
  multiplication operator on `Lp ℂ 2 μ`, with `l2MultOpDomain_def`, `mem_l2MultOpDomain_iff`,
  `l2MultOp_domain`, `l2MultOp_apply_ae`, `l2MultOp_congr_ae`.
* `MeasureTheory.l2MultOp_denseDomain`, `MeasureTheory.l2MultOp_isFormalAdjoint`,
  `MeasureTheory.l2MultOp_isSymmetric`, `MeasureTheory.l2MultOp_adjoint`,
  `MeasureTheory.l2MultOp_isClosed`: density, symmetry, exact adjoint `M_φ† = M_{conj φ}`, and
  closedness for arbitrary measures and `AEMeasurable φ μ`.
* `MeasureTheory.isSelfAdjoint_l2MultOp_of_ae_im_eq_zero`,
  `MeasureTheory.isSelfAdjoint_l2MultOp_ofReal`, `MeasureTheory.isSelfAdjoint_l2MultOp_iff`:
  self-adjointness criteria and sharp `↔` characterization under `[SigmaFinite μ]`.
* `MeasureTheory.l2MultOp_mem_resolventSet`, `MeasureTheory.l2MultOp_resolvent_apply_ae`,
  `MeasureTheory.mem_l2MultOpDomain_inv_sub`, `MeasureTheory.l2MultOp_resolvent_apply`,
  `MeasureTheory.l2MultOp_resolvent_toPMap_top`: off-real resolvent set and resolvent
  multiplication formula.
* `MeasureTheory.lpDiagonalOpDomain`, `MeasureTheory.lpDiagonalOp`: maximal domain submodule and
  diagonal operator on `lp (fun _ : ι ↦ ℂ) 2`, with `lpDiagonalOpDomain_def`,
  `mem_lpDiagonalOpDomain_iff`, `mem_lpDiagonalOpDomain_iff_summable`, `lpDiagonalOp_domain`,
  `lpDiagonalOp_apply`, `lpDiagonalOp_single_mem`, `lpDiagonalOp_single`.
* `MeasureTheory.lpDiagonalOp_denseDomain`, `MeasureTheory.lpDiagonalOp_isFormalAdjoint`,
  `MeasureTheory.lpDiagonalOp_adjoint`, `MeasureTheory.lpDiagonalOp_isClosed`,
  `MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff`,
  `MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal`,
  `MeasureTheory.lpDiagonalOp_mem_resolventSet`, `MeasureTheory.lpDiagonalOp_resolvent_apply`,
  `MeasureTheory.lpDiagonalOp_resolvent_toPMap_top`: full adjoint, self-adjointness, and resolvent
  theory for discrete diagonal operators.
* `MeasureTheory.isSelfAdjoint_unitaryConj_l2MultOp_iff`,
  `MeasureTheory.isSelfAdjoint_unitaryConj_l2MultOp_ofReal`,
  `MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_iff`,
  `MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal`,
  `MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff`: unitary-conjugation and
  Hilbert-basis diagonalization transfers.
* `MeasureTheory.isSelfAdjoint_l2MultOp_position_real`,
  `MeasureTheory.not_isSelfAdjoint_l2MultOp_I_mul_real`,
  `MeasureTheory.isSelfAdjoint_lpDiagonalOp_nat`,
  `MeasureTheory.not_isSelfAdjoint_lpDiagonalOp_pair`: nontrivial positive and negative witnesses.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII, Proposition 1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Section 1.5.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Section 4.1.
* Dorin Ervin Dutkay, Palle E. T. Jorgensen, *The momentum operator on a union of intervals and
  the Fuglede conjecture*, arXiv:2301.11377 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace MeasureTheory

/-! ### 1. General $L^2(\mu, \mathbb{C})$ Multiplication Operators -/

section L2Multiplication

variable {α : Type*} [MeasurableSpace α]

/-- The maximal domain of the multiplication operator by `φ : α → ℂ` on `Lp ℂ 2 μ`, consisting of
those `f ∈ Lp ℂ 2 μ` for which `x ↦ φ x * f x` lies in `L²(μ)`. -/
def l2MultOpDomain (μ : Measure α) (φ : α → ℂ) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f : Lp ℂ 2 μ | MemLp (fun x ↦ φ x * f x) 2 μ}
  zero_mem' := by
    refine (MemLp.zero (p := 2) (μ := μ) (ε := ℂ)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    change (0 : ℂ) = φ x * (0 : Lp ℂ 2 μ) x
    rw [hx, Pi.zero_apply, mul_zero]
  add_mem' {f g} hf hg := by
    refine (hf.add hg).ae_eq ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    change φ x * f x + φ x * g x = φ x * (f + g) x
    rw [hx, Pi.add_apply, mul_add]
  smul_mem' c {f} hf := by
    refine (hf.const_smul c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    change c * (φ x * f x) = φ x * (c • f) x
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

theorem l2MultOpDomain_def (μ : Measure α) (φ : α → ℂ) :
    (l2MultOpDomain μ φ : Set (Lp ℂ 2 μ)) = {f : Lp ℂ 2 μ | MemLp (fun x ↦ φ x * f x) 2 μ} :=
  rfl

@[simp]
theorem mem_l2MultOpDomain_iff (μ : Measure α) (φ : α → ℂ) (f : Lp ℂ 2 μ) :
    f ∈ l2MultOpDomain μ φ ↔ MemLp (fun x ↦ φ x * f x) 2 μ :=
  Iff.rfl

/-- The maximal multiplication operator `M_φ : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ` sending `f` in
`l2MultOpDomain μ φ` to `x ↦ φ x * f x`. -/
def l2MultOp (μ : Measure α) (φ : α → ℂ) : (Lp ℂ 2 μ) →ₗ.[ℂ] (Lp ℂ 2 μ) where
  domain := l2MultOpDomain μ φ
  toFun :=
    { toFun := fun f ↦ f.property.toLp (fun x ↦ φ x * (f : Lp ℂ 2 μ) x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(f + g).property.coeFn_toLp,
          Lp.coeFn_add (f.property.toLp _) (g.property.toLp _), f.property.coeFn_toLp,
          g.property.coeFn_toLp, Lp.coeFn_add (f : Lp ℂ 2 μ) (g : Lp ℂ 2 μ)]
          with x hfg hadd hf hg hcoe
        simp only [Submodule.coe_add, Pi.add_apply] at hfg hadd hcoe ⊢
        rw [hfg, hadd, hf, hg, hcoe, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(c • f).property.coeFn_toLp, Lp.coeFn_smul c (f.property.toLp _),
          f.property.coeFn_toLp, Lp.coeFn_smul c (f : Lp ℂ 2 μ)] with x hcf hsmul hf hcoe
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
          at hcf hsmul hcoe ⊢
        rw [hcf, hsmul, hf, hcoe]
        ring }

@[simp]
theorem l2MultOp_domain (μ : Measure α) (φ : α → ℂ) :
    (l2MultOp μ φ).domain = l2MultOpDomain μ φ :=
  rfl

/-- Pointwise almost-everywhere action of `l2MultOp μ φ`. -/
theorem l2MultOp_apply_ae (μ : Measure α) (φ : α → ℂ) (f : (l2MultOp μ φ).domain) :
    (l2MultOp μ φ f : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ φ x * (f : Lp ℂ 2 μ) x :=
  f.property.coeFn_toLp

/-- Almost everywhere equal multipliers define the same `L²` multiplication operator. -/
theorem l2MultOp_congr_ae {μ : Measure α} {φ ψ : α → ℂ} (h : φ =ᵐ[μ] ψ) :
    l2MultOp μ φ = l2MultOp μ ψ := by
  have hdom : (l2MultOp μ φ).domain = (l2MultOp μ ψ).domain := by
    ext f
    simp only [l2MultOp_domain, mem_l2MultOpDomain_iff]
    exact memLp_congr_ae (h.mono fun x hx ↦ congrArg (· * f x) hx)
  refine LinearPMap.ext hdom fun f hf hf' ↦ ?_
  apply Lp.ext
  filter_upwards [l2MultOp_apply_ae μ φ ⟨f, hf⟩, l2MultOp_apply_ae μ ψ ⟨f, hf'⟩, h]
    with x h1 h2 hφψ
  rw [h1, h2, hφψ]

/-- If `φ` is almost everywhere measurable and almost everywhere bounded in norm by `C`, then
every `f ∈ Lp ℂ 2 μ` lies in the domain of `l2MultOp μ φ`. -/
theorem mem_l2MultOpDomain_of_ae_norm_le {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℂ 2 μ) :
    f ∈ l2MultOpDomain μ φ := by
  rw [mem_l2MultOpDomain_iff]
  refine (Lp.memLp f).of_le_mul (c := C)
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hC] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- For an almost everywhere measurable multiplier `φ`, multiplying by `star ∘ φ` has the same
maximal domain as multiplying by `φ`. -/
theorem l2MultOpDomain_star_comp {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ) :
    l2MultOpDomain μ (star ∘ φ) = l2MultOpDomain μ φ := by
  ext f
  simp only [mem_l2MultOpDomain_iff, Function.comp_apply]
  constructor
  · intro hf
    refine hf.mono (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Eventually.of_forall fun x ↦ by simp
  · intro hf
    have hstar : AEMeasurable (fun x ↦ star (φ x)) μ :=
      continuous_star.measurable.comp_aemeasurable hφ
    refine hf.mono (hstar.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    exact Eventually.of_forall fun x ↦ by simp

private theorem indicator_mem_l2MultOpDomain {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (n : ℕ) (f : Lp ℂ 2 μ) :
    ((Lp.memLp f).indicator
        (measurableSet_le hφ.measurable_mk.norm measurable_const).nullMeasurableSet).toLp
        ({x | ‖hφ.mk φ x‖ ≤ n}.indicator f) ∈ l2MultOpDomain μ φ := by
  set s : Set α := {x | ‖hφ.mk φ x‖ ≤ n}
  have hs : MeasurableSet s := measurableSet_le hφ.measurable_mk.norm measurable_const
  have hmem : MemLp (s.indicator f) 2 μ := (Lp.memLp f).indicator hs.nullMeasurableSet
  rw [mem_l2MultOpDomain_iff]
  have haux : MemLp (fun x ↦ hφ.mk φ x * s.indicator f x) 2 μ := by
    refine (Lp.memLp f).of_le_mul (c := (n : ℝ))
      (hφ.measurable_mk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).indicator hs))
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · simp only [indicator_of_notMem hx, mul_zero, norm_zero]
      positivity
  refine haux.ae_eq ?_
  filter_upwards [hφ.ae_eq_mk, hmem.coeFn_toLp] with x hφx hto
  rw [hφx, hto]

/-- **Density of the maximal multiplication domain.** For any measure `μ` and any almost everywhere
measurable multiplier `φ : α → ℂ`, the domain of `l2MultOp μ φ` is dense in `Lp ℂ 2 μ`. -/
theorem l2MultOp_denseDomain {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ) :
    Dense ((l2MultOp μ φ).domain : Set (Lp ℂ 2 μ)) := by
  intro f
  let s : ℕ → Set α := fun n ↦ {x | ‖hφ.mk φ x‖ ≤ n}
  have hs : ∀ n, MeasurableSet (s n) := fun n ↦
    measurableSet_le hφ.measurable_mk.norm measurable_const
  let fn : ℕ → Lp ℂ 2 μ :=
    fun n ↦ ((Lp.memLp f).indicator (hs n).nullMeasurableSet).toLp ((s n).indicator f)
  have hfn_mem : ∀ n, fn n ∈ ((l2MultOp μ φ).domain : Set (Lp ℂ 2 μ)) := fun n ↦
    indicator_mem_l2MultOpDomain hφ n f
  refine mem_closure_of_tendsto (f := fn) (b := atTop) ?_ (Eventually.of_forall hfn_mem)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fn f).mpr
  have hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((s n).indicator (f : α → ℂ) - (f : α → ℂ)) 2 μ)
      atTop (𝓝 0) := by
    apply TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (Eventually.of_forall fun n ↦ (Lp.aestronglyMeasurable f).indicator (hs n))
      (Lp.memLp f) (C := 1)
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_
      simp only [ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ s n
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖hφ.mk φ x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ s n := hN.trans (Nat.cast_le.mpr hn)
      exact (indicator_of_mem hx (f : α → ℂ)).symm
  refine hlim.congr fun n ↦ eLpNorm_congr_ae ?_
  exact (((Lp.memLp f).indicator (hs n).nullMeasurableSet).coeFn_toLp.sub EventuallyEq.rfl).symm

/-- Multiplication by `star ∘ φ` is a formal adjoint of multiplication by `φ` on `Lp ℂ 2 μ`. -/
theorem l2MultOp_isFormalAdjoint (μ : Measure α) (φ : α → ℂ) :
    (l2MultOp μ φ).IsFormalAdjoint (l2MultOp μ (star ∘ φ)) := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [l2MultOp_apply_ae μ φ f, l2MultOp_apply_ae μ (star ∘ φ) g] with x hf hg
  rw [hf, hg, Function.comp_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    starRingEnd_apply]
  ring

/-- If `φ` is almost everywhere real-valued, then `l2MultOp μ φ` is symmetric (formally
self-adjoint). -/
theorem l2MultOp_isSymmetric {μ : Measure α} {φ : α → ℂ} (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) :
    (l2MultOp μ φ).IsFormalAdjoint (l2MultOp μ φ) := by
  have hstar : star ∘ φ =ᵐ[μ] φ :=
    hreal.mono fun x hx ↦ by simpa [Function.comp_apply] using Complex.conj_eq_iff_im.mpr hx
  simpa only [l2MultOp_congr_ae hstar] using l2MultOp_isFormalAdjoint μ φ

/-- **Exact adjoint of an $L^2$ multiplication operator.** For any measure `μ` and any almost
everywhere measurable multiplier `φ : α → ℂ`, `(l2MultOp μ φ)† = l2MultOp μ (star ∘ φ)`. -/
theorem l2MultOp_adjoint {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ) :
    (l2MultOp μ φ)† = l2MultOp μ (star ∘ φ) := by
  have hdense := l2MultOp_denseDomain hφ
  have hle : l2MultOp μ (star ∘ φ) ≤ (l2MultOp μ φ)† :=
    (l2MultOp_isFormalAdjoint μ φ).le_adjoint hdense
  refine le_antisymm ?_ hle
  refine LinearPMap.le_of_eqLocus_ge fun g hg ↦ ?_
  set h : Lp ℂ 2 μ := (l2MultOp μ φ)† ⟨g, hg⟩
  have hpoint : ∀ n : ℕ,
      ∀ᵐ x ∂μ, ‖hφ.mk φ x‖ ≤ n → h x = star (φ x) * g x := by
    intro n
    set s : Set α := {x | ‖hφ.mk φ x‖ ≤ n}
    have hs : MeasurableSet s := measurableSet_le hφ.measurable_mk.norm measurable_const
    have hh_mem : MemLp (s.indicator h) 2 μ := (Lp.memLp h).indicator hs.nullMeasurableSet
    have hk_mem : MemLp (s.indicator (fun x ↦ star (φ x) * g x)) 2 μ := by
      have hk_aux : MemLp (fun x ↦ star (hφ.mk φ x) * s.indicator g x) 2 μ := by
        refine (Lp.memLp g).of_le_mul (c := (n : ℝ))
          ((continuous_star.measurable.comp hφ.measurable_mk).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable g).indicator hs))
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        · simp only [indicator_of_notMem hx, mul_zero, norm_zero]
          positivity
      refine hk_aux.ae_eq ?_
      filter_upwards [hφ.ae_eq_mk] with x hφx
      by_cases hx : x ∈ s <;> simp [hx, hφx]
    set hn : Lp ℂ 2 μ := hh_mem.toLp (s.indicator h)
    set kn : Lp ℂ 2 μ := hk_mem.toLp (s.indicator (fun x ↦ star (φ x) * g x))
    have heq : hn = kn := by
      refine ext_inner_right ℂ fun u ↦ ?_
      have hu_mem : MemLp (s.indicator u) 2 μ := (Lp.memLp u).indicator hs.nullMeasurableSet
      set un : Lp ℂ 2 μ := hu_mem.toLp (s.indicator u)
      have hun_dom : un ∈ (l2MultOp μ φ).domain := indicator_mem_l2MultOpDomain hφ n u
      have h1 : ⟪hn, u⟫_ℂ = ⟪h, un⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hh_mem.coeFn_toLp, hu_mem.coeFn_toLp] with x hhx hux
        rw [hhx, hux]
        by_cases hx : x ∈ s <;> simp [hx]
      have h2 : ⟪h, un⟫_ℂ = ⟪g, l2MultOp μ φ ⟨un, hun_dom⟩⟫_ℂ :=
        LinearPMap.adjoint_isFormalAdjoint hdense ⟨g, hg⟩ ⟨un, hun_dom⟩
      have h3 : ⟪g, l2MultOp μ φ ⟨un, hun_dom⟩⟫_ℂ = ⟪kn, u⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [l2MultOp_apply_ae μ φ ⟨un, hun_dom⟩, hu_mem.coeFn_toLp,
          hk_mem.coeFn_toLp] with x hMx hux hkx
        rw [hMx, hux, hkx]
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, indicator_of_mem hx, RCLike.inner_apply, RCLike.inner_apply,
            map_mul]
          simp only [starRingEnd_apply, star_star]
          ring
        · simp [indicator_of_notMem hx]
      exact h1.trans (h2.trans h3)
    have hae : s.indicator h =ᵐ[μ] s.indicator (fun x ↦ star (φ x) * g x) :=
      hh_mem.coeFn_toLp.symm.trans ((Lp.ext_iff.mp heq).trans hk_mem.coeFn_toLp)
    filter_upwards [hae] with x hx hxn
    have hxs : x ∈ s := hxn
    simpa only [indicator_of_mem hxs] using hx
  have hEq_ae : h =ᵐ[μ] fun x ↦ star (φ x) * g x := by
    filter_upwards [ae_all_iff.mpr hpoint] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖hφ.mk φ x‖
    exact hx n hn
  have hg_star : g ∈ (l2MultOp μ (star ∘ φ)).domain := by
    rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
    exact (Lp.memLp h).ae_eq hEq_ae
  refine ⟨hg, hg_star, ?_⟩
  apply Lp.ext
  exact hEq_ae.trans (l2MultOp_apply_ae μ (star ∘ φ) ⟨g, hg_star⟩).symm

/-- **Closedness of $L^2$ multiplication operators.** For any measure `μ` and any almost everywhere
measurable multiplier `φ : α → ℂ`, `l2MultOp μ φ` is a closed operator. -/
theorem l2MultOp_isClosed {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ) :
    (l2MultOp μ φ).IsClosed := by
  have hφ_star : AEMeasurable (star ∘ φ) μ := continuous_star.measurable.comp_aemeasurable hφ
  have hadj : (l2MultOp μ (star ∘ φ))† = l2MultOp μ φ := by
    rw [l2MultOp_adjoint hφ_star]
    congr 1
    ext x
    simp
  exact hadj ▸ LinearPMap.adjoint_isClosed (l2MultOp_denseDomain hφ_star)

/-- If `φ : α → ℂ` is almost everywhere measurable and almost everywhere real-valued, then
`l2MultOp μ φ` is self-adjoint (without requiring `σ`-finiteness of `μ`). -/
theorem isSelfAdjoint_l2MultOp_of_ae_im_eq_zero {μ : Measure α} {φ : α → ℂ}
    (hφ : AEMeasurable φ μ) (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) :
    IsSelfAdjoint (l2MultOp μ φ) := by
  rw [LinearPMap.isSelfAdjoint_def, l2MultOp_adjoint hφ]
  exact l2MultOp_congr_ae (hreal.mono fun x hx ↦ by
    simpa [Function.comp_apply] using Complex.conj_eq_iff_im.mpr hx)

/-- Multiplication by any almost everywhere measurable real-valued function `φ : α → ℝ` is
self-adjoint on `Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_l2MultOp_ofReal {μ : Measure α} {φ : α → ℝ} (hφ : AEMeasurable φ μ) :
    IsSelfAdjoint (l2MultOp μ (fun x ↦ (φ x : ℂ))) :=
  isSelfAdjoint_l2MultOp_of_ae_im_eq_zero
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hφ)
    (Eventually.of_forall fun _ ↦ Complex.ofReal_im _)

/-- **Self-adjointness characterization for $L^2$ multiplication operators.** On a `σ`-finite
measure space `(α, μ)`, for an almost everywhere measurable multiplier `φ : α → ℂ`,
`l2MultOp μ φ` is self-adjoint if and only if `φ` is almost everywhere real-valued. -/
theorem isSelfAdjoint_l2MultOp_iff {μ : Measure α} [SigmaFinite μ] {φ : α → ℂ}
    (hφ : AEMeasurable φ μ) :
    IsSelfAdjoint (l2MultOp μ φ) ↔ ∀ᵐ x ∂μ, (φ x).im = 0 := by
  refine ⟨fun hsa ↦ ?_, isSelfAdjoint_l2MultOp_of_ae_im_eq_zero hφ⟩
  have heq : l2MultOp μ (star ∘ φ) = l2MultOp μ φ := by
    rw [← l2MultOp_adjoint hφ]
    exact LinearPMap.isSelfAdjoint_def.mp hsa
  have hpiece : ∀ k n : ℕ, ∀ᵐ x ∂μ, x ∈ spanningSets μ k ∧ ‖hφ.mk φ x‖ ≤ n → (φ x).im = 0 := by
    intro k n
    set E : Set α := spanningSets μ k ∩ {x | ‖hφ.mk φ x‖ ≤ n}
    have hE_meas : MeasurableSet E :=
      (measurableSet_spanningSets μ k).inter
        (measurableSet_le hφ.measurable_mk.norm measurable_const)
    have hE_fin : μ E ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)).ne
    set f : Lp ℂ 2 μ := indicatorConstLp 2 hE_meas hE_fin (1 : ℂ)
    have hf_ae : (f : α → ℂ) =ᵐ[μ] E.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have hf_dom : f ∈ (l2MultOp μ φ).domain := by
      rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
      have hf_aux : MemLp (fun x ↦ hφ.mk φ x * E.indicator (fun _ ↦ (1 : ℂ)) x) 2 μ := by
        refine (Lp.memLp f).of_le_mul (c := (n : ℝ))
          (hφ.measurable_mk.aestronglyMeasurable.mul
            (aestronglyMeasurable_const.indicator hE_meas)) ?_
        filter_upwards [hf_ae] with x hfx
        rw [hfx]
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, norm_mul]
          exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
        · simp only [indicator_of_notMem hx, mul_zero, norm_zero]
          positivity
      refine hf_aux.ae_eq ?_
      filter_upwards [hφ.ae_eq_mk, hf_ae] with x hφx hfx
      rw [hφx, hfx]
    have hf_star : f ∈ (l2MultOp μ (star ∘ φ)).domain := by
      rwa [l2MultOp_domain, l2MultOpDomain_star_comp hφ]
    have hval : l2MultOp μ (star ∘ φ) ⟨f, hf_star⟩ = l2MultOp μ φ ⟨f, hf_dom⟩ :=
      heq.le.2 rfl
    filter_upwards [Lp.ext_iff.mp hval, l2MultOp_apply_ae μ (star ∘ φ) ⟨f, hf_star⟩,
      l2MultOp_apply_ae μ φ ⟨f, hf_dom⟩, hf_ae] with x h1 h2 h3 hfx
    intro hx
    have hxE : x ∈ E := hx
    have hmul : star (φ x) * f x = φ x * f x := h2.symm.trans (h1.trans h3)
    have hfx1 : f x = 1 := by rw [hfx, indicator_of_mem hxE]
    rw [hfx1, mul_one, mul_one] at hmul
    exact Complex.conj_eq_iff_im.mp hmul
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hpiece k)] with x hx
  have hx_span : x ∈ ⋃ k, spanningSets μ k := by
    rw [iUnion_spanningSets μ]
    exact mem_univ x
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx_span
  obtain ⟨n, hn⟩ := exists_nat_ge ‖hφ.mk φ x‖
  exact hx k n ⟨hk, hn⟩

/-! #### Resolvent of self-adjoint $L^2$ multiplication operators -/

/-- Every nonreal scalar `z` lies in the resolvent set of a self-adjoint `L²` multiplication
operator. -/
theorem l2MultOp_mem_resolventSet {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (l2MultOp μ φ).continuousResolventSet :=
  (isSelfAdjoint_l2MultOp_of_ae_im_eq_zero hφ hreal).mem_continuousResolventSet_of_im_ne_zero hz

/-- **Resolvent multiplication formula (almost everywhere).** For `z ∈ ℂ \ ℝ` and an almost
everywhere real-valued measurable multiplier `φ`, the resolvent `(z I - M_φ)⁻¹` acts almost
everywhere as multiplication by `(z - φ)⁻¹`. -/
theorem l2MultOp_resolvent_apply_ae {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) {z : ℂ} (hz : z.im ≠ 0) (f : Lp ℂ 2 μ) :
    (l2MultOp μ φ).resolvent z f =ᵐ[μ] fun x ↦ (z - φ x)⁻¹ * f x := by
  have hres := l2MultOp_mem_resolventSet hφ hreal hz
  set r : Lp ℂ 2 μ := (l2MultOp μ φ).resolvent z f
  have hr_dom : r ∈ (l2MultOp μ φ).domain := LinearPMap.resolvent_mem_domain hres f
  have hinv : z • r - l2MultOp μ φ ⟨r, hr_dom⟩ = f :=
    LinearPMap.smul_sub_apply_resolvent hres f
  filter_upwards [Lp.ext_iff.mp hinv, Lp.coeFn_sub (z • r) (l2MultOp μ φ ⟨r, hr_dom⟩),
    Lp.coeFn_smul z r, l2MultOp_apply_ae μ φ ⟨r, hr_dom⟩, hreal] with x h1 hsub hsmul hM hφx
  have hne : z - φ x ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, hφx, sub_zero, Complex.zero_im] at him
    exact hz him
  have heq : (z - φ x) * r x = f x := by
    have h2 : z * r x - φ x * r x = f x := by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsub, hsmul, hM] using h1
    rw [sub_mul]
    exact h2
  calc
    r x = (z - φ x)⁻¹ * ((z - φ x) * r x) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (z - φ x)⁻¹ * f x := by rw [heq]

/-- For `z ∈ ℂ \ ℝ` and an almost everywhere real-valued measurable multiplier `φ`, every
`f ∈ Lp ℂ 2 μ` lies in the domain of `l2MultOp μ (fun x ↦ (z - φ x)⁻¹)`. -/
theorem mem_l2MultOpDomain_inv_sub {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) {z : ℂ} (hz : z.im ≠ 0) (f : Lp ℂ 2 μ) :
    f ∈ (l2MultOp μ (fun x ↦ (z - φ x)⁻¹)).domain := by
  rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
  exact (Lp.memLp ((l2MultOp μ φ).resolvent z f)).ae_eq (l2MultOp_resolvent_apply_ae hφ hreal hz f)

/-- The resolvent of `l2MultOp μ φ` at `z ∈ ℂ \ ℝ` agrees with `l2MultOp μ (fun x ↦ (z - φ x)⁻¹)`.
-/
theorem l2MultOp_resolvent_apply {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) {z : ℂ} (hz : z.im ≠ 0) (f : Lp ℂ 2 μ) :
    (l2MultOp μ φ).resolvent z f =
      l2MultOp μ (fun x ↦ (z - φ x)⁻¹) ⟨f, mem_l2MultOpDomain_inv_sub hφ hreal hz f⟩ := by
  apply Lp.ext
  exact (l2MultOp_resolvent_apply_ae hφ hreal hz f).trans
    (l2MultOp_apply_ae μ (fun x ↦ (z - φ x)⁻¹) ⟨f, mem_l2MultOpDomain_inv_sub hφ hreal hz f⟩).symm

/-- Viewed as an everywhere-defined partial linear map, `(l2MultOp μ φ).resolvent z` equals
`l2MultOp μ (fun x ↦ (z - φ x)⁻¹)`. -/
theorem l2MultOp_resolvent_toPMap_top {μ : Measure α} {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (hreal : ∀ᵐ x ∂μ, (φ x).im = 0) {z : ℂ} (hz : z.im ≠ 0) :
    (((l2MultOp μ φ).resolvent z : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).toPMap ⊤) =
      l2MultOp μ (fun x ↦ (z - φ x)⁻¹) := by
  have hdom : (⊤ : Submodule ℂ (Lp ℂ 2 μ)) = (l2MultOp μ (fun x ↦ (z - φ x)⁻¹)).domain := by
    ext f
    simp only [Submodule.mem_top, true_iff]
    exact mem_l2MultOpDomain_inv_sub hφ hreal hz f
  refine LinearPMap.ext hdom fun f _ hf' ↦ ?_
  exact l2MultOp_resolvent_apply hφ hreal hz f

end L2Multiplication

/-! ### 2. Discrete Diagonal Operators on $\ell^2(\iota, \mathbb{C})$ -/

section LpDiagonal

variable {ι : Type*}

/-- The maximal domain of the diagonal operator with entries `Λ : ι → ℂ` on
`lp (fun _ : ι ↦ ℂ) 2`, consisting of sequences `a ∈ ℓ²(ι)` with `(Λ i * a i) ∈ ℓ²(ι)`. -/
def lpDiagonalOpDomain (Λ : ι → ℂ) : Submodule ℂ (lp (fun _ : ι ↦ ℂ) 2) where
  carrier := {f : lp (fun _ : ι ↦ ℂ) 2 | Memℓp (fun i ↦ Λ i * f i) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 : (fun i ↦ Λ i * (0 : lp (fun _ : ι ↦ ℂ) 2) i) =
        ((0 : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) := by
      ext i
      simp
    rw [h0]
    exact lp.memℓp 0
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    have hadd : (fun i ↦ Λ i * (f + g) i) = (fun i ↦ Λ i * f i) + fun i ↦ Λ i * g i := by
      ext i
      simp [mul_add]
    rw [hadd]
    exact hf.add hg
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    have hsmul : (fun i ↦ Λ i * (c • f) i) = fun i ↦ c • (Λ i * f i) := by
      ext i
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    exact hf.const_smul c

theorem lpDiagonalOpDomain_def (Λ : ι → ℂ) :
    (lpDiagonalOpDomain Λ : Set (lp (fun _ : ι ↦ ℂ) 2)) =
      {f : lp (fun _ : ι ↦ ℂ) 2 | Memℓp (fun i ↦ Λ i * f i) 2} :=
  rfl

@[simp]
theorem mem_lpDiagonalOpDomain_iff (Λ : ι → ℂ) (f : lp (fun _ : ι ↦ ℂ) 2) :
    f ∈ lpDiagonalOpDomain Λ ↔ Memℓp (fun i ↦ Λ i * f i) 2 :=
  Iff.rfl

/-- Equivalent summability form of membership in `lpDiagonalOpDomain Λ`:
`f ∈ D(D_Λ) ↔ Summable (fun i ↦ ‖Λ i‖ ^ 2 * ‖f i‖ ^ 2)`. -/
theorem mem_lpDiagonalOpDomain_iff_summable (Λ : ι → ℂ) (f : lp (fun _ : ι ↦ ℂ) 2) :
    f ∈ lpDiagonalOpDomain Λ ↔ Summable (fun i ↦ ‖Λ i‖ ^ 2 * ‖f i‖ ^ 2) := by
  rw [mem_lpDiagonalOpDomain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]

/-- The maximal diagonal operator `D_Λ : lp (fun _ : ι ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) 2`
acting coordinatewise by `(D_Λ f) i = Λ i * f i` over an arbitrary index type `ι`. -/
def lpDiagonalOp (Λ : ι → ℂ) :
    (lp (fun _ : ι ↦ ℂ) 2) →ₗ.[ℂ] (lp (fun _ : ι ↦ ℂ) 2) where
  domain := lpDiagonalOpDomain Λ
  toFun :=
    { toFun := fun f ↦ ⟨fun i ↦ Λ i * (f : lp (fun _ : ι ↦ ℂ) 2) i, f.property⟩
      map_add' := fun f g ↦ by
        ext i
        change Λ i * ((f : lp (fun _ : ι ↦ ℂ) 2) i + (g : lp (fun _ : ι ↦ ℂ) 2) i) =
          Λ i * (f : lp (fun _ : ι ↦ ℂ) 2) i + Λ i * (g : lp (fun _ : ι ↦ ℂ) 2) i
        rw [mul_add]
      map_smul' := fun c f ↦ by
        ext i
        change Λ i * (c * (f : lp (fun _ : ι ↦ ℂ) 2) i) =
          c * (Λ i * (f : lp (fun _ : ι ↦ ℂ) 2) i)
        ring }

@[simp]
theorem lpDiagonalOp_domain (Λ : ι → ℂ) :
    (lpDiagonalOp Λ).domain = lpDiagonalOpDomain Λ :=
  rfl

@[simp]
theorem lpDiagonalOp_apply (Λ : ι → ℂ) (f : (lpDiagonalOp Λ).domain) (i : ι) :
    lpDiagonalOp Λ f i = Λ i * (f : lp (fun _ : ι ↦ ℂ) 2) i :=
  rfl

/-- Every standard basis vector `lp.single 2 i a` belongs to the domain of `lpDiagonalOp Λ`. -/
theorem lpDiagonalOp_single_mem [DecidableEq ι] (Λ : ι → ℂ) (i : ι) (a : ℂ) :
    lp.single (E := fun _ : ι ↦ ℂ) 2 i a ∈ (lpDiagonalOp Λ).domain := by
  rw [lpDiagonalOp_domain, mem_lpDiagonalOpDomain_iff]
  have heq : (fun j ↦ Λ j * lp.single (E := fun _ : ι ↦ ℂ) 2 i a j) =
      (lp.single (E := fun _ : ι ↦ ℂ) 2 i (Λ i * a) : ι → ℂ) := by
    ext j
    by_cases h : j = i
    · subst h
      simp [lp.single_apply]
    · simp [lp.single_apply, h]
  rw [heq]
  exact lp.memℓp _

/-- Action of `lpDiagonalOp Λ` on a standard basis vector `lp.single 2 i a`. -/
theorem lpDiagonalOp_single [DecidableEq ι] (Λ : ι → ℂ) (i : ι) (a : ℂ) :
    lpDiagonalOp Λ ⟨lp.single (E := fun _ : ι ↦ ℂ) 2 i a, lpDiagonalOp_single_mem Λ i a⟩ =
      Λ i • lp.single (E := fun _ : ι ↦ ℂ) 2 i a := by
  ext j
  rw [lpDiagonalOp_apply]
  by_cases h : j = i
  · subst h
    simp [lp.single_apply]
  · simp [lp.single_apply, h]

/-- **Density of the diagonal operator domain.** For any index type `ι` and any multiplier
`Λ : ι → ℂ`, `(lpDiagonalOp Λ).domain` is dense in `lp (fun _ : ι ↦ ℂ) 2`. -/
theorem lpDiagonalOp_denseDomain (Λ : ι → ℂ) :
    Dense ((lpDiagonalOp Λ).domain : Set (lp (fun _ : ι ↦ ℂ) 2)) := by
  classical
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f)
    (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ lpDiagonalOp_single_mem Λ i (f i)

/-- The diagonal operator `lpDiagonalOp (star ∘ Λ)` is a formal adjoint of `lpDiagonalOp Λ`. -/
theorem lpDiagonalOp_isFormalAdjoint (Λ : ι → ℂ) :
    (lpDiagonalOp Λ).IsFormalAdjoint (lpDiagonalOp (star ∘ Λ)) := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [lpDiagonalOp_apply, lpDiagonalOp_apply, Function.comp_apply, RCLike.inner_apply,
    RCLike.inner_apply, map_mul, starRingEnd_apply]
  ring

/-- **Exact adjoint of a diagonal operator.** Over any index type `ι`,
`(lpDiagonalOp Λ)† = lpDiagonalOp (star ∘ Λ)`. -/
theorem lpDiagonalOp_adjoint (Λ : ι → ℂ) :
    (lpDiagonalOp Λ)† = lpDiagonalOp (star ∘ Λ) := by
  classical
  have hdense := lpDiagonalOp_denseDomain Λ
  refine le_antisymm ?_ ((lpDiagonalOp_isFormalAdjoint Λ).le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun g hg ↦ ?_
  set h : lp (fun _ : ι ↦ ℂ) 2 := (lpDiagonalOp Λ)† ⟨g, hg⟩
  have hcoord : ∀ i : ι, h i = star (Λ i) * g i := by
    intro i
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨g, hg⟩
      ⟨lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ), lpDiagonalOp_single_mem Λ i 1⟩
    rw [lpDiagonalOp_single Λ i 1, inner_smul_right, lp.inner_single_right,
      lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply, one_mul, one_mul] at hpair
    have hconj := congrArg (starRingEnd ℂ) hpair
    simp only [map_mul, starRingEnd_apply, star_star] at hconj
    exact hconj
  have hg_star : g ∈ (lpDiagonalOp (star ∘ Λ)).domain := by
    rw [lpDiagonalOp_domain, mem_lpDiagonalOpDomain_iff]
    have heq : (fun i ↦ (star ∘ Λ) i * g i) = (h : ι → ℂ) := funext fun i ↦ (hcoord i).symm
    rw [heq]
    exact lp.memℓp h
  refine ⟨hg, hg_star, ?_⟩
  ext i
  exact hcoord i

/-- Every diagonal operator `lpDiagonalOp Λ` on `lp (fun _ : ι ↦ ℂ) 2` is closed. -/
theorem lpDiagonalOp_isClosed (Λ : ι → ℂ) : (lpDiagonalOp Λ).IsClosed := by
  have hadj : (lpDiagonalOp (star ∘ Λ))† = lpDiagonalOp Λ := by
    rw [lpDiagonalOp_adjoint]
    congr 1
    ext i
    simp
  exact hadj ▸ LinearPMap.adjoint_isClosed (lpDiagonalOp_denseDomain (star ∘ Λ))

/-- **Self-adjointness characterization for diagonal operators on $\ell^2(\iota, \mathbb{C})$.**
Over an arbitrary index type `ι`, `lpDiagonalOp Λ` is self-adjoint if and only if every diagonal
entry `Λ i` is real. -/
theorem isSelfAdjoint_lpDiagonalOp_iff (Λ : ι → ℂ) :
    IsSelfAdjoint (lpDiagonalOp Λ) ↔ ∀ i, (Λ i).im = 0 := by
  classical
  rw [LinearPMap.isSelfAdjoint_def, lpDiagonalOp_adjoint]
  constructor
  · intro heq i
    have hval :
        lpDiagonalOp (star ∘ Λ) ⟨lp.single 2 i 1, lpDiagonalOp_single_mem (star ∘ Λ) i 1⟩ =
          lpDiagonalOp Λ ⟨lp.single 2 i 1, lpDiagonalOp_single_mem Λ i 1⟩ :=
      heq.le.2 rfl
    have hi := congrArg (fun f : lp (fun _ : ι ↦ ℂ) 2 ↦ f i) hval
    simp only [lpDiagonalOp_apply, Function.comp_apply, lp.single_apply, Pi.single_eq_same,
      mul_one] at hi
    exact Complex.conj_eq_iff_im.mp hi
  · intro hreal
    congr 1
    ext i
    simpa [Function.comp_apply] using Complex.conj_eq_iff_im.mpr (hreal i)

/-- Every real-valued diagonal operator on `lp (fun _ : ι ↦ ℂ) 2` is self-adjoint. -/
theorem isSelfAdjoint_lpDiagonalOp_ofReal (Λ : ι → ℝ) :
    IsSelfAdjoint (lpDiagonalOp (fun i ↦ (Λ i : ℂ))) :=
  (isSelfAdjoint_lpDiagonalOp_iff _).mpr fun _ ↦ Complex.ofReal_im _

/-- Every nonreal scalar `z` lies in the resolvent set of a real-valued diagonal operator. -/
theorem lpDiagonalOp_mem_resolventSet {Λ : ι → ℂ} (hreal : ∀ i, (Λ i).im = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (lpDiagonalOp Λ).continuousResolventSet :=
  ((isSelfAdjoint_lpDiagonalOp_iff Λ).mpr hreal).mem_continuousResolventSet_of_im_ne_zero hz

/-- **Resolvent formula for a diagonal operator.** For `z ∈ ℂ \ ℝ` and real-valued `Λ`, the
resolvent `(z I - D_Λ)⁻¹` acts coordinatewise by `(z - Λ i)⁻¹`. -/
theorem lpDiagonalOp_resolvent_apply {Λ : ι → ℂ} (hreal : ∀ i, (Λ i).im = 0)
    {z : ℂ} (hz : z.im ≠ 0) (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (lpDiagonalOp Λ).resolvent z f i = (z - Λ i)⁻¹ * f i := by
  have hres := lpDiagonalOp_mem_resolventSet hreal hz
  set r : lp (fun _ : ι ↦ ℂ) 2 := (lpDiagonalOp Λ).resolvent z f
  have hinv : z * r i - Λ i * r i = f i := by
    have h0 := congrArg (fun u : lp (fun _ : ι ↦ ℂ) 2 ↦ u i)
      (LinearPMap.smul_sub_apply_resolvent hres f)
    simpa only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      lpDiagonalOp_apply] using h0
  have hne : z - Λ i ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, hreal i, sub_zero, Complex.zero_im] at him
    exact hz him
  have heq : (z - Λ i) * r i = f i := by
    rw [sub_mul]
    exact hinv
  calc
    r i = (z - Λ i)⁻¹ * ((z - Λ i) * r i) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (z - Λ i)⁻¹ * f i := by rw [heq]

/-- Viewed as an everywhere-defined partial linear map, `(lpDiagonalOp Λ).resolvent z` equals
`lpDiagonalOp (fun i ↦ (z - Λ i)⁻¹)`. -/
theorem lpDiagonalOp_resolvent_toPMap_top {Λ : ι → ℂ} (hreal : ∀ i, (Λ i).im = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    (((lpDiagonalOp Λ).resolvent z : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤) =
      lpDiagonalOp (fun i ↦ (z - Λ i)⁻¹) := by
  have hmem : ∀ f : lp (fun _ : ι ↦ ℂ) 2, f ∈ (lpDiagonalOp (fun i ↦ (z - Λ i)⁻¹)).domain := by
    intro f
    rw [lpDiagonalOp_domain, mem_lpDiagonalOpDomain_iff]
    have heq : (fun i ↦ (z - Λ i)⁻¹ * f i) = ((lpDiagonalOp Λ).resolvent z f : ι → ℂ) :=
      funext fun i ↦ (lpDiagonalOp_resolvent_apply hreal hz f i).symm
    rw [heq]
    exact lp.memℓp _
  have hdom : (⊤ : Submodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) =
      (lpDiagonalOp (fun i ↦ (z - Λ i)⁻¹)).domain := by
    ext f
    simp only [Submodule.mem_top, true_iff]
    exact hmem f
  refine LinearPMap.ext hdom fun f _ _ ↦ ?_
  ext i
  change ((lpDiagonalOp Λ).resolvent z f) i = (z - Λ i)⁻¹ * f i
  exact lpDiagonalOp_resolvent_apply hreal hz f i

end LpDiagonal

/-! ### 3. Unitary Equivalence and Hilbert-Basis Diagonalization -/

section UnitaryEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary conjugate of an `L²` multiplication operator on a `σ`-finite measure space is
self-adjoint if and only if the multiplier is almost everywhere real-valued. -/
theorem isSelfAdjoint_unitaryConj_l2MultOp_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {φ : α → ℂ} (hφ : AEMeasurable φ μ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint ((l2MultOp μ φ).conj ((U : Lp ℂ 2 μ ≃L[ℂ] H) : Lp ℂ 2 μ ≃ₗ[ℂ] H)) ↔
      ∀ᵐ x ∂μ, (φ x).im = 0 := by
  rw [LinearPMap.isSelfAdjoint_conj_iff, isSelfAdjoint_l2MultOp_iff hφ]

/-- Any unitary conjugate of a real-valued `L²` multiplication operator is self-adjoint. -/
theorem isSelfAdjoint_unitaryConj_l2MultOp_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ} (hφ : AEMeasurable φ μ) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint ((l2MultOp μ (fun x ↦ (φ x : ℂ))).conj
      ((U : Lp ℂ 2 μ ≃L[ℂ] H) : Lp ℂ 2 μ ≃ₗ[ℂ] H)) :=
  (isSelfAdjoint_l2MultOp_ofReal hφ).conj U

/-- A unitary conjugate of a discrete diagonal operator is self-adjoint if and only if all diagonal
entries are real. -/
theorem isSelfAdjoint_unitaryConj_lpDiagonalOp_iff {ι : Type*} (Λ : ι → ℂ)
    (U : lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint ((lpDiagonalOp Λ).conj
      ((U : lp (fun _ : ι ↦ ℂ) 2 ≃L[ℂ] H) : lp (fun _ : ι ↦ ℂ) 2 ≃ₗ[ℂ] H)) ↔
      ∀ i, (Λ i).im = 0 := by
  rw [LinearPMap.isSelfAdjoint_conj_iff, isSelfAdjoint_lpDiagonalOp_iff]

/-- Any unitary conjugate of a real-valued diagonal operator is self-adjoint. -/
theorem isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal {ι : Type*} (Λ : ι → ℝ)
    (U : lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) :
    IsSelfAdjoint ((lpDiagonalOp (fun i ↦ (Λ i : ℂ))).conj
      ((U : lp (fun _ : ι ↦ ℂ) 2 ≃L[ℂ] H) : lp (fun _ : ι ↦ ℂ) 2 ≃ₗ[ℂ] H)) :=
  (isSelfAdjoint_lpDiagonalOp_ofReal Λ).conj U

/-- A diagonal operator transported to a Hilbert space `H` along a Hilbert basis `b` is
self-adjoint if and only if every eigenvalue `Λ i` is real. -/
theorem isSelfAdjoint_hilbertBasis_diagonalOp_iff {ι : Type*} (b : HilbertBasis ι ℂ H)
    (Λ : ι → ℂ) :
    IsSelfAdjoint ((lpDiagonalOp Λ).conj
      ((b.repr.symm : lp (fun _ : ι ↦ ℂ) 2 ≃L[ℂ] H) : lp (fun _ : ι ↦ ℂ) 2 ≃ₗ[ℂ] H)) ↔
      ∀ i, (Λ i).im = 0 :=
  isSelfAdjoint_unitaryConj_lpDiagonalOp_iff Λ b.repr.symm

end UnitaryEquivalence

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `Lp ℂ 2 volume`: multiplication by the real coordinate `x ↦ (x : ℂ)` on
`L²(ℝ)` (the position operator) is self-adjoint. -/
theorem isSelfAdjoint_l2MultOp_position_real :
    IsSelfAdjoint (l2MultOp (volume : Measure ℝ) (fun x : ℝ ↦ (x : ℂ))) :=
  isSelfAdjoint_l2MultOp_ofReal measurable_id.aemeasurable

/-- Negative witness on `Lp ℂ 2 volume`: multiplication by `x ↦ I * x` on `L²(ℝ)` is not
self-adjoint. -/
theorem not_isSelfAdjoint_l2MultOp_I_mul_real :
    ¬ IsSelfAdjoint (l2MultOp (volume : Measure ℝ) (fun x : ℝ ↦ Complex.I * (x : ℂ))) := by
  have hmeas : AEMeasurable (fun x : ℝ ↦ Complex.I * (x : ℂ)) (volume : Measure ℝ) :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable)).aemeasurable
  rw [isSelfAdjoint_l2MultOp_iff hmeas]
  intro hreal
  have hset : {x : ℝ | ¬ (Complex.I * (x : ℂ)).im = 0} = {x : ℝ | x ≠ 0} := by
    ext x
    simp
  have hzero : (volume : Measure ℝ) {x : ℝ | x ≠ 0} = 0 := by
    rw [← hset]
    exact ae_iff.mp hreal
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | x ≠ 0} := fun x hx ↦ ne_of_gt hx.1
  have hle : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≤ 0 :=
    (measure_mono hsub).trans hzero.le
  rw [Real.volume_Ioo] at hle
  norm_num at hle

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unbounded number operator `n ↦ (n : ℂ)` is
self-adjoint. -/
theorem isSelfAdjoint_lpDiagonalOp_nat :
    IsSelfAdjoint (lpDiagonalOp (fun n : ℕ ↦ (n : ℂ))) :=
  isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ ↦ (n : ℝ))

/-- Negative witness on `lp (fun _ : Fin 2 ↦ ℂ) 2`: the diagonal operator with entries `![I, -I]`
is not self-adjoint. -/
theorem not_isSelfAdjoint_lpDiagonalOp_pair :
    ¬ IsSelfAdjoint (lpDiagonalOp (![Complex.I, -Complex.I] : Fin 2 → ℂ)) := by
  rw [isSelfAdjoint_lpDiagonalOp_iff]
  intro h
  have h0 := h 0
  norm_num at h0

end Witnesses

end MeasureTheory

end
