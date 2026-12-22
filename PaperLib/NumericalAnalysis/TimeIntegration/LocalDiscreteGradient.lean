module

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open-Domain Discrete Gradients on Euclidean Spaces

Localization of discrete gradients and skew-gradient energy preservation to open subsets
$\Omega \subseteq \mathbb{R}^n$ (`Fin n → ℝ`), together with verification that the averaged
vector field, Gonzalez midpoint, and Itoh–Abe coordinate increment constructions are valid
discrete gradients on open convex domains (and open hyperrectangles for Itoh–Abe) whenever
$H \in C^1(\Omega)$, even when $H$ fails to be differentiable on $\partial\Omega$.

## References

* Alexandre Anahory Simoes, David Martín de Diego, Bernhard Maschke, *Discrete gradient methods
  for irreversible port-Hamiltonian systems*, arXiv:2303.08034 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open PaperLib

namespace NumericalAnalysis

open scoped Matrix Topology

section Core

variable {n : ℕ}

/-- A map $\bar{\nabla} H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$ is a discrete
gradient of $H : \mathbb{R}^n \to \mathbb{R}$ on $\Omega \subseteq \mathbb{R}^n$ if its
uncurried restriction to $\Omega \times \Omega$ is continuous, $\bar{\nabla} H(x, x') \cdot
(x' - x) = H(x') - H(x)$ for all $x, x' \in \Omega$, and $\bar{\nabla} H(x, x) = \nabla H(x)$
for all $x \in \Omega$. -/
@[expose] def IsDiscreteGradientOn (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ContinuousOn (Function.uncurry dg) (Ω ×ˢ Ω) ∧
    (∀ x ∈ Ω, ∀ x' ∈ Ω, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
    (∀ x ∈ Ω, dg x x = Dynamics.grad H x)

theorem isDiscreteGradientOn_def (H : (Fin n → ℝ) → ℝ)
    (dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) :
    IsDiscreteGradientOn H dg Ω =
      (ContinuousOn (Function.uncurry dg) (Ω ×ˢ Ω) ∧
        (∀ x ∈ Ω, ∀ x' ∈ Ω, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x ∈ Ω, dg x x = Dynamics.grad H x)) := rfl

@[simp, grind =]
theorem isDiscreteGradientOn_iff {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)} :
    IsDiscreteGradientOn H dg Ω ↔
      ContinuousOn (Function.uncurry dg) (Ω ×ˢ Ω) ∧
        (∀ x ∈ Ω, ∀ x' ∈ Ω, dotProduct (dg x x') (x' - x) = H x' - H x) ∧
        (∀ x ∈ Ω, dg x x = Dynamics.grad H x) := Iff.rfl

/-- Continuity of the uncurried map `(x, x') ↦ dg x x'` on `Ω ×ˢ Ω`. -/
theorem IsDiscreteGradientOn.continuousOn {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hdg : IsDiscreteGradientOn H dg Ω) :
    ContinuousOn (Function.uncurry dg) (Ω ×ˢ Ω) := hdg.1

/-- Discrete mean-value property `dg x x' ⬝ᵥ (x' - x) = H x' - H x` for `x, x' ∈ Ω`. -/
theorem IsDiscreteGradientOn.meanValue {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hdg : IsDiscreteGradientOn H dg Ω) {x x' : Fin n → ℝ} (hx : x ∈ Ω) (hx' : x' ∈ Ω) :
    dotProduct (dg x x') (x' - x) = H x' - H x := hdg.2.1 x hx x' hx'

/-- Diagonal consistency property `dg x x = Dynamics.grad H x` for `x ∈ Ω`. -/
theorem IsDiscreteGradientOn.consistent {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hdg : IsDiscreteGradientOn H dg Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    dg x x = Dynamics.grad H x := hdg.2.2 x hx

/-- Restricting a discrete gradient on `Ω₂` to a subset `Ω₁ ⊆ Ω₂` preserves the property. -/
theorem IsDiscreteGradientOn.mono {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {Ω₁ Ω₂ : Set (Fin n → ℝ)}
    (hsub : Ω₁ ⊆ Ω₂) (hdg : IsDiscreteGradientOn H dg Ω₂) :
    IsDiscreteGradientOn H dg Ω₁ :=
  ⟨hdg.continuousOn.mono (Set.prod_mono hsub hsub),
    fun _ hx _ hx' ↦ hdg.meanValue (hsub hx) (hsub hx'),
    fun _ hx ↦ hdg.consistent (hsub hx)⟩

/-- `IsDiscreteGradientOn H dg Set.univ` is equivalent to global `IsDiscreteGradient H dg`. -/
theorem isDiscreteGradientOn_univ_iff {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} :
    IsDiscreteGradientOn H dg Set.univ ↔ IsDiscreteGradient H dg := by
  rw [isDiscreteGradientOn_iff, isDiscreteGradient_iff, Set.univ_prod_univ, continuousOn_univ]
  simp only [Set.mem_univ, forall_true_left]

/-- Any global discrete gradient is a discrete gradient on every subset `Ω`. -/
theorem IsDiscreteGradient.isDiscreteGradientOn {H : (Fin n → ℝ) → ℝ}
    {dg : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hdg : IsDiscreteGradient H dg) (Ω : Set (Fin n → ℝ)) :
    IsDiscreteGradientOn H dg Ω :=
  (isDiscreteGradientOn_univ_iff.mpr hdg).mono (Set.subset_univ Ω)

/-- Exact energy preservation on a subset `Ω`: whenever `x, x' ∈ Ω`, $\bar{\nabla} H$ is a
discrete gradient of $H$ on $\Omega$, and $\tilde{J}(x, x', h)$ is skew-symmetric, every step
$x' - x = h \, \tilde{J}(x, x', h) \, \bar{\nabla} H(x, x')$ satisfies $H(x') = H(x)$. -/
theorem discreteSkewGradientStep_preserves_hamiltonian_on
    {H : (Fin n → ℝ) → ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (Fin n → ℝ)} {h : ℝ} {x x' : Fin n → ℝ}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω)
    (hdg : IsDiscreteGradientOn H dgH Ω)
    (hJ : (Jtilde x x' h).transpose = -(Jtilde x x' h))
    (hstep : IsDiscreteSkewGradientStep Jtilde dgH h x x') :
    H x' = H x := by
  have hsub : H x' - H x = 0 := by
    rw [← hdg.meanValue hx hx', hstep, dotProduct_smul, smul_eq_mul,
      Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg hJ, mul_zero]
  exact sub_eq_zero.mp hsub

end Core

section Helpers

private lemma differentiableAt_of_contDiffOn_of_isOpen {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 H Ω)
    {z : Fin n → ℝ} (hz : z ∈ Ω) : DifferentiableAt ℝ H z :=
  (hH.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero

private lemma continuousOn_partialDeriv_of_contDiffOn {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 H Ω) (i : Fin n) :
    ContinuousOn (Dynamics.partialDeriv i H) Ω := by
  rw [hΩ.continuousOn_iff]
  intro z hz
  have hfderiv : ContinuousAt (fderiv ℝ H) z :=
    (hH.contDiffAt (hΩ.mem_nhds hz)).continuousAt_fderiv one_ne_zero
  simpa only [Dynamics.partialDeriv_def] using hfderiv.clm_apply continuousAt_const

private lemma continuousOn_grad_of_contDiffOn {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 H Ω) :
    ContinuousOn (Dynamics.grad H) Ω :=
  continuousOn_pi.mpr fun i ↦ continuousOn_partialDeriv_of_contDiffOn hΩ hH i

private lemma hasDerivAt_segment_on {n : ℕ} {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 H Ω)
    {x x' : Fin n → ℝ} {s : ℝ} (hs : (1 - s) • x + s • x' ∈ Ω) :
    HasDerivAt (fun t : ℝ ↦ H ((1 - t) • x + t • x'))
      (dotProduct (Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)) s := by
  have hdiffH := differentiableAt_of_contDiffOn_of_isOpen hΩ hH hs
  have hcurve : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • x') (x' - x) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • x') ((1 : ℝ) • x') s := by
      simpa using (hasDerivAt_id s).smul_const x'
    convert h1.add h2 using 1
    rw [neg_one_smul, one_smul, neg_add_eq_sub]
  have hcomp := hdiffH.hasFDerivAt.comp_hasDerivAt s hcurve
  rwa [Dynamics.fderiv_apply_eq_dotProduct_grad] at hcomp

private lemma exists_compact_cthickening_subset_open {n : ℕ}
    {K₀ Ω : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀) (hΩ : IsOpen Ω) (hsub : K₀ ⊆ Ω) :
    ∃ (ε : ℝ) (K : Set (Fin n → ℝ)),
      0 < ε ∧ IsCompact K ∧ K ⊆ Ω ∧ Metric.thickening ε K₀ ⊆ K := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hK₀.exists_thickening_subset_open hΩ hsub
  let δ : NNReal := ⟨r / 2, by positivity⟩
  refine ⟨δ, Metric.cthickening δ K₀, half_pos hr_pos, hK₀.cthickening, ?_,
    Metric.thickening_subset_cthickening δ K₀⟩
  exact (Metric.cthickening_subset_thickening (show (δ : ℝ) < r from half_lt_self hr_pos) K₀).trans
    hr_sub

private lemma exists_open_rect_thickening {n : ℕ} {U : Type*} [TopologicalSpace U]
    {S : Set U} {g : U → ℝ → Fin n → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (S ×ˢ Set.Icc (0 : ℝ) 1))
    {T : Set (Fin n → ℝ)} (hT : IsOpen T) {u₀ : U} (hu₀ : u₀ ∈ S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hmem : g u₀ s ∈ T) :
    ∃ p : Set U × Set ℝ, IsOpen p.1 ∧ IsOpen p.2 ∧ u₀ ∈ p.1 ∧ s ∈ p.2 ∧
      ∀ u ∈ p.1 ∩ S, ∀ t ∈ p.2 ∩ Set.Icc (0 : ℝ) 1, g u t ∈ T := by
  have hnhds : (Function.uncurry g) ⁻¹' T ∈ nhdsWithin (u₀, s) (S ×ˢ Set.Icc (0 : ℝ) 1) :=
    hg_cont (u₀, s) ⟨hu₀, hs⟩ (hT.mem_nhds hmem)
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := mem_nhdsWithin.mp hnhds
  obtain ⟨Us, Is, hUs_open, hIs_open, hu₀_Us, hs_Is, hrect_sub⟩ :=
    isOpen_prod_iff.mp hW_open u₀ s hW_mem
  exact ⟨(Us, Is), hUs_open, hIs_open, hu₀_Us, hs_Is, fun u hu t ht ↦
    hW_sub (a := (u, t)) ⟨hrect_sub ⟨hu.1, ht.1⟩, hu.2, ht.2⟩⟩

private lemma exists_compact_tube_of_open {n : ℕ} {U : Type*} [TopologicalSpace U]
    {S : Set U} (hS : IsOpen S) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {g : U → ℝ → Fin n → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hg_mem : ∀ u ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, g u s ∈ Ω)
    {u₀ : U} (hu₀ : u₀ ∈ S) :
    ∃ (V : Set U) (K : Set (Fin n → ℝ)),
      IsOpen V ∧ u₀ ∈ V ∧ V ⊆ S ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ u ∈ V, ∀ s ∈ Set.Icc (0 : ℝ) 1, g u s ∈ K := by
  have hγ_cont : ContinuousOn (fun s ↦ g u₀ s) (Set.Icc 0 1) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨hu₀, hs⟩)
  have hK₀_comp : IsCompact ((fun s ↦ g u₀ s) '' Set.Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hγ_cont
  have hK₀_sub : ((fun s ↦ g u₀ s) '' Set.Icc 0 1) ⊆ Ω := by
    rintro _ ⟨s, hs, rfl⟩; exact hg_mem u₀ hu₀ s hs
  obtain ⟨ε, K, hε, hK_comp, hK_sub, hthick_K⟩ :=
    exists_compact_cthickening_subset_open hK₀_comp hΩ hK₀_sub
  let T : Set (Fin n → ℝ) := Metric.thickening ε ((fun s ↦ g u₀ s) '' Set.Icc 0 1)
  have hT_open : IsOpen T := Metric.isOpen_thickening
  have hex_rect : ∀ s : Set.Icc (0 : ℝ) 1,
      ∃ p : Set U × Set ℝ, IsOpen p.1 ∧ IsOpen p.2 ∧ u₀ ∈ p.1 ∧ s.val ∈ p.2 ∧
        ∀ u ∈ p.1 ∩ S, ∀ t ∈ p.2 ∩ Set.Icc (0 : ℝ) 1, g u t ∈ T :=
    fun s ↦ exists_open_rect_thickening hg_cont hT_open hu₀ s.property
      (Metric.self_subset_thickening hε _ ⟨s.val, s.property, rfl⟩)
  let rect : Set.Icc (0 : ℝ) 1 → Set U × Set ℝ := fun s ↦ Classical.choose (hex_rect s)
  have hrect := fun s : Set.Icc (0 : ℝ) 1 ↦ Classical.choose_spec (hex_rect s)
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc (0 : ℝ) 1 ↦ (rect s).2) (fun s ↦ (hrect s).2.1)
    (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, (hrect ⟨s, hs⟩).2.2.2.1⟩)
  refine ⟨S ∩ ⋂ s ∈ F, (rect s).1, K,
    hS.inter (isOpen_biInter_finset fun s _ ↦ (hrect s).1),
    ⟨hu₀, Set.mem_iInter₂.mpr fun s _ ↦ (hrect s).2.2.1⟩,
    Set.inter_subset_left, hK_comp, hK_sub, fun u hu t ht ↦ ?_⟩
  obtain ⟨s, hsF, ht_Is⟩ := Set.mem_iUnion₂.mp (hF ht)
  exact hthick_K ((hrect s).2.2.2.2 u ⟨Set.mem_iInter₂.mp hu.2 s hsF, hu.1⟩ t ⟨ht_Is, ht⟩)

private lemma continuousOn_intervalIntegral_of_open {n : ℕ}
    {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {S : Set U} (hS : IsOpen S) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {g : U → ℝ → Fin n → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hg_mem : ∀ u ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, g u s ∈ Ω)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContinuousOn φ Ω) :
    ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..1, φ (g u s)) S := by
  rw [hS.continuousOn_iff]
  intro u₀ hu₀
  obtain ⟨V, K, hV_open, hu₀_V, hV_sub_S, hK_comp, hK_sub, hg_V_K⟩ :=
    exists_compact_tube_of_open hS hΩ hg_cont hg_mem hu₀
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hφ.mono hK_sub)
  have hV_nhds : V ∈ 𝓝 u₀ := hV_open.mem_nhds hu₀_V
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ : ℝ ↦ max C 0) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.mono hV_nhds fun u hu ↦ ?_
    have hcont_s : ContinuousOn (fun s ↦ φ (g u s)) (Set.Icc 0 1) :=
      hφ.comp (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨hV_sub_S hu, hs⟩)) (fun s hs ↦ hK_sub (hg_V_K u hu s hs))
    have huIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hcont_s.mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · refine Filter.Eventually.mono hV_nhds fun u hu ↦ Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact (hC (g u s) (hg_V_K u hu s (Set.Ioc_subset_Icc_self hs))).trans (le_max_left C 0)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    have hgu : ContinuousOn (fun u ↦ g u s) V :=
      hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu ↦ ⟨hV_sub_S hu, hs_icc⟩)
    exact (hφ.comp hgu (fun u hu ↦ hK_sub (hg_V_K u hu s hs_icc))).continuousAt hV_nhds

private lemma dotProduct_self_ne_zero_of_ne {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    dotProduct v v ≠ 0 := by
  intro hdot; apply hv; ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦ mul_self_nonneg (v k))).mp
    hdot i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma abs_proj_coord_le {n : ℕ} {w v : Fin n → ℝ} (hv : v ≠ 0) (j : Fin n) :
    |((dotProduct w v / dotProduct v v) • v) j| ≤ Real.sqrt (dotProduct w w) := by
  have hvv_pos : 0 < dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (dotProduct_self_ne_zero_of_ne hv).symm
  have hww_nonneg : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hcs : (dotProduct w v) ^ 2 ≤ dotProduct w w * dotProduct v v := by
    simpa only [dotProduct, sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) w v)
  have habs_wv : |dotProduct w v| ≤ Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hww_nonneg]; exact Real.sqrt_le_sqrt hcs
  have hvj_sq : (v j) ^ 2 ≤ dotProduct v v := by
    simpa only [dotProduct, sq] using
      (Finset.single_le_sum (f := fun i : Fin n ↦ (v i) ^ 2)
        (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j))
  have habs_vj : |v j| ≤ Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hvj_sq
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos hvv_pos]
  calc
    |dotProduct w v| / dotProduct v v * |v j|
      ≤ (Real.sqrt (dotProduct w w) * Real.sqrt (dotProduct v v)) / dotProduct v v *
          Real.sqrt (dotProduct v v) := by gcongr
    _ = Real.sqrt (dotProduct w w) *
          ((Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) / dotProduct v v) := by ring
    _ = Real.sqrt (dotProduct w w) := by
          rw [Real.mul_self_sqrt hvv_pos.le, div_self hvv_pos.ne', mul_one]

end Helpers

section CanonicalOpen

variable {n : ℕ}

/-- The averaged vector field construction `avgDiscreteGradient H` is a discrete gradient of
$H$ on any open convex domain $\Omega \subseteq \mathbb{R}^n$ on which $H$ is $C^1(\Omega)$. -/
theorem isDiscreteGradientOn_avgDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hH : ContDiffOn ℝ 1 H Ω) :
    IsDiscreteGradientOn H (avgDiscreteGradient H) Ω := by
  refine ⟨?_, ?_, fun x _ ↦ avgDiscreteGradient_diag H x⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    refine continuousOn_intervalIntegral_of_open (hΩ.prod hΩ) hΩ
      (g := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦ (1 - s) • p.1 + s • p.2)
      (by fun_prop) ?_ (continuousOn_partialDeriv_of_contDiffOn hΩ hH i)
    rintro ⟨x, x'⟩ ⟨hx, hx'⟩ s ⟨hs0, hs1⟩
    exact hconv hx hx' (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  · intro x hx x' hx'
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x + s • x' ∈ Ω :=
      fun s ⟨hs0, hs1⟩ ↦ hconv hx hx' (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    let g : ℝ → ℝ := fun s ↦ H ((1 - s) • x + s • x')
    let g' : ℝ → ℝ := fun s ↦ dotProduct (Dynamics.grad H ((1 - s) • x + s • x')) (x' - x)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
      intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
      exact hasDerivAt_segment_on hΩ hH (hseg s hs)
    have hint_comp : ∀ i : Fin n,
        IntervalIntegrable
          (fun s ↦ Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i)
          MeasureTheory.volume 0 1 := by
      intro i; refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      exact ((continuousOn_partialDeriv_of_contDiffOn hΩ hH i).comp (by fun_prop)
        (fun s hs ↦ hseg s hs)).mul_const _
    have hint_g' : IntervalIntegrable g' MeasureTheory.volume 0 1 := by
      have hfun : g' = fun s ↦
          ∑ i : Fin n, Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := rfl
      rw [hfun]
      exact (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_comp i).congr
        (fun s _ ↦ Finset.sum_apply s Finset.univ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g'
    have hg1 : g 1 = H x' := by simp [g]
    have hg0 : g 0 = H x := by simp [g]
    rw [hg1, hg0] at hftc
    rw [← hftc, dotProduct]
    have hsum : (∫ s in (0 : ℝ)..1, g' s) =
        ∑ i : Fin n, ∫ s in (0 : ℝ)..1,
          Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := by
      have hfun : g' = fun s ↦
          ∑ i : Fin n, Dynamics.partialDeriv i H ((1 - s) • x + s • x') * (x' - x) i := rfl
      rw [hfun]; exact intervalIntegral.integral_finsetSum fun i _ ↦ hint_comp i
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [avgDiscreteGradient_apply, intervalIntegral.integral_mul_const]

/-- The Gonzalez midpoint construction `midpointDiscreteGradient H` is a discrete gradient of $H$
on any open convex domain $\Omega \subseteq \mathbb{R}^n$ on which $H$ is $C^1(\Omega)$. -/
theorem isDiscreteGradientOn_midpointDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hH : ContDiffOn ℝ 1 H Ω) :
    IsDiscreteGradientOn H (midpointDiscreteGradient H) Ω := by
  refine ⟨?_, fun x _ x' _ ↦ dotProduct_midpointDiscreteGradient_sub H x x',
    fun x _ ↦ midpointDiscreteGradient_self H x⟩
  rw [(hΩ.prod hΩ).continuousOn_iff]
  rintro ⟨x₀, x₀'⟩ ⟨hx₀, hx₀'⟩
  have havg_on := isDiscreteGradientOn_avgDiscreteGradient hΩ hconv hH
  have hcontH : ContinuousOn H Ω := hH.continuousOn
  have hcontG : ContinuousOn (Dynamics.grad H) Ω := continuousOn_grad_of_contDiffOn hΩ hH
  by_cases hne : x₀' ≠ x₀
  · have hopen_ne : IsOpen {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 ≠ p.1} :=
      isOpen_ne_fun continuous_snd continuous_fst
    have hmid0 : (1 / 2 : ℝ) • (x₀' + x₀) ∈ Ω := by
      have hlin : (1 / 2 : ℝ) • x₀' + (1 / 2 : ℝ) • x₀ ∈ Ω :=
        hconv hx₀' hx₀ (by norm_num) (by norm_num) (by norm_num)
      rwa [← smul_add] at hlin
    let U : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      (Ω ×ˢ Ω) ∩ {p | p.2 ≠ p.1} ∩ {p | (1 / 2 : ℝ) • (p.2 + p.1) ∈ Ω}
    have hU_open : IsOpen U := ((hΩ.prod hΩ).inter hopen_ne).inter (hΩ.preimage (by fun_prop))
    have hu₀_U : (x₀, x₀') ∈ U := ⟨⟨⟨hx₀, hx₀'⟩, hne⟩, hmid0⟩
    have hev : Function.uncurry (midpointDiscreteGradient H) =ᶠ[𝓝 (x₀, x₀')]
        fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) +
            ((H p.2 - H p.1 -
              dotProduct (Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) (p.2 - p.1)) /
              dotProduct (p.2 - p.1) (p.2 - p.1)) • (p.2 - p.1) := by
      filter_upwards [hU_open.mem_nhds hu₀_U] with p hp
      exact midpointDiscreteGradient_of_ne H hp.1.2
    refine ContinuousAt.congr ?_ hev.symm
    have hm_cont : ContinuousOn
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) U :=
      hcontG.comp (by fun_prop) (fun p hp ↦ hp.2)
    have hH2 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.2) U :=
      hcontH.comp continuous_snd.continuousOn (fun p hp ↦ hp.1.1.2)
    have hH1 : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1) U :=
      hcontH.comp continuous_fst.continuousOn (fun p hp ↦ hp.1.1.1)
    have hdot_mv : ContinuousOn
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          dotProduct (Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) (p.2 - p.1)) U := by
      have hk : ∀ k : Fin n, ContinuousOn
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) k)
          U := fun k ↦ (continuous_apply k).continuousOn.comp hm_cont (fun _ _ ↦ Set.mem_univ _)
      unfold dotProduct; fun_prop
    have hden_cont : ContinuousOn
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct (p.2 - p.1) (p.2 - p.1)) U := by
      unfold dotProduct; fun_prop
    have hdiff_cont : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 - p.1) U := by
      fun_prop
    have hcont_U := hm_cont.add ((((hH2.sub hH1).sub hdot_mv).div hden_cont
      (fun p hp ↦ dotProduct_self_ne_zero_of_ne (sub_ne_zero.mpr hp.1.2))).smul hdiff_cont)
    exact hcont_U.continuousAt (hU_open.mem_nhds hu₀_U)
  · push Not at hne; subst x₀'
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    let B : Set (Fin n → ℝ) := Metric.ball x₀ r
    have hB_nhds : B ×ˢ B ∈ 𝓝 (x₀, x₀) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩
    have hmid_maps : Set.MapsTo (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (1 / 2 : ℝ) • (p.2 + p.1))
        (B ×ˢ B) Ω := by
      rintro p ⟨hp1, hp2⟩
      have hlin : (1 / 2 : ℝ) • p.2 + (1 / 2 : ℝ) • p.1 ∈ B :=
        convex_ball x₀ r hp2 hp1 (by norm_num) (by norm_num) (by norm_num)
      rw [← smul_add] at hlin; exact hr_sub hlin
    rw [continuousAt_pi]; intro j
    change ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        midpointDiscreteGradient H p.1 p.2 j) (x₀, x₀)
    let corr : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      if p.2 = p.1 then 0
      else
        let m : Fin n → ℝ := (1 / 2 : ℝ) • (p.2 + p.1)
        let v : Fin n → ℝ := p.2 - p.1
        (((avgDiscreteGradient H p.1 p.2 - Dynamics.grad H m) ⬝ᵥ v / (v ⬝ᵥ v)) • v) j
    have hev_fn : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        midpointDiscreteGradient H p.1 p.2 j) =ᶠ[𝓝 (x₀, x₀)]
        fun p ↦ Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j + corr p := by
      filter_upwards [hB_nhds] with p hp
      by_cases hpeq : p.2 = p.1
      · have hm : (1 / 2 : ℝ) • (p.1 + p.1) = p.1 := by ext i; simp; ring
        simp only [midpointDiscreteGradient_def, hpeq, ↓reduceIte, corr, add_zero]; rw [hm]
      · rw [midpointDiscreteGradient_of_ne H hpeq, Pi.add_apply]; simp only [corr, hpeq, ↓reduceIte]
        rw [← (havg_on.meanValue (hr_sub hp.1) (hr_sub hp.2)), ← sub_dotProduct]
    refine ContinuousAt.congr ?_ hev_fn.symm
    have hm_at : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1)) j) (x₀, x₀) :=
      ((continuous_apply j).continuousOn.comp (hcontG.comp (by fun_prop) hmid_maps)
        (fun _ _ ↦ Set.mem_univ _)).continuousAt hB_nhds
    have hcorr_tendsto : Filter.Tendsto corr (𝓝 (x₀, x₀)) (𝓝 0) := by
      let errNorm : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
        let w := avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))
        Real.sqrt (dotProduct w w)
      have herr_contOn : ContinuousOn errNorm (B ×ˢ B) := by
        have hw : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) (B ×ˢ B) :=
          (havg_on.continuousOn.mono (Set.prod_mono hr_sub hr_sub)).sub
            (hcontG.comp (by fun_prop) hmid_maps)
        have hdot_ww : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            let w := avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))
            dotProduct w w) (B ×ˢ B) := by
          have hk : ∀ k : Fin n, ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
              (avgDiscreteGradient H p.1 p.2 - Dynamics.grad H ((1 / 2 : ℝ) • (p.2 + p.1))) k)
              (B ×ˢ B) := fun k ↦
            (continuous_apply k).continuousOn.comp hw (fun _ _ ↦ Set.mem_univ _)
          unfold dotProduct; fun_prop
        exact Real.continuous_sqrt.continuousOn.comp hdot_ww (fun _ _ ↦ Set.mem_univ _)
      have hm0 : (1 / 2 : ℝ) • (x₀ + x₀) = x₀ := by ext i; simp; ring
      have herr0 : errNorm (x₀, x₀) = 0 := by
        dsimp only [errNorm]
        rw [hm0, avgDiscreteGradient_diag, sub_self, zero_dotProduct, Real.sqrt_zero]
      have herr_tendsto : Filter.Tendsto errNorm (𝓝 (x₀, x₀)) (𝓝 0) := by
        have ht := (herr_contOn.continuousAt hB_nhds).tendsto; rwa [herr0] at ht
      refine squeeze_zero_norm ?_ herr_tendsto
      intro p; by_cases hp : p.2 = p.1
      · simp only [corr, hp, ↓reduceIte, norm_zero]; exact Real.sqrt_nonneg _
      · simp only [corr, hp, ↓reduceIte, Real.norm_eq_abs]
        exact abs_proj_coord_le (sub_ne_zero.mpr hp) j
    have hm0 : (1 / 2 : ℝ) • (x₀ + x₀) = x₀ := by ext i; simp; ring
    have hcorr0 : corr (x₀, x₀) = 0 := by simp [corr]
    have hsum := hm_at.tendsto.add hcorr_tendsto
    dsimp only at hsum; rw [hm0, add_zero] at hsum
    rw [ContinuousAt]; dsimp only; rwa [hm0, hcorr0, add_zero]

private lemma coordHybrid_step_mem_box {n : ℕ} {I : Fin n → Set ℝ}
    (hI_conv : ∀ i, Convex ℝ (I i))
    {x x' : Fin n → ℝ} (hx : ∀ j, x j ∈ I j) (hx' : ∀ j, x' j ∈ I j)
    (i : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) :
    (coordHybrid x x' i.val + (s * (x' i - x i)) • (Pi.single i 1 : Fin n → ℝ)) j ∈ I j := by
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordHybrid_apply]
  rcases lt_trichotomy (j : ℕ) i.val with hlt | heq | hgt
  · simp [hlt, Pi.single_eq_of_ne (Fin.ne_of_val_ne (ne_of_lt hlt)), hx' j]
  · have hij : j = i := Fin.ext heq; subst hij
    simp only [lt_irrefl, ↓reduceIte, Pi.single_eq_same, mul_one]
    convert hI_conv j (hx j) (hx' j) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s) using 1; ring
  · have hnot : ¬((j : ℕ) < i.val) := by omega
    simp [hnot, Pi.single_eq_of_ne (Fin.ne_of_val_ne (ne_of_gt hgt)), hx j]

private lemma coordDiscreteGradient_eq_intervalIntegral_on {H : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 1 H Ω)
    {x x' : Fin n → ℝ} (i : Fin n)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      coordHybrid x x' i.val + (s * (x' i - x i)) • Pi.single i 1 ∈ Ω) :
    coordDiscreteGradient H x x' i =
      ∫ s in (0 : ℝ)..1,
        Dynamics.partialDeriv i H
          (coordHybrid x x' i.val + (s * (x' i - x i)) • Pi.single i 1) := by
  let w : Fin n → ℝ := coordHybrid x x' i.val
  let δ : ℝ := x' i - x i
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ)
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
    exact ((continuousOn_partialDeriv_of_contDiffOn hΩ hH i).comp (by fun_prop)
      (fun s hs ↦ hseg s hs)).mul_const _
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ H (w + (t * δ) • Pi.single i (1 : ℝ)))
        (Dynamics.partialDeriv i H (w + (s * δ) • Pi.single i (1 : ℝ)) * δ) s := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
    have hdiffH := differentiableAt_of_contDiffOn_of_isOpen hΩ hH (hseg s hs)
    have hline : HasDerivAt (fun t : ℝ ↦ w + (t * δ) • Pi.single i (1 : ℝ))
        (δ • Pi.single i (1 : ℝ)) s := by
      simpa using (((hasDerivAt_id s).mul_const δ).smul_const (Pi.single i (1 : ℝ))).const_add w
    have hcomp := hdiffH.hasFDerivAt.comp_hasDerivAt s hline
    rwa [map_smul, smul_eq_mul, ← Dynamics.partialDeriv_apply, mul_comm] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at hftc
  have h1 : w + ((1 : ℝ) * δ) • Pi.single i (1 : ℝ) = coordHybrid x x' (i.val + 1) := by
    rw [one_mul, ← coordHybrid_succ_eq_add_single]
  have h0 : w + ((0 : ℝ) * δ) • Pi.single i (1 : ℝ) = coordHybrid x x' i.val := by simp [w]
  rw [h1, h0] at hftc
  by_cases hxi : x' i = x i
  · simp only [coordDiscreteGradient_apply, hxi, ↓reduceIte, sub_self, mul_zero, zero_smul,
      add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [coordDiscreteGradient_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxi),
      ← hftc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxi)]

/-- The Itoh–Abe coordinate increment construction `coordDiscreteGradient H` is a discrete
gradient of $H$ on any open coordinate box $\Omega = \prod_{i=1}^n I_i$ (where each
$I_i \subseteq \mathbb{R}$ is open and convex) on which $H$ is $C^1(\Omega)$. -/
theorem isDiscreteGradientOn_coordDiscreteGradient {H : (Fin n → ℝ) → ℝ}
    {I : Fin n → Set ℝ} (hI_open : ∀ i, IsOpen (I i)) (hI_conv : ∀ i, Convex ℝ (I i))
    (hH : ContDiffOn ℝ 1 H {x : Fin n → ℝ | ∀ i, x i ∈ I i}) :
    IsDiscreteGradientOn H (coordDiscreteGradient H) {x : Fin n → ℝ | ∀ i, x i ∈ I i} := by
  let Ω : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ I i}
  have hΩ_eq : Ω = Set.pi Set.univ I := by ext x; simp [Ω]
  have hΩ : IsOpen Ω := by rw [hΩ_eq]; exact isOpen_set_pi Set.finite_univ fun i _ ↦ hI_open i
  refine ⟨?_, fun x _ x' _ ↦ dotProduct_coordDiscreteGradient_sub H x x',
    fun x _ ↦ coordDiscreteGradient_self H x⟩
  refine continuousOn_pi.mpr fun i ↦ ?_
  have heq : Set.EqOn
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordDiscreteGradient H p.1 p.2 i)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∫ s in (0 : ℝ)..1,
          Dynamics.partialDeriv i H
            (coordHybrid p.1 p.2 i.val + (s * (p.2 i - p.1 i)) • Pi.single i 1))
      (Ω ×ˢ Ω) := by
    rintro ⟨x, x'⟩ ⟨hx, hx'⟩
    exact coordDiscreteGradient_eq_intervalIntegral_on hΩ hH i
      (fun s hs ↦ coordHybrid_step_mem_box hI_conv hx hx' i hs)
  refine ContinuousOn.congr ?_ heq
  have hhyb : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.val) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : (j : ℕ) < i.val
    · have hfn : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.val j) =
          fun p ↦ p.2 j := funext fun p ↦ by simp [coordHybrid_apply, hj]
      rw [hfn]; exact (continuous_apply j).comp continuous_snd
    · have hfn : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ coordHybrid p.1 p.2 i.val j) =
          fun p ↦ p.1 j := funext fun p ↦ by simp [coordHybrid_apply, hj]
      rw [hfn]; exact (continuous_apply j).comp continuous_fst
  have hg_cont : Continuous
      (Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (s : ℝ) ↦
        coordHybrid p.1 p.2 i.val + (s * (p.2 i - p.1 i)) • Pi.single i 1) :=
    (hhyb.comp continuous_fst).add
      ((continuous_snd.mul ((((continuous_apply i).comp continuous_snd).comp continuous_fst).sub
        (((continuous_apply i).comp continuous_fst).comp continuous_fst))).smul continuous_const)
  refine continuousOn_intervalIntegral_of_open (hΩ.prod hΩ) hΩ
    hg_cont.continuousOn ?_ (continuousOn_partialDeriv_of_contDiffOn hΩ hH i)
  rintro ⟨x, x'⟩ ⟨hx, hx'⟩ s hs
  exact coordHybrid_step_mem_box hI_conv hx hx' i hs

end CanonicalOpen

section Witnesses

/-- Existence of $H(x_1, x_2) = x_1^{1/2} + x_2^2$ on $\mathbb{R}^2$ and the open convex
half-space $\Omega = \{x \in \mathbb{R}^2 : x_1 > 0\}$ such that `avgDiscreteGradient H`,
`midpointDiscreteGradient H`, and `coordDiscreteGradient H` are all discrete gradients of $H$ on
$\Omega$, while $H$ fails to be differentiable at $(0, 0) \in \partial\Omega$. -/
theorem exists_isDiscreteGradientOn_not_global :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (Ω : Set (Fin 2 → ℝ)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ ContDiffOn ℝ 1 H Ω ∧
      IsDiscreteGradientOn H (avgDiscreteGradient H) Ω ∧
      IsDiscreteGradientOn H (midpointDiscreteGradient H) Ω ∧
      IsDiscreteGradientOn H (coordDiscreteGradient H) Ω ∧
      ¬ DifferentiableAt ℝ H ![0, 0] := by
  let H : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ (1 / 2 : ℝ) + (x 1) ^ 2
  let I : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioi 0 else Set.univ
  let Ω : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, x i ∈ I i}
  have hI_open : ∀ i : Fin 2, IsOpen (I i) := by
    intro i; fin_cases i <;> simp [I, isOpen_Ioi, isOpen_univ]
  have hI_conv : ∀ i : Fin 2, Convex ℝ (I i) := by
    intro i; fin_cases i <;> simp [I, convex_Ioi, convex_univ]
  have hΩ_eq : Ω = {x : Fin 2 → ℝ | 0 < x 0} := by
    ext x; simp only [Ω, I, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h 0, fun hx i ↦ by fin_cases i <;> simp [hx]⟩
  have hΩ_open : IsOpen Ω := by rw [hΩ_eq]; exact isOpen_lt continuous_const (continuous_apply 0)
  have hΩ_conv : Convex ℝ Ω := by
    rw [hΩ_eq]; intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
  have hH_cd : ContDiffOn ℝ 1 H Ω := by
    have h0 : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) Ω :=
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le le_top).contDiffOn
    have h1 : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) Ω :=
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).of_le le_top).contDiffOn
    have hrpow : ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ (x 0) ^ (1 / 2 : ℝ)) Ω :=
      h0.rpow_const_of_ne fun x hx ↦ ne_of_gt (by rwa [hΩ_eq] at hx)
    exact hrpow.add (h1.pow 2)
  have hnot_diff : ¬ DifferentiableAt ℝ H ![0, 0] := by
    intro hdiff
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) 0 :=
      differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> simp
    have hcomp : DifferentiableAt ℝ (H ∘ fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) 0 :=
      hdiff.comp (0 : ℝ) hline
    have hfun : (H ∘ fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) = fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
      ext t; simp [H]
    rw [hfun] at hcomp
    obtain ⟨d, hd⟩ := hcomp
    have hd' : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (d 1) 0 := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd'
    have hseq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) Filter.atTop (𝓝[≠] 0) := by
      rw [nhdsWithin]
      refine Filter.tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr
        (Filter.Eventually.of_forall fun k ↦ ?_)⟩
      · have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.pow 2
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
    have hlim := hd'.comp hseq
    change Filter.Tendsto
      (fun k : ℕ ↦ slope (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 (((k : ℝ) + 1)⁻¹ ^ 2))
      Filter.atTop (𝓝 (d 1)) at hlim
    have hslope_eq : (fun k : ℕ ↦ slope (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 (((k : ℝ) + 1)⁻¹ ^ 2)) =
        fun k : ℕ ↦ (k : ℝ) + 1 := by
      ext k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have ht_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ ^ 2 := by positivity
      rw [slope_def_field, sub_zero, Real.zero_rpow (by norm_num), sub_zero]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [hk_pos.ne']
    rw [hslope_eq] at hlim
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (d 1) hlim
  exact ⟨H, Ω, hΩ_open, hΩ_conv, hH_cd,
    isDiscreteGradientOn_avgDiscreteGradient hΩ_open hΩ_conv hH_cd,
    isDiscreteGradientOn_midpointDiscreteGradient hΩ_open hΩ_conv hH_cd,
    isDiscreteGradientOn_coordDiscreteGradient hI_open hI_conv hH_cd,
    hnot_diff⟩

end Witnesses

end NumericalAnalysis
