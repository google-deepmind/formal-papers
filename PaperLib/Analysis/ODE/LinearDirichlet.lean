module

public import PaperLib.Analysis.ODE.Sturm

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear 1-D Sturm–Liouville Dirichlet Eigenvalue Theory and Lin's Lemma

This module develops the Dirichlet spectral theory on compact intervals $[a, b]$ for the
one-dimensional linear Sturm–Liouville equation
$$u''(t) + (\lambda - V(t))\,u(t) = 0, \qquad u(a) = u(b) = 0,$$
with continuous potential $V \in C([a, b])$, together with the Liouville transformation for the
radial annular Dirichlet problem on $[R, \overline{R}]$ ($0 < R < \overline{R}$) and Lin's
expanding-annulus lemma ($\lim_{R \to \infty} \lambda_{N,\alpha,j}(R, R + 1) = (j\pi)^2$):

1. **Dirichlet solution and eigenpair predicates**: `ODE.IsLinearDirichletSolOn` built over
   `ODE.IsSturmLiouvilleSolOn`, equivalence with classical $C^2([a, b])$ solutions
   (`ODE.isLinearDirichletSolOn_iff_contDiffOn_two`), finiteness of zeros by compactness and zero
   simplicity, and `ODE.IsLinearDirichletEigenpair` counting interior nodes $j - 1$.
2. **Linear Prüfer shooting and spectral theory**: existence, continuity, and strict monotonicity
   in $\lambda$ of the canonical Prüfer phase `ODE.linearPruferPhase`, level-crossing barriers and
   node counting, construction and uniqueness of `ODE.linearDirichletEig`, strict monotonicity in
   $j \ge 1$, the bound $|\lambda_j(V) - (j\pi / (b - a))^2| \le M$ for $|V| \le M$, and the
   zero-potential spectrum $(j\pi / (b - a))^2$.
3. **Radial Dirichlet problem, Liouville transform, and Lin's lemma**:
   `ODE.IsRadialLinearDirichletSolOn`, `ODE.IsRadialLinearDirichletEigenpair`,
   `ODE.liouvillePotential`, exact spectral equivalence
   `ODE.isRadialLinearDirichletEigenpair_iff_liouville` via
   $u(t) = (R + t)^{(N - 1)/2}\varphi(R + t)$ and $\varphi(r) = r^{-(N - 1)/2} u(r - R)$, radial
   eigenvalues `ODE.radialLinearDirichletEig`, the $O(R^{-2})$ bound
   `ODE.abs_radialLinearDirichletEig_sub_le`, and `ODE.tendsto_radialLinearDirichletEig_atTop`.
4. **Nontrivial witnesses**: positive and negative witnesses on $[0, \pi]$ and $[1, 2]$.

## Main declarations

* `ODE.IsLinearDirichletSolOn`, `ODE.isLinearDirichletSolOn_def`,
  `ODE.isLinearDirichletSolOn_iff`, `ODE.IsLinearDirichletSolOn.const_mul`,
  `ODE.isLinearDirichletSolOn_iff_contDiffOn_two`.
* `ODE.IsLinearDirichletEigenpair`, `ODE.isLinearDirichletEigenpair_def`,
  `ODE.isLinearDirichletEigenpair_iff`, `ODE.IsLinearDirichletEigenpair.const_mul`.
* `ODE.linearPruferPhase`, `ODE.linearDirichletEig`, `ODE.linearDirichletEig_spec`,
  `ODE.eq_linearDirichletEig_of_isLinearDirichletEigenpair`,
  `ODE.strictMono_linearDirichletEig`,
  `ODE.existsUnique_linearDirichletEig_of_isLinearDirichletSolOn`,
  `ODE.setOf_exists_isLinearDirichletSolOn_eq`,
  `ODE.ncard_zeros_of_isLinearDirichletSolOn_eig`,
  `ODE.abs_linearDirichletEig_sub_le`, `ODE.linearDirichletEig_zero`.
* `ODE.IsRadialLinearDirichletSolOn`, `ODE.isRadialLinearDirichletSolOn_def`,
  `ODE.isRadialLinearDirichletSolOn_iff`, `ODE.IsRadialLinearDirichletSolOn.const_mul`.
* `ODE.IsRadialLinearDirichletEigenpair`, `ODE.isRadialLinearDirichletEigenpair_def`,
  `ODE.isRadialLinearDirichletEigenpair_iff`, `ODE.IsRadialLinearDirichletEigenpair.const_mul`.
* `ODE.liouvillePotential`, `ODE.liouvillePotential_def`, `ODE.liouvillePotential_apply`,
  `ODE.isRadialLinearDirichletEigenpair_iff_liouville`,
  `ODE.isLinearDirichletEigenpair_liouville_iff`, `ODE.radialLinearDirichletEig`,
  `ODE.radialLinearDirichletEig_def`, `ODE.radialLinearDirichletEig_spec`,
  `ODE.eq_radialLinearDirichletEig_of_isRadialLinearDirichletEigenpair`,
  `ODE.existsUnique_radialLinearDirichletEig_of_isRadialLinearDirichletSolOn`,
  `ODE.setOf_exists_isRadialLinearDirichletSolOn_eq`,
  `ODE.abs_radialLinearDirichletEig_sub_le`, `ODE.tendsto_radialLinearDirichletEig_atTop`.
* `ODE.exists_isLinearDirichletEigenpair_witness`, `ODE.not_isLinearDirichletSolOn_witness`.

## References

* Anderson L. A. de Araujo, *Asymptotic behavior for the radial eigenvalues of p-Laplacian in
  certain annular domains*, arXiv:1705.05182 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Private Calculus and Interval Helpers -/

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  have h1 : IntervalIntegrable f volume a r :=
    (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  rcases eq_or_lt_of_le hr.1 with har_eq | har
  · subst har_eq
    have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab
    exact (intervalIntegral.integral_hasDerivWithinAt_right h1
      (by rw [← hnhds]
          exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioo a)
      (by rw [ContinuousWithinAt, ← hnhds]; exact (hf a hr).mono Ioo_subset_Icc_self)).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
    · subst hrb_eq
      have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1
        (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
    · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
      exact (intervalIntegral.integral_hasDerivAt_right h1
        ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
        (hf.continuousAt hmem)).hasDerivWithinAt

private lemma contDiffOn_rpow_const_pos {c a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ c) (Icc a b) := fun _ hr ↦
  (Real.contDiffAt_rpow_const_of_ne (ha.trans_le hr.1).ne').contDiffWithinAt

private lemma derivWithin_congr_const_mul {f : ℝ → ℝ} {S : Set ℝ} {c t : ℝ}
    (hS : UniqueDiffOn ℝ S) (ht : t ∈ S) (hf : DifferentiableWithinAt ℝ f S t) :
    derivWithin (fun s ↦ c * f s) S t = c * derivWithin f S t :=
  (hf.hasDerivWithinAt.const_mul c).derivWithin (hS t ht)

private lemma derivWithin_derivWithin_congr_const_mul {f : ℝ → ℝ} {S : Set ℝ} {c t : ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 2 f S) (ht : t ∈ S) :
    derivWithin (derivWithin (fun s ↦ c * f s) S) S t =
      c * derivWithin (derivWithin f S) S t := by
  have hf1 : DifferentiableOn ℝ f S := hf.differentiableOn (by decide)
  have hf' : DifferentiableOn ℝ (derivWithin f S) S :=
    (hf.derivWithin hS (m := 1) (by norm_num)).differentiableOn (by decide)
  have heq : EqOn (derivWithin (fun s ↦ c * f s) S) (fun s ↦ c * derivWithin f S s) S :=
    fun s hs ↦ derivWithin_congr_const_mul hS hs (hf1 s hs)
  exact (((hf' t ht).hasDerivWithinAt.const_mul c).congr heq (heq ht)).derivWithin (hS t ht)

private lemma exists_nonneg_bound_abs_Icc {V : ℝ → ℝ} {a b : ℝ}
    (hV : ContinuousOn V (Icc a b)) : ∃ M ≥ 0, ∀ t ∈ Icc a b, |V t| ≤ M := by
  by_cases hab : a ≤ b
  · obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
    exact ⟨max M₀ 0, le_max_right _ _, fun t ht ↦
      (by simpa only [Real.norm_eq_abs] using hM₀ t ht : |V t| ≤ M₀).trans (le_max_left _ _)⟩
  · exact ⟨0, le_rfl, fun _ ht ↦ absurd (ht.1.trans ht.2) hab⟩

/-! ### Linear Dirichlet Solution and Eigenpair Predicates -/

section LinearDirichletDefs

/-- A function `u : ℝ → ℝ` is a **linear Dirichlet Sturm–Liouville solution** on `[a, b]` for
potential `V` and spectral parameter `lam` if `(u, derivWithin u (Icc a b))` solves the
Sturm–Liouville system `(u')' + (lam - V) u = 0` on `Icc a b`, `u a = 0`, `u b = 0`, and `u` is
not identically zero on `Icc a b`. -/
@[expose]
def IsLinearDirichletSolOn (V : ℝ → ℝ) (lam a b : ℝ) (u : ℝ → ℝ) : Prop :=
  IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) u (derivWithin u (Icc a b)) (Icc a b) ∧
    u a = 0 ∧ u b = 0 ∧ ∃ t ∈ Icc a b, u t ≠ 0

/-- Definitional unfolding of `ODE.IsLinearDirichletSolOn`. -/
theorem isLinearDirichletSolOn_def (V : ℝ → ℝ) (lam a b : ℝ) (u : ℝ → ℝ) :
    IsLinearDirichletSolOn V lam a b u =
      (IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) u
          (derivWithin u (Icc a b)) (Icc a b) ∧
        u a = 0 ∧ u b = 0 ∧ ∃ t ∈ Icc a b, u t ≠ 0) := rfl

/-- Characterization of `ODE.IsLinearDirichletSolOn`. -/
@[simp, grind =]
theorem isLinearDirichletSolOn_iff {V : ℝ → ℝ} {lam a b : ℝ} {u : ℝ → ℝ} :
    IsLinearDirichletSolOn V lam a b u ↔
      IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) u
          (derivWithin u (Icc a b)) (Icc a b) ∧
        u a = 0 ∧ u b = 0 ∧ ∃ t ∈ Icc a b, u t ≠ 0 := Iff.rfl

variable {V : ℝ → ℝ} {lam a b : ℝ} {u v : ℝ → ℝ}

/-- Underlying `ODE.IsSturmLiouvilleSolOn` property of a linear Dirichlet solution. -/
theorem IsLinearDirichletSolOn.isSturmLiouvilleSolOn (h : IsLinearDirichletSolOn V lam a b u) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) u
      (derivWithin u (Icc a b)) (Icc a b) := h.1

/-- Left Dirichlet boundary condition `u a = 0`. -/
theorem IsLinearDirichletSolOn.eq_zero_left (h : IsLinearDirichletSolOn V lam a b u) : u a = 0 :=
  h.2.1

/-- Right Dirichlet boundary condition `u b = 0`. -/
theorem IsLinearDirichletSolOn.eq_zero_right (h : IsLinearDirichletSolOn V lam a b u) : u b = 0 :=
  h.2.2.1

/-- Nontriviality witness `∃ t ∈ Icc a b, u t ≠ 0`. -/
theorem IsLinearDirichletSolOn.exists_ne_zero (h : IsLinearDirichletSolOn V lam a b u) :
    ∃ t ∈ Icc a b, u t ≠ 0 := h.2.2.2

/-- Strict interval ordering `a < b` deduced from nontriviality and vanishing at both endpoints. -/
theorem IsLinearDirichletSolOn.lt (h : IsLinearDirichletSolOn V lam a b u) : a < b := by
  obtain ⟨t, ht, hut⟩ := h.exists_ne_zero
  refine lt_of_le_of_ne (ht.1.trans ht.2) fun hab ↦ ?_
  exact hut ((le_antisymm (ht.2.trans hab.symm.le) ht.1) ▸ h.eq_zero_left)

/-- Continuity on `Icc a b` of a linear Dirichlet solution. -/
theorem IsLinearDirichletSolOn.continuousOn (h : IsLinearDirichletSolOn V lam a b u) :
    ContinuousOn u (Icc a b) := h.isSturmLiouvilleSolOn.continuousOn_left

/-- Continuity on `Icc a b` of the within-derivative of a linear Dirichlet solution. -/
theorem IsLinearDirichletSolOn.continuousOn_derivWithin (h : IsLinearDirichletSolOn V lam a b u) :
    ContinuousOn (derivWithin u (Icc a b)) (Icc a b) := h.isSturmLiouvilleSolOn.continuousOn_right

/-- Nonzero scalar multiplication preserves `ODE.IsLinearDirichletSolOn`. -/
theorem IsLinearDirichletSolOn.const_mul (h : IsLinearDirichletSolOn V lam a b u) {c : ℝ}
    (hc : c ≠ 0) : IsLinearDirichletSolOn V lam a b (fun t ↦ c * u t) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc h.lt
  have heq : EqOn (derivWithin (fun s ↦ c * u s) (Icc a b))
      (fun s ↦ c * derivWithin u (Icc a b) s) (Icc a b) := fun s hs ↦
    derivWithin_congr_const_mul hU hs
      (h.isSturmLiouvilleSolOn.hasDerivWithinAt_left hs).differentiableWithinAt
  have hsl : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) (fun t ↦ c * u t)
      (derivWithin (fun s ↦ c * u s) (Icc a b)) (Icc a b) := by
    have hsm := h.isSturmLiouvilleSolOn.const_mul c
    rw [isSturmLiouvilleSolOn_iff] at hsm ⊢; intro t ht; obtain ⟨hp, hl, hr⟩ := hsm t ht
    exact ⟨hp, by simpa only [heq ht] using hl, (hr.congr heq (heq ht)).congr_deriv (by ring)⟩
  obtain ⟨t₀, ht₀, hut₀⟩ := h.exists_ne_zero
  exact ⟨hsl, by simp [h.eq_zero_left], by simp [h.eq_zero_right], ⟨t₀, ht₀, mul_ne_zero hc hut₀⟩⟩

/-- Agreement on `Icc a b` preserves `ODE.IsLinearDirichletSolOn`. -/
theorem IsLinearDirichletSolOn.congr (h : IsLinearDirichletSolOn V lam a b u)
    (huv : EqOn u v (Icc a b)) : IsLinearDirichletSolOn V lam a b v := by
  have hab : a < b := h.lt
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hd : EqOn (derivWithin u (Icc a b)) (derivWithin v (Icc a b)) (Icc a b) := fun t ht ↦ by
    have hl : HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t := by
      simpa only [div_one] using h.isSturmLiouvilleSolOn.hasDerivWithinAt_left ht
    exact (hl.congr huv.symm (huv ht).symm).derivWithin (hU t ht) |>.symm
  have hsl : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) v
      (derivWithin v (Icc a b)) (Icc a b) := by
    have h0 := h.isSturmLiouvilleSolOn
    rw [isSturmLiouvilleSolOn_iff] at h0 ⊢; intro t ht; obtain ⟨hp, hl, hr⟩ := h0 t ht
    exact ⟨hp, by simpa only [← hd ht] using hl.congr huv.symm (huv ht).symm,
      by simpa only [← huv ht] using hr.congr hd.symm (hd ht).symm⟩
  obtain ⟨t₀, ht₀, hut₀⟩ := h.exists_ne_zero
  exact ⟨hsl, by rw [← huv (left_mem_Icc.2 hab.le), h.eq_zero_left],
    by rw [← huv (right_mem_Icc.2 hab.le), h.eq_zero_right], ⟨t₀, ht₀, by rwa [← huv ht₀]⟩⟩

/-- **Classical `C²` equivalence for linear Dirichlet solutions.** When `a < b` and `V` is
continuous on `[a, b]`, `ODE.IsLinearDirichletSolOn V lam a b u` is equivalent to `u ∈ C²([a, b])`
vanishing at `a` and `b`, not identically zero on `[a, b]`, and solving
`u'' + (lam - V(t)) u = 0` pointwise on `[a, b]`. -/
theorem isLinearDirichletSolOn_iff_contDiffOn_two {V : ℝ → ℝ} {lam a b : ℝ} {u : ℝ → ℝ}
    (hV : ContinuousOn V (Icc a b)) (hab : a < b) :
    IsLinearDirichletSolOn V lam a b u ↔
      ContDiffOn ℝ 2 u (Icc a b) ∧ u a = 0 ∧ u b = 0 ∧ (∃ t ∈ Icc a b, u t ≠ 0) ∧
        ∀ t ∈ Icc a b,
          derivWithin (derivWithin u (Icc a b)) (Icc a b) t + (lam - V t) * u t = 0 := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  constructor
  · intro h; have hsl := h.isSturmLiouvilleSolOn
    have hu''_eq : ∀ t ∈ Icc a b,
        derivWithin (derivWithin u (Icc a b)) (Icc a b) t = -((lam - V t) * u t) :=
      fun t ht ↦ (hsl.hasDerivWithinAt_right ht).derivWithin (hU t ht)
    have hcd1 : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
      (contDiffOn_one_iff_derivWithin hU).2
        ⟨fun t ht ↦ (hsl.hasDerivWithinAt_right ht).differentiableWithinAt,
         (((continuousOn_const.sub hV).mul h.continuousOn).neg).congr fun t ht ↦ hu''_eq t ht⟩
    have hcd2 : ContDiffOn ℝ 2 u (Icc a b) := by
      rw [h2, contDiffOn_succ_iff_derivWithin hU]
      exact ⟨fun t ht ↦ (hsl.hasDerivWithinAt_left ht).differentiableWithinAt,
        fun hω ↦ absurd hω (by decide), hcd1⟩
    exact ⟨hcd2, h.eq_zero_left, h.eq_zero_right, h.exists_ne_zero,
      fun t ht ↦ by rw [hu''_eq t ht, neg_add_cancel]⟩
  · rintro ⟨hcd2, hua, hub, hne, hode⟩
    rw [h2, contDiffOn_succ_iff_derivWithin hU] at hcd2; obtain ⟨hu_diff, _, hcd1⟩ := hcd2
    rw [contDiffOn_one_iff_derivWithin hU] at hcd1
    refine ⟨?_, hua, hub, hne⟩; rw [isSturmLiouvilleSolOn_iff]; intro t ht
    refine ⟨zero_lt_one, by simpa only [div_one] using (hu_diff t ht).hasDerivWithinAt, ?_⟩
    have h2' := (hcd1.1 t ht).hasDerivWithinAt
    rwa [eq_neg_of_add_eq_zero_left (hode t ht)] at h2'

/-- **Finiteness of the zero set** of any nontrivial linear Dirichlet solution on `[a, b]` when
`V` is continuous on `[a, b]`. -/
theorem IsLinearDirichletSolOn.finite_zero_set (hV : ContinuousOn V (Icc a b))
    (h : IsLinearDirichletSolOn V lam a b u) : {t ∈ Icc a b | u t = 0}.Finite := by
  by_contra hinf; change {t ∈ Icc a b | u t = 0}.Infinite at hinf
  obtain ⟨t₀, ht₀, hacc⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_Icc fun _ ht ↦ ht.1
  rw [accPt_principal_iff_nhdsWithin] at hacc
  set Z : Set ℝ := {t ∈ Icc a b | u t = 0}
  have hut₀ : u t₀ = 0 := tendsto_nhds_unique
    ((h.continuousOn t₀ ht₀).mono_left
      (nhdsWithin_mono t₀ (sdiff_subset.trans fun (s : ℝ) (hs : s ∈ Z) ↦ hs.1)))
    (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ Z \ {t₀}) ↦ hs.1.2.symm))
  have hdu₀ : derivWithin u (Icc a b) t₀ = 0 := tendsto_nhds_unique
    ((hasDerivWithinAt_iff_tendsto_slope.1
      (by simpa only [div_one] using h.isSturmLiouvilleSolOn.hasDerivWithinAt_left ht₀)).mono_left
      (nhdsWithin_mono t₀ (sdiff_subset_sdiff_left fun (s : ℝ) (hs : s ∈ Z) ↦ hs.1)))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun (t : ℝ) (ht : t ∈ Z \ {t₀}) ↦ by
        simp only [slope_def_field, hut₀, ht.1.2, sub_zero, zero_div]))
  exact quasiDeriv_ne_zero_of_eq_zero continuousOn_const (continuousOn_const.sub hV)
    h.isSturmLiouvilleSolOn h.exists_ne_zero ht₀ hut₀ hdu₀

/-- Finiteness of the interior zero set `{t ∈ Ioo a b | u t = 0}` of a linear Dirichlet
solution when `V` is continuous on `[a, b]`. -/
theorem IsLinearDirichletSolOn.finite_Ioo_zero_set (hV : ContinuousOn V (Icc a b))
    (h : IsLinearDirichletSolOn V lam a b u) : {t ∈ Ioo a b | u t = 0}.Finite :=
  (h.finite_zero_set hV).subset fun _ ht ↦ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩

/-- A pair `(lam, u)` is a **`j`-th linear Dirichlet eigenpair** (`j ≥ 1`) for potential `V` on
`[a, b]` if `0 < j`, `u` is a linear Dirichlet solution at `lam` on `[a, b]`, its interior zero
set `{t ∈ Ioo a b | u t = 0}` is finite, and its cardinality equals `j - 1`. -/
@[expose]
def IsLinearDirichletEigenpair (V : ℝ → ℝ) (a b : ℝ) (j : ℕ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < j ∧ IsLinearDirichletSolOn V lam a b u ∧
    {t ∈ Ioo a b | u t = 0}.Finite ∧ {t ∈ Ioo a b | u t = 0}.ncard = j - 1

/-- Definitional unfolding of `ODE.IsLinearDirichletEigenpair`. -/
theorem isLinearDirichletEigenpair_def (V : ℝ → ℝ) (a b : ℝ) (j : ℕ) (lam : ℝ) (u : ℝ → ℝ) :
    IsLinearDirichletEigenpair V a b j lam u =
      (0 < j ∧ IsLinearDirichletSolOn V lam a b u ∧
        {t ∈ Ioo a b | u t = 0}.Finite ∧ {t ∈ Ioo a b | u t = 0}.ncard = j - 1) := rfl

/-- Characterization of `ODE.IsLinearDirichletEigenpair`. -/
@[simp, grind =]
theorem isLinearDirichletEigenpair_iff {V : ℝ → ℝ} {a b : ℝ} {j : ℕ} {lam : ℝ} {u : ℝ → ℝ} :
    IsLinearDirichletEigenpair V a b j lam u ↔
      0 < j ∧ IsLinearDirichletSolOn V lam a b u ∧
        {t ∈ Ioo a b | u t = 0}.Finite ∧ {t ∈ Ioo a b | u t = 0}.ncard = j - 1 := Iff.rfl

/-- Nonzero scalar multiplication preserves `ODE.IsLinearDirichletEigenpair`. -/
theorem IsLinearDirichletEigenpair.const_mul {j : ℕ}
    (h : IsLinearDirichletEigenpair V a b j lam u) {c : ℝ} (hc : c ≠ 0) :
    IsLinearDirichletEigenpair V a b j lam (fun t ↦ c * u t) := by
  have hzeros : {t ∈ Ioo a b | c * u t = 0} = {t ∈ Ioo a b | u t = 0} := by
    ext t; simp [mul_eq_zero, hc]
  exact ⟨h.1, h.2.1.const_mul hc, hzeros ▸ h.2.2.1, hzeros ▸ h.2.2.2⟩

/-- Agreement on `Icc a b` preserves `ODE.IsLinearDirichletEigenpair`. -/
theorem IsLinearDirichletEigenpair.congr {j : ℕ}
    (h : IsLinearDirichletEigenpair V a b j lam u) (huv : EqOn u v (Icc a b)) :
    IsLinearDirichletEigenpair V a b j lam v := by
  have hzeros : {t ∈ Ioo a b | v t = 0} = {t ∈ Ioo a b | u t = 0} := by
    ext t; exact and_congr_right fun ht ↦ by rw [huv (Ioo_subset_Icc_self ht)]
  exact ⟨h.1, h.2.1.congr huv, hzeros ▸ h.2.2.1, hzeros ▸ h.2.2.2⟩

end LinearDirichletDefs

/-! ### Linear Prüfer Phase Shooting and Eigenvalue Construction -/

section LinearPruferShooting

private lemma abs_linearPruferRhs_sub_le (q₁ q₂ y₁ y₂ : ℝ) :
    |(Real.cos y₁ ^ 2 + q₁ * Real.sin y₁ ^ 2) - (Real.cos y₂ ^ 2 + q₂ * Real.sin y₂ ^ 2)| ≤
      |q₁ - q₂| + 2 * (|q₂| + 1) * |y₁ - y₂| := by
  have hc₁ : Real.cos y₁ ^ 2 = 1 - Real.sin y₁ ^ 2 := by linarith [Real.sin_sq_add_cos_sq y₁]
  have hc₂ : Real.cos y₂ ^ 2 = 1 - Real.sin y₂ ^ 2 := by linarith [Real.sin_sq_add_cos_sq y₂]
  have hid : (Real.cos y₁ ^ 2 + q₁ * Real.sin y₁ ^ 2) - (Real.cos y₂ ^ 2 + q₂ * Real.sin y₂ ^ 2) =
      (q₁ - q₂) * Real.sin y₁ ^ 2 + (q₂ - 1) * (Real.sin y₁ ^ 2 - Real.sin y₂ ^ 2) := by
    rw [hc₁, hc₂]; ring
  have hsin_sq : |Real.sin y₁ ^ 2 - Real.sin y₂ ^ 2| ≤ 2 * |y₁ - y₂| := by
    calc |Real.sin y₁ ^ 2 - Real.sin y₂ ^ 2|
        = |Real.sin y₁ + Real.sin y₂| * |Real.sin y₁ - Real.sin y₂| := by rw [← abs_mul]; ring_nf
      _ ≤ (|Real.sin y₁| + |Real.sin y₂|) * |y₁ - y₂| :=
          mul_le_mul (abs_add_le _ _) (Real.abs_sin_sub_sin_le _ _)
            (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (1 + 1) * |y₁ - y₂| := mul_le_mul_of_nonneg_right
          (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)) (abs_nonneg _)
      _ = 2 * |y₁ - y₂| := by ring
  rw [hid]
  have h1 : |(q₁ - q₂) * Real.sin y₁ ^ 2| ≤ |q₁ - q₂| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin y₁))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one _)
  have h2 : |(q₂ - 1) * (Real.sin y₁ ^ 2 - Real.sin y₂ ^ 2)| ≤ 2 * (|q₂| + 1) * |y₁ - y₂| := by
    rw [abs_mul]
    calc |q₂ - 1| * |Real.sin y₁ ^ 2 - Real.sin y₂ ^ 2|
        ≤ (|q₂| + 1) * (2 * |y₁ - y₂|) := by
          gcongr; simpa only [abs_one] using abs_sub q₂ 1
      _ = 2 * (|q₂| + 1) * |y₁ - y₂| := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma exists_linearPruferPhase_Icc {V : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b)) :
    ∃ θ : ℝ → ℝ, θ a = 0 ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt θ (Real.cos (θ t) ^ 2 + (lam - V t) * Real.sin (θ t) ^ 2) (Icc a b) t := by
  let Vext : ℝ → ℝ := fun s ↦ V (Set.projIcc a b hab (a + s))
  have hVext_cont : Continuous Vext :=
    continuousOn_iff_continuous_domRestrict.1 hV |>.comp
      (continuous_projIcc.comp (continuous_const.add continuous_id))
  let f : ℝ → ℝ → ℝ := fun s y ↦ Real.cos y ^ 2 + (lam - Vext s) * Real.sin y ^ 2
  let L : ℝ → ℝ := fun s ↦ 2 * (|lam - Vext s| + 1)
  have hL : ContinuousOn L (Ici 0) :=
    (continuous_const.mul ((continuous_abs.comp (continuous_const.sub hVext_cont)).add
      continuous_const)).continuousOn
  have hf_cont : ∀ u : ℝ, ContinuousOn (fun s ↦ f s u) (Ici 0) := fun u ↦
    (continuous_const.add ((continuous_const.sub hVext_cont).mul continuous_const)).continuousOn
  have hf_lip : ∀ s ∈ Ici 0, ∀ u v : ℝ, ‖f s u - f s v‖ ≤ L s * ‖u - v‖ := fun s _ u v ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [sub_self, abs_zero, zero_add] using
      abs_linearPruferRhs_sub_le (lam - Vext s) (lam - Vext s) u v
  obtain ⟨Y, hY, _⟩ := existsUnique_isGlobalODESolutionIci hL hf_cont hf_lip (0 : ℝ)
  refine ⟨fun t ↦ Y (t - a), by simpa only [sub_self] using hY.apply_zero, fun t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ s - a) (Icc a b) (Ici 0) := fun _ hs ↦ sub_nonneg.2 hs.1
  have hcomp := (hY.hasDerivWithinAt (sub_nonneg.2 ht.1)).comp t
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt hmaps
  have hV_eq : Vext (t - a) = V t := by simp only [Vext, add_sub_cancel, Set.projIcc_of_mem hab ht]
  simpa only [Function.comp_def, id_eq, mul_one, f, hV_eq] using hcomp

/-- Canonical **linear Prüfer phase** `θ(t)` on `[a, b]` solving
`θ'(t) = cos(θ(t))^2 + (lam - V(t)) * sin(θ(t))^2` with `θ(a) = 0` (defined as `0` outside the
valid regime `a < b ∧ ContinuousOn V (Icc a b)`). -/
noncomputable def linearPruferPhase (V : ℝ → ℝ) (lam a b t : ℝ) : ℝ := by
  classical
  exact if h : a < b ∧ ContinuousOn V (Icc a b) then
    Classical.choose (exists_linearPruferPhase_Icc (lam := lam) h.1.le h.2) t
  else 0

/-- At `t = a`, `ODE.linearPruferPhase` vanishes. -/
@[simp]
theorem linearPruferPhase_left (V : ℝ → ℝ) (lam a b : ℝ) :
    linearPruferPhase V lam a b a = 0 := by
  dsimp only [linearPruferPhase]; split_ifs with h
  · exact (Classical.choose_spec (exists_linearPruferPhase_Icc (lam := lam) h.1.le h.2)).1
  · rfl

/-- Within-`Icc a b` phase differential equation satisfied by `ODE.linearPruferPhase`. -/
theorem hasDerivWithinAt_linearPruferPhase {V : ℝ → ℝ} {lam a b : ℝ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (linearPruferPhase V lam a b)
      (Real.cos (linearPruferPhase V lam a b t) ^ 2 +
        (lam - V t) * Real.sin (linearPruferPhase V lam a b t) ^ 2) (Icc a b) t := by
  have heq : EqOn (linearPruferPhase V lam a b)
      (Classical.choose (exists_linearPruferPhase_Icc (lam := lam) hab.le hV)) (Icc a b) := by
    intro s _; dsimp only [linearPruferPhase]; split_ifs with h'
    · rfl
    · exact absurd ⟨hab, hV⟩ h'
  have hd := (Classical.choose_spec (exists_linearPruferPhase_Icc (lam := lam) hab.le hV)).2 t ht
  simpa only [heq ht] using hd.congr heq (heq ht)

/-- Continuity of `ODE.linearPruferPhase V lam a b` on `Icc a b`. -/
theorem continuousOn_linearPruferPhase {V : ℝ → ℝ} {lam a b : ℝ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b)) :
    ContinuousOn (linearPruferPhase V lam a b) (Icc a b) :=
  fun _ ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV ht).continuousWithinAt

/-- Canonical **linear Prüfer amplitude** `r(t)` associated to `ODE.linearPruferPhase V lam a b`. -/
noncomputable def linearPruferAmp (V : ℝ → ℝ) (lam a b t : ℝ) : ℝ :=
  Real.exp (∫ s in a..t,
    (1 - (lam - V s)) * Real.sin (linearPruferPhase V lam a b s) *
      Real.cos (linearPruferPhase V lam a b s))

@[simp]
private lemma linearPruferAmp_left (V : ℝ → ℝ) (lam a b : ℝ) :
    linearPruferAmp V lam a b a = 1 := by simp [linearPruferAmp]

/-- The canonical pair `(linearPruferAmp, linearPruferPhase)` solves `ODE.IsPruferSolOn` for
`(1, lam - V)` on `Icc a b`. -/
theorem isPruferSolOn_linearPrufer {V : ℝ → ℝ} {lam a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) :
    IsPruferSolOn (fun _ ↦ 1) (fun t ↦ lam - V t)
      (linearPruferAmp V lam a b) (linearPruferPhase V lam a b) (Icc a b) := by
  have hθc : ContinuousOn (linearPruferPhase V lam a b) (Icc a b) :=
    continuousOn_linearPruferPhase hab hV
  let g : ℝ → ℝ := fun s ↦
    (1 - (lam - V s)) * Real.sin (linearPruferPhase V lam a b s) *
      Real.cos (linearPruferPhase V lam a b s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (((continuousOn_const.sub (continuousOn_const.sub hV)).mul
      (Real.continuous_sin.comp_continuousOn hθc)).mul
        (Real.continuous_cos.comp_continuousOn hθc))
  rw [isPruferSolOn_iff]; intro t ht
  refine ⟨zero_lt_one, Real.exp_pos _,
    by simpa only [div_one] using hasDerivWithinAt_linearPruferPhase hab hV ht, ?_⟩
  refine ((hasDerivWithinAt_primitive_Icc hab hg_cont ht).exp).congr_deriv ?_
  dsimp only [linearPruferAmp, g]; rw [inv_one]; ring

/-- **Phase level-crossing barrier**: if `θ` is continuous on `[a, b]` and satisfies the Prüfer
phase ODE for `p = 1`, `q = q` on `[a, b]` with `k * π ≤ θ t₀` at `t₀ ∈ [a, b)`, then
`k * π < θ t` for all `t ∈ (t₀, b]`. -/
theorem pruferPhase_gt_int_mul_pi {q θ : ℝ → ℝ} {a b t₀ : ℝ} {k : ℤ}
    (hθ_cont : ContinuousOn θ (Icc a b))
    (hθ_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt θ (Real.cos (θ t) ^ 2 + q t * Real.sin (θ t) ^ 2) (Icc a b) t)
    (ht₀ : t₀ ∈ Ico a b) (hk₀ : (k : ℝ) * Real.pi ≤ θ t₀) :
    ∀ t ∈ Ioc t₀ b, (k : ℝ) * Real.pi < θ t := by
  have hk_deriv : ∀ s ∈ Icc a b, θ s = (k : ℝ) * Real.pi →
      HasDerivWithinAt θ 1 (Icc a b) s := fun s hs hθs ↦ by
    have hsin : Real.sin (θ s) = 0 := by rw [hθs]; exact Real.sin_int_mul_pi k
    have hcos_sq : Real.cos (θ s) ^ 2 = 1 := by
      have hsq := Real.sin_sq_add_cos_sq (θ s); rw [hsin] at hsq; linarith
    simpa only [hcos_sq, hsin, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] using hθ_deriv s hs
  intro t ht; by_contra hle; push Not at hle
  let S : Set ℝ := {s ∈ Ioc t₀ b | θ s ≤ (k : ℝ) * Real.pi}
  have hS_ne : S.Nonempty := ⟨t, ht, hle⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1.le⟩
  let t₁ : ℝ := sInf S
  have ht₀_lt : t₀ < t₁ := by
    have hex_delta : ∃ δ > 0, ∀ s ∈ Ioc t₀ b, s < t₀ + δ → (k : ℝ) * Real.pi < θ s := by
      rcases lt_or_eq_of_le hk₀ with hgt | heq
      · have hev := (hθ_cont t₀ (Ico_subset_Icc_self ht₀)).eventually (Ioi_mem_nhds hgt)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        exact ⟨δ, hδ_pos, fun s hs hlt ↦ hδ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith) ⟨ht₀.1.trans hs.1.le, hs.2⟩⟩
      · have hev := (hasDerivWithinAt_iff_tendsto_slope.1
          (hk_deriv t₀ (Ico_subset_Icc_self ht₀) heq.symm)).eventually
            (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        refine ⟨δ, hδ_pos, fun s hs hlt ↦ ?_⟩
        have hpos := hδ (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith)
          ⟨⟨ht₀.1.trans hs.1.le, hs.2⟩, hs.1.ne'⟩
        rw [slope_def_field, ← heq] at hpos
        have hmul := mul_pos hpos (sub_pos.2 hs.1)
        rw [div_mul_cancel₀ _ (sub_pos.2 hs.1).ne'] at hmul; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := hex_delta
    have hle_inf : t₀ + δ ≤ t₁ := le_csInf hS_ne fun s hs ↦ by
      by_contra hlt; exact (hδ s hs.1 (not_le.1 hlt)).not_ge hs.2
    linarith
  have ht₁_le_b : t₁ ≤ b := (csInf_le hS_bdd ⟨ht, hle⟩).trans ht.2
  have ht₁_icc : t₁ ∈ Icc a b := ⟨ht₀.1.trans ht₀_lt.le, ht₁_le_b⟩
  have hne : (𝓝[Ioo t₀ t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo ht₀_lt.ne]; exact right_mem_Icc.2 ht₀_lt.le
  have ht₁_le_k : θ t₁ ≤ (k : ℝ) * Real.pi := by
    have hcl := mem_closure_iff_nhdsWithin_neBot.1 (csInf_mem_closure hS_ne hS_bdd)
    exact le_of_tendsto ((hθ_cont t₁ ht₁_icc).mono_left
      (nhdsWithin_mono t₁ fun (s : ℝ) (hs : s ∈ S) ↦ ⟨ht₀.1.trans hs.1.1.le, hs.1.2⟩))
      (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ S) ↦ hs.2)
  have hgt_ioo : ∀ s ∈ Ioo t₀ t₁, (k : ℝ) * Real.pi < θ s := fun s hs ↦ by
    by_contra hlt
    exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_le_b⟩, not_lt.1 hlt⟩).not_gt hs.2
  have ht₁_ge_k : (k : ℝ) * Real.pi ≤ θ t₁ :=
    ge_of_tendsto ((hθ_cont t₁ ht₁_icc).mono_left (nhdsWithin_mono t₁ fun (s : ℝ)
      (hs : s ∈ Ioo t₀ t₁) ↦ ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht₁_le_b⟩))
      (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦ (hgt_ioo s hs).le)
  have ht₁_eq : θ t₁ = (k : ℝ) * Real.pi := le_antisymm ht₁_le_k ht₁_ge_k
  have hd₁ := (hasDerivWithinAt_iff_tendsto_slope.1 (hk_deriv t₁ ht₁_icc ht₁_eq)).mono_left
    (nhdsWithin_mono t₁ fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦
      ⟨⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht₁_le_b⟩, hs.2.ne⟩)
  have hle_zero : (1 : ℝ) ≤ 0 := le_of_tendsto hd₁ (eventually_nhdsWithin_of_forall
    fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦ by
      rw [slope_def_field, ht₁_eq]
      exact div_nonpos_of_nonneg_of_nonpos (sub_pos.2 (hgt_ioo s hs)).le (sub_neg.2 hs.2).le)
  exact not_lt_of_ge hle_zero zero_lt_one

private lemma linearPruferPhase_pos {V : ℝ → ℝ} {lam a b t : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) (ht : t ∈ Ioc a b) :
    0 < linearPruferPhase V lam a b t := by
  simpa using pruferPhase_gt_int_mul_pi (k := 0) (continuousOn_linearPruferPhase (lam := lam)
    hab hV) (fun s hs ↦ hasDerivWithinAt_linearPruferPhase hab hV hs) ⟨le_rfl, hab⟩ (by simp) t ht

private lemma linearPruferPhase_lt_of_le_end {V : ℝ → ℝ} {lam a b : ℝ} {k : ℤ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) (hkb : linearPruferPhase V lam a b b ≤ (k : ℝ) * Real.pi)
    {t : ℝ} (ht : t ∈ Ico a b) :
    linearPruferPhase V lam a b t < (k : ℝ) * Real.pi := by
  by_contra hge; push Not at hge
  exact (pruferPhase_gt_int_mul_pi (k := k) (continuousOn_linearPruferPhase (lam := lam)
    hab hV) (fun s hs ↦ hasDerivWithinAt_linearPruferPhase hab hV hs) ht hge b
    ⟨ht.2, le_rfl⟩).not_ge hkb

private lemma linearPruferPhase_injOn_int_mul_pi {V : ℝ → ℝ} {lam a b : ℝ} {k : ℤ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b)
    (ht₂ : t₂ ∈ Icc a b) (h₁ : linearPruferPhase V lam a b t₁ = (k : ℝ) * Real.pi)
    (h₂ : linearPruferPhase V lam a b t₂ = (k : ℝ) * Real.pi) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd h₂ (pruferPhase_gt_int_mul_pi (k := k) (continuousOn_linearPruferPhase
      (lam := lam) hab hV) (fun s hs ↦ hasDerivWithinAt_linearPruferPhase hab hV hs)
      ⟨ht₁.1, hlt.trans_le ht₂.2⟩ h₁.ge t₂ ⟨hlt, ht₂.2⟩).ne'
  · rfl
  · exact absurd h₁ (pruferPhase_gt_int_mul_pi (k := k) (continuousOn_linearPruferPhase
      (lam := lam) hab hV) (fun s hs ↦ hasDerivWithinAt_linearPruferPhase hab hV hs)
      ⟨ht₂.1, hgt.trans_le ht₁.2⟩ h₂.ge t₁ ⟨hgt, ht₁.2⟩).ne'

private lemma ncard_zeros_linearPrufer {V : ℝ → ℝ} {lam a b : ℝ} {m : ℕ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (hθb : linearPruferPhase V lam a b b = (m : ℝ) * Real.pi) :
    let v : ℝ → ℝ := fun t ↦ linearPruferAmp V lam a b t * Real.sin (linearPruferPhase V lam a b t)
    {t ∈ Ioo a b | v t = 0}.Finite ∧ {t ∈ Ioo a b | v t = 0}.ncard = m - 1 := by
  intro v
  have hp := isPruferSolOn_linearPrufer (V := V) (lam := lam) hab hV
  have hθc := continuousOn_linearPruferPhase (V := V) (lam := lam) hab hV
  have hθa : linearPruferPhase V lam a b a = 0 := linearPruferPhase_left V lam a b
  have hex_at : ∀ n ∈ Finset.Ico 1 m, ∃ t ∈ Ioo a b,
      linearPruferPhase V lam a b t = (n : ℝ) * Real.pi := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have hlt_pi : (0 : ℝ) < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.2 hn.1) Real.pi_pos
    have hpi_lt : (n : ℝ) * Real.pi < (m : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.2 hn.2) Real.pi_pos
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc hab.le hθc
      (by rw [hθa, hθb]; exact ⟨hlt_pi.le, hpi_lt.le⟩)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun hta ↦ ?_, lt_of_le_of_ne ht.2 fun htb ↦ ?_⟩, hθt⟩
    · rw [← hta, hθa] at hθt; linarith
    · rw [htb, hθb] at hθt; linarith
  classical
  let g : ℕ → ℝ := fun n ↦ if h : n ∈ Finset.Ico 1 m then Classical.choose (hex_at n h) else 0
  have hg_spec : ∀ n ∈ Finset.Ico 1 m,
      g n ∈ Ioo a b ∧ linearPruferPhase V lam a b (g n) = (n : ℝ) * Real.pi := fun n hn ↦ by
    dsimp only [g]; split_ifs; exact Classical.choose_spec (hex_at n hn)
  have himg_eq : {t ∈ Ioo a b | v t = 0} = g '' (Finset.Ico 1 m : Set ℕ) := by
    ext t; constructor
    · rintro ⟨ht, hvt⟩
      obtain ⟨k, hk⟩ := (hp.mul_sin_eq_zero_iff_exists_int_mul_pi (Ioo_subset_Icc_self ht)).1 hvt
      have hk_pos : 0 < k := by
        have hpos := linearPruferPhase_pos (V := V) (lam := lam) hab hV ⟨ht.1, ht.2.le⟩
        rw [hk] at hpos; exact Int.cast_pos.1 (pos_of_mul_pos_left hpos Real.pi_pos.le)
      have hk_lt : k < (m : ℤ) := by
        have hlt := linearPruferPhase_lt_of_le_end (k := m) hab hV (by simpa using hθb.le)
          ⟨ht.1.le, ht.2⟩
        rw [hk] at hlt; exact Int.cast_lt.1 (lt_of_mul_lt_mul_right hlt Real.pi_pos.le)
      lift k to ℕ using hk_pos.le with n
      have hn_mem : n ∈ Finset.Ico 1 m := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      obtain ⟨hgn_mem, hgn_eq⟩ := hg_spec n hn_mem
      exact ⟨n, hn_mem, linearPruferPhase_injOn_int_mul_pi (k := n) hab hV
        (Ioo_subset_Icc_self hgn_mem) (Ioo_subset_Icc_self ht)
        (by simpa using hgn_eq) (by simpa using hk)⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨hgn_mem, hgn_eq⟩ := hg_spec n hn
      exact ⟨hgn_mem, (hp.mul_sin_eq_zero_iff_exists_int_mul_pi
        (Ioo_subset_Icc_self hgn_mem)).2 ⟨n, by simpa using hgn_eq⟩⟩
  have hinj : InjOn g (Finset.Ico 1 m : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 := (hg_spec n₁ hn₁).2; have h2 := (hg_spec n₂ hn₂).2; rw [heq] at h1
    exact Nat.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' (h1.symm.trans h2))
  rw [himg_eq]
  exact ⟨(Finset.finite_toSet _).image g,
    by rw [hinj.ncard_image, Set.ncard_coe_finset, Nat.card_Ico]⟩

private lemma linearPruferSol_isLinearDirichletSolOn {V : ℝ → ℝ} {lam a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) {k : ℤ}
    (hθb : linearPruferPhase V lam a b b = (k : ℝ) * Real.pi) :
    IsLinearDirichletSolOn V lam a b
      (fun t ↦ linearPruferAmp V lam a b t * Real.sin (linearPruferPhase V lam a b t)) := by
  let v : ℝ → ℝ := fun t ↦ linearPruferAmp V lam a b t * Real.sin (linearPruferPhase V lam a b t)
  let v₁ : ℝ → ℝ := fun t ↦ linearPruferAmp V lam a b t * Real.cos (linearPruferPhase V lam a b t)
  have hsl := (isPruferSolOn_linearPrufer (V := V) (lam := lam) hab hV).isSturmLiouvilleSolOn
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hv_deriv : EqOn (derivWithin v (Icc a b)) v₁ (Icc a b) := fun t ht ↦ by
    simpa only [div_one] using (hsl.hasDerivWithinAt_left ht).derivWithin (hU t ht)
  have hsl' : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) v
      (derivWithin v (Icc a b)) (Icc a b) := by
    rw [isSturmLiouvilleSolOn_iff] at hsl ⊢; intro t ht
    obtain ⟨hp, hl, hr⟩ := hsl t ht
    exact ⟨hp, by simpa only [hv_deriv ht] using hl, hr.congr hv_deriv (hv_deriv ht)⟩
  have hv₁a : v₁ a = 1 := by simp [v₁]
  have hne : ∃ t ∈ Icc a b, v t ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : derivWithin v (Icc a b) a = 0 :=
      ((hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr (fun t ht ↦ hall t ht)
        (hall a (left_mem_Icc.2 hab.le))).derivWithin (hU a (left_mem_Icc.2 hab.le))
    exact one_ne_zero (by rw [← hv₁a, ← hv_deriv (left_mem_Icc.2 hab.le), hzero])
  exact ⟨hsl', by simp only [linearPruferPhase_left, Real.sin_zero, mul_zero],
    by simp only [hθb, Real.sin_int_mul_pi, mul_zero], hne⟩

private lemma isLinearDirichletEigenpair_of_linearPruferPhase_eq {V : ℝ → ℝ} {lam a b : ℝ}
    {j : ℕ} (hab : a < b) (hV : ContinuousOn V (Icc a b)) (hj : 0 < j)
    (hθb : linearPruferPhase V lam a b b = (j : ℝ) * Real.pi) :
    IsLinearDirichletEigenpair V a b j lam
      (fun t ↦ linearPruferAmp V lam a b t * Real.sin (linearPruferPhase V lam a b t)) := by
  have hnc := ncard_zeros_linearPrufer hab hV hθb
  exact ⟨hj, linearPruferSol_isLinearDirichletSolOn hab hV (k := (j : ℤ)) (by simpa using hθb),
    hnc.1, hnc.2⟩

private lemma exists_linearPruferPhase_nat_of_isLinearDirichletSolOn {V : ℝ → ℝ} {lam a b : ℝ}
    {u : ℝ → ℝ} (hV : ContinuousOn V (Icc a b)) (hu : IsLinearDirichletSolOn V lam a b u) :
    ∃ m : ℕ, 0 < m ∧ linearPruferPhase V lam a b b = (m : ℝ) * Real.pi ∧
      IsLinearDirichletEigenpair V a b m lam u := by
  have hab : a < b := hu.lt
  let v : ℝ → ℝ := fun t ↦ linearPruferAmp V lam a b t * Real.sin (linearPruferPhase V lam a b t)
  have hsl_v := (isPruferSolOn_linearPrufer (V := V) (lam := lam) hab hV).isSturmLiouvilleSolOn
  set c : ℝ := derivWithin u (Icc a b) a
  have hu_eq_cv : ∀ t ∈ Icc a b, u t = c * v t := fun t ht ↦
    (eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (continuousOn_const.sub hV)
      hu.isSturmLiouvilleSolOn (hsl_v.const_mul c) (left_mem_Icc.2 hab.le)
      (by simp [hu.eq_zero_left]) (by simp [c]) t ht).1
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨t, ht, hut⟩ := hu.exists_ne_zero; exact hut (by simp [hu_eq_cv t ht, hc0])
  have hvb : v b = 0 := by
    have hub := hu.eq_zero_right; rw [hu_eq_cv b (right_mem_Icc.2 hab.le)] at hub
    exact (mul_eq_zero.1 hub).resolve_left hc_ne
  obtain ⟨k, hk⟩ := ((isPruferSolOn_linearPrufer (V := V) (lam := lam) hab
    hV).mul_sin_eq_zero_iff_exists_int_mul_pi (right_mem_Icc.2 hab.le)).1 hvb
  have hk_pos : 0 < k := by
    have hpos := linearPruferPhase_pos (V := V) (lam := lam) hab hV ⟨hab, le_rfl⟩
    rw [hk] at hpos; exact Int.cast_pos.1 (pos_of_mul_pos_left hpos Real.pi_pos.le)
  lift k to ℕ using hk_pos.le with m
  have hm_pos : 0 < m := by omega
  have hnc := ncard_zeros_linearPrufer hab hV (by simpa using hk)
  have hzeros : {t ∈ Ioo a b | u t = 0} = {t ∈ Ioo a b | v t = 0} := by
    ext t; exact and_congr_right fun ht ↦ by
      rw [hu_eq_cv t (Ioo_subset_Icc_self ht), mul_eq_zero, or_iff_right hc_ne]
  exact ⟨m, hm_pos, by simpa using hk, hm_pos, hu, hzeros ▸ hnc.1, hzeros ▸ hnc.2⟩

private lemma linearPruferPhase_eq_of_isLinearDirichletEigenpair {V : ℝ → ℝ} {lam a b : ℝ}
    {j : ℕ} {u : ℝ → ℝ} (hV : ContinuousOn V (Icc a b))
    (hpair : IsLinearDirichletEigenpair V a b j lam u) :
    linearPruferPhase V lam a b b = (j : ℝ) * Real.pi := by
  obtain ⟨m, hm, hθb, hpair_m⟩ := exists_linearPruferPhase_nat_of_isLinearDirichletSolOn hV
    hpair.2.1
  have hcard : m - 1 = j - 1 := hpair_m.2.2.2.symm.trans hpair.2.2.2
  have hm_eq : m = j := by have := hpair.1; omega
  simpa [hm_eq] using hθb

private lemma continuous_linearPruferPhase_right {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) :
    Continuous (fun lam ↦ linearPruferPhase V lam a b b) := by
  obtain ⟨M, _, hVM⟩ := exists_nonneg_bound_abs_Icc hV
  rw [continuous_iff_continuousAt]; intro lam₀
  let K : ℝ := 2 * (|lam₀| + M + 1)
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ lam : ℝ,
      |linearPruferPhase V lam a b b - linearPruferPhase V lam₀ a b b| ≤
        |lam - lam₀| * (b - a) * Real.exp (K * (b - a)) := fun lam ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0)
      (f := fun t ↦ linearPruferPhase V lam a b t - linearPruferPhase V lam₀ a b t)
      (f' := fun t ↦
        (Real.cos (linearPruferPhase V lam a b t) ^ 2 +
          (lam - V t) * Real.sin (linearPruferPhase V lam a b t) ^ 2) -
        (Real.cos (linearPruferPhase V lam₀ a b t) ^ 2 +
          (lam₀ - V t) * Real.sin (linearPruferPhase V lam₀ a b t) ^ 2))
      (K := K) (ε := |lam - lam₀|) (left_mem_Icc.2 hab.le)
      (fun t ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV ht).sub
        (hasDerivWithinAt_linearPruferPhase hab hV ht))
      (by simp)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hstep := abs_linearPruferRhs_sub_le (lam - V t) (lam₀ - V t)
          (linearPruferPhase V lam a b t) (linearPruferPhase V lam₀ a b t)
        have hq : |(lam - V t) - (lam₀ - V t)| = |lam - lam₀| := by ring_nf
        have hq2 : |lam₀ - V t| + 1 ≤ |lam₀| + M + 1 := by linarith [abs_sub lam₀ (V t), hVM t ht]
        rw [hq] at hstep
        have h2 : 2 * (|lam₀ - V t| + 1) ≤ K := by dsimp [K]; linarith
        nlinarith [abs_nonneg (linearPruferPhase V lam a b t - linearPruferPhase V lam₀ a b t)])
      b (right_mem_Icc.2 hab.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab.le)] at hgr
    exact hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp hK (abs_nonneg _))
  have htend : Tendsto (fun lam ↦ |lam - lam₀| * (b - a) * Real.exp (K * (b - a)))
      (𝓝 lam₀) (𝓝 0) := by
    have hsub : Tendsto (fun lam ↦ |lam - lam₀|) (𝓝 lam₀) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((continuous_sub_right lam₀).abs.continuousAt (x := lam₀)).tendsto
    simpa only [zero_mul] using (hsub.mul_const (b - a)).mul_const (Real.exp (K * (b - a)))
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun lam ↦ by simpa [Real.norm_eq_abs] using hbound lam) htend)

private lemma strictMono_linearPruferPhase_right {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) :
    StrictMono (fun lam ↦ linearPruferPhase V lam a b b) := by
  intro lam₁ lam₂ hlam
  obtain ⟨M, _, hVM⟩ := exists_nonneg_bound_abs_Icc hV
  let θ₁ := linearPruferPhase V lam₁ a b
  let θ₂ := linearPruferPhase V lam₂ a b
  let F₂ : ℝ → ℝ → ℝ := fun t y ↦ Real.cos y ^ 2 + (lam₂ - V t) * Real.sin y ^ 2
  let K : ℝ := 2 * (|lam₂| + M + 1)
  have hK : 0 ≤ K := by positivity
  have hF₂_lip : ∀ t ∈ Ioo a b, ∀ y₁ y₂, |F₂ t y₁ - F₂ t y₂| ≤ K * |y₁ - y₂| :=
    fun t ht y₁ y₂ ↦ by
      have hstep := abs_linearPruferRhs_sub_le (lam₂ - V t) (lam₂ - V t) y₁ y₂
      rw [sub_self, abs_zero, zero_add] at hstep
      have hq2 : |lam₂ - V t| + 1 ≤ |lam₂| + M + 1 := by
        linarith [abs_sub lam₂ (V t), hVM t (Ioo_subset_Icc_self ht)]
      exact hstep.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _))
  have hθ₁c : ContinuousOn θ₁ (Icc a b) := continuousOn_linearPruferPhase hab hV
  have hθ₂c : ContinuousOn θ₂ (Icc a b) := continuousOn_linearPruferPhase hab hV
  have hev := (hθ₁c a (left_mem_Icc.2 hab.le)).eventually
    (Iio_mem_nhds (show θ₁ a < Real.pi by
      dsimp [θ₁]; rw [linearPruferPhase_left]; exact Real.pi_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let δ : ℝ := min (ε / 2) ((b - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.2 hab))
  have hδ_lt : a + δ < b := by linarith [min_le_right (ε / 2) ((b - a) / 2)]
  have hsub₁ : Icc a (a + δ) ⊆ Icc a b := Icc_subset_Icc_right hδ_lt.le
  have hsub₂ : Icc (a + δ) b ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
  have hsin_pos : ∀ t ∈ Ioo a (a + δ), 0 < Real.sin (θ₁ t) := fun t ht ↦ by
    have hgt : 0 < θ₁ t := linearPruferPhase_pos hab hV ⟨ht.1, ht.2.le.trans hδ_lt.le⟩
    have hlt : θ₁ t < Real.pi := hε (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      exact (sub_lt_iff_lt_add'.2 ht.2).trans_le ((min_le_left _ _).trans (half_lt_self hε_pos).le))
      ⟨ht.1.le, ht.2.le.trans hδ_lt.le⟩
    exact Real.sin_pos_of_pos_of_lt_pi hgt hlt
  have hmid : θ₁ (a + δ) < θ₂ (a + δ) :=
    ode_comparison_lt_of_le_of_strict (F := F₂) hK (hθ₁c.mono hsub₁) (hθ₂c.mono hsub₁)
      (fun t ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV
        (hsub₁ (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (lt_trans ht.2 hδ_lt)))
      (fun t ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV
        (hsub₁ (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (lt_trans ht.2 hδ_lt)))
      (fun t ht ↦ hF₂_lip t ⟨ht.1, lt_trans ht.2 hδ_lt⟩)
      (fun t ht ↦ by
        dsimp only [F₂]
        linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hlam (V t))
          (sq_pos_of_pos (hsin_pos t ht))])
      (fun _ _ ↦ le_rfl) (by simp [θ₁, θ₂]) (a + δ) ⟨by linarith, le_rfl⟩
  exact ode_comparison_lt_of_lt (F := F₂) hK (hθ₁c.mono hsub₂) (hθ₂c.mono hsub₂)
    (fun t ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV
      (hsub₂ (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) ht.2))
    (fun t ht ↦ (hasDerivWithinAt_linearPruferPhase hab hV
      (hsub₂ (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) ht.2))
    (fun t ht ↦ hF₂_lip t ⟨by linarith [ht.1], ht.2⟩)
    (fun t _ ↦ add_le_add_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hlam.le (V t)) (sq_nonneg _)) _)
    (fun _ _ ↦ le_rfl) hmid b (right_mem_Icc.2 hδ_lt.le)

private lemma isLinearDirichletEigenpair_const_zero {a b : ℝ} {j : ℕ} (hab : a < b) (hj : 0 < j) :
    let ω : ℝ := (j : ℝ) * Real.pi / (b - a)
    IsLinearDirichletEigenpair (fun _ ↦ 0) a b j (ω ^ 2) (fun t ↦ Real.sin (ω * (t - a))) := by
  intro ω
  have hba : 0 < b - a := sub_pos.2 hab
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hω : 0 < ω := div_pos (mul_pos hj_pos Real.pi_pos) hba
  let u : ℝ → ℝ := fun t ↦ Real.sin (ω * (t - a))
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ω * (s - a)) ω t := fun t ↦ by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const a).const_mul ω
  have hu_d1_eq : ∀ t ∈ Icc a b, derivWithin u (Icc a b) t = ω * Real.cos (ω * (t - a)) := by
    intro t ht
    exact (((hlin t).sin).congr_deriv (mul_comm _ _)).hasDerivWithinAt.derivWithin (hU t ht)
  have hu_d2 : ∀ t ∈ Icc a b,
      derivWithin (derivWithin u (Icc a b)) (Icc a b) t + (ω ^ 2 - 0) * u t = 0 := fun t ht ↦ by
    have hd_cos : HasDerivAt (fun s ↦ ω * Real.cos (ω * (s - a)))
        (-(ω ^ 2 * Real.sin (ω * (t - a)))) t :=
      (((hlin t).cos).const_mul ω).congr_deriv (by ring)
    have hd_w : derivWithin (derivWithin u (Icc a b)) (Icc a b) t =
        -(ω ^ 2 * Real.sin (ω * (t - a))) :=
      (hd_cos.hasDerivWithinAt.congr hu_d1_eq (hu_d1_eq t ht)).derivWithin (hU t ht)
    rw [hd_w]; dsimp [u]; ring
  have hne : ∃ t ∈ Icc a b, u t ≠ 0 := by
    let t₀ : ℝ := a + (b - a) / (2 * (j : ℝ))
    have hdiv_nn : 0 ≤ (b - a) / (2 * (j : ℝ)) := div_nonneg hba.le (by positivity)
    have hdiv_le : (b - a) / (2 * (j : ℝ)) ≤ b - a :=
      div_le_self hba.le (by linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj])
    refine ⟨t₀, ⟨by linarith, by linarith⟩, ?_⟩
    have harg : ω * (t₀ - a) = Real.pi / 2 := by
      dsimp [t₀, ω]; field_simp [hba.ne', hj_pos.ne']; ring
    simp [u, harg]
  have hsol : IsLinearDirichletSolOn (fun _ ↦ 0) (ω ^ 2) a b u :=
    (isLinearDirichletSolOn_iff_contDiffOn_two continuousOn_const hab).2
      ⟨(Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn,
       by simp [u], by simp only [u, ω, div_mul_cancel₀ _ hba.ne']; exact Real.sin_nat_mul_pi j,
       hne, hu_d2⟩
  let g : ℕ → ℝ := fun m ↦ a + (m : ℝ) * (b - a) / j
  have hzeros_eq : {t ∈ Ioo a b | u t = 0} = g '' (Finset.Ico 1 j : Set ℕ) := by
    ext t; constructor
    · rintro ⟨ht, hut⟩
      have harg_pos : 0 < ω * (t - a) := mul_pos hω (sub_pos.2 ht.1)
      have harg_lt : ω * (t - a) < (j : ℝ) * Real.pi :=
        (mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 a) hω).trans_eq
          (by dsimp [ω]; field_simp [hba.ne'])
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hut
      have hk_pos : 0 < k :=
        Int.cast_pos.1 (pos_of_mul_pos_left (hk.symm ▸ harg_pos) Real.pi_pos.le)
      have hk_lt : k < (j : ℤ) :=
        Int.cast_lt.1 (lt_of_mul_lt_mul_right (hk.symm ▸ harg_lt) Real.pi_pos.le)
      lift k to ℕ using hk_pos.le with m
      refine ⟨m, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      have hk' : ω * (t - a) = (m : ℝ) * Real.pi := by simpa using hk.symm
      have hzero_eq : ω * (t - a) - (j : ℝ) * (t - a) / (b - a) * Real.pi = 0 := by
        dsimp [ω]; ring
      have hpi : (m : ℝ) = (j : ℝ) * (t - a) / (b - a) := mul_right_cancel₀ Real.pi_pos.ne'
        (by linear_combination -hk' + hzero_eq)
      dsimp [g]; field_simp [hba.ne', hj_pos.ne'] at hpi ⊢; linarith
    · rintro ⟨m, hm, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm.1
      have hm_lt : (m : ℝ) < j := Nat.cast_lt.2 hm.2
      have hdiv_pos : 0 < (m : ℝ) * (b - a) / j := div_pos (mul_pos hm_pos hba) hj_pos
      have hdiv_lt : (m : ℝ) * (b - a) / j < b - a := by rw [div_lt_iff₀ hj_pos]; nlinarith
      refine ⟨⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩, ?_⟩
      have harg : ω * (g m - a) = (m : ℝ) * Real.pi := by
        dsimp [ω, g]; field_simp [hba.ne', hj_pos.ne']; ring
      change Real.sin (ω * (g m - a)) = 0; rw [harg]; exact Real.sin_nat_mul_pi m
  have hinj : InjOn g (Finset.Ico 1 j : Set ℕ) := fun m₁ _ m₂ _ h ↦ by
    dsimp [g] at h
    have h1 : (m₁ : ℝ) * (b - a) / j = (m₂ : ℝ) * (b - a) / j := by linarith
    exact Nat.cast_injective (by field_simp [hba.ne', hj_pos.ne'] at h1; exact h1)
  exact ⟨hj, hsol, by rw [hzeros_eq]; exact (Finset.finite_toSet _).image g,
    by rw [hzeros_eq, hinj.ncard_image, Set.ncard_coe_finset, Nat.card_Ico]⟩

private lemma linearPruferPhase_const_zero {a b : ℝ} {j : ℕ} (hab : a < b) (hj : 0 < j) :
    linearPruferPhase (fun _ ↦ 0) (((j : ℝ) * Real.pi / (b - a)) ^ 2) a b b =
      (j : ℝ) * Real.pi :=
  linearPruferPhase_eq_of_isLinearDirichletEigenpair continuousOn_const
    (isLinearDirichletEigenpair_const_zero hab hj)

private lemma existsUnique_linearDirichletEig_in_Icc {V : ℝ → ℝ} {a b M : ℝ} {j : ℕ}
    (hab : a < b) (hj : 0 < j) (hV : ContinuousOn V (Icc a b)) (hM : 0 ≤ M)
    (hV_bdd : ∀ t ∈ Icc a b, |V t| ≤ M) :
    let lam₀ : ℝ := ((j : ℝ) * Real.pi / (b - a)) ^ 2
    ∃! lam : ℝ, lam ∈ Icc (lam₀ - M) (lam₀ + M) ∧
      ∃ u, IsLinearDirichletEigenpair V a b j lam u := by
  intro lam₀
  have hzero : linearPruferPhase (fun _ ↦ 0) lam₀ a b b = (j : ℝ) * Real.pi :=
    linearPruferPhase_const_zero hab hj
  have hle_left : linearPruferPhase V (lam₀ - M) a b b ≤ (j : ℝ) * Real.pi := by
    rw [← hzero]
    exact (isPruferSolOn_linearPrufer (V := V) (lam := lam₀ - M) hab hV).phase_le
      continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by linarith [(abs_le.1 (hV_bdd t ht)).1])
      (isPruferSolOn_linearPrufer (V := fun _ ↦ 0) (lam := lam₀) hab continuousOn_const)
      (by simp) b (right_mem_Icc.2 hab.le)
  have hle_right : (j : ℝ) * Real.pi ≤ linearPruferPhase V (lam₀ + M) a b b := by
    rw [← hzero]
    exact (isPruferSolOn_linearPrufer (V := fun _ ↦ 0)
        (lam := lam₀) hab continuousOn_const).phase_le continuousOn_const
      (continuousOn_const.sub hV) (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by simp only [Pi.sub_apply]; linarith [(abs_le.1 (hV_bdd t ht)).2])
      (isPruferSolOn_linearPrufer (V := V) (lam := lam₀ + M) hab hV)
      (by simp) b (right_mem_Icc.2 hab.le)
  obtain ⟨lam, hlam_mem, hθ_eq⟩ := intermediate_value_Icc (by linarith : lam₀ - M ≤ lam₀ + M)
    (continuous_linearPruferPhase_right hab hV).continuousOn ⟨hle_left, hle_right⟩
  refine ⟨lam, ⟨hlam_mem, ⟨_, isLinearDirichletEigenpair_of_linearPruferPhase_eq hab hV hj hθ_eq⟩⟩,
    ?_⟩
  rintro lam' ⟨_, u', hu'⟩
  exact (strictMono_linearPruferPhase_right hab hV).injective
    ((linearPruferPhase_eq_of_isLinearDirichletEigenpair hV hu').trans hθ_eq.symm)

private lemma exists_linearDirichletEigenpair {V : ℝ → ℝ} {a b : ℝ} {j : ℕ}
    (hab : a < b) (hj : 0 < j) (hV : ContinuousOn V (Icc a b)) :
    ∃ lam u, IsLinearDirichletEigenpair V a b j lam u := by
  obtain ⟨M, hM, hVM⟩ := exists_nonneg_bound_abs_Icc hV
  obtain ⟨lam, ⟨_, hlam⟩, _⟩ := existsUnique_linearDirichletEig_in_Icc hab hj hV hM hVM
  exact ⟨lam, hlam⟩

/-- The **`j`-th linear Dirichlet eigenvalue** of `u'' + (lam - V(t)) u = 0` on `[a, b]` (defined
as `0` outside `a < b ∧ 0 < j ∧ ContinuousOn V (Icc a b)`). -/
noncomputable def linearDirichletEig (V : ℝ → ℝ) (a b : ℝ) (j : ℕ) : ℝ := by
  classical
  exact if h : a < b ∧ 0 < j ∧ ContinuousOn V (Icc a b) then
    Classical.choose (exists_linearDirichletEigenpair h.1 h.2.1 h.2.2)
  else 0

/-- **Existence of the `j`-th eigenfunction at `ODE.linearDirichletEig V a b j`.** -/
theorem linearDirichletEig_spec {V : ℝ → ℝ} {a b : ℝ} {j : ℕ} (hab : a < b) (hj : 0 < j)
    (hV : ContinuousOn V (Icc a b)) :
    ∃ u : ℝ → ℝ, IsLinearDirichletEigenpair V a b j (linearDirichletEig V a b j) u := by
  dsimp only [linearDirichletEig]; split_ifs with h'
  · exact Classical.choose_spec (exists_linearDirichletEigenpair h'.1 h'.2.1 h'.2.2)
  · exact absurd ⟨hab, hj, hV⟩ h'

/-- **Uniqueness of the `j`-th linear Dirichlet eigenvalue.** Any `lam` admitting a `j`-th linear
Dirichlet eigenpair for `V` on `[a, b]` equals `ODE.linearDirichletEig V a b j`. -/
theorem eq_linearDirichletEig_of_isLinearDirichletEigenpair {V : ℝ → ℝ} {a b : ℝ} {j : ℕ}
    {lam : ℝ} {u : ℝ → ℝ} (hV : ContinuousOn V (Icc a b))
    (hpair : IsLinearDirichletEigenpair V a b j lam u) :
    lam = linearDirichletEig V a b j := by
  have hab : a < b := hpair.2.1.lt
  obtain ⟨u₀, hu₀⟩ := linearDirichletEig_spec hab hpair.1 hV
  exact (strictMono_linearPruferPhase_right hab hV).injective
    ((linearPruferPhase_eq_of_isLinearDirichletEigenpair hV hpair).trans
      (linearPruferPhase_eq_of_isLinearDirichletEigenpair hV hu₀).symm)

/-- **Strict monotonicity of linear Dirichlet eigenvalues** in the nodal index `1 ≤ j`. -/
theorem strictMono_linearDirichletEig {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj : j₁ < j₂) :
    linearDirichletEig V a b j₁ < linearDirichletEig V a b j₂ := by
  obtain ⟨u₁, hu₁⟩ := linearDirichletEig_spec hab hj₁ hV
  obtain ⟨u₂, hu₂⟩ := linearDirichletEig_spec hab (hj₁.trans hj.le) hV
  have hlt : linearPruferPhase V (linearDirichletEig V a b j₁) a b b <
      linearPruferPhase V (linearDirichletEig V a b j₂) a b b := by
    rw [linearPruferPhase_eq_of_isLinearDirichletEigenpair hV hu₁,
      linearPruferPhase_eq_of_isLinearDirichletEigenpair hV hu₂]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hj) Real.pi_pos
  by_contra hge; push Not at hge
  exact hlt.not_ge ((strictMono_linearPruferPhase_right hab hV).monotone hge)

/-- **Spectral exhaustion for linear Dirichlet solutions.** Every linear Dirichlet solution `u` at
parameter `lam` belongs to a unique nodal mode `j ≥ 1`, satisfying
`lam = ODE.linearDirichletEig V a b j` and `ODE.IsLinearDirichletEigenpair V a b j lam u`. -/
theorem existsUnique_linearDirichletEig_of_isLinearDirichletSolOn {V : ℝ → ℝ} {lam a b : ℝ}
    {u : ℝ → ℝ} (hV : ContinuousOn V (Icc a b)) (hu : IsLinearDirichletSolOn V lam a b u) :
    ∃! j : ℕ, 0 < j ∧ lam = linearDirichletEig V a b j ∧
      IsLinearDirichletEigenpair V a b j lam u := by
  obtain ⟨m, hm, _, hpair_m⟩ := exists_linearPruferPhase_nat_of_isLinearDirichletSolOn hV hu
  refine ⟨m, ⟨hm, eq_linearDirichletEig_of_isLinearDirichletEigenpair hV hpair_m, hpair_m⟩, ?_⟩
  rintro j ⟨hj, _, hpair_j⟩
  have hcard : j - 1 = m - 1 := hpair_j.2.2.2.symm.trans hpair_m.2.2.2
  omega

/-- **Full linear Dirichlet spectrum.** When `a < b` and `V` is continuous on `[a, b]`, the set of
parameters `lam` admitting a linear Dirichlet solution on `[a, b]` coincides with
`{ODE.linearDirichletEig V a b j | j ≥ 1}`. -/
theorem setOf_exists_isLinearDirichletSolOn_eq {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ContinuousOn V (Icc a b)) :
    {lam : ℝ | ∃ u, IsLinearDirichletSolOn V lam a b u} = linearDirichletEig V a b '' Ici 1 := by
  ext lam; constructor
  · rintro ⟨u, hu⟩
    obtain ⟨j, ⟨hj, rfl, _⟩, _⟩ := existsUnique_linearDirichletEig_of_isLinearDirichletSolOn hV hu
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨u, hu⟩ := linearDirichletEig_spec hab hj hV
    exact ⟨u, hu.2.1⟩

/-- **Nodal characterization of linear Dirichlet eigenfunctions.** Every linear Dirichlet solution
at `ODE.linearDirichletEig V a b j` (`j ≥ 1`) has finitely many interior zeros in `(a, b)`, with
exact count `j - 1`. -/
theorem ncard_zeros_of_isLinearDirichletSolOn_eig {V : ℝ → ℝ} {a b : ℝ} {j : ℕ} {u : ℝ → ℝ}
    (hV : ContinuousOn V (Icc a b)) (hj : 0 < j)
    (hu : IsLinearDirichletSolOn V (linearDirichletEig V a b j) a b u) :
    {t ∈ Ioo a b | u t = 0}.Finite ∧ {t ∈ Ioo a b | u t = 0}.ncard = j - 1 := by
  obtain ⟨m, ⟨hm, heig, hpair⟩, _⟩ :=
    existsUnique_linearDirichletEig_of_isLinearDirichletSolOn hV hu
  have hmj : m = j := by
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · exact absurd heig.symm (strictMono_linearDirichletEig hu.lt hV hm hlt).ne
    · rfl
    · exact absurd heig (strictMono_linearDirichletEig hu.lt hV hj hgt).ne
  exact ⟨hpair.2.2.1, hmj ▸ hpair.2.2.2⟩

/-- **Quantitative `L^∞` perturbation bound for `ODE.linearDirichletEig`.** If `|V t| ≤ M` on
`[a, b]`, then `|linearDirichletEig V a b j - (j * π / (b - a))^2| ≤ M`. -/
theorem abs_linearDirichletEig_sub_le {V : ℝ → ℝ} {a b M : ℝ} {j : ℕ} (hab : a < b)
    (hj : 0 < j) (hV : ContinuousOn V (Icc a b)) (hM : 0 ≤ M)
    (hV_bdd : ∀ t ∈ Icc a b, |V t| ≤ M) :
    |linearDirichletEig V a b j - ((j : ℝ) * Real.pi / (b - a)) ^ 2| ≤ M := by
  obtain ⟨lam, ⟨hlam_mem, ⟨u, hu⟩⟩, _⟩ :=
    existsUnique_linearDirichletEig_in_Icc hab hj hV hM hV_bdd
  rw [← eq_linearDirichletEig_of_isLinearDirichletEigenpair hV hu]
  exact abs_le.2 ⟨by linarith [hlam_mem.1], by linarith [hlam_mem.2]⟩

/-- **Exact zero-potential spectrum.** For `V ≡ 0`, `a < b`, and `0 < j`,
`ODE.linearDirichletEig (fun _ ↦ 0) a b j = (j * Real.pi / (b - a)) ^ 2`. -/
theorem linearDirichletEig_zero {a b : ℝ} {j : ℕ} (hab : a < b) (hj : 0 < j) :
    linearDirichletEig (fun _ ↦ 0) a b j = ((j : ℝ) * Real.pi / (b - a)) ^ 2 :=
  (eq_linearDirichletEig_of_isLinearDirichletEigenpair continuousOn_const
    (isLinearDirichletEigenpair_const_zero hab hj)).symm

end LinearPruferShooting

/-! ### Radial Linear Equation, Liouville Transform, and Lin's Lemma -/

section RadialLiouvilleAndLin

/-- A function `φ : ℝ → ℝ` is a **radial linear Dirichlet solution** on `[R, Rbar]` with
dimension `N : ℕ`, inverse-square parameter `α`, and eigenvalue `lam` if `φ ∈ C²([R, Rbar])`,
`φ R = 0`, `φ Rbar = 0`, `φ` is not identically zero on `[R, Rbar]`, and
`φ'' + ((N - 1) / r) φ' - (α / r²) φ = -lam φ` pointwise on `[R, Rbar]`. -/
@[expose]
def IsRadialLinearDirichletSolOn (N : ℕ) (α R Rbar lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc R Rbar) ∧ φ R = 0 ∧ φ Rbar = 0 ∧ (∃ r ∈ Icc R Rbar, φ r ≠ 0) ∧
    ∀ r ∈ Icc R Rbar,
      derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r +
        ((N : ℝ) - 1) / r * derivWithin φ (Icc R Rbar) r - α / r ^ 2 * φ r = -lam * φ r

/-- Definitional unfolding of `ODE.IsRadialLinearDirichletSolOn`. -/
theorem isRadialLinearDirichletSolOn_def (N : ℕ) (α R Rbar lam : ℝ) (φ : ℝ → ℝ) :
    IsRadialLinearDirichletSolOn N α R Rbar lam φ =
      (ContDiffOn ℝ 2 φ (Icc R Rbar) ∧ φ R = 0 ∧ φ Rbar = 0 ∧
        (∃ r ∈ Icc R Rbar, φ r ≠ 0) ∧
        ∀ r ∈ Icc R Rbar,
          derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r +
            ((N : ℝ) - 1) / r * derivWithin φ (Icc R Rbar) r - α / r ^ 2 * φ r =
              -lam * φ r) := rfl

/-- Characterization of `ODE.IsRadialLinearDirichletSolOn`. -/
@[simp, grind =]
theorem isRadialLinearDirichletSolOn_iff {N : ℕ} {α R Rbar lam : ℝ} {φ : ℝ → ℝ} :
    IsRadialLinearDirichletSolOn N α R Rbar lam φ ↔
      ContDiffOn ℝ 2 φ (Icc R Rbar) ∧ φ R = 0 ∧ φ Rbar = 0 ∧
        (∃ r ∈ Icc R Rbar, φ r ≠ 0) ∧
        ∀ r ∈ Icc R Rbar,
          derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r +
            ((N : ℝ) - 1) / r * derivWithin φ (Icc R Rbar) r - α / r ^ 2 * φ r =
              -lam * φ r := Iff.rfl

private theorem IsRadialLinearDirichletSolOn.lt {N : ℕ} {α R Rbar lam : ℝ} {φ : ℝ → ℝ}
    (h : IsRadialLinearDirichletSolOn N α R Rbar lam φ) : R < Rbar := by
  obtain ⟨r, hr, hφr⟩ := h.2.2.2.1
  refine lt_of_le_of_ne (hr.1.trans hr.2) fun hEq ↦ ?_
  exact hφr ((le_antisymm (hr.2.trans hEq.symm.le) hr.1) ▸ h.2.1)

/-- Nonzero scalar multiplication preserves `ODE.IsRadialLinearDirichletSolOn`. -/
theorem IsRadialLinearDirichletSolOn.const_mul {N : ℕ} {α R Rbar lam : ℝ} {φ : ℝ → ℝ}
    (h : IsRadialLinearDirichletSolOn N α R Rbar lam φ) {c : ℝ} (hc : c ≠ 0) :
    IsRadialLinearDirichletSolOn N α R Rbar lam (fun r ↦ c * φ r) := by
  have hU : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc h.lt
  have hdiff : DifferentiableOn ℝ φ (Icc R Rbar) := h.1.differentiableOn (by decide)
  obtain ⟨r₀, hr₀, hφr₀⟩ := h.2.2.2.1
  refine ⟨contDiffOn_const.mul h.1, by simp [h.2.1], by simp [h.2.2.1],
    ⟨r₀, hr₀, mul_ne_zero hc hφr₀⟩, fun r hr ↦ ?_⟩
  rw [derivWithin_derivWithin_congr_const_mul hU h.1 hr,
    derivWithin_congr_const_mul hU hr (hdiff r hr)]
  linear_combination c * h.2.2.2.2 r hr

/-- A pair `(lam, φ)` is a **`j`-th radial linear Dirichlet eigenpair** (`j ≥ 1`) for `(N, α)` on
`[R, Rbar]` if `0 < j`, `φ` is a radial linear Dirichlet solution at `lam` on `[R, Rbar]`, and its
interior zero set `{r ∈ Ioo R Rbar | φ r = 0}` is finite of cardinality `j - 1`. -/
@[expose]
def IsRadialLinearDirichletEigenpair (N : ℕ) (α R Rbar : ℝ) (j : ℕ) (lam : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  0 < j ∧ IsRadialLinearDirichletSolOn N α R Rbar lam φ ∧
    {r ∈ Ioo R Rbar | φ r = 0}.Finite ∧ {r ∈ Ioo R Rbar | φ r = 0}.ncard = j - 1

/-- Definitional unfolding of `ODE.IsRadialLinearDirichletEigenpair`. -/
theorem isRadialLinearDirichletEigenpair_def (N : ℕ) (α R Rbar : ℝ) (j : ℕ) (lam : ℝ)
    (φ : ℝ → ℝ) :
    IsRadialLinearDirichletEigenpair N α R Rbar j lam φ =
      (0 < j ∧ IsRadialLinearDirichletSolOn N α R Rbar lam φ ∧
        {r ∈ Ioo R Rbar | φ r = 0}.Finite ∧ {r ∈ Ioo R Rbar | φ r = 0}.ncard = j - 1) := rfl

/-- Characterization of `ODE.IsRadialLinearDirichletEigenpair`. -/
@[simp, grind =]
theorem isRadialLinearDirichletEigenpair_iff {N : ℕ} {α R Rbar : ℝ} {j : ℕ} {lam : ℝ}
    {φ : ℝ → ℝ} :
    IsRadialLinearDirichletEigenpair N α R Rbar j lam φ ↔
      0 < j ∧ IsRadialLinearDirichletSolOn N α R Rbar lam φ ∧
        {r ∈ Ioo R Rbar | φ r = 0}.Finite ∧ {r ∈ Ioo R Rbar | φ r = 0}.ncard = j - 1 := Iff.rfl

/-- Nonzero scalar multiplication preserves `ODE.IsRadialLinearDirichletEigenpair`. -/
theorem IsRadialLinearDirichletEigenpair.const_mul {N : ℕ} {α R Rbar : ℝ} {j : ℕ} {lam : ℝ}
    {φ : ℝ → ℝ} (h : IsRadialLinearDirichletEigenpair N α R Rbar j lam φ) {c : ℝ} (hc : c ≠ 0) :
    IsRadialLinearDirichletEigenpair N α R Rbar j lam (fun r ↦ c * φ r) := by
  have hzeros : {r ∈ Ioo R Rbar | c * φ r = 0} = {r ∈ Ioo R Rbar | φ r = 0} := by
    ext r; simp [mul_eq_zero, hc]
  exact ⟨h.1, h.2.1.const_mul hc, hzeros ▸ h.2.2.1, hzeros ▸ h.2.2.2⟩

/-- The shifted **Liouville potential** `t ↦ (α + (N - 1)(N - 3)/4) / (R + t)^2` on
`[0, Rbar - R]`. -/
@[expose]
def liouvillePotential (N : ℕ) (α R t : ℝ) : ℝ :=
  (α + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4) / (R + t) ^ 2

/-- Function-level unfolding of `ODE.liouvillePotential`. -/
theorem liouvillePotential_def (N : ℕ) (α R : ℝ) :
    liouvillePotential N α R =
      fun t ↦ (α + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4) / (R + t) ^ 2 := rfl

/-- Pointwise evaluation of `ODE.liouvillePotential`. -/
@[simp, grind =]
theorem liouvillePotential_apply (N : ℕ) (α R t : ℝ) :
    liouvillePotential N α R t =
      (α + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4) / (R + t) ^ 2 := rfl

/-- Continuity of `ODE.liouvillePotential N α R` on `[0, Rbar - R]` for `0 < R`. -/
theorem continuousOn_liouvillePotential (N : ℕ) (α : ℝ) {R Rbar : ℝ} (hR : 0 < R) :
    ContinuousOn (liouvillePotential N α R) (Icc 0 (Rbar - R)) := by
  rw [liouvillePotential_def]
  exact continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])

private lemma contDiffOn_comp_add_iff {R Rbar : ℝ} {w : ℝ → ℝ} :
    ContDiffOn ℝ 2 w (Icc R Rbar) ↔
      ContDiffOn ℝ 2 (fun t ↦ w (R + t)) (Icc 0 (Rbar - R)) :=
  ⟨fun hw ↦ hw.comp (contDiff_const.add contDiff_id).contDiffOn
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
   fun hu ↦ (hu.comp (contDiff_id.sub contDiff_const).contDiffOn
      fun (r : ℝ) (hr : r ∈ Icc R Rbar) ↦ ⟨sub_nonneg.2 hr.1, sub_le_sub_right hr.2 R⟩).congr
      fun _ _ ↦ by simp only [Function.comp_def, id_eq, add_sub_cancel]⟩

private lemma contDiffOn_rpow_mul_iff {R Rbar γ : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} :
    ContDiffOn ℝ 2 φ (Icc R Rbar) ↔
      ContDiffOn ℝ 2 (fun r ↦ r ^ γ * φ r) (Icc R Rbar) := by
  refine ⟨fun hφ ↦ (contDiffOn_rpow_const_pos hR).mul hφ, fun hw ↦ ?_⟩
  refine ((contDiffOn_rpow_const_pos (c := -γ) hR).mul hw).congr fun r (hr : r ∈ Icc R Rbar) ↦ ?_
  change φ r = r ^ (-γ) * (r ^ γ * φ r)
  rw [← mul_assoc, ← Real.rpow_add (hR.trans_le hr.1), neg_add_cancel, Real.rpow_zero, one_mul]

private lemma derivWithin_comp_add {R Rbar : ℝ} (hRbar : R < Rbar) {w : ℝ → ℝ}
    (hw : DifferentiableOn ℝ w (Icc R Rbar)) {t : ℝ} (ht : t ∈ Icc 0 (Rbar - R)) :
    derivWithin (fun s ↦ w (R + s)) (Icc 0 (Rbar - R)) t =
      derivWithin w (Icc R Rbar) (R + t) := by
  have hmaps : MapsTo (fun s ↦ R + s) (Icc 0 (Rbar - R)) (Icc R Rbar) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcomp := ((hw (R + t) (hmaps ht)).hasDerivWithinAt).comp t
    ((hasDerivAt_id t).const_add R).hasDerivWithinAt hmaps
  simpa only [Function.comp_def, mul_one] using
    hcomp.derivWithin (uniqueDiffOn_Icc (sub_pos.2 hRbar) t ht)

private lemma derivWithin_derivWithin_comp_add {R Rbar : ℝ} (hRbar : R < Rbar) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc R Rbar)) {t : ℝ} (ht : t ∈ Icc 0 (Rbar - R)) :
    derivWithin (derivWithin (fun s ↦ w (R + s)) (Icc 0 (Rbar - R))) (Icc 0 (Rbar - R)) t =
      derivWithin (derivWithin w (Icc R Rbar)) (Icc R Rbar) (R + t) := by
  have hUR : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  have hw1 : DifferentiableOn ℝ w (Icc R Rbar) := hw.differentiableOn (by decide)
  have hw' : DifferentiableOn ℝ (derivWithin w (Icc R Rbar)) (Icc R Rbar) :=
    (hw.derivWithin hUR (m := 1) (by norm_num)).differentiableOn (by decide)
  have heq : EqOn (derivWithin (fun s ↦ w (R + s)) (Icc 0 (Rbar - R)))
      (fun s ↦ derivWithin w (Icc R Rbar) (R + s)) (Icc 0 (Rbar - R)) :=
    fun s hs ↦ derivWithin_comp_add hRbar hw1 hs
  have hmaps : MapsTo (fun s ↦ R + s) (Icc 0 (Rbar - R)) (Icc R Rbar) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcomp := (((hw' (R + t) (hmaps ht)).hasDerivWithinAt).comp t
    ((hasDerivAt_id t).const_add R).hasDerivWithinAt hmaps).congr heq (heq ht)
  simpa only [Function.comp_def, mul_one] using
    hcomp.derivWithin (uniqueDiffOn_Icc (sub_pos.2 hRbar) t ht)

private lemma derivWithin_derivWithin_rpow_mul {R Rbar γ : ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc R Rbar)) {r : ℝ} (hr : r ∈ Icc R Rbar) :
    derivWithin (derivWithin (fun s ↦ s ^ γ * φ s) (Icc R Rbar)) (Icc R Rbar) r =
      r ^ γ * (derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r +
        (2 * γ / r) * derivWithin φ (Icc R Rbar) r + (γ * (γ - 1) / r ^ 2) * φ r) := by
  have hUR : UniqueDiffOn ℝ (Icc R Rbar) := uniqueDiffOn_Icc hRbar
  have hφ1 : DifferentiableOn ℝ φ (Icc R Rbar) := hφ.differentiableOn (by decide)
  have hφ' : DifferentiableOn ℝ (derivWithin φ (Icc R Rbar)) (Icc R Rbar) :=
    (hφ.derivWithin hUR (m := 1) (by norm_num)).differentiableOn (by decide)
  have heq : EqOn (derivWithin (fun s ↦ s ^ γ * φ s) (Icc R Rbar))
      (fun s ↦ γ * s ^ (γ - 1) * φ s + s ^ γ * derivWithin φ (Icc R Rbar) s) (Icc R Rbar) :=
    fun s hs ↦ (((Real.hasDerivAt_rpow_const (Or.inl (hR.trans_le hs.1).ne')).hasDerivWithinAt).mul
      (hφ1 s hs).hasDerivWithinAt).derivWithin (hUR s hs)
  have hr_pos : 0 < r := hR.trans_le hr.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hp0 : HasDerivWithinAt (fun s : ℝ ↦ s ^ γ) (γ * r ^ (γ - 1)) (Icc R Rbar) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr_ne)).hasDerivWithinAt
  have hp1 : HasDerivWithinAt (fun s : ℝ ↦ γ * s ^ (γ - 1))
      (γ * ((γ - 1) * r ^ (γ - 1 - 1))) (Icc R Rbar) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr_ne)).const_mul γ).hasDerivWithinAt
  have hsum : HasDerivWithinAt
      (fun s ↦ γ * s ^ (γ - 1) * φ s + s ^ γ * derivWithin φ (Icc R Rbar) s)
      ((γ * ((γ - 1) * r ^ (γ - 1 - 1)) * φ r +
          γ * r ^ (γ - 1) * derivWithin φ (Icc R Rbar) r) +
        (γ * r ^ (γ - 1) * derivWithin φ (Icc R Rbar) r +
          r ^ γ * derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r))
      (Icc R Rbar) r :=
    (hp1.mul (hφ1 r hr).hasDerivWithinAt).add (hp0.mul (hφ' r hr).hasDerivWithinAt)
  rw [(hsum.congr heq (heq hr)).derivWithin (hUR r hr)]
  have hr1 : r ^ (γ - 1) = r ^ γ / r := by rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hr2 : r ^ (γ - 1 - 1) = r ^ γ / r ^ 2 := by
    rw [show γ - 1 - 1 = γ - 2 by ring, Real.rpow_sub hr_pos, Real.rpow_two]
  rw [hr1, hr2]; field_simp [hr_ne]; ring

private lemma isRadialLinearDirichletSolOn_iff_liouville {N : ℕ} {α R Rbar lam : ℝ}
    (hR : 0 < R) (hRbar : R < Rbar) (φ : ℝ → ℝ) :
    IsRadialLinearDirichletSolOn N α R Rbar lam φ ↔
      IsLinearDirichletSolOn (liouvillePotential N α R) lam 0 (Rbar - R)
        (fun t ↦ (R + t) ^ (((N : ℝ) - 1) / 2) * φ (R + t)) := by
  let γ : ℝ := ((N : ℝ) - 1) / 2
  let w : ℝ → ℝ := fun r ↦ r ^ γ * φ r
  let u : ℝ → ℝ := fun t ↦ (R + t) ^ γ * φ (R + t)
  have hV_cont := continuousOn_liouvillePotential N α hR (Rbar := Rbar)
  rw [isRadialLinearDirichletSolOn_iff,
    isLinearDirichletSolOn_iff_contDiffOn_two hV_cont (sub_pos.2 hRbar)]
  have hcd_iff : ContDiffOn ℝ 2 φ (Icc R Rbar) ↔ ContDiffOn ℝ 2 u (Icc 0 (Rbar - R)) :=
    (contDiffOn_rpow_mul_iff hR).trans contDiffOn_comp_add_iff
  have hu0 : (R + 0) ^ γ * φ (R + 0) = R ^ γ * φ R := by simp
  have hu1 : (R + (Rbar - R)) ^ γ * φ (R + (Rbar - R)) = Rbar ^ γ * φ Rbar := by simp
  have hRγ : (0 : ℝ) < R ^ γ := Real.rpow_pos_of_pos hR γ
  have hRbarγ : (0 : ℝ) < Rbar ^ γ := Real.rpow_pos_of_pos (hR.trans hRbar) γ
  have hγ2 : 2 * γ = (N : ℝ) - 1 := by dsimp [γ]; ring
  have hγsq : γ * (γ - 1) = ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4 := by dsimp [γ]; ring
  constructor
  · rintro ⟨hcd, hφR, hφRb, ⟨r₀, hr₀, hφr₀⟩, hode⟩
    have hcd_w : ContDiffOn ℝ 2 w (Icc R Rbar) := (contDiffOn_rpow_mul_iff hR).1 hcd
    refine ⟨hcd_iff.1 hcd, by rw [hu0, hφR, mul_zero], by rw [hu1, hφRb, mul_zero],
      ⟨r₀ - R, ⟨sub_nonneg.2 hr₀.1, sub_le_sub_right hr₀.2 R⟩, by
        rw [add_sub_cancel]
        exact mul_ne_zero (Real.rpow_pos_of_pos (hR.trans_le hr₀.1) γ).ne' hφr₀⟩, fun t ht ↦ ?_⟩
    have hrt : R + t ∈ Icc R Rbar := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change derivWithin (derivWithin (fun s ↦ w (R + s)) (Icc 0 (Rbar - R)))
      (Icc 0 (Rbar - R)) t + (lam - liouvillePotential N α R t) * u t = 0
    rw [derivWithin_derivWithin_comp_add hRbar hcd_w ht,
      derivWithin_derivWithin_rpow_mul hR hRbar hcd hrt, hγ2, hγsq]
    dsimp only [u, liouvillePotential]; linear_combination (R + t) ^ γ * hode (R + t) hrt
  · rintro ⟨hcd_u, hu0', hu1', ⟨t₀, ht₀, hut₀⟩, hode_u⟩
    have hcd : ContDiffOn ℝ 2 φ (Icc R Rbar) := hcd_iff.2 hcd_u
    have hcd_w : ContDiffOn ℝ 2 w (Icc R Rbar) := (contDiffOn_rpow_mul_iff hR).1 hcd
    refine ⟨hcd, (mul_eq_zero.1 (hu0.symm.trans hu0')).resolve_left hRγ.ne',
      (mul_eq_zero.1 (hu1.symm.trans hu1')).resolve_left hRbarγ.ne',
      ⟨R + t₀, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, fun h0 ↦ hut₀ (by simp [h0])⟩,
      fun r hr ↦ ?_⟩
    have ht : r - R ∈ Icc 0 (Rbar - R) := ⟨sub_nonneg.2 hr.1, sub_le_sub_right hr.2 R⟩
    have hode_t := hode_u (r - R) ht
    change derivWithin (derivWithin (fun s ↦ w (R + s)) (Icc 0 (Rbar - R)))
      (Icc 0 (Rbar - R)) (r - R) + (lam - liouvillePotential N α R (r - R)) * u (r - R) = 0
      at hode_t
    rw [derivWithin_derivWithin_comp_add hRbar hcd_w ht, add_sub_cancel,
      derivWithin_derivWithin_rpow_mul hR hRbar hcd hr, hγ2, hγsq] at hode_t
    dsimp only [u, liouvillePotential] at hode_t; rw [add_sub_cancel] at hode_t
    have hmul : r ^ γ * (derivWithin (derivWithin φ (Icc R Rbar)) (Icc R Rbar) r +
        ((N : ℝ) - 1) / r * derivWithin φ (Icc R Rbar) r - α / r ^ 2 * φ r + lam * φ r) = 0 := by
      linear_combination hode_t
    linarith [(mul_eq_zero.1 hmul).resolve_left (Real.rpow_pos_of_pos (hR.trans_le hr.1) γ).ne']

/-- **Exact Liouville spectral equivalence (forward map `φ ↦ u`).** For `0 < R < Rbar`, `(lam, φ)`
is a `j`-th radial linear Dirichlet eigenpair for `(N, α)` on `[R, Rbar]` if and only if
`u(t) = (R + t) ^ ((N - 1) / 2) * φ(R + t)` forms a `j`-th linear Dirichlet eigenpair `(lam, u)`
for `ODE.liouvillePotential N α R` on `[0, Rbar - R]`. -/
theorem isRadialLinearDirichletEigenpair_iff_liouville {N : ℕ} {α R Rbar : ℝ} {j : ℕ}
    {lam : ℝ} {φ : ℝ → ℝ} (hR : 0 < R) (hRbar : R < Rbar) :
    IsRadialLinearDirichletEigenpair N α R Rbar j lam φ ↔
      IsLinearDirichletEigenpair (liouvillePotential N α R) 0 (Rbar - R) j lam
        (fun t ↦ (R + t) ^ (((N : ℝ) - 1) / 2) * φ (R + t)) := by
  let u : ℝ → ℝ := fun t ↦ (R + t) ^ (((N : ℝ) - 1) / 2) * φ (R + t)
  have himg : {r ∈ Ioo R Rbar | φ r = 0} =
      (fun t ↦ R + t) '' {t ∈ Ioo 0 (Rbar - R) | u t = 0} := by
    ext r; constructor
    · exact fun ⟨hr, hφr⟩ ↦ ⟨r - R, ⟨⟨sub_pos.2 hr.1, sub_lt_sub_right hr.2 R⟩, by simp [u, hφr]⟩,
        add_sub_cancel R r⟩
    · rintro ⟨t, ⟨ht, hut⟩, rfl⟩
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, (mul_eq_zero.1 hut).resolve_left
        (Real.rpow_pos_of_pos (by linarith [ht.1]) _).ne'⟩
  have hinj : InjOn (fun t : ℝ ↦ R + t) {t ∈ Ioo 0 (Rbar - R) | u t = 0} :=
    fun _ _ _ _ h ↦ add_left_cancel h
  rw [isRadialLinearDirichletEigenpair_iff, isLinearDirichletEigenpair_iff,
    isRadialLinearDirichletSolOn_iff_liouville hR hRbar, himg, Set.finite_image_iff hinj,
    hinj.ncard_image]

/-- **Exact Liouville spectral equivalence (inverse map `u ↦ φ`).** For `0 < R < Rbar`, `(lam, u)`
is a `j`-th linear Dirichlet eigenpair for `ODE.liouvillePotential N α R` on `[0, Rbar - R]` if and
only if `φ(r) = r ^ (-((N - 1) / 2)) * u(r - R)` forms a `j`-th radial linear Dirichlet eigenpair
`(lam, φ)` for `(N, α)` on `[R, Rbar]`. -/
theorem isLinearDirichletEigenpair_liouville_iff {N : ℕ} {α R Rbar : ℝ} {j : ℕ}
    {lam : ℝ} {u : ℝ → ℝ} (hR : 0 < R) (hRbar : R < Rbar) :
    IsLinearDirichletEigenpair (liouvillePotential N α R) 0 (Rbar - R) j lam u ↔
      IsRadialLinearDirichletEigenpair N α R Rbar j lam
        (fun r ↦ r ^ (-(((N : ℝ) - 1) / 2)) * u (r - R)) := by
  let φ : ℝ → ℝ := fun r ↦ r ^ (-(((N : ℝ) - 1) / 2)) * u (r - R)
  rw [isRadialLinearDirichletEigenpair_iff_liouville hR hRbar]
  have heq : EqOn (fun t ↦ (R + t) ^ (((N : ℝ) - 1) / 2) * φ (R + t)) u (Icc 0 (Rbar - R)) :=
    fun t ht ↦ by
      dsimp [φ]; rw [add_sub_cancel_left, ← mul_assoc, ← Real.rpow_add (by linarith [ht.1]),
        add_neg_cancel, Real.rpow_zero, one_mul]
  exact ⟨fun h ↦ h.congr heq.symm, fun h ↦ h.congr heq⟩

/-- The **`j`-th radial linear Dirichlet eigenvalue** of `φ'' + ((N - 1)/r) φ' - (α / r²) φ =
-lam φ` on `[R, Rbar]`, defined via Liouville reduction as
`ODE.linearDirichletEig (ODE.liouvillePotential N α R) 0 (Rbar - R) j`. -/
@[expose]
def radialLinearDirichletEig (N : ℕ) (α R Rbar : ℝ) (j : ℕ) : ℝ :=
  linearDirichletEig (liouvillePotential N α R) 0 (Rbar - R) j

/-- Definitional unfolding of `ODE.radialLinearDirichletEig`. -/
theorem radialLinearDirichletEig_def (N : ℕ) (α R Rbar : ℝ) (j : ℕ) :
    radialLinearDirichletEig N α R Rbar j =
      linearDirichletEig (liouvillePotential N α R) 0 (Rbar - R) j := rfl

/-- **Existence of a radial eigenfunction at `ODE.radialLinearDirichletEig`.** -/
theorem radialLinearDirichletEig_spec (N : ℕ) (α : ℝ) {R Rbar : ℝ} {j : ℕ}
    (hR : 0 < R) (hRbar : R < Rbar) (hj : 0 < j) :
    ∃ φ : ℝ → ℝ, IsRadialLinearDirichletEigenpair N α R Rbar j
      (radialLinearDirichletEig N α R Rbar j) φ :=
  let ⟨_, hu⟩ :=
    linearDirichletEig_spec (sub_pos.2 hRbar) hj (continuousOn_liouvillePotential N α hR)
  ⟨_, (isLinearDirichletEigenpair_liouville_iff hR hRbar).1 hu⟩

/-- **Uniqueness of the `j`-th radial linear Dirichlet eigenvalue.** -/
theorem eq_radialLinearDirichletEig_of_isRadialLinearDirichletEigenpair {N : ℕ} {α R Rbar : ℝ}
    {j : ℕ} {lam : ℝ} {φ : ℝ → ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    (hpair : IsRadialLinearDirichletEigenpair N α R Rbar j lam φ) :
    lam = radialLinearDirichletEig N α R Rbar j :=
  eq_linearDirichletEig_of_isLinearDirichletEigenpair (continuousOn_liouvillePotential N α hR)
    ((isRadialLinearDirichletEigenpair_iff_liouville hR hRbar).1 hpair)

/-- **Spectral exhaustion for radial linear Dirichlet solutions.** Every radial linear Dirichlet
solution `φ` on `[R, Rbar]` (`0 < R < Rbar`) belongs to a unique nodal mode `j ≥ 1`, with
`lam = ODE.radialLinearDirichletEig N α R Rbar j` and
`ODE.IsRadialLinearDirichletEigenpair N α R Rbar j lam φ`. -/
theorem existsUnique_radialLinearDirichletEig_of_isRadialLinearDirichletSolOn {N : ℕ}
    {α R Rbar lam : ℝ} {φ : ℝ → ℝ} (hR : 0 < R) (hRbar : R < Rbar)
    (hφ : IsRadialLinearDirichletSolOn N α R Rbar lam φ) :
    ∃! j : ℕ, 0 < j ∧ lam = radialLinearDirichletEig N α R Rbar j ∧
      IsRadialLinearDirichletEigenpair N α R Rbar j lam φ := by
  simp_rw [radialLinearDirichletEig_def, isRadialLinearDirichletEigenpair_iff_liouville hR hRbar]
  exact existsUnique_linearDirichletEig_of_isLinearDirichletSolOn
    (continuousOn_liouvillePotential N α hR)
    ((isRadialLinearDirichletSolOn_iff_liouville hR hRbar φ).1 hφ)

/-- **Full radial linear Dirichlet spectrum.** For `0 < R < Rbar`, the set of parameters `lam`
admitting a radial linear Dirichlet solution on `[R, Rbar]` equals
`{ODE.radialLinearDirichletEig N α R Rbar j | j ≥ 1}`. -/
theorem setOf_exists_isRadialLinearDirichletSolOn_eq (N : ℕ) (α : ℝ) {R Rbar : ℝ}
    (hR : 0 < R) (hRbar : R < Rbar) :
    {lam : ℝ | ∃ φ, IsRadialLinearDirichletSolOn N α R Rbar lam φ} =
      radialLinearDirichletEig N α R Rbar '' Ici 1 := by
  ext lam; refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨j, hj, hlam⟩ ↦ ?_⟩
  · exact let ⟨j, ⟨hj, heq, _⟩, _⟩ :=
      existsUnique_radialLinearDirichletEig_of_isRadialLinearDirichletSolOn hR hRbar hφ
      ⟨j, hj, heq.symm⟩
  · exact let ⟨φ, hφ⟩ := radialLinearDirichletEig_spec N α hR hRbar hj; ⟨φ, hlam ▸ hφ.2.1⟩

/-- **Quantitative `O(R⁻²)` annular asymptotic bound** on `[R, R + 1]`: for `0 < R` and `0 < j`,
`|radialLinearDirichletEig N α R (R + 1) j - (j * π)²| ≤ |α + (N - 1)(N - 3)/4| / R²`. -/
theorem abs_radialLinearDirichletEig_sub_le (N : ℕ) (α : ℝ) {R : ℝ} (hR : 0 < R)
    {j : ℕ} (hj : 0 < j) :
    |radialLinearDirichletEig N α R (R + 1) j - ((j : ℝ) * Real.pi) ^ 2| ≤
      |α + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4| / R ^ 2 := by
  have hsub : R + 1 - R = 1 := by ring
  have hV_bdd : ∀ t ∈ Icc 0 (R + 1 - R),
      |liouvillePotential N α R t| ≤ |α + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4| / R ^ 2 := by
    intro t ht
    rw [liouvillePotential_apply, abs_div,
      abs_of_pos (sq_pos_of_pos (show 0 < R + t by linarith [hR, ht.1]))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hR) (by gcongr; linarith [ht.1])
  simpa only [radialLinearDirichletEig_def, hsub, sub_zero, div_one] using
    abs_linearDirichletEig_sub_le (sub_pos.2 (lt_add_one R)) hj
      (continuousOn_liouvillePotential N α hR) (div_nonneg (abs_nonneg _) (sq_nonneg R)) hV_bdd

/-- **Expanding-annulus eigenvalue limit (S.-S. Lin, 1995).** For every dimension `N : ℕ`,
inverse-square coefficient `α : ℝ`, and nodal index `j ≥ 1`, the `j`-th radial linear Dirichlet
eigenvalue on the expanding unit-thickness annulus `[R, R + 1]` converges to `(j * π)²` as
`R → ∞`. -/
theorem tendsto_radialLinearDirichletEig_atTop (N : ℕ) (α : ℝ) {j : ℕ} (hj : 0 < j) :
    Filter.Tendsto (fun R : ℝ ↦ radialLinearDirichletEig N α R (R + 1) j)
      Filter.atTop (𝓝 (((j : ℝ) * Real.pi) ^ 2)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simpa only [Real.norm_eq_abs] using squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.2 ⟨1, fun R hR ↦
        abs_radialLinearDirichletEig_sub_le N α (zero_lt_one.trans_le hR) hj⟩)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

end RadialLiouvilleAndLin

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Concrete positive witnesses on `[0, π]` (`j = 1, 2`, `V ≡ 0`) and on `[1, 2]` (`N = 3`,
`α = 0`, `j = 1`) for linear and radial Dirichlet eigenpairs. -/
theorem exists_isLinearDirichletEigenpair_witness :
    (∃ u : ℝ → ℝ, IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 1 1 u) ∧
    (∃ u : ℝ → ℝ, IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 2 4 u) ∧
    (∃ φ : ℝ → ℝ, IsRadialLinearDirichletEigenpair 3 0 1 2 1 (Real.pi ^ 2) φ) := by
  have h1 := isLinearDirichletEigenpair_const_zero Real.pi_pos (j := 1) Nat.one_pos
  have h2 := isLinearDirichletEigenpair_const_zero Real.pi_pos (j := 2) (by norm_num)
  have h3 := isLinearDirichletEigenpair_const_zero (zero_lt_one : (0 : ℝ) < 1) (j := 1) Nat.one_pos
  dsimp only at h1 h2 h3
  have h1' : IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 1 1 Real.sin := by
    convert h1 using 1 <;> [simp [Real.pi_pos.ne']; (ext t; simp [Real.pi_pos.ne'])]
  have h2' : IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 2 4 (fun t ↦ Real.sin (2 * t)) := by
    convert h2 using 1
    · rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_pos.ne']; norm_num
    · ext t; rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_pos.ne']; norm_num
  have hV3 : (liouvillePotential 3 0 1 : ℝ → ℝ) = fun _ ↦ 0 := by ext t; simp [liouvillePotential]
  have h3' : IsLinearDirichletEigenpair (liouvillePotential 3 0 1) 0 (2 - 1) 1 (Real.pi ^ 2)
      (fun t ↦ Real.sin (Real.pi * t)) := by
    rw [hV3, show (2 : ℝ) - 1 = 1 by norm_num]
    convert h3 using 1 <;> [simp; (ext t; simp)]
  exact ⟨⟨Real.sin, h1'⟩, ⟨fun t ↦ Real.sin (2 * t), h2'⟩,
    ⟨_, (isLinearDirichletEigenpair_liouville_iff (N := 3) (α := 0) (R := 1) (Rbar := 2)
      zero_lt_one (by norm_num)).1 h3'⟩⟩

/-- Concrete negative witnesses demonstrating nontriviality of `ODE.IsLinearDirichletSolOn`,
`ODE.IsLinearDirichletEigenpair`, and `ODE.IsRadialLinearDirichletSolOn`. -/
theorem not_isLinearDirichletSolOn_witness :
    ¬ IsLinearDirichletSolOn (fun _ ↦ 0) 1 0 Real.pi (fun _ ↦ 0) ∧
    ¬ IsLinearDirichletSolOn (fun _ ↦ 0) 1 0 Real.pi Real.cos ∧
    ¬ IsLinearDirichletSolOn (fun _ ↦ 0) 4 0 Real.pi Real.sin ∧
    ¬ IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 1 4 (fun t ↦ Real.sin (2 * t)) ∧
    ¬ IsRadialLinearDirichletSolOn 3 0 1 2 1 (fun _ ↦ 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hne⟩ := h.exists_ne_zero; exact hne rfl
  · have hc0 := h.eq_zero_left; rw [Real.cos_zero] at hc0; exact one_ne_zero hc0
  · obtain ⟨_, _, _, _, hode⟩ :=
      (isLinearDirichletSolOn_iff_contDiffOn_two continuousOn_const Real.pi_pos).1 h
    have hmid : Real.pi / 2 ∈ Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hode_mid := hode (Real.pi / 2) hmid
    have hU : UniqueDiffOn ℝ (Icc 0 Real.pi) := uniqueDiffOn_Icc Real.pi_pos
    have hd1 : EqOn (derivWithin Real.sin (Icc 0 Real.pi)) Real.cos (Icc 0 Real.pi) :=
      fun t ht ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt.derivWithin (hU t ht)
    have hd2 : derivWithin (derivWithin Real.sin (Icc 0 Real.pi)) (Icc 0 Real.pi) (Real.pi / 2) =
        -Real.sin (Real.pi / 2) :=
      ((Real.hasDerivAt_cos (Real.pi / 2)).hasDerivWithinAt.congr
        hd1 (hd1 hmid)).derivWithin (hU _ hmid)
    rw [hd2, Real.sin_pi_div_two] at hode_mid; norm_num at hode_mid
  · have h2 := isLinearDirichletEigenpair_const_zero Real.pi_pos (j := 2) (by norm_num)
    dsimp only at h2
    have h2' : IsLinearDirichletEigenpair (fun _ ↦ 0) 0 Real.pi 2 4 (fun t ↦ Real.sin (2 * t)) := by
      convert h2 using 1
      · rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_pos.ne']; norm_num
      · ext t; rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_pos.ne']; norm_num
    have := h2'.2.2.2.symm.trans h.2.2.2; omega
  · have h1 := h.2.1; norm_num at h1

end Witnesses

end ODE

end
