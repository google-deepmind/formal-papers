module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Nonlocal Interaction Domains and Scaled Radial Kernels

This module introduces the geometric domains and normalized radial kernels underlying
volume-constrained nonlocal diffusion and convection models on a finite-dimensional real inner
product space $E$ ($d = \mathrm{dim}_{\mathbb{R}}(E)$):

1. **Interaction and extended domains (`interactionDomain`, `extendedDomain`)**:
   the exterior collar $\Omega_{\delta} = \Omega^c \cap B_{\delta}(\partial \Omega)$, the
   extended domain $\widetilde{\Omega}_{\delta} = \Omega \cup \Omega_{\delta}$, disjointness,
   boundedness, Borel measurability, interior ball inclusion
   $B_{\delta}(x) \subseteq \widetilde{\Omega}_{\delta}$ for $x \in \Omega$, and the explicit
   one-dimensional formulas on $(a, b)$ and $(0, 1)$.
2. **Scaled radial nonlocal kernels (`nonlocalDiffKernelScaled`, `nonlocalConvKernelScaled`,
   `IsNonlocalDiffKernel`, `IsNonlocalConvKernel`)**:
   horizon-scaled diffusive and convective kernels, measurability of
   $s \mapsto \gamma^{\mathrm{diff}}_{\delta}(\|s\|)$ from `AntitoneOn`, strictly positive interior
   ball bounds when `[Nontrivial E]`, diffusive-to-convective compatibility, and explicit
   one-dimensional examples `constDiffKernel1D` and `constConvKernel1D`.

## Main declarations

* `NonlocalPDE.interactionDomain`, `NonlocalPDE.extendedDomain`,
  `NonlocalPDE.disjoint_interactionDomain`, `NonlocalPDE.subset_extendedDomain`,
  `NonlocalPDE.interactionDomain_subset_extendedDomain`, `NonlocalPDE.isBounded_extendedDomain`,
  `NonlocalPDE.measurableSet_interactionDomain`, `NonlocalPDE.measurableSet_extendedDomain`,
  `NonlocalPDE.ball_subset_extendedDomain`, `NonlocalPDE.interactionDomain_Ioo`,
  `NonlocalPDE.extendedDomain_Ioo`, `NonlocalPDE.interactionDomain_Ioo_zero_one`,
  `NonlocalPDE.extendedDomain_Ioo_zero_one`.
* `NonlocalPDE.nonlocalDiffKernelScaled`, `NonlocalPDE.nonlocalConvKernelScaled`,
  `NonlocalPDE.nonlocalConvKernelScaled_eq_of_rel`, `NonlocalPDE.IsNonlocalDiffKernel`,
  `NonlocalPDE.IsNonlocalConvKernel`,
  `NonlocalPDE.IsNonlocalDiffKernel.measurable_comp_norm`,
  `NonlocalPDE.IsNonlocalDiffKernel.measurable_comp_norm_sub`,
  `NonlocalPDE.IsNonlocalDiffKernel.exists_pos_ball_bound`,
  `NonlocalPDE.isNonlocalConvKernel_of_isNonlocalDiffKernel`,
  `NonlocalPDE.constDiffKernel1D`, `NonlocalPDE.constConvKernel1D`,
  `NonlocalPDE.constDiffKernel1D_nonneg`, `NonlocalPDE.constDiffKernel1D_le`,
  `NonlocalPDE.isNonlocalDiffKernel_constDiffKernel1D`,
  `NonlocalPDE.isNonlocalConvKernel_constConvKernel1D`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPDE

open _root_.MeasureTheory Set

section Domains

/-- The nonlocal interaction collar $\Omega_{\delta} = \Omega^c \cap B_{\delta}(\partial \Omega)$
of horizon $\delta \in \mathbb{R}$ around a subset $\Omega$ of a pseudometric space $E$. -/
def interactionDomain {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) : Set E :=
  Ωᶜ ∩ Metric.thickening δ (frontier Ω)

/-- Definitional formula for `interactionDomain`. -/
theorem interactionDomain_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    interactionDomain Ω δ = Ωᶜ ∩ Metric.thickening δ (frontier Ω) := by rfl

/-- Membership characterization for `interactionDomain`. -/
@[simp, grind =]
theorem mem_interactionDomain_iff {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {δ : ℝ} {x : E} :
    x ∈ interactionDomain Ω δ ↔ x ∉ Ω ∧ x ∈ Metric.thickening δ (frontier Ω) := by rfl

/-- The extended domain $\widetilde{\Omega}_{\delta} = \Omega \cup \Omega_{\delta}$
combining $\Omega$ with its $\delta$-interaction collar. -/
def extendedDomain {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) : Set E :=
  Ω ∪ interactionDomain Ω δ

/-- Definitional formula for `extendedDomain`. -/
theorem extendedDomain_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    extendedDomain Ω δ = Ω ∪ interactionDomain Ω δ := by rfl

/-- Membership characterization for `extendedDomain`. -/
@[simp, grind =]
theorem mem_extendedDomain_iff {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {δ : ℝ} {x : E} :
    x ∈ extendedDomain Ω δ ↔ x ∈ Ω ∨ x ∈ interactionDomain Ω δ := by rfl

/-- The domain $\Omega$ and its interaction collar $\Omega_{\delta}$ are disjoint. -/
theorem disjoint_interactionDomain {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    Disjoint Ω (interactionDomain Ω δ) :=
  Set.disjoint_left.mpr fun _ hx hx' ↦ (mem_interactionDomain_iff.mp hx').1 hx

/-- $\Omega \subseteq \widetilde{\Omega}_{\delta}$. -/
theorem subset_extendedDomain {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (δ : ℝ) :
    Ω ⊆ extendedDomain Ω δ := by
  rw [extendedDomain_def]; exact Set.subset_union_left

/-- $\Omega_{\delta} \subseteq \widetilde{\Omega}_{\delta}$. -/
theorem interactionDomain_subset_extendedDomain {E : Type*} [PseudoMetricSpace E]
    (Ω : Set E) (δ : ℝ) : interactionDomain Ω δ ⊆ extendedDomain Ω δ := by
  rw [extendedDomain_def]; exact Set.subset_union_right

/-- If $\Omega$ is bounded, then its extended domain $\widetilde{\Omega}_{\delta}$ is bounded. -/
theorem isBounded_extendedDomain {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (δ : ℝ) :
    Bornology.IsBounded (extendedDomain Ω δ) := by
  rw [extendedDomain_def, interactionDomain_def]
  exact hΩ.union (((hΩ.closure.subset frontier_subset_closure).thickening (δ := δ)).subset
    Set.inter_subset_right)

/-- If $\Omega$ is Borel measurable, then its interaction collar $\Omega_{\delta}$ is Borel
measurable. -/
theorem measurableSet_interactionDomain {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) (δ : ℝ) :
    MeasurableSet (interactionDomain Ω δ) := by
  rw [interactionDomain_def]
  exact hΩ.compl.inter Metric.isOpen_thickening.measurableSet

/-- If $\Omega$ is Borel measurable, then its extended domain $\widetilde{\Omega}_{\delta}$ is
Borel measurable. -/
theorem measurableSet_extendedDomain {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) (δ : ℝ) :
    MeasurableSet (extendedDomain Ω δ) := by
  rw [extendedDomain_def]
  exact hΩ.union (measurableSet_interactionDomain hΩ δ)

/-- In a normed real vector space, every open ball $B_{\delta}(x)$ centered at $x \in \Omega$ is
contained in the extended domain $\widetilde{\Omega}_{\delta}$ (vacuously if $\delta \le 0$). -/
theorem ball_subset_extendedDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {δ : ℝ} {x : E} (hx : x ∈ Ω) :
    Metric.ball x δ ⊆ extendedDomain Ω δ := by
  intro y hy
  by_cases hyΩ : y ∈ Ω
  · exact subset_extendedDomain Ω δ hyΩ
  · refine interactionDomain_subset_extendedDomain Ω δ (mem_interactionDomain_iff.mpr ⟨hyΩ, ?_⟩)
    let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
    have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simp [γ, hyΩ]⟩
    have hS_ne : S.Nonempty := ⟨1, h1S⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t₀ : ℝ := sInf S
    have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS_ne fun _ ht ↦ ht.1.1
    have ht₀_le_one : t₀ ≤ 1 := csInf_le hS_bdd h1S
    have hfr_compl : γ t₀ ∈ closure Ωᶜ := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hη_dist⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₀ hη)
      have hdist : dist t t₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd htS))]
        linarith
      exact ⟨γ t, htS.2, (dist_comm _ _).trans_lt (hη_dist hdist)⟩
    have hfr_clos : γ t₀ ∈ closure Ω := by
      by_cases ht₀_zero : t₀ = 0
      · exact (by simp [γ, ht₀_zero] : γ t₀ = x) ▸ subset_closure hx
      · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_zero)
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨η, hη, hη_dist⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
        have hmin_pos : 0 < min (t₀ / 2) (η / 2) := lt_min (half_pos ht₀_pos) (half_pos hη)
        let t : ℝ := max 0 (t₀ - min (t₀ / 2) (η / 2))
        have ht_lt : t < t₀ := max_lt ht₀_pos (by linarith)
        have htΩ : γ t ∈ Ω := by
          by_contra hnot
          exact (not_le_of_gt ht_lt)
            (csInf_le hS_bdd ⟨⟨le_max_left _ _, ht_lt.le.trans ht₀_le_one⟩, hnot⟩)
        have hdist : dist t t₀ < η := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_lt.le)]
          have ht_ge : t₀ - η / 2 ≤ t :=
            le_trans (by linarith [min_le_right (t₀ / 2) (η / 2)]) (le_max_right _ _)
          linarith
        exact ⟨γ t, htΩ, (dist_comm _ _).trans_lt (hη_dist hdist)⟩
    have hfr : γ t₀ ∈ frontier Ω := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hfr_clos, hfr_compl⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨γ t₀, hfr, ?_⟩
    have hsub : y - γ t₀ = (1 - t₀) • (y - x) := by
      dsimp [γ]; module
    have hyx : dist y x < δ := by simpa [Metric.mem_ball] using hy
    calc dist y (γ t₀) = ‖y - γ t₀‖ := dist_eq_norm y (γ t₀)
      _ = |1 - t₀| * ‖y - x‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
      _ = (1 - t₀) * dist y x := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₀_le_one), dist_eq_norm]
      _ ≤ 1 * dist y x := by gcongr; linarith
      _ < δ := by linarith

/-- Explicit characterization of the interaction collar of $(a, b) \subseteq \mathbb{R}$ for any
$a < b$ and horizon $\delta \in \mathbb{R}$. -/
theorem interactionDomain_Ioo {a b : ℝ} (hab : a < b) (δ : ℝ) :
    interactionDomain (Set.Ioo a b) δ = Set.Ioc (a - δ) a ∪ Set.Ico b (b + δ) := by
  ext x
  simp only [mem_interactionDomain_iff, frontier_Ioo hab, Metric.mem_thickening_iff,
    mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, Real.dist_eq, mem_union,
    mem_Ioc, mem_Ico, mem_Ioo, not_and, not_lt]
  constructor
  · rintro ⟨hx, hxa | hxb⟩
    · rw [abs_lt] at hxa
      rcases le_or_gt x a with hxle | hxgt
      · exact Or.inl ⟨by linarith [hxa.1], hxle⟩
      · exact Or.inr ⟨hx hxgt, by linarith [hxa.2, hab]⟩
    · rw [abs_lt] at hxb
      rcases le_or_gt x a with hxle | hxgt
      · exact Or.inl ⟨by linarith [hxb.1, hab], hxle⟩
      · exact Or.inr ⟨hx hxgt, by linarith [hxb.2]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨fun h ↦ by linarith, Or.inl ?_⟩
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · refine ⟨fun _ ↦ h1, Or.inr ?_⟩
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Explicit characterization of the extended domain of $(a, b) \subseteq \mathbb{R}$ for any
$a < b$ and positive horizon $\delta > 0$. -/
theorem extendedDomain_Ioo {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    extendedDomain (Set.Ioo a b) δ = Set.Ioo (a - δ) (b + δ) := by
  rw [extendedDomain_def, interactionDomain_Ioo hab]
  ext x
  simp only [mem_union, mem_Ioo, mem_Ioc, mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · intro ⟨h1, h2⟩
    rcases le_or_gt x a with hxa | hxa
    · exact Or.inr (Or.inl ⟨h1, hxa⟩)
    · rcases lt_or_ge x b with hxb | hxb
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr (Or.inr ⟨hxb, h2⟩)

/-- Explicit characterization of the interaction collar of $(0, 1) \subseteq \mathbb{R}$ for any
horizon $\delta \in \mathbb{R}$. -/
theorem interactionDomain_Ioo_zero_one (δ : ℝ) :
    interactionDomain (Set.Ioo (0 : ℝ) 1) δ = Set.Ioc (-δ) 0 ∪ Set.Ico 1 (1 + δ) := by
  rw [interactionDomain_Ioo zero_lt_one δ, zero_sub]

/-- Explicit characterization of the extended domain of $(0, 1) \subseteq \mathbb{R}$ for every
positive horizon $\delta > 0$. -/
theorem extendedDomain_Ioo_zero_one {δ : ℝ} (hδ : 0 < δ) :
    extendedDomain (Set.Ioo (0 : ℝ) 1) δ = Set.Ioo (-δ) (1 + δ) := by
  rw [extendedDomain_Ioo zero_lt_one hδ, zero_sub]

end Domains

section Kernels

/-- Horizon-scaled diffusive radial kernel
$\gamma^{\mathrm{diff}}_{\delta}(r) = \delta^{-(d + 2)} \gamma(r / \delta)
\mathbf{1}_{r \le \delta}$ for $\delta > 0$, vanishing otherwise, where
$d = \mathrm{dim}_{\mathbb{R}}(E)$. -/
def nonlocalDiffKernelScaled (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  if 0 < δ ∧ r ≤ δ then (1 / δ ^ (Module.finrank ℝ E + 2)) * γ (r / δ) else 0

/-- Definitional formula for `nonlocalDiffKernelScaled`. -/
theorem nonlocalDiffKernelScaled_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → ℝ) (δ r : ℝ) :
    nonlocalDiffKernelScaled E γ δ r =
      if 0 < δ ∧ r ≤ δ then (1 / δ ^ (Module.finrank ℝ E + 2)) * γ (r / δ) else 0 := by rfl

/-- Evaluation of `nonlocalDiffKernelScaled` when $0 < \delta$ and $r \le \delta$. -/
@[simp, grind =]
theorem nonlocalDiffKernelScaled_apply_of_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → ℝ) {δ r : ℝ}
    (hδ : 0 < δ) (hr : r ≤ δ) :
    nonlocalDiffKernelScaled E γ δ r = (1 / δ ^ (Module.finrank ℝ E + 2)) * γ (r / δ) := by
  rw [nonlocalDiffKernelScaled_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hδ, hr⟩ h

/-- Vanishing of `nonlocalDiffKernelScaled` outside the horizon $r > \delta$. -/
@[simp, grind =]
theorem nonlocalDiffKernelScaled_apply_of_gt (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → ℝ) {δ r : ℝ} (hr : δ < r) :
    nonlocalDiffKernelScaled E γ δ r = 0 := by
  rw [nonlocalDiffKernelScaled_def]; split_ifs with h
  · exact absurd h.2 (not_le_of_gt hr)
  · rfl

/-- Nonnegativity of `nonlocalDiffKernelScaled` when $\gamma \ge 0$ everywhere. -/
theorem nonlocalDiffKernelScaled_nonneg (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → ℝ} (hγ : ∀ r, 0 ≤ γ r)
    (δ r : ℝ) : 0 ≤ nonlocalDiffKernelScaled E γ δ r := by
  rw [nonlocalDiffKernelScaled_def]; split_ifs with h
  · exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg h.1.le _)) (hγ _)
  · exact le_rfl

/-- Horizon-scaled convective radial kernel
$\gamma^{\mathrm{conv}}_{\delta}(r) = \delta^{-(d + 1)} \gamma(r / \delta)
\mathbf{1}_{r \le \delta}$ for $\delta > 0$, vanishing otherwise, where
$d = \mathrm{dim}_{\mathbb{R}}(E)$. -/
def nonlocalConvKernelScaled (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  if 0 < δ ∧ r ≤ δ then (1 / δ ^ (Module.finrank ℝ E + 1)) * γ (r / δ) else 0

/-- Definitional formula for `nonlocalConvKernelScaled`. -/
theorem nonlocalConvKernelScaled_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ → ℝ) (δ r : ℝ) :
    nonlocalConvKernelScaled E γ δ r =
      if 0 < δ ∧ r ≤ δ then (1 / δ ^ (Module.finrank ℝ E + 1)) * γ (r / δ) else 0 := by rfl

/-- Evaluation of `nonlocalConvKernelScaled` when $0 < \delta$ and $r \le \delta$. -/
@[simp, grind =]
theorem nonlocalConvKernelScaled_apply_of_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → ℝ) {δ r : ℝ}
    (hδ : 0 < δ) (hr : r ≤ δ) :
    nonlocalConvKernelScaled E γ δ r = (1 / δ ^ (Module.finrank ℝ E + 1)) * γ (r / δ) := by
  rw [nonlocalConvKernelScaled_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hδ, hr⟩ h

/-- Vanishing of `nonlocalConvKernelScaled` outside the horizon $r > \delta$. -/
@[simp, grind =]
theorem nonlocalConvKernelScaled_apply_of_gt (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → ℝ) {δ r : ℝ} (hr : δ < r) :
    nonlocalConvKernelScaled E γ δ r = 0 := by
  rw [nonlocalConvKernelScaled_def]; split_ifs with h
  · exact absurd h.2 (not_le_of_gt hr)
  · rfl

/-- Nonnegativity of `nonlocalConvKernelScaled` when $\gamma \ge 0$ everywhere. -/
theorem nonlocalConvKernelScaled_nonneg (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → ℝ} (hγ : ∀ r, 0 ≤ γ r)
    (δ r : ℝ) : 0 ≤ nonlocalConvKernelScaled E γ δ r := by
  rw [nonlocalConvKernelScaled_def]; split_ifs with h
  · exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg h.1.le _)) (hγ _)
  · exact le_rfl

/-- Pointwise relation between scaled convective and diffusive kernels under
$\gamma_{\mathrm{conv}}(r) = (r / \eta) \gamma_{\mathrm{diff}}(r)$ on $[0, \infty)$. -/
theorem nonlocalConvKernelScaled_eq_of_rel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {η : ℝ} {γ_conv γ_diff : ℝ → ℝ}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrel : ∀ t, 0 ≤ t → γ_conv t = (t / η) * γ_diff t) :
    nonlocalConvKernelScaled E γ_conv δ r =
      (r / η) * nonlocalDiffKernelScaled E γ_diff δ r := by
  by_cases hrd : r ≤ δ
  · rw [nonlocalConvKernelScaled_apply_of_le E γ_conv hδ hrd,
      nonlocalDiffKernelScaled_apply_of_le E γ_diff hδ hrd,
      hrel (r / δ) (div_nonneg hr hδ.le)]
    have hpow : δ ^ (Module.finrank ℝ E + 2) = δ ^ (Module.finrank ℝ E + 1) * δ := by
      rw [← pow_succ]
    have hδne : δ ≠ 0 := hδ.ne'
    rw [hpow]
    field_simp
  · have hgt : δ < r := lt_of_not_ge hrd
    rw [nonlocalConvKernelScaled_apply_of_gt E γ_conv hgt,
      nonlocalDiffKernelScaled_apply_of_gt E γ_diff hgt, mul_zero]

section MeasureKernels

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normalized radial diffusive nonlocal kernel predicate on $E$: $\gamma \ge 0$, $\gamma(r) = 0$
for $r > 1$, $\gamma$ is antitone on $[0, 1]$, $s \mapsto \gamma(\|s\|) \|s\|^2$ is integrable on
the unit ball $B_1(0) \subseteq E$, and $\int_{B_1(0)} \gamma(\|s\|) \|s\|^2 \, ds = d$. -/
def IsNonlocalDiffKernel (γ : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧ AntitoneOn γ (Set.Icc 0 1) ∧
    IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖ ^ 2) (Metric.ball 0 1) volume ∧
    ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 = (Module.finrank ℝ E : ℝ)

/-- Definitional expansion of `IsNonlocalDiffKernel`. -/
theorem isNonlocalDiffKernel_def (γ : ℝ → ℝ) :
    IsNonlocalDiffKernel E γ ↔
      (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧ AntitoneOn γ (Set.Icc 0 1) ∧
        IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖ ^ 2) (Metric.ball 0 1) volume ∧
        ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by rfl

variable {E} in
/-- Characterization of `IsNonlocalDiffKernel E γ`. -/
theorem isNonlocalDiffKernel_iff {γ : ℝ → ℝ} :
    IsNonlocalDiffKernel E γ ↔
      (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧ AntitoneOn γ (Set.Icc 0 1) ∧
        IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖ ^ 2) (Metric.ball 0 1) volume ∧
        ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by rfl

variable {E}

/-- Pointwise nonnegativity of a normalized diffusive nonlocal kernel. -/
theorem IsNonlocalDiffKernel.nonneg {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) :
    ∀ r, 0 ≤ γ r := (isNonlocalDiffKernel_iff.mp hγ).1

/-- Support cutoff $\gamma(r) = 0$ ($r > 1$) of a normalized diffusive nonlocal kernel. -/
theorem IsNonlocalDiffKernel.support {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) :
    ∀ r, 1 < r → γ r = 0 := (isNonlocalDiffKernel_iff.mp hγ).2.1

/-- Antitonicity on $[0, 1]$ of a normalized diffusive nonlocal kernel. -/
theorem IsNonlocalDiffKernel.antitoneOn {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) :
    AntitoneOn γ (Set.Icc 0 1) := (isNonlocalDiffKernel_iff.mp hγ).2.2.1

/-- Second-moment integrability on $B_1(0)$ of a normalized diffusive nonlocal kernel. -/
theorem IsNonlocalDiffKernel.integrableOn {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) :
    IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖ ^ 2) (Metric.ball 0 1) volume :=
  (isNonlocalDiffKernel_iff.mp hγ).2.2.2.1

/-- Second-moment normalization $\int_{B_1(0)} \gamma(\|s\|) \|s\|^2 \, ds = d$. -/
theorem IsNonlocalDiffKernel.integral_eq {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ) :
    ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 = (Module.finrank ℝ E : ℝ) :=
  (isNonlocalDiffKernel_iff.mp hγ).2.2.2.2

variable (E)

/-- Normalized radial convective nonlocal kernel predicate on $E$ with viscosity parameter
$\eta > 0$: $\gamma \ge 0$, $\gamma(r) = 0$ for $r > 1$, $s \mapsto \gamma(\|s\|) \|s\|$ is
integrable on $B_1(0)$, and $\int_{B_1(0)} \gamma(\|s\|) \|s\| \, ds = d / \eta$. -/
def IsNonlocalConvKernel (η : ℝ) (γ : ℝ → ℝ) : Prop :=
  0 < η ∧ (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧
    IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖) (Metric.ball 0 1) volume ∧
    ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ = (Module.finrank ℝ E : ℝ) / η

/-- Definitional expansion of `IsNonlocalConvKernel`. -/
theorem isNonlocalConvKernel_def (η : ℝ) (γ : ℝ → ℝ) :
    IsNonlocalConvKernel E η γ ↔
      0 < η ∧ (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧
        IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖) (Metric.ball 0 1) volume ∧
        ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ = (Module.finrank ℝ E : ℝ) / η := by rfl

variable {E} in
/-- Characterization of `IsNonlocalConvKernel E η γ`. -/
theorem isNonlocalConvKernel_iff {η : ℝ} {γ : ℝ → ℝ} :
    IsNonlocalConvKernel E η γ ↔
      0 < η ∧ (∀ r, 0 ≤ γ r) ∧ (∀ r, 1 < r → γ r = 0) ∧
        IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖) (Metric.ball 0 1) volume ∧
        ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ = (Module.finrank ℝ E : ℝ) / η := by rfl

variable {E}

/-- Strict positivity of the convective viscosity parameter $\eta > 0$. -/
theorem IsNonlocalConvKernel.eta_pos {η : ℝ} {γ : ℝ → ℝ} (hγ : IsNonlocalConvKernel E η γ) :
    0 < η := (isNonlocalConvKernel_iff.mp hγ).1

/-- Pointwise nonnegativity of a normalized convective nonlocal kernel. -/
theorem IsNonlocalConvKernel.nonneg {η : ℝ} {γ : ℝ → ℝ} (hγ : IsNonlocalConvKernel E η γ) :
    ∀ r, 0 ≤ γ r := (isNonlocalConvKernel_iff.mp hγ).2.1

/-- Support cutoff $\gamma(r) = 0$ ($r > 1$) of a normalized convective nonlocal kernel. -/
theorem IsNonlocalConvKernel.support {η : ℝ} {γ : ℝ → ℝ} (hγ : IsNonlocalConvKernel E η γ) :
    ∀ r, 1 < r → γ r = 0 := (isNonlocalConvKernel_iff.mp hγ).2.2.1

/-- First-moment integrability on $B_1(0)$ of a normalized convective nonlocal kernel. -/
theorem IsNonlocalConvKernel.integrableOn {η : ℝ} {γ : ℝ → ℝ} (hγ : IsNonlocalConvKernel E η γ) :
    IntegrableOn (fun s : E ↦ γ ‖s‖ * ‖s‖) (Metric.ball 0 1) volume :=
  (isNonlocalConvKernel_iff.mp hγ).2.2.2.1

/-- First-moment normalization $\int_{B_1(0)} \gamma(\|s\|) \|s\| \, ds = d / \eta$. -/
theorem IsNonlocalConvKernel.integral_eq {η : ℝ} {γ : ℝ → ℝ} (hγ : IsNonlocalConvKernel E η γ) :
    ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ = (Module.finrank ℝ E : ℝ) / η :=
  (isNonlocalConvKernel_iff.mp hγ).2.2.2.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem measurable_indicator_antitoneOn {γ : ℝ → ℝ} (hγ : AntitoneOn γ (Icc 0 1)) :
    Measurable (fun r : ℝ ↦ if 0 ≤ r ∧ r ≤ 1 then γ r else 0) := by
  refine measurable_of_Iic fun c ↦ ?_
  let g : ℝ → ℝ := fun r ↦ if 0 ≤ r ∧ r ≤ 1 then γ r else 0
  let S : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | γ r ≤ c}
  have hsplit : g ⁻¹' Iic c = S ∪ ((Icc (0 : ℝ) 1)ᶜ ∩ {r | 0 ≤ c}) := by
    ext r
    simp only [g, S, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_Icc,
      Set.mem_ofPred_eq]
    by_cases hr : 0 ≤ r ∧ r ≤ 1 <;> simp [hr]
  rw [hsplit]
  have hS_meas : MeasurableSet S := by
    by_cases hS_empty : S = ∅
    · rw [hS_empty]; exact MeasurableSet.empty
    · have hS_ne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hS_empty
      have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1⟩
      set a : ℝ := sInf S
      have ha_ge0 : 0 ≤ a := le_csInf hS_ne fun _ hr ↦ hr.1.1
      by_cases ha_mem : a ∈ S
      · have hSeq : S = Icc a 1 := by
          ext r
          refine ⟨fun hr ↦ ⟨csInf_le hS_bdd hr, hr.1.2⟩,
            fun hr ↦ ⟨⟨ha_ge0.trans hr.1, hr.2⟩, ?_⟩⟩
          exact (hγ ha_mem.1 ⟨ha_ge0.trans hr.1, hr.2⟩ hr.1).trans ha_mem.2
        rw [hSeq]; exact measurableSet_Icc
      · have hSeq : S = Ioc a 1 := by
          ext r
          refine ⟨fun hr ↦ ⟨lt_of_le_of_ne (csInf_le hS_bdd hr) (fun h ↦ ha_mem (h ▸ hr)),
            hr.1.2⟩, fun hr ↦ ?_⟩
          obtain ⟨r₁, hr₁S, hr₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hr.1
          exact ⟨⟨ha_ge0.trans hr.1.le, hr.2⟩,
            (hγ hr₁S.1 ⟨ha_ge0.trans hr.1.le, hr.2⟩ hr₁_lt.le).trans hr₁S.2⟩
        rw [hSeq]; exact measurableSet_Ioc
  refine hS_meas.union (measurableSet_Icc.compl.inter ?_)
  by_cases hc : 0 ≤ c <;> simp [hc]

/-- Borel measurability of $s \mapsto \gamma^{\mathrm{diff}}_{\delta}(\|s\|)$ for every
normalized diffusive kernel $\gamma$ and horizon $\delta > 0$. -/
theorem IsNonlocalDiffKernel.measurable_comp_norm {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ)
    {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun s : E ↦ nonlocalDiffKernelScaled E γ δ ‖s‖) := by
  let g : ℝ → ℝ := fun r ↦ if 0 ≤ r ∧ r ≤ 1 then γ r else 0
  have hg_meas : Measurable g := measurable_indicator_antitoneOn hγ.antitoneOn
  have heq : (fun s : E ↦ nonlocalDiffKernelScaled E γ δ ‖s‖) =
      fun s : E ↦ (1 / δ ^ (Module.finrank ℝ E + 2)) * g (‖s‖ / δ) := by
    ext s
    rw [nonlocalDiffKernelScaled_def]
    have hdiv_nonneg : 0 ≤ ‖s‖ / δ := div_nonneg (norm_nonneg s) hδ.le
    by_cases hs : ‖s‖ ≤ δ
    · have hdiv_le : ‖s‖ / δ ≤ 1 := (div_le_one hδ).mpr hs
      simp [g, hδ, hs, hdiv_nonneg, hdiv_le]
    · have hdiv_gt : ¬ (‖s‖ / δ ≤ 1) := by rwa [div_le_one hδ]
      simp [g, hs, hdiv_gt]
  rw [heq]
  exact measurable_const.mul (hg_meas.comp (continuous_norm.measurable.div_const δ))

/-- Product Borel measurability of $(x, y) \mapsto \gamma^{\mathrm{diff}}_{\delta}(\|y - x\|)$. -/
theorem IsNonlocalDiffKernel.measurable_comp_norm_sub {γ : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ)
    {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖) :=
  (hγ.measurable_comp_norm hδ).comp (continuous_snd.sub continuous_fst).measurable

/-- In a nontrivial finite-dimensional space $E$, every normalized diffusive nonlocal kernel
admits an interior threshold $r_0 \in (0, 1]$ with $\gamma(r_0) > 0$ and $\gamma(r) \ge \gamma(r_0)$
for all $r \in [0, r_0]$. -/
theorem IsNonlocalDiffKernel.exists_pos_ball_bound [Nontrivial E] {γ : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ) :
    ∃ r₀ ∈ Set.Ioc (0 : ℝ) 1, 0 < γ r₀ ∧ ∀ r ∈ Set.Icc (0 : ℝ) r₀, γ r₀ ≤ γ r := by
  have hint_pos : 0 < ∫ s in Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 := by
    rw [hγ.integral_eq]
    exact Nat.cast_pos.mpr Module.finrank_pos
  have hex : ∃ s₀ ∈ Metric.ball (0 : E) 1, 0 < γ ‖s₀‖ * ‖s₀‖ ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ s ∈ Metric.ball (0 : E) 1, γ ‖s‖ * ‖s‖ ^ 2 = 0 := fun s hs ↦
      le_antisymm (hnot s hs) (mul_nonneg (hγ.nonneg ‖s‖) (sq_nonneg _))
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero] at hint_pos
    exact lt_irrefl 0 hint_pos
  obtain ⟨s₀, hs₀_ball, hs₀_pos⟩ := hex
  have hnorm_lt : ‖s₀‖ < 1 := by simpa [Metric.mem_ball] using hs₀_ball
  have hnorm_pos : 0 < ‖s₀‖ := by
    rcases eq_or_lt_of_le (norm_nonneg s₀) with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, mul_zero] at hs₀_pos
      exact absurd hs₀_pos (lt_irrefl 0)
    · exact hpos
  exact ⟨‖s₀‖, ⟨hnorm_pos, hnorm_lt.le⟩, pos_of_mul_pos_left hs₀_pos (sq_nonneg _), fun r hr ↦
    hγ.antitoneOn ⟨hr.1, hr.2.trans hnorm_lt.le⟩ ⟨hnorm_pos.le, hnorm_lt.le⟩ hr.2⟩

/-- If $\gamma_{\mathrm{diff}}$ is a normalized diffusive nonlocal kernel, $\eta > 0$,
$\gamma_{\mathrm{conv}}(r) = (r / \eta) \gamma_{\mathrm{diff}}(r)$ for $r \ge 0$, and
$\gamma_{\mathrm{conv}} \ge 0$ on $(-\infty, 0)$, then $\gamma_{\mathrm{conv}}$ is a normalized
convective nonlocal kernel with viscosity parameter $\eta$. -/
theorem isNonlocalConvKernel_of_isNonlocalDiffKernel {η : ℝ} (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hneg : ∀ r, r < 0 → 0 ≤ γ_conv r) (hdiff : IsNonlocalDiffKernel E γ_diff) :
    IsNonlocalConvKernel E η γ_conv := by
  have heq : (fun s : E ↦ γ_conv ‖s‖ * ‖s‖) = fun s : E ↦ (1 / η) * (γ_diff ‖s‖ * ‖s‖ ^ 2) := by
    ext s; rw [hrel ‖s‖ (norm_nonneg s)]; ring
  rw [isNonlocalConvKernel_iff]
  refine ⟨hη, fun r ↦ ?_, fun r hr ↦ ?_, ?_, ?_⟩
  · rcases le_or_gt 0 r with hr0 | hr0
    · rw [hrel r hr0]; exact mul_nonneg (div_nonneg hr0 hη.le) (hdiff.nonneg r)
    · exact hneg r hr0
  · rw [hrel r (zero_le_one.trans hr.le), hdiff.support r hr, mul_zero]
  · rw [heq]; exact hdiff.integrableOn.const_mul (1 / η)
  · rw [heq, integral_const_mul, hdiff.integral_eq, one_div_mul_eq_div]

end MeasureKernels

/-- Concrete one-dimensional piecewise-constant normalized diffusive kernel
$\gamma_{\mathrm{diff}, 1}(r) = \frac{3}{2} \mathbf{1}_{|r| \le 1}$. -/
def constDiffKernel1D (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (3 / 2 : ℝ) else 0

/-- Definitional formula for `constDiffKernel1D`. -/
theorem constDiffKernel1D_def (r : ℝ) :
    constDiffKernel1D r = if |r| ≤ 1 then (3 / 2 : ℝ) else 0 := by rfl

/-- Evaluation of `constDiffKernel1D` inside the unit ball $|r| \le 1$. -/
@[simp, grind =]
theorem constDiffKernel1D_apply_of_le {r : ℝ} (hr : |r| ≤ 1) :
    constDiffKernel1D r = (3 / 2 : ℝ) := by
  rw [constDiffKernel1D_def]; exact ite_eq_left hr

/-- Vanishing of `constDiffKernel1D` outside the unit ball $|r| > 1$. -/
@[simp, grind =]
theorem constDiffKernel1D_apply_of_gt {r : ℝ} (hr : 1 < |r|) :
    constDiffKernel1D r = 0 := by
  rw [constDiffKernel1D_def]; exact ite_eq_right (not_le_of_gt hr)

/-- Nonnegativity of `constDiffKernel1D`. -/
theorem constDiffKernel1D_nonneg (r : ℝ) : 0 ≤ constDiffKernel1D r := by
  rw [constDiffKernel1D_def]; split_ifs <;> norm_num

/-- Uniform upper bound `constDiffKernel1D r ≤ 3 / 2`. -/
theorem constDiffKernel1D_le (r : ℝ) : constDiffKernel1D r ≤ (3 / 2 : ℝ) := by
  rw [constDiffKernel1D_def]; split_ifs <;> norm_num

/-- Concrete one-dimensional piecewise-linear normalized convective kernel
$\gamma_{\mathrm{conv}, 1}(r) = \frac{3}{2} |r| \mathbf{1}_{|r| \le 1}$. -/
def constConvKernel1D (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (3 / 2 : ℝ) * |r| else 0

/-- Definitional formula for `constConvKernel1D`. -/
theorem constConvKernel1D_def (r : ℝ) :
    constConvKernel1D r = if |r| ≤ 1 then (3 / 2 : ℝ) * |r| else 0 := by rfl

/-- Evaluation of `constConvKernel1D` inside the unit ball $|r| \le 1$. -/
@[simp, grind =]
theorem constConvKernel1D_apply_of_le {r : ℝ} (hr : |r| ≤ 1) :
    constConvKernel1D r = (3 / 2 : ℝ) * |r| := by
  rw [constConvKernel1D_def]; exact ite_eq_left hr

/-- Vanishing of `constConvKernel1D` outside the unit ball $|r| > 1$. -/
@[simp, grind =]
theorem constConvKernel1D_apply_of_gt {r : ℝ} (hr : 1 < |r|) :
    constConvKernel1D r = 0 := by
  rw [constConvKernel1D_def]; exact ite_eq_right (not_le_of_gt hr)

/-- Nonnegativity of `constConvKernel1D`. -/
theorem constConvKernel1D_nonneg (r : ℝ) : 0 ≤ constConvKernel1D r := by
  rw [constConvKernel1D_def]; split_ifs <;> positivity

/-- Uniform upper bound `constConvKernel1D r ≤ 3 / 2`. -/
theorem constConvKernel1D_le (r : ℝ) : constConvKernel1D r ≤ (3 / 2 : ℝ) := by
  rw [constConvKernel1D_def]; split_ifs with h <;> nlinarith [abs_nonneg r]

/-- `constDiffKernel1D` is a normalized diffusive nonlocal kernel on $\mathbb{R}$. -/
theorem isNonlocalDiffKernel_constDiffKernel1D :
    IsNonlocalDiffKernel ℝ constDiffKernel1D := by
  have hball : Metric.ball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp [Metric.mem_ball, abs_lt]
  have hcongr : Set.EqOn (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2)
      (fun s : ℝ ↦ constDiffKernel1D ‖s‖ * ‖s‖ ^ 2) (Set.Ioo (-1 : ℝ) 1) := by
    intro s hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    simp [constDiffKernel1D, hs1, Real.norm_eq_abs, sq_abs]
  rw [isNonlocalDiffKernel_iff]
  refine ⟨constDiffKernel1D_nonneg, fun r hr ↦ constDiffKernel1D_apply_of_gt
    (lt_of_lt_of_le hr (le_abs_self r)), ?_, ?_, ?_⟩
  · intro x hx y hy _
    have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hy' : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    simp [hx', hy']
  · rw [hball]
    exact ((continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).congr_fun hcongr measurableSet_Ioo
  · have hint2 :
        ∫ s in (-1 : ℝ)..1, s ^ 2 = ((1 : ℝ) ^ (2 + 1) - (-1 : ℝ) ^ (2 + 1)) / (2 + 1) :=
      integral_pow 2
    rw [hball, setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ (hcongr hs).symm),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, hint2, Module.finrank_self ℝ]
    norm_num

/-- `constConvKernel1D` is a normalized convective nonlocal kernel on $\mathbb{R}$ with
$\eta = 1$. -/
theorem isNonlocalConvKernel_constConvKernel1D :
    IsNonlocalConvKernel ℝ 1 constConvKernel1D := by
  refine isNonlocalConvKernel_of_isNonlocalDiffKernel one_pos (fun r hr ↦ ?_)
    (fun r _ ↦ constConvKernel1D_nonneg r) isNonlocalDiffKernel_constDiffKernel1D
  rw [constConvKernel1D_def, constDiffKernel1D_def, abs_of_nonneg hr, div_one]
  split_ifs <;> ring

end Kernels

end NonlocalPDE

end
