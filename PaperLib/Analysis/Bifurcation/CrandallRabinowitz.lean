module

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.Bifurcation.SimpleEigenvalue

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Crandall–Rabinowitz Bifurcation Theorem from a Simple Eigenvalue

Full $C^k$ ($1 \le k$) Crandall–Rabinowitz theorem on local bifurcation from a simple eigenvalue
(1971) on real Banach spaces $E$ and $Y$. Combining the scalar Lyapunov–Schmidt reduction of
`PaperLib.Analysis.Bifurcation.SimpleEigenvalue` with Banach-valued Hadamard divided-slope
desingularization from `PaperLib.Analysis.Bifurcation.ScalarNormalForm`, we construct the $C^k$
bifurcating parameter curve `crandallRabinowitzParam`, complementary curve
`crandallRabinowitzCompl`, and state curve `crandallRabinowitzState`, prove local zero-set
exhaustiveness and germ uniqueness, and deduce that $\mu_0$ is a bifurcation point from the trivial
branch.

## Main declarations
- `Bifurcation.exists_crandallRabinowitzParam`, `Bifurcation.crandallRabinowitzParam`,
  `Bifurcation.crandallRabinowitzParam_spec`, `Bifurcation.crandallRabinowitzParam_zero`.
- `Bifurcation.crandallRabinowitzCompl`, `Bifurcation.crandallRabinowitzCompl_zero`,
  `Bifurcation.crandallRabinowitzState`, `Bifurcation.crandallRabinowitzState_zero`,
  `Bifurcation.crandallRabinowitzDomDual_state`, `Bifurcation.crandallRabinowitzState_ne_zero`.
- `Bifurcation.exists_crandallRabinowitz_open_nhds`,
  `Bifurcation.exists_crandallRabinowitz_branch`,
  `Bifurcation.exists_crandallRabinowitz_branch_of_simple`,
  `Bifurcation.IsCrandallRabinowitzAt.isBifurcationPoint`,
  `Bifurcation.eventuallyEq_of_crandallRabinowitz_branch`,
  `Bifurcation.exists_crandallRabinowitz_branch_planarTranscriticalMap`.

## References

* Dawit Denu, Sedar Ngoma, Rachidi B. Salako, *Analysis of a time-delayed HIV/AIDS epidemic
  model with education campaigns*, arXiv:2101.05925 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

section StateDerivHelper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_cr_state_zero {v₀ : E} {g : ℝ → E} (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) : HasDerivAt (fun s : ℝ ↦ s • v₀ + s • g s) v₀ 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • v₀) v₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s • g s) 0 0 := by
    simpa [hg0] using (hasDerivAt_id (0 : ℝ)).fun_smul hg.hasDerivAt
  simpa using h1.fun_add h2
end StateDerivHelper

section BranchConstruction
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Existence and local zero-set characterization of the $C^k$ bifurcating parameter curve for the
scalar reduced bifurcation function `crandallRabinowitzReducedFn`. -/
theorem exists_crandallRabinowitzParam {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    let f := crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
    ∃ μCurve : ℝ → ℝ, ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ContDiffOn ℝ (k + 1 : ℕ∞) f (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε) ∧
      ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ μCurve 0 = μ₀ ∧
      (∀ s ∈ Ioo (-ε) ε, μCurve s ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
      (∀ s ∈ Ioo (-ε) ε, f (μCurve s, s) = 0) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
        dividedSlope f (μ, s) = 0 ↔ μ = μCurve s) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
        f (μ, s) = 0 ↔ s = 0 ∨ μ = μCurve s) ∧
      _root_.deriv μCurve 0 = -_root_.deriv (_root_.deriv (fun s ↦ f (μ₀, s))) 0 / 2 := by
  intro f
  obtain ⟨η₀, hη₀, δ₀, hδ₀, hf_cd, -, hf0, hds0, hmix⟩ :=
    exists_rect_contDiffOn_crandallRabinowitzReducedFn hU hmem hk hF h hZ_cl hZ_compl
  have hmemR : (μ₀, (0 : ℝ)) ∈ Ioo (μ₀ - η₀) (μ₀ + η₀) ×ˢ Ioo (-δ₀) δ₀ :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ε, hε, η, hη, hsub, μCurve, hμC, hμC0, hμC_mem, hzero, hG_iff, hf_iff, hd1⟩ :=
    exists_secondary_branch_of_dividedSlope (isOpen_Ioo.prod isOpen_Ioo) hmemR hk hf_cd
      (fun μ hμ ↦ hf0 μ hμ.1) hds0 (by rw [hmix]; exact one_ne_zero)
  rw [hmix, mul_one] at hd1
  exact ⟨μCurve, ε, hε, η, hη, hf_cd.mono hsub, hμC, hμC0, hμC_mem, hzero, hG_iff, hf_iff, hd1⟩

/-- The **Crandall–Rabinowitz bifurcating parameter curve** $\mu : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def crandallRabinowitzParam {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) : ℝ → ℝ :=
  (exists_crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl).choose

/-- Defining `Exists.choose` unfolding of `crandallRabinowitzParam`. -/
theorem crandallRabinowitzParam_def {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl =
      (exists_crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl).choose := by rfl

/-- Defining regularity, divided-slope zero-locus, and first-derivative properties of
`crandallRabinowitzParam`. -/
theorem crandallRabinowitzParam_spec {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ContDiffOn ℝ (k + 1 : ℕ∞) (crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl)
        (Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε) ∧
      ContDiffOn ℝ k (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl) (Ioo (-ε) ε) ∧
      crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl 0 = μ₀ ∧
      (∀ s ∈ Ioo (-ε) ε,
        crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s ∈ Ioo (μ₀ - η) (μ₀ + η)) ∧
      (∀ s ∈ Ioo (-ε) ε, crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
        (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s, s) = 0) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
        dividedSlope (crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl) (μ, s) = 0 ↔
          μ = crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s) ∧
      (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
        crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ, s) = 0 ↔
          s = 0 ∨ μ = crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s) ∧
      _root_.deriv (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl) 0 =
        -_root_.deriv (_root_.deriv (fun s ↦
          crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ₀, s))) 0 / 2 :=
  (exists_crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl).choose_spec

/-- At $s = 0$, the bifurcating parameter curve `crandallRabinowitzParam` equals $\mu_0$. -/
@[simp, grind =] theorem crandallRabinowitzParam_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl 0 = μ₀ := by
  obtain ⟨_, _, _, _, _, _, h0, _⟩ := crandallRabinowitzParam_spec hU hmem hk hF h hZ_cl hZ_compl
  exact h0

/-- The **Crandall–Rabinowitz complementary curve** $z : \mathbb{R} \to Z$, defined via the
Banach-valued Hadamard divided slope of $\psi(\mu, s v_0)$ along $(\mu(s), s)$. -/
noncomputable def crandallRabinowitzCompl {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (s : ℝ) : Z :=
  dividedSlope
    (fun q : ℝ × ℝ ↦
      (crandallRabinowitzSplitting h hZ_cl hZ_compl).complementMap hU hmem hF
        (WithTop.coe_ne_zero.mpr (by simp)) (h.paramKerEmbed q))
    (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s, s)

/-- Explicit divided-slope formula unfolding `crandallRabinowitzCompl`. -/
theorem crandallRabinowitzCompl_def {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (s : ℝ) :
    crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl s =
      dividedSlope
        (fun q : ℝ × ℝ ↦
          (crandallRabinowitzSplitting h hZ_cl hZ_compl).complementMap hU hmem hF
            (WithTop.coe_ne_zero.mpr (by simp)) (h.paramKerEmbed q))
        (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl s, s) := by rfl

/-- The **Crandall–Rabinowitz bifurcating state curve** $x(s) = s v_0 + s z(s) \in E$. -/
noncomputable def crandallRabinowitzState {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (s : ℝ) : E :=
  s • v₀ + s • (crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl s : E)

/-- Explicit formula unfolding `crandallRabinowitzState` as $s v_0 + s z(s)$. -/
theorem crandallRabinowitzState_def {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (s : ℝ) :
    crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl s =
      s • v₀ + s • (crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl s : E) := by rfl

/-- At amplitude $s = 0$, the complementary curve `crandallRabinowitzCompl` vanishes. -/
@[simp, grind =] theorem crandallRabinowitzCompl_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl 0 = 0 := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk1 : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ∞) := WithTop.coe_le_coe.mpr le_add_self
  have : CompleteSpace Z := hZ_cl.completeSpace_coe
  rw [crandallRabinowitzCompl_def, crandallRabinowitzParam_zero, dividedSlope_zero_right]
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hψ_d : HasFDerivAt (S.complementMap hU hmem hF hk0)
      (fderiv ℝ (S.complementMap hU hmem hF hk0) (μ₀, 0)) (h.paramKerEmbed (μ₀, 0)) := by
    rw [hemb_0]
    exact ((S.contDiffAt_complementMap_base hU hmem hF hk0).differentiableAt hk0).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed (μ₀, s)))
      (fderiv ℝ (S.complementMap hU hmem hF hk0) (μ₀, 0) (0, ⟨v₀, h.mem_ker⟩)) 0 := by
    simpa [Function.comp_def] using
      (hψ_d.comp (μ₀, (0 : ℝ)) h.paramKerEmbed.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) μ₀) (hasDerivAt_id 0))
  rw [hd.deriv, S.fderiv_complementMap_apply_inr hU hmem hF hk1 ⟨v₀, h.mem_ker⟩]; rfl

/-- At amplitude $s = 0$, the bifurcating state curve `crandallRabinowitzState` vanishes. -/
@[simp, grind =] theorem crandallRabinowitzState_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl 0 = 0 := by
  simp [crandallRabinowitzState_def]

/-- The domain dual functional `crandallRabinowitzDomDual` recovers the amplitude parameter $s$
along `crandallRabinowitzState`. -/
@[simp] theorem crandallRabinowitzDomDual_state {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) (s : ℝ) :
    crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl
        (crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl s) = s := by
  rw [crandallRabinowitzState_def, map_add, map_smul, map_smul,
    crandallRabinowitzDomDual_apply_self,
    crandallRabinowitzDomDual_apply_of_mem h.ne_zero hZ_cl hZ_compl
      (crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl s).property]
  simp

/-- For every nonzero amplitude $s \ne 0$, `crandallRabinowitzState` is nonzero. -/
theorem crandallRabinowitzState_ne_zero {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {s : ℝ} (hs : s ≠ 0) :
    crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl s ≠ 0 := by
  intro h0
  have hs0 := congrArg (crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl) h0
  rw [crandallRabinowitzDomDual_state, map_zero] at hs0; exact hs hs0

/-- **Crandall–Rabinowitz Simple-Eigenvalue Theorem (named branch witnesses)**: on real Banach
spaces $E, Y$, for $F \in C^{k+1}(U, Y)$ ($1 \le k$), `IsCrandallRabinowitzAt F μ₀ v₀`, and any
closed complement $Z$ of $\mathbb{R} v_0$, there exist $\varepsilon > 0$ and an open neighborhood
$W \subseteq U$ of $(\mu_0, 0)$ on which `crandallRabinowitzParam`, `crandallRabinowitzCompl`, and
`crandallRabinowitzState` are $C^k$, tangent to $v_0$ at $s = 0$, solve $F(\mu(s), x(s)) = 0$, and
exhaust $\{q \in W \mid F q = 0\} = \{q \in W \mid q.2 = 0\} \cup \{(\mu(s), x(s)) \mid |s| <
\varepsilon\}$. -/
theorem exists_crandallRabinowitz_open_nhds {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    let μ := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
    let z := crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl
    let x := crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl
    ∃ ε > (0 : ℝ), ∃ W : Set (ℝ × E), IsOpen W ∧ (μ₀, (0 : E)) ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ k z (Ioo (-ε) ε) ∧
      ContDiffOn ℝ k (fun s : ℝ ↦ s • z s) (Ioo (-ε) ε) ∧ ContDiffOn ℝ k x (Ioo (-ε) ε) ∧
      HasDerivAt x v₀ 0 ∧ _root_.deriv x 0 = v₀ ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, (μ s, x s) ∈ W ∧ F (μ s, x s) = 0) ∧
      {q ∈ W | F q = 0} = {q ∈ W | q.2 = 0} ∪ (fun s ↦ (μ s, x s)) '' Ioo (-ε) ε := by
  intro μ z x
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  let φ₀ := crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hk0' : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hk) (by norm_num)
  have : CompleteSpace Z := hZ_cl.completeSpace_coe
  obtain ⟨ε₁, hε₁, η₁, hη₁, -, hμ_cd₁, hμ0, -, hf_sol₁, -, hf_iff₁, -⟩ :=
    crandallRabinowitzParam_spec hU hmem hk hF h hZ_cl hZ_compl
  obtain ⟨U₀, V, hU₀_open, hμU₀, hV_open, h0V, hψ_cd, -, hUV_mem, hUV_iff⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hU hmem hF hk0 h.apply_zero
  let ψs : ℝ × ℝ → S.domCompl := fun q ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed q)
  have hemb_0 := h.paramKerEmbed_zero_right μ₀
  have hψ_triv := S.eventually_complementMap_zero_of_trivial hU hmem hF hk0 h.eventually_zero
  have hpre : h.paramKerEmbed ⁻¹' U₀ ∈ 𝓝 (μ₀, (0 : ℝ)) :=
    (hU₀_open.preimage h.paramKerEmbed.continuous).mem_nhds (by simpa [hemb_0] using hμU₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre; obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hA hψ_triv) h.eventually_zero)
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hB
  let η := min η₁ η₂
  have hη_pos : 0 < η := lt_min hη₁ hη₂
  have hJ_sub₁ : Ioo (μ₀ - η) (μ₀ + η) ⊆ Ioo (μ₀ - η₁) (μ₀ + η₁) :=
    fun a ha ↦ ⟨by linarith [ha.1, min_le_left η₁ η₂], by linarith [ha.2, min_le_left η₁ η₂]⟩
  have hJ_ball₂ : ∀ a ∈ Ioo (μ₀ - η) (μ₀ + η), a ∈ Metric.ball μ₀ η₂ := fun a ha ↦ by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ha.1, min_le_right η₁ η₂], by linarith [ha.2, min_le_right η₁ η₂]⟩
  let R₂ := Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-δ₂) δ₂
  have hR₂_sub : R₂ ⊆ h.paramKerEmbed ⁻¹' U₀ := fun ⟨a, s⟩ ⟨ha, hs⟩ ↦
    hAB ⟨((hη₂_sub (hJ_ball₂ a ha)).1).1,
      hδ₂_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  have hψs_cd : ContDiffOn ℝ (k + 1 : ℕ∞) ψs R₂ :=
    hψ_cd.comp h.paramKerEmbed.contDiff.contDiffOn hR₂_sub
  have hR₂_star : ∀ q ∈ R₂, ∀ t ∈ Icc (0 : ℝ) 1, (q.1, t * q.2) ∈ R₂ :=
    fun ⟨_, s⟩ ⟨ha, hs⟩ _ ht ↦
      ⟨ha, by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  have hG_cd : ContDiffOn ℝ k (dividedSlope ψs) R₂ :=
    contDiffOn_dividedSlope (isOpen_Ioo.prod isOpen_Ioo) hR₂_star hψs_cd
  have h0_ε₁ : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨neg_neg_of_pos hε₁, hε₁⟩
  have hμ_cont0 : ContinuousAt μ 0 := (hμ_cd₁.contDiffAt (isOpen_Ioo.mem_nhds h0_ε₁)).continuousAt
  have hμ_pre : μ ⁻¹' Ioo (μ₀ - η) (μ₀ + η) ∈ 𝓝 (0 : ℝ) :=
    hμ_cont0.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (by change crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl 0 ∈ _
          rw [hμ0]; exact ⟨by linarith, by linarith⟩))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds
      (⟨neg_neg_of_pos (lt_min hε₁ hδ₂), lt_min hε₁ hδ₂⟩ :
        (0 : ℝ) ∈ Ioo (-(min ε₁ δ₂)) (min ε₁ δ₂))) hμ_pre)
  have hε_mem : ∀ s ∈ Ioo (-ε) ε, s ∈ Ioo (-ε₁) ε₁ ∧ s ∈ Ioo (-δ₂) δ₂ ∧
      μ s ∈ Ioo (μ₀ - η) (μ₀ + η) := fun s hs ↦ by
    obtain ⟨hs_min, hμs⟩ := hε_ball (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
    exact ⟨⟨by linarith [hs_min.1, min_le_left ε₁ δ₂], by linarith [hs_min.2, min_le_left ε₁ δ₂]⟩,
      ⟨by linarith [hs_min.1, min_le_right ε₁ δ₂], by linarith [hs_min.2, min_le_right ε₁ δ₂]⟩,
      hμs⟩
  have hμ_cd : ContDiffOn ℝ k μ (Ioo (-ε) ε) := hμ_cd₁.mono fun s hs ↦ (hε_mem s hs).1
  have hz_eq_G : z = fun s ↦ dividedSlope ψs (μ s, s) :=
    funext (crandallRabinowitzCompl_def hU hmem hk hF h hZ_cl hZ_compl)
  have hz_cd : ContDiffOn ℝ k z (Ioo (-ε) ε) := by
    rw [hz_eq_G]
    exact hG_cd.comp (hμ_cd.prodMk contDiffOn_id) fun s hs ↦ ⟨(hε_mem s hs).2.2, (hε_mem s hs).2.1⟩
  have hsz_cd : ContDiffOn ℝ k (fun s : ℝ ↦ s • z s) (Ioo (-ε) ε) := contDiffOn_id.smul hz_cd
  have hx_eq_fn : x = fun s ↦ s • v₀ + s • (z s : E) :=
    funext (crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl)
  have hx_cd : ContDiffOn ℝ k x (Ioo (-ε) ε) := by
    rw [hx_eq_fn]
    exact (contDiffOn_id.smul contDiffOn_const).add (Z.subtypeL.contDiff.comp_contDiffOn hsz_cd)
  have hz_diff0 : DifferentiableAt ℝ (fun s : ℝ ↦ (z s : E)) 0 :=
    ((Z.subtypeL.contDiff.comp_contDiffOn hz_cd).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).differentiableAt hk0'
  have hx_hd : HasDerivAt x v₀ 0 := by
    rw [hx_eq_fn]
    exact hasDerivAt_cr_state_zero hz_diff0 (by simp [z, crandallRabinowitzCompl_zero])
  have hsz_eq_ψ : ∀ s ∈ Ioo (-ε) ε, s • z s = ψs (μ s, s) := fun s hs ↦ by
    have hqR₂ : (μ s, s) ∈ R₂ := ⟨(hε_mem s hs).2.2, (hε_mem s hs).2.1⟩
    have hψ0 : ψs (μ s, 0) = 0 := by
      change S.complementMap hU hmem hF hk0 (h.paramKerEmbed (μ s, 0)) = 0
      rw [h.paramKerEmbed_zero_right]; exact ((hη₂_sub (hJ_ball₂ (μ s) hqR₂.1)).1).2
    rw [show z s = dividedSlope ψs (μ s, s) from
      crandallRabinowitzCompl_def hU hmem hk hF h hZ_cl hZ_compl s]
    exact (eq_smul_dividedSlope (isOpen_Ioo.prod isOpen_Ioo)
      (hψs_cd.of_le (WithTop.coe_le_coe.mpr le_add_self))
      (fun t ht ↦ hR₂_star (μ s, s) hqR₂ t ht) hψ0).symm
  let W : Set (ℝ × E) := U ∩ {q : ℝ × E | q.1 ∈ Ioo (μ₀ - η) (μ₀ + η) ∧
    φ₀ q.2 ∈ Ioo (-ε) ε ∧ S.projDomCompl q.2 ∈ V}
  have hW_open : IsOpen W := hU.inter ((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage (φ₀.continuous.comp continuous_snd)).inter
      (hV_open.preimage (S.projDomCompl.continuous.comp continuous_snd))))
  have hmemW : (μ₀, (0 : E)) ∈ W :=
    ⟨hmem, ⟨by linarith, by linarith⟩,
      by change φ₀ 0 ∈ Ioo (-ε) ε; rw [map_zero]; exact ⟨neg_neg_of_pos hε_pos, hε_pos⟩,
      by simpa using h0V⟩
  have hbranch : ∀ s ∈ Ioo (-ε) ε, (μ s, x s) ∈ W ∧ F (μ s, x s) = 0 := fun s hs ↦ by
    have hqR₂ : (μ s, s) ∈ R₂ := ⟨(hε_mem s hs).2.2, (hε_mem s hs).2.1⟩
    have hpU₀ : h.paramKerEmbed (μ s, s) ∈ U₀ := hR₂_sub hqR₂
    have hsz : s • z s = ψs (μ s, s) := hsz_eq_ψ s hs
    have hx_eq : x s = (0 : E) + ((h.paramKerEmbed (μ s, s)).2 : E) + (ψs (μ s, s) : E) := by
      rw [zero_add, show x s = s • v₀ + s • (z s : E) from
        crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl s,
        ← Submodule.coe_smul, hsz, h.paramKerEmbed_apply]
    have hproj_z : S.projDomCompl (x s) = ψs (μ s, s) := by
      rw [show x s = ((⟨s • v₀, Submodule.smul_mem _ _ h.mem_ker⟩ :
            (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker) : E) + ((s • z s : S.domCompl) : E) by
          rw [show x s = _ from crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl s,
            Submodule.coe_smul],
        map_add, S.projDomCompl_apply_ker, zero_add,
        S.projDomCompl_apply_domCompl (s • z s : S.domCompl), hsz]
    have hφ_x : φ₀ (x s) ∈ Ioo (-ε) ε := by
      change φ₀ (crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl s) ∈ Ioo (-ε) ε
      rwa [crandallRabinowitzDomDual_state]
    have hW_s : (μ s, x s) ∈ W := ⟨by rw [hx_eq]; exact (hUV_mem _ hpU₀).1, hqR₂.1,
      hφ_x, by rw [hproj_z]; exact (hUV_mem _ hpU₀).2⟩
    have hΦ0 : S.reducedMap hU hmem hF hk0 (h.paramKerEmbed (μ s, s)) = 0 :=
      (reducedMap_eq_zero_iff_crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (μ s) s).mpr
        (hf_sol₁ s (hε_mem s hs).1)
    exact ⟨hW_s, by rw [hx_eq]; exact ((hUV_iff _ hpU₀ _ (hUV_mem _ hpU₀).2).2).mpr ⟨rfl, hΦ0⟩⟩
  refine ⟨ε, hε_pos, W, hW_open, hmemW, inter_subset_left, hμ_cd, hz_cd, hsz_cd, hx_cd,
    hx_hd, hx_hd.deriv, fun s _ hne ↦
      crandallRabinowitzState_ne_zero hU hmem hk hF h hZ_cl hZ_compl hne, hbranch, ?_⟩
  ext ⟨a, y⟩; simp only [Set.mem_ofPred_eq, mem_union, mem_image]
  refine ⟨fun ⟨⟨haU, haJ, hs_in, hwV⟩, hF0⟩ ↦ ?_, ?_⟩
  · let s := φ₀ y
    have hs_δ₂ : s ∈ Ioo (-δ₂) δ₂ := (hε_mem s hs_in).2.1
    have hpU₀ : h.paramKerEmbed (a, s) ∈ U₀ := hR₂_sub ⟨haJ, hs_δ₂⟩
    have hy_decomp : (0 : E) + ((h.paramKerEmbed (a, s)).2 : E) + (S.projDomCompl y : E) = y := by
      rw [zero_add, show ((h.paramKerEmbed (a, s)).2 : E) = (S.projKer y : E) by
        rw [coe_projKer_crandallRabinowitzSplitting]; rfl, S.projKer_add_projDomCompl y]
    obtain ⟨hw_eq, hΦ0⟩ := ((hUV_iff _ hpU₀ (S.projDomCompl y) hwV).2).mp (hy_decomp.symm ▸ hF0)
    have hf0_as : crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl (a, s) = 0 :=
      (reducedMap_eq_zero_iff_crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl a s).mp hΦ0
    rcases (hf_iff₁ a (hJ_sub₁ haJ) s (hε_mem s hs_in).1).mp hf0_as with hs0 | ha_eq
    · left; refine ⟨⟨haU, haJ, hs_in, hwV⟩, ?_⟩
      have hp0 : h.paramKerEmbed (a, s) = (a, 0) := by
        have hs0' : s = 0 := hs0; rw [hs0', h.paramKerEmbed_zero_right]
      have hw0 : S.projDomCompl y = 0 := by
        rw [hw_eq, hp0]; exact ((hη₂_sub (hJ_ball₂ a haJ)).1).2
      rw [← hy_decomp, hp0, hw0]; simp
    · right; refine ⟨s, hs_in, Prod.ext ha_eq.symm ?_⟩
      have hsz_s : (s • (z s : E)) = (ψs (μ s, s) : E) := by
        rw [← Submodule.coe_smul, hsz_eq_ψ s hs_in]
      rw [show x s = s • v₀ + s • (z s : E) from
        crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl s,
        hsz_s, ← hy_decomp, zero_add, hw_eq]
      have ha_μ : a = μ s := ha_eq
      rw [ha_μ]; rfl
  · rintro (⟨hqW, hy0⟩ | ⟨s, hs_in, heq_pair⟩)
    · exact ⟨hqW, by have hy0' : y = 0 := hy0; rw [hy0']; exact (hη₂_sub (hJ_ball₂ a hqW.2.1)).2⟩
    · rw [← heq_pair]; exact hbranch s hs_in

/-- Existential packaging of the **Crandall–Rabinowitz Simple-Eigenvalue Theorem** over a prescribed
closed complement $Z$ of $\mathbb{R} v_0$. -/
theorem exists_crandallRabinowitz_branch {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    ∃ ε > (0 : ℝ), ∃ W : Set (ℝ × E), IsOpen W ∧ (μ₀, (0 : E)) ∈ W ∧ W ⊆ U ∧
      ∃ (μ : ℝ → ℝ) (z : ℝ → Z),
        μ 0 = μ₀ ∧ z 0 = 0 ∧ ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ k z (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k (fun s : ℝ ↦ s • z s) (Ioo (-ε) ε) ∧
        ContDiffOn ℝ k (fun s : ℝ ↦ s • v₀ + s • (z s : E)) (Ioo (-ε) ε) ∧
        HasDerivAt (fun s : ℝ ↦ s • v₀ + s • (z s : E)) v₀ 0 ∧
        (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • v₀ + s • (z s : E) ≠ 0) ∧
        (∀ s ∈ Ioo (-ε) ε, (μ s, s • v₀ + s • (z s : E)) ∈ W ∧
          F (μ s, s • v₀ + s • (z s : E)) = 0) ∧
        {q ∈ W | F q = 0} = {q ∈ W | q.2 = 0} ∪
          (fun s ↦ (μ s, s • v₀ + s • (z s : E))) '' Ioo (-ε) ε := by
  obtain ⟨ε, hε, W, hW, hmW, hWU, hμ, hz, hsz, hx, hxd, -, hne, hbr, hset⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk hF h hZ_cl hZ_compl
  have hx_eq := funext (crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl)
  rw [hx_eq] at hx hxd hne hbr hset
  exact ⟨ε, hε, W, hW, hmW, hWU, _, _,
    crandallRabinowitzParam_zero hU hmem hk hF h hZ_cl hZ_compl,
    crandallRabinowitzCompl_zero hU hmem hk hF h hZ_cl hZ_compl,
    hμ, hz, hsz, hx, hxd, hne, hbr, hset⟩

/-- Complement-free corollary of the Crandall–Rabinowitz theorem (choosing $Z$ via Hahn–Banach). -/
theorem exists_crandallRabinowitz_branch_of_simple {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀) :
    ∃ (Z : Submodule ℝ E) (ε : ℝ) (W : Set (ℝ × E)) (μ : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set E) ∧ IsCompl (Submodule.span ℝ {v₀}) Z ∧ 0 < ε ∧
      IsOpen W ∧ (μ₀, (0 : E)) ∈ W ∧ W ⊆ U ∧ μ 0 = μ₀ ∧ z 0 = 0 ∧
      ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ k z (Ioo (-ε) ε) ∧
      HasDerivAt (fun s : ℝ ↦ s • v₀ + s • (z s : E)) v₀ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • v₀ + s • (z s : E) ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, (μ s, s • v₀ + s • (z s : E)) ∈ W ∧
        F (μ s, s • v₀ + s • (z s : E)) = 0) ∧
      {q ∈ W | F q = 0} = {q ∈ W | q.2 = 0} ∪
        (fun s ↦ (μ s, s • v₀ + s • (z s : E))) '' Ioo (-ε) ε := by
  obtain ⟨Z, hZ_cl, hZ_compl⟩ := exists_isClosed_isCompl_span_singleton h.ne_zero
  obtain ⟨ε, hε, W, hW, hmW, hWU, μ, z, hμ0, hz0, hμ, hz, -, -, hxd, hne, hbr, hset⟩ :=
    exists_crandallRabinowitz_branch hU hmem hk hF h hZ_cl hZ_compl
  exact ⟨Z, ε, W, μ, z, hZ_cl, hZ_compl, hε, hW, hmW, hWU, hμ0, hz0, hμ, hz, hxd, hne, hbr, hset⟩

/-- Under `IsCrandallRabinowitzAt F μ₀ v₀`, $\mu_0$ is a bifurcation point from the trivial
branch. -/
theorem IsCrandallRabinowitzAt.isBifurcationPoint {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (h : IsCrandallRabinowitzAt F μ₀ v₀) : IsBifurcationPoint F μ₀ := by
  obtain ⟨U, hU_nhds, hF_on⟩ := h.contDiffAt.contDiffOn (m := ((1 : ℕ∞) + 1 : ℕ∞)) le_rfl (by simp)
  obtain ⟨U', hU'_sub, hU'_open, hmU'⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨Z, hZ_cl, hZ_compl⟩ := exists_isClosed_isCompl_span_singleton h.ne_zero
  obtain ⟨ε, hε, W, -, -, -, hμ, -, -, hx, -, -, hne, hbr, -⟩ :=
    exists_crandallRabinowitz_open_nhds (k := 1) hU'_open hmU' le_rfl (hF_on.mono hU'_sub)
      h hZ_cl hZ_compl
  have hIoo : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩
  refine IsBifurcationPoint.of_real_curve h.apply_zero
    (hμ.continuousOn.continuousAt hIoo) (hx.continuousOn.continuousAt hIoo)
    (crandallRabinowitzParam_zero _ _ _ _ _ _ _) (crandallRabinowitzState_zero _ _ _ _ _ _ _) ?_
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with s hs hne0
  exact ⟨(hbr s hs).2, hne s hs hne0⟩

/-- **Local germ uniqueness of the Crandall–Rabinowitz branch**: any curves $(\tilde\mu, \tilde z)$
continuous at $0$ with $(\tilde\mu(0), \tilde z(0)) = (\mu_0, 0)$ solving
$F(\tilde\mu(s), s v_0 + s \tilde z(s)) = 0$ near $0$ agree as germs at $0$ with
`(crandallRabinowitzParam, crandallRabinowitzCompl)`. -/
theorem eventuallyEq_of_crandallRabinowitz_branch {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) {μ₁ : ℝ → ℝ} {z₁ : ℝ → Z}
    (hμ₁_cont : ContinuousAt μ₁ 0) (hz₁_cont : ContinuousAt z₁ 0)
    (hμ₁_0 : μ₁ 0 = μ₀) (hz₁_0 : z₁ 0 = 0)
    (hsol : ∀ᶠ s in 𝓝[≠] (0 : ℝ), F (μ₁ s, s • v₀ + s • (z₁ s : E)) = 0) :
    μ₁ =ᶠ[𝓝 0] crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl ∧
      z₁ =ᶠ[𝓝 0] crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl := by
  let μ := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
  let z := crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl
  let x := crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl
  let φ₀ := crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl
  obtain ⟨ε, hε, W, hW_open, hmW, -, -, -, -, -, -, -, -, -, hset⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk hF h hZ_cl hZ_compl
  let γ₁ : ℝ → ℝ × E := fun s ↦ (μ₁ s, s • v₀ + s • (z₁ s : E))
  have hγ₁_cont : ContinuousAt γ₁ 0 := hμ₁_cont.prodMk
    ((continuousAt_id.smul continuousAt_const).add
      (continuousAt_id.smul (continuous_subtypeVal.continuousAt.comp hz₁_cont)))
  have hγ₁_W : ∀ᶠ s in 𝓝 (0 : ℝ), γ₁ s ∈ W :=
    hγ₁_cont.preimage_mem_nhds (by simpa [γ₁, hμ₁_0, hz₁_0] using hW_open.mem_nhds hmW)
  have hpunc : ∀ᶠ s in 𝓝[≠] (0 : ℝ), μ₁ s = μ s ∧ z₁ s = z s := by
    filter_upwards [nhdsWithin_le_nhds hγ₁_W, hsol, self_mem_nhdsWithin] with s hsW hsF hs_ne
    have hmem_zero : γ₁ s ∈ {q ∈ W | F q = 0} := ⟨hsW, hsF⟩
    rw [hset] at hmem_zero
    have hφ_γ₁ : φ₀ (γ₁ s).2 = s := by
      simp [γ₁, φ₀, crandallRabinowitzDomDual_apply_of_mem h.ne_zero hZ_cl hZ_compl (z₁ s).property]
    rcases hmem_zero with ⟨_, hy0⟩ | ⟨t, _, ht_eq⟩
    · exfalso; rw [hy0, map_zero] at hφ_γ₁; exact hs_ne hφ_γ₁.symm
    · have hst : t = s := by
        have h1 := congrArg (fun q : ℝ × E ↦ φ₀ q.2) ht_eq
        simpa [x, φ₀, hφ_γ₁] using h1
      subst hst
      have hμ_eq : μ t = μ₁ t := congrArg Prod.fst ht_eq
      have hx_eq : t • v₀ + t • (z t : E) = t • v₀ + t • (z₁ t : E) := by
        rw [← crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl t]
        exact congrArg Prod.snd ht_eq
      have hz_eq : (z₁ t : E) = (z t : E) :=
        smul_right_injective E hs_ne (add_left_cancel hx_eq).symm
      exact ⟨hμ_eq.symm, Subtype.ext hz_eq⟩
  rw [eventually_nhdsWithin_iff] at hpunc
  refine ⟨hpunc.mono fun s hs ↦ ?_, hpunc.mono fun s hs ↦ ?_⟩
  · rcases eq_or_ne s 0 with rfl | hne
    · exact hμ₁_0.trans (crandallRabinowitzParam_zero hU hmem hk hF h hZ_cl hZ_compl).symm
    · exact (hs hne).1
  · rcases eq_or_ne s 0 with rfl | hne
    · exact hz₁_0.trans (crandallRabinowitzCompl_zero hU hmem hk hF h hZ_cl hZ_compl).symm
    · exact (hs hne).2

end BranchConstruction

section PlanarBranchWitness

/-- Non-vacuity witness on $\mathbb{R} \times \mathbb{R}^2$: `planarTranscriticalMap` admits a
smooth Crandall–Rabinowitz bifurcating branch at $(0, 0)$ tangent to $e_0$ that exhausts all
nontrivial local solutions. -/
theorem exists_crandallRabinowitz_branch_planarTranscriticalMap :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
      (W : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (μ : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCompl (Submodule.span ℝ {e₀}) Z ∧ 0 < ε ∧
      IsOpen W ∧ (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈ W ∧ μ 0 = 0 ∧ z 0 = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ (⊤ : ℕ∞) z (Ioo (-ε) ε) ∧
      HasDerivAt (fun s : ℝ ↦ s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) e₀ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) ∈ W ∧
        planarTranscriticalMap (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) = 0) ∧
      {q ∈ W | planarTranscriticalMap q = 0} = {q ∈ W | q.2 = 0} ∪
        (fun s ↦ (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)))) '' Ioo (-ε) ε := by
  obtain ⟨Z, ε, W, μ, z, hZ_cl, hZ_compl, hε, hW, hmW, -, hμ0, hz0, hμ, hz, hxd, hne, hbr,
    hset⟩ := exists_crandallRabinowitz_branch_of_simple (k := ⊤) isOpen_univ (mem_univ (0, 0))
      (by simp) (contDiff_planarTranscriticalMap.contDiffOn.of_le le_top)
      isCrandallRabinowitzAt_planarTranscriticalMap
  exact ⟨Z, ε, W, μ, z, hZ_cl, hZ_compl, hε, hW, hmW, hμ0, hz0, hμ, hz, hxd, hne, hbr, hset⟩

end PlanarBranchWitness

end Bifurcation
end
