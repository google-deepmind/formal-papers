module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Physical-Space Difference-Quotient Besov Spaces on Domain Pairs

This module develops physical-space difference-quotient Besov spaces
$B^{\alpha,\infty}_q(D; D_1; F)$ on pairs of subsets $(D, D_1)$ of a normed additive group $E$
equipped with a measure $\mu$ (specializing to finite-dimensional real inner product spaces with an
additive Haar measure $\mu$, automatically covering `volume` on $\mathbb{R}$, $\mathbb{R}^M$, and
product spacetimes $\mathbb{R} \times \mathbb{R}^d$).

## Main declarations

- `MeasureTheory.fwdDiff`: forward difference operator $(\Delta_\xi g)(x) = g(x + \xi) - g(x)$.
- `MeasureTheory.ambientPairStepSet`: admissible nonzero translation steps
  $S(D, D_1) = \{\xi \neq 0 : D + \xi \subseteq D_1\}$.
- `MeasureTheory.ambientBesovDiffQuotient`: extended-valued $L^q$ difference quotient
  $\|\xi\|^{-\alpha} \|\Delta_\xi g\|_{L^q(D, \mu)}$.
- `MeasureTheory.ambientPairBesovESeminorm`, `MeasureTheory.ambientPairBesovSeminorm`,
  `MeasureTheory.MemAmbientPairBesov`, `MeasureTheory.ambientPairBesovENorm`,
  `MeasureTheory.ambientPairBesovNorm`, `MeasureTheory.ambientPairBesovNorm_eq_add`:
  extended and real-valued Besov seminorms, norms, and membership predicate.
- `MeasureTheory.ambientBesovESeminorm`,
  `MeasureTheory.ambientBesovESeminorm_le_ambientPairBesovESeminorm`:
  fixed-radius Besov seminorm over $B_r(0) \setminus \{0\}$ and comparison under
  $N_r(D) \subseteq D_1$.
- `MeasureTheory.ambientPairActiveSet`, `MeasureTheory.isOpen_ambientPairActiveSet`,
  `MeasureTheory.ambientPairActiveSet_thickening_eq`: active ambient domain
  $D_{\mathrm{act}}(D, D_1) = D \cup \bigcup_{\xi \in S(D, D_1)} (D + \xi)$.
- `MeasureTheory.AmbientPairBesovLp`, `MeasureTheory.AmbientPairBesovLp.instNormedAddCommGroup`,
  `MeasureTheory.AmbientPairBesovLp.instNormedSpace`,
  `MeasureTheory.AmbientPairBesovLp.instCompleteSpace`,
  `MeasureTheory.AmbientPairBesovLp.instNontrivial`: bundled Banach space structure on
  $B^{\alpha,\infty}_q(D; D_1; F)$ over a.e. equivalence classes on $D_{\mathrm{act}}(D, D_1)$.
- `MeasureTheory.MemAmbientPairBesov.locallyIntegrableOn_thickening`: automatic local integrability
  on $N_r(D)$ whenever $D$ is open, $1 \le q$, $r > 0$, and $N_r(D) \subseteq D_1$.
- `MeasureTheory.memAmbientPairBesov_const_of_isBounded`,
  `MeasureTheory.not_memAmbientPairBesov_indicator_Icc_of_one_lt`: positive and negative witnesses
  for `MemAmbientPairBesov`.
-/

@[expose] public section

namespace MeasureTheory

open Set Filter Topology
open scoped ENNReal NNReal

section BasicDefinitions

variable {E F : Type*}

/-- Forward difference operator $(\Delta_\xi g)(x) = g(x + \xi) - g(x)$. -/
def fwdDiff [Add E] [Sub F] (ξ : E) (g : E → F) (x : E) : F :=
  g (x + ξ) - g x

/-- Definitional formula for `MeasureTheory.fwdDiff`. -/
theorem fwdDiff_def [Add E] [Sub F] (ξ : E) (g : E → F) :
    fwdDiff ξ g = fun x ↦ g (x + ξ) - g x := rfl

@[simp, grind =]
theorem fwdDiff_apply [Add E] [Sub F] (ξ : E) (g : E → F) (x : E) :
    fwdDiff ξ g x = g (x + ξ) - g x := rfl

@[simp, grind =]
theorem fwdDiff_zero_fun [Add E] [AddGroup F] (ξ : E) :
    fwdDiff ξ (0 : E → F) = 0 := by
  ext x; simp

@[simp]
theorem fwdDiff_const [Add E] [AddGroup F] (ξ : E) (c : F) :
    fwdDiff ξ (fun _ : E ↦ c) = 0 := by
  ext x; simp

@[simp, grind =]
theorem fwdDiff_zero_step [AddZeroClass E] [AddGroup F] (g : E → F) :
    fwdDiff (0 : E) g = 0 := by
  ext x; simp

@[simp, grind =]
theorem fwdDiff_add [Add E] [AddCommGroup F] (ξ : E) (f g : E → F) :
    fwdDiff ξ (f + g) = fwdDiff ξ f + fwdDiff ξ g := by
  ext x; simp [add_sub_add_comm]

@[simp, grind =]
theorem fwdDiff_sub [Add E] [AddCommGroup F] (ξ : E) (f g : E → F) :
    fwdDiff ξ (f - g) = fwdDiff ξ f - fwdDiff ξ g := by
  ext x; simp; abel

@[simp, grind =]
theorem fwdDiff_neg [Add E] [AddCommGroup F] (ξ : E) (g : E → F) :
    fwdDiff ξ (-g) = -fwdDiff ξ g := by
  ext x; simp; abel

@[simp, grind =]
theorem fwdDiff_const_smul {R : Type*} [Add E] [AddGroup F] [Monoid R] [DistribMulAction R F]
    (ξ : E) (c : R) (g : E → F) :
    fwdDiff ξ (c • g) = c • fwdDiff ξ g := by
  ext x; simp [smul_sub]

/-- Admissible nonzero translation steps
$S(D, D_1) = \{\xi \neq 0 : \forall x \in D,\; x + \xi \in D_1\}$. -/
def ambientPairStepSet [Zero E] [Add E] (D D₁ : Set E) : Set E :=
  {ξ | ξ ≠ 0 ∧ ∀ x ∈ D, x + ξ ∈ D₁}

/-- Definitional formula for `MeasureTheory.ambientPairStepSet`. -/
theorem ambientPairStepSet_def [Zero E] [Add E] (D D₁ : Set E) :
    ambientPairStepSet D D₁ = {ξ | ξ ≠ 0 ∧ ∀ x ∈ D, x + ξ ∈ D₁} := rfl

@[simp, grind =]
theorem mem_ambientPairStepSet_iff [Zero E] [Add E] {D D₁ : Set E} {ξ : E} :
    ξ ∈ ambientPairStepSet D D₁ ↔ ξ ≠ 0 ∧ ∀ x ∈ D, x + ξ ∈ D₁ := Iff.rfl

/-- Monotonicity of `MeasureTheory.ambientPairStepSet` in the ambient neighborhood $D_1$. -/
theorem ambientPairStepSet_mono_right [Zero E] [Add E] {D D₁ D₂ : Set E} (h : D₁ ⊆ D₂) :
    ambientPairStepSet D D₁ ⊆ ambientPairStepSet D D₂ :=
  fun _ hξ ↦ ⟨hξ.1, fun x hx ↦ h (hξ.2 x hx)⟩

/-- Anti-monotonicity of `MeasureTheory.ambientPairStepSet` in the inner set $D$. -/
theorem ambientPairStepSet_anti_left [Zero E] [Add E] {D D' D₁ : Set E} (h : D' ⊆ D) :
    ambientPairStepSet D D₁ ⊆ ambientPairStepSet D' D₁ :=
  fun _ hξ ↦ ⟨hξ.1, fun x hx ↦ hξ.2 x (h hx)⟩

/-- Active ambient domain $D_{\mathrm{act}}(D, D_1) = D \cup \bigcup_{\xi \in S(D, D_1)} (D + \xi)$
consisting of all points sampled by $L^q(D)$ and the difference quotients on $(D, D_1)$. -/
def ambientPairActiveSet [AddGroup E] (D D₁ : Set E) : Set E :=
  D ∪ ⋃ ξ ∈ ambientPairStepSet D D₁, (fun y ↦ y - ξ) ⁻¹' D

/-- Definitional formula for `MeasureTheory.ambientPairActiveSet`. -/
theorem ambientPairActiveSet_def [AddGroup E] (D D₁ : Set E) :
    ambientPairActiveSet D D₁ = D ∪ ⋃ ξ ∈ ambientPairStepSet D D₁, (fun y ↦ y - ξ) ⁻¹' D := rfl

@[simp, grind =]
theorem mem_ambientPairActiveSet_iff [AddGroup E] {D D₁ : Set E} {y : E} :
    y ∈ ambientPairActiveSet D D₁ ↔ y ∈ D ∨ ∃ ξ ∈ ambientPairStepSet D D₁, y - ξ ∈ D := by
  simp [ambientPairActiveSet_def]

/-- Inclusion $D \subseteq D_{\mathrm{act}}(D, D_1)$. -/
theorem subset_ambientPairActiveSet [AddGroup E] (D D₁ : Set E) :
    D ⊆ ambientPairActiveSet D D₁ := subset_union_left

/-- Inclusion $D_{\mathrm{act}}(D, D_1) \subseteq D_1$ whenever $D \subseteq D_1$. -/
theorem ambientPairActiveSet_subset [AddGroup E] {D D₁ : Set E} (hsub : D ⊆ D₁) :
    ambientPairActiveSet D D₁ ⊆ D₁ := by
  intro y hy
  rw [mem_ambientPairActiveSet_iff] at hy
  rcases hy with hyD | ⟨ξ, hξ, hyξ⟩
  · exact hsub hyD
  · simpa [sub_add_cancel] using hξ.2 (y - ξ) hyξ

/-- Shifted inclusion $D \subseteq (x \mapsto x + \xi)^{-1}(D_{\mathrm{act}}(D, D_1))$ for every
admissible step $\xi \in S(D, D_1)$. -/
theorem subset_preimage_add_ambientPairActiveSet [AddGroup E] {D D₁ : Set E} {ξ : E}
    (hξ : ξ ∈ ambientPairStepSet D D₁) :
    D ⊆ (fun x ↦ x + ξ) ⁻¹' ambientPairActiveSet D D₁ := fun x hx ↦ by
  rw [mem_preimage, mem_ambientPairActiveSet_iff]
  exact Or.inr ⟨ξ, hξ, by simpa using hx⟩

/-- Openness of $D_{\mathrm{act}}(D, D_1)$ whenever $D$ is open in a topological additive group. -/
theorem isOpen_ambientPairActiveSet [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {D D₁ : Set E} (hD : IsOpen D) : IsOpen (ambientPairActiveSet D D₁) :=
  hD.union (isOpen_biUnion fun _ _ ↦ hD.preimage (continuous_id.sub continuous_const))

/-- When $D_1 = N_r(D)$ ($r > 0$), the active ambient set equals the entire thickening $N_r(D)$. -/
theorem ambientPairActiveSet_thickening_eq [SeminormedAddCommGroup E] (D : Set E) {r : ℝ}
    (hr : 0 < r) :
    ambientPairActiveSet D (Metric.thickening r D) = Metric.thickening r D := by
  refine Subset.antisymm (ambientPairActiveSet_subset (Metric.self_subset_thickening hr D))
    fun y hy ↦ ?_
  obtain ⟨x, hx, hdist⟩ := Metric.mem_thickening_iff.mp hy
  rw [mem_ambientPairActiveSet_iff]
  by_cases hyx : y = x
  · exact Or.inl (hyx ▸ hx)
  · refine Or.inr ⟨y - x, ⟨sub_ne_zero.mpr hyx, fun z hz ↦ ?_⟩, by simpa using hx⟩
    exact Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa [dist_eq_norm] using hdist⟩

/-- Every nonzero step of norm $< r$ is admissible for $(D, D_1)$ when $N_r(D) \subseteq D_1$. -/
theorem ball_sdiff_zero_subset_ambientPairStepSet [SeminormedAddCommGroup E] {D D₁ : Set E} {r : ℝ}
    (hsep : Metric.thickening r D ⊆ D₁) :
    Metric.ball (0 : E) r \ {0} ⊆ ambientPairStepSet D D₁ := by
  rintro ξ ⟨hball, hne⟩
  refine ⟨hne, fun x hx ↦ hsep (Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩)⟩
  simpa [dist_eq_norm] using hball

end BasicDefinitions

section BesovSeminorm

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F]

/-- Extended-valued $L^q(D, \mu)$ difference quotient
$\|\xi\|^{-\alpha} \|\Delta_\xi g\|_{L^q(D, \mu)}$. -/
noncomputable def ambientBesovDiffQuotient (α : ℝ) (q : ℝ≥0∞) (D : Set E) (μ : Measure E)
    (g : E → F) (ξ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖ξ‖ ^ (-α)) * eLpNorm (fwdDiff ξ g) q (μ.restrict D)

/-- Definitional formula for `MeasureTheory.ambientBesovDiffQuotient`. -/
theorem ambientBesovDiffQuotient_def (α : ℝ) (q : ℝ≥0∞) (D : Set E) (μ : Measure E)
    (g : E → F) :
    ambientBesovDiffQuotient α q D μ g =
      fun ξ ↦ ENNReal.ofReal (‖ξ‖ ^ (-α)) * eLpNorm (fwdDiff ξ g) q (μ.restrict D) := rfl

@[simp, grind =]
theorem ambientBesovDiffQuotient_apply (α : ℝ) (q : ℝ≥0∞) (D : Set E) (μ : Measure E)
    (g : E → F) (ξ : E) :
    ambientBesovDiffQuotient α q D μ g ξ =
      ENNReal.ofReal (‖ξ‖ ^ (-α)) * eLpNorm (fwdDiff ξ g) q (μ.restrict D) := rfl

/-- Real-valued difference quotient formula for nonzero steps $\xi \neq 0$:
$(\|\xi\|^{-\alpha} \|\Delta_\xi g\|_{L^q(D, \mu)}).\mathrm{toReal} =
\|\Delta_\xi g\|_{L^q(D, \mu)} / \|\xi\|^\alpha$. -/
theorem ambientBesovDiffQuotient_toReal (α : ℝ) (q : ℝ≥0∞) (D : Set E) (μ : Measure E)
    (g : E → F) {ξ : E} (hξ : ξ ≠ 0) :
    (ambientBesovDiffQuotient α q D μ g ξ).toReal =
      (eLpNorm (fwdDiff ξ g) q (μ.restrict D)).toReal / ‖ξ‖ ^ α := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [ambientBesovDiffQuotient_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le (-α)), Real.rpow_neg hpos.le, inv_mul_eq_div]

/-- Extended-valued ambient-pair Besov seminorm
$|g|_{B^{\alpha,\infty}_q(D; D_1, \mu)} =
\sup_{\xi \in S(D, D_1)} \|\xi\|^{-\alpha} \|\Delta_\xi g\|_{L^q(D, \mu)}$. -/
noncomputable def ambientPairBesovESeminorm (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) : ℝ≥0∞ :=
  sSup (ambientBesovDiffQuotient α q D μ g '' ambientPairStepSet D D₁)

/-- Definitional formula for `MeasureTheory.ambientPairBesovESeminorm`. -/
theorem ambientPairBesovESeminorm_def (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) :
    ambientPairBesovESeminorm α q D D₁ μ g =
      sSup (ambientBesovDiffQuotient α q D μ g '' ambientPairStepSet D D₁) := rfl

/-- Real-valued ambient-pair Besov seminorm
$|g|_{B^{\alpha,\infty}_q(D; D_1, \mu)} \in \mathbb{R}_{\ge 0}$. -/
noncomputable def ambientPairBesovSeminorm (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) : ℝ :=
  (ambientPairBesovESeminorm α q D D₁ μ g).toReal

/-- Definitional formula for `MeasureTheory.ambientPairBesovSeminorm`. -/
theorem ambientPairBesovSeminorm_def (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) :
    ambientPairBesovSeminorm α q D D₁ μ g =
      (ambientPairBesovESeminorm α q D D₁ μ g).toReal := rfl

/-- Nonnegativity of `MeasureTheory.ambientPairBesovSeminorm`. -/
theorem ambientPairBesovSeminorm_nonneg (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) : 0 ≤ ambientPairBesovSeminorm α q D D₁ μ g :=
  ENNReal.toReal_nonneg

/-- Membership in the ambient-pair Besov space $B^{\alpha,\infty}_q(D; D_1, \mu; F)$:
$g \in L^q(D, \mu)$ and $|g|_{B^{\alpha,\infty}_q(D; D_1, \mu)} < \infty$. -/
def MemAmbientPairBesov (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E) (g : E → F) : Prop :=
  MemLp g q (μ.restrict D) ∧ ambientPairBesovESeminorm α q D D₁ μ g < ⊤

/-- Definitional equivalence for `MeasureTheory.MemAmbientPairBesov`. -/
@[simp, grind =]
theorem memAmbientPairBesov_iff (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E) (g : E → F) :
    MemAmbientPairBesov α q D D₁ μ g ↔
      MemLp g q (μ.restrict D) ∧ ambientPairBesovESeminorm α q D D₁ μ g < ⊤ := Iff.rfl

/-- Extended-valued ambient-pair Besov norm
$\|g\|_{L^q(D, \mu)} + |g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$. -/
noncomputable def ambientPairBesovENorm (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) : ℝ≥0∞ :=
  eLpNorm g q (μ.restrict D) + ambientPairBesovESeminorm α q D D₁ μ g

/-- Definitional formula for `MeasureTheory.ambientPairBesovENorm`. -/
theorem ambientPairBesovENorm_def (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) :
    ambientPairBesovENorm α q D D₁ μ g =
      eLpNorm g q (μ.restrict D) + ambientPairBesovESeminorm α q D D₁ μ g := rfl

/-- Real-valued ambient-pair Besov norm. -/
noncomputable def ambientPairBesovNorm (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) : ℝ :=
  (ambientPairBesovENorm α q D D₁ μ g).toReal

/-- Definitional formula for `MeasureTheory.ambientPairBesovNorm`. -/
theorem ambientPairBesovNorm_def (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (g : E → F) :
    ambientPairBesovNorm α q D D₁ μ g = (ambientPairBesovENorm α q D D₁ μ g).toReal := rfl

/-- Exact real-valued norm decomposition
$\|g\|_{B^{\alpha,\infty}_q(D; D_1, \mu)} =
\|g\|_{L^q(D, \mu)} + |g|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$
for $g \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
theorem ambientPairBesovNorm_eq_add {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E} {μ : Measure E} {g : E → F}
    (hg : MemAmbientPairBesov α q D D₁ μ g) :
    ambientPairBesovNorm α q D D₁ μ g =
      (eLpNorm g q (μ.restrict D)).toReal + ambientPairBesovSeminorm α q D D₁ μ g := by
  rw [ambientPairBesovNorm_def, ambientPairBesovENorm_def, ambientPairBesovSeminorm_def,
    ENNReal.toReal_add hg.1.eLpNorm_lt_top.ne hg.2.ne]

/-- Extended-valued fixed-radius Besov seminorm over steps $\xi \in B_r(0) \setminus \{0\}$. -/
noncomputable def ambientBesovESeminorm (α : ℝ) (q : ℝ≥0∞) (D : Set E) (r : ℝ) (μ : Measure E)
    (g : E → F) : ℝ≥0∞ :=
  sSup (ambientBesovDiffQuotient α q D μ g '' (Metric.ball (0 : E) r \ {0}))

/-- Definitional formula for `MeasureTheory.ambientBesovESeminorm`. -/
theorem ambientBesovESeminorm_def (α : ℝ) (q : ℝ≥0∞) (D : Set E) (r : ℝ) (μ : Measure E)
    (g : E → F) :
    ambientBesovESeminorm α q D r μ g =
      sSup (ambientBesovDiffQuotient α q D μ g '' (Metric.ball (0 : E) r \ {0})) := rfl

/-- Monotonicity comparing the fixed-radius Besov seminorm with the ambient-pair Besov seminorm
when $N_r(D) \subseteq D_1$. -/
theorem ambientBesovESeminorm_le_ambientPairBesovESeminorm (α : ℝ) (q : ℝ≥0∞) {D D₁ : Set E}
    {r : ℝ} (hsep : Metric.thickening r D ⊆ D₁) (μ : Measure E) (g : E → F) :
    ambientBesovESeminorm α q D r μ g ≤ ambientPairBesovESeminorm α q D D₁ μ g :=
  sSup_le_sSup (image_mono (ball_sdiff_zero_subset_ambientPairStepSet hsep))

/-- Monotonicity of `MeasureTheory.ambientBesovESeminorm` in the radius $r$. -/
theorem ambientBesovESeminorm_mono_radius (α : ℝ) (q : ℝ≥0∞) (D : Set E) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (μ : Measure E) (g : E → F) :
    ambientBesovESeminorm α q D r₁ μ g ≤ ambientBesovESeminorm α q D r₂ μ g :=
  sSup_le_sSup (image_mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hr)))

/-- Forward difference bound by the fixed-radius Besov seminorm for $0 < \|\xi\| < r$. -/
theorem eLpNorm_fwdDiff_le_ambientBesovESeminorm {α : ℝ} {q : ℝ≥0∞} {D : Set E} {r : ℝ}
    {μ : Measure E} (g : E → F) {ξ : E} (hξ0 : ξ ≠ 0) (hξr : ‖ξ‖ < r) :
    eLpNorm (fwdDiff ξ g) q (μ.restrict D) ≤
      ENNReal.ofReal (‖ξ‖ ^ α) * ambientBesovESeminorm α q D r μ g := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hmem : ξ ∈ Metric.ball (0 : E) r \ {0} := ⟨by simpa [Metric.mem_ball] using hξr, hξ0⟩
  calc eLpNorm (fwdDiff ξ g) q (μ.restrict D)
      = ENNReal.ofReal (‖ξ‖ ^ α) * ambientBesovDiffQuotient α q D μ g ξ := by
        rw [ambientBesovDiffQuotient_apply, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le α), ← Real.rpow_add hpos,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (‖ξ‖ ^ α) * ambientBesovESeminorm α q D r μ g :=
        mul_le_mul_of_nonneg_left (le_sSup (mem_image_of_mem _ hmem)) zero_le

/-- Forward difference bound by the ambient-pair Besov seminorm for $\xi \in S(D, D_1)$. -/
theorem eLpNorm_fwdDiff_le_ambientPairBesovESeminorm {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E}
    {μ : Measure E} (g : E → F) {ξ : E} (hξ : ξ ∈ ambientPairStepSet D D₁) :
    eLpNorm (fwdDiff ξ g) q (μ.restrict D) ≤
      ENNReal.ofReal (‖ξ‖ ^ α) * ambientPairBesovESeminorm α q D D₁ μ g := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ.1
  calc eLpNorm (fwdDiff ξ g) q (μ.restrict D)
      = ENNReal.ofReal (‖ξ‖ ^ α) * ambientBesovDiffQuotient α q D μ g ξ := by
        rw [ambientBesovDiffQuotient_apply, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le α), ← Real.rpow_add hpos,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (‖ξ‖ ^ α) * ambientPairBesovESeminorm α q D D₁ μ g :=
        mul_le_mul_of_nonneg_left (le_sSup (mem_image_of_mem _ hξ)) zero_le

/-- Vanishing of `MeasureTheory.ambientPairBesovESeminorm` on the zero function. -/
@[simp, grind =]
theorem ambientPairBesovESeminorm_zero (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E) :
    ambientPairBesovESeminorm α q D D₁ μ (0 : E → F) = 0 := by
  simp only [ambientPairBesovESeminorm_def, sSup_image]
  refine iSup₂_eq_bot.mpr fun ξ _ ↦ ?_
  simp [ambientBesovDiffQuotient_apply]

/-- Vanishing of `MeasureTheory.ambientPairBesovESeminorm` on constant functions. -/
@[simp]
theorem ambientPairBesovESeminorm_const (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (μ : Measure E)
    (c : F) :
    ambientPairBesovESeminorm α q D D₁ μ (fun _ : E ↦ c) = 0 := by
  simp only [ambientPairBesovESeminorm_def, sSup_image]
  refine iSup₂_eq_bot.mpr fun ξ _ ↦ ?_
  simp [ambientBesovDiffQuotient_apply]

/-- Homogeneity of `MeasureTheory.ambientPairBesovESeminorm` under real scalar multiplication. -/
theorem ambientPairBesovESeminorm_const_smul [NormedSpace ℝ F] (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E)
    (μ : Measure E) (c : ℝ) (g : E → F) :
    ambientPairBesovESeminorm α q D D₁ μ (c • g) =
      ‖c‖ₑ * ambientPairBesovESeminorm α q D D₁ μ g := by
  simp only [ambientPairBesovESeminorm_def, sSup_image, ambientBesovDiffQuotient_apply,
    ENNReal.mul_iSup]
  refine iSup_congr fun ξ ↦ iSup_congr fun _ ↦ ?_
  rw [fwdDiff_const_smul, eLpNorm_const_smul]
  ac_rfl

/-- Subadditivity of `MeasureTheory.ambientPairBesovESeminorm` for $1 \le q$. -/
theorem ambientPairBesovESeminorm_add_le (α : ℝ) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (D D₁ : Set E)
    (μ : Measure E) (f g : E → F) :
    ambientPairBesovESeminorm α q D D₁ μ (f + g) ≤
      ambientPairBesovESeminorm α q D D₁ μ f + ambientPairBesovESeminorm α q D D₁ μ g := by
  simp only [ambientPairBesovESeminorm_def, sSup_image]
  refine iSup₂_le fun ξ hξ ↦ ?_
  calc ambientBesovDiffQuotient α q D μ (f + g) ξ
      = ENNReal.ofReal (‖ξ‖ ^ (-α)) *
          eLpNorm (fwdDiff ξ f + fwdDiff ξ g) q (μ.restrict D) := by
        rw [ambientBesovDiffQuotient_apply, fwdDiff_add]
    _ ≤ ENNReal.ofReal (‖ξ‖ ^ (-α)) *
          (eLpNorm (fwdDiff ξ f) q (μ.restrict D) + eLpNorm (fwdDiff ξ g) q (μ.restrict D)) :=
        mul_le_mul_of_nonneg_left (eLpNorm_add_le hq1) zero_le
    _ = ambientBesovDiffQuotient α q D μ f ξ + ambientBesovDiffQuotient α q D μ g ξ := by
        rw [mul_add, ambientBesovDiffQuotient_apply, ambientBesovDiffQuotient_apply]
    _ ≤ (⨆ η ∈ ambientPairStepSet D D₁, ambientBesovDiffQuotient α q D μ f η) +
          (⨆ η ∈ ambientPairStepSet D D₁, ambientBesovDiffQuotient α q D μ g η) :=
        add_le_add (le_iSup₂ (f := fun η _ ↦ ambientBesovDiffQuotient α q D μ f η) ξ hξ)
          (le_iSup₂ (f := fun η _ ↦ ambientBesovDiffQuotient α q D μ g η) ξ hξ)

/-- Congruence of $L^q(D, \mu)$ norm under a.e. equality on the active ambient set. -/
theorem eLpNorm_congr_of_ae_active (q : ℝ≥0∞) {D D₁ : Set E} {μ : Measure E} {f g : E → F}
    (hfg : f =ᵐ[μ.restrict (ambientPairActiveSet D D₁)] g) :
    eLpNorm f q (μ.restrict D) = eLpNorm g q (μ.restrict D) :=
  eLpNorm_congr_ae (ae_mono (Measure.restrict_mono_set μ (subset_ambientPairActiveSet D D₁)) hfg)

end BesovSeminorm

section TranslationInvariantProperties

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup F]

/-- Congruence of $\Delta_\xi f$ on $D$ under a.e. equality on $D_{\mathrm{act}}(D, D_1)$. -/
theorem fwdDiff_ae_eq_of_ae_active {D D₁ : Set E} {f g : E → F}
    (hfg : f =ᵐ[μ.restrict (ambientPairActiveSet D D₁)] g)
    {ξ : E} (hξ : ξ ∈ ambientPairStepSet D D₁) :
    fwdDiff ξ f =ᵐ[μ.restrict D] fwdDiff ξ g := by
  have hmp := (measurePreserving_add_right μ ξ).restrict_preimage_emb
    (MeasurableEquiv.addRight ξ).measurableEmbedding (ambientPairActiveSet D D₁)
  have hsh : (fun x ↦ f (x + ξ)) =ᵐ[μ.restrict D] (fun x ↦ g (x + ξ)) :=
    ae_mono (Measure.restrict_mono_set μ (subset_preimage_add_ambientPairActiveSet hξ))
      (hmp.quasiMeasurePreserving.ae_eq_comp hfg)
  have h0 : f =ᵐ[μ.restrict D] g :=
    ae_mono (Measure.restrict_mono_set μ (subset_ambientPairActiveSet D D₁)) hfg
  exact hsh.sub h0

/-- Congruence of `MeasureTheory.ambientPairBesovESeminorm` under a.e. equality on
$D_{\mathrm{act}}(D, D_1)$. -/
theorem ambientPairBesovESeminorm_congr_of_ae_active (α : ℝ) (q : ℝ≥0∞) {D D₁ : Set E}
    {f g : E → F} (hfg : f =ᵐ[μ.restrict (ambientPairActiveSet D D₁)] g) :
    ambientPairBesovESeminorm α q D D₁ μ f = ambientPairBesovESeminorm α q D D₁ μ g := by
  simp only [ambientPairBesovESeminorm_def, sSup_image, ambientBesovDiffQuotient_apply]
  exact iSup_congr fun ξ ↦ iSup_congr fun hξ ↦
    congrArg _ (eLpNorm_congr_ae (fwdDiff_ae_eq_of_ae_active hfg hξ))

/-- $L^q$ control on shifted preimages $(y \mapsto y - \xi)^{-1}(D)$ for $\xi = 0$ or
$\xi \in S(D, D_1)$. -/
theorem eLpNorm_shift_preimage_le (α : ℝ) {q : ℝ≥0∞} (hq1 : 1 ≤ q) {D D₁ : Set E}
    (g : E → F) {ξ : E} (hξ : ξ = 0 ∨ ξ ∈ ambientPairStepSet D D₁) :
    eLpNorm g q (μ.restrict ((fun y ↦ y - ξ) ⁻¹' D)) ≤
      eLpNorm g q (μ.restrict D) +
        ENNReal.ofReal (‖ξ‖ ^ α) * ambientPairBesovESeminorm α q D D₁ μ g := by
  rcases hξ with rfl | hξ_mem
  · simp
  · by_cases htop : eLpNorm g q (μ.restrict D) +
        ENNReal.ofReal (‖ξ‖ ^ α) * ambientPairBesovESeminorm α q D D₁ μ g = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨hg_lt, hmul_lt⟩ := ENNReal.add_lt_top.mp (lt_top_iff_ne_top.mpr htop)
      have hdq := eLpNorm_fwdDiff_le_ambientPairBesovESeminorm (α := α) (q := q) (μ := μ) g hξ_mem
      have hgD : MemLp g q (μ.restrict D) :=
        (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq1)).2 hg_lt
      have hfdD : MemLp (fwdDiff ξ g) q (μ.restrict D) :=
        (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq1)).2 (hdq.trans_lt hmul_lt)
      have heq_fn : (fun x ↦ g (x + ξ)) = g + fwdDiff ξ g := by ext x; simp
      have hshD : MemLp (fun x ↦ g (x + ξ)) q (μ.restrict D) := by
        rw [heq_fn]; exact hgD.add hfdD
      have hmp_neg := (measurePreserving_add_right μ (-ξ)).restrict_preimage_emb
        (MeasurableEquiv.addRight (-ξ)).measurableEmbedding D
      have hpre_neg : (fun y ↦ y + -ξ) ⁻¹' D = (fun y ↦ y - ξ) ⁻¹' D := by
        ext y; simp [sub_eq_add_neg]
      rw [hpre_neg] at hmp_neg
      have hcomp_eq : (fun x ↦ g (x + ξ)) ∘ (fun y ↦ y + -ξ) = g := by ext y; simp
      have hlhs : eLpNorm g q (μ.restrict ((fun y ↦ y - ξ) ⁻¹' D)) =
          eLpNorm (fun x ↦ g (x + ξ)) q (μ.restrict D) := by
        nth_rw 1 [← hcomp_eq]
        exact eLpNorm_comp_measurePreserving hshD.aestronglyMeasurable hmp_neg
      rw [hlhs, heq_fn]
      exact (eLpNorm_add_le hq1).trans (add_le_add le_rfl hdq)

/-- Shifted $L^q$ membership for every $g \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
theorem memLp_shift_preimage_of_memAmbientPairBesov {α : ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    {D D₁ : Set E} {g : E → F} (hg : MemAmbientPairBesov α q D D₁ μ g)
    {ξ : E} (hξ : ξ = 0 ∨ ξ ∈ ambientPairStepSet D D₁) :
    MemLp g q (μ.restrict ((fun y ↦ y - ξ) ⁻¹' D)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq1)).2 <|
    (eLpNorm_shift_preimage_le α hq1 g hξ).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hg.1.eLpNorm_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2⟩)

end TranslationInvariantProperties

section LocalIntegrability

variable {E F : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E] [MeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F]

/-- Local integrability on the open thickening $N_r(D)$ from uniform integrability on compact
intersections with admissible shifted copies of $D$. -/
theorem locallyIntegrableOn_thickening_of_forall_shift_integrableOn {D D₁ : Set E} (hD : IsOpen D)
    {r : ℝ} (hr : 0 < r) (hsep : Metric.thickening r D ⊆ D₁) {f : E → F}
    (hint : ∀ {C : Set E}, IsCompact C → C ⊆ Metric.thickening r D →
      ∀ {ξ : E}, ξ = 0 ∨ ξ ∈ ambientPairStepSet D D₁ →
        IntegrableOn f (C ∩ (fun y ↦ y - ξ) ⁻¹' D) μ) :
    LocallyIntegrableOn f (Metric.thickening r D) μ := by
  let ι := Unit ⊕ ↥(ambientPairStepSet D D₁)
  let sh : ι → E := Sum.elim (fun _ ↦ 0) Subtype.val
  let W : ι → Set E := fun i ↦ (fun y ↦ y - sh i) ⁻¹' D
  have hsh_adm : ∀ i, sh i = 0 ∨ sh i ∈ ambientPairStepSet D D₁ := by
    rintro (_ | ⟨ξ, hξ⟩)
    · exact Or.inl rfl
    · exact Or.inr hξ
  have hWo : ∀ i, IsOpen (W i) := fun _ ↦ hD.preimage (continuous_id.sub continuous_const)
  have hth_sub : Metric.thickening r D ⊆ ⋃ i, W i := by
    have hunion : (⋃ i, W i) = ambientPairActiveSet D D₁ := by
      ext y; simp [W, sh, ι, ambientPairActiveSet_def]
    rw [hunion, ← ambientPairActiveSet_thickening_eq D hr]
    intro y hy
    rw [mem_ambientPairActiveSet_iff] at hy ⊢
    exact hy.imp id fun ⟨ξ, hξ, hyξ⟩ ↦ ⟨ξ, ⟨hξ.1, fun z hz ↦ hsep (hξ.2 z hz)⟩, hyξ⟩
  refine (locallyIntegrableOn_iff Metric.isOpen_thickening.isLocallyClosed).mpr
    fun C hCth hCc ↦ ?_
  obtain ⟨t, ht_cov⟩ := hCc.elim_finite_subcover W hWo (hCth.trans hth_sub)
  classical
  have hfin_int : IntegrableOn f (⋃ i ∈ t, C ∩ W i) μ := by
    refine Finset.induction_on t (by simp) fun i s _ ih ↦ ?_
    rw [Finset.set_biUnion_insert]
    exact (hint hCc hCth (hsh_adm i)).union ih
  refine hfin_int.mono_set fun y hyC ↦ ?_
  obtain ⟨i, hit, hyWi⟩ := mem_iUnion₂.mp (ht_cov hyC)
  exact mem_biUnion hit ⟨hyC, hyWi⟩

/-- Automatic local integrability on the open $r$-thickening $N_r(D)$ for every
$g \in B^{\alpha,\infty}_q(D; D_1, \mu; F)$ ($D$ open, $1 \le q$, $r > 0$,
$N_r(D) \subseteq D_1$, $\mu$ locally finite and right-translation invariant). -/
theorem MemAmbientPairBesov.locallyIntegrableOn_thickening [BorelSpace E] [IsLocallyFiniteMeasure μ]
    [μ.IsAddRightInvariant] {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E} (hD : IsOpen D) (hq1 : 1 ≤ q)
    {r : ℝ} (hr : 0 < r) (hsep : Metric.thickening r D ⊆ D₁) {g : E → F}
    (hg : MemAmbientPairBesov α q D D₁ μ g) :
    LocallyIntegrableOn g (Metric.thickening r D) μ :=
  locallyIntegrableOn_thickening_of_forall_shift_integrableOn hD hr hsep fun {C} hCc _ {ξ} hξ ↦ by
    have hvol : μ (C ∩ (fun y ↦ y - ξ) ⁻¹' D) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt hCc.measure_lt_top
    have : IsFiniteMeasure (μ.restrict (C ∩ (fun y ↦ y - ξ) ⁻¹' D)) :=
      ⟨by simpa using hvol⟩
    exact ((memLp_shift_preimage_of_memAmbientPairBesov hq1 hg hξ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_right)).integrable hq1

end LocalIntegrability

section GluingHelpers

private lemma stronglyMeasurable_glued_of_disjoint {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {S : ℕ → Set α} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : Pairwise (Function.onFun Disjoint S)) {mk_fn : ℕ → α → F}
    (hmk : ∀ k, StronglyMeasurable (mk_fn k)) :
    ∃ g_lim : α → F, StronglyMeasurable g_lim ∧ ∀ k, ∀ y ∈ S k, g_lim y = mk_fn k y := by
  let gseq : ℕ → α → F := fun N y ↦ ∑ k ∈ Finset.range N, (S k).indicator (mk_fn k) y
  have hgseq_sm : ∀ N, StronglyMeasurable (gseq N) := fun N ↦ by
    have hsum : gseq N = ∑ k ∈ Finset.range N, (S k).indicator (mk_fn k) := by
      ext y; simp [gseq]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum (Finset.range N) fun k _ ↦
      (hmk k).indicator (hS_meas k)
  let g_lim : α → F := fun y ↦ ∑' k : ℕ, (S k).indicator (mk_fn k) y
  have hg_on_S : ∀ k, ∀ y ∈ S k, g_lim y = mk_fn k y := fun k y hyk ↦ by
    dsimp only [g_lim]
    rw [tsum_eq_single k fun j hjk ↦ ?_, Set.indicator_of_mem hyk]
    exact Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (hS_disj hjk.symm) hyk) _
  have htend : ∀ y, Tendsto (fun N ↦ gseq N y) atTop (𝓝 (g_lim y)) := fun y ↦ by
    by_cases hy : ∃ k, y ∈ S k
    · rcases hy with ⟨k₀, hyk₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
      rw [hg_on_S k₀ y hyk₀]
      dsimp only [gseq]
      rw [Finset.sum_eq_single k₀ (fun j _ hjk₀ ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hnot),
        Set.indicator_of_mem hyk₀]
      exact Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (hS_disj hjk₀.symm) hyk₀) _
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      have hall0 : ∀ k, (S k).indicator (mk_fn k) y = 0 := fun k ↦
        Set.indicator_of_notMem (fun hmem ↦ hy ⟨k, hmem⟩) _
      simp [gseq, g_lim, hall0]
  exact ⟨g_lim, stronglyMeasurable_of_tendsto atTop hgseq_sm (tendsto_pi_nhds.mpr htend), hg_on_S⟩

private lemma tendsto_eLpNorm_sub_of_tendsto_lp {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : ℕ → Lp F q ν} {w₀ : Lp F q ν}
    (htend : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n ↦ eLpNorm (w n - w₀ : Lp F q ν) q ν) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ((ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_iff_norm_sub_tendsto_zero.mp htend)).congr fun n ↦ ?_
  rw [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]

private lemma eLpNorm_le_of_eventually_ae_add_of_tendsto_zero {α F : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup F] {q : ℝ≥0∞} (hq1 : 1 ≤ q) {f : α → F}
    {h g : ℕ → α → F} {c : ℝ≥0∞}
    (hae : ∀ᶠ n in atTop, f =ᵐ[ν] h n + g n)
    (hh : ∀ᶠ n in atTop, eLpNorm (h n) q ν ≤ c)
    (hg : Tendsto (fun n ↦ eLpNorm (g n) q ν) atTop (𝓝 0)) :
    eLpNorm f q ν ≤ c := by
  have hrhs : Tendsto (fun n ↦ c + eLpNorm (g n) q ν) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add hg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs ?_
  filter_upwards [hae, hh] with n haen hhn
  rw [eLpNorm_congr_ae haen]
  exact (eLpNorm_add_le hq1).trans (add_le_add hhn le_rfl)

private lemma exists_stronglyMeasurable_ae_eq_of_isOpen_tendsto_lp {E F : Type*}
    [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {q : ℝ≥0∞} [Fact (1 ≤ q)] {ι : Type*}
    {W : ι → Set E} (hWo : ∀ i, IsOpen (W i)) {fseq : ℕ → E → F}
    (hmem : ∀ n i, MemLp (fseq n) q (μ.restrict (W i))) {L : ∀ i, Lp F q (μ.restrict (W i))}
    (hL : ∀ i, Tendsto (fun n ↦ (hmem n i).toLp) atTop (𝓝 (L i))) :
    ∃ g_lim : E → F, StronglyMeasurable g_lim ∧ ∀ i, g_lim =ᵐ[μ.restrict (W i)] L i := by
  have hq1 : 1 ≤ q := Fact.out
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let v : ∀ i : ι, ℕ → Lp F q (μ.restrict (W i)) := fun i n ↦ (hmem n i).toLp
  obtain ⟨T, hTc, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  rcases T.eq_empty_or_nonempty with hTemp | hTne
  · refine ⟨0, stronglyMeasurable_zero, fun i ↦ ?_⟩
    have hWi_emp : W i = ∅ :=
      eq_empty_of_subset (subset_iUnion W i) (by simpa [hTemp] using hTcov.symm)
    have h0 : μ.restrict (W i) = 0 := by rw [hWi_emp, Measure.restrict_empty]
    simp [EventuallyEq, h0]
  · obtain ⟨idx, hidx⟩ := hTc.exists_eq_range hTne
    let S_set : ℕ → Set E := fun k ↦ W (idx k) \ ⋃ j < k, W (idx j)
    have hS_meas : ∀ k, MeasurableSet (S_set k) := fun k ↦ (hWo (idx k)).measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ (hWo (idx j)).measurableSet)
    have hS_disj : Pairwise (Function.onFun Disjoint S_set) := fun j k hjk ↦
      Set.disjoint_left.mpr fun y hyj hyk ↦ (lt_trichotomy j k).elim
        (fun hlt ↦ hyk.2 (mem_iUnion₂.mpr ⟨j, hlt, hyj.1⟩)) fun h ↦
        h.elim (fun heq ↦ hjk heq) (fun hgt ↦ hyj.2 (mem_iUnion₂.mpr ⟨k, hgt, hyk.1⟩))
    have hS_union : (⋃ k, S_set k) = ⋃ i, W i := by
      rw [← hTcov, hidx, biUnion_range]; ext y; simp only [mem_iUnion, S_set, Set.mem_sdiff]
      refine ⟨fun ⟨k, hyk, _⟩ ↦ ⟨k, hyk⟩, fun ⟨k, hyk⟩ ↦ ?_⟩
      induction k using Nat.strongRecOn with
      | ind k ih =>
        by_cases hex : ∃ j < k, y ∈ W (idx j)
        · rcases hex with ⟨j, hj, hyj⟩; exact ih j hj hyj
        · exact ⟨k, hyk, fun hmem ↦ hex (by simpa using hmem)⟩
    obtain ⟨g_lim, hg_sm, hg_on_S⟩ := stronglyMeasurable_glued_of_disjoint hS_meas hS_disj
      (fun k ↦ (Lp.aestronglyMeasurable (L (idx k))).stronglyMeasurable_mk)
    refine ⟨g_lim, hg_sm, fun i ↦ ?_⟩
    have hWi_cov : W i = ⋃ k, W i ∩ S_set k := by
      rw [← inter_iUnion, hS_union, inter_eq_left.mpr (subset_iUnion W i)]
    nth_rw 1 [hWi_cov]
    refine (ae_restrict_iUnion_iff _ _).mpr fun k ↦ ?_
    let S := W i ∩ S_set k
    have hS_Wi : S ⊆ W i := inter_subset_left
    have hS_Wk : S ⊆ W (idx k) := inter_subset_right.trans Set.sdiff_subset
    have hglim_Lk : g_lim =ᵐ[μ.restrict S] L (idx k) :=
      EventuallyEq.trans ((ae_restrict_mem ((hWo i).measurableSet.inter (hS_meas k))).mono
        fun y hy ↦ hg_on_S k y hy.2) (ae_mono (Measure.restrict_mono_set μ hS_Wk)
          (Lp.aestronglyMeasurable (L (idx k))).ae_eq_mk.symm)
    suffices hLi_Lk : (L i : E → F) =ᵐ[μ.restrict S] L (idx k) from hglim_Lk.trans hLi_Lk.symm
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff hq0]
    refine le_antisymm ?_ zero_le
    refine eLpNorm_le_of_eventually_ae_add_of_tendsto_zero hq1 (h := fun _ ↦ 0)
      (g := fun n ↦ ((L i : E → F) - (v i n : E → F)) +
        ((v (idx k) n : E → F) - (L (idx k) : E → F)))
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ by simp) ?_
    · filter_upwards [ae_mono (Measure.restrict_mono_set μ hS_Wi) (hmem n i).coeFn_toLp,
        ae_mono (Measure.restrict_mono_set μ hS_Wk) (hmem n (idx k)).coeFn_toLp] with y hyi hyk
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      rw [hyi, hyk]; abel
    · have ht12 : Tendsto (fun n ↦ eLpNorm (v i n - L i : Lp F q (μ.restrict (W i))) q
            (μ.restrict (W i)) +
          eLpNorm (v (idx k) n - L (idx k) : Lp F q (μ.restrict (W (idx k)))) q
            (μ.restrict (W (idx k)))) atTop (𝓝 0) := by
        simpa using (tendsto_eLpNorm_sub_of_tendsto_lp (hL i)).add
          (tendsto_eLpNorm_sub_of_tendsto_lp (hL (idx k)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht12
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
      refine (eLpNorm_add_le hq1).trans (add_le_add ?_ ?_)
      · have hsub1 : (L i : E → F) - (v i n : E → F) =ᵐ[μ.restrict S]
            -((v i n - L i : Lp F q (μ.restrict (W i))) : E → F) := by
          filter_upwards [ae_mono (Measure.restrict_mono_set μ hS_Wi)
            (Lp.coeFn_sub (v i n) (L i))] with y hy1
          rw [Pi.sub_apply, Pi.neg_apply, hy1, Pi.sub_apply, neg_sub]
        rw [eLpNorm_congr_ae hsub1, eLpNorm_neg]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hS_Wi)
      · have hsub2 : (v (idx k) n : E → F) - (L (idx k) : E → F) =ᵐ[μ.restrict S]
            (v (idx k) n - L (idx k) : Lp F q (μ.restrict (W (idx k)))) :=
          EventuallyEq.symm (ae_mono (Measure.restrict_mono_set μ hS_Wk)
            (Lp.coeFn_sub (v (idx k) n) (L (idx k))))
        rw [eLpNorm_congr_ae hsub2]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hS_Wk)

end GluingHelpers

section BanachSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Submodule of `AEEqFun` on $D_{\mathrm{act}}(D, D_1)$ with finite $L^q(D, \mu)$ norm and
finite ambient-pair Besov seminorm. -/
noncomputable def ambientPairBesovSubmodule [BorelSpace E] (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E)
    (μ : Measure E) [μ.IsAddRightInvariant] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ q)] :
    Submodule ℝ (E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F) where
  carrier := {u | eLpNorm u q (μ.restrict D) < ⊤ ∧
    ambientPairBesovESeminorm α q D D₁ μ u < ⊤}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · rw [eLpNorm_congr_of_ae_active q AEEqFun.coeFn_zero]; simp
    · rw [ambientPairBesovESeminorm_congr_of_ae_active α q AEEqFun.coeFn_zero,
        ambientPairBesovESeminorm_zero]
      exact ENNReal.zero_lt_top
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · rw [eLpNorm_congr_of_ae_active q (AEEqFun.coeFn_add u v)]
      exact (eLpNorm_add_le (Fact.out : 1 ≤ q)).trans_lt (ENNReal.add_lt_top.mpr ⟨hu.1, hv.1⟩)
    · rw [ambientPairBesovESeminorm_congr_of_ae_active α q (AEEqFun.coeFn_add u v)]
      exact (ambientPairBesovESeminorm_add_le α (Fact.out : 1 ≤ q) D D₁ μ u v).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)
  smul_mem' c u hu := by
    refine ⟨?_, ?_⟩
    · rw [eLpNorm_congr_of_ae_active q (AEEqFun.coeFn_smul c u), eLpNorm_const_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top hu.1
    · rw [ambientPairBesovESeminorm_congr_of_ae_active α q (AEEqFun.coeFn_smul c u),
        ambientPairBesovESeminorm_const_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top hu.2

/-- The ambient-pair Besov space $B^{\alpha,\infty}_q(D; D_1, \mu; F)$ of a.e. equivalence classes
on $D_{\mathrm{act}}(D, D_1)$ with finite $L^q(D, \mu)$ norm and finite difference-quotient
seminorm $|u|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$, equipped with
$\|u\|_{B^{\alpha,\infty}_q(D; D_1, \mu)} =
\|u\|_{L^q(D, \mu)} + |u|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$. -/
structure AmbientPairBesovLp (α : ℝ) (q : ℝ≥0∞) (D D₁ : Set E) (hD : IsOpen D) (μ : Measure E)
    [μ.IsAddRightInvariant] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fact (1 ≤ q)] where
  /-- Underlying a.e. equivalence class on `ambientPairActiveSet` $D$ $D_1$. -/
  toAEEqFun : E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F
  /-- Finiteness of $\|u\|_{L^q(D, \mu)}$. -/
  eLpNorm_lt_top : eLpNorm toAEEqFun q (μ.restrict D) < ⊤
  /-- Finiteness of $|u|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$. -/
  seminorm_lt_top : ambientPairBesovESeminorm α q D D₁ μ toAEEqFun < ⊤

namespace AmbientPairBesovLp

variable {F : Type*} [NormedAddCommGroup F]

section Basic

variable {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E} {hD : IsOpen D} {μ : Measure E}
  [μ.IsAddRightInvariant] [NormedSpace ℝ F] [Fact (1 ≤ q)]

@[ext]
theorem ext {u v : AmbientPairBesovLp α q D D₁ hD μ F} (h : u.toAEEqFun = v.toAEEqFun) :
    u = v := by
  cases u; cases v; congr

/-- Every element of `AmbientPairBesovLp` satisfies `MemAmbientPairBesov`. -/
theorem memAmbientPairBesov (u : AmbientPairBesovLp α q D D₁ hD μ F) :
    MemAmbientPairBesov α q D D₁ μ u.toAEEqFun :=
  ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 u.eLpNorm_lt_top, u.seminorm_lt_top⟩

/-- Real-valued Besov norm $\|u\|_{L^q(D, \mu)} + |u|_{B^{\alpha,\infty}_q(D; D_1, \mu)}$ on
`AmbientPairBesovLp`. -/
noncomputable instance instNorm : Norm (AmbientPairBesovLp α q D D₁ hD μ F) where
  norm u := ambientPairBesovNorm α q D D₁ μ u.toAEEqFun

/-- Explicit formula for the norm on `AmbientPairBesovLp`. -/
theorem norm_def (u : AmbientPairBesovLp α q D D₁ hD μ F) :
    ‖u‖ = (eLpNorm u.toAEEqFun q (μ.restrict D)).toReal +
      ambientPairBesovSeminorm α q D D₁ μ u.toAEEqFun :=
  ambientPairBesovNorm_eq_add u.memAmbientPairBesov

end Basic

section Algebraic

variable [BorelSpace E] {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E} {hD : IsOpen D} {μ : Measure E}
  [μ.IsAddRightInvariant] [NormedSpace ℝ F] [Fact (1 ≤ q)]

/-- Underlying finite-seminorm submodule element. -/
noncomputable def toSubmodule (u : AmbientPairBesovLp α q D D₁ hD μ F) :
    ↥(ambientPairBesovSubmodule α q D D₁ μ F) :=
  ⟨u.toAEEqFun, u.eLpNorm_lt_top, u.seminorm_lt_top⟩

/-- Additive commutative group structure on `AmbientPairBesovLp`. -/
noncomputable instance instAddCommGroup :
    AddCommGroup (AmbientPairBesovLp α q D D₁ hD μ F) where
  zero := ⟨0, (0 : ↥(ambientPairBesovSubmodule α q D D₁ μ F)).property.1,
    (0 : ↥(ambientPairBesovSubmodule α q D D₁ μ F)).property.2⟩
  add u v := ⟨u.toAEEqFun + v.toAEEqFun, (u.toSubmodule + v.toSubmodule).property.1,
    (u.toSubmodule + v.toSubmodule).property.2⟩
  neg u := ⟨-u.toAEEqFun, (-u.toSubmodule).property.1, (-u.toSubmodule).property.2⟩
  sub u v := ⟨u.toAEEqFun - v.toAEEqFun, (u.toSubmodule - v.toSubmodule).property.1,
    (u.toSubmodule - v.toSubmodule).property.2⟩
  nsmul n u := ⟨n • u.toAEEqFun, (n • u.toSubmodule).property.1, (n • u.toSubmodule).property.2⟩
  zsmul n u := ⟨n • u.toAEEqFun, (n • u.toSubmodule).property.1, (n • u.toSubmodule).property.2⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

/-- Real vector space structure on `AmbientPairBesovLp`. -/
noncomputable instance instModule : Module ℝ (AmbientPairBesovLp α q D D₁ hD μ F) where
  smul c u := ⟨c • u.toAEEqFun, (c • u.toSubmodule).property.1, (c • u.toSubmodule).property.2⟩
  one_smul _ := ext (one_smul ℝ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℝ _)

@[simp, grind =]
theorem toAEEqFun_zero : (0 : AmbientPairBesovLp α q D D₁ hD μ F).toAEEqFun = 0 := rfl

@[simp, grind =]
theorem toAEEqFun_add (u v : AmbientPairBesovLp α q D D₁ hD μ F) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := rfl

@[simp, grind =]
theorem toAEEqFun_neg (u : AmbientPairBesovLp α q D D₁ hD μ F) :
    (-u).toAEEqFun = -u.toAEEqFun := rfl

@[simp, grind =]
theorem toAEEqFun_sub (u v : AmbientPairBesovLp α q D D₁ hD μ F) :
    (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun := rfl

@[simp, grind =]
theorem toAEEqFun_smul (c : ℝ) (u : AmbientPairBesovLp α q D D₁ hD μ F) :
    (c • u).toAEEqFun = c • u.toAEEqFun := rfl

/-- Quantitative $L^q$ bound on admissible shifted preimages $(y \mapsto y - \xi)^{-1}(D)$ in
terms of the `AmbientPairBesovLp` norm. -/
theorem toReal_eLpNorm_shift_preimage_le (w : AmbientPairBesovLp α q D D₁ hD μ F)
    {ξ : E} (hξ : ξ = 0 ∨ ξ ∈ ambientPairStepSet D D₁) :
    (eLpNorm w.toAEEqFun q (μ.restrict ((fun y ↦ y - ξ) ⁻¹' D))).toReal ≤
      (1 + ‖ξ‖ ^ α) * ‖w‖ := by
  have hle := eLpNorm_shift_preimage_le (μ := μ) α (Fact.out : 1 ≤ q) w.toAEEqFun hξ
  have hfin2 : ENNReal.ofReal (‖ξ‖ ^ α) * ambientPairBesovESeminorm α q D D₁ μ w.toAEEqFun ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w.seminorm_lt_top).ne
  have htr := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨w.eLpNorm_lt_top.ne, hfin2⟩)
    hle).trans ENNReal.toReal_add_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) α),
    ← ambientPairBesovSeminorm_def] at htr
  have h1_le : (eLpNorm w.toAEEqFun q (μ.restrict D)).toReal ≤ ‖w‖ := by
    rw [norm_def]; linarith [ambientPairBesovSeminorm_nonneg α q D D₁ μ w.toAEEqFun]
  have h2_le : ambientPairBesovSeminorm α q D D₁ μ w.toAEEqFun ≤ ‖w‖ := by
    rw [norm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm w.toAEEqFun q (μ.restrict D))]
  calc (eLpNorm w.toAEEqFun q (μ.restrict ((fun y ↦ y - ξ) ⁻¹' D))).toReal
      ≤ (eLpNorm w.toAEEqFun q (μ.restrict D)).toReal +
          ‖ξ‖ ^ α * ambientPairBesovSeminorm α q D D₁ μ w.toAEEqFun := htr
    _ ≤ ‖w‖ + ‖ξ‖ ^ α * ‖w‖ :=
        add_le_add h1_le (mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg (norm_nonneg _) α))
    _ = (1 + ‖ξ‖ ^ α) * ‖w‖ := by ring

end Algebraic

section NormedComplete

variable [BorelSpace E] [SecondCountableTopology E] {α : ℝ} {q : ℝ≥0∞} {D D₁ : Set E}
  {hD : IsOpen D} {μ : Measure E} [μ.IsAddRightInvariant] [NormedSpace ℝ F] [Fact (1 ≤ q)]

/-- `NormedSpace.Core` witnessing the norm axioms on `AmbientPairBesovLp`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (AmbientPairBesovLp α q D D₁ hD μ F) where
  norm_nonneg u := by
    rw [norm_def]
    exact add_nonneg ENNReal.toReal_nonneg (ambientPairBesovSeminorm_nonneg _ _ _ _ _ _)
  norm_smul c u := by
    rw [norm_def, norm_def, ambientPairBesovSeminorm_def, ambientPairBesovSeminorm_def,
      toAEEqFun_smul, eLpNorm_congr_of_ae_active q (AEEqFun.coeFn_smul c u.toAEEqFun),
      eLpNorm_const_smul,
      ambientPairBesovESeminorm_congr_of_ae_active α q (AEEqFun.coeFn_smul c u.toAEEqFun),
      ambientPairBesovESeminorm_const_smul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, mul_add]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, toAEEqFun_add]
    have h1 : eLpNorm (u.toAEEqFun + v.toAEEqFun :
        E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F) q (μ.restrict D) ≤
        eLpNorm u.toAEEqFun q (μ.restrict D) + eLpNorm v.toAEEqFun q (μ.restrict D) := by
      rw [eLpNorm_congr_of_ae_active q (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
      exact eLpNorm_add_le (Fact.out : 1 ≤ q)
    have h2 : ambientPairBesovESeminorm α q D D₁ μ (u.toAEEqFun + v.toAEEqFun :
        E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F) ≤
        ambientPairBesovESeminorm α q D D₁ μ u.toAEEqFun +
          ambientPairBesovESeminorm α q D D₁ μ v.toAEEqFun := by
      rw [ambientPairBesovESeminorm_congr_of_ae_active α q
        (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
      exact ambientPairBesovESeminorm_add_le α (Fact.out : 1 ≤ q) D D₁ μ u.toAEEqFun v.toAEEqFun
    have htr1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨u.eLpNorm_lt_top.ne, v.eLpNorm_lt_top.ne⟩) h1).trans ENNReal.toReal_add_le
    have htr2 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨u.seminorm_lt_top.ne, v.seminorm_lt_top.ne⟩) h2).trans ENNReal.toReal_add_le
    simp only [ambientPairBesovSeminorm_def]; linarith
  norm_eq_zero_iff u := by
    rw [norm_def, ambientPairBesovSeminorm_def]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
      let f₀ : E → F := u.toAEEqFun
      have he1 : (eLpNorm f₀ q (μ.restrict D)).toReal = 0 :=
        le_antisymm (by linarith [ENNReal.toReal_nonneg (a :=
          ambientPairBesovESeminorm α q D D₁ μ f₀)]) ENNReal.toReal_nonneg
      have he2 : (ambientPairBesovESeminorm α q D D₁ μ f₀).toReal = 0 :=
        le_antisymm (by linarith [ENNReal.toReal_nonneg (a :=
          eLpNorm f₀ q (μ.restrict D))]) ENNReal.toReal_nonneg
      have hlp0 : eLpNorm f₀ q (μ.restrict D) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp he1 |>.resolve_right u.eLpNorm_lt_top.ne
      have hsem0 : ambientPairBesovESeminorm α q D D₁ μ f₀ = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp he2 |>.resolve_right u.seminorm_lt_top.ne
      have haeD : f₀ =ᵐ[μ.restrict D] 0 := (eLpNorm_eq_zero_iff hq0).mp hlp0
      let ι := Unit ⊕ ↥(ambientPairStepSet D D₁)
      let W : ι → Set E := Sum.elim (fun _ ↦ D) (fun ξ ↦ (fun y ↦ y - ξ.val) ⁻¹' D)
      have hWo : ∀ i, IsOpen (W i) := fun i ↦ Sum.casesOn i (fun _ ↦ hD) fun ξ ↦
        hD.preimage (continuous_id.sub continuous_const)
      have hW_union : (⋃ i, W i) = ambientPairActiveSet D D₁ := by
        ext y; simp [W, ι, ambientPairActiveSet_def]
      have haeW : ∀ i, f₀ =ᵐ[μ.restrict (W i)] 0 := by
        rintro (_ | ⟨ξ, hξ⟩)
        · exact haeD
        · have hdq0 : ambientBesovDiffQuotient α q D μ f₀ ξ = 0 :=
            nonpos_iff_eq_zero.mp ((le_sSup (mem_image_of_mem _ hξ)).trans hsem0.le)
          have hcoef_ne : ENNReal.ofReal (‖ξ‖ ^ (-α)) ≠ 0 :=
            ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ.1) (-α))
          rw [ambientBesovDiffQuotient_apply, mul_eq_zero] at hdq0
          have hfd_ae : fwdDiff ξ f₀ =ᵐ[μ.restrict D] 0 :=
            (eLpNorm_eq_zero_iff hq0).mp (hdq0.resolve_left hcoef_ne)
          have hsh_ae : (fun x ↦ f₀ (x + ξ)) =ᵐ[μ.restrict D] 0 := by
            filter_upwards [hfd_ae, haeD] with x hx1 hx0
            simp only [fwdDiff_apply, Pi.zero_apply, sub_eq_zero] at hx1 hx0
            exact hx1.trans hx0
          have hmp := (measurePreserving_add_right μ (-ξ)).restrict_preimage_emb
            (MeasurableEquiv.addRight (-ξ)).measurableEmbedding D
          have hpre : (fun y ↦ f₀ ((y + -ξ) + ξ)) =ᵐ[μ.restrict ((fun y ↦ y + -ξ) ⁻¹' D)] 0 :=
            hmp.quasiMeasurePreserving.ae_eq_comp hsh_ae
          simpa [sub_eq_add_neg, W] using hpre
      obtain ⟨T, hTc, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
      rw [hW_union] at hTcov
      have hae_act : f₀ =ᵐ[μ.restrict (ambientPairActiveSet D D₁)] 0 := by
        rw [← hTcov]
        exact (ae_restrict_biUnion_iff W hTc _).mpr fun i _ ↦ haeW i
      exact ext (AEEqFun.ext_iff.mpr (hae_act.trans AEEqFun.coeFn_zero.symm))
    · rintro rfl
      rw [toAEEqFun_zero, eLpNorm_congr_of_ae_active q AEEqFun.coeFn_zero,
        ambientPairBesovESeminorm_congr_of_ae_active α q AEEqFun.coeFn_zero,
        ambientPairBesovESeminorm_zero]
      simp

/-- Normed additive commutative group structure on $B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (AmbientPairBesovLp α q D D₁ hD μ F) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Normed real vector space structure on $B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
noncomputable instance instNormedSpace :
    NormedSpace ℝ (AmbientPairBesovLp α q D D₁ hD μ F) :=
  NormedSpace.ofCore normedSpaceCore

/-- Banach completeness of $B^{\alpha,\infty}_q(D; D_1, \mu; F)$ when $F$ is complete and
$1 \le q \le \infty$. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (AmbientPairBesovLp α q D D₁ hD μ F) := by
  have hq1 : 1 ≤ q := Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let ι := Unit ⊕ ↥(ambientPairStepSet D D₁)
  let sh : ι → E := Sum.elim (fun _ ↦ 0) Subtype.val
  let W : ι → Set E := fun i ↦ (fun y ↦ y - sh i) ⁻¹' D
  have hsh_adm : ∀ i, sh i = 0 ∨ sh i ∈ ambientPairStepSet D D₁ := by
    rintro (_ | ⟨ξ, hξ⟩)
    · exact Or.inl rfl
    · exact Or.inr hξ
  have hW_sub : ∀ i, W i ⊆ ambientPairActiveSet D D₁ := by
    rintro (_ | ⟨ξ, hξ⟩)
    · simpa [W, sh] using subset_ambientPairActiveSet D D₁
    · intro y hy; rw [mem_ambientPairActiveSet_iff]; exact Or.inr ⟨ξ, hξ, hy⟩
  have hWo : ∀ i, IsOpen (W i) := fun _ ↦ hD.preimage (continuous_id.sub continuous_const)
  have hmemLpW : ∀ (w : AmbientPairBesovLp α q D D₁ hD μ F) (i : ι),
      MemLp w.toAEEqFun q (μ.restrict (W i)) := fun w i ↦
    memLp_shift_preimage_of_memAmbientPairBesov hq1 w.memAmbientPairBesov (hsh_adm i)
  let v : ∀ i : ι, ℕ → Lp F q (μ.restrict (W i)) := fun i n ↦ (hmemLpW (u n) i).toLp
  have hv_cauchy : ∀ i, CauchySeq (v i) := fun i ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hCi_pos : 0 < 1 + ‖sh i‖ ^ α := by linarith [Real.rpow_nonneg (norm_nonneg (sh i)) α]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (1 + ‖sh i‖ ^ α)) (div_pos hε hCi_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_ae : (v i m - v i n : Lp F q (μ.restrict (W i))) =ᵐ[μ.restrict (W i)]
        (u m - u n).toAEEqFun :=
      (Lp.coeFn_sub _ _).trans (((hmemLpW (u m) i).coeFn_toLp.sub
        (hmemLpW (u n) i).coeFn_toLp).trans (EventuallyEq.symm
          (ae_mono (Measure.restrict_mono_set μ (hW_sub i))
            (AEEqFun.coeFn_sub (u m).toAEEqFun (u n).toAEEqFun))))
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hsub_ae]
    have hlt_N : ‖u m - u n‖ < ε / (1 + ‖sh i‖ ^ α) := by simpa [dist_eq_norm] using hN m hm n hn
    exact (toReal_eLpNorm_shift_preimage_le (u m - u n) (hsh_adm i)).trans_lt
      ((mul_lt_mul_of_pos_left hlt_N hCi_pos).trans_eq (mul_div_cancel₀ ε hCi_pos.ne'))
  choose L hL using fun i ↦ cauchySeq_tendsto_of_complete (hv_cauchy i)
  obtain ⟨g_lim, hg_sm, hg_ae_L⟩ := exists_stronglyMeasurable_ae_eq_of_isOpen_tendsto_lp hWo
    (fun n i ↦ hmemLpW (u n) i) hL
  let u_ae : E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F :=
    AEEqFun.mk g_lim hg_sm.aestronglyMeasurable
  have htend_W : ∀ i : ι, Tendsto (fun n ↦ eLpNorm ((u n).toAEEqFun - u_ae) q
      (μ.restrict (W i))) atTop (𝓝 0) := fun i ↦
    (tendsto_eLpNorm_sub_of_tendsto_lp (hL i)).congr fun n ↦ eLpNorm_congr_ae <| by
      filter_upwards [(hmemLpW (u n) i).coeFn_toLp, Lp.coeFn_sub (v i n) (L i),
        ae_mono (Measure.restrict_mono_set μ (hW_sub i)) (AEEqFun.coeFn_sub (u n).toAEEqFun u_ae),
        EventuallyEq.trans (ae_mono (Measure.restrict_mono_set μ (hW_sub i))
          (AEEqFun.coeFn_mk g_lim hg_sm.aestronglyMeasurable)) (hg_ae_L i)]
        with y hy1 hy2 hy3 hy4
      rw [hy2, Pi.sub_apply, hy1, ← hy4, ← Pi.sub_apply, ← hy3]
  have hbound_diff : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      eLpNorm ((u m).toAEEqFun - u_ae) q (μ.restrict D) ≤ ENNReal.ofReal ε ∧
      ambientPairBesovESeminorm α q D D₁ μ ((u m).toAEEqFun - u_ae) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    have ht0 : Tendsto (fun n ↦ eLpNorm ((u n).toAEEqFun - u_ae) q (μ.restrict D))
        atTop (𝓝 0) := by simpa [W, sh] using htend_W (Sum.inl ())
    refine ⟨N, fun m hm ↦ ?_⟩
    have h_ab : ∀ n, (u m).toAEEqFun - u_ae =
        (u m - u n).toAEEqFun + ((u n).toAEEqFun - u_ae) := fun n ↦ by
      rw [toAEEqFun_sub]; abel
    refine ⟨?_, ?_⟩
    · refine eLpNorm_le_of_eventually_ae_add_of_tendsto_zero hq1
        (h := fun n ↦ (u m - u n).toAEEqFun) (g := fun n ↦ ((u n).toAEEqFun - u_ae : _))
        (Eventually.of_forall fun n ↦ ?_) (eventually_ge_atTop N |>.mono fun n hn ↦ ?_) ht0
      · rw [h_ab n]
        exact ae_mono (Measure.restrict_mono_set μ (subset_ambientPairActiveSet D D₁))
          (AEEqFun.coeFn_add _ _)
      · rw [← ENNReal.ofReal_toReal (u m - u n).eLpNorm_lt_top.ne]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmn : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
        rw [norm_def] at hmn
        linarith [ambientPairBesovSeminorm_nonneg α q D D₁ μ (u m - u n).toAEEqFun]
    · rw [ambientPairBesovESeminorm_def, sSup_le_iff]
      rintro _ ⟨ξ, hξ, rfl⟩
      have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ.1
      have hfd_le : eLpNorm (fwdDiff ξ ((u m).toAEEqFun - u_ae : _)) q (μ.restrict D) ≤
          ENNReal.ofReal (‖ξ‖ ^ α) * ENNReal.ofReal ε := by
        refine eLpNorm_le_of_eventually_ae_add_of_tendsto_zero hq1
          (h := fun n ↦ fwdDiff ξ (u m - u n).toAEEqFun)
          (g := fun n ↦ fwdDiff ξ ((u n).toAEEqFun - u_ae : _))
          (Eventually.of_forall fun n ↦ ?_) (eventually_ge_atTop N |>.mono fun n hn ↦ ?_) ?_
        · have hae_add : ((u m).toAEEqFun - u_ae : _) =ᵐ[
              μ.restrict (ambientPairActiveSet D D₁)]
              (u m - u n).toAEEqFun + ((u n).toAEEqFun - u_ae : _) := by
            rw [h_ab n]; exact AEEqFun.coeFn_add _ _
          exact (fwdDiff_ae_eq_of_ae_active hae_add hξ).trans
            (Eventually.of_forall fun x ↦ by simp [add_sub_add_comm])
        · calc eLpNorm (fwdDiff ξ (u m - u n).toAEEqFun) q (μ.restrict D)
              ≤ ENNReal.ofReal (‖ξ‖ ^ α) *
                  ambientPairBesovESeminorm α q D D₁ μ (u m - u n).toAEEqFun :=
                eLpNorm_fwdDiff_le_ambientPairBesovESeminorm _ hξ
            _ ≤ ENNReal.ofReal (‖ξ‖ ^ α) * ENNReal.ofReal ε := by
                gcongr
                rw [← ENNReal.ofReal_toReal (u m - u n).seminorm_lt_top.ne]
                refine ENNReal.ofReal_le_ofReal ?_
                have hmn : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
                rw [norm_def, ambientPairBesovSeminorm_def] at hmn
                linarith [ENNReal.toReal_nonneg (a := eLpNorm (u m - u n).toAEEqFun q
                  (μ.restrict D))]
        · have htξ0 : Tendsto (fun n ↦ eLpNorm ((u n).toAEEqFun - u_ae) q
                (μ.restrict (W (Sum.inr ⟨ξ, hξ⟩))) +
              eLpNorm ((u n).toAEEqFun - u_ae) q (μ.restrict D)) atTop (𝓝 0) := by
            simpa using (htend_W (Sum.inr ⟨ξ, hξ⟩)).add ht0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htξ0
            (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
          have hpre_eq : (fun x ↦ x + ξ) ⁻¹' W (Sum.inr ⟨ξ, hξ⟩) = D := by ext x; simp [W, sh]
          have hmp : MeasurePreserving (fun x ↦ x + ξ) (μ.restrict D)
              (μ.restrict (W (Sum.inr ⟨ξ, hξ⟩))) := by
            have h := (measurePreserving_add_right μ ξ).restrict_preimage_emb
              (MeasurableEquiv.addRight ξ).measurableEmbedding (W (Sum.inr ⟨ξ, hξ⟩))
            rwa [hpre_eq] at h
          rw [← eLpNorm_comp_measurePreserving ((AEEqFun.aestronglyMeasurable _).mono_measure
            (Measure.restrict_mono_set μ (hW_sub (Sum.inr ⟨ξ, hξ⟩)))) hmp, Function.comp_def]
          exact eLpNorm_sub_le hq1
      calc ambientBesovDiffQuotient α q D μ ((u m).toAEEqFun - u_ae : _) ξ
          ≤ ENNReal.ofReal (‖ξ‖ ^ (-α)) * (ENNReal.ofReal (‖ξ‖ ^ α) * ENNReal.ofReal ε) :=
            mul_le_mul_of_nonneg_left hfd_le zero_le
        _ = ENNReal.ofReal ε := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le (-α)),
              ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  obtain ⟨N₁, hN₁⟩ := hbound_diff 1 zero_lt_one
  have hdiff_mem : ((u N₁).toAEEqFun - u_ae) ∈ ambientPairBesovSubmodule α q D D₁ μ F :=
    ⟨(hN₁ N₁ le_rfl).1.trans_lt ENNReal.ofReal_lt_top,
      (hN₁ N₁ le_rfl).2.trans_lt ENNReal.ofReal_lt_top⟩
  have hu_ae_mem : u_ae ∈ ambientPairBesovSubmodule α q D D₁ μ F := by
    have heq : u_ae = (u N₁).toAEEqFun - ((u N₁).toAEEqFun - u_ae) := by abel
    rw [heq]
    exact (ambientPairBesovSubmodule α q D D₁ μ F).sub_mem (u N₁).toSubmodule.property hdiff_mem
  let u_lim : AmbientPairBesovLp α q D D₁ hD μ F := ⟨u_ae, hu_ae_mem.1, hu_ae_mem.2⟩
  refine ⟨u_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound_diff (ε / 3) (by linarith)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, norm_def, ambientPairBesovSeminorm_def, toAEEqFun_sub]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN m hm).1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN m hm).2
  rw [ENNReal.toReal_ofReal (by linarith)] at h1 h2
  linarith

end NormedComplete

section NontrivialWitness

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {α : ℝ} {q : ℝ≥0∞}
  {D D₁ : Set E} {hD : IsOpen D} {μ : Measure E} [μ.IsAddHaarMeasure] [NormedSpace ℝ F]
  [Fact (1 ≤ q)]

/-- Non-vacuity witness: on a nonempty bounded open domain $D \subset E$ ($1 \le q$) with a
nontrivial target $F$, any nonzero constant function defines a nonzero element of
$B^{\alpha,\infty}_q(D; D_1, \mu; F)$. -/
theorem exists_ne_zero_of_nonempty_isBounded [Nontrivial F] (hDne : D.Nonempty)
    (hbdd : Bornology.IsBounded D) :
    ∃ u : AmbientPairBesovLp α q D D₁ hD μ F, u ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  have hvol_lt : μ D < ⊤ :=
    (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top
  have hvol_pos : 0 < μ D := hD.measure_pos μ hDne
  let fc : E →ₘ[μ.restrict (ambientPairActiveSet D D₁)] F :=
    AEEqFun.mk (fun _ ↦ c) aestronglyMeasurable_const
  have hfc_ae : (fc : E → F) =ᵐ[μ.restrict (ambientPairActiveSet D D₁)] fun _ ↦ c :=
    AEEqFun.coeFn_mk _ _
  have hlp_lt : eLpNorm fc q (μ.restrict D) < ⊤ := by
    rw [eLpNorm_congr_of_ae_active q hfc_ae]
    have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hvol_lt⟩
    exact (memLp_const c).eLpNorm_lt_top
  have hsem0 : ambientPairBesovESeminorm α q D D₁ μ fc = 0 := by
    rw [ambientPairBesovESeminorm_congr_of_ae_active α q hfc_ae, ambientPairBesovESeminorm_const]
  refine ⟨⟨fc, hlp_lt, hsem0.trans_lt ENNReal.zero_lt_top⟩, fun h0 ↦ ?_⟩
  have hfc_eq0 : fc = 0 := congrArg toAEEqFun h0
  have hae0 : (fun _ : E ↦ c) =ᵐ[μ.restrict D] 0 :=
    ae_mono (Measure.restrict_mono_set μ (subset_ambientPairActiveSet D D₁))
      (hfc_ae.symm.trans (hfc_eq0 ▸ AEEqFun.coeFn_zero))
  have hvol0 : μ D = 0 := by
    have h := ae_iff.mp hae0
    have hset : {a : E | ¬ c = 0} = univ := by ext; simp [hc]
    simpa [Pi.zero_apply, hset, Measure.restrict_apply hD.measurableSet] using h
  exact hvol_pos.ne' hvol0

/-- `Nontrivial` instance on `AmbientPairBesovLp` for nonempty bounded open domains $D$ and
nontrivial target $F$. -/
instance instNontrivial [Nontrivial F] [Fact D.Nonempty] [Fact (Bornology.IsBounded D)] :
    Nontrivial (AmbientPairBesovLp α q D D₁ hD μ F) := by
  obtain ⟨u, hu⟩ := exists_ne_zero_of_nonempty_isBounded (α := α) (q := q) (D₁ := D₁) (hD := hD)
    (μ := μ) (F := F) Fact.out Fact.out
  exact ⟨⟨u, 0, hu⟩⟩

end NontrivialWitness

end AmbientPairBesovLp

end BanachSpace

section Witnesses

/-- Positive witness: every constant function on a bounded domain $D \subset E$ belongs to
$B^{\alpha,\infty}_q(D; D_1, \mu; F)$ with vanishing Besov seminorm. -/
theorem memAmbientPairBesov_const_of_isBounded {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [NormedAddCommGroup F] {α : ℝ} {q : ℝ≥0∞} {D : Set E}
    (hbdd : Bornology.IsBounded D) (D₁ : Set E) (c : F) :
    MemAmbientPairBesov α q D D₁ μ (fun _ : E ↦ c) := by
  have hvol : μ D < ⊤ :=
    (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hvol⟩
  exact ⟨memLp_const c, by rw [ambientPairBesovESeminorm_const]; exact ENNReal.zero_lt_top⟩

/-- Negative witness on $\mathbb{R}$: the step indicator $\mathbf{1}_{[0, 1]}$ does not belong to
$B^{\alpha,\infty}_1((-2, 2); (-4, 4), \mathrm{volume}; \mathbb{R})$ for any $\alpha > 1$. -/
theorem not_memAmbientPairBesov_indicator_Icc_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ MemAmbientPairBesov α 1 (Ioo (-2 : ℝ) 2) (Ioo (-4 : ℝ) 4) volume
      ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) := by
  intro hg
  have hfin : ambientPairBesovESeminorm α 1 (Ioo (-2 : ℝ) 2) (Ioo (-4 : ℝ) 4) volume
      ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) < ⊤ := hg.2
  set M := (ambientPairBesovESeminorm α 1 (Ioo (-2 : ℝ) 2) (Ioo (-4 : ℝ) 4) volume
    ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ))).toReal
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_const.indicator measurableSet_Icc
  have hbound : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → ξ ^ (1 - α) ≤ M := fun ξ hξ0 hξ1 ↦ by
    have hstep : ξ ∈ ambientPairStepSet (Ioo (-2 : ℝ) 2) (Ioo (-4 : ℝ) 4) :=
      ⟨hξ0.ne', fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hfd_sm : StronglyMeasurable (fwdDiff ξ g) :=
      (hg_sm.comp_measurable (measurable_id.add_const ξ)).sub hg_sm
    have hsub : Ico (-ξ) 0 ⊆ Ioo (-2 : ℝ) 2 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlow : ENNReal.ofReal ξ ≤ eLpNorm (fwdDiff ξ g) 1 (volume.restrict (Ioo (-2 : ℝ) 2)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hfd_sm.aestronglyMeasurable]
      calc ENNReal.ofReal ξ
          = volume (Ico (-ξ) 0) := by rw [Real.volume_Ico, sub_neg_eq_add, zero_add]
        _ = ∫⁻ _x in Ico (-ξ) 0, (1 : ℝ≥0∞) := by simp
        _ ≤ ∫⁻ x in Ico (-ξ) 0, ‖fwdDiff ξ g x‖ₑ := by
            refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
            have h1 : x + ξ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have h2 : x ∉ Icc (0 : ℝ) 1 := fun hmem ↦ by linarith [hmem.1, hx.2]
            simp [fwdDiff_apply, g, indicator_of_mem h1, indicator_of_notMem h2]
        _ ≤ ∫⁻ x in Ioo (-2 : ℝ) 2, ‖fwdDiff ξ g x‖ₑ := lintegral_mono_set hsub
    have hdq_le : ambientBesovDiffQuotient α 1 (Ioo (-2 : ℝ) 2) volume g ξ ≤
        ambientPairBesovESeminorm α 1 (Ioo (-2 : ℝ) 2) (Ioo (-4 : ℝ) 4) volume g :=
      le_sSup (mem_image_of_mem _ hstep)
    have hlow_dq : ENNReal.ofReal (ξ ^ (1 - α)) ≤
        ambientBesovDiffQuotient α 1 (Ioo (-2 : ℝ) 2) volume g ξ := by
      rw [ambientBesovDiffQuotient_apply, Real.norm_of_nonneg hξ0.le]
      calc ENNReal.ofReal (ξ ^ (1 - α))
          = ENNReal.ofReal (ξ ^ (-α)) * ENNReal.ofReal ξ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ0.le (-α))]
            congr 1
            rw [sub_eq_add_neg, add_comm, Real.rpow_add hξ0, Real.rpow_one]
        _ ≤ ENNReal.ofReal (ξ ^ (-α)) *
              eLpNorm (fwdDiff ξ g) 1 (volume.restrict (Ioo (-2 : ℝ) 2)) :=
            mul_le_mul_of_nonneg_left hlow zero_le
    have htr := ENNReal.toReal_mono hfin.ne (hlow_dq.trans hdq_le)
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hξ0.le _)] at htr
  have hexp_pos : 0 < α - 1 := by linarith
  let C : ℝ := max (M + 1) 2
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let ξ : ℝ := C ^ (-(α - 1)⁻¹)
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos hC_pos _
  have hξ_lt1 : ξ < 1 := by
    have : C ^ (-(α - 1)⁻¹) < C ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hC_gt1 (neg_lt_zero.mpr (inv_pos.mpr hexp_pos))
    simpa [ξ] using this
  have hval : ξ ^ (1 - α) = C := by
    dsimp only [ξ]
    rw [← Real.rpow_mul hC_pos.le]
    have hmul : -(α - 1)⁻¹ * (1 - α) = 1 := by
      have hne : α - 1 ≠ 0 := hexp_pos.ne'
      have h1 : 1 - α = -(α - 1) := by ring
      rw [h1, neg_mul_neg, inv_mul_cancel₀ hne]
    rw [hmul, Real.rpow_one]
  have hle := hbound ξ hξ_pos hξ_lt1
  rw [hval] at hle
  linarith [le_max_left (M + 1) (2 : ℝ)]

end Witnesses

end MeasureTheory
