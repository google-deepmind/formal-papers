module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.GradientFlow.Slope

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Metric Slopes, Variational Principles, and Graphical Density

Purely metric variational calculus for extended-real functionals on pseudometric and complete
metric spaces:

1. **Effective domains and Lipschitz constants**: `effDom`, set Lipschitz constants `setLip`, and
   pointwise Lipschitz constants `pointLip`, together with radial composition estimates
   `pointLip_comp_dist_le_of_hasDerivWithinAt` and `pointLip_comp_dist_le`.
2. **Extended-real local metric slope and variational principles**: `localSlope` (agreeing with
   `TauCeti.descendingSlope` on the effective domain) and `effDomSlope`, local-minimum slope
   control `localSlope_le_pointLip_of_isLocalMin`, sublevel restriction invariance
   `localSlope_restrict_sublevel_eq` and `localSlope_restrict_inter_sublevel_eq`, and the
   extended-real Ekeland and Lipschitz variational principles `exists_ekeland_ereal` and
   `exists_near_min_localSlope_le_pointLip_add`.
3. **Graphical density of the slope domain**: `exists_near_mem_effDomSlope_of_mem_effDom` and
   infimum coincidence `iInf_sub_effDom_eq_iInf_sub_effDomSlope` for differences $f - g$.

## Main declarations

- `VariationalAnalysis.effDom`, `VariationalAnalysis.setLip`, `VariationalAnalysis.pointLip`,
  `VariationalAnalysis.pointLip_comp_dist_le_of_hasDerivWithinAt`,
  `VariationalAnalysis.pointLip_comp_dist_le`.
- `VariationalAnalysis.localSlope`, `VariationalAnalysis.effDomSlope`,
  `VariationalAnalysis.localSlope_le_pointLip_of_isLocalMin`,
  `VariationalAnalysis.localSlope_coe_le_pointLip_of_isLocalMin`,
  `VariationalAnalysis.localSlope_restrict_sublevel_eq`,
  `VariationalAnalysis.localSlope_restrict_inter_sublevel_eq`,
  `VariationalAnalysis.exists_ekeland_ereal`,
  `VariationalAnalysis.exists_near_min_localSlope_le_pointLip_add`.
- `VariationalAnalysis.exists_near_mem_effDomSlope_of_mem_effDom`,
  `VariationalAnalysis.iInf_sub_effDom_eq_iInf_sub_effDomSlope`.

## References

* M. Ivanov, M. Konstantinov, N. Zlateva, *Subdifferential determination of a primal lower
  regular function on a Banach space*, arXiv:2502.13466 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace VariationalAnalysis

/-! ### Effective Domains and Lipschitz Constants -/

section EffectiveDomain

/-- Effective domain $\mathrm{dom}(f) := \{x \in X : f(x) \neq +\infty\}$ of an extended-real
functional $f : X \to \overline{\mathbb{R}}$. -/
def effDom {X : Type*} (f : X → EReal) : Set X := {x | f x ≠ ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {X : Type*} (f : X → EReal) : effDom f = {x | f x ≠ ⊤} := rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {X : Type*} {f : X → EReal} {x : X} : x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

end EffectiveDomain

section LipschitzConstants

/-- Set Lipschitz constant $\mathrm{Lip}\, g(U) := \sup_{x, y \in U} d(g(y), g(x)) / d(y, x)$
in $[0, +\infty]$. -/
noncomputable def setLip {X : Type*} [PseudoEMetricSpace X] (g : X → ℝ) (U : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, edist (g y) (g x) / edist y x

/-- Definitional unfolding of `setLip`. -/
theorem setLip_def {X : Type*} [PseudoEMetricSpace X] (g : X → ℝ) (U : Set X) :
    setLip g U = ⨆ x ∈ U, ⨆ y ∈ U, edist (g y) (g x) / edist y x := rfl

private lemma le_setLip {X : Type*} [PseudoEMetricSpace X] {g : X → ℝ} {U : Set X} {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) : edist (g y) (g x) / edist y x ≤ setLip g U :=
  le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))

/-- Monotonicity of `setLip` with respect to subset inclusion. -/
theorem setLip_mono {X : Type*} [PseudoEMetricSpace X] (g : X → ℝ) {U V : Set X} (hUV : U ⊆ V) :
    setLip g U ≤ setLip g V :=
  iSup₂_le fun _ hx ↦ iSup₂_le fun _ hy ↦ le_setLip (hUV hx) (hUV hy)

/-- Off-diagonal supremum representation of `setLip`. -/
theorem setLip_eq_iSup_ne {X : Type*} [PseudoEMetricSpace X] (g : X → ℝ) (U : Set X) :
    setLip g U = ⨆ x ∈ U, ⨆ y ∈ U \ {x}, edist (g y) (g x) / edist y x := by
  refine le_antisymm (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
    (iSup₂_le fun _ hx ↦ iSup₂_le fun _ hy ↦ le_setLip hx hy.1)
  by_cases hyx : y = x
  · subst hyx; simp
  · exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le ⟨hy, hyx⟩ le_rfl)))

/-- Extended-metric Lipschitz inequality on $U$ when $\mathrm{Lip}\, g(U) < +\infty$ and
$d(y, x) < +\infty$. -/
theorem edist_le_setLip_mul {X : Type*} [PseudoEMetricSpace X] {g : X → ℝ} {U : Set X}
    (hLip : setLip g U ≠ ⊤) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hxy : edist y x ≠ ⊤) :
    edist (g y) (g x) ≤ setLip g U * edist y x := by
  have hle : edist (g y) (g x) / edist y x ≤ setLip g U := le_setLip hx hy
  by_cases h0 : edist y x = 0
  · have htop : edist (g y) (g x) / 0 < ⊤ := (h0 ▸ hle).trans_lt (lt_top_iff_ne_top.2 hLip)
    have hgx : edist (g y) (g x) = 0 := by
      by_contra hne
      rw [ENNReal.div_zero hne] at htop
      exact lt_irrefl ⊤ htop
    simp [h0, hgx]
  · rw [mul_comm]
    exact (ENNReal.div_le_iff' h0 hxy).1 hle

/-- Real-metric Lipschitz inequality on $U$ when $\mathrm{Lip}\, g(U) < +\infty$. -/
theorem dist_le_toReal_setLip_mul {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} {U : Set X}
    (hLip : setLip g U ≠ ⊤) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    dist (g y) (g x) ≤ (setLip g U).toReal * dist y x := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hLip (edist_ne_top y x))
    (edist_le_setLip_mul hLip hx hy (edist_ne_top y x))
  rwa [ENNReal.toReal_mul, ← dist_edist, ← dist_edist] at h

/-- Upper bound on `setLip g U` from a uniform pointwise distance bound on $U$. -/
theorem setLip_le_of_forall_dist_le {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} {U : Set X}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ U, ∀ y ∈ U, dist (g y) (g x) ≤ C * dist y x) :
    setLip g U ≤ ENNReal.ofReal C := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.div_le_of_le_mul ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma setLip_add_le {X : Type*} [PseudoEMetricSpace X] (g₁ g₂ : X → ℝ) (U : Set X) :
    setLip (g₁ + g₂) U ≤ setLip g₁ U + setLip g₂ U := by
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  calc edist ((g₁ + g₂) y) ((g₁ + g₂) x) / edist y x
      ≤ (edist (g₁ y) (g₁ x) + edist (g₂ y) (g₂ x)) / edist y x :=
        ENNReal.div_le_div_right (edist_add_add_le _ _ _ _) _
    _ = edist (g₁ y) (g₁ x) / edist y x + edist (g₂ y) (g₂ x) / edist y x := ENNReal.add_div
    _ ≤ setLip g₁ U + setLip g₂ U := add_le_add (le_setLip hx hy) (le_setLip hx hy)

private lemma setLip_const_mul {X : Type*} [PseudoEMetricSpace X] (c : ℝ) (g : X → ℝ)
    (U : Set X) : setLip (fun y ↦ c * g y) U = ENNReal.ofReal |c| * setLip g U := by
  simp only [setLip_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c), mul_div_assoc]

private lemma lipschitzOnWith_setLip_le {X : Type*} [PseudoEMetricSpace X] {g : X → ℝ} {K : ℝ≥0}
    {U : Set X} (hg : LipschitzOnWith K g U) : setLip g U ≤ K :=
  iSup₂_le fun _ hx ↦ iSup₂_le fun _ hy ↦ ENNReal.div_le_of_le_mul (hg hy hx)

/-- Pointwise Lipschitz constant $\mathrm{Lip}\, g(x) := \inf_{\delta > 0}
\mathrm{Lip}\, g(\overline{\mathbb{B}}(x, \delta))$ in $[0, +\infty]$. -/
noncomputable def pointLip {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ δ > (0 : ℝ), setLip g (Metric.closedBall x δ)

/-- Definitional unfolding of `pointLip`. -/
theorem pointLip_def {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) (x : X) :
    pointLip g x = ⨅ δ > (0 : ℝ), setLip g (Metric.closedBall x δ) := rfl

/-- Bounding `pointLip` by the Lipschitz constant on any closed ball around $x$. -/
theorem pointLip_le_setLip_closedBall {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) (x : X)
    {δ : ℝ} (hδ : 0 < δ) : pointLip g x ≤ setLip g (Metric.closedBall x δ) :=
  iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)

/-- Bounding `pointLip` by the Lipschitz constant on any open ball around $x$. -/
theorem pointLip_le_setLip_ball {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) (x : X)
    {δ : ℝ} (hδ : 0 < δ) : pointLip g x ≤ setLip g (Metric.ball x δ) :=
  (pointLip_le_setLip_closedBall g x (half_pos hδ)).trans
    (setLip_mono g (Metric.closedBall_subset_ball (half_lt_self hδ)))

/-- Open-ball infimum characterization of `pointLip`. -/
theorem pointLip_eq_iInf_ball {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) (x : X) :
    pointLip g x = ⨅ δ > (0 : ℝ), setLip g (Metric.ball x δ) :=
  le_antisymm (le_iInf₂ fun _ hδ ↦ pointLip_le_setLip_ball g x hδ)
    (le_iInf₂ fun δ hδ ↦ (iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)).trans
      (setLip_mono g Metric.ball_subset_closedBall))

/-- Finiteness of `pointLip` for locally Lipschitz functions. -/
theorem pointLip_ne_top_of_locallyLipschitz {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg : LocallyLipschitz g) (x : X) : pointLip g x ≠ ⊤ := by
  obtain ⟨K, t, ht, hlip⟩ := hg x
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    ((pointLip_le_setLip_ball g x hδ).trans (lipschitzOnWith_setLip_le (hlip.mono hball)))

/-- Subadditivity of `pointLip`. -/
theorem pointLip_add_le {X : Type*} [PseudoMetricSpace X] (g₁ g₂ : X → ℝ) (x : X) :
    pointLip (g₁ + g₂) x ≤ pointLip g₁ x + pointLip g₂ x := by
  rcases eq_or_ne (pointLip g₁ x) ⊤ with h1 | h1
  · simp [h1]
  rcases eq_or_ne (pointLip g₂ x) ⊤ with h2 | h2
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  obtain ⟨δ₁, h1'⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right h1 hhalf.ne')
  obtain ⟨hδ₁, hlt₁⟩ := iInf_lt_iff.1 h1'
  obtain ⟨δ₂, h2'⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right h2 hhalf.ne')
  obtain ⟨hδ₂, hlt₂⟩ := iInf_lt_iff.1 h2'
  set δ := min δ₁ δ₂
  calc pointLip (g₁ + g₂) x
      ≤ setLip (g₁ + g₂) (Metric.closedBall x δ) :=
        pointLip_le_setLip_closedBall _ x (lt_min hδ₁ hδ₂)
    _ ≤ setLip g₁ (Metric.closedBall x δ) + setLip g₂ (Metric.closedBall x δ) :=
        setLip_add_le g₁ g₂ _
    _ ≤ setLip g₁ (Metric.closedBall x δ₁) + setLip g₂ (Metric.closedBall x δ₂) :=
        add_le_add (setLip_mono g₁ (Metric.closedBall_subset_closedBall (min_le_left _ _)))
          (setLip_mono g₂ (Metric.closedBall_subset_closedBall (min_le_right _ _)))
    _ ≤ (pointLip g₁ x + (ε : ℝ≥0∞) / 2) + (pointLip g₂ x + (ε : ℝ≥0∞) / 2) :=
        add_le_add hlt₁.le hlt₂.le
    _ = pointLip g₁ x + pointLip g₂ x + ε := by rw [add_add_add_comm, ENNReal.add_halves]

/-- Positive homogeneity of `pointLip` under scalar multiplication. -/
theorem pointLip_const_mul {X : Type*} [PseudoMetricSpace X] (c : ℝ) (g : X → ℝ) (x : X) :
    pointLip (fun y ↦ c * g y) x = ENNReal.ofReal |c| * pointLip g x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : X ↦ (0 : ℝ) * g y) = fun _ ↦ 0 := by ext y; simp
    rw [h0, abs_zero, ENNReal.ofReal_zero, zero_mul]
    exact nonpos_iff_eq_zero.1 ((pointLip_le_setLip_closedBall _ x zero_lt_one).trans_eq (by
      simp [setLip_def]))
  · set a : ℝ≥0∞ := ENNReal.ofReal |c|
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne'
    have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
    refine le_antisymm ?_ ?_
    · rw [mul_comm a, ← ENNReal.div_le_iff ha0 hatop]
      refine le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
      rw [ENNReal.div_le_iff ha0 hatop, mul_comm _ a, ← setLip_const_mul c g]
      exact pointLip_le_setLip_closedBall _ x hδ
    · refine le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
      rw [setLip_const_mul c g]
      gcongr
      exact pointLip_le_setLip_closedBall g x hδ

/-- The pointwise Lipschitz constant of the distance function $y \mapsto d(y, x_0)$ is at most $1$.
-/
theorem pointLip_dist_le {X : Type*} [PseudoMetricSpace X] (x₀ x : X) :
    pointLip (fun y ↦ dist y x₀) x ≤ 1 := by
  refine (pointLip_le_setLip_closedBall _ x zero_lt_one).trans ?_
  simpa using setLip_le_of_forall_dist_le zero_le_one fun y _ z _ ↦ by
    simpa [Real.dist_eq, one_mul] using abs_dist_sub_le z y x₀

/-- Radial Lipschitz bound for compositions $x \mapsto \varphi(d(x, x_0))$ with a convex,
increasing, continuously right-differentiable profile $\varphi : [0, +\infty) \to [0, +\infty)$. -/
theorem pointLip_comp_dist_le_of_hasDerivWithinAt {X : Type*} [PseudoMetricSpace X]
    {φ φ' : ℝ → ℝ} {x₀ x : X} (hconv : ConvexOn ℝ (Ici 0) φ) (hmono : MonotoneOn φ (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hcont : ContinuousOn φ' (Ici 0)) (h0 : φ 0 = 0) (hnonneg : ∀ t ≥ 0, 0 ≤ φ t) :
    pointLip (fun y ↦ φ (dist y x₀)) x ≤ ENNReal.ofReal (φ' (dist x x₀)) := by
  set r : ℝ := dist x x₀
  have hr : 0 ≤ r := dist_nonneg
  have hbound : ∀ δ : ℝ, r < δ →
      pointLip (fun y ↦ φ (dist y x₀)) x ≤ ENNReal.ofReal (φ' δ) := by
    intro δ hδ
    have hδ_pos : 0 < δ := hr.trans_lt hδ
    have hφ'_nonneg : 0 ≤ φ' δ := by
      have hslope : 0 ≤ slope φ 0 δ := by
        rw [slope_def_field, h0, sub_zero, sub_zero]
        exact div_nonneg (hnonneg δ hδ_pos.le) hδ_pos.le
      exact hslope.trans
        (hconv.slope_le_of_hasDerivWithinAt self_mem_Ici hδ_pos.le hδ_pos (hderiv δ hδ_pos.le))
    have hφ'_mono : ∀ t ∈ Icc (0 : ℝ) δ, φ' t ≤ φ' δ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | htδ
      · rfl
      exact (hconv.le_slope_of_hasDerivWithinAt ht.1 hδ_pos.le htδ (hderiv t ht.1)).trans
        (hconv.slope_le_of_hasDerivWithinAt ht.1 hδ_pos.le htδ (hderiv δ hδ_pos.le))
    have hlip_Icc : ∀ t₁ ∈ Icc (0 : ℝ) δ, ∀ t₂ ∈ Icc (0 : ℝ) δ,
        dist (φ t₂) (φ t₁) ≤ φ' δ * dist t₂ t₁ := by
      have hord : ∀ u ∈ Icc (0 : ℝ) δ, ∀ v ∈ Icc (0 : ℝ) δ,
          u ≤ v → φ v - φ u ≤ φ' δ * (v - u) := fun u hu v hv huv ↦ by
        rcases eq_or_lt_of_le huv with rfl | huv'
        · simp
        have hsl :=
          (hconv.slope_le_of_hasDerivWithinAt hu.1 hv.1 huv' (hderiv v hv.1)).trans (hφ'_mono v hv)
        rwa [slope_def_field, div_le_iff₀ (sub_pos.2 huv')] at hsl
      intro t₁ ht₁ t₂ ht₂
      rcases le_total t₁ t₂ with h12 | h21
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono ht₁.1 ht₂.1 h12)),
          abs_of_nonneg (sub_nonneg.2 h12)]
        exact hord t₁ ht₁ t₂ ht₂ h12
      · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ t₂), abs_sub_comm t₂,
          abs_of_nonneg (sub_nonneg.2 (hmono ht₂.1 ht₁.1 h21)), abs_of_nonneg (sub_nonneg.2 h21)]
        exact hord t₂ ht₂ t₁ ht₁ h21
    refine (pointLip_le_setLip_closedBall _ x (sub_pos.2 hδ)).trans ?_
    refine setLip_le_of_forall_dist_le hφ'_nonneg fun y hy z hz ↦ ?_
    rw [Metric.mem_closedBall] at hy hz
    exact (hlip_Icc _ ⟨dist_nonneg, (dist_triangle y x x₀).trans (by linarith)⟩ _
      ⟨dist_nonneg, (dist_triangle z x x₀).trans (by linarith)⟩).trans
      (mul_le_mul_of_nonneg_left (abs_dist_sub_le z y x₀) hφ'_nonneg)
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (φ' δ))
      (𝓝[>] r) (𝓝 (ENNReal.ofReal (φ' r))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((hcont r hr).mono_left (nhdsWithin_mono _ (Ioi_subset_Ici hr)))
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : r < δ) ↦ hbound δ hδ)

/-- Radial Lipschitz bound for compositions $x \mapsto \varphi(d(x, x_0))$ with a convex,
increasing, differentiable profile $\varphi : [0, +\infty) \to [0, +\infty)$. -/
theorem pointLip_comp_dist_le {X : Type*} [PseudoMetricSpace X]
    {φ φ' : ℝ → ℝ} {x₀ x : X} (hconv : ConvexOn ℝ (Ici 0) φ) (hmono : MonotoneOn φ (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Ici 0)) (h0 : φ 0 = 0) (hnonneg : ∀ t ≥ 0, 0 ≤ φ t) :
    pointLip (fun y ↦ φ (dist y x₀)) x ≤ ENNReal.ofReal (φ' (dist x x₀)) :=
  pointLip_comp_dist_le_of_hasDerivWithinAt hconv hmono
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hcont h0 hnonneg

end LipschitzConstants

/-! ### Local Metric Slope and Variational Principles -/

section LocalSlope

/-- Local metric slope $|\nabla f|(x) := \limsup_{y \to x, y \neq x}
\frac{[f(x) - f(y)]^+}{d(x, y)}$ for $x \in \mathrm{dom}(f)$, and $+\infty$ for
$x \notin \mathrm{dom}(f)$. -/
noncomputable def localSlope {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) (x : X) :
    ℝ≥0∞ :=
  if f x = ⊤ then ⊤ else limsup (fun y ↦ (f x - f y).toENNReal / edist x y) (𝓝[≠] x)

/-- Definitional unfolding of `localSlope`. -/
theorem localSlope_def {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) (x : X) :
    localSlope f x =
      if f x = ⊤ then ⊤ else limsup (fun y ↦ (f x - f y).toENNReal / edist x y) (𝓝[≠] x) :=
  rfl

/-- Outside $\mathrm{dom}(f)$, `localSlope` equals $+\infty$. -/
theorem localSlope_of_eq_top {X : Type*} [PseudoEMetricSpace X] {f : X → EReal} {x : X}
    (hx : f x = ⊤) : localSlope f x = ⊤ :=
  ite_eq_left_iff.2 fun h ↦ False.elim (h hx)

/-- On $\mathrm{dom}(f)$, `localSlope` equals the descending-rate upper limit. -/
theorem localSlope_of_ne_top {X : Type*} [PseudoEMetricSpace X] {f : X → EReal} {x : X}
    (hx : f x ≠ ⊤) :
    localSlope f x = limsup (fun y ↦ (f x - f y).toENNReal / edist x y) (𝓝[≠] x) :=
  ite_eq_right_iff.2 fun h ↦ False.elim (hx h)

/-- On an extended metric space, `localSlope` agrees with `TauCeti.descendingSlope` on
$\mathrm{dom}(f)$. -/
theorem localSlope_eq_descendingSlope {X : Type*} [EMetricSpace X] {f : X → EReal} {x : X}
    (hx : f x ≠ ⊤) : localSlope f x = TauCeti.descendingSlope f x := by
  rw [localSlope_of_ne_top hx, TauCeti.descendingSlope_def]

/-- Effective domain $\mathrm{dom}|\nabla f| := \{x \in X : |\nabla f|(x) < +\infty\}$ of the
local slope. -/
def effDomSlope {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) : Set X :=
  {x | localSlope f x ≠ ⊤}

/-- Definitional unfolding of `effDomSlope`. -/
theorem effDomSlope_def {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) :
    effDomSlope f = {x | localSlope f x ≠ ⊤} := rfl

/-- Membership characterization for `effDomSlope`. -/
@[simp, grind =]
theorem mem_effDomSlope_iff {X : Type*} [PseudoEMetricSpace X] {f : X → EReal} {x : X} :
    x ∈ effDomSlope f ↔ localSlope f x ≠ ⊤ := Iff.rfl

/-- Every point of finite local slope lies in $\mathrm{dom}(f)$. -/
theorem effDomSlope_subset_effDom {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) :
    effDomSlope f ⊆ effDom f := fun _ hx htop ↦ hx (localSlope_of_eq_top htop)

/-- At a local minimum inside $\mathrm{dom}(f)$, `localSlope` vanishes. -/
theorem localSlope_eq_zero_of_isLocalMin {X : Type*} [PseudoEMetricSpace X] {f : X → EReal}
    {x : X} (hx : x ∈ effDom f) (hmin : IsLocalMin f x) : localSlope f x = 0 := by
  rw [localSlope_of_ne_top hx]
  refine nonpos_iff_eq_zero.1 (limsup_le_of_le (h := ?_))
  filter_upwards [nhdsWithin_le_nhds hmin] with y hy
  rw [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 hy), ENNReal.zero_div]

private lemma toENNReal_coe_mul_sub {c : ℝ} (hc : 0 < c) (u v : EReal) :
    ((c : EReal) * u - (c : EReal) * v).toENNReal = ENNReal.ofReal c * (u - v).toENNReal := by
  cases u with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | coe a =>
    cases v with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul, EReal.coe_sub_bot, EReal.coe_sub_bot,
        EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, ← mul_sub, ENNReal.ofReal_mul hc.le]
    | top => simp [EReal.coe_mul_top_of_pos hc]
  | top =>
    cases v with
    | bot =>
      simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc,
        (ENNReal.ofReal_pos.2 hc).ne']
    | coe b =>
      simp [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, (ENNReal.ofReal_pos.2 hc).ne']
    | top => simp [EReal.coe_mul_top_of_pos hc]

/-- Positive homogeneity of `localSlope` under scaling by $c \ge 0$. -/
theorem localSlope_const_mul {X : Type*} [PseudoEMetricSpace X] {c : ℝ} (hc : 0 ≤ c)
    (f : X → EReal) (x : X) :
    localSlope (fun y ↦ (c : EReal) * f y) x = ENNReal.ofReal c * localSlope f x := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · have h0 : (fun y : X ↦ ((0 : ℝ) : EReal) * f y) = fun _ ↦ 0 := by ext y; simp
    rw [h0, ENNReal.ofReal_zero, zero_mul]
    exact localSlope_eq_zero_of_isLocalMin (by simp) isLocalMin_const
  · by_cases hx : f x = ⊤
    · have hcx : (c : EReal) * f x = ⊤ := hx ▸ EReal.coe_mul_top_of_pos hc'
      rw [localSlope_of_eq_top hx, localSlope_of_eq_top (f := fun y ↦ (c : EReal) * f y) hcx,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hc').ne']
    · have hcx : (c : EReal) * f x ≠ ⊤ := by
        cases hfx : f x <;> simp_all [EReal.coe_mul_bot_of_pos, ← EReal.coe_mul]
      rw [localSlope_of_ne_top hx, localSlope_of_ne_top (f := fun y ↦ (c : EReal) * f y) hcx,
        ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      congr 1 with y
      rw [toENNReal_coe_mul_sub hc', mul_div_assoc]

private lemma ereal_add_coe_sub_add_coe (u v : EReal) (c : ℝ) :
    (u + (c : EReal)) - (v + (c : EReal)) = u - v := by
  cases u <;> cases v <;> simp [← EReal.coe_add, ← EReal.coe_sub]

/-- Invariance of `localSlope` under adding a finite real constant. -/
theorem localSlope_add_real_const {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) (c : ℝ)
    (x : X) : localSlope (fun y ↦ f y + (c : EReal)) x = localSlope f x := by
  by_cases hx : f x = ⊤
  · have hcx : f x + (c : EReal) = ⊤ := hx ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)
    rw [localSlope_of_eq_top hx, localSlope_of_eq_top (f := fun y ↦ f y + (c : EReal)) hcx]
  · have hcx : f x + (c : EReal) ≠ ⊤ := EReal.add_ne_top hx (EReal.coe_ne_top c)
    rw [localSlope_of_ne_top hx, localSlope_of_ne_top (f := fun y ↦ f y + (c : EReal)) hcx]
    congr 1 with y
    rw [ereal_add_coe_sub_add_coe]

/-- Invariance of `localSlope` under subtracting a finite real constant. -/
theorem localSlope_sub_real_const {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) (c : ℝ)
    (x : X) : localSlope (fun y ↦ f y - (c : EReal)) x = localSlope f x := by
  simpa [sub_eq_add_neg, EReal.coe_neg] using localSlope_add_real_const f (-c) x

/-- Pulling back along an isometry whose range is a neighborhood preserves `localSlope`. -/
theorem localSlope_comp_isometry {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    {φ : X → Y} (hφ : Isometry φ) (f : Y → EReal) (x : X) (hx : range φ ∈ 𝓝 (φ x)) :
    localSlope (f ∘ φ) x = localSlope f (φ x) := by
  by_cases hfx : f (φ x) = ⊤
  · simp only [localSlope, Function.comp_apply, hfx, ↓reduceIte]
  · have hmap := hφ.isEmbedding.map_nhdsWithin_eq ({x}ᶜ) x
    rw [image_compl_eq_range_sdiff_image hφ.injective, image_singleton, sdiff_eq,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hx)] at hmap
    simp only [localSlope, Function.comp_apply, hfx, ↓reduceIte]
    rw [← hmap, ← limsup_comp]
    simp only [Function.comp_def, hφ.edist_eq]

/-- Restricting a functional to a subset never increases `localSlope`. -/
theorem localSlope_restrict_le {X : Type*} [PseudoEMetricSpace X] (f : X → EReal) (S : Set X)
    (x : S) : localSlope (f ∘ Subtype.val) x ≤ localSlope f x.val := by
  by_cases hx : f x.val = ⊤
  · simp [localSlope_of_eq_top hx]
  · rw [localSlope_of_ne_top (f := f ∘ Subtype.val) (by simpa using hx), localSlope_of_ne_top hx]
    have hmap : Tendsto (Subtype.val : S → X) (𝓝[≠] x) (𝓝[≠] x.val) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds continuous_subtypeVal.continuousAt)
        (eventually_nhdsWithin_of_forall fun y hy ↦ Subtype.coe_ne_coe.2 hy)
    exact (limsup_comp (fun z ↦ (f x.val - f z).toENNReal / edist x.val z) Subtype.val
      (𝓝[≠] x)).trans_le (limsup_le_limsup_of_le hmap)

/-- Local minimum slope bound: if $f$ is proper, $x_0 \in \mathrm{dom}(f)$, and $f + g$ attains a
local minimum at $x_0$, then $|\nabla f|(x_0) \le \mathrm{Lip}\, g(x_0)$. -/
theorem localSlope_le_pointLip_of_isLocalMin {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    {g : X → ℝ} {x₀ : X} (hf_prop : IsProperPotential f) (hx₀ : x₀ ∈ effDom f)
    (hmin : IsLocalMin (fun x ↦ f x + (g x : EReal)) x₀) :
    localSlope f x₀ ≤ pointLip g x₀ := by
  rw [localSlope_of_ne_top hx₀, pointLip_def]
  refine le_iInf₂ fun δ hδ ↦ limsup_le_of_le (h := ?_)
  filter_upwards [nhdsWithin_le_nhds (hmin.and (Metric.ball_mem_nhds x₀ hδ))] with y
    ⟨hy_min, hy_ball⟩
  have hle_set : edist (g y) (g x₀) / edist y x₀ ≤ setLip g (Metric.closedBall x₀ δ) :=
    le_setLip (Metric.mem_closedBall_self hδ.le) (Metric.ball_subset_closedBall hy_ball)
  refine le_trans ?_ (edist_comm x₀ y ▸ hle_set)
  refine ENNReal.div_le_div_right ?_ _
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  · rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_toReal hy_top (hf_prop.ne_bot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_min
    rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_toReal hy_top (hf_prop.ne_bot y),
      ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((by linarith : (f x₀).toReal - (f y).toReal ≤ g y - g x₀).trans
      (le_abs_self _))

/-- Real-valued local minimum slope bound: if $f + g$ attains a local minimum at $x_0$, then
$|\nabla f|(x_0) \le \mathrm{Lip}\, g(x_0)$. -/
theorem localSlope_coe_le_pointLip_of_isLocalMin {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {x₀ : X} (hmin : IsLocalMin (fun x ↦ f x + g x) x₀) :
    localSlope (fun x ↦ (f x : EReal)) x₀ ≤ pointLip g x₀ := by
  have hf_prop : IsProperPotential (fun x ↦ (f x : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, x₀, EReal.coe_ne_top _⟩
  refine localSlope_le_pointLip_of_isLocalMin hf_prop (EReal.coe_ne_top _) ?_
  filter_upwards [hmin] with x hx
  simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using hx

private lemma localSlope_restrict_eq_of_nhds_sublevel {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} (S : Set X) (x : S) (hx : f x.val ≠ ⊤)
    (hsub : ∃ U ∈ 𝓝 x.val, ∀ z ∈ U, f z ≤ f x.val → z ∈ S) :
    localSlope (f ∘ Subtype.val) x = localSlope f x.val := by
  refine le_antisymm (localSlope_restrict_le f S x) ?_
  rw [localSlope_of_ne_top hx, localSlope_of_ne_top (f := f ∘ Subtype.val) (by simpa using hx)]
  obtain ⟨U, hU_nhds, hU_sub⟩ := hsub
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine sInf_le_sInf fun a ha ↦ ?_
  obtain ⟨W, hW_open, hxW, hWa⟩ := mem_nhdsWithin.1 ha
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hW_open
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem (hV_open.mem_nhds hxW) hU_nhds),
    self_mem_nhdsWithin] with z ⟨hzV, hzU⟩ hzne
  by_cases hle : f z ≤ f x.val
  · have hzS : z ∈ S := hU_sub z hzU hle
    exact hWa (a := ⟨z, hzS⟩) ⟨hzV, fun h ↦ hzne (congrArg Subtype.val h)⟩
  · have hgt : f x.val < f z := lt_of_not_ge hle
    simp [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 hgt.le)]

/-- Sublevel restriction invariance: restricting $f$ to a sublevel set $\{y : f(y) \le f(x_0)\}$
leaves `localSlope` unchanged. -/
theorem localSlope_restrict_sublevel_eq {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    {x₀ : X} (hx₀ : x₀ ∈ effDom f) (x : {y : X // f y ≤ f x₀}) :
    localSlope (f ∘ Subtype.val) x = localSlope f x.val :=
  localSlope_restrict_eq_of_nhds_sublevel {y : X | f y ≤ f x₀} x
    (ne_top_of_le_ne_top hx₀ x.property) ⟨Set.univ, univ_mem, fun _ _ hz ↦ hz.trans x.property⟩

/-- Open-localized sublevel restriction invariance: restricting $f$ to
$U \cap \{y : f(y) \le f(x_0)\}$ for an open set $U$ leaves `localSlope` unchanged. -/
theorem localSlope_restrict_inter_sublevel_eq {X : Type*} [PseudoMetricSpace X] {f : X → EReal}
    {U : Set X} (hU : IsOpen U) {x₀ : X} (x : {y : X // y ∈ U ∧ f y ≤ f x₀}) :
    localSlope (f ∘ Subtype.val) x = localSlope f x.val := by
  by_cases hx : f x.val = ⊤
  · simp [localSlope_of_eq_top, hx]
  · exact localSlope_restrict_eq_of_nhds_sublevel {y : X | y ∈ U ∧ f y ≤ f x₀} x hx
      ⟨U, hU.mem_nhds x.property.1, fun _ hzU hzle ↦ ⟨hzU, hzle.trans x.property.2⟩⟩

/-- Extended-real Ekeland variational principle on complete metric spaces. -/
theorem exists_ekeland_ereal {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) {x₀ : X} (hx₀ : x₀ ∈ effDom f)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ xLam : X, xLam ∈ effDom f ∧
      f xLam + ((lam * dist xLam x₀ : ℝ) : EReal) ≤ f x₀ ∧
      ∀ x : X, x ≠ xLam → f xLam < f x + ((lam * dist xLam x : ℝ) : EReal) := by
  set Z : Set X := {z : X | f z ≤ f x₀}
  have hZ_closed : IsClosed Z := hf_lsc.isClosed_preimage (f x₀)
  have : CompleteSpace Z := hZ_closed.isComplete.completeSpace_coe
  have hZ_ne_top : ∀ z : Z, f z.val ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top hx₀ z.property
  have hZ_coe : ∀ z : Z, ((f z.val).toReal : EReal) = f z.val :=
    fun z ↦ EReal.coe_toReal (hZ_ne_top z) (hf_prop.ne_bot z.val)
  set φ : Z → ℝ := fun z ↦ (f z.val).toReal
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have heq : φ ⁻¹' Iic r = Subtype.val ⁻¹' (f ⁻¹' Iic (r : EReal)) := by
      ext z; simp only [mem_preimage, mem_Iic, φ]; rw [← EReal.coe_le_coe_iff, hZ_coe z]
    rw [heq]
    exact (hf_lsc.isClosed_preimage (r : EReal)).preimage continuous_subtypeVal
  have hφ_bdd : BddBelow (range φ) := by
    obtain ⟨m, hm⟩ := hf_bdd
    refine ⟨m, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hmz : (m : EReal) ≤ f z.val := hm z.val
    rwa [← hZ_coe z, EReal.coe_le_coe_iff] at hmz
  obtain ⟨⟨xLam, hxLam_mem⟩, hle, hstrict⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hlam ⟨x₀, (le_rfl : f x₀ ≤ f x₀)⟩
  simp only [Subtype.dist_eq, φ] at hle hstrict
  refine ⟨xLam, hZ_ne_top ⟨xLam, hxLam_mem⟩, ?_, fun x hx_ne ↦ ?_⟩
  · rw [← hZ_coe ⟨xLam, hxLam_mem⟩, ← hZ_coe ⟨x₀, (le_rfl : f x₀ ≤ f x₀)⟩, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hle
  · by_cases hxZ : x ∈ Z
    · have hne : (⟨x, hxZ⟩ : Z) ≠ ⟨xLam, hxLam_mem⟩ := fun h ↦ hx_ne (congrArg Subtype.val h)
      have hlt := hstrict ⟨x, hxZ⟩ hne
      rw [dist_comm x xLam] at hlt
      rw [← hZ_coe ⟨xLam, hxLam_mem⟩, ← hZ_coe ⟨x, hxZ⟩, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hlt
    · have hnonneg : (0 : EReal) ≤ ((lam * dist xLam x : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hlam.le dist_nonneg)
      exact (hxLam_mem.trans_lt (lt_of_not_ge hxZ)).trans_le (le_add_of_nonneg_right hnonneg)

private lemma ereal_add_ne_bot {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) : u + v ≠ ⊥ := by
  cases u <;> cases v <;> simp_all

private lemma lowerSemicontinuous_add_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} (hf_bot : ∀ y, f y ≠ ⊥) (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  intro x a ha
  induction a with
  | bot =>
    exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (ereal_add_ne_bot (hf_bot y) (EReal.coe_ne_bot _))
  | coe r =>
    change (r : EReal) < f x + (g x : EReal) at ha
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, (s : EReal) < f x ∧ r - s < g x := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · exact ⟨r - g x + 1, htop ▸ EReal.coe_lt_top _, by linarith⟩
      · have hlt : r - g x < (f x).toReal := by
          rw [← EReal.coe_toReal htop (hf_bot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          linarith
        let s : ℝ := (r - g x + (f x).toReal) / 2
        refine ⟨s, ?_, by dsimp only [s]; linarith⟩
        rw [← EReal.coe_toReal htop (hf_bot x), EReal.coe_lt_coe_iff]
        dsimp only [s]; linarith
    have hg_ev : ∀ᶠ y in 𝓝 x, r - s < g y :=
      continuousAt_const.eventually_lt hg.continuousAt hs2
    filter_upwards [hf x s hs1, hg_ev] with y hfy hgy
    have hgy' : ((r - s : ℝ) : EReal) < (g y : EReal) := EReal.coe_lt_coe_iff.2 hgy
    calc (r : EReal) = ((s + (r - s) : ℝ) : EReal) := by ring_nf
      _ = (s : EReal) + ((r - s : ℝ) : EReal) := EReal.coe_add s (r - s)
      _ < f y + (g y : EReal) := EReal.add_lt_add hfy hgy'
  | top => exact False.elim (not_top_lt ha)

/-- Lipschitz variational principle: for proper lower semicontinuous $f$, continuous $g$, and
$f + g$ bounded below, every $\varepsilon > 0$ admits an $\varepsilon$-minimizer
$x_\varepsilon \in \mathrm{dom}(f)$ with
$|\nabla f|(x_\varepsilon) \le \mathrm{Lip}\, g(x_\varepsilon) + \varepsilon$. -/
theorem exists_near_min_localSlope_le_pointLip_add {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} {g : X → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hg_cont : Continuous g)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x + (g x : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ xEps : X, xEps ∈ effDom f ∧
      (∀ x : X, f xEps + (g xEps : EReal) ≤ f x + (g x : EReal) + (ε : EReal)) ∧
      localSlope f xEps ≤ pointLip g xEps + ENNReal.ofReal ε := by
  set h : X → EReal := fun x ↦ f x + (g x : EReal)
  have hh_prop : IsProperPotential h :=
    ⟨fun x ↦ ereal_add_ne_bot (hf_prop.ne_bot x) (EReal.coe_ne_bot _),
      let ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
      ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩⟩
  have hh_lsc : LowerSemicontinuous h :=
    lowerSemicontinuous_add_coe hf_prop.ne_bot hf_lsc hg_cont
  set I : EReal := ⨅ x : X, h x
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨m, hm⟩ := hbdd
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_iInf hm)
  have hI_ne_top : I ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
    exact ne_top_of_le_ne_top hz₀ (iInf_le h z₀)
  have hI_lt : I < I + (ε : EReal) := by
    rw [← EReal.coe_toReal hI_ne_top hI_ne_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨x₀, hx₀_lt⟩ := iInf_lt_iff.1 hI_lt
  obtain ⟨xEps, hxEps_dom, hxEps_le, hxEps_strict⟩ :=
    exists_ekeland_ereal hh_prop hh_lsc hbdd hx₀_lt.ne_top hε
  have hxEps_fdom : xEps ∈ effDom f := fun htop ↦
    hxEps_dom (by simp [h, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  refine ⟨xEps, hxEps_fdom, fun x ↦ ?_, ?_⟩
  · calc h xEps ≤ h xEps + ((ε * dist xEps x₀ : ℝ) : EReal) :=
          le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg hε.le dist_nonneg))
      _ ≤ h x₀ := hxEps_le
      _ ≤ I + (ε : EReal) := hx₀_lt.le
      _ ≤ h x + (ε : EReal) := add_le_add (iInf_le h x) le_rfl
  · set g' : X → ℝ := fun x ↦ g x + ε * dist x xEps
    have hmin : IsLocalMin (fun x ↦ f x + (g' x : EReal)) xEps := by
      refine IsMinOn.isLocalMin (s := univ) (fun x _ ↦ ?_) univ_mem
      rcases eq_or_ne x xEps with rfl | hx
      · simp [g']
      · have hlt := (hxEps_strict x hx).le
        rw [dist_comm xEps x] at hlt
        simpa [g', h, EReal.coe_add, add_assoc] using hlt
    calc localSlope f xEps ≤ pointLip g' xEps :=
          localSlope_le_pointLip_of_isLocalMin hf_prop hxEps_fdom hmin
      _ ≤ pointLip g xEps + pointLip (fun x ↦ ε * dist x xEps) xEps :=
          pointLip_add_le g (fun x ↦ ε * dist x xEps) xEps
      _ = pointLip g xEps + ENNReal.ofReal |ε| * pointLip (fun x ↦ dist x xEps) xEps := by
          rw [pointLip_const_mul]
      _ ≤ pointLip g xEps + ENNReal.ofReal ε * 1 := by
          rw [abs_of_pos hε]
          gcongr
          exact pointLip_dist_le xEps xEps
      _ = pointLip g xEps + ENNReal.ofReal ε := by rw [mul_one]

end LocalSlope

/-! ### Graphical Density of `effDomSlope` and Infimum Coincidence -/

section GraphicalDensity

/-- Graphical density of $\mathrm{dom}|\nabla f|$: for a proper lower semicontinuous functional
$f : X \to \overline{\mathbb{R}}$ on a complete metric space, every point $z \in \mathrm{dom}(f)$
can be approximated in $(x, f(x))$ by points $x \in \mathrm{dom}|\nabla f|$. -/
theorem exists_near_mem_effDomSlope_of_mem_effDom {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    {z : X} (hz : z ∈ effDom f) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ effDomSlope f, dist x z < ε ∧ |(f x).toReal - (f z).toReal| < ε := by
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt_eps : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hlt_z : (((f z).toReal - η : ℝ) : EReal) < f z := by
    conv_rhs => rw [← EReal.coe_toReal hz (hf_prop.ne_bot z)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 (hf_lsc z _ hlt_z)
  set r : ℝ := min (δ / 2) (ε / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hε)
  have hr_lt_delta : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_lt_eps : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set Z : Set X := Metric.closedBall z r
  have : CompleteSpace Z := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let fZ : Z → EReal := f ∘ Subtype.val
  have hfZ_prop : IsProperPotential fZ :=
    ⟨fun w ↦ hf_prop.ne_bot w.val, ⟨z, Metric.mem_closedBall_self hr_pos.le⟩, hz⟩
  have hfZ_lsc : LowerSemicontinuous fZ := hf_lsc.comp continuous_subtypeVal
  have hfZ_bdd : ∃ m : ℝ, ∀ w : Z, (m : EReal) ≤ fZ w :=
    ⟨(f z).toReal - η, fun w ↦ (hδ_sub (Metric.closedBall_subset_ball hr_lt_delta w.property)).le⟩
  have hlam_pos : 0 < 1 / r := one_div_pos.2 hr_pos
  obtain ⟨⟨x, hx_mem⟩, hx_dom, hx_le, hx_strict⟩ := exists_ekeland_ereal hfZ_prop hfZ_lsc hfZ_bdd
    (x₀ := ⟨z, Metric.mem_closedBall_self hr_pos.le⟩) hz hlam_pos
  simp only [fZ, Function.comp_apply, Subtype.dist_eq] at hx_dom hx_le hx_strict
  change f x ≠ ⊤ at hx_dom
  have hx_gt : (((f z).toReal - η : ℝ) : EReal) < f x :=
    hδ_sub (Metric.closedBall_subset_ball hr_lt_delta hx_mem)
  rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), EReal.coe_lt_coe_iff] at hx_gt
  rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), ← EReal.coe_toReal hz (hf_prop.ne_bot z),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_le
  have hterm_nonneg : 0 ≤ (1 / r) * dist x z := by positivity
  have habs_lt : |(f x).toReal - (f z).toReal| < ε := by
    rw [abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hinv_mul : (1 / r) * dist x z < 1 / 2 := by linarith
  have hdist_lt_r : dist x z < r := by
    calc dist x z = r * ((1 / r) * dist x z) := by field_simp [hr_pos.ne']
      _ < r * (1 / 2) := mul_lt_mul_of_pos_left hinv_mul hr_pos
      _ < r := by linarith
  have hmin : IsLocalMin (fun y : X ↦ f y + (((1 / r) * dist y x : ℝ) : EReal)) x := by
    refine IsMinOn.isLocalMin (s := Metric.ball z r) (fun y hy ↦ ?_)
      (Metric.isOpen_ball.mem_nhds hdist_lt_r)
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · have hyZ : y ∈ Z := Metric.ball_subset_closedBall hy
      have hne : (⟨y, hyZ⟩ : Z) ≠ ⟨x, hx_mem⟩ := fun h ↦ hyx (congrArg Subtype.val h)
      have hlt := (hx_strict ⟨y, hyZ⟩ hne).le
      rw [dist_comm x y] at hlt
      simpa using hlt
  have hslope_le := localSlope_le_pointLip_of_isLocalMin hf_prop hx_dom hmin
  have hlip_le : pointLip (fun y : X ↦ (1 / r) * dist y x) x ≤ ENNReal.ofReal (1 / r) := by
    rw [pointLip_const_mul, abs_of_pos hlam_pos]
    simpa using mul_le_mul_of_nonneg_left (pointLip_dist_le x x) bot_le
  have hx_sdom : x ∈ effDomSlope f :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hslope_le.trans hlip_le)
  exact ⟨x, hx_sdom, hdist_lt_r.trans hr_lt_eps, habs_lt⟩

/-- Infimum coincidence for differences $f - g$ with $g$ lower semicontinuous:
$\inf_{\mathrm{dom}(f)} (f - g) = \inf_{\mathrm{dom}|\nabla f|} (f - g)$. -/
theorem iInf_sub_effDom_eq_iInf_sub_effDomSlope {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f g : X → EReal} (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_lsc : LowerSemicontinuous g) :
    (⨅ x ∈ effDom f, (f x - g x)) = ⨅ x ∈ effDomSlope f, (f x - g x) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ iInf₂_le x (effDomSlope_subset_effDom f hx)) ?_
  refine le_iInf₂ fun z hz ↦ ?_
  set I : EReal := ⨅ x ∈ effDomSlope f, (f x - g x)
  have happrox : ∀ (r η : ℝ), (r : EReal) < g z → 0 < η →
      I ≤ (((f z).toReal + η - r : ℝ) : EReal) := by
    intro r η hr hη
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 (hg_lsc z r hr)
    obtain ⟨x, hx_sdom, hx_dist, hx_val⟩ :=
      exists_near_mem_effDomSlope_of_mem_effDom hf_prop hf_lsc hz (lt_min hη hδ_pos)
    have hx_dom : x ∈ effDom f := effDomSlope_subset_effDom f hx_sdom
    have hgx : (r : EReal) < g x := hδ_sub (hx_dist.trans_le (min_le_right _ _))
    have hfx_lt : (f x).toReal < (f z).toReal + η := by
      linarith [(abs_sub_lt_iff.1 hx_val).1, min_le_left η δ]
    refine (iInf₂_le x hx_sdom).trans ?_
    cases hgx_eq : g x with
    | bot => simp [hgx_eq] at hgx
    | top =>
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x)]
      simp
    | coe s =>
      rw [hgx_eq, EReal.coe_lt_coe_iff] at hgx
      rw [← EReal.coe_toReal hx_dom (hf_prop.ne_bot x), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  cases hgz : g z with
  | bot =>
    rw [← EReal.coe_toReal hz (hf_prop.ne_bot z)]
    simp
  | top =>
    have hbot : I = ⊥ := by
      cases hI : I with
      | bot => rfl
      | coe u =>
        have h := happrox ((f z).toReal + 2 - u) 1 (hgz ▸ EReal.coe_lt_top _) zero_lt_one
        rw [hI, EReal.coe_le_coe_iff] at h
        linarith
      | top =>
        have h := happrox 0 1 (hgz ▸ EReal.coe_lt_top _) zero_lt_one
        rw [hI] at h
        exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
    rw [hbot]
    exact bot_le
  | coe b =>
    rw [← EReal.coe_toReal hz (hf_prop.ne_bot z), ← EReal.coe_sub]
    cases hI : I with
    | bot => exact bot_le
    | top =>
      have h := happrox (b - 1) 1 (by rw [hgz, EReal.coe_lt_coe_iff]; linarith) zero_lt_one
      rw [hI] at h
      exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
    | coe u =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := happrox (b - ε / 2) (ε / 2)
        (by rw [hgz, EReal.coe_lt_coe_iff]; linarith) (half_pos hε)
      rw [hI, EReal.coe_le_coe_iff] at h
      linarith

end GraphicalDensity

end VariationalAnalysis
