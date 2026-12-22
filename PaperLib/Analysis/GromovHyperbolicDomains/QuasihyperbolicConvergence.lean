module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import PaperLib.Geometry.Metric.GromovHausdorff.Precompactness

import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Pointed Gromov--Hausdorff Convergence of Quasihyperbolic Domains

This module develops the Herron--Richard--Snipes (2020) convergence theory for quasihyperbolic
domains in finite-dimensional real normed spaces:

- **Uniform convergence of $1$-Lipschitz maps (`Metric.tendstoUniformlyOn_of_lipschitz_of_tendsto`,
  `Metric.tendstoUniformlyOn_of_lipschitz_of_isBounded`)**: pointwise convergence (or convergence on
  a dense subset) of $1$-Lipschitz maps upgrades to uniform convergence on totally bounded and
  compact sets, and hence on bounded sets in proper spaces.
- **Pointed Gromov--Hausdorff convergence from boundary-distance convergence
  (`Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn`,
  `Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_sub_tendstoUniformlyOn`)**: if domains
  $V_j$ eventually exhaust every closed quasihyperbolic ball $K$ of $\Omega$ and
  $\delta_\Omega / \delta_{V_j} \to 1$ uniformly on $K$ (in particular, if $\delta_{V_j} \to
  \delta_\Omega$ uniformly on each $K$), then $(V_j, k_{V_j}; a)$ converges in the pointed
  Gromov--Hausdorff sense to $(\Omega, k_\Omega; a)$.
- **Normalized Arzelà--Ascoli limit domains
  (`Metric.exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic`,
  `Metric.exists_limitDomain_of_tendstoPointedGH_quasihyperbolic`)**: given domains $U_j$ with
  $\delta_{U_j}(0) = 1$ converging in the pointed Gromov--Hausdorff sense to
  $(U_{\lim}, k_{U_{\lim}}; 0)$, any subsequence has a further subsequence whose boundary-distance
  functions converge locally uniformly to a $1$-Lipschitz limit $\varphi$ whose $0$-component $D$ of
  $\{\varphi > 0\}$ has $\delta_D = \varphi|_D$ and is pointed isometric to
  $(U_{\lim}, k_{U_{\lim}}; 0)$.

## Main declarations

- `Metric.tendstoUniformlyOn_of_lipschitz_of_tendsto_closure`,
  `Metric.tendstoUniformlyOn_of_lipschitz_of_tendsto`,
  `Metric.tendstoUniformlyOn_of_lipschitz_of_isCompact`,
  `Metric.tendstoUniformlyOn_of_lipschitz_of_isBounded`: uniform convergence of $1$-Lipschitz maps
  on totally bounded, compact, and bounded sets.
- `Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn'`,
  `Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn`,
  `Metric.tendstoPointedGH_quasihyperbolic_of_boundaryDist_sub_tendstoUniformlyOn`: pointed
  Gromov--Hausdorff convergence of quasihyperbolic domains from uniform ratio or boundary-distance
  convergence on closed quasihyperbolic balls.
- `Metric.exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic`,
  `Metric.exists_limitDomain_of_tendstoPointedGH_quasihyperbolic`: Arzelà--Ascoli extraction of a
  normalized limit domain $D$ pointed isometric to the pointed Gromov--Hausdorff limit.

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

namespace Metric

@[expose] public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal

/-! ### Uniform convergence of 1-Lipschitz functions -/

section UniformOfPointwise

/-- If $1$-Lipschitz maps $F_i : X \to Y$ converge pointwise to a $1$-Lipschitz map $f : X \to Y$
on a set $S$ whose closure contains a totally bounded set $K \subseteq X$, then $F_i \to f$
uniformly on $K$. -/
theorem tendstoUniformlyOn_of_lipschitz_of_tendsto_closure
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : Filter ι}
    {K S : Set X} (hK : TotallyBounded K) (hKS : K ⊆ closure S)
    {F : ι → X → Y} {f : X → Y}
    (hF : ∀ i, LipschitzWith 1 (F i)) (hf : LipschitzWith 1 f)
    (htend : ∀ x ∈ S, Tendsto (fun i ↦ F i x) p (𝓝 (f x))) :
    TendstoUniformlyOn F f p K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨u, hu_fin, hu_cov⟩ := Metric.totallyBounded_iff.mp hK (ε / 9) (by positivity)
  let u' : Set X := {y ∈ u | (K ∩ ball y (ε / 9)).Nonempty}
  have hu'_fin : u'.Finite := hu_fin.subset fun y hy ↦ hy.1
  have hpick : ∀ y ∈ u', ∃ s ∈ S, dist y s < 2 * (ε / 9) := by
    intro y hy
    obtain ⟨k, hkK, hky⟩ := hy.2
    obtain ⟨s, hsS, hks⟩ := Metric.mem_closure_iff.mp (hKS hkK) (ε / 9) (by positivity)
    refine ⟨s, hsS, ?_⟩
    have htri := dist_triangle y k s
    rw [dist_comm y k] at htri
    rw [mem_ball] at hky
    linarith
  choose s_of hs_mem hs_dist using fun y : u' ↦ hpick y.val y.property
  let T : Finset X := hu'_fin.toFinset.attach.image fun y ↦
    s_of ⟨y.val, (hu'_fin.mem_toFinset.mp y.property)⟩
  have hT_mem : ∀ s ∈ T, s ∈ S := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨y, _, rfl⟩ := hs
    exact hs_mem _
  have hT_cov : ∀ x ∈ K, ∃ s ∈ T, dist x s < ε / 3 := by
    intro x hx
    obtain ⟨y, hyu, hxy⟩ := mem_iUnion₂.mp (hu_cov hx)
    have hy' : y ∈ u' := ⟨hyu, x, hx, hxy⟩
    refine ⟨s_of ⟨y, hy'⟩, ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨⟨y, hu'_fin.mem_toFinset.mpr hy'⟩, Finset.mem_attach _ _, rfl⟩
    · have htri := dist_triangle x y (s_of ⟨y, hy'⟩)
      have hxy' : dist x y < ε / 9 := mem_ball.mp hxy
      have hys := hs_dist ⟨y, hy'⟩
      linarith
  have hev : ∀ᶠ i in p, ∀ s ∈ T, dist (f s) (F i s) < ε / 3 := by
    rw [Finset.eventually_all]
    intro s hs
    have hlim := (Metric.tendsto_nhds.mp (htend s (hT_mem s hs))) (ε / 3) (by positivity)
    filter_upwards [hlim] with i hi
    simpa only [dist_comm] using hi
  filter_upwards [hev] with i hi x hx
  obtain ⟨s, hsT, hxs⟩ := hT_cov x hx
  have hf_lip : dist (f x) (f s) ≤ dist x s := by
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul x s
  have hFi_lip : dist (F i s) (F i x) ≤ dist s x := by
    simpa only [NNReal.coe_one, one_mul] using (hF i).dist_le_mul s x
  have htri := dist_triangle4 (f x) (f s) (F i s) (F i x)
  rw [dist_comm s x] at hFi_lip
  linarith [hi s hsT]

/-- If $1$-Lipschitz maps $F_i : X \to Y$ converge pointwise to a $1$-Lipschitz map $f : X \to Y$
on a totally bounded set $K \subseteq X$, then $F_i \to f$ uniformly on $K$. -/
theorem tendstoUniformlyOn_of_lipschitz_of_tendsto
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : Filter ι}
    {K : Set X} (hK : TotallyBounded K)
    {F : ι → X → Y} {f : X → Y}
    (hF : ∀ i, LipschitzWith 1 (F i)) (hf : LipschitzWith 1 f)
    (htend : ∀ x ∈ K, Tendsto (fun i ↦ F i x) p (𝓝 (f x))) :
    TendstoUniformlyOn F f p K :=
  tendstoUniformlyOn_of_lipschitz_of_tendsto_closure hK subset_closure hF hf htend

/-- Compact-set specialization of `Metric.tendstoUniformlyOn_of_lipschitz_of_tendsto`. -/
theorem tendstoUniformlyOn_of_lipschitz_of_isCompact
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : Filter ι}
    {K : Set X} (hK : IsCompact K)
    {F : ι → X → Y} {f : X → Y}
    (hF : ∀ i, LipschitzWith 1 (F i)) (hf : LipschitzWith 1 f)
    (htend : ∀ x ∈ K, Tendsto (fun i ↦ F i x) p (𝓝 (f x))) :
    TendstoUniformlyOn F f p K :=
  tendstoUniformlyOn_of_lipschitz_of_tendsto hK.totallyBounded hF hf htend

/-- In a proper pseudometric space $X$, if $1$-Lipschitz maps $F_i : X \to Y$ converge pointwise on
$X$ to a $1$-Lipschitz map $f : X \to Y$, then $F_i \to f$ uniformly on every bounded subset
$B \subseteq X$. -/
theorem tendstoUniformlyOn_of_lipschitz_of_isBounded
    {X Y ι : Type*} [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y] {p : Filter ι}
    {B : Set X} (hB : Bornology.IsBounded B)
    {F : ι → X → Y} {f : X → Y}
    (hF : ∀ i, LipschitzWith 1 (F i)) (hf : LipschitzWith 1 f)
    (htend : ∀ x : X, Tendsto (fun i ↦ F i x) p (𝓝 (f x))) :
    TendstoUniformlyOn F f p B :=
  (tendstoUniformlyOn_of_lipschitz_of_isCompact hB.isCompact_closure hF hf
    fun x _ ↦ htend x).mono subset_closure

end UniformOfPointwise

/-! ### Pointed Gromov--Hausdorff convergence from boundary-distance convergence -/

section PointedGHFromBoundaryDist

private lemma isPiecewiseC1On_comp_mul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {T : ℝ} (hT : 0 < T) (hγ : TauCeti.IsPiecewiseC1On γ 0 T) :
    TauCeti.IsPiecewiseC1On (fun u ↦ γ (T * u)) 0 1 := by
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  have hcont : ContinuousOn (fun u : ℝ ↦ γ (T * u)) (uIcc 0 1) :=
    hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      rw [uIcc_of_le hT.le]
      exact ⟨mul_nonneg hT.le hu.1, mul_le_of_le_one_right hT.le hu.2⟩
  refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont (p.image (· / T)) ?_ fun c d hcd hdisj ↦ ?_
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hp hy
    rw [min_eq_left hT.le, max_eq_right hT.le] at hy'
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact ⟨div_pos hy'.1 hT, (div_lt_one hT).mpr hy'.2⟩
  · rw [uIcc_of_le zero_le_one] at hcd
    have hsub : Icc (T * c) (T * d) ⊆ uIcc 0 T := by
      rw [uIcc_of_le hT.le]
      intro t ht
      have hle : T * c ≤ T * d := ht.1.trans ht.2
      have hcd_le : c ≤ d := le_of_mul_le_mul_left hle hT
      have hc0 : 0 ≤ c := (hcd ⟨le_rfl, hcd_le⟩).1
      have hd1 : d ≤ 1 := (hcd ⟨hcd_le, le_rfl⟩).2
      exact ⟨ht.1.trans' (mul_nonneg hT.le hc0), ht.2.trans (mul_le_of_le_one_right hT.le hd1)⟩
    have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (T * c) (T * d)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxp hx
      exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxp))
        ⟨(lt_div_iff₀ hT).mpr (by linarith [hx.1]),
          (div_lt_iff₀ hT).mpr (by linarith [hx.2])⟩
    exact (hC1 (T * c) (T * d) hsub hdisj').comp
      (contDiff_const.mul contDiff_id).contDiffOn fun u hu ↦
        ⟨mul_le_mul_of_nonneg_left hu.1 hT.le, mul_le_mul_of_nonneg_left hu.2 hT.le⟩

private lemma isPiecewiseC1On_comp_double_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) :
    TauCeti.IsPiecewiseC1On (fun t ↦ γ (2 * t)) 0 (1 / 2) := by
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  have hcont : ContinuousOn (fun t : ℝ ↦ γ (2 * t)) (uIcc 0 (1 / 2)) :=
    hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont (p.image (· / 2)) ?_ fun c d hcd hdisj ↦ ?_
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hp hy
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hy' ⊢
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  · rw [uIcc_of_le (by norm_num)] at hcd
    have hsub : Icc (2 * c) (2 * d) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hc0 : 0 ≤ c := (hcd ⟨le_rfl, by linarith [ht.1, ht.2]⟩).1
      have hd1 : d ≤ 1 / 2 := (hcd ⟨by linarith [ht.1, ht.2], le_rfl⟩).2
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (2 * c) (2 * d)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxp hx
      exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxp))
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hC1 (2 * c) (2 * d) hsub hdisj').comp
      (contDiff_const.mul contDiff_id).contDiffOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma isPiecewiseC1On_comp_double_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) :
    TauCeti.IsPiecewiseC1On (fun t ↦ γ (2 * t - 1)) (1 / 2) 1 := by
  have hshift := (isPiecewiseC1On_comp_double_left hγ).comp_add_const (-1 / 2)
  have heq : (fun t : ℝ ↦ γ (2 * (t + -1 / 2))) = fun t ↦ γ (2 * t - 1) := by
    ext t; congr 1; ring
  have ha : (0 : ℝ) - -1 / 2 = 1 / 2 := by norm_num
  have hb : (1 / 2 : ℝ) - -1 / 2 = 1 := by norm_num
  rwa [heq, ha, hb] at hshift

private lemma quasihyperbolicLength_mono_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s₁ s₂ : Set E} (hs₁ : IsOpen s₁) (hne₁ : s₁ᶜ.Nonempty)
    (hs₂ : IsOpen s₂) (hne₂ : s₂ᶜ.Nonempty)
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmem₁ : ∀ t ∈ Icc a b, γ t ∈ s₁) (hmem₂ : ∀ t ∈ Icc a b, γ t ∈ s₂)
    {c : ℝ} (hdens : ∀ z ∈ γ '' Icc a b,
      c * quasihyperbolicDensity s₁ z ≤ quasihyperbolicDensity s₂ z) :
    c * quasihyperbolicLength s₁ γ a b ≤ quasihyperbolicLength s₂ γ a b := by
  have hint₁ : IntervalIntegrable
      (fun t ↦ quasihyperbolicDensity s₁ (γ t) * ‖deriv γ t‖) volume a b :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs₁ hne₁ hγ
      (uIcc_of_le hab ▸ hmem₁)
  have hint₂ : IntervalIntegrable
      (fun t ↦ quasihyperbolicDensity s₂ (γ t) * ‖deriv γ t‖) volume a b :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs₂ hne₂ hγ
      (uIcc_of_le hab ▸ hmem₂)
  rw [quasihyperbolicLength_def, quasihyperbolicLength_def,
    TauCeti.densityLength_eq_intervalIntegral _ _ hab,
    TauCeti.densityLength_eq_intervalIntegral _ _ hab,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hint₁.const_mul c) hint₂ fun t ht ↦ ?_
  have h1 := hdens (γ t) ⟨t, ht, rfl⟩
  calc c * (quasihyperbolicDensity s₁ (γ t) * ‖deriv γ t‖)
      = (c * quasihyperbolicDensity s₁ (γ t)) * ‖deriv γ t‖ := by ring
    _ ≤ quasihyperbolicDensity s₂ (γ t) * ‖deriv γ t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private lemma exists_piecewiseC1_of_quasihyperbolicDist_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (hconn : IsConnected s) (hne : sᶜ.Nonempty)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {M : ℝ} (hM : quasihyperbolicDist s x y < M) :
    ∃ γ : ℝ → E, γ 0 = x ∧ γ 1 = y ∧ TauCeti.IsPiecewiseC1On γ 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) ∧ quasihyperbolicLength s γ 0 1 < M := by
  have hfin : quasihyperbolicEDist s x y < ⊤ := quasihyperbolicEDist_lt_top hs hconn hne hx hy
  have hlt_enn : quasihyperbolicEDist s x y < ENNReal.ofReal M := by
    by_contra hge
    rw [not_lt] at hge
    have hle := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hge
    rw [← quasihyperbolicDist_def] at hle
    exact hM.not_ge hle
  rw [quasihyperbolicEDist_def] at hlt_enn
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt_enn
  obtain ⟨h0, hγ⟩ := iInf_lt_iff.mp hγ
  obtain ⟨h1, hγ⟩ := iInf_lt_iff.mp hγ
  obtain ⟨hpc1, hγ⟩ := iInf_lt_iff.mp hγ
  obtain ⟨hmem, hlen_lt⟩ := iInf_lt_iff.mp hγ
  refine ⟨γ, h0, h1, hpc1, hmem, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (quasihyperbolicLength_nonneg s γ 0 1)).mp hlen_lt

private lemma quasihyperbolicLength_concat_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {γ₁ γ₂ : ℝ → E} {x y z : E}
    (h₁0 : γ₁ 0 = x) (h₁1 : γ₁ 1 = y) (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ 0 1)
    (hmem₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ s)
    (h₂0 : γ₂ 0 = y) (h₂1 : γ₂ 1 = z) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ 0 1)
    (hmem₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ s) :
    ∃ γ : ℝ → E, γ 0 = x ∧ γ 1 = z ∧ TauCeti.IsPiecewiseC1On γ 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t = γ₂ u) ∧
      quasihyperbolicLength s γ 0 1 ≤
        quasihyperbolicLength s γ₁ 0 1 + quasihyperbolicLength s γ₂ 0 1 := by
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ : TauCeti.IsPiecewiseC1On γ 0 1 := by
    refine (isPiecewiseC1On_comp_double_left hγ₁).if_le
      (isPiecewiseC1On_comp_double_right hγ₂) (by norm_num) (by norm_num) ?_
    simp [h₁1, h₂0]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    by_cases h : t ≤ 1 / 2
    · rw [show γ t = γ₁ (2 * t) from by dsimp [γ]; split_ifs; rfl]
      exact hmem₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · rw [show γ t = γ₂ (2 * t - 1) from by dsimp [γ]; split_ifs; rfl]
      exact hmem₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  have hfrom : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t = γ₂ u := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp [γ]; split_ifs with h
      · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, h₁1, h₂0]
      · norm_num at h
    · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
      dsimp [γ]; split_ifs with h
      · linarith
      · congr 1; ring
  have hint : IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖)
      volume 0 1 :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hs hne hγ
      (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
  have hadd : quasihyperbolicLength s γ 0 (1 / 2) + quasihyperbolicLength s γ (1 / 2) 1 =
      quasihyperbolicLength s γ 0 1 :=
    quasihyperbolicLength_add (by rw [uIcc_of_le (zero_le_one' ℝ)]; constructor <;> norm_num) hint
  have hleft : quasihyperbolicLength s γ 0 (1 / 2) = quasihyperbolicLength s γ₁ 0 1 := by
    rw [quasihyperbolicLength_def,
      ← TauCeti.densityLength_congr (δ := fun t ↦ γ₁ (2 * t)) (γ := γ) fun t ht ↦ by
        rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        dsimp [γ]; split_ifs with h
        · rfl
        · exact absurd ht.2.le h]
    have hcomp : (fun t ↦ γ₁ (2 * t)) = fun t ↦ γ₁ (2 * t + 0) := by simp
    rw [hcomp, ← quasihyperbolicLength_def, quasihyperbolicLength_comp_mul_add]
    norm_num
  have hright : quasihyperbolicLength s γ (1 / 2) 1 = quasihyperbolicLength s γ₂ 0 1 := by
    rw [quasihyperbolicLength_def,
      ← TauCeti.densityLength_congr (δ := fun t ↦ γ₂ (2 * t - 1)) (γ := γ) fun t ht ↦ by
        rw [uIoo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        dsimp [γ]; split_ifs with h
        · exact absurd ht.1 (not_lt.mpr h)
        · rfl]
    have hcomp : (fun t ↦ γ₂ (2 * t - 1)) = fun t ↦ γ₂ (2 * t + (-1)) := by
      ext t; ring_nf
    rw [hcomp, ← quasihyperbolicLength_def, quasihyperbolicLength_comp_mul_add]
    norm_num
  refine ⟨γ, by simp [γ, h₁0], ?_, hγ, hmem, hfrom, by linarith⟩
  dsimp [γ]; split_ifs with h
  · norm_num at h
  · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, h₂1]

private lemma stay_in_openBall_of_quasihyperbolicLength_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Vj : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hVo : IsOpen Vj) (hVne : Vjᶜ.Nonempty) {a : E} (ha : a ∈ Ω)
    {Rstar η : ℝ} (hRstar : 0 < Rstar) (hη1 : η < 1)
    (hratio : ∀ z ∈ Ω, quasihyperbolicDist Ω a z ≤ Rstar →
      1 - η ≤ boundaryDist Ω z / boundaryDist Vj z)
    {σ : ℝ → E} (hσ0 : σ 0 = a) (hσ : TauCeti.IsPiecewiseC1On σ 0 1)
    (hσ_mem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vj)
    (hlen : quasihyperbolicLength Vj σ 0 1 < (1 - η) * Rstar) :
    ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω ∧ quasihyperbolicDist Ω a (σ t) < Rstar := by
  let instΩ := quasihyperbolicMetricSpace hΩo hΩc hΩne
  let Ustar : Set E := Subtype.val '' (@Metric.ball Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ Rstar)
  let Kstar : Set E :=
    Subtype.val '' (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ Rstar)
  have hU_iff : ∀ z, z ∈ Ustar ↔ ∃ hz : z ∈ Ω, quasihyperbolicDist Ω a z < Rstar := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [@Metric.mem_ball Ω instΩ.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hw
      exact ⟨w.property, hw⟩
    · rintro ⟨hz, hlt⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      rw [@Metric.mem_ball Ω instΩ.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm]
      exact hlt
  have hK_iff : ∀ z, z ∈ Kstar ↔ ∃ hz : z ∈ Ω, quasihyperbolicDist Ω a z ≤ Rstar := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hw
      exact ⟨w.property, hw⟩
    · rintro ⟨hz, hle⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm]
      exact hle
  have hUK : Ustar ⊆ Kstar := fun z hz ↦ by
    obtain ⟨hzΩ, hlt⟩ := (hU_iff z).mp hz
    exact (hK_iff z).mpr ⟨hzΩ, hlt.le⟩
  have hU_open : IsOpen Ustar := by
    have hball_open : IsOpen (@Metric.ball Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ Rstar) :=
      @Metric.isOpen_ball Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ Rstar
    exact hΩo.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hball_open
  have hK_closed : IsClosed Kstar := by
    have hproper : @ProperSpace Ω instΩ.toPseudoMetricSpace :=
      properSpace_quasihyperbolicMetricSpace hΩo hΩc hΩne
    have hball_comp :
        IsCompact (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ Rstar) :=
      @isCompact_closedBall Ω instΩ.toPseudoMetricSpace hproper ⟨a, ha⟩ Rstar
    exact (hball_comp.image continuous_subtypeVal).isClosed
  by_contra hnot
  push Not at hnot
  let Sbad : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | σ t ∉ Ustar}
  have hS_ne : Sbad.Nonempty := by
    obtain ⟨t, ht, hbad⟩ := hnot
    refine ⟨t, ht, fun htU ↦ ?_⟩
    obtain ⟨htΩ, hlt⟩ := (hU_iff (σ t)).mp htU
    exact (hbad htΩ).not_gt hlt
  have hS_closed : IsClosed Sbad := by
    have hcont : ContinuousOn σ (Icc 0 1) := uIcc_of_le (zero_le_one' ℝ) ▸ hσ.continuousOn
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hU_open.isClosed_compl
  have hS_bdd : BddBelow Sbad := ⟨0, fun _ ht ↦ ht.1.1⟩
  let tstar : ℝ := sInf Sbad
  have htstar_mem : tstar ∈ Sbad := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_Icc : tstar ∈ Icc (0 : ℝ) 1 := htstar_mem.1
  have htstar_notU : σ tstar ∉ Ustar := htstar_mem.2
  have h0_notS : (0 : ℝ) ∉ Sbad := fun h0 ↦
    h0.2 ((hU_iff (σ 0)).mpr
      ⟨hσ0.symm ▸ ha, by rw [hσ0, quasihyperbolicDist_self]; exact hRstar⟩)
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne htstar_Icc.1 fun h0 ↦ h0_notS (h0 ▸ htstar_mem)
  have hIco_K : ∀ t ∈ Ico (0 : ℝ) tstar, σ t ∈ Kstar := fun t ht ↦ by
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
    have ht_notS : t ∉ Sbad := fun hS ↦ (csInf_le hS_bdd hS).not_gt ht.2
    have htU : σ t ∈ Ustar := by
      by_contra hno
      exact ht_notS ⟨ht_Icc, hno⟩
    exact hUK htU
  have htstar_K : σ tstar ∈ Kstar := by
    have hsub_t : Icc (0 : ℝ) tstar ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right htstar_Icc.2
    have hcont_t : ContinuousOn σ (Icc 0 tstar) :=
      (uIcc_of_le (zero_le_one' ℝ) ▸ hσ.continuousOn).mono hsub_t
    have hcl : IsClosed {t ∈ Icc (0 : ℝ) tstar | σ t ∈ Kstar} :=
      hcont_t.preimage_isClosed_of_isClosed isClosed_Icc hK_closed
    have hIco_sub : Ico (0 : ℝ) tstar ⊆ {t ∈ Icc (0 : ℝ) tstar | σ t ∈ Kstar} :=
      fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, hIco_K t ht⟩
    have ht_mem_cl : tstar ∈ closure (Ico (0 : ℝ) tstar) := by
      rw [closure_Ico htstar_pos.ne]
      exact right_mem_Icc.mpr htstar_Icc.1
    exact (hcl.closure_subset_iff.mpr hIco_sub ht_mem_cl).2
  obtain ⟨htstar_Ω, htstar_le⟩ := (hK_iff (σ tstar)).mp htstar_K
  have htstar_eq : quasihyperbolicDist Ω a (σ tstar) = Rstar := by
    refine le_antisymm htstar_le ?_
    by_contra hlt
    rw [not_le] at hlt
    exact htstar_notU ((hU_iff (σ tstar)).mpr ⟨htstar_Ω, hlt⟩)
  have hIcc_K : ∀ t ∈ Icc (0 : ℝ) tstar, σ t ∈ Kstar := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact htstar_K
    · exact hIco_K t ⟨ht.1, hlt⟩
  have hIcc_Ω : ∀ t ∈ Icc (0 : ℝ) tstar, σ t ∈ Ω := fun t ht ↦
    ((hK_iff (σ t)).mp (hIcc_K t ht)).1
  have hIcc_V : ∀ t ∈ Icc (0 : ℝ) tstar, σ t ∈ Vj := fun t ht ↦
    hσ_mem t ⟨ht.1, ht.2.trans htstar_Icc.2⟩
  let τ : ℝ → E := fun u ↦ σ (tstar * u)
  have hσ_sub : TauCeti.IsPiecewiseC1On σ 0 tstar :=
    hσ.mono (by
      rw [uIcc_of_le htstar_pos.le, uIcc_of_le (zero_le_one' ℝ)]
      exact Icc_subset_Icc_right htstar_Icc.2)
  have hτ : TauCeti.IsPiecewiseC1On τ 0 1 := isPiecewiseC1On_comp_mul_pos htstar_pos hσ_sub
  have hτ_mem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Ω := fun u hu ↦
    hIcc_Ω (tstar * u)
      ⟨mul_nonneg htstar_pos.le hu.1, mul_le_of_le_one_right htstar_pos.le hu.2⟩
  have hR_le_len : Rstar ≤ quasihyperbolicLength Ω σ 0 tstar := by
    calc Rstar = quasihyperbolicDist Ω a (σ tstar) := htstar_eq.symm
      _ ≤ quasihyperbolicLength Ω τ 0 1 :=
          quasihyperbolicDist_le_quasihyperbolicLength (by simp [τ, hσ0])
            (by simp [τ]) hτ hτ_mem
      _ = quasihyperbolicLength Ω σ 0 tstar := by
          have hτ_eq : τ = fun u ↦ σ (tstar * u + 0) := by ext u; simp [τ]
          rw [hτ_eq, quasihyperbolicLength_comp_mul_add]
          simp
  have hmono_len : (1 - η) * quasihyperbolicLength Ω σ 0 tstar ≤
      quasihyperbolicLength Vj σ 0 tstar := by
    refine quasihyperbolicLength_mono_on hΩo hΩne hVo hVne htstar_pos.le hσ_sub
      hIcc_Ω hIcc_V fun z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨hzΩ, hz_le⟩ := (hK_iff (σ t)).mp (hIcc_K t ht)
    have hbd_pos : 0 < boundaryDist Ω (σ t) := boundaryDist_pos_of_isOpen hΩo hΩne hzΩ
    have hr := hratio (σ t) hzΩ hz_le
    rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def]
    calc (1 - η) * (boundaryDist Ω (σ t))⁻¹
        ≤ (boundaryDist Ω (σ t) / boundaryDist Vj (σ t)) * (boundaryDist Ω (σ t))⁻¹ :=
          mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hbd_pos.le)
      _ = (boundaryDist Vj (σ t))⁻¹ := by field_simp [hbd_pos.ne']
  have hint_V : IntervalIntegrable (fun t ↦ quasihyperbolicDensity Vj (σ t) * ‖deriv σ t‖)
      volume 0 1 :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hVo hVne hσ
      (uIcc_of_le (zero_le_one' ℝ) ▸ hσ_mem)
  have hadd_V : quasihyperbolicLength Vj σ 0 tstar + quasihyperbolicLength Vj σ tstar 1 =
      quasihyperbolicLength Vj σ 0 1 :=
    quasihyperbolicLength_add (uIcc_of_le (zero_le_one' ℝ) ▸ htstar_Icc) hint_V
  have hlen_V_le : quasihyperbolicLength Vj σ 0 tstar ≤ quasihyperbolicLength Vj σ 0 1 := by
    linarith [quasihyperbolicLength_nonneg Vj σ tstar 1]
  have hcontra : (1 - η) * Rstar ≤ quasihyperbolicLength Vj σ 0 1 := by
    calc (1 - η) * Rstar ≤ (1 - η) * quasihyperbolicLength Ω σ 0 tstar :=
          mul_le_mul_of_nonneg_left hR_le_len (sub_nonneg.mpr hη1.le)
      _ ≤ quasihyperbolicLength Vj σ 0 tstar := hmono_len
      _ ≤ quasihyperbolicLength Vj σ 0 1 := hlen_V_le
  exact hcontra.not_gt hlen

private lemma quasihyperbolicDist_le_mul_of_ratio {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {Ω Vj : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hVo : IsOpen Vj) (hVne : Vjᶜ.Nonempty) {a : E} (ha : a ∈ Ω)
    {Rstar η : ℝ} (hη : 0 ≤ η)
    (hsub : ∀ z ∈ Ω, quasihyperbolicDist Ω a z ≤ Rstar → z ∈ Vj)
    (hratio_le : ∀ z ∈ Ω, quasihyperbolicDist Ω a z ≤ Rstar →
      boundaryDist Ω z / boundaryDist Vj z ≤ 1 + η)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hball : quasihyperbolicDist Ω a x + quasihyperbolicDist Ω x y + 1 ≤ Rstar) :
    quasihyperbolicDist Vj x y ≤ (1 + η) * quasihyperbolicDist Ω x y := by
  have hle_delta : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      quasihyperbolicDist Vj x y ≤ (1 + η) * (quasihyperbolicDist Ω x y + δ) := by
    intro δ hδ hδ1
    obtain ⟨γ, h0, h1, hγ, hmem, hlen_lt⟩ := exists_piecewiseC1_of_quasihyperbolicDist_lt
      hΩo hΩc hΩne hx hy (lt_add_of_pos_right _ hδ)
    have hγ_le_R : ∀ t ∈ Icc (0 : ℝ) 1, quasihyperbolicDist Ω a (γ t) ≤ Rstar := by
      intro t ht
      have hxt : quasihyperbolicDist Ω x (γ t) ≤ quasihyperbolicLength Ω γ 0 1 := by
        rcases ht.1.eq_or_lt with rfl | ht0
        · rw [h0, quasihyperbolicDist_self]
          exact quasihyperbolicLength_nonneg Ω γ 0 1
        · let τ : ℝ → E := fun u ↦ γ (t * u)
          have hγt : TauCeti.IsPiecewiseC1On γ 0 t :=
            hγ.mono (by
              rw [uIcc_of_le ht0.le, uIcc_of_le (zero_le_one' ℝ)]
              exact Icc_subset_Icc_right ht.2)
          have hτ : TauCeti.IsPiecewiseC1On τ 0 1 := isPiecewiseC1On_comp_mul_pos ht0 hγt
          have hτ_mem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Ω := fun u hu ↦
            hmem (t * u) ⟨mul_nonneg ht0.le hu.1,
              (mul_le_of_le_one_right ht0.le hu.2).trans ht.2⟩
          have hlen_τ : quasihyperbolicLength Ω τ 0 1 = quasihyperbolicLength Ω γ 0 t := by
            have hτ_eq : τ = fun u ↦ γ (t * u + 0) := by ext u; simp [τ]
            rw [hτ_eq, quasihyperbolicLength_comp_mul_add]
            simp
          have hint_Ω :
              IntervalIntegrable (fun u ↦ quasihyperbolicDensity Ω (γ u) * ‖deriv γ u‖)
                volume 0 1 :=
            intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩo hΩne hγ
              (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
          have hadd_Ω : quasihyperbolicLength Ω γ 0 t + quasihyperbolicLength Ω γ t 1 =
              quasihyperbolicLength Ω γ 0 1 :=
            quasihyperbolicLength_add (uIcc_of_le (zero_le_one' ℝ) ▸ ht) hint_Ω
          calc quasihyperbolicDist Ω x (γ t)
              ≤ quasihyperbolicLength Ω τ 0 1 :=
                quasihyperbolicDist_le_quasihyperbolicLength (by simp [τ, h0]) (by simp [τ])
                  hτ hτ_mem
            _ = quasihyperbolicLength Ω γ 0 t := hlen_τ
            _ ≤ quasihyperbolicLength Ω γ 0 1 := by
                linarith [quasihyperbolicLength_nonneg Ω γ t 1]
      calc quasihyperbolicDist Ω a (γ t)
          ≤ quasihyperbolicDist Ω a x + quasihyperbolicDist Ω x (γ t) :=
            quasihyperbolicDist_triangle hΩo hΩc hΩne ha hx (hmem t ht)
        _ ≤ quasihyperbolicDist Ω a x + quasihyperbolicLength Ω γ 0 1 :=
            add_le_add_right hxt _
        _ ≤ quasihyperbolicDist Ω a x + (quasihyperbolicDist Ω x y + δ) :=
            add_le_add_right hlen_lt.le _
        _ ≤ Rstar := by linarith
    have hmem_V : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Vj := fun t ht ↦
      hsub (γ t) (hmem t ht) (hγ_le_R t ht)
    have hmono :
        quasihyperbolicLength Vj γ 0 1 ≤ (1 + η) * quasihyperbolicLength Ω γ 0 1 := by
      have hpos : 0 < 1 + η := by linarith
      have hle' := quasihyperbolicLength_mono_on hVo hVne hΩo hΩne zero_le_one hγ
        hmem_V hmem (c := (1 + η)⁻¹) fun z hz ↦ ?_
      · calc quasihyperbolicLength Vj γ 0 1
            = (1 + η) * ((1 + η)⁻¹ * quasihyperbolicLength Vj γ 0 1) := by
              rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          _ ≤ (1 + η) * quasihyperbolicLength Ω γ 0 1 :=
              mul_le_mul_of_nonneg_left hle' hpos.le
      · obtain ⟨t, ht, rfl⟩ := hz
        have hzΩ := hmem t ht
        have hz_le := hγ_le_R t ht
        have hbdΩ : 0 < boundaryDist Ω (γ t) := boundaryDist_pos_of_isOpen hΩo hΩne hzΩ
        have hr := hratio_le (γ t) hzΩ hz_le
        rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def]
        have hdens :
            (boundaryDist Vj (γ t))⁻¹ ≤ (1 + η) * (boundaryDist Ω (γ t))⁻¹ := by
          calc (boundaryDist Vj (γ t))⁻¹
              = (boundaryDist Ω (γ t) / boundaryDist Vj (γ t)) *
                  (boundaryDist Ω (γ t))⁻¹ := by field_simp [hbdΩ.ne']
            _ ≤ (1 + η) * (boundaryDist Ω (γ t))⁻¹ :=
                mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hbdΩ.le)
        calc (1 + η)⁻¹ * (boundaryDist Vj (γ t))⁻¹
            ≤ (1 + η)⁻¹ * ((1 + η) * (boundaryDist Ω (γ t))⁻¹) :=
              mul_le_mul_of_nonneg_left hdens (inv_nonneg.mpr hpos.le)
          _ = (boundaryDist Ω (γ t))⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    calc quasihyperbolicDist Vj x y
        ≤ quasihyperbolicLength Vj γ 0 1 :=
          quasihyperbolicDist_le_quasihyperbolicLength h0 h1 hγ hmem_V
      _ ≤ (1 + η) * quasihyperbolicLength Ω γ 0 1 := hmono
      _ ≤ (1 + η) * (quasihyperbolicDist Ω x y + δ) :=
          mul_le_mul_of_nonneg_left hlen_lt.le (by linarith)
  by_contra hgt
  rw [not_le] at hgt
  set gap := quasihyperbolicDist Vj x y - (1 + η) * quasihyperbolicDist Ω x y
  have hgap : 0 < gap := sub_pos.mpr hgt
  let δ := min 1 (gap / (2 * (1 + η)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hgap (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hle := hle_delta δ hδ_pos hδ1
  have hδ_bound : (1 + η) * δ ≤ gap / 2 := by
    calc (1 + η) * δ ≤ (1 + η) * (gap / (2 * (1 + η))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = gap / 2 := by
          have hpos : (1 + η) ≠ 0 := by linarith
          field_simp
  linarith

/-- **Pointed Gromov--Hausdorff convergence from boundary-distance ratio convergence**
(Herron--Richard--Snipes 2020, Theorem 4.4): if connected open proper domains $V_j \subsetneq E$ in
a finite-dimensional real normed space eventually contain every closed quasihyperbolic ball $K$ of a
limit domain $\Omega \subsetneq E$ around $a \in \Omega$, and $\delta_\Omega / \delta_{V_j} \to 1$
uniformly on each $K$, then $(V_j, k_{V_j}; p_j) \xrightarrow{\mathrm{pGH}} (\Omega, k_\Omega; a)$
for any basepoint sequence $p_j \in V_j$ eventually equal to $a$. -/
theorem tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    {V : ℕ → Set E} (hVo : ∀ j, IsOpen (V j)) (hVc : ∀ j, IsConnected (V j))
    (hVne : ∀ j, (V j)ᶜ.Nonempty)
    {a : E} (ha : a ∈ Ω)
    {p : ∀ j, V j} (hp : ∀ᶠ j in atTop, (p j).val = a)
    (hK_sub : ∀ R : ℝ, 0 < R →
      ∀ᶠ j in atTop, ∀ x ∈ Ω, quasihyperbolicDist Ω a x ≤ R → x ∈ V j)
    (hK_ratio : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun j x ↦ boundaryDist Ω x / boundaryDist (V j) x)
        (fun _ ↦ 1) atTop {x ∈ Ω | quasihyperbolicDist Ω a x ≤ R}) :
    @GromovHausdorff.TendstoPointedGH (fun j ↦ V j)
      (fun j ↦ (quasihyperbolicMetricSpace (hVo j) (hVc j) (hVne j)).toPseudoMetricSpace)
      p Ω (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ := by
  classical
  let instΩ := quasihyperbolicMetricSpace hΩo hΩc hΩne
  rw [@GromovHausdorff.tendstoPointedGH_iff (fun j ↦ V j)
    (fun j ↦ (quasihyperbolicMetricSpace (hVo j) (hVc j) (hVne j)).toPseudoMetricSpace) p
    Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩]
  intro R hR ε hε
  let η : ℝ := min (1 / 4) (ε / (8 * R))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt_half : η < 1 / 2 := hη_le_quarter.trans_lt (by norm_num)
  have hη_lt_one : η < 1 := hη_lt_half.trans (by norm_num)
  have hη_le_eps : η ≤ ε / (8 * R) := min_le_right _ _
  have h1m_half : (1 / 2 : ℝ) < 1 - η := by linarith
  have h_eps1 : η / (1 - η) * (2 * R) < ε := by
    have h1 : η / (1 - η) ≤ η / (1 / 2) :=
      div_le_div_of_nonneg_left hη_pos.le (by norm_num) h1m_half.le
    calc η / (1 - η) * (2 * R)
        ≤ (η / (1 / 2)) * (2 * R) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * R * η := by ring
      _ ≤ 4 * R * (ε / (8 * R)) := mul_le_mul_of_nonneg_left hη_le_eps (by positivity)
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  have h_eps2 : (1 + η) * (R - ε) ≤ R := by
    have hRη : R * η ≤ ε / 8 := by
      calc R * η ≤ R * (ε / (8 * R)) := mul_le_mul_of_nonneg_left hη_le_eps hR.le
        _ = ε / 8 := by field_simp
    nlinarith
  let Rstar : ℝ := 6 * R + 4
  have hRstar : 0 < Rstar := by positivity
  have h3R2_lt : 3 * R + 2 < (1 - η) * Rstar := by
    dsimp [Rstar]
    nlinarith
  have hev_sub := hK_sub Rstar hRstar
  have hev_ratio := (Metric.tendstoUniformlyOn_iff.mp (hK_ratio Rstar hRstar)) η hη_pos
  filter_upwards [hp, hev_sub, hev_ratio] with j hpj hj_sub hj_ratio
  let instVj := quasihyperbolicMetricSpace (hVo j) (hVc j) (hVne j)
  have hj_ratio_bounds : ∀ z ∈ Ω, quasihyperbolicDist Ω a z ≤ Rstar →
      1 - η ≤ boundaryDist Ω z / boundaryDist (V j) z ∧
      boundaryDist Ω z / boundaryDist (V j) z ≤ 1 + η := fun z hzΩ hz_le ↦ by
    have hdist := hj_ratio z ⟨hzΩ, hz_le⟩
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith, by linarith⟩
  let f : V j → Ω := fun x ↦ if hx : x.val ∈ Ω then ⟨x.val, hx⟩ else ⟨a, ha⟩
  refine ⟨f, ?_⟩
  rw [@GromovHausdorff.isPointedGHApprox_iff (V j) Ω instVj.toPseudoMetricSpace
    instΩ.toPseudoMetricSpace]
  have haVj : a ∈ V j := hj_sub a ha (by simpa using hRstar.le)
  have hball_in_K : ∀ x : V j,
      @Dist.dist (V j) instVj.toDist x (p j) ≤ R →
      x.val ∈ Ω ∧ quasihyperbolicDist Ω a x.val < Rstar := by
    intro x hx
    rw [quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm] at hx
    obtain ⟨σ, h0, h1, hσ, hmem, hlen⟩ := exists_piecewiseC1_of_quasihyperbolicDist_lt
      (hVo j) (hVc j) (hVne j) haVj x.property (lt_of_le_of_lt hx (by linarith : R < 3 * R + 2))
    have hstay := stay_in_openBall_of_quasihyperbolicLength_lt hΩo hΩc hΩne (hVo j) (hVne j)
      ha hRstar hη_lt_one (fun z hzΩ hz_le ↦ (hj_ratio_bounds z hzΩ hz_le).1)
      h0 hσ hmem (hlen.trans h3R2_lt)
    simpa [h1] using hstay 1 (right_mem_Icc.mpr zero_le_one)
  have hlower_on_ball : ∀ x y : V j,
      @Dist.dist (V j) instVj.toDist x (p j) ≤ R →
      @Dist.dist (V j) instVj.toDist y (p j) ≤ R →
      (1 - η) * quasihyperbolicDist Ω x.val y.val ≤ quasihyperbolicDist (V j) x.val y.val := by
    intro x y hxR hyR
    obtain ⟨hxΩ, _⟩ := hball_in_K x hxR
    obtain ⟨hyΩ, _⟩ := hball_in_K y hyR
    have hx_le_R : quasihyperbolicDist (V j) a x.val ≤ R := by
      simpa [quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm] using hxR
    have hy_le_R : quasihyperbolicDist (V j) a y.val ≤ R := by
      simpa [quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm] using hyR
    have hle_delta : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        (1 - η) * quasihyperbolicDist Ω x.val y.val ≤
            quasihyperbolicDist (V j) x.val y.val + δ := by
      intro δ hδ hδ_half
      obtain ⟨σx, hx0, hx1, hσx, hmemx, hlenx⟩ := exists_piecewiseC1_of_quasihyperbolicDist_lt
        (hVo j) (hVc j) (hVne j) haVj x.property (lt_of_le_of_lt hx_le_R (by norm_num : R < R +
            1 / 2))
      obtain ⟨τ, hτ0, hτ1, hτ, hmemτ, hlenτ⟩ :=
        exists_piecewiseC1_of_quasihyperbolicDist_lt
          (hVo j) (hVc j) (hVne j) x.property y.property (lt_add_of_pos_right _ hδ)
      obtain ⟨σ, hσ0, _, hσ, hmemσ, hfromσ, hlenσ⟩ := quasihyperbolicLength_concat_le
        (hVo j) (hVne j) hx0 hx1 hσx hmemx hτ0 hτ1 hτ hmemτ
      have hxy_V : quasihyperbolicDist (V j) x.val y.val ≤ 2 * R := by
        calc quasihyperbolicDist (V j) x.val y.val
            ≤ quasihyperbolicDist (V j) x.val a + quasihyperbolicDist (V j) a y.val :=
              quasihyperbolicDist_triangle (hVo j) (hVc j) (hVne j) x.property haVj y.property
          _ = quasihyperbolicDist (V j) a x.val + quasihyperbolicDist (V j) a y.val := by
              rw [quasihyperbolicDist_comm]
          _ ≤ R + R := add_le_add hx_le_R hy_le_R
          _ = 2 * R := by ring
      have hlenσ_lt : quasihyperbolicLength (V j) σ 0 1 < (1 - η) * Rstar := by
        calc quasihyperbolicLength (V j) σ 0 1
            ≤ quasihyperbolicLength (V j) σx 0 1 + quasihyperbolicLength (V j) τ 0 1 := hlenσ
          _ < (R + 1 / 2) + (quasihyperbolicDist (V j) x.val y.val + δ) :=
              add_lt_add hlenx hlenτ
          _ ≤ (R + 1 / 2) + (2 * R + 1 / 2) := by linarith
          _ < 3 * R + 2 := by linarith
          _ < (1 - η) * Rstar := h3R2_lt
      have hstay := stay_in_openBall_of_quasihyperbolicLength_lt hΩo hΩc hΩne (hVo j) (hVne j)
        ha hRstar hη_lt_one (fun z hzΩ hz_le ↦ (hj_ratio_bounds z hzΩ hz_le).1)
        hσ0 hσ hmemσ hlenσ_lt
      have hτ_K :
          ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Ω ∧ quasihyperbolicDist Ω a (τ u) ≤ Rstar := by
        intro u hu
        obtain ⟨t, ht, htu⟩ := hfromσ u hu
        have hs := hstay t ht
        rw [htu] at hs
        exact ⟨hs.1, hs.2.le⟩
      have hmono : (1 - η) * quasihyperbolicLength Ω τ 0 1 ≤
          quasihyperbolicLength (V j) τ 0 1 := by
        refine quasihyperbolicLength_mono_on hΩo hΩne (hVo j) (hVne j) zero_le_one hτ
          (fun u hu ↦ (hτ_K u hu).1) hmemτ fun z hz ↦ ?_
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨hzΩ, hz_le⟩ := hτ_K u hu
        have hbdΩ : 0 < boundaryDist Ω (τ u) := boundaryDist_pos_of_isOpen hΩo hΩne hzΩ
        have hr := (hj_ratio_bounds (τ u) hzΩ hz_le).1
        rw [quasihyperbolicDensity_def, quasihyperbolicDensity_def]
        calc (1 - η) * (boundaryDist Ω (τ u))⁻¹
            ≤ (boundaryDist Ω (τ u) / boundaryDist (V j) (τ u)) *
                (boundaryDist Ω (τ u))⁻¹ :=
              mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hbdΩ.le)
          _ = (boundaryDist (V j) (τ u))⁻¹ := by field_simp [hbdΩ.ne']
      have hlt : (1 - η) * quasihyperbolicDist Ω x.val y.val <
          quasihyperbolicDist (V j) x.val y.val + δ :=
        calc (1 - η) * quasihyperbolicDist Ω x.val y.val
            ≤ (1 - η) * quasihyperbolicLength Ω τ 0 1 :=
              mul_le_mul_of_nonneg_left
                (quasihyperbolicDist_le_quasihyperbolicLength hτ0 hτ1 hτ
                  fun u hu ↦ (hτ_K u hu).1)
                (sub_nonneg.mpr hη_lt_one.le)
          _ ≤ quasihyperbolicLength (V j) τ 0 1 := hmono
          _ < quasihyperbolicDist (V j) x.val y.val + δ := hlenτ
      exact hlt.le
    by_contra hgt
    rw [not_le] at hgt
    set gap := (1 - η) * quasihyperbolicDist Ω x.val y.val - quasihyperbolicDist (V j) x.val y.val
    have hgap : 0 < gap := sub_pos.mpr hgt
    have hle := hle_delta (min (1 / 2) (gap / 2)) (lt_min (by norm_num) (half_pos hgap))
      (min_le_left _ _)
    linarith [min_le_right (1 / 2) (gap / 2)]
  refine ⟨?_, ?_, ?_⟩
  · have hfp : (f (p j)).val = a := by
      have hpΩ : (p j).val ∈ Ω := hpj.symm ▸ ha
      simp only [f, dite_eq_left hpΩ, hpj]
    exact Subtype.ext hfp
  · intro x hxR y hyR
    have hx_le_R : quasihyperbolicDist (V j) a x.val ≤ R := by
      simpa [quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm] using hxR
    have hy_le_R : quasihyperbolicDist (V j) a y.val ≤ R := by
      simpa [quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm] using hyR
    have hpR : @Dist.dist (V j) instVj.toDist (p j) (p j) ≤ R := by
      rw [quasihyperbolicMetricSpace_dist, quasihyperbolicDist_self]
      exact hR.le
    obtain ⟨hxΩ, _⟩ := hball_in_K x hxR
    obtain ⟨hyΩ, _⟩ := hball_in_K y hyR
    have hlow := hlower_on_ball x y hxR hyR
    have hax_low : (1 - η) * quasihyperbolicDist Ω a x.val ≤ quasihyperbolicDist (V j) a x.val := by
      simpa [hpj] using hlower_on_ball (p j) x hpR hxR
    have hay_low : (1 - η) * quasihyperbolicDist Ω a y.val ≤ quasihyperbolicDist (V j) a y.val := by
      simpa [hpj] using hlower_on_ball (p j) y hpR hyR
    have hax_2R : quasihyperbolicDist Ω a x.val ≤ 2 * R := by nlinarith
    have hay_2R : quasihyperbolicDist Ω a y.val ≤ 2 * R := by nlinarith
    have hxy_4R : quasihyperbolicDist Ω x.val y.val ≤ 4 * R := by
      calc quasihyperbolicDist Ω x.val y.val
          ≤ quasihyperbolicDist Ω x.val a + quasihyperbolicDist Ω a y.val :=
            quasihyperbolicDist_triangle hΩo hΩc hΩne hxΩ ha hyΩ
        _ = quasihyperbolicDist Ω a x.val + quasihyperbolicDist Ω a y.val := by
            rw [quasihyperbolicDist_comm]
        _ ≤ 2 * R + 2 * R := add_le_add hax_2R hay_2R
        _ = 4 * R := by ring
    have hup : quasihyperbolicDist (V j) x.val y.val ≤
        (1 + η) * quasihyperbolicDist Ω x.val y.val :=
      quasihyperbolicDist_le_mul_of_ratio hΩo hΩc hΩne (hVo j) (hVne j) ha hη_pos.le hj_sub
        (fun z hzΩ hz_le ↦ (hj_ratio_bounds z hzΩ hz_le).2) hxΩ hyΩ
        (by dsimp [Rstar]; linarith)
    have hfx : f x = ⟨x.val, hxΩ⟩ := dite_eq_left hxΩ
    have hfy : f y = ⟨y.val, hyΩ⟩ := dite_eq_left hyΩ
    rw [hfx, hfy, quasihyperbolicMetricSpace_dist, quasihyperbolicMetricSpace_dist]
    have hxy_V : quasihyperbolicDist (V j) x.val y.val ≤ 2 * R := by
      calc quasihyperbolicDist (V j) x.val y.val
          ≤ quasihyperbolicDist (V j) x.val a + quasihyperbolicDist (V j) a y.val :=
            quasihyperbolicDist_triangle (hVo j) (hVc j) (hVne j) x.property haVj y.property
        _ = quasihyperbolicDist (V j) a x.val + quasihyperbolicDist (V j) a y.val := by
            rw [quasihyperbolicDist_comm]
        _ ≤ R + R := add_le_add hx_le_R hy_le_R
        _ = 2 * R := by ring
    have hdiff_le : |quasihyperbolicDist Ω x.val y.val - quasihyperbolicDist (V j) x.val y.val| ≤
        η * quasihyperbolicDist Ω x.val y.val := by
      rw [abs_le]
      constructor <;> linarith
    have hmul_le : η * quasihyperbolicDist Ω x.val y.val ≤ η / (1 - η) * (2 * R) := by
      have hΩ_le :
          quasihyperbolicDist Ω x.val y.val ≤
              (1 - η)⁻¹ * quasihyperbolicDist (V j) x.val y.val := by
        calc quasihyperbolicDist Ω x.val y.val
            = (1 - η)⁻¹ * ((1 - η) * quasihyperbolicDist Ω x.val y.val) := by
              rw [← mul_assoc, inv_mul_cancel₀ (by linarith : (1 - η) ≠ 0), one_mul]
          _ ≤ (1 - η)⁻¹ * quasihyperbolicDist (V j) x.val y.val :=
              mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (by linarith))
      calc η * quasihyperbolicDist Ω x.val y.val
          ≤ η * ((1 - η)⁻¹ * quasihyperbolicDist (V j) x.val y.val) :=
            mul_le_mul_of_nonneg_left hΩ_le hη_pos.le
        _ = η / (1 - η) * quasihyperbolicDist (V j) x.val y.val := by rw [div_eq_mul_inv, mul_assoc]
        _ ≤ η / (1 - η) * (2 * R) :=
            mul_le_mul_of_nonneg_left hxy_V (div_nonneg hη_pos.le (by linarith))
    exact (hdiff_le.trans hmul_le).trans_lt h_eps1
  · intro z hz
    rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
      quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hz
    have hz_Rstar : quasihyperbolicDist Ω a z.val ≤ Rstar := by
      dsimp [Rstar]; linarith
    have hzVj : z.val ∈ V j := hj_sub z.val z.property hz_Rstar
    have hVz_le : quasihyperbolicDist (V j) a z.val ≤ (1 + η) * quasihyperbolicDist Ω a z.val :=
      quasihyperbolicDist_le_mul_of_ratio hΩo hΩc hΩne (hVo j) (hVne j) ha hη_pos.le hj_sub
        (fun w hwΩ hw_le ↦ (hj_ratio_bounds w hwΩ hw_le).2) ha z.property
        (by rw [quasihyperbolicDist_self, zero_add]; dsimp [Rstar]; linarith)
    refine ⟨⟨z.val, hzVj⟩, ?_, ?_⟩
    · rw [@Metric.mem_closedBall (V j) instVj.toPseudoMetricSpace,
        quasihyperbolicMetricSpace_dist, hpj, quasihyperbolicDist_comm]
      exact hVz_le.trans ((mul_le_mul_of_nonneg_left hz (by linarith)).trans h_eps2)
    · have hfz : f ⟨z.val, hzVj⟩ = z := Subtype.ext (by simp [f, dite_eq_left z.property])
      rw [hfz, @dist_self Ω instΩ.toPseudoMetricSpace]
      exact hε

/-- **Pointed Gromov--Hausdorff convergence from boundary-distance ratio convergence**
(Herron--Richard--Snipes 2020, Theorem 4.4), using canonical `dite` basepoints on $V_j$. -/
theorem tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    {V : ℕ → Set E} (hVo : ∀ j, IsOpen (V j)) (hVc : ∀ j, IsConnected (V j))
    (hVne : ∀ j, (V j)ᶜ.Nonempty)
    {a : E} (ha : a ∈ Ω)
    (hK_sub : ∀ R : ℝ, 0 < R →
      ∀ᶠ j in atTop, ∀ x ∈ Ω, quasihyperbolicDist Ω a x ≤ R → x ∈ V j)
    (hK_ratio : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun j x ↦ boundaryDist Ω x / boundaryDist (V j) x)
        (fun _ ↦ 1) atTop {x ∈ Ω | quasihyperbolicDist Ω a x ≤ R}) :
    @GromovHausdorff.TendstoPointedGH (fun j ↦ V j)
      (fun j ↦ (quasihyperbolicMetricSpace (hVo j) (hVc j) (hVne j)).toPseudoMetricSpace)
      (fun j ↦ @dite (V j) (a ∈ V j) (Classical.propDecidable _)
        (fun h ↦ ⟨a, h⟩) (fun _ ↦ ⟨(hVc j).nonempty.some, (hVc j).nonempty.some_mem⟩))
      Ω (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ := by
  refine tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn'
    hΩo hΩc hΩne hVo hVc hVne ha ?_ hK_sub hK_ratio
  filter_upwards [hK_sub 1 zero_lt_one] with j hj
  have haVj : a ∈ V j := hj a ha (by simp)
  simp [dite_eq_left haVj]

/-- **Pointed Gromov--Hausdorff convergence from uniform boundary-distance convergence**:
if $\delta_{V_j} \to \delta_\Omega$ uniformly on every closed quasihyperbolic ball $K \subseteq
\Omega$ centered at $a \in \Omega$, then eventually $K \subseteq V_j$, $\delta_\Omega /
\delta_{V_j} \to 1$ uniformly on $K$, and $(V_j, k_{V_j}; p_j) \xrightarrow{\mathrm{pGH}}
(\Omega, k_\Omega; a)$ for any basepoints $p_j \in V_j$ eventually equal to $a$. -/
theorem tendstoPointedGH_quasihyperbolic_of_boundaryDist_sub_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    {V : ℕ → Set E} (hVo : ∀ j, IsOpen (V j)) (hVc : ∀ j, IsConnected (V j))
    (hVne : ∀ j, (V j)ᶜ.Nonempty)
    {a : E} (ha : a ∈ Ω)
    {p : ∀ j, V j} (hp : ∀ᶠ j in atTop, (p j).val = a)
    (hK_bd : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun j ↦ boundaryDist (V j)) (boundaryDist Ω) atTop
        {x ∈ Ω | quasihyperbolicDist Ω a x ≤ R}) :
    @GromovHausdorff.TendstoPointedGH (fun j ↦ V j)
      (fun j ↦ (quasihyperbolicMetricSpace (hVo j) (hVc j) (hVne j)).toPseudoMetricSpace)
      p Ω (quasihyperbolicMetricSpace hΩo hΩc hΩne).toPseudoMetricSpace ⟨a, ha⟩ := by
  let instΩ := quasihyperbolicMetricSpace hΩo hΩc hΩne
  have hK_compact : ∀ R : ℝ,
      IsCompact {x ∈ Ω | quasihyperbolicDist Ω a x ≤ R} := fun R ↦ by
    have hproper : @ProperSpace Ω instΩ.toPseudoMetricSpace :=
      properSpace_quasihyperbolicMetricSpace hΩo hΩc hΩne
    have hball_comp : IsCompact (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ R) :=
      @isCompact_closedBall Ω instΩ.toPseudoMetricSpace hproper ⟨a, ha⟩ R
    have himg : Subtype.val '' (@Metric.closedBall Ω instΩ.toPseudoMetricSpace ⟨a, ha⟩ R) =
        {x ∈ Ω | quasihyperbolicDist Ω a x ≤ R} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
          quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hw
        exact ⟨w.property, hw⟩
      · rintro ⟨hz, hle⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        rw [@Metric.mem_closedBall Ω instΩ.toPseudoMetricSpace,
          quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm]
        exact hle
    rw [← himg]
    exact hball_comp.image continuous_subtypeVal
  have hK_min : ∀ R : ℝ, 0 < R →
      ∃ c > 0, ∀ x ∈ Ω, quasihyperbolicDist Ω a x ≤ R → c ≤ boundaryDist Ω x := by
    intro R hR
    have hne_K : ({x ∈ Ω | quasihyperbolicDist Ω a x ≤ R} : Set E).Nonempty :=
      ⟨a, ha, by simpa using hR.le⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (hK_compact R).exists_isMinOn hne_K
      (continuous_boundaryDist Ω).continuousOn
    exact ⟨boundaryDist Ω x₀, boundaryDist_pos_of_isOpen hΩo hΩne hx₀.1,
      fun x hx hle ↦ hmin ⟨hx, hle⟩⟩
  have hK_sub : ∀ R : ℝ, 0 < R →
      ∀ᶠ j in atTop, ∀ x ∈ Ω, quasihyperbolicDist Ω a x ≤ R → x ∈ V j := by
    intro R hR
    obtain ⟨c, hc, hc_le⟩ := hK_min R hR
    have hev := (Metric.tendstoUniformlyOn_iff.mp (hK_bd R hR)) (c / 2) (half_pos hc)
    filter_upwards [hev] with j hj x hx hle
    have hdist := hj x ⟨hx, hle⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hpos : 0 < boundaryDist (V j) x := by linarith [hc_le x hx hle]
    exact (boundaryDist_pos_iff_of_isOpen (hVo j) (hVne j)).mp hpos
  refine tendstoPointedGH_quasihyperbolic_of_boundaryDist_div_tendstoUniformlyOn'
    hΩo hΩc hΩne hVo hVc hVne ha hp hK_sub fun R hR ↦ ?_
  obtain ⟨c, hc, hc_le⟩ := hK_min R hR
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min (c / 2) (ε * (c / 2))
  have hδ : 0 < δ := lt_min (half_pos hc) (mul_pos hε (half_pos hc))
  have hev := (Metric.tendstoUniformlyOn_iff.mp (hK_bd R hR)) δ hδ
  filter_upwards [hev] with j hj x hxK
  have hdist := hj x hxK
  rw [Real.dist_eq] at hdist
  have hlt1 : |boundaryDist Ω x - boundaryDist (V j) x| < c / 2 :=
    hdist.trans_le (min_le_left _ _)
  have hlt2 : |boundaryDist Ω x - boundaryDist (V j) x| < ε * (c / 2) :=
    hdist.trans_le (min_le_right _ _)
  have hbd_V : c / 2 < boundaryDist (V j) x := by
    have hsub := (abs_lt.mp hlt1).2
    linarith [hc_le x hxK.1 hxK.2]
  have hbd_V_pos : 0 < boundaryDist (V j) x := (half_pos hc).trans hbd_V
  rw [Real.dist_eq, show (1 : ℝ) - boundaryDist Ω x / boundaryDist (V j) x =
      (boundaryDist (V j) x - boundaryDist Ω x) / boundaryDist (V j) x by
        field_simp [hbd_V_pos.ne'],
    abs_div, abs_of_pos hbd_V_pos, abs_sub_comm]
  calc |boundaryDist Ω x - boundaryDist (V j) x| / boundaryDist (V j) x
      < (ε * (c / 2)) / boundaryDist (V j) x := div_lt_div_of_pos_right hlt2 hbd_V_pos
    _ ≤ (ε * (c / 2)) / (c / 2) :=
        div_le_div_of_nonneg_left (mul_pos hε (half_pos hc)).le (half_pos hc) hbd_V.le
    _ = ε := mul_div_cancel_right₀ ε (half_pos hc).ne'

end PointedGHFromBoundaryDist

/-! ### Normalized Arzelà--Ascoli limit domains -/

section NormalizedLimitDomain

private lemma edist_nhds_liminf_le {Z : Type*} [PseudoEMetricSpace Z] ⦃v w : ℕ → Z⦄
    ⦃y z : Z⦄ (hv : Tendsto v atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z)) :
    edist y z ≤ liminf (fun n ↦ edist (v n) (w n)) atTop := by
  rw [(hv.edist hw).liminf_eq]

private lemma exists_zero_dist_le_of_tendsto_boundaryDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : ℕ → Set E}
    (hUne : ∀ m, (U m)ᶜ.Nonempty)
    {φlim : E → ℝ} (hφ_nonneg : ∀ x, 0 ≤ φlim x)
    (htend : ∀ x, Tendsto (fun m ↦ boundaryDist (U m) x) atTop (𝓝 (φlim x)))
    (x : E) : ∃ z : E, φlim z = 0 ∧ dist x z ≤ φlim x := by
  have hev : ∀ᶠ m in atTop, boundaryDist (U m) x < φlim x + 1 :=
    (htend x).eventually (gt_mem_nhds (lt_add_one (φlim x)))
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  have hex_w : ∀ m, ∃ w ∈ (U (m + M))ᶜ,
      dist x w < boundaryDist (U (m + M)) x + 1 / ((m : ℝ) + 1) := fun m ↦ by
    rw [← Metric.infDist_lt_iff (hUne (m + M)), ← boundaryDist_def]
    exact lt_add_of_pos_right _ (by positivity)
  choose w hw_not hw_dist using hex_w
  have hw_ball : ∀ m, w m ∈ closedBall x (φlim x + 2) := fun m ↦ by
    rw [mem_closedBall, dist_comm]
    have h1 : boundaryDist (U (m + M)) x < φlim x + 1 := hM (m + M) (Nat.le_add_left M m)
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hw_dist m]
  obtain ⟨zstar, _, η, hη, hzstar⟩ :=
    (isCompact_closedBall x (φlim x + 2)).tendsto_subseq hw_ball
  have hshift : Tendsto (fun k ↦ η k + M) atTop atTop :=
    (tendsto_add_atTop_nat M).comp hη.tendsto_atTop
  have hz_zero : φlim zstar = 0 := by
    refine le_antisymm ?_ (hφ_nonneg zstar)
    have hbd_le : ∀ k, φlim zstar ≤
        |φlim zstar - boundaryDist (U (η k + M)) zstar| + dist zstar (w (η k)) := fun k ↦ by
      have h1 := abs_boundaryDist_sub_le (U (η k + M)) zstar (w (η k))
      rw [boundaryDist_eq_zero_of_notMem (hw_not (η k)), sub_zero,
        abs_of_nonneg (boundaryDist_nonneg _ _)] at h1
      have h2 := le_abs_self (φlim zstar - boundaryDist (U (η k + M)) zstar)
      linarith
    have hlim_rhs : Tendsto (fun k ↦ |φlim zstar - boundaryDist (U (η k + M)) zstar| +
        dist zstar (w (η k))) atTop (𝓝 (0 + 0)) := by
      have ht1 : Tendsto (fun k ↦ |φlim zstar - boundaryDist (U (η k + M)) zstar|)
          atTop (𝓝 0) := by
        have hsub := ((tendsto_const_nhds (x := φlim zstar)).sub ((htend zstar).comp hshift)).abs
        simpa using hsub
      have ht2 : Tendsto (fun k ↦ dist zstar (w (η k))) atTop (𝓝 0) := by
        simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hzstar
      exact ht1.add ht2
    rw [add_zero] at hlim_rhs
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs hbd_le
  have hdist_le : dist x zstar ≤ φlim x := by
    have hlim_dist : Tendsto (fun k ↦ dist x (w (η k))) atTop (𝓝 (dist x zstar)) :=
      tendsto_const_nhds.dist hzstar
    have hlim_rhs : Tendsto (fun k ↦ boundaryDist (U (η k + M)) x + 1 / ((η k : ℝ) + 1))
        atTop (𝓝 (φlim x + 0)) := by
      refine ((htend x).comp hshift).add ?_
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (hinv.comp hη.tendsto_atTop).congr fun k ↦ by
        simp only [Function.comp_apply, one_div]
    rw [add_zero] at hlim_rhs
    exact le_of_tendsto_of_tendsto' hlim_dist hlim_rhs fun k ↦ (hw_dist (η k)).le
  exact ⟨zstar, hz_zero, hdist_le⟩

private lemma exists_isometryEquiv_limitDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : ℕ → Set E} (hVo : ∀ m, IsOpen (V m)) (hVc : ∀ m, IsConnected (V m))
    (hVne : ∀ m, (V m)ᶜ.Nonempty) (h0V : ∀ m, (0 : E) ∈ V m)
    {D : Set E} (hDo : IsOpen D) (hDc : IsConnected D) (hDne : Dᶜ.Nonempty) (h0D : (0 : E) ∈ D)
    {Ulim : Set E} (hUlo : IsOpen Ulim) (hUlc : IsConnected Ulim)
    (hUlne : Ulimᶜ.Nonempty) (h0lim : (0 : E) ∈ Ulim)
    (hbd_unif : ∀ K : Set E, IsCompact K → K ⊆ D →
      TendstoUniformlyOn (fun m ↦ boundaryDist (V m)) (boundaryDist D) atTop K)
    (hpgh_Ulim : @GromovHausdorff.TendstoPointedGH (fun m ↦ V m)
      (fun m ↦ (quasihyperbolicMetricSpace (hVo m) (hVc m) (hVne m)).toPseudoMetricSpace)
      (fun m ↦ ⟨0, h0V m⟩)
      Ulim (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoMetricSpace ⟨0, h0lim⟩) :
    ∃ Φ : @IsometryEquiv D Ulim
      (quasihyperbolicMetricSpace hDo hDc hDne).toPseudoEMetricSpace
      (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoEMetricSpace,
      Φ ⟨0, h0D⟩ = ⟨0, h0lim⟩ := by
  let instD := quasihyperbolicMetricSpace hDo hDc hDne
  let instU := quasihyperbolicMetricSpace hUlo hUlc hUlne
  have hpgh_D : @GromovHausdorff.TendstoPointedGH (fun m ↦ V m)
      (fun m ↦ (quasihyperbolicMetricSpace (hVo m) (hVc m) (hVne m)).toPseudoMetricSpace)
      (fun m ↦ ⟨0, h0V m⟩)
      D instD.toPseudoMetricSpace ⟨0, h0D⟩ := by
    refine tendstoPointedGH_quasihyperbolic_of_boundaryDist_sub_tendstoUniformlyOn
      hDo hDc hDne hVo hVc hVne h0D (Eventually.of_forall fun _ ↦ rfl) fun R _ ↦ ?_
    have hproper : @ProperSpace D instD.toPseudoMetricSpace :=
      properSpace_quasihyperbolicMetricSpace hDo hDc hDne
    have hball_comp : IsCompact (@Metric.closedBall D instD.toPseudoMetricSpace ⟨0, h0D⟩ R) :=
      @isCompact_closedBall D instD.toPseudoMetricSpace hproper ⟨0, h0D⟩ R
    have himg : Subtype.val '' (@Metric.closedBall D instD.toPseudoMetricSpace ⟨0, h0D⟩ R) =
        {x ∈ D | quasihyperbolicDist D 0 x ≤ R} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [@Metric.mem_closedBall D instD.toPseudoMetricSpace,
          quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm] at hw
        exact ⟨w.property, hw⟩
      · rintro ⟨hz, hle⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        rw [@Metric.mem_closedBall D instD.toPseudoMetricSpace,
          quasihyperbolicMetricSpace_dist, quasihyperbolicDist_comm]
        exact hle
    exact hbd_unif _ (himg ▸ hball_comp.image continuous_subtypeVal) fun x hx ↦ hx.1
  have hproperD : @ProperSpace D instD.toPseudoMetricSpace :=
    properSpace_quasihyperbolicMetricSpace hDo hDc hDne
  have hproperU : @ProperSpace Ulim instU.toPseudoMetricSpace :=
    properSpace_quasihyperbolicMetricSpace hUlo hUlc hUlne
  exact @GromovHausdorff.exists_isometryEquiv_of_tendstoPointedGH
    (fun m ↦ V m)
    (fun m ↦ quasihyperbolicMetricSpace (hVo m) (hVc m) (hVne m))
    (fun m ↦ ⟨0, h0V m⟩)
    D instD hproperD ⟨0, h0D⟩
    Ulim instU hproperU ⟨0, h0lim⟩
    hpgh_D hpgh_Ulim

/-- **Normalized Arzelà--Ascoli limit domain** (Herron--Richard--Snipes 2020, Theorem 5.8):
let $U_j, U_{\lim} \subsetneq E$ be connected open proper domains in a finite-dimensional real
normed space containing $0$, with $\delta_{U_j}(0) = 1$, such that
$(U_j, k_{U_j}; 0) \xrightarrow{\mathrm{pGH}} (U_{\lim}, k_{U_{\lim}}; 0)$. Then any subsequence
$(U_{\psi(k)})$ admits a further subsequence $(U_{\psi(\varphi(m))})$ such that:
1. $\delta_{U_{\psi(\varphi(m))}} \to \varphi_{\lim}$ uniformly on every compact set $K \subseteq
   E$, for a $1$-Lipschitz map $\varphi_{\lim} : E \to [0, \infty)$ with $\varphi_{\lim}(0) = 1$;
2. the connected component $D$ of $\{x \in E : \varphi_{\lim}(x) > 0\}$ containing $0$ is a
   connected open proper domain containing $0$ with $\varphi_{\lim}|_D = \delta_D$ and
   $\delta_D(0) = 1$;
3. $(D, k_D; 0) \simeq (U_{\lim}, k_{U_{\lim}}; 0)$ are pointed isometric. -/
theorem exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : ℕ → Set E} (hUo : ∀ j, IsOpen (U j)) (hUc : ∀ j, IsConnected (U j))
    (hUne : ∀ j, (U j)ᶜ.Nonempty)
    {Ulim : Set E} (hUlo : IsOpen Ulim) (hUlc : IsConnected Ulim)
    (hUlne : Ulimᶜ.Nonempty)
    (h0 : ∀ j, (0 : E) ∈ U j) (h0lim : (0 : E) ∈ Ulim)
    (hbd0 : ∀ j, boundaryDist (U j) 0 = 1)
    (hpgh : @GromovHausdorff.TendstoPointedGH (fun j ↦ U j)
      (fun j ↦ (quasihyperbolicMetricSpace (hUo j) (hUc j) (hUne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨0, h0 j⟩)
      Ulim (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoMetricSpace ⟨0, h0lim⟩)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (φlim : E → ℝ),
      StrictMono φ ∧ LipschitzWith 1 φlim ∧ (∀ x, 0 ≤ φlim x) ∧ φlim 0 = 1 ∧
      (∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun m ↦ boundaryDist (U (ψ (φ m)))) φlim atTop K) ∧
      ∃ (hDo : IsOpen (connectedComponentIn {x : E | 0 < φlim x} 0))
        (hDc : IsConnected (connectedComponentIn {x : E | 0 < φlim x} 0))
        (hDne : (connectedComponentIn {x : E | 0 < φlim x} 0)ᶜ.Nonempty)
        (h0D : (0 : E) ∈ connectedComponentIn {x : E | 0 < φlim x} 0),
        EqOn φlim (boundaryDist (connectedComponentIn {x : E | 0 < φlim x} 0))
          (connectedComponentIn {x : E | 0 < φlim x} 0) ∧
        boundaryDist (connectedComponentIn {x : E | 0 < φlim x} 0) 0 = 1 ∧
        ∃ Φ : @IsometryEquiv (connectedComponentIn {x : E | 0 < φlim x} 0) Ulim
          (quasihyperbolicMetricSpace hDo hDc hDne).toPseudoEMetricSpace
          (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoEMetricSpace,
          Φ ⟨0, h0D⟩ = ⟨0, h0lim⟩ := by
  let v : ℕ → E → ℝ := fun k x ↦ boundaryDist (U (ψ k)) x
  have hv_mem : ∀ k x, v k x ∈ Icc (0 : ℝ) (1 + ‖x‖) := fun k x ↦ by
    refine ⟨boundaryDist_nonneg _ _, ?_⟩
    have hlip := abs_boundaryDist_sub_le (U (ψ k)) x 0
    rw [hbd0 (ψ k), dist_zero_right] at hlip
    linarith [(abs_le.mp hlip).2]
  have hv_edist : ∀ s t : E,
      limsup (fun k ↦ edist (v k s) (v k t)) atTop ≤ edist s t := fun s t ↦ by
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦ ?_)
    simpa only [NNReal.coe_one, ENNReal.coe_one, one_mul] using
      (lipschitzWith_one_boundaryDist (U (ψ k))).edist_le_mul s t
  obtain ⟨φ, hφ, φlim, hφlim_tend, hφlim_edist⟩ :=
    TauCeti.tendsto_subseq_of_limsup_edist_le (T := E) (X := ℝ) (l := 𝓝)
      edist_nhds_liminf_le (K := fun x : E ↦ Icc (0 : ℝ) (1 + ‖x‖)) hv_mem
      (fun x w hw ↦ by
        obtain ⟨y, -, η, hη, hy⟩ :=
          (isCompact_Icc (a := (0 : ℝ)) (b := 1 + ‖x‖)).tendsto_subseq hw
        exact ⟨y, η, hη, hy⟩)
      (ω := edist) hv_edist
      (fun t ↦ (tendsto_iff_edist_tendsto_0.mp tendsto_id).congr fun s ↦ edist_comm s t)
  have hφlim_lip : LipschitzWith 1 φlim := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have hed := hφlim_edist s t
    rw [edist_dist, edist_dist] at hed
    simpa only [NNReal.coe_one, one_mul] using
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
  have hφlim_nonneg : ∀ x, 0 ≤ φlim x := fun x ↦
    ge_of_tendsto (hφlim_tend x) (Eventually.of_forall fun m ↦ boundaryDist_nonneg _ _)
  have hφlim0 : φlim 0 = 1 :=
    tendsto_nhds_unique (hφlim_tend 0) (by simp [v, hbd0])
  have hunif : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun m ↦ boundaryDist (U (ψ (φ m)))) φlim atTop K := fun K hK ↦
    tendstoUniformlyOn_of_lipschitz_of_isCompact hK
      (fun m ↦ lipschitzWith_one_boundaryDist (U (ψ (φ m)))) hφlim_lip
      fun x _ ↦ hφlim_tend x
  let W : Set E := {x : E | 0 < φlim x}
  let D : Set E := connectedComponentIn W 0
  have hW_open : IsOpen W := isOpen_lt continuous_const hφlim_lip.continuous
  have h0W : (0 : E) ∈ W := by simp [W, hφlim0]
  have hDo : IsOpen D := hW_open.connectedComponentIn
  have hDc : IsConnected D := isConnected_connectedComponentIn_iff.mpr h0W
  have h0D : (0 : E) ∈ D := mem_connectedComponentIn h0W
  have hDne : Dᶜ.Nonempty := by
    obtain ⟨zstar, hz_zero, _⟩ := exists_zero_dist_le_of_tendsto_boundaryDist
      (fun m ↦ hUne (ψ (φ m))) hφlim_nonneg hφlim_tend 0
    refine ⟨zstar, fun hzD ↦ ?_⟩
    have hzW : zstar ∈ W := connectedComponentIn_subset W 0 hzD
    simp [W, hz_zero] at hzW
  have hEqOn : EqOn φlim (boundaryDist D) D := by
    intro x hxD
    have hxW : x ∈ W := connectedComponentIn_subset W 0 hxD
    have hx_pos : 0 < φlim x := hxW
    have hlower : φlim x ≤ boundaryDist D x := by
      have hball_W : ball x (φlim x) ⊆ W := fun y hy ↦ by
        rw [mem_ball, dist_comm] at hy
        have hlip : φlim x - φlim y ≤ dist x y := by
          have := hφlim_lip.dist_le_mul x y
          rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
          exact (le_abs_self _).trans this
        change 0 < φlim y
        linarith
      have hball_D : ball x (φlim x) ⊆ D := by
        have hpre : IsPreconnected (ball x (φlim x)) := (convex_ball x (φlim x)).isPreconnected
        have hsub_x := hpre.subset_connectedComponentIn (mem_ball_self hx_pos) hball_W
        rwa [← connectedComponentIn_eq hxD] at hsub_x
      rw [boundaryDist_def, le_infDist hDne]
      intro z hz
      by_contra hlt
      rw [not_le, dist_comm] at hlt
      exact hz (hball_D hlt)
    have hupper : boundaryDist D x ≤ φlim x := by
      obtain ⟨z, hz_zero, hxz⟩ := exists_zero_dist_le_of_tendsto_boundaryDist
        (fun m ↦ hUne (ψ (φ m))) hφlim_nonneg hφlim_tend x
      have hz_notD : z ∉ D := fun hzD ↦ by
        have hzW : z ∈ W := connectedComponentIn_subset W 0 hzD
        simp [W, hz_zero] at hzW
      exact (boundaryDist_le_dist_of_notMem hz_notD).trans hxz
    exact le_antisymm hlower hupper
  have hbdD0 : boundaryDist D 0 = 1 := (hEqOn h0D).symm.trans hφlim0
  have hpgh_Ulim : @GromovHausdorff.TendstoPointedGH (fun m ↦ U (ψ (φ m)))
      (fun m ↦ (quasihyperbolicMetricSpace (hUo (ψ (φ m))) (hUc (ψ (φ m)))
        (hUne (ψ (φ m)))).toPseudoMetricSpace)
      (fun m ↦ ⟨0, h0 (ψ (φ m))⟩)
      Ulim (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoMetricSpace ⟨0, h0lim⟩ :=
    @GromovHausdorff.TendstoPointedGH.comp_tendsto (fun j ↦ U j)
      (fun j ↦ (quasihyperbolicMetricSpace (hUo j) (hUc j) (hUne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨0, h0 j⟩) Ulim
      (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoMetricSpace ⟨0, h0lim⟩
      hpgh (ψ ∘ φ) (hψ.comp hφ).tendsto_atTop
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_limitDomain
    (fun m ↦ hUo (ψ (φ m))) (fun m ↦ hUc (ψ (φ m))) (fun m ↦ hUne (ψ (φ m)))
    (fun m ↦ h0 (ψ (φ m))) hDo hDc hDne h0D hUlo hUlc hUlne h0lim
    (fun K hK hKD ↦ (hunif K hK).congr_right fun x hx ↦ hEqOn (hKD hx)) hpgh_Ulim
  exact ⟨φ, φlim, hφ, hφlim_lip, hφlim_nonneg, hφlim0, hunif, hDo, hDc, hDne, h0D,
    hEqOn, hbdD0, Φ, hΦ⟩

/-- Direct (full-sequence) specialization of
`Metric.exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic` with $\psi = \mathrm{id}$. -/
theorem exists_limitDomain_of_tendstoPointedGH_quasihyperbolic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : ℕ → Set E} (hUo : ∀ j, IsOpen (U j)) (hUc : ∀ j, IsConnected (U j))
    (hUne : ∀ j, (U j)ᶜ.Nonempty)
    {Ulim : Set E} (hUlo : IsOpen Ulim) (hUlc : IsConnected Ulim)
    (hUlne : Ulimᶜ.Nonempty)
    (h0 : ∀ j, (0 : E) ∈ U j) (h0lim : (0 : E) ∈ Ulim)
    (hbd0 : ∀ j, boundaryDist (U j) 0 = 1)
    (hpgh : @GromovHausdorff.TendstoPointedGH (fun j ↦ U j)
      (fun j ↦ (quasihyperbolicMetricSpace (hUo j) (hUc j) (hUne j)).toPseudoMetricSpace)
      (fun j ↦ ⟨0, h0 j⟩)
      Ulim (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoMetricSpace ⟨0, h0lim⟩) :
    ∃ (φ : ℕ → ℕ) (φlim : E → ℝ),
      StrictMono φ ∧ LipschitzWith 1 φlim ∧ (∀ x, 0 ≤ φlim x) ∧ φlim 0 = 1 ∧
      (∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun m ↦ boundaryDist (U (φ m))) φlim atTop K) ∧
      ∃ (hDo : IsOpen (connectedComponentIn {x : E | 0 < φlim x} 0))
        (hDc : IsConnected (connectedComponentIn {x : E | 0 < φlim x} 0))
        (hDne : (connectedComponentIn {x : E | 0 < φlim x} 0)ᶜ.Nonempty)
        (h0D : (0 : E) ∈ connectedComponentIn {x : E | 0 < φlim x} 0),
        EqOn φlim (boundaryDist (connectedComponentIn {x : E | 0 < φlim x} 0))
          (connectedComponentIn {x : E | 0 < φlim x} 0) ∧
        boundaryDist (connectedComponentIn {x : E | 0 < φlim x} 0) 0 = 1 ∧
        ∃ Φ : @IsometryEquiv (connectedComponentIn {x : E | 0 < φlim x} 0) Ulim
          (quasihyperbolicMetricSpace hDo hDc hDne).toPseudoEMetricSpace
          (quasihyperbolicMetricSpace hUlo hUlc hUlne).toPseudoEMetricSpace,
          Φ ⟨0, h0D⟩ = ⟨0, h0lim⟩ := by
  obtain ⟨φ, φlim, hφ, hlip, hnn, h0eq, hunif, hDo, hDc, hDne, h0D, heq, hbd, Φ, hΦ⟩ :=
    exists_subseq_limitDomain_of_tendstoPointedGH_quasihyperbolic hUo hUc hUne hUlo hUlc hUlne
      h0 h0lim hbd0 hpgh strictMono_id
  exact ⟨φ, φlim, hφ, hlip, hnn, h0eq, (fun K hK ↦ by simpa using hunif K hK),
    hDo, hDc, hDne, h0D, heq, hbd, Φ, hΦ⟩

end NormalizedLimitDomain

end

end Metric
