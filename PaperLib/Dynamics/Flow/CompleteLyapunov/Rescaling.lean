module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Positive Rescalings and Smooth Complete Reparametrizations of Autonomous Flows

This module establishes the invariance of completeness, continuous-gauge Conley chain recurrence,
chain equivalence, and complete $C^l$-Lyapunov functions under bounded positive $C^l$ scalar
rescalings of autonomous vector fields, together with the existence of smooth proper exhaustions
and smooth complete positive rescalings equal to $1$ near any prescribed compact subset of an open
finite-dimensional domain, under standard Lean axioms:

1. **Time reversal and bounded positive $C^l$ rescalings (`ODE.exists_reparam_localFlow_smul`,
   `ODE.isCompleteOn_smul_iff_of_pos_bdd`, `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`,
   `ODE.chainTransitiveComponentOn_smul_eq_of_pos_bdd`,
   `ODE.isCompleteLyapunovOn_smul_iff_of_pos_bdd`)**:
   integral time-reparametrization of maximal local-flow trajectories under $C^1$ scalar factors
   pinched between positive constants $0 < c_1 \le \mu(x) \le c_2$, preservation of completeness,
   chain transport preserving vertex sequences, invariance of $\mathcal{R}_X$, $\sim_X$, and
   chain-transitive components, and invariance of $C^l$-Lyapunov and complete $C^l$-Lyapunov
   functions.
2. **Smooth proper exhaustions and complete positive rescalings
   (`ODE.isCompleteOn_of_proper_fderiv_bdd`, `ODE.exists_contDiffOn_proper_exhaustion`,
   `ODE.exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul`)**:
   the proper-exhaustion completeness criterion for $C^1$ vector fields on complete normed spaces,
   existence of smooth compact exhaustions, locally finite smooth partitions of unity, and smooth
   proper functions on open subsets of finite-dimensional real normed spaces, and construction of a
   smooth rescaling factor $\mu : E \to (0, 1]$ on $U$ equal to $1$ on an open neighborhood of any
   compact subset $K \subseteq U$ such that $\mu \cdot X$ is complete on $U$.

## Main declarations

* `ODE.mem_localFlowDomain_neg_field_iff`, `ODE.localFlow_neg_field`, `ODE.isCompleteOn_neg_iff`
* `ODE.exists_reparam_localFlow_smul`, `ODE.exists_pos_reparam_localFlow_smul`
* `ODE.isCompleteOn_smul_of_pos_bdd`, `ODE.isCompleteOn_smul_iff_of_pos_bdd`
* `ODE.IsLocalGaugeChain.to_smul_of_pos_bdd`, `ODE.isChainRecurrentOn_smul_iff_of_pos_bdd`,
  `ODE.chainRecurrentSetOn_smul_eq_of_pos_bdd`, `ODE.chainTransitiveRelOn_smul_iff_of_pos_bdd`,
  `ODE.chainTransitiveComponentOn_smul_eq_of_pos_bdd`
* `ODE.isLyapunovOn_smul_iff_of_pos`, `ODE.isLyapunovOn_smul_iff_of_pos_bdd`,
  `ODE.isCompleteLyapunovOn_of_smul_pos_bdd`, `ODE.isCompleteLyapunovOn_smul_iff_of_pos_bdd`
* `ODE.isCompleteOn_of_proper_fderiv_bdd`
* `ODE.exists_contDiffOn_proper_exhaustion`,
  `ODE.exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul`,
  `ODE.exists_contDiffOn_pos_le_one_isCompleteOn_smul`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Manifold Metric Real Set TopologicalSpace
open scoped ContDiff Gradient Manifold RealInnerProductSpace Topology

namespace ODE

/-! ### Part 1: Bounded positive $C^l$ rescalings -/

section BoundedRescalings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-reversal trajectory law: if $(t, p) \in \mathrm{localFlowDomain}\ U\ (-X)$ for a $C^1$
vector field $X$ on open $U$, then $(-t, p) \in \mathrm{localFlowDomain}\ U\ X$ and
`localFlow U X (-t) p = localFlow U (fun x ↦ -X x) t p`. -/
theorem mem_localFlowDomain_and_eq_of_neg_field {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U (fun x ↦ -X x)) :
    (-t, p) ∈ localFlowDomain U X ∧
      localFlow U X (-t) p = localFlow U (fun x ↦ -X x) t p := by
  let S : Set ℝ := {r : ℝ | (r, p) ∈ localFlowDomain U (fun x ↦ -X x)}
  let J : Set ℝ := (Neg.neg) ⁻¹' S
  have hJ_open : IsOpen J :=
    continuous_neg.isOpen_preimage _ (isOpen_localFlowDomain_slice U (fun x ↦ -X x) p)
  have hJ_ord : J.OrdConnected := ⟨fun u₁ hu₁ u₂ hu₂ u hu ↦
    (ordConnected_localFlowDomain_slice U (fun x ↦ -X x) p).out hu₂ hu₁
      ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
  have h0J : (0 : ℝ) ∈ J := by
    change (-0, p) ∈ localFlowDomain U (fun x ↦ -X x)
    rw [neg_zero]
    exact zero_mem_localFlowDomain_of_mem ht
  have hntJ : -t ∈ J := by
    change (-(-t), p) ∈ localFlowDomain U (fun x ↦ -X x)
    rwa [neg_neg]
  let δ : ℝ → E := fun u ↦ localFlow U (fun x ↦ -X x) (-u) p
  have hδ0 : δ 0 = p := by simp [δ]
  have hδ_sol : ∀ u ∈ J, δ u ∈ U ∧ HasDerivAt δ (X (δ u)) u := by
    intro u hu
    have hnu : (-u, p) ∈ localFlowDomain U (fun x ↦ -X x) := hu
    refine ⟨localFlow_mem hnu, ?_⟩
    have hd := (hasDerivAt_localFlow hU hX.neg hnu).scomp u (hasDerivAt_id u).neg
    simpa only [Function.comp_def, δ, neg_one_smul, neg_neg] using hd
  obtain ⟨hdom, heq⟩ := subset_localFlowDomain_and_eqOn_of_solution hU hX hJ_open hJ_ord h0J
    hδ0 hδ_sol
  refine ⟨hdom (-t) hntJ, ?_⟩
  have hval := (heq hntJ).symm
  simpa [δ] using hval

/-- Reversing the sign of a $C^1$ vector field on open $U$ reflects `ODE.localFlowDomain` in time:
`(t, p) ∈ localFlowDomain U (fun x ↦ -X x) ↔ (-t, p) ∈ localFlowDomain U X`. -/
theorem mem_localFlowDomain_neg_field_iff {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {t : ℝ} {p : E} :
    (t, p) ∈ localFlowDomain U (fun x ↦ -X x) ↔ (-t, p) ∈ localFlowDomain U X := by
  constructor
  · exact fun ht ↦ (mem_localFlowDomain_and_eq_of_neg_field hU hX ht).1
  · intro hnt
    have hnn : (fun x ↦ - -X x) = X := funext fun x ↦ neg_neg (X x)
    have hnt' : (-t, p) ∈ localFlowDomain U (fun x ↦ -(-X x)) := by rwa [hnn]
    have h := (mem_localFlowDomain_and_eq_of_neg_field hU hX.neg hnt').1
    rwa [neg_neg] at h

/-- Time-reversal identity for `ODE.localFlow`: for $(t, p) \in \mathrm{localFlowDomain}\ U\ (-X)$,
`localFlow U (fun x ↦ -X x) t p = localFlow U X (-t) p`. -/
theorem localFlow_neg_field {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {t : ℝ} {p : E}
    (ht : (t, p) ∈ localFlowDomain U (fun x ↦ -X x)) :
    localFlow U (fun x ↦ -X x) t p = localFlow U X (-t) p :=
  (mem_localFlowDomain_and_eq_of_neg_field hU hX ht).2.symm

/-- Reversing the sign of a $C^1$ vector field preserves `ODE.IsCompleteOn` on an open set $U$. -/
theorem isCompleteOn_neg_iff {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) :
    IsCompleteOn U (fun x ↦ -X x) ↔ IsCompleteOn U X := by
  rw [isCompleteOn_iff, isCompleteOn_iff]
  constructor
  · intro hc p hp t
    have h := (mem_localFlowDomain_neg_field_iff hU hX).mp (hc p hp (-t))
    rwa [neg_neg] at h
  · intro hc p hp t
    exact (mem_localFlowDomain_neg_field_iff hU hX).mpr (hc p hp (-t))

/-- Integral time-reparametrization along positive bounded $C^1$ rescalings: if
$(T_0, p) \in \mathrm{localFlowDomain}\ U\ X$ ($0 \le T_0$) and $\mu : E \to \mathbb{R}$ is $C^1$
on open $U$ with $0 < c_1 \le \mu(x) \le c_2$ on $U$, then there exists
$\sigma \in [T_0 / c_2, T_0 / c_1]$ such that $[0, \sigma] \times \{p\} \subseteq
\mathrm{localFlowDomain}\ U\ (\mu \cdot X)$ and
`localFlow U (fun x ↦ μ x • X x) σ p = localFlow U X T₀ p`. -/
theorem exists_reparam_localFlow_smul {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {p : E} (hp_dom : (T₀, p) ∈ localFlowDomain U X) :
    ∃ σ ∈ Icc (T₀ / c₂) (T₀ / c₁),
      (∀ s ∈ Icc 0 σ, (s, p) ∈ localFlowDomain U (fun x ↦ μ x • X x)) ∧
      localFlow U (fun x ↦ μ x • X x) σ p = localFlow U X T₀ p := by
  have hpU : p ∈ U := mem_of_mem_localFlowDomain hp_dom
  have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hpU).1).trans_le (hμ_bounds p hpU).2
  have h0_dom : ((0 : ℝ), p) ∈ localFlowDomain U X := zero_mem_localFlowDomain_of_mem hp_dom
  obtain ⟨ε₀, hε₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_localFlowDomain_slice U X p) 0 h0_dom
  obtain ⟨ε₁, hε₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_localFlowDomain_slice U X p) T₀ hp_dom
  let ε : ℝ := min ε₀ ε₁ / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ hε₁)
  have hnegε_mem : (-ε, p) ∈ localFlowDomain U X := by
    apply hball₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    dsimp only [ε]
    linarith [min_le_left ε₀ ε₁]
  have hTε_mem : (T₀ + ε, p) ∈ localFlowDomain U X := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
    dsimp only [ε]
    linarith [min_le_right ε₀ ε₁]
  let I : Set ℝ := Ioo (-ε) (T₀ + ε)
  have hI_sub : ∀ t ∈ I, (t, p) ∈ localFlowDomain U X := fun t ht ↦
    (ordConnected_localFlowDomain_slice U X p).out hnegε_mem hTε_mem
      (Ioo_subset_Icc_self ht)
  let γ : ℝ → E := fun t ↦ localFlow U X (max (-ε / 2) (min (T₀ + ε / 2) t)) p
  have hclamp_mem : ∀ t : ℝ, max (-ε / 2) (min (T₀ + ε / 2) t) ∈ I := fun t ↦
    ⟨(by linarith : -ε < -ε / 2).trans_le (le_max_left _ _),
      (max_le (by linarith) (min_le_left _ _)).trans_lt (by linarith)⟩
  have hγ_mem : ∀ t : ℝ, γ t ∈ U := fun t ↦ localFlow_mem (hI_sub _ (hclamp_mem t))
  have hγ_cont : Continuous γ := by
    have hclamp_cont : Continuous (fun t : ℝ ↦ max (-ε / 2) (min (T₀ + ε / 2) t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    let s₀ := max (-ε / 2) (min (T₀ + ε / 2) t)
    exact ContinuousAt.comp (g := fun s ↦ localFlow U X s p)
      (hasDerivAt_localFlow hU hX (hI_sub s₀ (hclamp_mem t))).continuousAt
      hclamp_cont.continuousAt
  let g : ℝ → ℝ := fun t ↦ (μ (γ t))⁻¹
  have hg_cont : Continuous g :=
    (hμ.continuousOn.comp_continuous hγ_cont hγ_mem).inv₀ fun t ↦
      (hc₁.trans_le (hμ_bounds _ (hγ_mem t)).1).ne'
  have hg_bounds : ∀ t : ℝ, c₂⁻¹ ≤ g t ∧ g t ≤ c₁⁻¹ := fun t ↦ by
    obtain ⟨h1, h2⟩ := hμ_bounds _ (hγ_mem t)
    exact ⟨inv_anti₀ (hc₁.trans_le h1) h2, inv_anti₀ hc₁ h1⟩
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ (inv_pos.mpr hc₂).trans_le (hg_bounds t).1
  let s_fn : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, g r
  have hs_deriv : ∀ t : ℝ, HasDerivAt s_fn (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hs0 : s_fn 0 = 0 := intervalIntegral.integral_same
  have hs_strictMono : StrictMono s_fn :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hs_deriv t).deriv]; exact hg_pos t
  have hs_surj : Surjective s_fn := by
    intro y
    have hcont_s : Continuous s_fn :=
      continuous_iff_continuousAt.mpr fun t ↦ (hs_deriv t).continuousAt
    let b_hi : ℝ := max 0 (c₂ * (y + 1))
    let b_lo : ℝ := min 0 (c₂ * (y - 1))
    have hlo_le_hi : b_lo ≤ b_hi := (min_le_left _ _).trans (le_max_left _ _)
    have h_at_hi : y ≤ s_fn b_hi := by
      have hint_ge : ∫ _ in (0 : ℝ)..b_hi, c₂⁻¹ ≤ ∫ r in (0 : ℝ)..b_hi, g r :=
        intervalIntegral.integral_mono_on (le_max_left 0 _) intervalIntegrable_const
          (hg_cont.intervalIntegrable 0 b_hi) (fun r _ ↦ (hg_bounds r).1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
      have h1 : y * c₂ ≤ b_hi := by
        have : c₂ * (y + 1) ≤ b_hi := le_max_right _ _
        linarith
      have h2 : y ≤ b_hi * c₂⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hc₂]
        exact h1
      exact h2.trans hint_ge
    have h_at_lo : s_fn b_lo ≤ y := by
      have hint_ge : ∫ _ in b_lo..(0 : ℝ), c₂⁻¹ ≤ ∫ r in b_lo..(0 : ℝ), g r :=
        intervalIntegral.integral_mono_on (min_le_left 0 _) intervalIntegrable_const
          (hg_cont.intervalIntegrable b_lo 0) (fun r _ ↦ (hg_bounds r).1)
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul,
        intervalIntegral.integral_symm 0 b_lo] at hint_ge
      have h1 : b_lo ≤ y * c₂ := by
        have : b_lo ≤ c₂ * (y - 1) := min_le_right _ _
        linarith
      have h2 : b_lo * c₂⁻¹ ≤ y := by
        rw [← div_eq_mul_inv, div_le_iff₀ hc₂]
        exact h1
      change ∫ r in (0 : ℝ)..b_lo, g r ≤ y
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hlo_le_hi hcont_s.continuousOn ⟨h_at_lo, h_at_hi⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective s_fn hs_strictMono hs_surj
  let θ : ℝ → ℝ := e.symm
  have hθ_cont : Continuous θ := e.symm.continuous
  have hleft : ∀ t : ℝ, e.symm (s_fn t) = t := e.symm_apply_apply
  have hright : ∀ s : ℝ, s_fn (θ s) = s := e.apply_symm_apply
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ ((g (θ s))⁻¹) s := fun s ↦
    HasDerivAt.of_local_left_inverse hθ_cont.continuousAt
      (hs_deriv (θ s)) (hg_pos (θ s)).ne' (Eventually.of_forall hright)
  let J : Set ℝ := Ioo (s_fn (-ε / 2)) (s_fn (T₀ + ε / 2))
  have h0J : (0 : ℝ) ∈ J := by
    rw [← hs0]
    exact ⟨hs_strictMono (by linarith), hs_strictMono (by linarith)⟩
  have hθ_J : ∀ s ∈ J, θ s ∈ Ioo (-ε / 2) (T₀ + ε / 2) := fun s hs ↦ by
    have hlt1 : -ε / 2 < θ s := by simpa only [θ, hleft] using e.symm.strictMono hs.1
    have hlt2 : θ s < T₀ + ε / 2 := by simpa only [θ, hleft] using e.symm.strictMono hs.2
    exact ⟨hlt1, hlt2⟩
  let η : ℝ → E := fun s ↦ localFlow U X (θ s) p
  have hη0 : η 0 = p := by
    dsimp only [η]
    have h0 : θ 0 = 0 := by
      dsimp only [θ]
      calc e.symm 0 = e.symm (s_fn 0) := congrArg e.symm hs0.symm
        _ = 0 := hleft 0
    rw [h0, localFlow_zero]
  have hη_sol : ∀ s ∈ J, η s ∈ U ∧ HasDerivAt η ((fun x ↦ μ x • X x) (η s)) s := by
    intro s hs
    have ht_half := hθ_J s hs
    have ht_dom : (θ s, p) ∈ localFlowDomain U X :=
      hI_sub (θ s) ⟨by linarith [ht_half.1], by linarith [ht_half.2]⟩
    have hclamp_eq : max (-ε / 2) (min (T₀ + ε / 2) (θ s)) = θ s := by
      rw [min_eq_right ht_half.2.le, max_eq_right ht_half.1.le]
    have hg_eq : (g (θ s))⁻¹ = μ (η s) := by
      dsimp only [g, γ, η]
      rw [hclamp_eq, inv_inv]
    refine ⟨localFlow_mem ht_dom, ?_⟩
    have hchain_d := (hasDerivAt_localFlow hU hX ht_dom).scomp s (hθ_deriv s)
    rwa [hg_eq] at hchain_d
  have hμX_cd : ContDiffOn ℝ 1 (fun x ↦ μ x • X x) U := hμ.smul hX
  obtain ⟨hdom_J, heq_J⟩ := subset_localFlowDomain_and_eqOn_of_solution hU hμX_cd
    isOpen_Ioo ordConnected_Ioo h0J hη0 hη_sol
  let σ : ℝ := s_fn T₀
  have hσ_J : σ ∈ J := ⟨hs_strictMono (by linarith), hs_strictMono (by linarith)⟩
  have hσ_bounds : σ ∈ Icc (T₀ / c₂) (T₀ / c₁) := by
    have hlo : T₀ / c₂ ≤ σ := by
      have hint : ∫ _ in (0 : ℝ)..T₀, c₂⁻¹ ≤ ∫ r in (0 : ℝ)..T₀, g r :=
        intervalIntegral.integral_mono_on hT₀ intervalIntegrable_const
          (hg_cont.intervalIntegrable 0 T₀) (fun r _ ↦ (hg_bounds r).1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv] at hint
      exact hint
    have hhi : σ ≤ T₀ / c₁ := by
      have hint : ∫ r in (0 : ℝ)..T₀, g r ≤ ∫ _ in (0 : ℝ)..T₀, c₁⁻¹ :=
        intervalIntegral.integral_mono_on hT₀
          (hg_cont.intervalIntegrable 0 T₀) intervalIntegrable_const (fun r _ ↦ (hg_bounds r).2)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv] at hint
      exact hint
    exact ⟨hlo, hhi⟩
  refine ⟨σ, hσ_bounds, fun s hs ↦ hdom_J s (ordConnected_Ioo.out h0J hσ_J hs), ?_⟩
  have heq_σ : localFlow U (fun x ↦ μ x • X x) σ p = η σ := (heq_J hσ_J).symm
  rw [heq_σ]
  dsimp only [η, σ, θ]
  rw [hleft]

/-- Strictly positive time-reparametrization along positive bounded $C^1$ rescalings: when
$0 < T_0$ and $(T_0, p) \in \mathrm{localFlowDomain}\ U\ X$, the reparametrized time
$\sigma \in [T_0 / c_2, T_0 / c_1]$ satisfies $0 < \sigma$. -/
theorem exists_pos_reparam_localFlow_smul {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {p : E} (hp_dom : (T₀, p) ∈ localFlowDomain U X) :
    ∃ σ ∈ Icc (T₀ / c₂) (T₀ / c₁), 0 < σ ∧
      (∀ s ∈ Icc 0 σ, (s, p) ∈ localFlowDomain U (fun x ↦ μ x • X x)) ∧
      localFlow U (fun x ↦ μ x • X x) σ p = localFlow U X T₀ p := by
  have hpU : p ∈ U := mem_of_mem_localFlowDomain hp_dom
  have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hpU).1).trans_le (hμ_bounds p hpU).2
  obtain ⟨σ, hσ_mem, hσ_dom, hσ_eq⟩ := exists_reparam_localFlow_smul hU hX hμ hc₁ hμ_bounds
    hT₀.le hp_dom
  exact ⟨σ, hσ_mem, (div_pos hT₀ hc₂).trans_le hσ_mem.1, hσ_dom, hσ_eq⟩

private theorem exists_neg_reparam_localFlow_smul {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂)
    {T₀ : ℝ} (hT₀ : T₀ ≤ 0) {p : E} (hp_dom : (T₀, p) ∈ localFlowDomain U X) :
    ∃ σ ∈ Icc (T₀ / c₁) (T₀ / c₂),
      (σ, p) ∈ localFlowDomain U (fun x ↦ μ x • X x) ∧
      localFlow U (fun x ↦ μ x • X x) σ p = localFlow U X T₀ p := by
  let q : E := localFlow U X T₀ p
  have hneg_dom : (-T₀, q) ∈ localFlowDomain U X := neg_mem_localFlowDomain hU hX hp_dom
  have hneg_eq : localFlow U X (-T₀) q = p := localFlow_neg_localFlow hU hX hp_dom
  obtain ⟨τ₀, hτ₀_mem, hτ₀_dom, hτ₀_eq⟩ := exists_reparam_localFlow_smul hU hX hμ hc₁
    hμ_bounds (neg_nonneg.mpr hT₀) hneg_dom
  have hc₂ : 0 < c₂ :=
    (hc₁.trans_le (hμ_bounds q (localFlow_mem hp_dom)).1).trans_le
      (hμ_bounds q (localFlow_mem hp_dom)).2
  have hτ₀_nonneg : 0 ≤ τ₀ := (div_nonneg (neg_nonneg.mpr hT₀) hc₂.le).trans hτ₀_mem.1
  have hend_dom : (τ₀, q) ∈ localFlowDomain U (fun x ↦ μ x • X x) :=
    hτ₀_dom τ₀ ⟨hτ₀_nonneg, le_rfl⟩
  have hμX_cd : ContDiffOn ℝ 1 (fun x ↦ μ x • X x) U := hμ.smul hX
  have hback_dom := neg_mem_localFlowDomain hU hμX_cd hend_dom
  have hback_eq := localFlow_neg_localFlow hU hμX_cd hend_dom
  rw [hτ₀_eq, hneg_eq] at hback_dom hback_eq
  refine ⟨-τ₀, ⟨?_, ?_⟩, hback_dom, hback_eq⟩
  · have := hτ₀_mem.2; rw [neg_div] at this; linarith
  · have := hτ₀_mem.1; rw [neg_div] at this; linarith

/-- Completeness preservation under positive bounded $C^1$ rescalings: if $X$ is complete on open
$U$ and $\mu : E \to \mathbb{R}$ is $C^1$ on $U$ with $0 < c_1 \le \mu(x) \le c_2$ on $U$, then
`fun x ↦ μ x • X x` is complete on $U$. -/
theorem isCompleteOn_smul_of_pos_bdd {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) {μ : E → ℝ}
    (hμ : ContDiffOn ℝ 1 μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) :
    IsCompleteOn U (fun x ↦ μ x • X x) := by
  rw [isCompleteOn_iff] at hc ⊢
  intro p hp t
  have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hp).1).trans_le (hμ_bounds p hp).2
  rcases le_total 0 t with ht | ht
  · obtain ⟨σ, hσ_mem, hσ_dom, -⟩ := exists_reparam_localFlow_smul hU hX hμ hc₁ hμ_bounds
      (mul_nonneg ht hc₂.le) (hc p hp (t * c₂))
    have ht_le_σ : t ≤ σ := by
      have h1 := hσ_mem.1
      rwa [mul_div_cancel_right₀ t hc₂.ne'] at h1
    exact hσ_dom t ⟨ht, ht_le_σ⟩
  · obtain ⟨σ, hσ_mem, hσ_dom, -⟩ := exists_neg_reparam_localFlow_smul hU hX hμ hc₁ hμ_bounds
      (mul_nonpos_of_nonpos_of_nonneg ht hc₂.le) (hc p hp (t * c₂))
    have hσ_le_t : σ ≤ t := by
      have h2 := hσ_mem.2
      rwa [mul_div_cancel_right₀ t hc₂.ne'] at h2
    exact (ordConnected_localFlowDomain_slice U (fun x ↦ μ x • X x) p).out hσ_dom
      (zero_mem_localFlowDomain_of_mem hσ_dom) ⟨hσ_le_t, ht⟩

/-- Equivalence of `ODE.IsCompleteOn` under positive bounded $C^1$ rescalings on open $U$. -/
theorem isCompleteOn_smul_iff_of_pos_bdd {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) :
    IsCompleteOn U (fun x ↦ μ x • X x) ↔ IsCompleteOn U X := by
  refine ⟨fun hc ↦ isCompleteOn_iff.mpr fun p hp t ↦ ?_,
    fun hc ↦ isCompleteOn_smul_of_pos_bdd hU hX hc hμ hc₁ hμ_bounds⟩
  have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hp).1).trans_le (hμ_bounds p hp).2
  have hinv_cd : ContDiffOn ℝ 1 (fun x ↦ (μ x)⁻¹) U :=
    hμ.inv fun x hx ↦ (hc₁.trans_le (hμ_bounds x hx).1).ne'
  have hinv_bounds : ∀ x ∈ U, c₂⁻¹ ≤ (μ x)⁻¹ ∧ (μ x)⁻¹ ≤ c₁⁻¹ := fun x hx ↦
    ⟨inv_anti₀ (hc₁.trans_le (hμ_bounds x hx).1) (hμ_bounds x hx).2,
      inv_anti₀ hc₁ (hμ_bounds x hx).1⟩
  have hc' := isCompleteOn_smul_of_pos_bdd hU (hμ.smul hX) hc hinv_cd (inv_pos.mpr hc₂) hinv_bounds
  have heq : EqOn (fun x ↦ (μ x)⁻¹ • (μ x • X x)) X U := fun x hx ↦ by
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hc₁.trans_le (hμ_bounds x hx).1).ne', one_smul]
  rw [← localFlowDomain_congr heq]
  exact isCompleteOn_iff.mp hc' p hp t

/-- Forward chain transport under positive bounded $C^1$ rescalings: every local
$(\varepsilon, c_2 T)$-gauge chain for $X$ on open $U$ reparametrizes to a local
$(\varepsilon, T)$-gauge chain for $\mu \cdot X$ with the identical point sequence. -/
theorem IsLocalGaugeChain.to_smul_of_pos_bdd {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {μ : E → ℝ} (hμ : ContDiffOn ℝ 1 μ U)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂)
    {ε : E → ℝ} {T : ℝ} (hT : 0 < T) {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ}
    (hch : IsLocalGaugeChain U X ε (c₂ * T) m pts times) :
    ∃ times' : ℕ → ℝ, IsLocalGaugeChain U (fun x ↦ μ x • X x) ε T m pts times' := by
  have hp0 : pts 0 ∈ U := hch.pts_mem (Nat.zero_le m)
  have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds _ hp0).1).trans_le (hμ_bounds _ hp0).2
  have hex : ∀ i < m, ∃ σ : ℝ, T ≤ σ ∧
      (∀ s ∈ Icc 0 σ, (s, pts i) ∈ localFlowDomain U (fun x ↦ μ x • X x)) ∧
      localFlow U (fun x ↦ μ x • X x) σ (pts i) = localFlow U X (times i) (pts i) := by
    intro i hi
    have hti : c₂ * T ≤ times i := hch.le_time hi
    have hti_nonneg : 0 ≤ times i := (mul_pos hc₂ hT).le.trans hti
    obtain ⟨σ, hσ_mem, hσ_dom, hσ_eq⟩ := exists_reparam_localFlow_smul hU hX hμ hc₁
      hμ_bounds hti_nonneg (hch.mem_localFlowDomain hi ⟨hti_nonneg, le_rfl⟩)
    refine ⟨σ, ?_, hσ_dom, hσ_eq⟩
    calc T = (c₂ * T) / c₂ := (mul_div_cancel_left₀ T hc₂.ne').symm
      _ ≤ times i / c₂ := div_le_div_of_nonneg_right hti hc₂.le
      _ ≤ σ := hσ_mem.1
  classical
  let times' : ℕ → ℝ := fun i ↦ if hi : i < m then (hex i hi).choose else T
  refine ⟨times', isLocalGaugeChain_iff.mpr ⟨hch.one_le, fun i hi ↦ hch.pts_mem hi, fun i hi ↦ ?_⟩⟩
  have hspec := (hex i hi).choose_spec
  have hti_eq : times' i = (hex i hi).choose := dite_eq_left hi
  rw [hti_eq]
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  rw [hspec.2.2]
  exact hch.dist_le hi

/-- Invariance of `ODE.IsChainRecurrentOn` under positive bounded $C^l$ ($1 \le l$) rescalings. -/
theorem isChainRecurrentOn_smul_iff_of_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) {p : E} :
    IsChainRecurrentOn U (fun x ↦ μ x • X x) p ↔ IsChainRecurrentOn U X p := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ.of_le (by exact_mod_cast hl)
  rw [isChainRecurrentOn_iff, isChainRecurrentOn_iff]
  constructor
  · rintro ⟨hpU, hp_ch⟩
    have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hpU).1).trans_le (hμ_bounds p hpU).2
    have hinv_cd : ContDiffOn ℝ 1 (fun x ↦ (μ x)⁻¹) U :=
      hμ1.inv fun x hx ↦ (hc₁.trans_le (hμ_bounds x hx).1).ne'
    have hinv_bounds : ∀ x ∈ U, c₂⁻¹ ≤ (μ x)⁻¹ ∧ (μ x)⁻¹ ≤ c₁⁻¹ := fun x hx ↦
      ⟨inv_anti₀ (hc₁.trans_le (hμ_bounds x hx).1) (hμ_bounds x hx).2,
        inv_anti₀ hc₁ (hμ_bounds x hx).1⟩
    refine ⟨hpU, fun T hT ε hε_cont hε_pos ↦ ?_⟩
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp_ch (c₁⁻¹ * T) (mul_pos (inv_pos.mpr hc₁) hT) ε hε_cont hε_pos
    obtain ⟨times', hch'⟩ := hch.to_smul_of_pos_bdd hU (hμ1.smul hX1) hinv_cd
      (inv_pos.mpr hc₂) hinv_bounds hT
    have heq_field : EqOn (fun x ↦ (μ x)⁻¹ • (μ x • X x)) X U := fun x hx ↦ by
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ (hc₁.trans_le (hμ_bounds x hx).1).ne', one_smul]
    exact ⟨m, pts, times', hch'.congr_field heq_field, h0, hm⟩
  · rintro ⟨hpU, hp_ch⟩
    have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hpU).1).trans_le (hμ_bounds p hpU).2
    refine ⟨hpU, fun T hT ε hε_cont hε_pos ↦ ?_⟩
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp_ch (c₂ * T) (mul_pos hc₂ hT) ε hε_cont hε_pos
    obtain ⟨times', hch'⟩ := hch.to_smul_of_pos_bdd hU hX1 hμ1 hc₁ hμ_bounds hT
    exact ⟨m, pts, times', hch', h0, hm⟩

/-- Invariance of `ODE.chainRecurrentSetOn` under positive bounded $C^l$ ($1 \le l$) rescalings. -/
theorem chainRecurrentSetOn_smul_eq_of_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) :
    chainRecurrentSetOn U (fun x ↦ μ x • X x) = chainRecurrentSetOn U X := by
  ext p
  rw [mem_chainRecurrentSetOn_iff, mem_chainRecurrentSetOn_iff]
  exact isChainRecurrentOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds

/-- Invariance of `ODE.ChainTransitiveRelOn` under positive bounded $C^l$ ($1 \le l$)
rescalings. -/
theorem chainTransitiveRelOn_smul_iff_of_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) {p q : E} :
    ChainTransitiveRelOn U (fun x ↦ μ x • X x) p q ↔ ChainTransitiveRelOn U X p q := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ.of_le (by exact_mod_cast hl)
  rw [chainTransitiveRelOn_iff, chainTransitiveRelOn_iff]
  constructor
  · rintro ⟨hp, hq, T, hT, hchain⟩
    have hp' := (isChainRecurrentOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds).mp hp
    have hq' := (isChainRecurrentOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds).mp hq
    have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hp.mem).1).trans_le (hμ_bounds p hp.mem).2
    have hinv_cd : ContDiffOn ℝ 1 (fun x ↦ (μ x)⁻¹) U :=
      hμ1.inv fun x hx ↦ (hc₁.trans_le (hμ_bounds x hx).1).ne'
    have hinv_bounds : ∀ x ∈ U, c₂⁻¹ ≤ (μ x)⁻¹ ∧ (μ x)⁻¹ ≤ c₁⁻¹ := fun x hx ↦
      ⟨inv_anti₀ (hc₁.trans_le (hμ_bounds x hx).1) (hμ_bounds x hx).2,
        inv_anti₀ hc₁ (hμ_bounds x hx).1⟩
    refine ⟨hp', hq', c₁ * T, mul_pos hc₁ hT, fun ε hε_cont hε_pos ↦ ?_⟩
    obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain ε hε_cont hε_pos
    have hch_eq : IsLocalGaugeChain U (fun x ↦ μ x • X x) ε (c₁⁻¹ * (c₁ * T)) m pts times := by
      rwa [inv_mul_cancel_left₀ hc₁.ne']
    obtain ⟨times', hch'⟩ := hch_eq.to_smul_of_pos_bdd hU (hμ1.smul hX1) hinv_cd
      (inv_pos.mpr hc₂) hinv_bounds (mul_pos hc₁ hT)
    have heq_field : EqOn (fun x ↦ (μ x)⁻¹ • (μ x • X x)) X U := fun x hx ↦ by
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ (hc₁.trans_le (hμ_bounds x hx).1).ne', one_smul]
    exact ⟨m, pts, times', hch'.congr_field heq_field, h0, hm, k, hk, hpts_k⟩
  · rintro ⟨hp, hq, T, hT, hchain⟩
    have hp' := (isChainRecurrentOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds).mpr hp
    have hq' := (isChainRecurrentOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds).mpr hq
    have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds p hp.mem).1).trans_le (hμ_bounds p hp.mem).2
    refine ⟨hp', hq', c₂⁻¹ * T, mul_pos (inv_pos.mpr hc₂) hT, fun ε hε_cont hε_pos ↦ ?_⟩
    obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain ε hε_cont hε_pos
    have hch_eq : IsLocalGaugeChain U X ε (c₂ * (c₂⁻¹ * T)) m pts times := by
      rwa [mul_inv_cancel_left₀ hc₂.ne']
    obtain ⟨times', hch'⟩ := hch_eq.to_smul_of_pos_bdd hU hX1 hμ1 hc₁ hμ_bounds
      (mul_pos (inv_pos.mpr hc₂) hT)
    exact ⟨m, pts, times', hch', h0, hm, k, hk, hpts_k⟩

/-- Invariance of `ODE.chainTransitiveComponentOn` under positive bounded $C^l$ ($1 \le l$)
rescalings. -/
theorem chainTransitiveComponentOn_smul_eq_of_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) (p : E) :
    chainTransitiveComponentOn U (fun x ↦ μ x • X x) p = chainTransitiveComponentOn U X p := by
  ext q
  rw [mem_chainTransitiveComponentOn_iff, mem_chainTransitiveComponentOn_iff]
  exact chainTransitiveRelOn_smul_iff_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds

end BoundedRescalings

section LyapunovRescalings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise invariance of `ODE.IsLyapunovOn` under any strictly positive scalar factor
$\mu : E \to \mathbb{R}$ on $U$. -/
theorem isLyapunovOn_smul_iff_of_pos {l : ℕ∞} {U : Set E} {X : E → E} {μ : E → ℝ}
    (hμ_pos : ∀ x ∈ U, 0 < μ x) {τ : E → ℝ} :
    IsLyapunovOn l U (fun x ↦ μ x • X x) τ ↔ IsLyapunovOn l U X τ := by
  rw [isLyapunovOn_iff, isLyapunovOn_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have hpos : 0 < μ p := hμ_pos p hp
    rw [Dynamics.orbitalDeriv_smul]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩
  · refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun _ ↦ ?_
    have hpos : 0 < μ p := hμ_pos p hp
    rw [Dynamics.orbitalDeriv_smul, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hneg⟩ ↦ hneg) (fun ⟨hneg, _⟩ ↦ absurd hneg hpos.not_gt),
      fun hneg ↦ Or.inl ⟨hpos, hneg⟩⟩

/-- Invariance of `ODE.IsLyapunovOn` under positive bounded rescalings $0 < c_1 \le \mu(x) \le c_2$
on $U$. -/
theorem isLyapunovOn_smul_iff_of_pos_bdd {l : ℕ∞} {U : Set E} {X : E → E} {μ : E → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) {τ : E → ℝ} :
    IsLyapunovOn l U (fun x ↦ μ x • X x) τ ↔ IsLyapunovOn l U X τ :=
  isLyapunovOn_smul_iff_of_pos fun x hx ↦ hc₁.trans_le (hμ_bounds x hx).1

/-- Directional invariance of `ODE.IsCompleteLyapunovOn` under positive bounded $C^l$ ($1 \le l$)
rescalings: every complete $C^l$-Lyapunov function for $\mu \cdot X$ ($0 < c_1 \le \mu \le c_2$)
is a complete $C^l$-Lyapunov function for $X$. -/
theorem isCompleteLyapunovOn_of_smul_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U (fun x ↦ μ x • X x) τ) :
    IsCompleteLyapunovOn l U X τ := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ.of_le (by exact_mod_cast hl)
  have hR : chainRecurrentSetOn U (fun x ↦ μ x • X x) = chainRecurrentSetOn U X :=
    chainRecurrentSetOn_smul_eq_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds
  rw [isCompleteLyapunovOn_iff]
  refine ⟨(isLyapunovOn_smul_iff_of_pos_bdd hc₁ hμ_bounds).mp hτ.isLyapunovOn,
    fun p hp t ht hdom ↦ ?_, hR ▸ hτ.isNowhereDense_image, fun r hr ↦ ?_⟩
  · have hp' : p ∈ U \ chainRecurrentSetOn U (fun x ↦ μ x • X x) := by rwa [hR]
    obtain ⟨σ, -, hσ_pos, hσ_dom, hσ_eq⟩ := exists_pos_reparam_localFlow_smul hU hX1 hμ1 hc₁
      hμ_bounds ht hdom
    rw [← hσ_eq]
    exact hτ.strict_decrease hp' hσ_pos (hσ_dom σ ⟨hσ_pos.le, le_rfl⟩)
  · rw [← hR] at hr
    obtain ⟨p, hp, hS⟩ := hτ.levelSet_inter_chainRecurrentSetOn hr
    refine ⟨p, hR ▸ hp, ?_⟩
    rw [← hR, hS]
    exact chainTransitiveComponentOn_smul_eq_of_pos_bdd hl hU hX hμ hc₁ hμ_bounds p

/-- Full equivalence of `ODE.IsCompleteLyapunovOn` under positive bounded $C^l$ ($1 \le l$)
rescalings: $\tau$ is a complete $C^l$-Lyapunov function for $\mu \cdot X$ if and only if $\tau$
is a complete $C^l$-Lyapunov function for $X$. -/
theorem isCompleteLyapunovOn_smul_iff_of_pos_bdd {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ l X U)
    {μ : E → ℝ} (hμ : ContDiffOn ℝ l μ U) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hμ_bounds : ∀ x ∈ U, c₁ ≤ μ x ∧ μ x ≤ c₂) {τ : E → ℝ} :
    IsCompleteLyapunovOn l U (fun x ↦ μ x • X x) τ ↔ IsCompleteLyapunovOn l U X τ := by
  refine ⟨isCompleteLyapunovOn_of_smul_pos_bdd hl hU hX hμ hc₁ hμ_bounds, fun hτ ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact hτ.congr_field fun _ hx ↦ False.elim hx
  · have hc₂ : 0 < c₂ := (hc₁.trans_le (hμ_bounds x₀ hx₀).1).trans_le (hμ_bounds x₀ hx₀).2
    have hinv_cd : ContDiffOn ℝ l (fun x ↦ (μ x)⁻¹) U :=
      hμ.inv fun x hx ↦ (hc₁.trans_le (hμ_bounds x hx).1).ne'
    have hinv_bounds : ∀ x ∈ U, c₂⁻¹ ≤ (μ x)⁻¹ ∧ (μ x)⁻¹ ≤ c₁⁻¹ := fun x hx ↦
      ⟨inv_anti₀ (hc₁.trans_le (hμ_bounds x hx).1) (hμ_bounds x hx).2,
        inv_anti₀ hc₁ (hμ_bounds x hx).1⟩
    have heq : EqOn X (fun x ↦ (μ x)⁻¹ • (μ x • X x)) U := fun x hx ↦ by
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ (hc₁.trans_le (hμ_bounds x hx).1).ne', one_smul]
    exact isCompleteLyapunovOn_of_smul_pos_bdd hl hU (hμ.smul hX) hinv_cd (inv_pos.mpr hc₂)
      hinv_bounds (hτ.congr_field heq)

end LyapunovRescalings

/-! ### Part 2: Smooth proper exhaustions and complete positive rescalings -/

section ProperCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem mem_localFlowDomain_nonneg_of_proper_fderiv_bdd {U : Set E} (hU : IsOpen U)
    {Y : E → E} (hY : ContDiffOn ℝ 1 Y U) {ψ : E → ℝ} (hψ_diff : DifferentiableOn ℝ ψ U)
    (hψ_nonneg : ∀ x ∈ U, 0 ≤ ψ x) (hψ_proper : ∀ M ≥ 0, IsCompact {x ∈ U | ψ x ≤ M})
    {C : ℝ} (hC : 0 ≤ C) (hψ_bdd : ∀ x ∈ U, ‖fderiv ℝ ψ x (Y x)‖ ≤ C)
    {p : E} (hp : p ∈ U) {t : ℝ} (ht : 0 ≤ t) :
    (t, p) ∈ localFlowDomain U Y := by
  let S : Set ℝ := {s : ℝ | (s, p) ∈ localFlowDomain U Y}
  have h0S : (0 : ℝ) ∈ S := zero_mem_localFlowDomain hU hY hp
  have hS_open : IsOpen S := isOpen_localFlowDomain_slice U Y p
  have hS_ord : S.OrdConnected := ordConnected_localFlowDomain_slice U Y p
  by_contra ht_notMem
  have hbdd : BddAbove S := ⟨t, fun s hs ↦
    le_of_not_gt fun hts ↦ ht_notMem (hS_ord.out h0S hs ⟨ht, hts.le⟩)⟩
  let T_star : ℝ := sSup S
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hS_open 0 h0S
  have hδ2_mem : δ / 2 ∈ S := hδ_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hT_pos : 0 < T_star := (half_pos hδ_pos).trans_le (le_csSup hbdd hδ2_mem)
  have hIco_sub : ∀ s ∈ Ico 0 T_star, s ∈ S := by
    rintro s ⟨hs0, hs_lt⟩
    obtain ⟨u, huS, hsu⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hs_lt
    exact hS_ord.out h0S huS ⟨hs0, hsu.le⟩
  let M : ℝ := ψ p + C * T_star
  have hM_nonneg : 0 ≤ M := add_nonneg (hψ_nonneg p hp) (mul_nonneg hC hT_pos.le)
  let K : Set E := {x ∈ U | ψ x ≤ M}
  have hK_comp : IsCompact K := hψ_proper M hM_nonneg
  have hKU : K ⊆ U := fun _ hx ↦ hx.1
  have hmem_K : ∀ s ∈ Ico 0 T_star, localFlow U Y s p ∈ K := by
    intro s hs
    have hsS : s ∈ S := hIco_sub s hs
    refine ⟨localFlow_mem hsS, ?_⟩
    let φ : ℝ → ℝ := fun r ↦ ψ (localFlow U Y r p) - C * r
    have hderiv_φ : ∀ r ∈ Icc 0 s,
        HasDerivAt φ (fderiv ℝ ψ (localFlow U Y r p) (Y (localFlow U Y r p)) - C) r := by
      intro r hr
      have hrS : r ∈ S := hIco_sub r ⟨hr.1, hr.2.trans_lt hs.2⟩
      have hqU : localFlow U Y r p ∈ U := localFlow_mem hrS
      have hψ_at : DifferentiableAt ℝ ψ (localFlow U Y r p) :=
        hψ_diff.differentiableAt (hU.mem_nhds hqU)
      have hd1 := hψ_at.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_localFlow hU hY hrS)
      have hd2 : HasDerivAt (fun u : ℝ ↦ C * u) C r := by
        simpa using (hasDerivAt_id r).const_mul C
      exact hd1.sub hd2
    have hcont_φ : ContinuousOn φ (Icc 0 s) := fun r hr ↦
      (hderiv_φ r hr).continuousAt.continuousWithinAt
    have hanti : AntitoneOn φ (Icc 0 s) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont_φ
        (fun r hr ↦ (hderiv_φ r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        fun r hr ↦ by
          have hr_mem : r ∈ Icc 0 s := interior_subset hr
          rw [(hderiv_φ r hr_mem).deriv]
          have hrS : r ∈ S := hIco_sub r ⟨hr_mem.1, hr_mem.2.trans_lt hs.2⟩
          have hle : fderiv ℝ ψ (localFlow U Y r p) (Y (localFlow U Y r p)) ≤ C :=
            (le_norm_self _).trans (hψ_bdd _ (localFlow_mem hrS))
          linarith
    have hle0 : φ s ≤ φ 0 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hφ0 : φ 0 = ψ p := by simp [φ]
    rw [hφ0] at hle0
    have hCs : C * s ≤ C * T_star := mul_le_mul_of_nonneg_left hs.2.le hC
    dsimp only [φ, M] at hle0 ⊢
    linarith
  have hev := eventually_localFlow_notMem_of_bddAbove hU hY hp hbdd hK_comp hKU
  obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let s₀ : ℝ := (max 0 a + T_star) / 2
  have hs₀_Ico : s₀ ∈ Ico 0 T_star := by
    refine ⟨?_, ?_⟩
    · dsimp only [s₀]
      linarith [le_max_left 0 a]
    · dsimp only [s₀]
      linarith [max_lt hT_pos ha_lt]
  have hs₀_Ioo : s₀ ∈ Ioo a T_star := by
    refine ⟨?_, hs₀_Ico.2⟩
    dsimp only [s₀]
    linarith [le_max_right 0 a, max_lt hT_pos ha_lt]
  exact ha_sub hs₀_Ioo (hmem_K s₀ hs₀_Ico)

/-- Completeness criterion via proper exhaustion bounds: if $Y : E \to E$ is $C^1$ on an open
subset $U \subseteq E$ of a complete normed space, and $\psi : E \to \mathbb{R}$ is differentiable
and nonnegative on $U$, proper on $U$ (each sublevel set $\{x \in U \mid \psi(x) \le M\}$ for
$M \ge 0$ is compact), and satisfies `‖fderiv ℝ ψ x (Y x)‖ ≤ C` on $U$, then $Y$ is complete on
$U$. -/
theorem isCompleteOn_of_proper_fderiv_bdd {U : Set E} (hU : IsOpen U) {Y : E → E}
    (hY : ContDiffOn ℝ 1 Y U) {ψ : E → ℝ} (hψ_diff : DifferentiableOn ℝ ψ U)
    (hψ_nonneg : ∀ x ∈ U, 0 ≤ ψ x) (hψ_proper : ∀ M ≥ 0, IsCompact {x ∈ U | ψ x ≤ M})
    (hψ_bdd : ∃ C ≥ 0, ∀ x ∈ U, ‖fderiv ℝ ψ x (Y x)‖ ≤ C) :
    IsCompleteOn U Y := by
  obtain ⟨C, hC, hbdd⟩ := hψ_bdd
  have hbdd_neg : ∀ x ∈ U, ‖fderiv ℝ ψ x (-Y x)‖ ≤ C := fun x hx ↦ by
    rw [(fderiv ℝ ψ x).map_neg, norm_neg]
    exact hbdd x hx
  rw [isCompleteOn_iff]
  intro p hp t
  rcases le_total 0 t with ht | ht
  · exact mem_localFlowDomain_nonneg_of_proper_fderiv_bdd hU hY hψ_diff hψ_nonneg hψ_proper
      hC hbdd hp ht
  · have hneg := mem_localFlowDomain_nonneg_of_proper_fderiv_bdd hU hY.neg hψ_diff hψ_nonneg
      hψ_proper hC hbdd_neg hp (neg_nonneg.mpr ht)
    have h := (mem_localFlowDomain_neg_field_iff hU hY).mp hneg
    rwa [neg_neg] at h

end ProperCompleteness

section CompleteRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Auxiliary construction on `Opens.mk U hU` providing a shifted compact exhaustion, a subordinate
smooth partition of unity, and a smooth proper function extended by zero outside $U$. -/
private theorem exists_exhaustion_partition_proper {U : Set E} (hU : IsOpen U) :
    let M : Opens E := ⟨U, hU⟩
    ∃ (Kx : CompactExhaustion M) (ρ : SmoothPartitionOfUnity ℕ 𝓘(ℝ, E) M univ) (ψ : E → ℝ),
      (∀ j, tsupport (ρ j) ⊆ interior (Kx (j + 2)) \ Kx j) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ U ∧
      (∀ x ∈ U, 0 ≤ ψ x) ∧
      (∀ M_val ≥ 0, IsCompact {x ∈ U | ψ x ≤ M_val}) := by
  intro M
  have : LocallyCompactSpace M := hU.locallyCompactSpace
  let Kx' : CompactExhaustion M := CompactExhaustion.choice M
  let Kx : CompactExhaustion M := Kx'.shiftr
  let V_shell : ℕ → Set M := fun j ↦ interior (Kx (j + 2)) \ Kx j
  have hV_open : ∀ j, IsOpen (V_shell j) := fun j ↦
    isOpen_interior.sdiff (Kx.isCompact j).isClosed
  have hV_cover : (univ : Set M) ⊆ ⋃ j, V_shell j := by
    intro y _
    refine mem_iUnion.mpr ⟨Kx'.find y, ?_⟩
    obtain ⟨hy_in, hy_not⟩ := Kx'.mem_sdiff_shiftr_find y
    exact ⟨Kx.subset_interior_succ _ hy_in, hy_not⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V_shell hV_open hV_cover
  let ψM : M → ℝ := fun y ↦ ∑ᶠ j : ℕ, ρ j y • (j : ℝ)
  have hψM_mdiff : CMDiff (⊤ : ℕ∞) ψM :=
    ρ.contMDiff_finsum_smul fun _ _ _ ↦ contMDiffAt_const
  let ψ : E → ℝ := Subtype.val.extend ψM 0
  have hψ_eq : ∀ y : M, ψ y.val = ψM y := fun y ↦ Subtype.val_injective.extend_apply ψM 0 y
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ U := by
    intro x hx
    have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) ψ x :=
      (hψM_mdiff ⟨x, hx⟩).extend_subtypeVal 0
    exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt
  have hψ_nonneg : ∀ x ∈ U, 0 ≤ ψ x := by
    intro x hx
    rw [hψ_eq ⟨x, hx⟩]
    exact finsum_nonneg fun j ↦ mul_nonneg (ρ.nonneg j ⟨x, hx⟩) (Nat.cast_nonneg j)
  have hψ_proper : ∀ M_val ≥ 0, IsCompact {x ∈ U | ψ x ≤ M_val} := by
    intro M_val _
    obtain ⟨N, hN⟩ := exists_nat_gt M_val
    let subM : Set M := {y : M | ψM y ≤ M_val}
    have hsubM_closed : IsClosed subM := isClosed_le hψM_mdiff.continuous continuous_const
    have hsubM_le : subM ⊆ Kx (N + 2) := by
      intro y hy
      by_contra hy_notK
      have hge_N : ∀ j ∈ ρ.finsupport y, (N : ℝ) ≤ (j : ℝ) := by
        intro j hj
        by_contra! hj_lt
        have hj_le : j + 2 ≤ N + 2 := by
          have : j < N := by exact_mod_cast hj_lt
          omega
        have hy_supp : y ∈ tsupport (ρ j) :=
          subset_tsupport _ ((ρ.mem_finsupport y).mp hj)
        have hy_V : y ∈ V_shell j := hρ_sub j hy_supp
        exact hy_notK (Kx.subset hj_le (interior_subset hy_V.1))
      have hsum_eq : ψM y = ∑ j ∈ ρ.finsupport y, ρ j y * (j : ℝ) :=
        (ρ.sum_finsupport_smul_eq_finsum y fun j _ ↦ (j : ℝ)).symm
      have hge : (N : ℝ) ≤ ψM y := by
        calc (N : ℝ) = (∑ j ∈ ρ.finsupport y, ρ j y) * (N : ℝ) := by
              rw [ρ.sum_finsupport y (mem_univ y), one_mul]
          _ = ∑ j ∈ ρ.finsupport y, ρ j y * (N : ℝ) := Finset.sum_mul _ _ _
          _ ≤ ∑ j ∈ ρ.finsupport y, ρ j y * (j : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hge_N j hj) (ρ.nonneg j y)
          _ = ψM y := hsum_eq.symm
      have hy_le : ψM y ≤ M_val := hy
      linarith
    have hsubM_comp : IsCompact subM :=
      (Kx.isCompact (N + 2)).of_isClosed_subset hsubM_closed hsubM_le
    have himg : (Subtype.val : M → E) '' subM = {x ∈ U | ψ x ≤ M_val} := by
      ext x
      simp only [mem_image, Subtype.exists, subM, mem_ofPred_eq]
      constructor
      · rintro ⟨a, haU, ha_le, rfl⟩
        exact ⟨haU, (hψ_eq ⟨a, haU⟩).symm ▸ ha_le⟩
      · rintro ⟨hxU, hx_le⟩
        exact ⟨x, hxU, (hψ_eq ⟨x, hxU⟩) ▸ hx_le, rfl⟩
    rw [← himg]
    exact hsubM_comp.image continuous_subtypeVal
  exact ⟨Kx, ρ, ψ, hρ_sub, hψ_cd, hψ_nonneg, hψ_proper⟩

/-- Smooth proper exhaustion and locally finite smooth partition of unity on any open subset
$U \subseteq E$ of a finite-dimensional real normed space: there exist a compact exhaustion
$(K_j)_{j \in \mathbb{N}}$ of $U$ with $K_j \subseteq \mathrm{interior}(K_{j+1})$ and
$\bigcup_j \mathrm{interior}(K_j) = U$, a locally finite family of smooth functions
$\chi_j : E \to \mathbb{R}$ on $U$ taking values in $[0, 1]$ with compact topological supports
contained in $U$ and $\sum_j \chi_j(x) = 1$ on $U$, and a smooth nonnegative function
$\psi : E \to \mathbb{R}$ on $U$ whose sublevel sets $\{x \in U \mid \psi(x) \le M\}$ ($M \ge 0$)
are compact. -/
theorem exists_contDiffOn_proper_exhaustion {U : Set E} (hU : IsOpen U) :
    ∃ (K : ℕ → Set E) (χ : ℕ → E → ℝ) (ψ : E → ℝ),
      (∀ j, IsCompact (K j) ∧ K j ⊆ U ∧ K j ⊆ interior (K (j + 1))) ∧
      (⋃ j, interior (K j)) = U ∧
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (χ j) U ∧ (∀ x ∈ U, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧
        IsCompact (tsupport (χ j)) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ {j : ℕ | (V ∩ support (χ j)).Nonempty}.Finite) ∧
      (∀ x ∈ U, ∑ᶠ j, χ j x = 1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ U ∧
      (∀ x ∈ U, 0 ≤ ψ x) ∧
      (∀ M_val ≥ 0, IsCompact {x ∈ U | ψ x ≤ M_val}) := by
  let M : Opens E := ⟨U, hU⟩
  obtain ⟨Kx, ρ, ψ, hρ_sub, hψ_cd, hψ_nonneg, hψ_proper⟩ := exists_exhaustion_partition_proper hU
  let K : ℕ → Set E := fun j ↦ (Subtype.val : M → E) '' Kx (j + 1)
  let χ : ℕ → E → ℝ := fun j ↦ Subtype.val.extend (ρ j) 0
  have hχ_eq : ∀ j (y : M), χ j y.val = ρ j y := fun j y ↦
    Subtype.val_injective.extend_apply (ρ j) 0 y
  have hopen_img : ∀ S : Set M, IsOpen S → IsOpen ((Subtype.val : M → E) '' S) :=
    fun S hS ↦ hU.isOpenEmbedding_subtypeVal.isOpenMap S hS
  have hK_props : ∀ j, IsCompact (K j) ∧ K j ⊆ U ∧ K j ⊆ interior (K (j + 1)) := by
    intro j
    refine ⟨(Kx.isCompact (j + 1)).image continuous_subtypeVal,
      by rintro _ ⟨y, -, rfl⟩; exact y.property, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hsub : (Subtype.val : M → E) '' interior (Kx (j + 2)) ⊆ interior (K (j + 1)) :=
      (hopen_img _ isOpen_interior).subset_interior_iff.mpr (image_mono interior_subset)
    exact hsub ⟨y, Kx.subset_interior_succ (j + 1) hy, rfl⟩
  have hK_union : (⋃ j, interior (K j)) = U := by
    refine Subset.antisymm (iUnion_subset fun j ↦ interior_subset.trans (hK_props j).2.1) ?_
    intro x hx
    obtain ⟨m, hm⟩ := Kx.exists_mem ⟨x, hx⟩
    refine mem_iUnion.mpr ⟨m + 1, ?_⟩
    have hm1 : (⟨x, hx⟩ : M) ∈ Kx (m + 1) := Kx.subset (Nat.le_succ m) hm
    exact (hK_props m).2.2 ⟨⟨x, hx⟩, hm1, rfl⟩
  have hχ_props : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (χ j) U ∧ (∀ x ∈ U, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧
      IsCompact (tsupport (χ j)) ∧ tsupport (χ j) ⊆ U := by
    intro j
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (χ j) U := by
      intro x hx
      have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (χ j) x :=
        ((ρ j).contMDiff ⟨x, hx⟩).extend_subtypeVal 0
      exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt
    have hbds : ∀ x ∈ U, 0 ≤ χ j x ∧ χ j x ≤ 1 := fun x hx ↦ by
      rw [hχ_eq j ⟨x, hx⟩]
      exact ⟨ρ.nonneg j ⟨x, hx⟩, ρ.le_one j ⟨x, hx⟩⟩
    have htsuppM_comp : IsCompact (tsupport (ρ j)) :=
      (Kx.isCompact (j + 2)).of_isClosed_subset (isClosed_tsupport _)
        ((hρ_sub j).trans (sdiff_subset.trans interior_subset))
    let Cj : Set E := (Subtype.val : M → E) '' tsupport (ρ j)
    have hCj_comp : IsCompact Cj := htsuppM_comp.image continuous_subtypeVal
    have hCj_U : Cj ⊆ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
    have hsupp_sub : support (χ j) ⊆ Cj := by
      intro x hx_supp
      by_cases hxU : x ∈ U
      · rw [mem_support, hχ_eq j ⟨x, hxU⟩] at hx_supp
        exact ⟨⟨x, hxU⟩, subset_tsupport _ hx_supp, rfl⟩
      · have hnot : ¬ ∃ y : M, y.val = x := fun ⟨y, hy⟩ ↦ hxU (hy ▸ y.property)
        have h0 : χ j x = 0 := Function.extend_apply' _ _ _ hnot
        exact False.elim (hx_supp h0)
    have htsupp_sub : tsupport (χ j) ⊆ Cj := closure_minimal hsupp_sub hCj_comp.isClosed
    exact ⟨hcd, hbds, hCj_comp.of_isClosed_subset (isClosed_tsupport _) htsupp_sub,
      htsupp_sub.trans hCj_U⟩
  have hχ_lf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ {j : ℕ | (V ∩ support (χ j)).Nonempty}.Finite := by
    intro x hx
    obtain ⟨VM, hVM_nhds, hVM_fin⟩ := ρ.locallyFinite ⟨x, hx⟩
    obtain ⟨WM, hWM_sub, hWM_open, hxWM⟩ := _root_.mem_nhds_iff.mp hVM_nhds
    let V : Set E := (Subtype.val : M → E) '' WM
    have hV_open : IsOpen V := hopen_img WM hWM_open
    have hV_U : V ⊆ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
    refine ⟨V, hV_open.mem_nhds ⟨⟨x, hx⟩, hxWM, rfl⟩, hV_U, hVM_fin.subset fun j hj ↦ ?_⟩
    rcases hj with ⟨z, ⟨y, hyWM, rfl⟩, hz_supp⟩
    rw [mem_support, hχ_eq j y] at hz_supp
    exact ⟨y, hz_supp, hWM_sub hyWM⟩
  have hχ_sum : ∀ x ∈ U, ∑ᶠ j, χ j x = 1 := fun x hx ↦ by
    have hfun : (fun j ↦ χ j x) = fun j ↦ ρ j ⟨x, hx⟩ := funext fun j ↦ hχ_eq j ⟨x, hx⟩
    rw [hfun]
    exact ρ.sum_eq_one (mem_univ (⟨x, hx⟩ : M))
  exact ⟨K, χ, ψ, hK_props, hK_union, hχ_props, hχ_lf, hχ_sum, hψ_cd, hψ_nonneg, hψ_proper⟩

/-- Smooth complete positive rescaling relative to a compact set: for any open subset
$U \subseteq E$ of a finite-dimensional real normed space, any compact subset $K \subseteq U$, and
any $C^1$ vector field $X : E \to E$ on $U$, there exist a function $\mu : E \to \mathbb{R}$ and
an open neighborhood $W$ of $K$ with $W \subseteq U$ such that $\mu$ is $C^\infty$ on $U$, takes
values in $(0, 1]$ on $U$, equals $1$ on $W$, and makes `fun x ↦ μ x • X x` complete on $U$. -/
theorem exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) :
    ∃ (μ : E → ℝ) (W : Set E), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ U ∧
      (∀ x ∈ U, 0 < μ x ∧ μ x ≤ 1) ∧
      (∀ x ∈ W, μ x = 1) ∧
      IsCompleteOn U (fun x ↦ μ x • X x) := by
  let M : Opens E := ⟨U, hU⟩
  obtain ⟨Kx, ρ, ψ, hρ_sub, hψ_cd, hψ_nonneg, hψ_proper⟩ := exists_exhaustion_partition_proper hU
  have hψ_diff : DifferentiableOn ℝ ψ U :=
    (hψ_cd.of_le (by simp)).differentiableOn one_ne_zero
  -- Continuity of `ϕ(x) := ‖fderiv ℝ ψ x (X x)‖` on `U`
  let ϕ : E → ℝ := fun x ↦ ‖fderiv ℝ ψ x (X x)‖
  have hϕ_cont : ContinuousOn ϕ U := by
    have hfdw_cd : ContDiffOn ℝ 1 (fderivWithin ℝ ψ U) U :=
      hψ_cd.fderivWithin hU.uniqueDiffOn (m := 1) (by simp)
    have happ_cont : ContinuousOn (fun x ↦ fderivWithin ℝ ψ U x (X x)) U :=
      hfdw_cd.continuousOn.clm_apply hX.continuousOn
    have happ_eq : EqOn (fun x ↦ fderiv ℝ ψ x (X x)) (fun x ↦ fderivWithin ℝ ψ U x (X x)) U :=
      fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hU hx]
    exact continuous_norm.comp_continuousOn (happ_cont.congr happ_eq)
  -- Bound `ϕ` on each compact support `Cj := Subtype.val '' tsupport (ρ j)`
  let C_supp : ℕ → Set E := fun j ↦ (Subtype.val : M → E) '' tsupport (ρ j)
  have hC_comp : ∀ j, IsCompact (C_supp j) := fun j ↦
    ((Kx.isCompact (j + 2)).of_isClosed_subset (isClosed_tsupport _)
      ((hρ_sub j).trans (sdiff_subset.trans interior_subset))).image continuous_subtypeVal
  have hC_U : ∀ j, C_supp j ⊆ U := fun j ↦ by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hex_M : ∀ j, ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ C_supp j, ϕ x ≤ b := by
    intro j
    obtain ⟨b, hb⟩ := ((hC_comp j).image_of_continuousOn (hϕ_cont.mono (hC_U j))).bddAbove
    exact ⟨max 0 b, le_max_left 0 b, fun x hx ↦ (hb ⟨x, hx, rfl⟩).trans (le_max_right 0 b)⟩
  choose M_bd hM_nonneg hM_le using hex_M
  -- Construct `f₀(x) = ∑_j ρ_j(x) / (1 + M_bd j)` on `U`
  let f₀M : M → ℝ := fun y ↦ ∑ᶠ j : ℕ, ρ j y • (1 + M_bd j)⁻¹
  have hf₀M_mdiff : CMDiff (⊤ : ℕ∞) f₀M :=
    ρ.contMDiff_finsum_smul fun _ _ _ ↦ contMDiffAt_const
  let f₀ : E → ℝ := Subtype.val.extend f₀M 0
  have hf₀_eq : ∀ y : M, f₀ y.val = f₀M y := fun y ↦ Subtype.val_injective.extend_apply f₀M 0 y
  have hf₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₀ U := by
    intro x hx
    have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f₀ x :=
      (hf₀M_mdiff ⟨x, hx⟩).extend_subtypeVal 0
    exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt
  have hf₀_sum : ∀ y : M, f₀ y.val = ∑ j ∈ ρ.finsupport y, ρ j y * (1 + M_bd j)⁻¹ := fun y ↦
    (hf₀_eq y).trans (ρ.sum_finsupport_smul_eq_finsum y fun j _ ↦ (1 + M_bd j)⁻¹).symm
  have hf₀_pos : ∀ x ∈ U, 0 < f₀ x := by
    intro x hx
    let y : M := ⟨x, hx⟩
    obtain ⟨j₀, hj₀_pos⟩ := ρ.exists_pos_of_mem (mem_univ y)
    have hj₀_mem : j₀ ∈ ρ.finsupport y := (ρ.mem_finsupport y).mpr hj₀_pos.ne'
    have h1M_pos : 0 < 1 + M_bd j₀ := by linarith [hM_nonneg j₀]
    have hterm_pos : 0 < ρ j₀ y * (1 + M_bd j₀)⁻¹ := mul_pos hj₀_pos (inv_pos.mpr h1M_pos)
    have hle_sum : ρ j₀ y * (1 + M_bd j₀)⁻¹ ≤ ∑ j ∈ ρ.finsupport y, ρ j y * (1 + M_bd j)⁻¹ :=
      Finset.single_le_sum (f := fun j ↦ ρ j y * (1 + M_bd j)⁻¹)
        (fun j _ ↦ mul_nonneg (ρ.nonneg j y) (inv_nonneg.mpr (by linarith [hM_nonneg j])))
        hj₀_mem
    change 0 < f₀ y.val
    rw [hf₀_sum y]
    exact hterm_pos.trans_le hle_sum
  have hf₀_le_one : ∀ x ∈ U, f₀ x ≤ 1 := by
    intro x hx
    let y : M := ⟨x, hx⟩
    change f₀ y.val ≤ 1
    calc f₀ y.val = ∑ j ∈ ρ.finsupport y, ρ j y * (1 + M_bd j)⁻¹ := hf₀_sum y
      _ ≤ ∑ j ∈ ρ.finsupport y, ρ j y := Finset.sum_le_sum fun j _ ↦ by
          have hinv : (1 + M_bd j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hM_nonneg j])
          exact (mul_le_mul_of_nonneg_left hinv (ρ.nonneg j y)).trans_eq (mul_one _)
      _ = 1 := ρ.sum_finsupport y (mem_univ y)
  have hf₀_ϕ_le : ∀ x ∈ U, f₀ x * ϕ x ≤ 1 := by
    intro x hx
    let y : M := ⟨x, hx⟩
    change f₀ y.val * ϕ x ≤ 1
    calc f₀ y.val * ϕ x = ∑ j ∈ ρ.finsupport y, ρ j y * (1 + M_bd j)⁻¹ * ϕ x := by
          rw [hf₀_sum y, Finset.sum_mul]
      _ ≤ ∑ j ∈ ρ.finsupport y, ρ j y := Finset.sum_le_sum fun j hj ↦ by
          have hy_tsupp : y ∈ tsupport (ρ j) := subset_tsupport _ ((ρ.mem_finsupport y).mp hj)
          have hx_C : x ∈ C_supp j := ⟨y, hy_tsupp, rfl⟩
          have hϕ_le : ϕ x ≤ 1 + M_bd j := (hM_le j x hx_C).trans (by linarith)
          have h1M_pos : 0 < 1 + M_bd j := by linarith [hM_nonneg j]
          have hprod_le : (1 + M_bd j)⁻¹ * ϕ x ≤ 1 := by
            calc (1 + M_bd j)⁻¹ * ϕ x ≤ (1 + M_bd j)⁻¹ * (1 + M_bd j) :=
                  mul_le_mul_of_nonneg_left hϕ_le (inv_nonneg.mpr h1M_pos.le)
              _ = 1 := inv_mul_cancel₀ h1M_pos.ne'
          calc ρ j y * (1 + M_bd j)⁻¹ * ϕ x = ρ j y * ((1 + M_bd j)⁻¹ * ϕ x) := mul_assoc _ _ _
            _ ≤ ρ j y * 1 := mul_le_mul_of_nonneg_left hprod_le (ρ.nonneg j y)
            _ = ρ j y := mul_one _
      _ = 1 := ρ.sum_finsupport y (mem_univ y)
  -- Blend `1` and `f₀` using a smooth cutoff equal to `1` on an open neighborhood `W` of `K`
  have hK_subM : IsCompact ((Subtype.val : M → E) ⁻¹' K) := by
    suffices IsCompact ((Subtype.val : M → E) '' ((Subtype.val : M → E) ⁻¹' K)) from
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr this
    have himg : (Subtype.val : M → E) '' ((Subtype.val : M → E) ⁻¹' K) = K := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hKU hx, hx⟩⟩
    rwa [himg]
  obtain ⟨j₀, hj₀_sub⟩ := Kx.exists_superset_of_isCompact hK_subM
  let W : Set E := (Subtype.val : M → E) '' interior (Kx (j₀ + 1))
  let L₁ : Set E := (Subtype.val : M → E) '' Kx (j₀ + 1)
  let V₂ : Set E := (Subtype.val : M → E) '' interior (Kx (j₀ + 2))
  let L₂ : Set E := (Subtype.val : M → E) '' Kx (j₀ + 2)
  have hW_open : IsOpen W :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap (interior (Kx (j₀ + 1))) isOpen_interior
  have hV₂_open : IsOpen V₂ :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap (interior (Kx (j₀ + 2))) isOpen_interior
  have hL₁_comp : IsCompact L₁ := (Kx.isCompact (j₀ + 1)).image continuous_subtypeVal
  have hL₂_comp : IsCompact L₂ := (Kx.isCompact (j₀ + 2)).image continuous_subtypeVal
  have hKW : K ⊆ W := fun x hx ↦
    ⟨⟨x, hKU hx⟩, Kx.subset_interior_succ j₀ (hj₀_sub hx), rfl⟩
  have hWL₁ : W ⊆ L₁ := image_mono interior_subset
  have hL₁V₂ : L₁ ⊆ V₂ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Kx.subset_interior_succ (j₀ + 1) hy, rfl⟩
  have hV₂L₂ : V₂ ⊆ L₂ := image_mono interior_subset
  have hL₂U : L₂ ⊆ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hWU : W ⊆ U := (hWL₁.trans (hL₁V₂.trans hV₂L₂)).trans hL₂U
  obtain ⟨θ, hθ_cd, hθ_range, hθ_supp, hθ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV₂_open hL₁_comp.isClosed hL₁V₂
  have hθ_bds : ∀ x : E, 0 ≤ θ x ∧ θ x ≤ 1 := fun x ↦ hθ_range (mem_range_self x)
  let μ : E → ℝ := fun x ↦ θ x + (1 - θ x) * f₀ x
  have hμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) μ U :=
    hθ_cd.contDiffOn.add ((contDiffOn_const.sub hθ_cd.contDiffOn).mul hf₀_cd)
  have hμ_bds : ∀ x ∈ U, 0 < μ x ∧ μ x ≤ 1 := by
    intro x hx
    obtain ⟨hθ0, hθ1⟩ := hθ_bds x
    have hfpos := hf₀_pos x hx
    have hfle := hf₀_le_one x hx
    refine ⟨?_, ?_⟩
    · have hmin_pos : 0 < min 1 (f₀ x) := lt_min one_pos hfpos
      have hmin_le : min 1 (f₀ x) ≤ μ x := by
        calc min 1 (f₀ x) = θ x * min 1 (f₀ x) + (1 - θ x) * min 1 (f₀ x) := by ring
          _ ≤ θ x * 1 + (1 - θ x) * f₀ x :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ0)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hθ1))
          _ = μ x := by dsimp only [μ]; rw [mul_one]
      exact hmin_pos.trans_le hmin_le
    · calc μ x = θ x + (1 - θ x) * f₀ x := rfl
        _ ≤ θ x + (1 - θ x) * 1 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hfle (sub_nonneg.mpr hθ1)) (θ x)
        _ = 1 := by ring
  have hμ_eq_one : ∀ x ∈ W, μ x = 1 := fun x hx ↦ by
    have h1 : θ x = 1 := (hθ_one x).mp (hWL₁ hx)
    dsimp only [μ]
    rw [h1]
    ring
  -- Bound `‖fderiv ℝ ψ x (μ x • X x)‖` uniformly across `L₂` and `U \ L₂`
  obtain ⟨B₀, hB₀⟩ := (hL₂_comp.image_of_continuousOn (hϕ_cont.mono hL₂U)).bddAbove
  let C_tot : ℝ := max 1 B₀
  have hC_tot_nonneg : 0 ≤ C_tot := zero_le_one.trans (le_max_left 1 B₀)
  have hμX_bdd : ∀ x ∈ U, ‖fderiv ℝ ψ x (μ x • X x)‖ ≤ C_tot := by
    intro x hx
    obtain ⟨hμ_pos, hμ_le1⟩ := hμ_bds x hx
    rw [(fderiv ℝ ψ x).map_smul, norm_smul, Real.norm_of_nonneg hμ_pos.le]
    change μ x * ϕ x ≤ C_tot
    by_cases hxL₂ : x ∈ L₂
    · calc μ x * ϕ x ≤ 1 * ϕ x := mul_le_mul_of_nonneg_right hμ_le1 (norm_nonneg _)
        _ = ϕ x := one_mul _
        _ ≤ B₀ := hB₀ ⟨x, hxL₂, rfl⟩
        _ ≤ C_tot := le_max_right 1 B₀
    · have hx_notV₂ : x ∉ V₂ := fun hxV ↦ hxL₂ (hV₂L₂ hxV)
      rw [← hθ_supp, notMem_support] at hx_notV₂
      have hμ_f₀ : μ x = f₀ x := by dsimp only [μ]; rw [hx_notV₂]; ring
      rw [hμ_f₀]
      exact (hf₀_ϕ_le x hx).trans (le_max_left 1 B₀)
  have hμ1 : ContDiffOn ℝ 1 μ U := hμ_cd.of_le (by simp)
  have hcomp : IsCompleteOn U (fun x ↦ μ x • X x) :=
    isCompleteOn_of_proper_fderiv_bdd hU (hμ1.smul hX) hψ_diff hψ_nonneg hψ_proper
      ⟨C_tot, hC_tot_nonneg, hμX_bdd⟩
  exact ⟨μ, W, hW_open, hKW, hWU, hμ_cd, hμ_bds, hμ_eq_one, hcomp⟩

/-- Smooth complete positive rescaling on an arbitrary open subset $U \subseteq E$: every $C^1$
vector field $X : E \to E$ on open $U$ admits a smooth factor $\mu : E \to \mathbb{R}$ on $U$ with
$0 < \mu(x) \le 1$ on $U$ such that `fun x ↦ μ x • X x` is complete on $U$. -/
theorem exists_contDiffOn_pos_le_one_isCompleteOn_smul
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) :
    ∃ μ : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) μ U ∧
      (∀ x ∈ U, 0 < μ x ∧ μ x ≤ 1) ∧
      IsCompleteOn U (fun x ↦ μ x • X x) := by
  obtain ⟨μ, -, -, -, -, hμ_cd, hμ_bds, -, hcomp⟩ :=
    exists_contDiffOn_pos_eq_one_nhds_isCompleteOn_smul hU isCompact_empty (empty_subset U) hX
  exact ⟨μ, hμ_cd, hμ_bds, hcomp⟩

end CompleteRescaling

end ODE
