module

public import PaperLib.Probability.RoughPath.Coboundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gubinelli's Sewing Lemma, Young Integration, and Critical Divergence

Gubinelli's sewing map $\mathcal{I}\Xi$, superlinear uniqueness under continuous controls,
convergence of dyadic and vanishing-mesh Riemann partition sums in Banach spaces, full Chasles
additivity and linearity of $\mathcal{I}\Xi$, Euclidean-time `HasSewingBoundOn` sewing and Hölder
inheritance, Young integration in the regime $\alpha + \beta > 1$ and consistency with Bochner
interval integrals for $C^1$ integrators, and divergence at the critical exponent $\theta = 1$.

## Main declarations

- `RoughPath.sewingMap`: Gubinelli's sewing map $\mathcal{I}\Xi$, guarded by $0$ when dyadic sums
  diverge and extended antisymmetrically for $t < s$, with exactness
  `RoughPath.sewingMap_chordalIncrement` on chordal increments.
- `RoughPath.eq_of_isOrderedAdditiveOn_of_continuousOn_control`,
  `RoughPath.tendsto_dyadicGermSum_sewingMap`, `RoughPath.tendsto_partitionGermSum_sewingMap`,
  `RoughPath.isChaslesAdditiveOn_sewingMap`, `RoughPath.sewingMap_linear_comb`,
  `RoughPath.HasSewingBoundOn`: uniqueness, dyadic and vanishing-mesh convergence, remainder
  bounds, Chasles additivity, linearity, and Euclidean-time sewing.
- `RoughPath.youngGerm`, `RoughPath.youngGerm_diag`, `RoughPath.youngIntegral`,
  `RoughPath.youngIntegral_diag`, `RoughPath.youngIntegral_swap`,
  `RoughPath.isChaslesAdditiveOn_youngIntegral`, `RoughPath.norm_youngIntegral_sub_youngGerm_le`,
  `RoughPath.norm_youngIntegral_le`, `RoughPath.youngIntegral_eq_intervalIntegral`: left-point
  Young germ, Young integral increment $\int_s^t Y\,\mathrm{d}X$, unconditional diagonal vanishing
  and endpoint antisymmetry, Chasles additivity, local and total norm bounds (plus `HolderOnWith`
  bridges), and Bochner–Stieltjes consistency for continuously differentiable integrators.
- `RoughPath.criticalLogGerm`, `RoughPath.germCoboundary_criticalLogGerm_bounds`,
  `RoughPath.dyadicGermSum_criticalLogGerm_zero_one`,
  `RoughPath.tendsto_dyadicGermSum_criticalLogGerm_atBot`: continuous $\theta = 1$ counterexample
  with $\mathcal{D}_n \Xi_{\mathrm{crit}}(0, 1) = -n \to -\infty$.

## References

- L. C. Young, *An inequality of the Hölder type, connected with Stieltjes integration*,
  Acta Math. **67** (1936), 251–282.
- M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. **216** (2004), no. 1, 86–140.
- D. Feyel and A. de La Pradelle, *Curvilinear integrals along enriched paths*,
  Electron. J. Probab. **11** (2006), 860–892.
- P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Universitext, Springer, 2020.
* B. L. S. Prakasa Rao, *Minimum $L_1$-norm estimation for fractional Ornstein-Uhlenbeck process
  driven by a Gaussian process*, arXiv:2208.04366 (2022) (source licensed under CC BY 4.0).
-/

public section
open scoped NNReal Topology

namespace RoughPath

section SewingMap
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E]
/-- Gubinelli's sewing map $\mathcal{I}\Xi(s, t)$, guarded by $0$ when non-convergent and extended
antisymmetrically for $t < s$. -/
noncomputable def sewingMap (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) : E := by
  classical exact if st.1 ≤ st.2 then
    if ∃ L, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ st) Filter.atTop (𝓝 L) then
      Filter.limUnder Filter.atTop (fun n ↦ dyadicGermSum n Ξ st) else 0
  else -(if ∃ L, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (st.2, st.1)) Filter.atTop (𝓝 L) then
      Filter.limUnder Filter.atTop (fun n ↦ dyadicGermSum n Ξ (st.2, st.1)) else 0)

/-- Explicit equational unfolding of `RoughPath.sewingMap`. -/
theorem sewingMap_def (Ξ : ℝ × ℝ → E) (st : ℝ × ℝ) :
    sewingMap Ξ st = let _ := Classical.propDecidable
      if st.1 ≤ st.2 then
        if ∃ L, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ st) Filter.atTop (𝓝 L) then
          Filter.limUnder Filter.atTop (fun n ↦ dyadicGermSum n Ξ st) else 0
      else -(if ∃ L, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (st.2, st.1)) Filter.atTop (𝓝 L)
        then Filter.limUnder Filter.atTop (fun n ↦ dyadicGermSum n Ξ (st.2, st.1)) else 0) :=
  by rfl

/-- Evaluation of `RoughPath.sewingMap` when $(\mathcal{D}_n \Xi(s, t))_{n \ge 0}$ converges. -/
theorem sewingMap_of_tendsto_of_le [T2Space E] {Ξ : ℝ × ℝ → E} {s t : ℝ} {L : E} (hst : s ≤ t)
    (hL : Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, t)) Filter.atTop (𝓝 L)) :
    sewingMap Ξ (s, t) = L := by
  classical
  have hex : ∃ M, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, t)) Filter.atTop (𝓝 M) := ⟨L, hL⟩
  simp only [sewingMap, hst, hex, ↓reduceIte, hL.limUnder_eq]

/-- Guarded fallback `sewingMap Ξ (s, t) = 0` when the dyadic sums diverge. -/
theorem sewingMap_of_not_tendsto_of_le {Ξ : ℝ × ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hnot : ¬ ∃ L, Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, t)) Filter.atTop (𝓝 L)) :
    sewingMap Ξ (s, t) = 0 := by classical simp only [sewingMap, hst, hnot, ↓reduceIte]

/-- Antisymmetric extension of `RoughPath.sewingMap` for $t < s$. -/
theorem sewingMap_swap_of_lt (Ξ : ℝ × ℝ → E) {s t : ℝ} (hts : t < s) :
    sewingMap Ξ (s, t) = -sewingMap Ξ (t, s) := by
  classical simp [sewingMap, hts.le, not_le.mpr hts]

/-- Exactness $\mathcal{I}(\delta_1 f)(s, t) = f(t) - f(s)$ on every chordal increment. -/
@[simp, grind =] theorem sewingMap_chordalIncrement [T2Space E] (f : ℝ → E) (st : ℝ × ℝ) :
    sewingMap (chordalIncrement f) st = f st.2 - f st.1 := by
  rcases st with ⟨s, t⟩; rcases le_or_gt s t with hst | hts
  · refine sewingMap_of_tendsto_of_le hst ?_
    simp_rw [dyadicGermSum_chordalIncrement]; exact tendsto_const_nhds
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_of_tendsto_of_le hts.le
      (by simp_rw [dyadicGermSum_chordalIncrement]; exact tendsto_const_nhds)]; abel

/-- The sewing map of the zero germ vanishes identically. -/
@[simp, grind =] theorem sewingMap_zero [T2Space E] (st : ℝ × ℝ) :
    sewingMap (0 : ℝ × ℝ → E) st = 0 := by
  have h : chordalIncrement (0 : ℝ → E) = 0 := by ext; simp [chordalIncrement_apply]
  simpa only [h, chordalIncrement_apply, Pi.zero_apply, sub_self] using
    sewingMap_chordalIncrement (0 : ℝ → E) st

/-- Congruence of `RoughPath.sewingMap` for germs agreeing on ordered pairs in $[a, b]$. -/
theorem sewingMap_congr_on {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b : ℝ}
    (hΞ : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → Ξ₁ (s, t) = Ξ₂ (s, t))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap Ξ₁ (s, t) = sewingMap Ξ₂ (s, t) := by
  have hsum : (fun n ↦ dyadicGermSum n Ξ₁ (s, t)) = fun n ↦ dyadicGermSum n Ξ₂ (s, t) := by
    ext n; simp only [dyadicGermSum_apply, partitionGermSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ hΞ ?_ ?_ ?_
    · exact hs.trans (dyadicInterpNode_mem_Icc n hst k.castSucc).1
    · exact monotone_dyadicInterpNode n hst (Fin.castSucc_le_succ k)
    · exact (dyadicInterpNode_mem_Icc n hst k.succ).2.trans ht
  classical
  simp only [sewingMap_def, hst, ↓reduceIte, hsum]
end SewingMap

section SewingUniquenessAndRefinement
variable {E : Type*} [NormedAddCommGroup E]
/-- Uniqueness in Gubinelli's sewing lemma under a continuous superadditive control $\omega$ on
$[a, b]$ with $\theta > 1$. -/
theorem eq_of_isOrderedAdditiveOn_of_continuousOn_control {a b C₁ C₂ θ : ℝ}
    {ω : ℝ × ℝ → ℝ≥0} {Ξ I₁ I₂ : ℝ × ℝ → E} (hω : IsControlOn ω (Set.Icc a b))
    (hcont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b)) (hθ : 1 < θ)
    (hI₁ : IsOrderedAdditiveOn I₁ (Set.Icc a b)) (hI₂ : IsOrderedAdditiveOn I₂ (Set.Icc a b))
    (hb₁ : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖I₁ (s, t) - Ξ (s, t)‖ ≤ C₁ * (ω (s, t) : ℝ) ^ θ)
    (hb₂ : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖I₂ (s, t) - Ξ (s, t)‖ ≤ C₂ * (ω (s, t) : ℝ) ^ θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → I₁ (s, t) = I₂ (s, t) := by
  intro s t hs ht hst; let C : ℝ≥0 := Real.toNNReal (max C₁ 0 + max C₂ 0)
  refine sub_eq_zero.mp (eq_zero_of_additive_of_continuousOn_control_rpow_le
    (Ξ := I₁ - I₂) (C := C) hω hcont (hI₁.sub hI₂) (fun u v hu hv huv ↦ ?_) hθ hs ht hst)
  have hC : C₁ + C₂ ≤ (C : ℝ) := by
    simp only [C, Real.coe_toNNReal _ (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    linarith [le_max_left C₁ 0, le_max_left C₂ 0]
  calc ‖(I₁ - I₂) (u, v)‖ = ‖(I₁ (u, v) - Ξ (u, v)) - (I₂ (u, v) - Ξ (u, v))‖ := by
        simp only [Pi.sub_apply]; congr 1; abel
    _ ≤ (C₁ + C₂) * (ω (u, v) : ℝ) ^ θ := ((norm_sub_le _ _).trans
        (add_le_add (hb₁ hu hv huv) (hb₂ hu hv huv))).trans_eq (by ring)
    _ ≤ (C : ℝ) * (ω (u, v) : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

private lemma norm_partitionGermSum_sub_partitionGermSum_le {S : Set ℝ} {ω : ℝ × ℝ → ℝ≥0}
    {Ξ : ℝ × ℝ → E} {K θ ε s t : ℝ} (hω : IsControlOn ω S) (hθ : 1 < θ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcob : ∀ ⦃u v w : ℝ⦄, u ∈ S → v ∈ S → w ∈ S → u ≤ v → v ≤ w →
      ‖germCoboundary Ξ (u, v, w)‖ ≤ K * (ω (u, w) : ℝ) ^ θ)
    {m₁ m₂ : ℕ} {π₁ : Fin (m₁ + 1) → ℝ} {π₂ : Fin (m₂ + 1) → ℝ}
    (hm₁ : Monotone π₁) (hS₁ : ∀ i, π₁ i ∈ S) (h0₁ : π₁ 0 = s) (hl₁ : π₁ (Fin.last m₁) = t)
    (hmesh₁ : ∀ i : Fin m₁, (ω (π₁ i.castSucc, π₁ i.succ) : ℝ) ≤ ε)
    (hm₂ : Monotone π₂) (hS₂ : ∀ i, π₂ i ∈ S) (h0₂ : π₂ 0 = s) (hl₂ : π₂ (Fin.last m₂) = t)
    (hmesh₂ : ∀ i : Fin m₂, (ω (π₂ i.castSucc, π₂ i.succ) : ℝ) ≤ ε) :
    ‖partitionGermSum Ξ π₁ - partitionGermSum Ξ π₂‖ ≤
      2 * K * sewingConst θ * ε ^ (θ - 1) * (ω (s, t) : ℝ) := by
  let c : ∀ i : Fin m₁, Fin (m₂ + 1) → ℝ := fun i j ↦ min (max (π₂ j) (π₁ i.castSucc)) (π₁ i.succ)
  let d : ∀ j : Fin m₂, Fin (m₁ + 1) → ℝ := fun j i ↦ min (max (π₁ i) (π₂ j.castSucc)) (π₂ j.succ)
  have hmem : ∀ {x y z : ℝ}, x ∈ S → y ∈ S → z ∈ S → min (max x y) z ∈ S :=
    fun {x y z} hx hy hz ↦ by
      rcases min_choice (max x y) z with h | h <;> rw [h]
      · rcases max_choice x y with h' | h' <;> rw [h'] <;> assumption
      · exact hz
  have hsum : ∑ i : Fin m₁, partitionGermSum Ξ (c i) = ∑ j : Fin m₂, partitionGermSum Ξ (d j) := by
    simp only [partitionGermSum_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hab := hm₁ (Fin.castSucc_le_succ i); have hpq := hm₂ (Fin.castSucc_le_succ j)
    dsimp only [c, d]; rcases le_or_gt (π₁ i.succ) (π₂ j.castSucc) with h1 | h1
    · rw [max_eq_left (hab.trans h1), min_eq_right h1, max_eq_left (hab.trans (h1.trans hpq)),
        min_eq_right (h1.trans hpq), max_eq_right (hab.trans h1), min_eq_left hpq,
        max_eq_right h1, min_eq_left hpq,
        germ_diag_eq_zero_of_coboundary_control hω hθ hcob (hS₁ _),
        germ_diag_eq_zero_of_coboundary_control hω hθ hcob (hS₂ _)]
    · rcases le_or_gt (π₂ j.succ) (π₁ i.castSucc) with h2 | h2
      · rw [max_eq_right (hpq.trans h2), min_eq_left hab, max_eq_right h2, min_eq_left hab,
          max_eq_left (hpq.trans h2), min_eq_right h2, max_eq_left (hpq.trans (h2.trans hab)),
          min_eq_right (h2.trans hab),
          germ_diag_eq_zero_of_coboundary_control hω hθ hcob (hS₁ _),
          germ_diag_eq_zero_of_coboundary_control hω hθ hcob (hS₂ _)]
      · congr 1; ext <;> dsimp only
        · rw [min_eq_left (max_le h1.le hab), min_eq_left (max_le h2.le hpq), max_comm]
        · rw [max_eq_left h2.le, max_eq_left h1.le, min_comm]
  have hb1 := norm_partitionGermSum_refinement_sub_le_of_mesh hω hθ hK hcob hε hm₁ hS₁ hmesh₁ c
    (fun _ _ _ hij ↦ min_le_min_right _ (max_le_max_right _ (hm₂ hij)))
    (fun _ _ ↦ hmem (hS₂ _) (hS₁ _) (hS₁ _))
    (fun i ↦ by dsimp [c]; rw [h0₂, max_eq_right (h0₁ ▸ hm₁ (Fin.zero_le _)),
      min_eq_left (hm₁ (Fin.castSucc_le_succ i))])
    (fun i ↦ by dsimp [c]; rw [hl₂, max_eq_left (hl₁ ▸ hm₁ (Fin.le_last _)),
      min_eq_right (hl₁ ▸ hm₁ (Fin.le_last _))])
  have hb2 := norm_partitionGermSum_refinement_sub_le_of_mesh hω hθ hK hcob hε hm₂ hS₂ hmesh₂ d
    (fun _ _ _ hij ↦ min_le_min_right _ (max_le_max_right _ (hm₁ hij)))
    (fun _ _ ↦ hmem (hS₁ _) (hS₂ _) (hS₂ _))
    (fun j ↦ by dsimp [d]; rw [h0₁, max_eq_right (h0₂ ▸ hm₂ (Fin.zero_le _)),
      min_eq_left (hm₂ (Fin.castSucc_le_succ j))])
    (fun j ↦ by dsimp [d]; rw [hl₁, max_eq_left (hl₂ ▸ hm₂ (Fin.le_last _)),
      min_eq_right (hl₂ ▸ hm₂ (Fin.le_last _))])
  rw [h0₁, hl₁] at hb1; rw [h0₂, hl₂, ← hsum] at hb2
  calc ‖partitionGermSum Ξ π₁ - partitionGermSum Ξ π₂‖
      = ‖-((∑ i, partitionGermSum Ξ (c i)) - partitionGermSum Ξ π₁) +
          ((∑ i, partitionGermSum Ξ (c i)) - partitionGermSum Ξ π₂)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans ((by rw [norm_neg] : _ ≤ _).trans (add_le_add hb1 hb2))
    _ = 2 * K * sewingConst θ * ε ^ (θ - 1) * (ω (s, t) : ℝ) := by ring

private lemma exists_mesh_delta_for_partition_diff {a b K θ s t η : ℝ} {ω : ℝ × ℝ → ℝ≥0}
    {Ξ : ℝ × ℝ → E} (hω : IsControlOn ω (Set.Icc a b))
    (hcont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b)) (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (ω (s, t) : ℝ) ^ θ)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃m₁ m₂ : ℕ⦄ (π₁ : Fin (m₁ + 1) → ℝ) (π₂ : Fin (m₂ + 1) → ℝ),
      Monotone π₁ → π₁ 0 = s → π₁ (Fin.last m₁) = t →
      (∀ i : Fin m₁, π₁ i.succ - π₁ i.castSucc ≤ δ) →
      Monotone π₂ → π₂ 0 = s → π₂ (Fin.last m₂) = t →
      (∀ i : Fin m₂, π₂ i.succ - π₂ i.castSucc ≤ δ) →
      ‖partitionGermSum Ξ π₁ - partitionGermSum Ξ π₂‖ ≤ η / 2 := by
  have hsub : Set.Icc s t ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.out hs ht
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ; have hsew_pos : 0 < sewingConst θ := sewingConst_pos hθ
  let M : ℝ := 2 * K * sewingConst θ * (ω (s, t) : ℝ) + 1; have hM : 0 < M := by positivity
  let ε : ℝ := (η / (2 * M)) ^ ((θ - 1)⁻¹)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨δ', hδ', hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ' / 2, half_pos hδ', fun m₁ m₂ π₁ π₂ hm₁ h0₁ hl₁ hstep₁ hm₂ h0₂ hl₂ hstep₂ ↦ ?_⟩
  have hδ_le : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → v - u ≤ δ' / 2 →
      (ω (u, v) : ℝ) ≤ ε := fun u v hu hv huv hvu ↦ by
    have hd : dist (u, v) (u, u) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hlt := hdist (u, v) ⟨hu, hv⟩ (u, u) ⟨hu, hu⟩ hd
    rw [hω.diag_eq_zero hu, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _)] at hlt; exact hlt.le
  have hS₁ : ∀ i, π₁ i ∈ Set.Icc a b := fun i ↦
    hsub ⟨h0₁ ▸ hm₁ (Fin.zero_le i), hl₁ ▸ hm₁ (Fin.le_last i)⟩
  have hS₂ : ∀ i, π₂ i ∈ Set.Icc a b := fun i ↦
    hsub ⟨h0₂ ▸ hm₂ (Fin.zero_le i), hl₂ ▸ hm₂ (Fin.le_last i)⟩
  have hbound := norm_partitionGermSum_sub_partitionGermSum_le hω hθ hK hε.le hcob
    hm₁ hS₁ h0₁ hl₁ (fun i ↦ hδ_le (hS₁ _) (hS₁ _) (hm₁ (Fin.castSucc_le_succ i)) (hstep₁ i))
    hm₂ hS₂ h0₂ hl₂ (fun i ↦ hδ_le (hS₂ _) (hS₂ _) (hm₂ (Fin.castSucc_le_succ i)) (hstep₂ i))
  have hε_pow : ε ^ (θ - 1) = η / (2 * M) := by
    dsimp only [ε]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ1.ne', Real.rpow_one]
  calc ‖partitionGermSum Ξ π₁ - partitionGermSum Ξ π₂‖
      ≤ (2 * K * sewingConst θ * (ω (s, t) : ℝ)) * (η / (2 * M)) :=
        hbound.trans_eq (by rw [hε_pow]; ring)
    _ ≤ M * (η / (2 * M)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity)
    _ = η / 2 := by field_simp [hM.ne']
end SewingUniquenessAndRefinement

section SewingControlIcc
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {a b K θ : ℝ}
  {ω : ℝ × ℝ → ℝ≥0} {Ξ : ℝ × ℝ → E} (hω : IsControlOn ω (Set.Icc a b))
  (hcont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b)) (hθ : 1 < θ) (hK : 0 ≤ K)
  (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
    s ≤ u → u ≤ t → ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (ω (s, t) : ℝ) ^ θ)
include hω hcont hθ hK hcob in
/-- Convergence of dyadic refinement sums in Gubinelli's sewing lemma on $[a, b]$. -/
theorem tendsto_dyadicGermSum_sewingMap {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : s ≤ t) :
    Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, t)) Filter.atTop (𝓝 (sewingMap Ξ (s, t))) := by
  have hcauchy : CauchySeq (fun n ↦ dyadicGermSum n Ξ (s, t)) := by
    rw [Metric.cauchySeq_iff]; intro η hη
    obtain ⟨δ, hδ, hdiff⟩ := exists_mesh_delta_for_partition_diff hω hcont hθ hK hcob hs ht hη
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ (t - s) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht0.eventually (ge_mem_nhds hδ))
    refine ⟨N, fun n hn m hm ↦ ?_⟩; rw [dist_eq_norm, dyadicGermSum_apply, dyadicGermSum_apply]
    exact (hdiff _ _ (monotone_dyadicInterpNode n hst) (dyadicInterpNode_zero n s t)
      (dyadicInterpNode_last n s t)
      (fun i ↦ (dyadicInterpNode_succ_sub_castSucc n s t i).le.trans (hN n hn))
      (monotone_dyadicInterpNode m hst) (dyadicInterpNode_zero m s t)
      (dyadicInterpNode_last m s t)
      (fun i ↦ (dyadicInterpNode_succ_sub_castSucc m s t i).le.trans (hN m hm))).trans_lt
      (half_lt_self hη)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [← sewingMap_of_tendsto_of_le hst hL] at hL

include hω hcont hθ hK hcob in
/-- Convergence of Riemann partition germ sums $\mathcal{S}(\Xi, \pi_k)$ to $\mathcal{I}\Xi(s, t)$
along any family of ordered partitions of $[s, t]$ whose mesh tends to $0$. -/
theorem tendsto_partitionGermSum_sewingMap {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : s ≤ t) {ι : Type*} {l : Filter ι} {m : ι → ℕ} {π : ∀ k : ι, Fin (m k + 1) → ℝ}
    (hmono : ∀ k, Monotone (π k)) (h0 : ∀ k, π k 0 = s) (hlast : ∀ k, π k (Fin.last (m k)) = t)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ i : Fin (m k), π k i.succ - π k i.castSucc ≤ δ) :
    Filter.Tendsto (fun k ↦ partitionGermSum Ξ (π k)) l (𝓝 (sewingMap Ξ (s, t))) := by
  have hdyadic := tendsto_dyadicGermSum_sewingMap hω hcont hθ hK hcob hs ht hst
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hdiff⟩ := exists_mesh_delta_for_partition_diff hω hcont hθ hK hcob hs ht hη
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ (t - s) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn_step, hn_lim⟩ := ((ht0.eventually (ge_mem_nhds hδ)).and
    ((Metric.tendsto_nhds.mp hdyadic) (η / 2) (half_pos hη))).exists
  filter_upwards [hmesh δ hδ] with k hk
  have hhalf : dist (partitionGermSum Ξ (π k)) (dyadicGermSum n Ξ (s, t)) ≤ η / 2 := by
    rw [dist_eq_norm, dyadicGermSum_apply]
    exact hdiff _ _ (hmono k) (h0 k) (hlast k) hk (monotone_dyadicInterpNode n hst)
      (dyadicInterpNode_zero n s t) (dyadicInterpNode_last n s t)
      (fun i ↦ (dyadicInterpNode_succ_sub_castSucc n s t i).le.trans hn_step)
  exact ((dist_triangle (partitionGermSum Ξ (π k)) (dyadicGermSum n Ξ (s, t))
    (sewingMap Ξ (s, t))).trans_lt (add_lt_add_of_le_of_lt hhalf hn_lim)).trans_eq (add_halves η)

include hω hcont hθ hK hcob in
/-- Uniform remainder bound $\|\mathcal{I}\Xi(s, t) - \Xi(s, t)\| \le K C_{\mathrm{sew}}(\theta)
\omega(s, t)^\theta$ for $s \le t$ in $[a, b]$. -/
theorem norm_sewingMap_sub_le_of_control {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : s ≤ t) : ‖sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤ K * sewingConst θ * (ω (s, t) : ℝ) ^ θ := by
  have hsub : Set.Icc s t ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.out hs ht
  refine le_of_tendsto (((tendsto_dyadicGermSum_sewingMap hω hcont hθ hK hcob hs ht hst).sub
    tendsto_const_nhds).norm) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [dyadicGermSum_apply]; simpa only [dyadicInterpNode_zero, dyadicInterpNode_last] using
    norm_partitionGermSum_sub_le_of_control hω hθ hK hcob
      (monotone_dyadicInterpNode n hst) (fun i ↦ hsub (dyadicInterpNode_mem_Icc n hst i))

include hω hcont hθ hK hcob in
/-- Diagonal vanishing $\mathcal{I}\Xi(t, t) = 0$ for all $t \in [a, b]$. -/
theorem sewingMap_diag {t : ℝ} (ht : t ∈ Set.Icc a b) : sewingMap Ξ (t, t) = 0 := by
  have hb := norm_sewingMap_sub_le_of_control hω hcont hθ hK hcob ht ht le_rfl
  rw [germ_diag_eq_zero_of_coboundary_control hω hθ hcob ht, sub_zero, hω.diag_eq_zero ht,
    NNReal.coe_zero, Real.zero_rpow (by linarith), mul_zero] at hb
  exact norm_le_zero_iff.mp hb

include hω hcont hθ hK hcob in
/-- Endpoint antisymmetry $\mathcal{I}\Xi(t, s) = -\mathcal{I}\Xi(s, t)$ on $[a, b]$. -/
theorem sewingMap_swap {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    sewingMap Ξ (t, s) = -sewingMap Ξ (s, t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact sewingMap_swap_of_lt Ξ hst
  · simp [sewingMap_diag hω hcont hθ hK hcob hs]
  · rw [sewingMap_swap_of_lt Ξ hts, neg_neg]

include hω hcont hθ hK hcob in
/-- Ordered additivity of `RoughPath.sewingMap` across ordered triples in $[a, b]$. -/
theorem isOrderedAdditiveOn_sewingMap : IsOrderedAdditiveOn (sewingMap Ξ) (Set.Icc a b) := by
  intro s u t hs hu ht hsu hut
  let π : ∀ n : ℕ, Fin (2 ^ n + 2 ^ n + 1) → ℝ := fun n k ↦
    if hk : (k : ℕ) ≤ 2 ^ n then dyadicInterpNode n s u ⟨k, Nat.lt_succ_of_le hk⟩
    else dyadicInterpNode n u t ⟨(k : ℕ) - 2 ^ n, by omega⟩
  have hL : ∀ n (k : Fin (2 ^ n + 2 ^ n + 1)) (hk : (k : ℕ) ≤ 2 ^ n),
      π n k = dyadicInterpNode n s u ⟨k, Nat.lt_succ_of_le hk⟩ := fun n k hk ↦ by simp [π, hk]
  have hR : ∀ n (j : Fin (2 ^ n + 1)), π n ⟨2 ^ n + j, by omega⟩ = dyadicInterpNode n u t j :=
    fun n j ↦ by
      dsimp only [π]; split_ifs with h
      · have hj0 : (j : ℕ) = 0 := by omega
        have hj : j = 0 := Fin.ext hj0
        have hlast : (⟨2 ^ n + (j : ℕ), Nat.lt_succ_of_le h⟩ : Fin (2 ^ n + 1)) =
            Fin.last (2 ^ n) := Fin.ext (by simp [Fin.last, hj0])
        rw [hlast, hj, dyadicInterpNode_last, dyadicInterpNode_zero]
      · exact congrArg (dyadicInterpNode n u t)
          (Fin.ext (by dsimp only; exact Nat.add_sub_cancel_left _ _))
  have hstep : ∀ n (i : Fin (2 ^ n + 2 ^ n)), 0 ≤ π n i.succ - π n i.castSucc ∧
      π n i.succ - π n i.castSucc ≤ (t - s) / (2 : ℝ) ^ n := fun n i ↦ by
    rcases lt_or_ge (i : ℕ) (2 ^ n) with hlt | hge
    · rw [hL n i.succ hlt, hL n i.castSucc hlt.le]
      exact ⟨sub_nonneg.mpr (monotone_dyadicInterpNode n hsu (Fin.castSucc_le_succ ⟨i, hlt⟩)),
        (dyadicInterpNode_succ_sub_castSucc n s u ⟨i, hlt⟩).le.trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
    · let j : Fin (2 ^ n) := ⟨(i : ℕ) - 2 ^ n, by omega⟩
      rw [show i.succ = ⟨2 ^ n + (j.succ : ℕ), by omega⟩ from Fin.ext (by dsimp [j]; omega),
        show i.castSucc = ⟨2 ^ n + (j.castSucc : ℕ), by omega⟩ from Fin.ext (by dsimp [j]; omega),
        hR n j.succ, hR n j.castSucc]
      exact ⟨sub_nonneg.mpr (monotone_dyadicInterpNode n hut (Fin.castSucc_le_succ j)),
        (dyadicInterpNode_succ_sub_castSucc n u t j).le.trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  have hπ_sum : ∀ n, partitionGermSum Ξ (π n) =
      dyadicGermSum n Ξ (s, u) + dyadicGermSum n Ξ (u, t) := fun n ↦ by
    rw [partitionGermSum_split, dyadicGermSum_apply, dyadicGermSum_apply]
    exact congrArg₂ (· + ·) (congrArg (partitionGermSum Ξ)
      (funext fun i ↦ hL n _ (Nat.le_of_lt_succ i.isLt)))
      (congrArg (partitionGermSum Ξ) (funext fun j ↦ hR n j))
  have htend1 := tendsto_partitionGermSum_sewingMap (ι := ℕ) (l := Filter.atTop)
    (m := fun n ↦ 2 ^ n + 2 ^ n) (π := π) hω hcont hθ hK hcob hs ht (hsu.trans hut)
    (fun n ↦ Fin.monotone_iff_le_succ.mpr fun i ↦ sub_nonneg.mp (hstep n i).1)
    (fun n ↦ (hL n 0 (Nat.zero_le _)).trans (dyadicInterpNode_zero n s u))
    (fun n ↦ (hR n (Fin.last (2 ^ n))).trans (dyadicInterpNode_last n u t)) fun δ hδ ↦ by
      have ht0 : Filter.Tendsto (fun n : ℕ ↦ (t - s) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      filter_upwards [ht0.eventually (ge_mem_nhds hδ)] with n hn i using (hstep n i).2.trans hn
  simp_rw [hπ_sum] at htend1
  exact tendsto_nhds_unique htend1
    ((tendsto_dyadicGermSum_sewingMap hω hcont hθ hK hcob hs hu hsu).add
      (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK hcob hu ht hut))

include hω hcont hθ hK hcob in
/-- Full Chasles additivity of `RoughPath.sewingMap` across all triples in $[a, b]$. -/
theorem isChaslesAdditiveOn_sewingMap : IsChaslesAdditiveOn (sewingMap Ξ) (Set.Icc a b) :=
  isChaslesAdditiveOn_iff_isOrderedAdditiveOn_and_swap.mpr
    ⟨isOrderedAdditiveOn_sewingMap hω hcont hθ hK hcob,
      fun _ hs _ ht ↦ sewingMap_swap hω hcont hθ hK hcob hs ht⟩

include hω hcont hθ hK hcob in
/-- Uniqueness characterization of `RoughPath.sewingMap` on ordered pairs in $[a, b]$. -/
theorem eq_sewingMap_of_isOrderedAdditiveOn_of_continuousOn_control {C : ℝ} {I : ℝ × ℝ → E}
    (hI : IsOrderedAdditiveOn I (Set.Icc a b))
    (hb : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖I (s, t) - Ξ (s, t)‖ ≤ C * (ω (s, t) : ℝ) ^ θ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → I (s, t) = sewingMap Ξ (s, t) :=
  eq_of_isOrderedAdditiveOn_of_continuousOn_control hω hcont hθ hI
    (isOrderedAdditiveOn_sewingMap hω hcont hθ hK hcob) hb
    (fun _ _ hs ht hst ↦ norm_sewingMap_sub_le_of_control hω hcont hθ hK hcob hs ht hst)

include hω hcont hθ hK hcob in
/-- Scalar linearity of `RoughPath.sewingMap` on germs satisfying the sewing bound on $[a, b]$. -/
theorem sewingMap_smul [NormedSpace ℝ E] (c : ℝ) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) : sewingMap (c • Ξ) (s, t) = c • sewingMap Ξ (s, t) := by
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      sewingMap (c • Ξ) (p, q) = c • sewingMap Ξ (p, q) := fun p q hp hq hpq ↦
    sewingMap_of_tendsto_of_le hpq (by
      simp_rw [dyadicGermSum_smul]
      exact (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK hcob hp hq hpq).const_smul c)
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts, hle ht hs hts.le, smul_neg]
end SewingControlIcc

section SewingTimeAndPair
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
/-- Sharper dyadic Cauchy approximation rate under $\|(\delta \Xi)(s, u, t)\| \le K (t - s)^\theta$
on $[a, b]$. -/
theorem norm_dyadicGermSum_sub_sewingMap_le {a b K θ s t : ℝ} {Ξ : ℝ × ℝ → E}
    (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) (n : ℕ) :
    ‖dyadicGermSum n Ξ (s, t) - sewingMap Ξ (s, t)‖ ≤
      (K / (1 - (2 : ℝ) ^ (1 - θ))) * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_dyadicGermSum_of_rpow_sub_le (convex_Icc a b) hcob hs ht hst hθ)
  rw [sewingMap_of_tendsto_of_le hst hL]
  exact le_of_tendsto ((tendsto_const_nhds.sub hL).norm) (Filter.eventually_atTop.mpr ⟨n,
    fun _ hnm ↦ norm_dyadicGermSum_sub_le (convex_Icc a b) hcob hs ht hst hθ hK hnm⟩)

/-- Sharper dyadic Cauchy approximation rate in explicit $2^{-n(\theta - 1)}$ form under
$\|(\delta \Xi)(s, u, t)\| \le K (t - s)^\theta$ on $[a, b]$. -/
theorem norm_dyadicGermSum_sub_sewingMap_le_rpow {a b K θ s t : ℝ} {Ξ : ℝ × ℝ → E}
    (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) (n : ℕ) :
    ‖dyadicGermSum n Ξ (s, t) - sewingMap Ξ (s, t)‖ ≤
      (K / (1 - (2 : ℝ) ^ (1 - θ))) * (t - s) ^ θ * (2 : ℝ) ^ (-(n : ℝ) * (θ - 1)) :=
  rpow_one_sub_pow_eq_rpow_neg_mul θ n ▸
    norm_dyadicGermSum_sub_sewingMap_le hθ hK hcob hs ht hst n

/-- Sharper remainder bound $\|\mathcal{I}\Xi(s, t) - \Xi(s, t)\| \le \frac{K}{1 - 2^{1 - \theta}}
(t - s)^\theta$ on $[a, b]$. -/
theorem norm_sewingMap_sub_le {a b K θ s t : ℝ} {Ξ : ℝ × ℝ → E} (hθ : 1 < θ) (hK : 0 ≤ K)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤ (K / (1 - (2 : ℝ) ^ (1 - θ))) * (t - s) ^ θ := by
  simpa only [dyadicGermSum_zero, pow_zero, mul_one, norm_sub_rev] using
    norm_dyadicGermSum_sub_sewingMap_le hθ hK hcob hs ht hst 0
section PairLinearity
variable {a b K₁ K₂ θ : ℝ} {ω : ℝ × ℝ → ℝ≥0} {Ξ₁ Ξ₂ : ℝ × ℝ → E}
  (hω : IsControlOn ω (Set.Icc a b)) (hcont : ContinuousOn ω (Set.Icc a b ×ˢ Set.Icc a b))
  (hθ : 1 < θ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
  (hcob₁ : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
    s ≤ u → u ≤ t → ‖germCoboundary Ξ₁ (s, u, t)‖ ≤ K₁ * (ω (s, t) : ℝ) ^ θ)
  (hcob₂ : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
    s ≤ u → u ≤ t → ‖germCoboundary Ξ₂ (s, u, t)‖ ≤ K₂ * (ω (s, t) : ℝ) ^ θ)
include hω hcont hθ hK₁ hK₂ hcob₁ hcob₂ in
/-- Additivity of `RoughPath.sewingMap` on germs satisfying the sewing bound on $[a, b]$. -/
theorem sewingMap_add {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    sewingMap (Ξ₁ + Ξ₂) (s, t) = sewingMap Ξ₁ (s, t) + sewingMap Ξ₂ (s, t) := by
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      sewingMap (Ξ₁ + Ξ₂) (p, q) = sewingMap Ξ₁ (p, q) + sewingMap Ξ₂ (p, q) :=
    fun p q hp hq hpq ↦ sewingMap_of_tendsto_of_le hpq (by
      simp_rw [dyadicGermSum_add]
      exact (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK₁ hcob₁ hp hq hpq).add
        (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK₂ hcob₂ hp hq hpq))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts,
      hle ht hs hts.le]; abel

include hω hcont hθ hK₁ hK₂ hcob₁ hcob₂ in
/-- Subtraction linearity of `RoughPath.sewingMap` on germs satisfying the sewing bound. -/
theorem sewingMap_sub {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    sewingMap (Ξ₁ - Ξ₂) (s, t) = sewingMap Ξ₁ (s, t) - sewingMap Ξ₂ (s, t) := by
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      sewingMap (Ξ₁ - Ξ₂) (p, q) = sewingMap Ξ₁ (p, q) - sewingMap Ξ₂ (p, q) :=
    fun p q hp hq hpq ↦ sewingMap_of_tendsto_of_le hpq (by
      simp_rw [dyadicGermSum_sub]
      exact (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK₁ hcob₁ hp hq hpq).sub
        (tendsto_dyadicGermSum_sewingMap hω hcont hθ hK₂ hcob₂ hp hq hpq))
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts, sewingMap_swap_of_lt _ hts,
      hle ht hs hts.le]; abel

include hω hcont hθ hK₁ hK₂ hcob₁ hcob₂ in
/-- Linear combination law and coboundary bound for $c_1 \Xi_1 + c_2 \Xi_2$ on $[a, b]$. -/
theorem sewingMap_linear_comb [NormedSpace ℝ E] (c₁ c₂ : ℝ) :
    (∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
      ‖germCoboundary (c₁ • Ξ₁ + c₂ • Ξ₂) (s, u, t)‖ ≤
        (|c₁| * K₁ + |c₂| * K₂) * (ω (s, t) : ℝ) ^ θ) ∧
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      sewingMap (c₁ • Ξ₁ + c₂ • Ξ₂) (s, t) =
        c₁ • sewingMap Ξ₁ (s, t) + c₂ • sewingMap Ξ₂ (s, t) := by
  have hsm : ∀ {c K : ℝ} {Ξ : ℝ × ℝ → E},
      (∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
        ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (ω (s, t) : ℝ) ^ θ) →
      ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
        ‖germCoboundary (c • Ξ) (s, u, t)‖ ≤ (|c| * K) * (ω (s, t) : ℝ) ^ θ :=
    fun hc s u t hs hu ht hsu hut ↦ by
      rw [germCoboundary_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc hs hu ht hsu hut) (abs_nonneg _)
  refine ⟨fun s u t hs hu ht hsu hut ↦ ?_, fun s t hs ht ↦ ?_⟩
  · rw [germCoboundary_add, Pi.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (hsm hcob₁ hs hu ht hsu hut)
      (hsm hcob₂ hs hu ht hsu hut)).trans_eq (by ring))
  · rw [sewingMap_add hω hcont hθ (mul_nonneg (abs_nonneg c₁) hK₁)
      (mul_nonneg (abs_nonneg c₂) hK₂) (hsm hcob₁) (hsm hcob₂) hs ht,
      sewingMap_smul hω hcont hθ hK₁ hcob₁ c₁ hs ht, sewingMap_smul hω hcont hθ hK₂ hcob₂ c₂ hs ht]
end PairLinearity
end SewingTimeAndPair

section HasSewingBound
variable {E : Type*} [NormedAddCommGroup E]

/-- Gubinelli's Euclidean-time sewing coboundary bound
$\|(\delta \Xi)(s, u, t)\| \le K (t - s)^\theta$ across ordered triples
$a \le s \le u \le t \le b$. -/
@[expose] def HasSewingBoundOn (Ξ : ℝ × ℝ → E) (a b K θ : ℝ) : Prop :=
  ∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
    ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ

/-- Definitional unfolding of `RoughPath.HasSewingBoundOn`. -/
theorem hasSewingBoundOn_def (Ξ : ℝ × ℝ → E) (a b K θ : ℝ) :
    HasSewingBoundOn Ξ a b K θ =
      (∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
        ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ) := rfl

/-- Characterization of `RoughPath.HasSewingBoundOn` by ordered coboundary bounds. -/
theorem hasSewingBoundOn_iff {Ξ : ℝ × ℝ → E} {a b K θ : ℝ} :
    HasSewingBoundOn Ξ a b K θ ↔
      ∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
        ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (t - s) ^ θ := Iff.rfl

/-- The zero germ satisfies `RoughPath.HasSewingBoundOn` for every $K \ge 0$. -/
theorem hasSewingBoundOn_zero {a b K θ : ℝ} (hK : 0 ≤ K) :
    HasSewingBoundOn (0 : ℝ × ℝ → E) a b K θ := fun s _ t _ hsu hut _ ↦ by
  simp only [germCoboundary_zero, Pi.zero_apply, norm_zero]
  exact mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) θ)

/-- Closure of `RoughPath.HasSewingBoundOn` under addition of germs. -/
theorem HasSewingBoundOn.add {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b K₁ K₂ θ : ℝ}
    (h₁ : HasSewingBoundOn Ξ₁ a b K₁ θ) (h₂ : HasSewingBoundOn Ξ₂ a b K₂ θ) :
    HasSewingBoundOn (Ξ₁ + Ξ₂) a b (K₁ + K₂) θ := fun s u t hs hsu hut ht ↦ by
  rw [germCoboundary_add, Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ hs hsu hut ht) (h₂ hs hsu hut ht))

/-- Closure of `RoughPath.HasSewingBoundOn` under negation of germs. -/
theorem HasSewingBoundOn.neg {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) : HasSewingBoundOn (-Ξ) a b K θ :=
  fun s u t hs hsu hut ht ↦ by
    rw [germCoboundary_neg, Pi.neg_apply, norm_neg]; exact hΞ hs hsu hut ht

/-- Closure of `RoughPath.HasSewingBoundOn` under subtraction of germs. -/
theorem HasSewingBoundOn.sub {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b K₁ K₂ θ : ℝ}
    (h₁ : HasSewingBoundOn Ξ₁ a b K₁ θ) (h₂ : HasSewingBoundOn Ξ₂ a b K₂ θ) :
    HasSewingBoundOn (Ξ₁ - Ξ₂) a b (K₁ + K₂) θ := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Closure of `RoughPath.HasSewingBoundOn` under real scalar multiplication. -/
theorem HasSewingBoundOn.smul [NormedSpace ℝ E] {Ξ : ℝ × ℝ → E} {a b K θ : ℝ} (c : ℝ)
    (hΞ : HasSewingBoundOn Ξ a b K θ) : HasSewingBoundOn (c • Ξ) a b (|c| * K) θ :=
  fun s u t hs hsu hut ht ↦ by
    rw [germCoboundary_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΞ hs hsu hut ht) (abs_nonneg c)

/-- Congruence of `RoughPath.HasSewingBoundOn` for germs agreeing on ordered pairs in $[a, b]$. -/
theorem HasSewingBoundOn.congr {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b K θ : ℝ}
    (h₁ : HasSewingBoundOn Ξ₁ a b K θ)
    (hΞ : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → Ξ₁ (s, t) = Ξ₂ (s, t)) :
    HasSewingBoundOn Ξ₂ a b K θ := fun s u t hs hsu hut ht ↦ by
  rw [germCoboundary_apply, ← hΞ hs (hsu.trans hut) ht, ← hΞ hs hsu (hut.trans ht),
    ← hΞ (hs.trans hsu) hut ht]
  exact h₁ hs hsu hut ht

/-- Under `HasSewingBoundOn` with $\theta > 0$, $\Xi$ vanishes on the diagonal of $[a, b]$. -/
theorem HasSewingBoundOn.diag_eq_zero {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 0 < θ) {s : ℝ} (hs : a ≤ s) (hsb : s ≤ b) :
    Ξ (s, s) = 0 := by
  have h := hΞ hs le_rfl le_rfl hsb
  rwa [germCoboundary_apply, sub_self, zero_sub, norm_neg, sub_self, Real.zero_rpow hθ.ne',
    mul_zero, norm_le_zero_iff] at h

/-- On any nondegenerate subinterval $a \le s < t \le b$, `HasSewingBoundOn` forces $K \ge 0$. -/
theorem HasSewingBoundOn.nonneg_const_of_lt {Ξ : ℝ × ℝ → E} {a b K θ s t : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΞ hs le_rfl hst.le ht))
    (Real.rpow_pos_of_pos (sub_pos.mpr hst) θ)

/-- Bridge from `HasSewingBoundOn` to the `timeControl` coboundary bound on $[a, b]$. -/
theorem HasSewingBoundOn.to_timeControl {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) :
    ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
      ‖germCoboundary Ξ (s, u, t)‖ ≤ K * (timeControl (s, t) : ℝ) ^ θ := by
  intro s u t hs _ ht hsu hut
  rw [timeControl_of_le (hsu.trans hut)]
  exact hΞ hs.1 hsu hut ht.2

/-- Geometric decay of consecutive dyadic germ sums under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.norm_dyadicGermSum_sub_succ_le {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (n : ℕ) :
    ‖dyadicGermSum n Ξ (s, t) - dyadicGermSum (n + 1) Ξ (s, t)‖ ≤
      K * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n :=
  RoughPath.norm_dyadicGermSum_sub_succ_le (convex_Icc a b)
    (fun _ _ _ hu _ hw huv hvw ↦ hΞ hu.1 huv hvw hw.2)
    ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst n

/-- Under `HasSewingBoundOn` with $\theta > 1$, dyadic germ sums form a Cauchy sequence. -/
theorem HasSewingBoundOn.cauchySeq_dyadicGermSum {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : CauchySeq (fun n ↦ dyadicGermSum n Ξ (s, t)) :=
  cauchySeq_dyadicGermSum_of_rpow_sub_le (convex_Icc a b)
    (fun _ _ _ hu _ hw huv hvw ↦ hΞ hu.1 huv hvw hw.2)
    ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst hθ

/-- Any ordered-additive map on $[a, b]$ satisfying a superlinear bound
$\|\Xi(s, t)\| \le C (t - s)^\theta$ ($\theta > 1$) vanishes on ordered pairs in $[a, b]$. -/
theorem eq_zero_of_isOrderedAdditiveOn_of_norm_rpow_le {Ξ : ℝ × ℝ → E} {a b C θ : ℝ}
    (hΞ : IsOrderedAdditiveOn Ξ (Set.Icc a b)) (hθ : 1 < θ)
    (hbound : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖Ξ (s, t)‖ ≤ C * (t - s) ^ θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Ξ (s, t) = 0 := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · exact hΞ.diag_eq_zero ⟨hs, ht⟩
  · have h := eq_of_isOrderedAdditiveOn_of_continuousOn_control (C₁ := C) (C₂ := 0) (Ξ := 0)
      (isControlOn_timeControl (Set.Icc a b))
      continuous_timeControl.continuousOn hθ hΞ (isOrderedAdditiveOn_chordalIncrement 0 _)
      (fun u v hu hv huv ↦ ?_) (fun u v hu hv huv ↦ ?_) ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
    · simpa only [chordalIncrement_apply, Pi.zero_apply, sub_zero] using h
    · rw [timeControl_of_le huv, Pi.zero_apply, sub_zero]
      exact hbound hu.1 huv hv.2
    · simp only [chordalIncrement_apply, Pi.zero_apply, sub_zero, norm_zero]
      exact mul_nonneg le_rfl (Real.rpow_nonneg (NNReal.coe_nonneg _) θ)

section Complete
variable [CompleteSpace E]

/-- Convergence of dyadic germ sums to `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.tendsto_dyadicGermSum_sewingMap {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) :
    Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, t)) Filter.atTop (𝓝 (sewingMap Ξ (s, t))) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hΞ.cauchySeq_dyadicGermSum hθ hs hst ht)
  rwa [← sewingMap_of_tendsto_of_le hst hL] at hL

/-- Superlinear remainder bound under `HasSewingBoundOn` for $\theta > 1$. -/
theorem HasSewingBoundOn.norm_sewingMap_sub_le {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) :
    ‖sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤ K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · have hdiag : Ξ (s, s) = 0 := hΞ.diag_eq_zero (zero_lt_one.trans hθ) hs ht
    have htend : Filter.Tendsto (fun n ↦ dyadicGermSum n Ξ (s, s)) Filter.atTop (𝓝 0) := by
      have h0 : (fun n ↦ dyadicGermSum n Ξ (s, s)) = fun _ ↦ 0 := by
        ext n; simp [dyadicGermSum_apply, partitionGermSum_def, dyadicInterpNode_apply, hdiag]
      rw [h0]; exact tendsto_const_nhds
    rw [sewingMap_of_tendsto_of_le le_rfl htend, hdiag, sub_self, norm_zero, sub_self,
      Real.zero_rpow (by linarith), mul_zero]
  · have hK : 0 ≤ K := hΞ.nonneg_const_of_lt hs hst_lt ht
    exact RoughPath.norm_sewingMap_sub_le hθ hK
      (fun _ _ _ hu _ hw huv hvw ↦ hΞ hu.1 huv hvw hw.2)
      ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

/-- Diagonal vanishing of `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.sewingMap_diag {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) {s : ℝ} (hs : a ≤ s) (hsb : s ≤ b) :
    sewingMap Ξ (s, s) = 0 := by
  have h := hΞ.norm_sewingMap_sub_le hθ hs le_rfl hsb
  rwa [hΞ.diag_eq_zero (zero_lt_one.trans hθ) hs hsb, sub_zero, sub_self,
    Real.zero_rpow (by positivity), mul_zero, norm_le_zero_iff] at h

/-- Ordered Chasles additivity of `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.isOrderedAdditiveOn_sewingMap {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) :
    IsOrderedAdditiveOn (sewingMap Ξ) (Set.Icc a b) := by
  intro s u t hs hu ht hsu hut
  rcases (hsu.trans hut).eq_or_lt with hst_eq | hst_lt
  · have hsu_eq : s = u := le_antisymm hsu (hst_eq ▸ hut)
    have hut_eq : u = t := le_antisymm hut (hst_eq ▸ hsu)
    subst hsu_eq; subst hut_eq
    rw [hΞ.sewingMap_diag hθ hs.1 hs.2, add_zero]
  · have hK : 0 ≤ K := hΞ.nonneg_const_of_lt hs.1 hst_lt ht.2
    exact RoughPath.isOrderedAdditiveOn_sewingMap (isControlOn_timeControl (Set.Icc a b))
      continuous_timeControl.continuousOn hθ hK hΞ.to_timeControl hs hu ht hsu hut

/-- Full Chasles additivity of `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.isChaslesAdditiveOn_sewingMap {Ξ : ℝ × ℝ → E} {a b K θ : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) :
    IsChaslesAdditiveOn (sewingMap Ξ) (Set.Icc a b) := by
  refine isChaslesAdditiveOn_iff_isOrderedAdditiveOn_and_swap.mpr
    ⟨hΞ.isOrderedAdditiveOn_sewingMap hθ, fun s hs t ht ↦ ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact sewingMap_swap_of_lt Ξ hst
  · simp [hΞ.sewingMap_diag hθ hs.1 hs.2]
  · rw [sewingMap_swap_of_lt Ξ hts, neg_neg]

/-- Additivity of `RoughPath.sewingMap` under `HasSewingBoundOn` (allowing distinct exponents
$\theta_1, \theta_2 > 1$). -/
theorem HasSewingBoundOn.sewingMap_add {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b K₁ K₂ θ₁ θ₂ : ℝ}
    (h₁ : HasSewingBoundOn Ξ₁ a b K₁ θ₁) (hθ₁ : 1 < θ₁)
    (h₂ : HasSewingBoundOn Ξ₂ a b K₂ θ₂) (hθ₂ : 1 < θ₂)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (Ξ₁ + Ξ₂) (s, t) = sewingMap Ξ₁ (s, t) + sewingMap Ξ₂ (s, t) := by
  have ht12 : Filter.Tendsto (fun n ↦ dyadicGermSum n (Ξ₁ + Ξ₂) (s, t)) Filter.atTop
      (𝓝 (sewingMap Ξ₁ (s, t) + sewingMap Ξ₂ (s, t))) := by
    simpa only [dyadicGermSum_add] using
      (h₁.tendsto_dyadicGermSum_sewingMap hθ₁ hs hst ht).add
        (h₂.tendsto_dyadicGermSum_sewingMap hθ₂ hs hst ht)
  exact sewingMap_of_tendsto_of_le hst ht12

/-- Subtraction linearity of `RoughPath.sewingMap` under `HasSewingBoundOn` (allowing distinct
exponents $\theta_1, \theta_2 > 1$). -/
theorem HasSewingBoundOn.sewingMap_sub {Ξ₁ Ξ₂ : ℝ × ℝ → E} {a b K₁ K₂ θ₁ θ₂ : ℝ}
    (h₁ : HasSewingBoundOn Ξ₁ a b K₁ θ₁) (hθ₁ : 1 < θ₁)
    (h₂ : HasSewingBoundOn Ξ₂ a b K₂ θ₂) (hθ₂ : 1 < θ₂)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (Ξ₁ - Ξ₂) (s, t) = sewingMap Ξ₁ (s, t) - sewingMap Ξ₂ (s, t) := by
  have ht12 : Filter.Tendsto (fun n ↦ dyadicGermSum n (Ξ₁ - Ξ₂) (s, t)) Filter.atTop
      (𝓝 (sewingMap Ξ₁ (s, t) - sewingMap Ξ₂ (s, t))) := by
    simpa only [dyadicGermSum_sub] using
      (h₁.tendsto_dyadicGermSum_sewingMap hθ₁ hs hst ht).sub
        (h₂.tendsto_dyadicGermSum_sewingMap hθ₂ hs hst ht)
  exact sewingMap_of_tendsto_of_le hst ht12

/-- Scalar linearity of `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.sewingMap_smul [NormedSpace ℝ E] (c : ℝ) {Ξ : ℝ × ℝ → E}
    {a b K θ : ℝ} (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (c • Ξ) (s, t) = c • sewingMap Ξ (s, t) := by
  have htc : Filter.Tendsto (fun n ↦ dyadicGermSum n (c • Ξ) (s, t)) Filter.atTop
      (𝓝 (c • sewingMap Ξ (s, t))) := by
    simpa only [dyadicGermSum_smul] using
      (hΞ.tendsto_dyadicGermSum_sewingMap hθ hs hst ht).const_smul c
  exact sewingMap_of_tendsto_of_le hst htc

/-- Uniqueness characterization of `RoughPath.sewingMap` under `HasSewingBoundOn` for ordered
approximations at possibly different superlinear exponents $\theta, \theta' > 1$. -/
theorem HasSewingBoundOn.eq_sewingMap_of_isOrderedAdditiveOn_of_sub_rpow_le {Ξ I : ℝ × ℝ → E}
    {a b K θ C' θ' : ℝ} (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ)
    (hI : IsOrderedAdditiveOn I (Set.Icc a b)) (hθ' : 1 < θ')
    (hIb : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖I (s, t) - Ξ (s, t)‖ ≤ C' * (t - s) ^ θ')
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    I (s, t) = sewingMap Ξ (s, t) := by
  rcases (hs.trans (hst.trans ht)).eq_or_lt with hab_eq | hab_lt
  · obtain rfl : s = t := by linarith
    rw [hI.diag_eq_zero ⟨hs, ht⟩, hΞ.sewingMap_diag hθ hs ht]
  · set θm := min θ θ'
    have hθm : 1 < θm := lt_min hθ hθ'
    have hK : 0 ≤ K := hΞ.nonneg_const_of_lt le_rfl hab_lt le_rfl
    have hC' : 0 ≤ C' := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hIb le_rfl hab_lt.le le_rfl))
      (Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) θ')
    set C1 := K / (1 - (2 : ℝ) ^ (1 - θ))
    have hC1 : 0 ≤ C1 := div_nonneg hK
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).le
    set L := b - a
    have h_scale : ∀ {x y γ : ℝ}, a ≤ x → x ≤ y → y ≤ b → θm ≤ γ →
        (y - x) ^ γ ≤ L ^ (γ - θm) * (y - x) ^ θm := fun {x y γ} hx hxy hy hγ ↦
      hxy.eq_or_lt.elim
        (fun h ↦ by subst h; simp [Real.zero_rpow (by linarith : γ ≠ 0),
          Real.zero_rpow (by linarith : θm ≠ 0)])
        fun hxy_lt ↦ by
          have hyx_pos : 0 < y - x := sub_pos.mpr hxy_lt
          calc (y - x) ^ γ = (y - x) ^ (γ - θm) * (y - x) ^ θm := by
                rw [← Real.rpow_add hyx_pos]; congr 1; ring
            _ ≤ L ^ (γ - θm) * (y - x) ^ θm := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hyx_pos.le (by simp only [L]; linarith) (sub_nonneg.mpr hγ))
                (Real.rpow_nonneg hyx_pos.le θm)
    refine sub_eq_zero.mp (eq_zero_of_isOrderedAdditiveOn_of_norm_rpow_le
      (C := C' * L ^ (θ' - θm) + C1 * L ^ (θ - θm))
      (hI.sub (hΞ.isOrderedAdditiveOn_sewingMap hθ)) hθm (fun x y hx hxy hy ↦ ?_) hs hst ht)
    have hdecomp : (I - sewingMap Ξ) (x, y) =
        (I (x, y) - Ξ (x, y)) - (sewingMap Ξ (x, y) - Ξ (x, y)) := by
      simp only [Pi.sub_apply]; abel
    calc ‖(I - sewingMap Ξ) (x, y)‖
        ≤ ‖I (x, y) - Ξ (x, y)‖ + ‖sewingMap Ξ (x, y) - Ξ (x, y)‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
      _ ≤ C' * (y - x) ^ θ' + C1 * (y - x) ^ θ :=
          add_le_add (hIb hx hxy hy) (hΞ.norm_sewingMap_sub_le hθ hx hxy hy)
      _ ≤ C' * (L ^ (θ' - θm) * (y - x) ^ θm) + C1 * (L ^ (θ - θm) * (y - x) ^ θm) :=
          add_le_add (mul_le_mul_of_nonneg_left (h_scale hx hxy hy (min_le_right θ θ')) hC')
            (mul_le_mul_of_nonneg_left (h_scale hx hxy hy (min_le_left θ θ')) hC1)
      _ = (C' * L ^ (θ' - θm) + C1 * L ^ (θ - θm)) * (y - x) ^ θm := by ring

/-- $\alpha$-Hölder bound inheritance for `RoughPath.sewingMap` under `HasSewingBoundOn`. -/
theorem HasSewingBoundOn.norm_sewingMap_le_of_holder {Ξ : ℝ × ℝ → E} {a b K θ C₀ α : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ)
    (hΞ_holder : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖Ξ (s, t)‖ ≤ C₀ * (t - s) ^ α)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖sewingMap Ξ (s, t)‖ ≤ C₀ * (t - s) ^ α + K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ := by
  have hdecomp : sewingMap Ξ (s, t) = Ξ (s, t) + (sewingMap Ξ (s, t) - Ξ (s, t)) := by abel
  calc ‖sewingMap Ξ (s, t)‖
      = ‖Ξ (s, t) + (sewingMap Ξ (s, t) - Ξ (s, t))‖ := congrArg norm hdecomp
    _ ≤ ‖Ξ (s, t)‖ + ‖sewingMap Ξ (s, t) - Ξ (s, t)‖ := norm_add_le _ _
    _ ≤ C₀ * (t - s) ^ α + K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ :=
        add_le_add (hΞ_holder hs hst ht) (hΞ.norm_sewingMap_sub_le hθ hs hst ht)

/-- Continuity of the sewn primitive $t \mapsto \mathcal{I}\Xi(a, t)$ on $[a, b]$ under
`HasSewingBoundOn` and a two-point $\alpha$-Hölder bound ($\alpha > 0$) on $\Xi$. -/
theorem HasSewingBoundOn.continuousOn_sewingMap_right {Ξ : ℝ × ℝ → E} {a b K θ C₀ α : ℝ}
    (hΞ : HasSewingBoundOn Ξ a b K θ) (hθ : 1 < θ) (hα : 0 < α)
    (hΞ_holder : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖Ξ (s, t)‖ ≤ C₀ * (t - s) ^ α) :
    ContinuousOn (fun t ↦ sewingMap Ξ (a, t)) (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty_of_lt hba]; exact continuousOn_empty _
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [Set.Icc_self]; exact continuousOn_singleton _ _
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hΞ_holder le_rfl hab_lt.le le_rfl))
    (Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) α)
  set C1 := K / (1 - (2 : ℝ) ^ (1 - θ))
  have hC1_nn : 0 ≤ C1 := div_nonneg (hΞ.nonneg_const_of_lt le_rfl hab_lt le_rfl)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).le
  have hadd := hΞ.isOrderedAdditiveOn_sewingMap hθ
  have hinc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (sewingMap Ξ (a, y)) (sewingMap Ξ (a, x)) ≤ C₀ * |y - x| ^ α + C1 * |y - x| ^ θ := by
    intro x hx y hy; wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, abs_sub_comm]; exact this y hy x hx (le_of_not_ge hxy)
    rw [dist_eq_norm, sub_eq_of_eq_add' (hadd ⟨le_rfl, hab⟩ hx hy hx.1 hxy),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hΞ.norm_sewingMap_le_of_holder hθ hΞ_holder hx.1 hxy hy.2
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hcont : Continuous (fun δ : ℝ ↦ C₀ * |δ| ^ α + C1 * |δ| ^ θ) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hα.le)).const_mul C₀).add
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (zero_le_one.trans hθ.le))).const_mul C1)
  have htend : Filter.Tendsto (fun δ : ℝ ↦ C₀ * |δ| ^ α + C1 * |δ| ^ θ) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne', Real.zero_rpow (zero_lt_one.trans hθ).ne'] using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ lt_of_le_of_lt (hinc x hx y hy) ?_⟩
  have hd := hδ (by simpa [Real.dist_eq] using hxy)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd

end Complete
end HasSewingBound

section YoungIntegration
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The left-point Young germ $\Xi^{\mathrm{Y}}_{Y, X}(s, t) = Y(s)(X(t) - X(s))$. -/
@[expose] def youngGerm (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) : F := Y st.1 (X st.2 - X st.1)

/-- Explicit equational unfolding of `RoughPath.youngGerm`. -/
theorem youngGerm_def (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) :
    youngGerm Y X = fun st : ℝ × ℝ ↦ Y st.1 (X st.2 - X st.1) := by rfl

/-- Pointwise evaluation of `RoughPath.youngGerm`. -/
@[simp, grind =] theorem youngGerm_apply (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) :
    youngGerm Y X st = Y st.1 (X st.2 - X st.1) := by rfl

/-- Diagonal vanishing of `RoughPath.youngGerm`. -/
@[grind =] theorem youngGerm_diag (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (s : ℝ) :
    youngGerm Y X (s, s) = 0 := by
  simp [youngGerm_apply]

/-- The Young integral increment $\int_s^t Y\,\mathrm{d}X := \mathcal{I}(\Xi^{\mathrm{Y}})$. -/
@[expose] noncomputable def youngIntegral (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) : F :=
  sewingMap (youngGerm Y X) st

/-- Explicit equational unfolding of `RoughPath.youngIntegral`. -/
theorem youngIntegral_def (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) :
    youngIntegral Y X = sewingMap (youngGerm Y X) := by rfl

/-- Pointwise evaluation of `RoughPath.youngIntegral`. -/
@[simp, grind =] theorem youngIntegral_apply (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) :
    youngIntegral Y X st = sewingMap (youngGerm Y X) st := by rfl

/-- Unconditional diagonal vanishing $\int_s^s Y\,\mathrm{d}X = 0$. -/
@[grind =] theorem youngIntegral_diag (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (s : ℝ) :
    youngIntegral Y X (s, s) = 0 := by
  rw [youngIntegral_apply]
  refine sewingMap_of_tendsto_of_le le_rfl ?_
  have hconst : (fun n ↦ dyadicGermSum n (youngGerm Y X) (s, s)) = fun _ ↦ 0 := by
    ext n
    simp only [dyadicGermSum_apply, partitionGermSum_def, dyadicInterpNode_apply,
      sub_self, zero_div, mul_zero, add_zero, youngGerm_diag, Finset.sum_const_zero]
  rw [hconst]
  exact tendsto_const_nhds

/-- Unconditional endpoint antisymmetry $\int_t^s Y\,\mathrm{d}X = -\int_s^t Y\,\mathrm{d}X$. -/
theorem youngIntegral_swap (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (s t : ℝ) :
    youngIntegral Y X (t, s) = -youngIntegral Y X (s, t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [youngIntegral_apply, youngIntegral_apply, sewingMap_swap_of_lt _ hst]
  · rw [youngIntegral_diag, neg_zero]
  · rw [youngIntegral_apply, youngIntegral_apply, sewingMap_swap_of_lt _ hts, neg_neg]

/-- Exact coboundary $(\delta \Xi^{\mathrm{Y}}_{Y, X})(s, u, t) = -(Y(u) - Y(s))(X(t) - X(u))$. -/
theorem germCoboundary_youngGerm (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (s u t : ℝ) :
    germCoboundary (youngGerm Y X) (s, u, t) = -(Y u - Y s) (X t - X u) := by
  have hsplit : X t - X s = (X u - X s) + (X t - X u) := by abel
  simp only [germCoboundary_apply, youngGerm_apply, hsplit, map_add, sub_apply]; abel

/-- Norm bound $\|(\delta \Xi^{\mathrm{Y}})(s, u, t)\| \le C_Y C_X (t - s)^{\alpha + \beta}$. -/
theorem norm_germCoboundary_youngGerm_le {a b α β C_X C_Y s u t : ℝ}
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ α)
    (hY : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖Y t - Y s‖ ≤ C_Y * |t - s| ^ β)
    (hs : s ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hsu : s ≤ u) (hut : u ≤ t) :
    ‖germCoboundary (youngGerm Y X) (s, u, t)‖ ≤ C_Y * C_X * (t - s) ^ (α + β) := by
  rw [germCoboundary_youngGerm, norm_neg]
  have hus : 0 ≤ u - s := sub_nonneg.mpr hsu; have htu : 0 ≤ t - u := sub_nonneg.mpr hut
  have hts : 0 ≤ t - s := by linarith
  have hbY : ‖Y u - Y s‖ ≤ C_Y * (t - s) ^ β :=
    (hY hs hu).trans ((by rw [abs_of_nonneg hus] : _ ≤ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hus (by linarith) hβ) hCY))
  have hbX : ‖X t - X u‖ ≤ C_X * (t - s) ^ α :=
    (hX hu ht).trans ((by rw [abs_of_nonneg htu] : _ ≤ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htu (by linarith) hα) hCX))
  calc ‖(Y u - Y s) (X t - X u)‖ ≤ (C_Y * (t - s) ^ β) * (C_X * (t - s) ^ α) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hbY hbX (norm_nonneg _) (by positivity))
    _ = C_Y * C_X * ((t - s) ^ α * (t - s) ^ β) := by ring
    _ = C_Y * C_X * (t - s) ^ (α + β) := by
      rcases eq_or_lt_of_le hts with hts0 | hts_pos
      · rw [← hts0]; by_cases hαβ : α + β = 0
        · simp [show α = 0 by linarith, show β = 0 by linarith]
        · rw [Real.zero_rpow hαβ]; rcases eq_or_lt_of_le hα with rfl | hα_pos
          · simp [Real.zero_rpow (show β ≠ 0 by intro h0; exact hαβ (by linarith))]
          · simp [Real.zero_rpow hα_pos.ne']
      · rw [← Real.rpow_add hts_pos]
section YoungExplicit
variable [CompleteSpace F] {a b α β C_X C_Y : ℝ} {Y : ℝ → V →L[ℝ] F} {X : ℝ → V}
/-- Full Chasles additivity of `RoughPath.youngIntegral` across all $s, u, t \in [a, b]$. -/
theorem isChaslesAdditiveOn_youngIntegral (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ α)
    (hY : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖Y t - Y s‖ ≤ C_Y * |t - s| ^ β) :
    IsChaslesAdditiveOn (youngIntegral Y X) (Set.Icc a b) := by
  rw [youngIntegral_def]
  refine isChaslesAdditiveOn_sewingMap (isControlOn_timeControl (Set.Icc a b))
    continuous_timeControl.continuousOn hαβ (mul_nonneg hCY hCX) fun s u t hs hu ht hsu hut ↦ ?_
  rw [timeControl_of_le (hsu.trans hut)]
  exact norm_germCoboundary_youngGerm_le hα.le hβ.le hCX hCY hX hY hs hu ht hsu hut

/-- Local Young approximation bound on $[a, b]$. -/
theorem norm_youngIntegral_sub_youngGerm_le (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ α)
    (hY : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖Y t - Y s‖ ≤ C_Y * |t - s| ^ β)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ ≤
      (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - α - β))) * (t - s) ^ (α + β) := by
  rw [youngIntegral_apply, ← youngGerm_apply Y X (s, t), show 1 - α - β = 1 - (α + β) by ring]
  exact norm_sewingMap_sub_le hαβ (mul_nonneg hCY hCX)
    (fun _ _ _ hp hu hq hpu huq ↦
      norm_germCoboundary_youngGerm_le hα.le hβ.le hCX hCY hX hY hp hu hq hpu huq) hs ht hst

/-- Total Young integral norm bound on $[a, b]$. -/
theorem norm_youngIntegral_le (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ α)
    (hY : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖Y t - Y s‖ ≤ C_Y * |t - s| ^ β)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t)‖ ≤ ‖Y s‖ * C_X * (t - s) ^ α +
      (C_Y * C_X / (1 - (2 : ℝ) ^ (1 - α - β))) * (t - s) ^ (α + β) := by
  have hgerm : ‖Y s (X t - X s)‖ ≤ ‖Y s‖ * C_X * (t - s) ^ α :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_left (hX hs ht)
      (norm_nonneg _)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hst), mul_assoc]))
  calc ‖youngIntegral Y X (s, t)‖
      = ‖Y s (X t - X s) + (youngIntegral Y X (s, t) - Y s (X t - X s))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add hgerm (norm_youngIntegral_sub_youngGerm_le hα hβ hαβ hCX hCY hX hY hs ht hst))
end YoungExplicit
private lemma holderOnWith_norm_sub_le {E' : Type*} [SeminormedAddCommGroup E']
    {C r : ℝ≥0} {f : ℝ → E'} {S : Set ℝ} (hf : HolderOnWith C r f S) :
    ∀ ⦃s t : ℝ⦄, s ∈ S → t ∈ S → ‖f t - f s‖ ≤ (C : ℝ) * |t - s| ^ (r : ℝ) := fun s t hs ht ↦ by
  have h := hf.dist_le ht hs; rwa [dist_eq_norm, Real.dist_eq] at h
section YoungHolder
variable [CompleteSpace F] {a b : ℝ} {α β C_X C_Y : ℝ≥0} {Y : ℝ → V →L[ℝ] F} {X : ℝ → V}
/-- `HolderOnWith` bridge for Chasles additivity of `RoughPath.youngIntegral`. -/
theorem isChaslesAdditiveOn_youngIntegral_of_holderOnWith (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY : HolderOnWith C_Y β Y (Set.Icc a b)) :
    IsChaslesAdditiveOn (youngIntegral Y X) (Set.Icc a b) :=
  isChaslesAdditiveOn_youngIntegral (NNReal.coe_pos.mpr hα) (NNReal.coe_pos.mpr hβ) hαβ
    C_X.coe_nonneg C_Y.coe_nonneg (holderOnWith_norm_sub_le hX) (holderOnWith_norm_sub_le hY)

/-- `HolderOnWith` bridge for the local Young integral remainder bound. -/
theorem norm_youngIntegral_sub_youngGerm_le_of_holderOnWith (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY : HolderOnWith C_Y β Y (Set.Icc a b)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ ≤
      ((C_Y : ℝ) * (C_X : ℝ) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (β : ℝ)))) *
        (t - s) ^ ((α : ℝ) + (β : ℝ)) :=
  norm_youngIntegral_sub_youngGerm_le (NNReal.coe_pos.mpr hα) (NNReal.coe_pos.mpr hβ) hαβ
    C_X.coe_nonneg C_Y.coe_nonneg (holderOnWith_norm_sub_le hX) (holderOnWith_norm_sub_le hY)
    hs ht hst

/-- `HolderOnWith` bridge for the total Young integral norm bound. -/
theorem norm_youngIntegral_le_of_holderOnWith (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY : HolderOnWith C_Y β Y (Set.Icc a b)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t)‖ ≤ ‖Y s‖ * (C_X : ℝ) * (t - s) ^ (α : ℝ) +
      ((C_Y : ℝ) * (C_X : ℝ) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (β : ℝ)))) *
        (t - s) ^ ((α : ℝ) + (β : ℝ)) :=
  norm_youngIntegral_le (NNReal.coe_pos.mpr hα) (NNReal.coe_pos.mpr hβ) hαβ
    C_X.coe_nonneg C_Y.coe_nonneg (holderOnWith_norm_sub_le hX) (holderOnWith_norm_sub_le hY)
    hs ht hst
end YoungHolder
section YoungIntervalIntegral
open MeasureTheory
private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc [CompleteSpace V]
    {a b : ℝ} {X X' : ℝ → V}
    (hX : ∀ r ∈ Set.Icc a b, HasDerivWithinAt X (X' r) (Set.Icc a b) r)
    (hX' : ContinuousOn X' (Set.Icc a b))
    {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hpq : p ≤ q) :
    ∫ r in p..q, X' r = X q - X p := by
  rcases hpq.eq_or_lt with rfl | _
  · simp
  have hX_cont : ContinuousOn X (Set.Icc a b) := fun r hr ↦ (hX r hr).continuousWithinAt
  have hsub : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hp.1 hq.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hX_cont.mono hsub)
    (fun r hr ↦ ?_) ((hX'.mono hsub).intervalIntegrable_of_Icc hpq)
  have hr_ab : r ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hp.1 hr.1, lt_of_lt_of_le hr.2 hq.2⟩
  exact (hX r (Set.Ioo_subset_Icc_self hr_ab)).hasDerivAt (Icc_mem_nhds hr_ab.1 hr_ab.2)

/-- **Bochner–Stieltjes consistency of the Young integral.** When $V$ and $F$ are Banach spaces,
$Y : \mathbb{R} \to \mathcal{L}(V, F)$ is continuous on $[a, b]$, and $X : \mathbb{R} \to V$ has
continuous derivative $X'$ on $[a, b]$, $\int_s^t Y\,\mathrm{d}X = \int_s^t
Y(r)(X'(r))\,\mathrm{d}r$
for all $s, t \in [a, b]$. -/
theorem youngIntegral_eq_intervalIntegral [CompleteSpace V] [CompleteSpace F]
    {a b : ℝ} {Y : ℝ → V →L[ℝ] F} {X X' : ℝ → V}
    (hY : ContinuousOn Y (Set.Icc a b))
    (hX : ∀ r ∈ Set.Icc a b, HasDerivWithinAt X (X' r) (Set.Icc a b) r)
    (hX' : ContinuousOn X' (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    youngIntegral Y X (s, t) = ∫ r in s..t, Y r (X' r) := by
  have hYX' : ContinuousOn (fun r ↦ Y r (X' r)) (Set.Icc a b) := hY.clm_apply hX'
  have hX'_sub : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      IntervalIntegrable X' volume p q :=
    fun hp hq hpq ↦ (hX'.mono (Set.Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq
  have hYX'_sub : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      IntervalIntegrable (fun r ↦ Y r (X' r)) volume p q :=
    fun hp hq hpq ↦ (hYX'.mono (Set.Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq
  have hle : ∀ ⦃p q : ℝ⦄, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p ≤ q →
      youngIntegral Y X (p, q) = ∫ r in p..q, Y r (X' r) := by
    intro p q hp hq hpq
    have hpq_sub : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hp.1 hq.2
    have htend : Filter.Tendsto (fun n ↦ dyadicGermSum n (youngGerm Y X) (p, q)) Filter.atTop
        (𝓝 (∫ r in p..q, Y r (X' r))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let I : ℝ := ∫ r in p..q, ‖X' r‖
      have hI : 0 ≤ I := intervalIntegral.integral_nonneg hpq fun _ _ ↦ norm_nonneg _
      let η : ℝ := ε / (2 * (I + 1))
      have hη : 0 < η := div_pos hε (by linarith)
      obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hY) η hη
      have hmesh : Filter.Tendsto (fun n : ℕ ↦ (q - p) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmesh.eventually (gt_mem_nhds hδ))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      let u : ℕ → ℝ := fun k ↦ p + (k : ℝ) * ((q - p) / (2 : ℝ) ^ n)
      have hu_eq : ∀ k : Fin (2 ^ n + 1), dyadicInterpNode n p q k = u k := fun _ ↦ rfl
      have hu_mem : ∀ k ≤ 2 ^ n, u k ∈ Set.Icc a b := fun k hk ↦
        hpq_sub (dyadicInterpNode_mem_Icc n hpq ⟨k, Nat.lt_succ_of_le hk⟩)
      have hu_le : ∀ k < 2 ^ n, u k ≤ u (k + 1) := fun k hk ↦
        show dyadicInterpNode n p q ⟨k, Nat.lt_succ_of_le hk.le⟩ ≤
            dyadicInterpNode n p q ⟨k + 1, Nat.lt_succ_of_le hk⟩ from
          monotone_dyadicInterpNode n hpq (Fin.castSucc_le_succ ⟨k, hk⟩)
      have hu_zero : u 0 = p := dyadicInterpNode_zero n p q
      have hu_last : u (2 ^ n) = q := dyadicInterpNode_last n p q
      have hdyad_sum : dyadicGermSum n (youngGerm Y X) (p, q) =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), Y (u k) (X' r) := by
        rw [dyadicGermSum_apply, partitionGermSum_def, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk' : (k : ℕ) < 2 ^ n := k.isLt
        have hmem_k := hu_mem k hk'.le; have hmem_succ := hu_mem (k + 1) hk'
        simp only [youngGerm_apply, Fin.val_castSucc, Fin.val_succ, hu_eq]
        rw [← intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hX hX' hmem_k hmem_succ (hu_le k hk'),
          ← (Y (u k)).intervalIntegral_comp_comm (hX'_sub hmem_k hmem_succ (hu_le k hk'))]
      have hint_sum : ∫ r in p..q, Y r (X' r) =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), Y r (X' r) := by
        rw [← hu_zero, ← hu_last]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          hYX'_sub (hu_mem k hk.le) (hu_mem (k + 1) hk) (hu_le k hk)).symm
      have hnorm_sum : ∫ r in p..q, ‖X' r‖ =
          ∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), ‖X' r‖ := by
        rw [← hu_zero, ← hu_last]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
          (hX'_sub (hu_mem k hk.le) (hu_mem (k + 1) hk) (hu_le k hk)).norm).symm
      have hYk_int : ∀ k < 2 ^ n,
          IntervalIntegrable (fun r ↦ Y (u k) (X' r)) volume (u k) (u (k + 1)) := fun k hk' ↦
        ((Y (u k)).continuous.comp_continuousOn
          (hX'.mono (Set.Icc_subset_Icc (hu_mem k hk'.le).1 (hu_mem (k +
            1) hk').2))).intervalIntegrable_of_Icc
          (hu_le k hk')
      rw [dist_eq_norm, hdyad_sum, hint_sum, ← Finset.sum_sub_distrib]
      have hterm_sub : ∀ k ∈ Finset.range (2 ^ n),
          (∫ r in u k..u (k + 1), Y (u k) (X' r)) - (∫ r in u k..u (k + 1), Y r (X' r)) =
            ∫ r in u k..u (k + 1), (Y (u k) - Y r) (X' r) := fun k hk ↦ by
        have hk' : k < 2 ^ n := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub (hYk_int k hk')
          (hYX'_sub (hu_mem k hk'.le) (hu_mem (k + 1) hk') (hu_le k hk'))]
        rfl
      rw [Finset.sum_congr rfl hterm_sub]
      have hterm_bound : ∀ k ∈ Finset.range (2 ^ n),
          ‖∫ r in u k..u (k + 1), (Y (u k) - Y r) (X' r)‖ ≤
            η * ∫ r in u k..u (k + 1), ‖X' r‖ := fun k hk ↦ by
        have hk' : k < 2 ^ n := Finset.mem_range.mp hk
        have hmem_k := hu_mem k hk'.le; have hmem_succ := hu_mem (k + 1) hk'
        have hle_k := hu_le k hk'
        have hsub_int :
            IntervalIntegrable (fun r ↦ (Y (u k) - Y r) (X' r)) volume (u k) (u (k + 1)) :=
          (hYk_int k hk').sub (hYX'_sub hmem_k hmem_succ hle_k)
        refine (intervalIntegral.norm_integral_le_integral_norm hle_k).trans ?_
        refine (intervalIntegral.integral_mono_on hle_k hsub_int.norm
          ((hX'_sub hmem_k hmem_succ hle_k).norm.const_mul η) fun r hr ↦ ?_).trans_eq
          (intervalIntegral.integral_const_mul η fun r ↦ ‖X' r‖)
        have hr_ab : r ∈ Set.Icc a b := Set.Icc_subset_Icc hmem_k.1 hmem_succ.2 hr
        have hstep_len : u (k + 1) - u k = (q - p) / (2 : ℝ) ^ n := by
          dsimp only [u]; push_cast; ring
        have hdist_r : dist (u k) r < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2, hstep_len, hN n hn]
        have hY_le : ‖Y (u k) - Y r‖ ≤ η :=
          (dist_eq_norm (Y (u k)) (Y r) ▸ hdist (u k) hmem_k r hr_ab hdist_r).le
        exact ((Y (u k) - Y r).le_opNorm (X' r)).trans (mul_le_mul_of_nonneg_right hY_le
          (norm_nonneg _))
      calc ‖∑ k ∈ Finset.range (2 ^ n), ∫ r in u k..u (k + 1), (Y (u k) - Y r) (X' r)‖
          ≤ ∑ k ∈ Finset.range (2 ^ n), ‖∫ r in u k..u (k + 1), (Y (u k) - Y r) (X' r)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (2 ^ n), η * ∫ r in u k..u (k + 1), ‖X' r‖ :=
            Finset.sum_le_sum hterm_bound
        _ = η * I := by rw [← Finset.mul_sum, ← hnorm_sum]
        _ < ε := by
            have hlt : I < 2 * (I + 1) := by linarith
            calc η * I = ε * (I / (2 * (I + 1))) := by dsimp [η]; ring
              _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr hlt) hε
              _ = ε := mul_one ε
    rw [youngIntegral_apply]
    exact sewingMap_of_tendsto_of_le hpq htend
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [youngIntegral_swap Y X t s, hle ht hs hts.le, intervalIntegral.integral_symm, neg_neg]
end YoungIntervalIntegral
end YoungIntegration

section CriticalDivergence
/-- The continuous scalar germ $\Xi_{\mathrm{crit}}(s, t) = (t - s) \log_2 |t - s|$ ($0$ on the
diagonal), witnessing failure of Gubinelli's sewing lemma at the critical exponent $\theta = 1$. -/
noncomputable def criticalLogGerm (st : ℝ × ℝ) : ℝ :=
  if st.1 = st.2 then 0 else (st.2 - st.1) * (Real.log |st.2 - st.1| / Real.log 2)

/-- Explicit equational unfolding of `RoughPath.criticalLogGerm`. -/
theorem criticalLogGerm_def (st : ℝ × ℝ) : criticalLogGerm st =
    if st.1 = st.2 then 0 else (st.2 - st.1) * (Real.log |st.2 - st.1| / Real.log 2) := by rfl

/-- Diagonal vanishing of `RoughPath.criticalLogGerm`. -/
@[simp, grind =] theorem criticalLogGerm_diag (t : ℝ) : criticalLogGerm (t, t) = 0 := by
  simp [criticalLogGerm]

/-- Off-diagonal evaluation of `RoughPath.criticalLogGerm` for $s \ne t$. -/
theorem criticalLogGerm_of_ne {s t : ℝ} (hst : s ≠ t) :
    criticalLogGerm (s, t) = (t - s) * (Real.log |t - s| / Real.log 2) := by
  simp [criticalLogGerm, hst]

/-- Continuity of `RoughPath.criticalLogGerm` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_criticalLogGerm : Continuous criticalLogGerm := by
  have heq : criticalLogGerm = fun st : ℝ × ℝ ↦
      (st.2 - st.1) * Real.log (st.2 - st.1) / Real.log 2 := by
    ext ⟨s, t⟩; dsimp only [criticalLogGerm]; split_ifs with hst
    · subst hst; simp
    · rw [Real.log_abs, mul_div_assoc]
  exact heq ▸ (Real.continuous_mul_log.comp (continuous_snd.sub continuous_fst)).div_const _

/-- Critical $\theta = 1$ coboundary bound $0 \le (\delta \Xi_{\mathrm{crit}})(s, u, t) \le t - s$
for $s \le u \le t$. -/
theorem germCoboundary_criticalLogGerm_bounds {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    0 ≤ germCoboundary criticalLogGerm (s, u, t) ∧
      germCoboundary criticalLogGerm (s, u, t) ≤ t - s := by
  rw [germCoboundary_apply]; dsimp only; set x : ℝ := u - s; set y : ℝ := t - u
  have hx : 0 ≤ x := sub_nonneg.mpr hsu; have hy : 0 ≤ y := sub_nonneg.mpr hut
  have hts : t - s = x + y := by simp [x, y]
  rcases hx.eq_or_lt with hx0 | hxpos
  · have hsu_eq : s = u := by linarith
    subst hsu_eq; simp [sub_nonneg.mpr hut]
  · rcases hy.eq_or_lt with hy0 | hypos
    · have hut_eq : u = t := by linarith
      subst hut_eq; simp [sub_nonneg.mpr hsu]
    · have hxy_pos : 0 < x + y := add_pos hxpos hypos; set p : ℝ := x / (x + y)
      have h1mp : 1 - p = y / (x + y) := by dsimp only [p]; field_simp [hxy_pos.ne']; ring
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hid : criticalLogGerm (s, t) - criticalLogGerm (s, u) - criticalLogGerm (u, t) =
          (x + y) * (Real.binEntropy p / Real.log 2) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1mp, Real.negMulLog_def]
        dsimp only [p]; simp only [criticalLogGerm, show s ≠ t by linarith, show s ≠ u by linarith,
          show u ≠ t by linarith, ↓reduceIte, hts, show u - s = x by rfl, show t - u = y by rfl,
          abs_of_pos hxy_pos, abs_of_pos hxpos, abs_of_pos hypos]
        rw [Real.log_div hxpos.ne' hxy_pos.ne', Real.log_div hypos.ne' hxy_pos.ne']
        field_simp [hxy_pos.ne', hlog2.ne']; ring
      rw [hid, hts]
      have hent0 := Real.binEntropy_nonneg (div_nonneg hxpos.le hxy_pos.le)
        ((div_le_one hxy_pos).mpr (by linarith))
      exact ⟨mul_nonneg hxy_pos.le (div_nonneg hent0 hlog2.le),
        (mul_le_mul_of_nonneg_left ((div_le_one hlog2).mpr Real.binEntropy_le_log_two)
          hxy_pos.le).trans_eq (mul_one _)⟩

/-- Exact level-$n$ dyadic germ sum $\mathcal{D}_n \Xi_{\mathrm{crit}}(0, 1) = -n$. -/
@[simp, grind =] theorem dyadicGermSum_criticalLogGerm_zero_one (n : ℕ) :
    dyadicGermSum n criticalLogGerm (0, 1) = -(n : ℝ) := by
  rw [dyadicGermSum_apply, partitionGermSum_def]
  have hterm : ∀ k : Fin (2 ^ n),
      criticalLogGerm (dyadicInterpNode n 0 1 k.castSucc, dyadicInterpNode n 0 1 k.succ) =
        -(n : ℝ) / (2 : ℝ) ^ n := fun k ↦ by
    have hdiff : dyadicInterpNode n 0 1 k.succ - dyadicInterpNode n 0 1 k.castSucc =
        1 / (2 : ℝ) ^ n := by simpa using dyadicInterpNode_succ_sub_castSucc n 0 1 k
    have hpos : 0 < 1 / (2 : ℝ) ^ n := by positivity
    have hne : dyadicInterpNode n 0 1 k.castSucc ≠ dyadicInterpNode n 0 1 k.succ := fun h ↦ by
      linarith
    simp only [criticalLogGerm, hne, ↓reduceIte, hdiff, abs_of_pos hpos]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [one_div, Real.log_inv, Real.log_pow]; field_simp [hlog2]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2]

/-- Divergence to $-\infty$ of the dyadic refinement sums of `criticalLogGerm` on $[0, 1]$. -/
theorem tendsto_dyadicGermSum_criticalLogGerm_atBot :
    Filter.Tendsto (fun n ↦ dyadicGermSum n criticalLogGerm (0, 1)) Filter.atTop Filter.atBot := by
  simp_rw [dyadicGermSum_criticalLogGerm_zero_one]
  exact Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

/-- Non-convergence in $\mathbb{R}$ of $(\mathcal{D}_n \Xi_{\mathrm{crit}}(0, 1))_{n \ge 0}$. -/
theorem not_exists_tendsto_dyadicGermSum_criticalLogGerm :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n ↦ dyadicGermSum n criticalLogGerm (0, 1))
        Filter.atTop (𝓝 L) :=
  fun ⟨L, hL⟩ ↦ not_tendsto_nhds_of_tendsto_atBot tendsto_dyadicGermSum_criticalLogGerm_atBot L hL

example : sewingMap (chordalIncrement (id : ℝ → ℝ)) (0, 1) = 1 ∧
    sewingMap criticalLogGerm (0, 1) = 0 :=
  ⟨by simp, sewingMap_of_not_tendsto_of_le zero_le_one
    not_exists_tendsto_dyadicGermSum_criticalLogGerm⟩
end CriticalDivergence

end RoughPath
