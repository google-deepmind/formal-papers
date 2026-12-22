module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Defs
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Analysis.Calculus.Gradient

/-!
# Open-Domain Continuous-Gauge Chain Recurrence and Complete Lyapunov Functions

This module develops continuous-gauge Conley chain recurrence and complete $C^l$-Lyapunov functions
for vector fields on open subsets of normed and inner product spaces under standard Lean axioms:

1. **Open-domain continuous-gauge chains and chain equivalence**: local-flow
   $(\varepsilon, T)$-chains on open $U \subseteq E$, endpoint equivalence, monotonicity,
   concatenation, rotation, splicing, equivalence-relation structure on $\mathcal{R}_X$,
   points, forward flow invariance without completeness, `Set.EqOn` congruence, and two-sided
   flow invariance / relative closedness via `ODE.completeFlow` under `ODE.IsCompleteOn`.
2. **Orbital derivatives and complete $C^l$-Lyapunov functions**: reuses canonical
   `Dynamics.orbitalDeriv` (`PaperLib.Dynamics.TransientCenter.Basic`) with product, sum,
   rescaling, congruence, continuity, and trajectory derivatives; defines `ODE.IsLyapunovOn` and
   `ODE.IsCompleteLyapunovOn` with zero-locus identity, strict trajectory decrease, nowhere-dense
   $\tau(\mathcal{R}_X)$, level-set components, completeness-free gradient vanishing on
   $\mathcal{R}_X$, positive scaling, and strict-decrease constructors.

## Main declarations

* `ODE.IsLocalGaugeChain`, `ODE.IsChainRecurrentOn`, `ODE.chainRecurrentSetOn`,
  `ODE.ChainTransitiveRelOn`, `ODE.chainTransitiveComponentOn`,
  `ODE.isChainRecurrentOn_iff_strict`, `ODE.equivalence_chainTransitiveRelOn_subtype`,
  `ODE.isChainRecurrentOn_iff_completeFlow`, `ODE.chainTransitiveRelOn_iff_completeFlow`,
  `ODE.closure_chainRecurrentSetOn_inter_eq_of_isCompleteOn`,
  `ODE.isOpen_diff_chainRecurrentSetOn_of_isCompleteOn`,
  `ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn`,
  `ODE.chainTransitiveRelOn_localFlow_self_of_isCompleteOn`,
  `ODE.localFlow_mem_chainRecurrentSetOn_of_nonneg`,
  `ODE.chainTransitiveRelOn_localFlow_self_of_nonneg`
* `Dynamics.orbitalDeriv_mul`, `Dynamics.orbitalDeriv_sum`, `Dynamics.orbitalDeriv_smul`,
  `Dynamics.orbitalDeriv_congr_nhds`, `Dynamics.orbitalDeriv_congr_on`,
  `Dynamics.continuousOn_orbitalDeriv`, `ODE.hasDerivAt_comp_localFlow`
* `ODE.IsLyapunovOn`, `ODE.isLyapunovOn_iff_zero_set_eq`,
  `ODE.IsLyapunovOn.strictAntiOn_comp_localFlow`, `ODE.IsCompleteLyapunovOn`,
  `ODE.forall_levelSet_eq_chainTransitiveComponentOn_iff`,
  `ODE.IsCompleteLyapunovOn.eq_iff_chainTransitiveRelOn`,
  `ODE.IsCompleteLyapunovOn.apply_localFlow_eq_of_nonneg`,
  `ODE.IsCompleteLyapunovOn.orbitalDeriv_eq_zero_of_mem_chainRecurrentSetOn`,
  `ODE.IsCompleteLyapunovOn.gradient_eq_zero_of_mem_chainRecurrentSetOn`,
  `ODE.IsCompleteLyapunovOn.const_mul`, `ODE.isCompleteLyapunovOn_of_orbitalDeriv_neg`,
  `ODE.isCompleteLyapunovOn_of_eqOn_chainRecurrentSetOn`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace ODE

/-! ### Part 1: Open-domain continuous-gauge chains and chain equivalence -/

section LocalGaugeChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local $(\varepsilon, T)$-gauge chain of length $m \ge 1$ on $U \subseteq E$ for an autonomous
vector field $X : E \to E$: all vertices `pts 0, …, pts m` lie in $U$, and for each $i < m$,
`T ≤ times i`, `[0, times i] × {pts i} ⊆ localFlowDomain U X`, and the jump distance is bounded by
`ε (localFlow U X (times i) (pts i))`. -/
def IsLocalGaugeChain (U : Set E) (X : E → E) (ε : E → ℝ) (T : ℝ) (m : ℕ)
    (pts : ℕ → E) (times : ℕ → ℝ) : Prop :=
  1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧ ∀ i < m, T ≤ times i ∧
    (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
    dist (localFlow U X (times i) (pts i)) (pts (i + 1)) ≤
      ε (localFlow U X (times i) (pts i))

/-- Definitional expansion of `ODE.IsLocalGaugeChain`. -/
lemma isLocalGaugeChain_def (U : Set E) (X : E → E) (ε : E → ℝ) (T : ℝ) (m : ℕ)
    (pts : ℕ → E) (times : ℕ → ℝ) :
    IsLocalGaugeChain U X ε T m pts times ↔
      1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧ ∀ i < m, T ≤ times i ∧
        (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
        dist (localFlow U X (times i) (pts i)) (pts (i + 1)) ≤
          ε (localFlow U X (times i) (pts i)) := Iff.rfl

/-- Characterization of `ODE.IsLocalGaugeChain`. -/
@[simp, grind =]
lemma isLocalGaugeChain_iff {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} :
    IsLocalGaugeChain U X ε T m pts times ↔
      1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧ ∀ i < m, T ≤ times i ∧
        (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
        dist (localFlow U X (times i) (pts i)) (pts (i + 1)) ≤
          ε (localFlow U X (times i) (pts i)) := Iff.rfl

/-- Length positivity projection for `ODE.IsLocalGaugeChain`. -/
lemma IsLocalGaugeChain.one_le {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} (h : IsLocalGaugeChain U X ε T m pts times) :
    1 ≤ m := h.1

/-- Domain membership of chain vertices for `ODE.IsLocalGaugeChain`. -/
lemma IsLocalGaugeChain.pts_mem {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} (h : IsLocalGaugeChain U X ε T m pts times)
    {i : ℕ} (hi : i ≤ m) :
    pts i ∈ U := h.2.1 i hi

/-- Step-duration lower bound projection for `ODE.IsLocalGaugeChain`. -/
lemma IsLocalGaugeChain.le_time {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} (h : IsLocalGaugeChain U X ε T m pts times)
    {i : ℕ} (hi : i < m) :
    T ≤ times i := (h.2.2 i hi).1

/-- Interval flow-domain membership projection for `ODE.IsLocalGaugeChain`. -/
lemma IsLocalGaugeChain.mem_localFlowDomain {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} (h : IsLocalGaugeChain U X ε T m pts times)
    {i : ℕ} (hi : i < m) {s : ℝ} (hs : s ∈ Icc 0 (times i)) :
    (s, pts i) ∈ localFlowDomain U X := (h.2.2 i hi).2.1 s hs

/-- Jump-error bound projection for `ODE.IsLocalGaugeChain`. -/
lemma IsLocalGaugeChain.dist_le {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {m : ℕ}
    {pts : ℕ → E} {times : ℕ → ℝ} (h : IsLocalGaugeChain U X ε T m pts times)
    {i : ℕ} (hi : i < m) :
    dist (localFlow U X (times i) (pts i)) (pts (i + 1)) ≤
      ε (localFlow U X (times i) (pts i)) := (h.2.2 i hi).2.2

/-- Endpoint-domain characterization of `ODE.IsLocalGaugeChain` when $0 \le T$: since
`{s | (s, p) ∈ localFlowDomain U X}` is order-connected and contains $0$ whenever nonempty,
`∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X` is equivalent to
`(times i, pts i) ∈ localFlowDomain U X`. -/
theorem isLocalGaugeChain_iff_endpoint_mem {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ} :
    IsLocalGaugeChain U X ε T m pts times ↔
      1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧ ∀ i < m, T ≤ times i ∧
        (times i, pts i) ∈ localFlowDomain U X ∧
        dist (localFlow U X (times i) (pts i)) (pts (i + 1)) ≤
          ε (localFlow U X (times i) (pts i)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    imp_congr_right fun _ ↦ and_congr_right fun hti ↦ and_congr_left fun _ ↦ ?_
  have ht_nonneg : 0 ≤ times i := hT.trans hti
  constructor
  · intro hall
    exact hall (times i) ⟨ht_nonneg, le_rfl⟩
  · intro hmem s hs
    exact (ordConnected_localFlowDomain_slice U X (pts i)).out
      (zero_mem_localFlowDomain_of_mem hmem) hmem hs

/-- Monotonicity of `ODE.IsLocalGaugeChain` in the gauge on $U$ and minimum step duration. -/
theorem IsLocalGaugeChain.mono {U : Set E} {X : E → E}
    {ε ε' : E → ℝ} {T T' : ℝ} {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ}
    (h : IsLocalGaugeChain U X ε T m pts times) (hT₀ : 0 ≤ T)
    (hε : ∀ x ∈ U, ε x ≤ ε' x) (hT : T' ≤ T) :
    IsLocalGaugeChain U X ε' T' m pts times := by
  rcases h with ⟨hm1, hptsU, hsteps⟩
  refine ⟨hm1, hptsU, fun i hi ↦ ?_⟩
  obtain ⟨hti, hdom, hdist⟩ := hsteps i hi
  exact ⟨hT.trans hti, hdom, hdist.trans (hε _ (localFlow_mem (hdom (times i)
    ⟨hT₀.trans hti, le_rfl⟩)))⟩

/-- Concatenation of two matching `ODE.IsLocalGaugeChain`s. -/
theorem IsLocalGaugeChain.append {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ}
    {m₁ m₂ : ℕ} {pts₁ pts₂ : ℕ → E} {times₁ times₂ : ℕ → ℝ}
    (h₁ : IsLocalGaugeChain U X ε T m₁ pts₁ times₁)
    (h₂ : IsLocalGaugeChain U X ε T m₂ pts₂ times₂)
    (hjoin : pts₁ m₁ = pts₂ 0) :
    IsLocalGaugeChain U X ε T (m₁ + m₂) (Flow.appendPts m₁ pts₁ pts₂)
      (Flow.appendTimes m₁ times₁ times₂) := by
  rcases h₁ with ⟨hm₁_pos, hpts₁, hsteps₁⟩
  rcases h₂ with ⟨hm₂_pos, hpts₂, hsteps₂⟩
  refine ⟨by omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hle : i ≤ m₁
    · simp only [Flow.appendPts_apply, hle, ↓reduceIte]
      exact hpts₁ i hle
    · simp only [Flow.appendPts_apply, hle, ↓reduceIte]
      exact hpts₂ (i - m₁) (by omega)
  · by_cases hin : i < m₁
    · have hi1 : i + 1 ≤ m₁ := hin
      simp only [Flow.appendTimes_apply, hin, ↓reduceIte, Flow.appendPts_apply, hin.le, hi1]
      exact hsteps₁ i hin
    · have hj : i - m₁ < m₂ := by omega
      have hnot1 : ¬ i + 1 ≤ m₁ := by omega
      have hsub1 : i + 1 - m₁ = i - m₁ + 1 := by omega
      simp only [Flow.appendTimes_apply, hin, ↓reduceIte]
      by_cases heq : i = m₁
      · subst heq
        have hnot_succ : ¬ i + 1 ≤ i := by omega
        simp only [Flow.appendPts_apply, le_refl, ↓reduceIte, hnot_succ, Nat.sub_self,
          add_tsub_cancel_left, hjoin]
        exact hsteps₂ 0 hm₂_pos
      · have hnot0 : ¬ i ≤ m₁ := by omega
        simp only [Flow.appendPts_apply, hnot0, ↓reduceIte, hnot1, hsub1]
        exact hsteps₂ (i - m₁) hj

/-- Cycle rotation of a closed `ODE.IsLocalGaugeChain` at $k \le m$. -/
theorem IsLocalGaugeChain.rotate {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ}
    {m k : ℕ} {pts : ℕ → E} {times : ℕ → ℝ}
    (h : IsLocalGaugeChain U X ε T m pts times) (hclosed : pts m = pts 0) (hk : k ≤ m) :
    IsLocalGaugeChain U X ε T m (Flow.rotatePts m k pts) (Flow.rotateTimes m k times) ∧
      Flow.rotatePts m k pts 0 = pts k ∧ Flow.rotatePts m k pts m = pts k ∧
      m - k ≤ m ∧ Flow.rotatePts m k pts (m - k) = pts 0 := by
  have hg : Flow.IsGaugeChain (localFlow U X) ε T m pts times :=
    Flow.isGaugeChain_iff.mpr ⟨h.1, fun i hi ↦ ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.2⟩⟩
  obtain ⟨hrot_g, hrot0, hrotm, hmk, hrot_mk⟩ := hg.rotate hclosed hk
  have hm_pos : 0 < m := h.1
  refine ⟨⟨h.1, fun i _ ↦ ?_, fun i hi ↦ ?_⟩, hrot0, hrotm, hmk, hrot_mk⟩
  · simp only [Flow.rotatePts_apply]
    split_ifs
    · exact h.2.1 k hk
    · exact h.2.1 ((i + k) % m) (Nat.mod_lt _ hm_pos).le
  · refine ⟨hrot_g.le_time hi, ?_, hrot_g.dist_le hi⟩
    have hne : i ≠ m := hi.ne
    simp only [Flow.rotateTimes_apply, Flow.rotatePts_apply, hne, ↓reduceIte]
    exact (h.2.2 ((i + k) % m) (Nat.mod_lt _ hm_pos)).2.1

/-- Cycle splicing of two closed `ODE.IsLocalGaugeChain`s. -/
theorem IsLocalGaugeChain.splice {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ}
    {m₁ m₂ k₁ k₂ : ℕ} {pts₁ pts₂ : ℕ → E} {times₁ times₂ : ℕ → ℝ} {p q r : E}
    (h₁ : IsLocalGaugeChain U X ε T m₁ pts₁ times₁) (h0₁ : pts₁ 0 = p) (hm₁ : pts₁ m₁ = p)
    (hk₁ : k₁ ≤ m₁) (hq₁ : pts₁ k₁ = q)
    (h₂ : IsLocalGaugeChain U X ε T m₂ pts₂ times₂) (h0₂ : pts₂ 0 = q) (hm₂ : pts₂ m₂ = q)
    (hk₂ : k₂ ≤ m₂) (hr₂ : pts₂ k₂ = r) :
    ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧
      pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = r := by
  obtain ⟨hrot₁, hrot₁_0, hrot₁_m, hmk₁_le, hrot₁_mk⟩ :=
    h₁.rotate (hm₁.trans h0₁.symm) hk₁
  have hjoin : Flow.rotatePts m₁ k₁ pts₁ m₁ = pts₂ 0 := by rw [hrot₁_m, hq₁, h0₂]
  have happ := hrot₁.append h₂ hjoin
  have happ_0 : Flow.appendPts m₁ (Flow.rotatePts m₁ k₁ pts₁) pts₂ 0 = q := by
    rw [Flow.appendPts_of_le _ _ (Nat.zero_le m₁), hrot₁_0, hq₁]
  have happ_end : Flow.appendPts m₁ (Flow.rotatePts m₁ k₁ pts₁) pts₂ (m₁ + m₂) = q := by
    rw [Flow.appendPts_add_of_pos m₁ _ _ h₂.1, hm₂]
  have hp_idx_le : m₁ - k₁ ≤ m₁ + m₂ := hmk₁_le.trans (Nat.le_add_right m₁ m₂)
  have happ_p : Flow.appendPts m₁ (Flow.rotatePts m₁ k₁ pts₁) pts₂ (m₁ - k₁) = p := by
    rw [Flow.appendPts_of_le _ _ hmk₁_le, hrot₁_mk, h0₁]
  obtain ⟨hfinal, hf0, hfm, -, hback⟩ :=
    happ.rotate (happ_end.trans happ_0.symm) hp_idx_le
  refine ⟨m₁ + m₂, _, _, hfinal, hf0.trans happ_p, hfm.trans happ_p, ?_⟩
  by_cases hk₂0 : k₂ = 0
  · subst hk₂0
    have hqr : q = r := h0₂.symm.trans hr₂
    exact ⟨m₁ + m₂ - (m₁ - k₁), Nat.sub_le _ _, by rw [hback, happ_0, hqr]⟩
  · have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂0
    let idx : ℕ := k₁ + k₂
    have hidx_le : idx ≤ m₁ + m₂ := Nat.add_le_add hk₁ hk₂
    refine ⟨idx, hidx_le, ?_⟩
    rcases eq_or_lt_of_le hk₂ with rfl | hk₂_lt
    · by_cases hidx_eq : idx = m₁ + k₂
      · have hk₁_eq : k₁ = m₁ := by dsimp only [idx] at hidx_eq; omega
        have hpq : p = q := by rw [← hm₁, ← hk₁_eq, hq₁]
        rw [hidx_eq, hfm, happ_p, hpq, hm₂.symm.trans hr₂]
      · simp only [Flow.rotatePts_apply, hidx_eq, ↓reduceIte]
        have hsum : idx + (m₁ - k₁) = m₁ + k₂ := by
          dsimp only [idx]
          calc k₁ + k₂ + (m₁ - k₁) = k₁ + (m₁ - k₁) + k₂ := by omega
            _ = m₁ + k₂ := by rw [Nat.add_sub_of_le hk₁]
        rw [hsum, Nat.mod_self, happ_0, hm₂.symm.trans hr₂]
    · have hidx_ne : idx ≠ m₁ + m₂ := by dsimp only [idx]; omega
      simp only [Flow.rotatePts_apply, hidx_ne, ↓reduceIte]
      have hsum : idx + (m₁ - k₁) = m₁ + k₂ := by
        dsimp only [idx]
        calc k₁ + k₂ + (m₁ - k₁) = k₁ + (m₁ - k₁) + k₂ := by omega
          _ = m₁ + k₂ := by rw [Nat.add_sub_of_le hk₁]
      have hlt : m₁ + k₂ < m₁ + m₂ := Nat.add_lt_add_left hk₂_lt m₁
      rw [hsum, Nat.mod_eq_of_lt hlt, Flow.appendPts_add_of_pos m₁ _ _ hk₂_pos, hr₂]

/-- Congruence of `ODE.IsLocalGaugeChain` under `Set.EqOn` of vector fields on $U$. -/
theorem IsLocalGaugeChain.congr_field {U : Set E} {X Y : E → E} {ε : E → ℝ} {T : ℝ}
    {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ}
    (hch : IsLocalGaugeChain U X ε T m pts times) (hXY : EqOn X Y U) :
    IsLocalGaugeChain U Y ε T m pts times := by
  rcases hch with ⟨hm1, hptsU, hsteps⟩
  refine ⟨hm1, hptsU, fun i hi ↦ ?_⟩
  obtain ⟨hti, hdom, hdist⟩ := hsteps i hi
  rw [← localFlowDomain_congr hXY]
  refine ⟨hti, hdom, ?_⟩
  rwa [← localFlow_congr hXY]

/-- Equivalence of `ODE.IsLocalGaugeChain` under `Set.EqOn` of vector fields on $U$. -/
theorem isLocalGaugeChain_congr {U : Set E} {X Y : E → E} (hXY : EqOn X Y U)
    {ε : E → ℝ} {T : ℝ} {m : ℕ} {pts : ℕ → E} {times : ℕ → ℝ} :
    IsLocalGaugeChain U X ε T m pts times ↔ IsLocalGaugeChain U Y ε T m pts times :=
  ⟨fun h ↦ h.congr_field hXY, fun h ↦ h.congr_field hXY.symm⟩

/-- Open-domain continuous-gauge chain recurrence of $p$ on $U \subseteq E$ for $X : E \to E$:
$p \in U$ and for every $T > 0$ and every continuous gauge $\varepsilon : E \to \mathbb{R}$
strictly positive on $U$, there exists a closed $(\varepsilon, T)$-chain on $U$ from $p$ to $p$. -/
def IsChainRecurrentOn (U : Set E) (X : E → E) (p : E) : Prop :=
  p ∈ U ∧ ∀ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
    ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧ pts 0 = p ∧ pts m = p

/-- Definitional expansion of `ODE.IsChainRecurrentOn`. -/
lemma isChainRecurrentOn_def (U : Set E) (X : E → E) (p : E) :
    IsChainRecurrentOn U X p ↔
      p ∈ U ∧ ∀ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
        ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧ pts 0 = p ∧ pts m = p := Iff.rfl

/-- Characterization of `ODE.IsChainRecurrentOn`. -/
@[simp, grind =]
lemma isChainRecurrentOn_iff {U : Set E} {X : E → E} {p : E} :
    IsChainRecurrentOn U X p ↔
      p ∈ U ∧ ∀ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
        ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧ pts 0 = p ∧ pts m = p := Iff.rfl

/-- Domain membership projection for `ODE.IsChainRecurrentOn`. -/
lemma IsChainRecurrentOn.mem {U : Set E} {X : E → E} {p : E}
    (hp : IsChainRecurrentOn U X p) : p ∈ U := hp.1

/-- The open-domain chain-recurrent set
$\mathcal{R}_X = \{p \in E \mid \mathrm{IsChainRecurrentOn}\ U\ X\ p\}$. -/
def chainRecurrentSetOn (U : Set E) (X : E → E) : Set E :=
  {p | IsChainRecurrentOn U X p}

/-- Definitional equality for `ODE.chainRecurrentSetOn`. -/
lemma chainRecurrentSetOn_def (U : Set E) (X : E → E) :
    chainRecurrentSetOn U X = {p | IsChainRecurrentOn U X p} := by rfl

/-- Membership characterization for `ODE.chainRecurrentSetOn`. -/
@[simp, grind =]
lemma mem_chainRecurrentSetOn_iff {U : Set E} {X : E → E} {p : E} :
    p ∈ chainRecurrentSetOn U X ↔ IsChainRecurrentOn U X p := Iff.rfl

/-- `ODE.chainRecurrentSetOn U X` is contained in $U$. -/
theorem chainRecurrentSetOn_subset (U : Set E) (X : E → E) :
    chainRecurrentSetOn U X ⊆ U :=
  fun _ hp ↦ hp.1

/-- Every chain-recurrent point on $U$ is forward complete: for every $t \ge 0$,
$(t, p) \in \mathrm{localFlowDomain}\ U\ X$. -/
theorem IsChainRecurrentOn.mem_localFlowDomain_nonneg {U : Set E} {X : E → E} {p : E}
    (hp : IsChainRecurrentOn U X p) {t : ℝ} (ht : 0 ≤ t) :
    (t, p) ∈ localFlowDomain U X := by
  obtain ⟨m, pts, times, hch, h0, -⟩ :=
    hp.2 (t + 1) (by linarith) (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ one_pos)
  have hstep := hch.2.2 0 hch.1
  rw [h0] at hstep
  exact hstep.2.1 t ⟨ht, by linarith [hstep.1]⟩

/-- Strict-jump equivalence for `ODE.IsChainRecurrentOn` on an open set $U$. -/
theorem isChainRecurrentOn_iff_strict {U : Set E} {X : E → E} {p : E} :
    IsChainRecurrentOn U X p ↔
      p ∈ U ∧ ∀ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
        ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
          (∀ i < m, T ≤ times i ∧
            (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
            dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
              ε (localFlow U X (times i) (pts i))) ∧
          pts 0 = p ∧ pts m = p := by
  refine and_congr_right fun _ ↦ forall_congr' fun T ↦ imp_congr_right fun hT ↦ ?_
  constructor
  · intro hp ε hε_cont hε_pos
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp (fun x ↦ ε x / 2) (hε_cont.div_const 2) (fun x hx ↦ half_pos (hε_pos x hx))
    refine ⟨m, pts, times, hch.1, hch.2.1, fun i hi ↦ ?_, h0, hm⟩
    obtain ⟨hti, hdom, hdist⟩ := hch.2.2 i hi
    have hmem : localFlow U X (times i) (pts i) ∈ U :=
      localFlow_mem (hdom (times i) ⟨hT.le.trans hti, le_rfl⟩)
    exact ⟨hti, hdom, hdist.trans_lt (half_lt_self (hε_pos _ hmem))⟩
  · intro hp ε hε_cont hε_pos
    obtain ⟨m, pts, times, hm1, hpts, hsteps, h0, hm⟩ := hp ε hε_cont hε_pos
    exact ⟨m, pts, times, ⟨hm1, hpts, fun i hi ↦
      ⟨(hsteps i hi).1, (hsteps i hi).2.1, (hsteps i hi).2.2.le⟩⟩, h0, hm⟩

/-- Equivalence of `ODE.IsChainRecurrentOn` under `Set.EqOn` of vector fields on $U$. -/
theorem isChainRecurrentOn_congr {U : Set E} {X Y : E → E} (hXY : EqOn X Y U) {p : E} :
    IsChainRecurrentOn U X p ↔ IsChainRecurrentOn U Y p := by
  refine and_congr_right fun _ ↦ forall_congr' fun T ↦ imp_congr_right fun _ ↦
    forall_congr' fun ε ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact exists_congr fun m ↦ exists_congr fun pts ↦ exists_congr fun times ↦
    and_congr_left fun _ ↦ isLocalGaugeChain_congr hXY

/-- Congruence of `ODE.chainRecurrentSetOn` under `Set.EqOn` of vector fields on $U$. -/
theorem chainRecurrentSetOn_congr {U : Set E} {X Y : E → E} (hXY : EqOn X Y U) :
    chainRecurrentSetOn U X = chainRecurrentSetOn U Y := by
  ext p
  exact isChainRecurrentOn_congr hXY

/-- Open-domain continuous-gauge chain equivalence $p \sim_X q$ on $U \subseteq E$. -/
def ChainTransitiveRelOn (U : Set E) (X : E → E) (p q : E) : Prop :=
  IsChainRecurrentOn U X p ∧ IsChainRecurrentOn U X q ∧
    ∃ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
      ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧
        pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q

/-- Definitional expansion of `ODE.ChainTransitiveRelOn`. -/
lemma chainTransitiveRelOn_def (U : Set E) (X : E → E) (p q : E) :
    ChainTransitiveRelOn U X p q ↔
      IsChainRecurrentOn U X p ∧ IsChainRecurrentOn U X q ∧
        ∃ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
          ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := Iff.rfl

/-- Characterization of `ODE.ChainTransitiveRelOn`. -/
@[simp, grind =]
lemma chainTransitiveRelOn_iff {U : Set E} {X : E → E} {p q : E} :
    ChainTransitiveRelOn U X p q ↔
      IsChainRecurrentOn U X p ∧ IsChainRecurrentOn U X q ∧
        ∃ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
          ∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := Iff.rfl

/-- Strict-jump equivalence for `ODE.ChainTransitiveRelOn` on an open set $U$. -/
theorem chainTransitiveRelOn_iff_strict {U : Set E} {X : E → E} {p q : E} :
    ChainTransitiveRelOn U X p q ↔
      IsChainRecurrentOn U X p ∧ IsChainRecurrentOn U X q ∧
        ∃ T > 0, ∀ ε : E → ℝ, ContinuousOn ε U → (∀ x ∈ U, 0 < ε x) →
          ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
            (∀ i < m, T ≤ times i ∧
              (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
              dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
                ε (localFlow U X (times i) (pts i))) ∧
            pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = q := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun T ↦
    and_congr_right fun hT ↦ ?_
  constructor
  · intro hchain ε hε_cont hε_pos
    obtain ⟨m, pts, times, hch, h0, hm, hk⟩ :=
      hchain (fun x ↦ ε x / 2) (hε_cont.div_const 2) (fun x hx ↦ half_pos (hε_pos x hx))
    refine ⟨m, pts, times, hch.1, hch.2.1, fun i hi ↦ ?_, h0, hm, hk⟩
    obtain ⟨hti, hdom, hdist⟩ := hch.2.2 i hi
    have hmem : localFlow U X (times i) (pts i) ∈ U :=
      localFlow_mem (hdom (times i) ⟨hT.le.trans hti, le_rfl⟩)
    exact ⟨hti, hdom, hdist.trans_lt (half_lt_self (hε_pos _ hmem))⟩
  · intro hchain ε hε_cont hε_pos
    obtain ⟨m, pts, times, hm1, hpts, hsteps, h0, hm, hk⟩ := hchain ε hε_cont hε_pos
    exact ⟨m, pts, times, ⟨hm1, hpts, fun i hi ↦
      ⟨(hsteps i hi).1, (hsteps i hi).2.1, (hsteps i hi).2.2.le⟩⟩, h0, hm, hk⟩

/-- The open-domain chain-transitive component
$\{q \in E \mid \mathrm{ChainTransitiveRelOn}\ U\ X\ p\ q\}$. -/
def chainTransitiveComponentOn (U : Set E) (X : E → E) (p : E) : Set E :=
  {q | ChainTransitiveRelOn U X p q}

/-- Definitional equality for `ODE.chainTransitiveComponentOn`. -/
lemma chainTransitiveComponentOn_def (U : Set E) (X : E → E) (p : E) :
    chainTransitiveComponentOn U X p = {q | ChainTransitiveRelOn U X p q} := by rfl

/-- Membership characterization for `ODE.chainTransitiveComponentOn`. -/
@[simp, grind =]
lemma mem_chainTransitiveComponentOn_iff {U : Set E} {X : E → E} {p q : E} :
    q ∈ chainTransitiveComponentOn U X p ↔ ChainTransitiveRelOn U X p q := Iff.rfl

/-- Every open-domain chain-transitive component lies in `ODE.chainRecurrentSetOn U X`. -/
theorem chainTransitiveComponentOn_subset {U : Set E} {X : E → E} {p : E} :
    chainTransitiveComponentOn U X p ⊆ chainRecurrentSetOn U X :=
  fun _ h ↦ h.2.1

/-- Reflexivity of `ODE.ChainTransitiveRelOn` on `ODE.chainRecurrentSetOn U X`. -/
theorem IsChainRecurrentOn.chainTransitiveRelOn_self {U : Set E} {X : E → E} {p : E}
    (hp : IsChainRecurrentOn U X p) :
    ChainTransitiveRelOn U X p p := by
  refine ⟨hp, hp, 1, one_pos, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 1 one_pos ε hε_cont hε_pos
  exact ⟨m, pts, times, hch, h0, hm, 0, Nat.zero_le m, h0⟩

/-- Symmetry of `ODE.ChainTransitiveRelOn`, proved by cycle rotation. -/
theorem ChainTransitiveRelOn.symm {U : Set E} {X : E → E} {p q : E}
    (h : ChainTransitiveRelOn U X p q) :
    ChainTransitiveRelOn U X q p := by
  rcases h with ⟨hp, hq, T, hT, hchain⟩
  refine ⟨hq, hp, T, hT, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain ε hε_cont hε_pos
  obtain ⟨hrot, hrot0, hrotm, hmk, hrot_mk⟩ := hch.rotate (hm.trans h0.symm) hk
  exact ⟨m, Flow.rotatePts m k pts, Flow.rotateTimes m k times, hrot,
    hrot0.trans hpts_k, hrotm.trans hpts_k, m - k, hmk, hrot_mk.trans h0⟩

/-- Transitivity of `ODE.ChainTransitiveRelOn` on an open set $U$, proved via cycle splicing. -/
theorem ChainTransitiveRelOn.trans {U : Set E} {X : E → E} {p q r : E}
    (hpq : ChainTransitiveRelOn U X p q) (hqr : ChainTransitiveRelOn U X q r) :
    ChainTransitiveRelOn U X p r := by
  rcases hpq with ⟨hp, _, T₁, hT₁, hchain₁⟩
  rcases hqr with ⟨_, hr, T₂, hT₂, hchain₂⟩
  refine ⟨hp, hr, min T₁ T₂, lt_min hT₁ hT₂, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨m₁, pts₁, times₁, hch₁, h0₁, hm₁, k₁, hk₁, hq₁⟩ := hchain₁ ε hε_cont hε_pos
  obtain ⟨m₂, pts₂, times₂, hch₂, h0₂, hm₂, k₂, hk₂, hr₂⟩ := hchain₂ ε hε_cont hε_pos
  exact (hch₁.mono hT₁.le (fun _ _ ↦ le_rfl) (min_le_left T₁ T₂)).splice h0₁ hm₁ hk₁ hq₁
    (hch₂.mono hT₂.le (fun _ _ ↦ le_rfl) (min_le_right T₁ T₂)) h0₂ hm₂ hk₂ hr₂

/-- `ODE.ChainTransitiveRelOn U X` defines an equivalence relation on
`ODE.chainRecurrentSetOn U X`. -/
theorem equivalence_chainTransitiveRelOn_subtype {U : Set E} (X : E → E) :
    Equivalence (fun a b : chainRecurrentSetOn U X ↦ ChainTransitiveRelOn U X a.val b.val) where
  refl a := a.property.chainTransitiveRelOn_self
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Equality of chain-transitive components on an open set $U$ is equivalent to
`ODE.ChainTransitiveRelOn`. -/
theorem chainTransitiveComponentOn_eq_iff {U : Set E} {X : E → E} {p q : E}
    (hq : q ∈ chainRecurrentSetOn U X) :
    chainTransitiveComponentOn U X p = chainTransitiveComponentOn U X q ↔
      ChainTransitiveRelOn U X p q := by
  constructor
  · intro heq
    have hqq : q ∈ chainTransitiveComponentOn U X q := hq.chainTransitiveRelOn_self
    rwa [← heq] at hqq
  · intro hpq
    ext r
    simp only [mem_chainTransitiveComponentOn_iff]
    exact ⟨fun hpr ↦ hpq.symm.trans hpr, fun hqr ↦ hpq.trans hqr⟩

/-- Congruence of `ODE.ChainTransitiveRelOn` under `Set.EqOn` of vector fields on $U$. -/
theorem chainTransitiveRelOn_congr {U : Set E} {X Y : E → E} (hXY : EqOn X Y U) {p q : E} :
    ChainTransitiveRelOn U X p q ↔ ChainTransitiveRelOn U Y p q := by
  refine and_congr (isChainRecurrentOn_congr hXY)
    (and_congr (isChainRecurrentOn_congr hXY) ?_)
  refine exists_congr fun T ↦ and_congr_right fun _ ↦
    forall_congr' fun ε ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact exists_congr fun m ↦ exists_congr fun pts ↦ exists_congr fun times ↦
    and_congr_left fun _ ↦ isLocalGaugeChain_congr hXY

/-- Congruence of `ODE.chainTransitiveComponentOn` under `Set.EqOn` of vector fields on $U$. -/
theorem chainTransitiveComponentOn_congr {U : Set E} {X Y : E → E} (hXY : EqOn X Y U) (p : E) :
    chainTransitiveComponentOn U X p = chainTransitiveComponentOn U Y p := by
  ext q
  exact chainTransitiveRelOn_congr hXY

/-- Every equilibrium $p \in U$ with $X(p) = 0$ is chain recurrent on $U$. -/
theorem isChainRecurrentOn_of_eq_zero {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {p : E} (hp : p ∈ U) (hXp : X p = 0) :
    IsChainRecurrentOn U X p := by
  have hconst : ∀ t ∈ (Set.univ : Set ℝ),
      (fun _ : ℝ ↦ p) t ∈ U ∧ HasDerivAt (fun _ : ℝ ↦ p) (X ((fun _ : ℝ ↦ p) t)) t := by
    intro t _
    refine ⟨hp, ?_⟩
    rw [hXp]
    exact hasDerivAt_const t p
  obtain ⟨hdom, heq⟩ := subset_localFlowDomain_and_eqOn_of_solution hU hX isOpen_univ
    ordConnected_univ (mem_univ 0) rfl hconst
  refine ⟨hp, fun T _ ε _ hε_pos ↦ ?_⟩
  refine ⟨1, fun _ ↦ p, fun _ ↦ T, ⟨le_rfl, fun _ _ ↦ hp, fun _ _ ↦ ?_⟩, rfl, rfl⟩
  refine ⟨le_rfl, fun s _ ↦ hdom s (mem_univ s), ?_⟩
  have hT_eq : localFlow U X T p = p := (heq (mem_univ T)).symm
  dsimp only
  rw [hT_eq, dist_self]
  exact (hε_pos p hp).le

/-- Every periodic point $p \in U$ with $(P, p) \in \mathrm{localFlowDomain}\ U\ X$ ($P > 0$) and
`localFlow U X P p = p` is chain recurrent on $U$. -/
theorem isChainRecurrentOn_of_periodic {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {p : E} {P : ℝ} (hP : 0 < P)
    (hdomP : (P, p) ∈ localFlowDomain U X) (hperP : localFlow U X P p = p) :
    IsChainRecurrentOn U X p := by
  have hp : p ∈ U := mem_of_mem_localFlowDomain hdomP
  have hiter : ∀ n : ℕ, ((n : ℝ) * P, p) ∈ localFlowDomain U X ∧
      localFlow U X ((n : ℝ) * P) p = p := fun n ↦ by
    induction n with
    | zero =>
      simpa using And.intro (zero_mem_localFlowDomain_of_mem hdomP) (localFlow_zero U X p)
    | succ n ih =>
      have hstep : (P, localFlow U X ((n : ℝ) * P) p) ∈ localFlowDomain U X := by
        rwa [ih.2]
      obtain ⟨hdom_sum, heq_sum⟩ := localFlow_add hU hX ih.1 hstep
      have hcast : ((n + 1 : ℕ) : ℝ) * P = (n : ℝ) * P + P := by push_cast; ring
      rw [hcast]
      refine ⟨hdom_sum, ?_⟩
      rw [← heq_sum, ih.2, hperP]
  refine ⟨hp, fun T hT ε _ hε_pos ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (T / P)
  let m : ℕ := max 1 k
  have hm_ge : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 k
  have ht : T ≤ (m : ℝ) * P := by
    have := (div_le_iff₀ hP).mp (hk.trans hm_ge)
    linarith
  refine ⟨1, fun _ ↦ p, fun _ ↦ (m : ℝ) * P, (isLocalGaugeChain_iff_endpoint_mem hT.le).mpr
    ⟨le_rfl, fun _ _ ↦ hp, fun _ _ ↦ ⟨ht, (hiter m).1, ?_⟩⟩, rfl, rfl⟩
  rw [(hiter m).2, dist_self]
  exact (hε_pos p hp).le

private lemma exists_localGaugeChain_for_subGauge [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (p : U)
    {ε : U → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ y : U, 0 < ε y) {T : ℝ}
    {P : ℕ → (ℕ → E) → Prop}
    (hex : ∀ εE : E → ℝ, ContinuousOn εE U → (∀ x ∈ U, 0 < εE x) →
      ∃ m pts times, IsLocalGaugeChain U X εE T m pts times ∧
        pts 0 = p.val ∧ pts m = p.val ∧ P m pts) :
    ∃ (m : ℕ) (ptsU : ℕ → U) (times : ℕ → ℝ),
      Flow.IsGaugeChain (completeFlow hU hX hc) ε T m ptsU times ∧
      ptsU 0 = p ∧ ptsU m = p ∧ (∃ pts, (∀ i ≤ m, (ptsU i : E) = pts i) ∧ P m pts) := by
  let εE : E → ℝ := fun x ↦
    by classical exact if hx : x ∈ U then ε ⟨x, hx⟩ else 1
  have hεE_eq : ∀ x (hx : x ∈ U), εE x = ε ⟨x, hx⟩ := fun x hx ↦ by
    classical exact dite_eq_left hx
  have hεE_cont : ContinuousOn εE U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : U.domRestrict εE = ε := funext fun y ↦ hεE_eq y.val y.property
    rwa [hfun]
  have hεE_pos : ∀ x ∈ U, 0 < εE x := fun x hx ↦ by
    rw [hεE_eq x hx]
    exact hε_pos ⟨x, hx⟩
  obtain ⟨m, pts, times, hch, h0, hm, hP⟩ := hex εE hεE_cont hεE_pos
  let ptsU : ℕ → U := fun i ↦
    by classical exact if hi : i ≤ m then ⟨pts i, hch.2.1 i hi⟩ else p
  have hptsU_le : ∀ i ≤ m, (ptsU i : E) = pts i := fun i hi ↦ by
    classical
    change (if h : i ≤ m then (⟨pts i, hch.2.1 i h⟩ : U) else p).val = pts i
    rw [dite_eq_left hi]
  refine ⟨m, ptsU, times, Flow.isGaugeChain_iff.mpr ⟨hch.1, fun i hi ↦ ⟨(hch.2.2 i hi).1, ?_⟩⟩,
    Subtype.ext ((hptsU_le 0 (Nat.zero_le m)).trans h0),
    Subtype.ext ((hptsU_le m le_rfl).trans hm), pts, hptsU_le, hP⟩
  have hi_le : i ≤ m := hi.le
  have hi1_le : i + 1 ≤ m := hi
  change dist ((completeFlow hU hX hc (times i) (ptsU i) : U) : E) (ptsU (i + 1)).val ≤
    ε (completeFlow hU hX hc (times i) (ptsU i))
  rw [coe_completeFlow_apply, hptsU_le i hi_le, hptsU_le (i + 1) hi1_le]
  have hdist := (hch.2.2 i hi).2.2
  have hmem_fl : localFlow U X (times i) (pts i) ∈ U :=
    hc.localFlow_mem (times i) (hch.2.1 i hi_le)
  rw [hεE_eq _ hmem_fl] at hdist
  have hsub_eq : (⟨localFlow U X (times i) (pts i), hmem_fl⟩ : U) =
      completeFlow hU hX hc (times i) (ptsU i) :=
    Subtype.ext (by rw [coe_completeFlow_apply, hptsU_le i hi_le])
  rwa [hsub_eq] at hdist

private lemma isLocalGaugeChain_of_completeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {ε : E → ℝ} {T : ℝ} {m : ℕ} {ptsU : ℕ → U} {times : ℕ → ℝ}
    (hch : Flow.IsGaugeChain (completeFlow hU hX hc) (fun y : U ↦ ε y.val) T m ptsU times) :
    IsLocalGaugeChain U X ε T m (fun i ↦ (ptsU i).val) times := by
  refine ⟨hch.one_le, fun i _ ↦ (ptsU i).property, fun i hi ↦ ?_⟩
  refine ⟨hch.le_time hi, fun s _ ↦ (isCompleteOn_iff.mp hc) (ptsU i).val (ptsU i).property s, ?_⟩
  have hdist := hch.dist_le hi
  change dist ((completeFlow hU hX hc (times i) (ptsU i) : U) : E) (ptsU (i + 1)).val ≤
    ε ((completeFlow hU hX hc (times i) (ptsU i) : U) : E) at hdist
  rwa [coe_completeFlow_apply] at hdist

/-- When $X$ is complete on open $U \subseteq E$, `ODE.IsChainRecurrentOn U X p.val` is equivalent
to `Flow.IsChainRecurrent (ODE.completeFlow hU hX hc) p`. -/
theorem isChainRecurrentOn_iff_completeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (p : U) :
    IsChainRecurrentOn U X p.val ↔ Flow.IsChainRecurrent (completeFlow hU hX hc) p := by
  rw [Flow.isChainRecurrent_iff]
  constructor
  · intro hp T hT ε hε_cont hε_pos
    obtain ⟨m, ptsU, times, hch, h0, hm, -⟩ := exists_localGaugeChain_for_subGauge hU hX hc p
      hε_cont hε_pos (P := fun _ _ ↦ True) (fun εE hcont hpos ↦ by
        obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 T hT εE hcont hpos
        exact ⟨m, pts, times, hch, h0, hm, trivial⟩)
    exact ⟨m, ptsU, times, hch, h0, hm⟩
  · intro hp
    refine ⟨p.property, fun T hT ε hε_cont hε_pos ↦ ?_⟩
    obtain ⟨m, ptsU, times, hch, h0, hm⟩ := hp T hT (fun y : U ↦ ε y.val)
      (continuousOn_iff_continuous_domRestrict.mp hε_cont) (fun y ↦ hε_pos y.val y.property)
    exact ⟨m, fun i ↦ (ptsU i).val, times, isLocalGaugeChain_of_completeFlow hU hX hc hch,
      congrArg Subtype.val h0, congrArg Subtype.val hm⟩

/-- When $X$ is complete on open $U \subseteq E$, `ODE.ChainTransitiveRelOn U X p.val q.val` is
equivalent to `Flow.ChainTransitiveRel (ODE.completeFlow hU hX hc) p q`. -/
theorem chainTransitiveRelOn_iff_completeFlow [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) (p q : U) :
    ChainTransitiveRelOn U X p.val q.val ↔
      Flow.ChainTransitiveRel (completeFlow hU hX hc) p q := by
  rw [chainTransitiveRelOn_iff, Flow.chainTransitiveRel_iff]
  refine and_congr (isChainRecurrentOn_iff_completeFlow hU hX hc p)
    (and_congr (isChainRecurrentOn_iff_completeFlow hU hX hc q) ?_)
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hchain ε hε_cont hε_pos
    obtain ⟨m, ptsU, times, hch, h0, hm, pts, hptsU_le, k, hk, hpts_k⟩ :=
      exists_localGaugeChain_for_subGauge hU hX hc p hε_cont hε_pos
        (P := fun m pts ↦ ∃ k ≤ m, pts k = q.val) (fun εE hcont hpos ↦ hchain εE hcont hpos)
    exact ⟨m, ptsU, times, hch, h0, hm, k, hk, Subtype.ext ((hptsU_le k hk).trans hpts_k)⟩
  · intro hchain ε hε_cont hε_pos
    obtain ⟨m, ptsU, times, hch, h0, hm, k, hk, hpts_k⟩ := hchain (fun y : U ↦ ε y.val)
      (continuousOn_iff_continuous_domRestrict.mp hε_cont) (fun y ↦ hε_pos y.val y.property)
    exact ⟨m, fun i ↦ (ptsU i).val, times, isLocalGaugeChain_of_completeFlow hU hX hc hch,
      congrArg Subtype.val h0, congrArg Subtype.val hm, k, hk, congrArg Subtype.val hpts_k⟩

/-- Relative closedness of `ODE.chainRecurrentSetOn U X` in $U$ when $X$ is complete on $U$:
`closure (chainRecurrentSetOn U X) ∩ U = chainRecurrentSetOn U X`. -/
theorem closure_chainRecurrentSetOn_inter_eq_of_isCompleteOn [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) :
    closure (chainRecurrentSetOn U X) ∩ U = chainRecurrentSetOn U X := by
  refine Subset.antisymm ?_ (fun p hp ↦ ⟨subset_closure hp, hp.1⟩)
  rintro p ⟨hp_cl, hpU⟩
  let φ := completeFlow hU hX hc
  have hpre : (Subtype.val : U → E) ⁻¹' chainRecurrentSetOn U X = Flow.chainRecurrentSet φ := by
    ext y
    rw [mem_preimage, mem_chainRecurrentSetOn_iff, Flow.mem_chainRecurrentSet_iff]
    exact isChainRecurrentOn_iff_completeFlow hU hX hc y
  have hclosed_sub : IsClosed ((Subtype.val : U → E) ⁻¹' chainRecurrentSetOn U X) := by
    rw [hpre]
    exact Flow.isClosed_chainRecurrentSet φ
  have hmem_cl_sub : (⟨p, hpU⟩ : U) ∈
      closure ((Subtype.val : U → E) ⁻¹' chainRecurrentSetOn U X) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : (Subtype.val : U → E) '' ((Subtype.val : U → E) ⁻¹' chainRecurrentSetOn U X) =
        chainRecurrentSetOn U X := by
      ext x
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hx.1, hx⟩⟩
    rwa [himg]
  exact hclosed_sub.closure_subset hmem_cl_sub

/-- Openness of the gradient-like region $U \setminus \mathcal{R}_X$ when $X$ is complete on open
$U \subseteq E$. -/
theorem isOpen_diff_chainRecurrentSetOn_of_isCompleteOn [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) :
    IsOpen (U \ chainRecurrentSetOn U X) := by
  have hcl := closure_chainRecurrentSetOn_inter_eq_of_isCompleteOn hU hX hc
  have heq : U \ chainRecurrentSetOn U X = U \ closure (chainRecurrentSetOn U X) := by
    ext x
    simp only [Set.mem_sdiff]
    refine and_congr_right fun hxU ↦ not_congr ?_
    constructor
    · exact fun hxR ↦ subset_closure hxR
    · intro hx_cl
      have hx_inter : x ∈ closure (chainRecurrentSetOn U X) ∩ U := ⟨hx_cl, hxU⟩
      rwa [hcl] at hx_inter
  rw [heq]
  exact hU.sdiff isClosed_closure

/-- Flow invariance of `ODE.chainRecurrentSetOn U X` under `ODE.localFlow` when $X$ is complete on
$U$. -/
theorem localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    (t : ℝ) {p : E} (hp : p ∈ U) :
    localFlow U X t p ∈ chainRecurrentSetOn U X ↔ p ∈ chainRecurrentSetOn U X := by
  let pU : U := ⟨p, hp⟩
  let qU : U := completeFlow hU hX hc t pU
  have hq : qU.val = localFlow U X t p := coe_completeFlow_apply hU hX hc t pU
  rw [← hq, mem_chainRecurrentSetOn_iff, isChainRecurrentOn_iff_completeFlow hU hX hc qU,
    mem_chainRecurrentSetOn_iff, isChainRecurrentOn_iff_completeFlow hU hX hc pU,
    ← Flow.mem_chainRecurrentSet_iff, ← Flow.mem_chainRecurrentSet_iff]
  exact Flow.mem_chainRecurrentSet_flow_iff (completeFlow hU hX hc) t pU

/-- Every chain-recurrent point $p \in \mathcal{R}_X$ is chain equivalent to every point
`localFlow U X s p` on its orbit when $X$ is complete on $U$. -/
theorem chainTransitiveRelOn_localFlow_self_of_isCompleteOn [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) (s : ℝ) :
    ChainTransitiveRelOn U X p (localFlow U X s p) := by
  let pU : U := ⟨p, hp.1⟩
  let qU : U := completeFlow hU hX hc s pU
  have hq : qU.val = localFlow U X s p := coe_completeFlow_apply hU hX hc s pU
  rw [← hq, chainTransitiveRelOn_iff_completeFlow hU hX hc pU qU]
  exact Flow.chainTransitiveRel_flow_self (completeFlow hU hX hc)
    (Flow.mem_chainRecurrentSet_iff.mpr
      ((isChainRecurrentOn_iff_completeFlow hU hX hc pU).mp hp)) s

/-- Forward-time gauge chains visiting `localFlow U X t p` ($t > 0$) for any $p \in \mathcal{R}_X$
without requiring global completeness. -/
private lemma exists_localGaugeChain_localFlow_of_pos [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) {t : ℝ} (ht_pos : 0 < t)
    {T : ℝ} (_hT : 0 < T) {ε : E → ℝ} (hε_cont : ContinuousOn ε U)
    (hε_pos : ∀ x ∈ U, 0 < ε x) :
    (∃ m pts times, IsLocalGaugeChain U X ε T m pts times ∧
      pts 0 = localFlow U X t p ∧ pts m = localFlow U X t p) ∧
    (∃ m pts times, IsLocalGaugeChain U X ε (min 1 t) m pts times ∧
      pts 0 = p ∧ pts m = p ∧ ∃ k ≤ m, pts k = localFlow U X t p) := by
  let q : E := localFlow U X t p
  have htp_dom : (t, p) ∈ localFlowDomain U X :=
    (mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg ht_pos.le
  have hq_mem : q ∈ U := localFlow_mem htp_dom
  have hsub : (Icc 0 t) ×ˢ ({p} : Set E) ⊆ localFlowDomain U X := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff.mp (show x ∈ ({p} : Set E) from hx)]
    exact (mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg hs.1
  obtain ⟨u_t, v_p, -, hv_open, hIu, hpv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (isOpen_localFlowDomain hU hX) hsub
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (hv_open.inter hU) p ⟨hpv (mem_singleton p), hp.1⟩
  have hε_at : ContinuousAt ε q := (hε_cont q hq_mem).continuousAt (hU.mem_nhds hq_mem)
  obtain ⟨η₂, hη₂, hballε⟩ := Metric.continuousAt_iff.mp hε_at _ (half_pos (hε_pos q hq_mem))
  let η : ℝ := min η₂ (ε q / 2)
  have hη_pos : 0 < η := lt_min hη₂ (half_pos (hε_pos q hq_mem))
  have hflow_at : ContinuousAt (fun z ↦ localFlow U X t z) p :=
    ((contDiffOn_localFlow le_rfl hU hX).continuousOn.continuousAt
      ((isOpen_localFlowDomain hU hX).mem_nhds htp_dom)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ₂, hδ₂, hball_flow⟩ := Metric.continuousAt_iff.mp hflow_at η hη_pos
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  let ε' : E → ℝ := fun x ↦ min (ε x) (δ / 2)
  have hε'_cont : ContinuousOn ε' U := hε_cont.inf continuousOn_const
  have hε'_pos : ∀ x ∈ U, 0 < ε' x := fun x hx ↦ lt_min (hε_pos x hx) (half_pos hδ_pos)
  let T' : ℝ := max T 1 + t
  have hT' : 0 < T' := add_pos (lt_of_lt_of_le zero_lt_one (le_max_right T 1)) ht_pos
  obtain ⟨m₀, pts₀, times₀, hch₀, h0₀, hm₀⟩ :=
    (mem_chainRecurrentSetOn_iff.mp hp).2 T' hT' ε' hε'_cont hε'_pos
  let m : ℕ := m₀ + m₀
  let pts : ℕ → E := Flow.appendPts m₀ pts₀ pts₀
  let times : ℕ → ℝ := Flow.appendTimes m₀ times₀ times₀
  have hch : IsLocalGaugeChain U X ε' T' m pts times := hch₀.append hch₀ (hm₀.trans h0₀.symm)
  have hm₀_pos : 1 ≤ m₀ := hch₀.1
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  have h0_lt_m : 0 < m := by omega
  have hpts0 : pts 0 = p := by simp [pts, Flow.appendPts_apply, h0₀]
  have hptsm : pts m = p := by
    have hnot : ¬ (m₀ + m₀ ≤ m₀) := by omega
    simp [pts, m, Flow.appendPts_apply, hnot, hm₀]
  have hneg_dom : (-t, q) ∈ localFlowDomain U X := neg_mem_localFlowDomain hU hX htp_dom
  have hneg_val : localFlow U X (-t) q = p := localFlow_neg_localFlow hU hX htp_dom
  have hstep0_dom : ∀ s ∈ Icc 0 (times 0 - t), (s, q) ∈ localFlowDomain U X := fun s hs ↦ by
    have hdom_ts := (hch.2.2 0 h0_lt_m).2.1 (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hpts0, ← hneg_val] at hdom_ts
    have hsum := (localFlow_add hU hX hneg_dom hdom_ts).1
    rwa [neg_add_cancel_left] at hsum
  have hstep0_val : localFlow U X (times 0 - t) q = localFlow U X (times 0) p := by
    have hts : t + (times 0 - t) ∈ Icc 0 (times 0) :=
      ⟨by linarith [(hch.2.2 0 h0_lt_m).1, ht_pos], by linarith⟩
    have hdom_ts := (hch.2.2 0 h0_lt_m).2.1 _ hts
    rw [hpts0, ← hneg_val] at hdom_ts
    have heq := (localFlow_add hU hX hneg_dom hdom_ts).2
    rw [hneg_val, add_sub_cancel] at heq
    rw [heq, neg_add_eq_sub]
  have hz_ball : ∀ z : E, dist z p ≤ δ / 2 →
      (∀ u ∈ Icc 0 t, (u, z) ∈ localFlowDomain U X) ∧
        dist (localFlow U X t z) q < ε (localFlow U X t z) := fun z hz ↦ by
    have hz_lt : dist z p < δ := lt_of_le_of_lt hz (half_lt_self hδ_pos)
    have hdist_η := hball_flow (hz_lt.trans_le (min_le_right _ _))
    have h2 := hballε (hdist_η.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h2
    exact ⟨fun u hu ↦ huv ⟨hIu hu, (hball₁ (hz_lt.trans_le (min_le_left _ _))).1⟩,
      (hdist_η.trans_le (min_le_right _ _)).trans (by linarith [(abs_lt.mp h2).1])⟩
  refine ⟨?_, ?_⟩
  · let pts₁ : ℕ → E := fun i ↦ if i = 0 ∨ i = m then q else pts i
    let times₁ : ℕ → ℝ := fun i ↦
      if i = 0 then times 0 - t else if i = m - 1 then times (m - 1) + t else times i
    refine ⟨m, pts₁, times₁, ⟨hch.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      by simp [pts₁, q], by simp [pts₁, q]⟩
    · dsimp only [pts₁]; split_ifs <;> [exact hq_mem; exact hch.2.1 i hi]
    · by_cases hi0 : i = 0
      · subst hi0
        have hdist0 := (hch.2.2 0 h0_lt_m).2.2
        rw [hpts0] at hdist0
        rw [show times₁ 0 = times 0 - t by simp [times₁], show pts₁ 0 = q by simp [pts₁],
          show pts₁ (0 + 1) = pts 1 by
            dsimp only [pts₁]; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega,
          hstep0_val]
        exact ⟨by linarith [(hch.2.2 0 h0_lt_m).1, le_max_left T 1], hstep0_dom,
          hdist0.trans (min_le_left _ _)⟩
      · by_cases him : i = m - 1
        · subst him
          have hm1_step := hch.2.2 (m - 1) hi
          have hdist_m1 := hm1_step.2.2
          rw [(by omega : m - 1 + 1 = m), hptsm] at hdist_m1
          obtain ⟨hz_dom, hz_ε⟩ := hz_ball _ (hdist_m1.trans (min_le_right _ _))
          have hs_dom1 : (times (m - 1), pts (m - 1)) ∈ localFlowDomain U X :=
            hm1_step.2.1 _ ⟨by linarith [hm1_step.1, ht_pos, le_max_right T 1], le_rfl⟩
          have hdom_sum : ∀ s ∈ Icc 0 (times (m - 1) + t),
              (s, pts (m - 1)) ∈ localFlowDomain U X := fun s hs ↦ by
            rcases le_or_gt s (times (m - 1)) with hs1 | hs1
            · exact hm1_step.2.1 s ⟨hs.1, hs1⟩
            · have hsum := (localFlow_add hU hX hs_dom1 (hz_dom (s - times (m - 1))
                ⟨sub_nonneg.mpr hs1.le, by linarith [hs.2]⟩)).1
              rwa [add_sub_cancel] at hsum
          have hval_sum : localFlow U X (times (m - 1) + t) (pts (m - 1)) =
              localFlow U X t (localFlow U X (times (m - 1)) (pts (m - 1))) :=
            (localFlow_add hU hX hs_dom1 (hz_dom t ⟨ht_pos.le, le_rfl⟩)).2.symm
          rw [show times₁ (m - 1) = times (m - 1) + t by
                dsimp only [times₁]
                rw [ite_eq_right_iff.mpr fun h ↦ by exfalso; omega,
                  ite_eq_left_iff.mpr fun h ↦ absurd rfl h],
              show pts₁ (m - 1) = pts (m - 1) by
                dsimp only [pts₁]; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega,
              show pts₁ (m - 1 + 1) = q by
                dsimp only [pts₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h,
              hval_sum]
          exact ⟨by linarith [hm1_step.1, le_max_left T 1], hdom_sum, hz_ε.le⟩
        · have hi_step := hch.2.2 i hi
          rw [show times₁ i = times i by
                dsimp only [times₁]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
                  ite_eq_right_iff.mpr fun h ↦ absurd h him],
              show pts₁ i = pts i by
                dsimp only [pts₁]; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega,
              show pts₁ (i + 1) = pts (i + 1) by
                dsimp only [pts₁]; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega]
          exact ⟨by linarith [hi_step.1, le_max_left T 1], hi_step.2.1,
            hi_step.2.2.trans (min_le_left _ _)⟩
  · let pts₂ : ℕ → E := fun i ↦ if i = 0 then p else if i = 1 then q else pts (i - 1)
    let times₂ : ℕ → ℝ := fun i ↦ if i = 0 then t else if i = 1 then times 0 - t else times (i - 1)
    refine ⟨m + 1, pts₂, times₂, ⟨by omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      by simp [pts₂], ?_, 1, by omega, by simp [pts₂, q]⟩
    · dsimp only [pts₂]; split_ifs <;> [exact hp.1; exact hq_mem; exact hch.2.1 (i - 1) (by omega)]
    · by_cases hi0 : i = 0
      · subst hi0
        rw [show times₂ 0 = t by simp [times₂], show pts₂ 0 = p by simp [pts₂],
          show pts₂ (0 + 1) = q by simp [pts₂]]
        refine ⟨min_le_right 1 t, fun s hs ↦
          (mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg hs.1, ?_⟩
        change dist q q ≤ ε q
        simpa [dist_self] using (hε_pos q hq_mem).le
      · by_cases hi1 : i = 1
        · subst hi1
          have h0_step := hch.2.2 0 h0_lt_m
          have hdist0 := h0_step.2.2
          rw [hpts0] at hdist0
          rw [show times₂ 1 = times 0 - t by simp [times₂], show pts₂ 1 = q by simp [pts₂],
            show pts₂ (1 + 1) = pts 1 by simp [pts₂], hstep0_val]
          exact ⟨by linarith [h0_step.1, le_max_right T 1, min_le_left (1 : ℝ) t],
            hstep0_dom, hdist0.trans (min_le_left _ _)⟩
        · have hi_step := hch.2.2 (i - 1) (by omega)
          rw [show times₂ i = times (i - 1) by
                dsimp only [times₂]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hi1],
              show pts₂ i = pts (i - 1) by
                dsimp only [pts₂]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hi1],
              show pts₂ (i + 1) = pts (i - 1 + 1) by
                dsimp only [pts₂]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
                  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
                  (by omega : i + 1 - 1 = i - 1 + 1)]]
          exact ⟨by linarith [hi_step.1, le_max_right T 1, min_le_left (1 : ℝ) t],
            hi_step.2.1, hi_step.2.2.trans (min_le_left _ _)⟩
    · dsimp only [pts₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.add_sub_cancel, hptsm]

/-- Forward flow invariance of `ODE.chainRecurrentSetOn U X` under `ODE.localFlow` without global
completeness: for $p \in \mathcal{R}_X$ and $t \ge 0$,
`localFlow U X t p ∈ chainRecurrentSetOn U X`. -/
theorem localFlow_mem_chainRecurrentSetOn_of_nonneg [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) {t : ℝ} (ht : 0 ≤ t) :
    localFlow U X t p ∈ chainRecurrentSetOn U X := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [localFlow_zero] using hp
  · have hq_mem : localFlow U X t p ∈ U :=
      localFlow_mem ((mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg ht_pos.le)
    refine ⟨hq_mem, fun T hT ε hε_cont hε_pos ↦ ?_⟩
    exact (exists_localGaugeChain_localFlow_of_pos hU hX hp ht_pos hT hε_cont hε_pos).1

/-- Every chain-recurrent point $p \in \mathcal{R}_X$ is chain equivalent to every forward-orbit
point `localFlow U X t p` ($t \ge 0$) without global completeness. -/
theorem chainTransitiveRelOn_localFlow_self_of_nonneg [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) {t : ℝ} (ht : 0 ≤ t) :
    ChainTransitiveRelOn U X p (localFlow U X t p) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [localFlow_zero]
    exact (mem_chainRecurrentSetOn_iff.mp hp).chainTransitiveRelOn_self
  · have hqR : localFlow U X t p ∈ chainRecurrentSetOn U X :=
      localFlow_mem_chainRecurrentSetOn_of_nonneg hU hX hp ht_pos.le
    refine chainTransitiveRelOn_iff.mpr ⟨hp, hqR, min 1 t, lt_min zero_lt_one ht_pos,
      fun ε hε_cont hε_pos ↦ ?_⟩
    exact (exists_localGaugeChain_localFlow_of_pos hU hX hp ht_pos one_pos hε_cont hε_pos).2

/-- Component-separation equivalence on an open set $U$: every level-set intersection
$\tau^{-1}(\{r\}) \cap \mathcal{R}_X$ ($r \in \tau(\mathcal{R}_X)$) is a single chain-transitive
component if and only if $\tau(p) = \tau(q) \iff \mathrm{ChainTransitiveRelOn}\ U\ X\ p\ q$ for all
$p, q \in \mathcal{R}_X$. -/
theorem forall_levelSet_eq_chainTransitiveComponentOn_iff {U : Set E}
    {X : E → E} {τ : E → ℝ} :
    (∀ r ∈ τ '' chainRecurrentSetOn U X, ∃ p ∈ chainRecurrentSetOn U X,
      τ ⁻¹' {r} ∩ chainRecurrentSetOn U X = chainTransitiveComponentOn U X p) ↔
      (∀ p ∈ chainRecurrentSetOn U X, ∀ q ∈ chainRecurrentSetOn U X,
        τ p = τ q ↔ ChainTransitiveRelOn U X p q) := by
  constructor
  · intro hlvl p hp q hq
    obtain ⟨p₀, -, hS⟩ := hlvl (τ p) ⟨p, hp, rfl⟩
    have hp_mem : p ∈ τ ⁻¹' {τ p} ∩ chainRecurrentSetOn U X := ⟨rfl, hp⟩
    rw [hS, mem_chainTransitiveComponentOn_iff] at hp_mem
    constructor
    · intro hτpq
      have hq_mem : q ∈ τ ⁻¹' {τ p} ∩ chainRecurrentSetOn U X := ⟨hτpq.symm, hq⟩
      rw [hS, mem_chainTransitiveComponentOn_iff] at hq_mem
      exact hp_mem.symm.trans hq_mem
    · intro hpq
      have hq_mem : q ∈ chainTransitiveComponentOn U X p₀ := hp_mem.trans hpq
      rw [← hS] at hq_mem
      exact hq_mem.1.symm
  · rintro hsep r ⟨p, hp, rfl⟩
    refine ⟨p, hp, ?_⟩
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_chainTransitiveComponentOn_iff]
    constructor
    · rintro ⟨hqp, hq⟩
      exact (hsep p hp q hq).mp hqp.symm
    · intro hpq
      exact ⟨((hsep p hp q hpq.2.1).mpr hpq).symm, hpq.2.1⟩

end LocalGaugeChains

end ODE

namespace Dynamics

section OrbitalDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Leibniz product rule for `Dynamics.orbitalDeriv` at a point of differentiability. -/
theorem orbitalDeriv_mul (f : E → E) {v₁ v₂ : E → ℝ} {x : E}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    orbitalDeriv f (fun y ↦ v₁ y * v₂ y) x =
      v₁ x * orbitalDeriv f v₂ x + v₂ x * orbitalDeriv f v₁ x := by
  change fderiv ℝ (v₁ * v₂) x (f x) = _
  rw [(hv₁.hasFDerivAt.mul hv₂.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, orbitalDeriv_def]

/-- Finite-sum linearity for `Dynamics.orbitalDeriv` at a point of differentiability. -/
theorem orbitalDeriv_sum {ι : Type*} (s : Finset ι) (f : E → E) {v : ι → E → ℝ} {x : E}
    (hv : ∀ i ∈ s, DifferentiableAt ℝ (v i) x) :
    orbitalDeriv f (fun y ↦ ∑ i ∈ s, v i y) x =
      ∑ i ∈ s, orbitalDeriv f (v i) x := by
  simp only [orbitalDeriv_def, fderiv_fun_sum hv, sum_apply]

/-- Pointwise scalar rescaling of the vector field in `Dynamics.orbitalDeriv`:
`orbitalDeriv (fun y ↦ μ y • f y) v x = μ x * orbitalDeriv f v x`. -/
theorem orbitalDeriv_smul (μ : E → ℝ) (f : E → E) (v : E → ℝ) (x : E) :
    orbitalDeriv (fun y ↦ μ y • f y) v x = μ x * orbitalDeriv f v x := by
  simp only [orbitalDeriv_def, map_smul, smul_eq_mul]

/-- Local germ congruence for `Dynamics.orbitalDeriv`: if $f_1(x) = f_2(x)$ and
$v_1 =^{\mathrm{ev}}_{\mathcal{N}(x)} v_2$, then `orbitalDeriv f₁ v₁ x = orbitalDeriv f₂ v₂ x`. -/
theorem orbitalDeriv_congr_nhds {f₁ f₂ : E → E} {v₁ v₂ : E → ℝ} {x : E}
    (hf : f₁ x = f₂ x) (hv : v₁ =ᶠ[𝓝 x] v₂) :
    orbitalDeriv f₁ v₁ x = orbitalDeriv f₂ v₂ x := by
  simp only [orbitalDeriv_def, hf, hv.fderiv_eq]

/-- Open-set congruence for `Dynamics.orbitalDeriv`: if $f_1, f_2$ and $v_1, v_2$ agree on an
open set $U \ni x$, then `orbitalDeriv f₁ v₁ x = orbitalDeriv f₂ v₂ x`. -/
theorem orbitalDeriv_congr_on {U : Set E} (hU : IsOpen U) {f₁ f₂ : E → E} {v₁ v₂ : E → ℝ}
    (hf : EqOn f₁ f₂ U) (hv : EqOn v₁ v₂ U) {x : E} (hx : x ∈ U) :
    orbitalDeriv f₁ v₁ x = orbitalDeriv f₂ v₂ x :=
  orbitalDeriv_congr_nhds (hf hx) (hv.eventuallyEq_of_mem (hU.mem_nhds hx))

/-- Continuity of `Dynamics.orbitalDeriv f v` on an open set $U$ when $f$ is continuous on $U$ and
$v$ is $C^1$ on $U$. -/
theorem continuousOn_orbitalDeriv {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (orbitalDeriv f v) U :=
  (hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hf

end OrbitalDeriv

end Dynamics

namespace ODE

/-! ### Part 2: Orbital derivatives, $C^l$-Lyapunov, and complete $C^l$-Lyapunov functions -/

section TrajectoryDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trajectory differentiation law: if $f$ is differentiable on open $U \subseteq E$, $X$ is $C^1$
on $U$, and $(t, p) \in \mathrm{localFlowDomain}\ U\ X$, then
$s \mapsto f(\mathrm{localFlow}\ U\ X\ s\ p)$ has derivative
`Dynamics.orbitalDeriv X f (localFlow U X t p)` at $t$. -/
theorem hasDerivAt_comp_localFlow {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) {f : E → ℝ} (hf : DifferentiableOn ℝ f U)
    {t : ℝ} {p : E} (ht : (t, p) ∈ localFlowDomain U X) :
    HasDerivAt (fun s ↦ f (localFlow U X s p))
      (Dynamics.orbitalDeriv X f (localFlow U X t p)) t := by
  have hmem : localFlow U X t p ∈ U := localFlow_mem ht
  have hf_at : DifferentiableAt ℝ f (localFlow U X t p) := hf.differentiableAt (hU.mem_nhds hmem)
  rw [Dynamics.orbitalDeriv_def]
  exact hf_at.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_localFlow hU hX ht)

end TrajectoryDerivative

section CompleteLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A $C^l$-Lyapunov function for $X : E \to E$ on $U \subseteq E$: $\tau$ is $C^l$ on $U$,
`Dynamics.orbitalDeriv X τ p ≤ 0` for every $p \in U$, and
$\nabla \tau(p) \neq 0 \implies \dot{\tau}_X(p) < 0$ for every $p \in U$. -/
def IsLyapunovOn (l : ℕ∞) (U : Set E) (X : E → E) (τ : E → ℝ) : Prop :=
  ContDiffOn ℝ l τ U ∧
    (∀ p ∈ U, Dynamics.orbitalDeriv X τ p ≤ 0) ∧
    (∀ p ∈ U, gradient τ p ≠ 0 → Dynamics.orbitalDeriv X τ p < 0)

/-- Definitional expansion of `ODE.IsLyapunovOn`. -/
lemma isLyapunovOn_def (l : ℕ∞) (U : Set E) (X : E → E) (τ : E → ℝ) :
    IsLyapunovOn l U X τ ↔
      ContDiffOn ℝ l τ U ∧
        (∀ p ∈ U, Dynamics.orbitalDeriv X τ p ≤ 0) ∧
        (∀ p ∈ U, gradient τ p ≠ 0 → Dynamics.orbitalDeriv X τ p < 0) := Iff.rfl

/-- Characterization of `ODE.IsLyapunovOn`. -/
@[simp, grind =]
lemma isLyapunovOn_iff {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ} :
    IsLyapunovOn l U X τ ↔
      ContDiffOn ℝ l τ U ∧
        (∀ p ∈ U, Dynamics.orbitalDeriv X τ p ≤ 0) ∧
        (∀ p ∈ U, gradient τ p ≠ 0 → Dynamics.orbitalDeriv X τ p < 0) := Iff.rfl

/-- Regularity projection for `ODE.IsLyapunovOn`. -/
lemma IsLyapunovOn.contDiffOn {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) : ContDiffOn ℝ l τ U := hτ.1

/-- Nonpositive orbital derivative projection for `ODE.IsLyapunovOn`. -/
lemma IsLyapunovOn.orbitalDeriv_nonpos {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) {p : E} (hp : p ∈ U) :
    Dynamics.orbitalDeriv X τ p ≤ 0 := hτ.2.1 p hp

/-- Strict negativity of the orbital derivative where the gradient is nonzero under
`ODE.IsLyapunovOn`. -/
lemma IsLyapunovOn.orbitalDeriv_neg_of_gradient_ne_zero {l : ℕ∞} {U : Set E} {X : E → E}
    {τ : E → ℝ} (hτ : IsLyapunovOn l U X τ) {p : E} (hp : p ∈ U) (hg : gradient τ p ≠ 0) :
    Dynamics.orbitalDeriv X τ p < 0 := hτ.2.2 p hp hg

/-- Lowering the regularity index $l' \le l$ preserves `ODE.IsLyapunovOn`. -/
theorem IsLyapunovOn.of_le {l' l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) (hle : l' ≤ l) :
    IsLyapunovOn l' U X τ :=
  ⟨hτ.1.of_le (by exact_mod_cast hle), hτ.2⟩

/-- Pointwise zero-locus equivalence for a $C^l$-Lyapunov function: at any $p \in U$,
`Dynamics.orbitalDeriv X τ p = 0 ↔ gradient τ p = 0`. -/
theorem IsLyapunovOn.orbitalDeriv_eq_zero_iff {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) {p : E} (hp : p ∈ U) :
    Dynamics.orbitalDeriv X τ p = 0 ↔ gradient τ p = 0 := by
  constructor
  · intro horb
    by_contra hg
    exact (hτ.orbitalDeriv_neg_of_gradient_ne_zero hp hg).ne horb
  · intro hg
    rw [Dynamics.orbitalDeriv_eq_inner_gradient, hg, inner_zero_left]

/-- Zero-set equality `{p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = {p ∈ U | gradient τ p = 0}`
for any $C^l$-Lyapunov function. -/
theorem IsLyapunovOn.zero_set_orbitalDeriv_eq {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) :
    {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = {p ∈ U | gradient τ p = 0} := by
  ext p
  exact and_congr_right fun hp ↦ hτ.orbitalDeriv_eq_zero_iff hp

/-- Critical-locus characterization of `ODE.IsLyapunovOn`: $\tau$ is a $C^l$-Lyapunov function on
$U$ if and only if $\tau$ is $C^l$ on $U$, `Dynamics.orbitalDeriv X τ p ≤ 0` on $U$, and
`{p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = {p ∈ U | gradient τ p = 0}`. -/
theorem isLyapunovOn_iff_zero_set_eq {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ} :
    IsLyapunovOn l U X τ ↔
      ContDiffOn ℝ l τ U ∧
        (∀ p ∈ U, Dynamics.orbitalDeriv X τ p ≤ 0) ∧
        {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = {p ∈ U | gradient τ p = 0} := by
  refine and_congr_right fun _ ↦ and_congr_right fun hnonpos ↦ ?_
  constructor
  · intro hneg
    ext p
    refine and_congr_right fun hp ↦ ⟨fun horb ↦ ?_, fun hg ↦ ?_⟩
    · by_contra hg
      exact (hneg p hp hg).ne horb
    · rw [Dynamics.orbitalDeriv_eq_inner_gradient, hg, inner_zero_left]
  · intro hzero p hp hg
    refine lt_of_le_of_ne (hnonpos p hp) fun horb ↦ hg ?_
    have hmem : p ∈ {q ∈ U | Dynamics.orbitalDeriv X τ q = 0} := ⟨hp, horb⟩
    rw [hzero] at hmem
    exact hmem.2

/-- Strict decrease of a $C^l$-Lyapunov function ($1 \le l$) along any trajectory segment `[a, b]`
in `localFlowDomain U X` on whose open interior `(a, b)` the orbital derivative is strictly
negative. -/
theorem IsLyapunovOn.strictAntiOn_comp_localFlow {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {τ : E → ℝ} (hτ : IsLyapunovOn l U X τ) {p : E} {a b : ℝ} (hab : a < b)
    (hdom : ∀ t ∈ Icc a b, (t, p) ∈ localFlowDomain U X)
    (hneg : ∀ t ∈ Ioo a b, Dynamics.orbitalDeriv X τ (localFlow U X t p) < 0) :
    τ (localFlow U X b p) < τ (localFlow U X a p) := by
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (hτ.contDiffOn.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have hcont : ContinuousOn (fun s ↦ τ (localFlow U X s p)) (Icc a b) := fun t ht ↦
    (hasDerivAt_comp_localFlow hU hX hτ_diff (hdom t ht)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun s ↦ τ (localFlow U X s p)) (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun t ht ↦ by
      rw [interior_Icc] at ht
      have hd := hasDerivAt_comp_localFlow hU hX hτ_diff (hdom t (Ioo_subset_Icc_self ht))
      rw [hd.deriv]
      exact hneg t ht
  exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- Scaling a $C^l$-Lyapunov function by a positive constant $C > 0$ yields a $C^l$-Lyapunov
function. -/
theorem IsLyapunovOn.const_mul {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) {C : ℝ} (hC : 0 < C) :
    IsLyapunovOn l U X (fun x ↦ C * τ x) := by
  refine ⟨contDiffOn_const.mul hτ.contDiffOn, fun p hp ↦ ?_, fun p hp hg ↦ ?_⟩
  · rw [Dynamics.orbitalDeriv_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hC.le (hτ.orbitalDeriv_nonpos hp)
  · rw [Dynamics.orbitalDeriv_const_mul]
    have hgτ : gradient τ p ≠ 0 := by
      intro h0
      apply hg
      have hsmul : (fun x ↦ C * τ x) = C • τ := rfl
      rw [hsmul, TauCeti.gradient_const_smul, h0, smul_zero]
    exact mul_neg_of_pos_of_neg hC (hτ.orbitalDeriv_neg_of_gradient_ne_zero hp hgτ)

/-- Congruence of `ODE.IsLyapunovOn` under `Set.EqOn` of vector fields on $U$. -/
theorem IsLyapunovOn.congr_field {l : ℕ∞} {U : Set E} {X Y : E → E} {τ : E → ℝ}
    (hτ : IsLyapunovOn l U X τ) (hXY : EqOn X Y U) :
    IsLyapunovOn l U Y τ := by
  refine ⟨hτ.contDiffOn, fun p hp ↦ ?_, fun p hp hg ↦ ?_⟩
  · rw [← Dynamics.orbitalDeriv_congr_nhds (hXY hp) Filter.EventuallyEq.rfl]
    exact hτ.orbitalDeriv_nonpos hp
  · rw [← Dynamics.orbitalDeriv_congr_nhds (hXY hp) Filter.EventuallyEq.rfl]
    exact hτ.orbitalDeriv_neg_of_gradient_ne_zero hp hg

/-- A complete $C^l$-Lyapunov function for $X : E \to E$ on $U \subseteq E$:
(1) $\tau$ is a $C^l$-Lyapunov function on $U$,
(2) $\tau$ strictly decreases along every positive-time forward trajectory starting in
    $U \setminus \mathcal{R}_X$,
(3) the critical-value image $\tau(\mathcal{R}_X) \subseteq \mathbb{R}$ is nowhere dense, and
(4) for every $r \in \tau(\mathcal{R}_X)$, the level-set intersection
    $\tau^{-1}(\{r\}) \cap \mathcal{R}_X$ is a single chain-transitive component of $X$ on $U$. -/
def IsCompleteLyapunovOn (l : ℕ∞) (U : Set E) (X : E → E) (τ : E → ℝ) : Prop :=
  IsLyapunovOn l U X τ ∧
    (∀ p ∈ U \ chainRecurrentSetOn U X, ∀ t > 0,
      (t, p) ∈ localFlowDomain U X → τ (localFlow U X t p) < τ p) ∧
    IsNowhereDense (τ '' chainRecurrentSetOn U X) ∧
    ∀ r ∈ τ '' chainRecurrentSetOn U X, ∃ p ∈ chainRecurrentSetOn U X,
      τ ⁻¹' {r} ∩ chainRecurrentSetOn U X = chainTransitiveComponentOn U X p

/-- Definitional expansion of `ODE.IsCompleteLyapunovOn`. -/
lemma isCompleteLyapunovOn_def (l : ℕ∞) (U : Set E) (X : E → E) (τ : E → ℝ) :
    IsCompleteLyapunovOn l U X τ ↔
      IsLyapunovOn l U X τ ∧
        (∀ p ∈ U \ chainRecurrentSetOn U X, ∀ t > 0,
          (t, p) ∈ localFlowDomain U X → τ (localFlow U X t p) < τ p) ∧
        IsNowhereDense (τ '' chainRecurrentSetOn U X) ∧
        ∀ r ∈ τ '' chainRecurrentSetOn U X, ∃ p ∈ chainRecurrentSetOn U X,
          τ ⁻¹' {r} ∩ chainRecurrentSetOn U X = chainTransitiveComponentOn U X p := Iff.rfl

/-- Characterization of `ODE.IsCompleteLyapunovOn`. -/
@[simp, grind =]
lemma isCompleteLyapunovOn_iff {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ} :
    IsCompleteLyapunovOn l U X τ ↔
      IsLyapunovOn l U X τ ∧
        (∀ p ∈ U \ chainRecurrentSetOn U X, ∀ t > 0,
          (t, p) ∈ localFlowDomain U X → τ (localFlow U X t p) < τ p) ∧
        IsNowhereDense (τ '' chainRecurrentSetOn U X) ∧
        ∀ r ∈ τ '' chainRecurrentSetOn U X, ∃ p ∈ chainRecurrentSetOn U X,
          τ ⁻¹' {r} ∩ chainRecurrentSetOn U X = chainTransitiveComponentOn U X p := Iff.rfl

/-- Underlying `ODE.IsLyapunovOn` projection for `ODE.IsCompleteLyapunovOn`. -/
lemma IsCompleteLyapunovOn.isLyapunovOn {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) : IsLyapunovOn l U X τ := hτ.1

/-- Regularity projection for `ODE.IsCompleteLyapunovOn`. -/
lemma IsCompleteLyapunovOn.contDiffOn {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) : ContDiffOn ℝ l τ U := hτ.1.contDiffOn

/-- Strict trajectory decrease projection off `ODE.chainRecurrentSetOn` for
`ODE.IsCompleteLyapunovOn`. -/
lemma IsCompleteLyapunovOn.strict_decrease {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) {p : E} (hp : p ∈ U \ chainRecurrentSetOn U X)
    {t : ℝ} (ht : 0 < t) (hdom : (t, p) ∈ localFlowDomain U X) :
    τ (localFlow U X t p) < τ p := hτ.2.1 p hp t ht hdom

/-- Nowhere-density of $\tau(\mathcal{R}_X)$ under `ODE.IsCompleteLyapunovOn`. -/
lemma IsCompleteLyapunovOn.isNowhereDense_image {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) :
    IsNowhereDense (τ '' chainRecurrentSetOn U X) := hτ.2.2.1

/-- Level-set chain-transitive component projection for `ODE.IsCompleteLyapunovOn`. -/
lemma IsCompleteLyapunovOn.levelSet_inter_chainRecurrentSetOn {l : ℕ∞} {U : Set E} {X : E → E}
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {r : ℝ} (hr : r ∈ τ '' chainRecurrentSetOn U X) :
    ∃ p ∈ chainRecurrentSetOn U X,
      τ ⁻¹' {r} ∩ chainRecurrentSetOn U X = chainTransitiveComponentOn U X p :=
  hτ.2.2.2 r hr

/-- Lowering the regularity index $l' \le l$ preserves `ODE.IsCompleteLyapunovOn`. -/
theorem IsCompleteLyapunovOn.of_le {l' l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) (hle : l' ≤ l) :
    IsCompleteLyapunovOn l' U X τ :=
  ⟨hτ.isLyapunovOn.of_le hle, hτ.2⟩

/-- Under `ODE.IsCompleteLyapunovOn l U X τ` on an open set $U$, two chain-recurrent points
$p, q \in \mathcal{R}_X$ satisfy $\tau(p) = \tau(q)$ if and only if
`ChainTransitiveRelOn U X p q`. -/
theorem IsCompleteLyapunovOn.eq_iff_chainTransitiveRelOn {l : ℕ∞} {U : Set E}
    {X : E → E} {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p q : E} (hp : p ∈ chainRecurrentSetOn U X) (hq : q ∈ chainRecurrentSetOn U X) :
    τ p = τ q ↔ ChainTransitiveRelOn U X p q :=
  (forall_levelSet_eq_chainTransitiveComponentOn_iff).mp hτ.2.2.2 p hp q hq

/-- Orbital constancy on $\mathcal{R}_X$ when $X$ is complete on open $U$: for every
$p \in \mathcal{R}_X$ and $t \in \mathbb{R}$, `τ (localFlow U X t p) = τ p`. -/
theorem IsCompleteLyapunovOn.apply_localFlow_eq {l : ℕ∞} {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) (t : ℝ) :
    τ (localFlow U X t p) = τ p :=
  ((hτ.eq_iff_chainTransitiveRelOn hp
    ((localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX hc t hp.1).mpr hp)).mpr
    (chainTransitiveRelOn_localFlow_self_of_isCompleteOn hU hX hc hp t)).symm

/-- Forward orbital constancy on $\mathcal{R}_X$ without global completeness: for every
$p \in \mathcal{R}_X$ and $t \ge 0$, `τ (localFlow U X t p) = τ p`. -/
theorem IsCompleteLyapunovOn.apply_localFlow_eq_of_nonneg {l : ℕ∞} {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) {t : ℝ} (ht : 0 ≤ t) :
    τ (localFlow U X t p) = τ p :=
  ((hτ.eq_iff_chainTransitiveRelOn hp (localFlow_mem_chainRecurrentSetOn_of_nonneg hU hX hp ht)).mpr
    (chainTransitiveRelOn_localFlow_self_of_nonneg hU hX hp ht)).symm

/-- Vanishing of the orbital derivative on $\mathcal{R}_X$ for a complete $C^l$-Lyapunov function
($1 \le l$) of a $C^1$ vector field on open $U$ (without assuming global completeness). -/
theorem IsCompleteLyapunovOn.orbitalDeriv_eq_zero_of_mem_chainRecurrentSetOn {l : ℕ∞}
    (hl : 1 ≤ l) {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) :
    Dynamics.orbitalDeriv X τ p = 0 := by
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (hτ.contDiffOn.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have h0_dom : (0, p) ∈ localFlowDomain U X :=
    (mem_chainRecurrentSetOn_iff.mp hp).mem_localFlowDomain_nonneg le_rfl
  have hd0 := hasDerivAt_comp_localFlow hU hX hτ_diff h0_dom
  rw [localFlow_zero] at hd0
  have hconst_within : HasDerivWithinAt (fun s ↦ τ (localFlow U X s p)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici (0 : ℝ)) (τ p)).congr
      (fun _ hs ↦ hτ.apply_localFlow_eq_of_nonneg hU hX hp hs) (by rw [localFlow_zero])
  rw [← hd0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
    hconst_within.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- Vanishing of the gradient on $\mathcal{R}_X$ for a complete $C^l$-Lyapunov function ($1 \le l$)
of a $C^1$ vector field on open $U$ (without assuming global completeness). -/
theorem IsCompleteLyapunovOn.gradient_eq_zero_of_mem_chainRecurrentSetOn {l : ℕ∞}
    (hl : 1 ≤ l) {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) :
    gradient τ p = 0 :=
  (hτ.isLyapunovOn.orbitalDeriv_eq_zero_iff hp.1).mp
    (hτ.orbitalDeriv_eq_zero_of_mem_chainRecurrentSetOn hl hU hX hp)

/-- Two-sided strict decrease along orbits in $U \setminus \mathcal{R}_X$ when $X$ is complete on
open $U$: for every $p \in U \setminus \mathcal{R}_X$ and $t_1 < t_2$,
`τ (localFlow U X t₂ p) < τ (localFlow U X t₁ p)`. -/
theorem IsCompleteLyapunovOn.apply_localFlow_lt {l : ℕ∞} {U : Set E} (hU : IsOpen U)
    {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {τ : E → ℝ} (hτ : IsCompleteLyapunovOn l U X τ)
    {p : E} (hp : p ∈ U \ chainRecurrentSetOn U X) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    τ (localFlow U X t₂ p) < τ (localFlow U X t₁ p) := by
  let q : E := localFlow U X t₁ p
  have hqU : q ∈ U := hc.localFlow_mem t₁ hp.1
  have hq_notR : q ∉ chainRecurrentSetOn U X := fun hqR ↦
    hp.2 ((localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX hc t₁ hp.1).mp hqR)
  have hlt := hτ.strict_decrease ⟨hqU, hq_notR⟩ (sub_pos.mpr ht)
    ((isCompleteOn_iff.mp hc) q hqU (t₂ - t₁))
  rwa [show localFlow U X (t₂ - t₁) q = localFlow U X t₂ p by
    dsimp only [q]; rw [hc.localFlow_add hU hX t₁ (t₂ - t₁) hp.1, add_sub_cancel]] at hlt

/-- Scaling a complete $C^l$-Lyapunov function by a positive constant $C > 0$ yields a complete
$C^l$-Lyapunov function. -/
theorem IsCompleteLyapunovOn.const_mul {l : ℕ∞} {U : Set E} {X : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) {C : ℝ} (hC : 0 < C) :
    IsCompleteLyapunovOn l U X (fun x ↦ C * τ x) := by
  refine ⟨hτ.isLyapunovOn.const_mul hC, fun p hp t ht hdom ↦
      mul_lt_mul_of_pos_left (hτ.strict_decrease hp ht hdom) hC, ?_, ?_⟩
  · have himg : (fun x ↦ C * τ x) '' chainRecurrentSetOn U X =
        Homeomorph.mulLeft₀ C hC.ne' '' (τ '' chainRecurrentSetOn U X) := by
      ext y
      simp only [mem_image, Homeomorph.coe_mulLeft₀, exists_exists_and_eq_and]
    rw [himg]
    exact (Homeomorph.mulLeft₀ C hC.ne').isInducing.isNowhereDense_image hτ.isNowhereDense_image
  · rintro r ⟨p₀, hp₀, rfl⟩
    obtain ⟨p, hp, hS⟩ := hτ.levelSet_inter_chainRecurrentSetOn ⟨p₀, hp₀, rfl⟩
    refine ⟨p, hp, ?_⟩
    rw [show (fun x ↦ C * τ x) ⁻¹' {C * τ p₀} = τ ⁻¹' {τ p₀} by
      ext x; simp [mul_right_inj' hC.ne'], hS]

/-- Congruence of `ODE.IsCompleteLyapunovOn` under `Set.EqOn` of vector fields on $U$. -/
theorem IsCompleteLyapunovOn.congr_field {l : ℕ∞} {U : Set E} {X Y : E → E} {τ : E → ℝ}
    (hτ : IsCompleteLyapunovOn l U X τ) (hXY : EqOn X Y U) :
    IsCompleteLyapunovOn l U Y τ := by
  have hR : chainRecurrentSetOn U X = chainRecurrentSetOn U Y := chainRecurrentSetOn_congr hXY
  refine ⟨hτ.isLyapunovOn.congr_field hXY, fun p hp t ht hdom ↦ ?_,
    hR ▸ hτ.isNowhereDense_image, fun r hr ↦ ?_⟩
  · rw [← hR] at hp
    rw [← localFlowDomain_congr hXY] at hdom
    rw [← localFlow_congr hXY]
    exact hτ.strict_decrease hp ht hdom
  · rw [← hR] at hr
    obtain ⟨p, hp, hS⟩ := hτ.levelSet_inter_chainRecurrentSetOn hr
    refine ⟨p, hR ▸ hp, ?_⟩
    rw [← hR, hS]
    exact chainTransitiveComponentOn_congr hXY p

/-- Constructor for `ODE.IsCompleteLyapunovOn` and exact critical-set identities on a complete
$C^1$ vector field: if $\tau$ is $C^l$ ($1 \le l$) on open $U$, has vanishing gradient on
$\mathcal{R}_X$, strictly negative orbital derivative on $U \setminus \mathcal{R}_X$, nowhere-dense
critical value image $\tau(\mathcal{R}_X)$, and characterizes chain equivalence on $\mathcal{R}_X$,
then $\tau$ is a complete $C^l$-Lyapunov function whose gradient and orbital-derivative zero sets
in $U$ both equal $\mathcal{R}_X$. -/
theorem isCompleteLyapunovOn_of_orbitalDeriv_neg {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    (hc : IsCompleteOn U X) {τ : E → ℝ} (hcd : ContDiffOn ℝ l τ U)
    (hgradR : ∀ p ∈ chainRecurrentSetOn U X, gradient τ p = 0)
    (hneg : ∀ p ∈ U \ chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    (hnd : IsNowhereDense (τ '' chainRecurrentSetOn U X))
    (hsep : ∀ p ∈ chainRecurrentSetOn U X, ∀ q ∈ chainRecurrentSetOn U X,
      τ p = τ q ↔ ChainTransitiveRelOn U X p q) :
    IsCompleteLyapunovOn l U X τ ∧
      {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U X ∧
      {p ∈ U | Dynamics.orbitalDeriv X τ p = 0} = chainRecurrentSetOn U X := by
  have hlyap : IsLyapunovOn l U X τ := by
    refine ⟨hcd, fun p hp ↦ ?_, fun p hp hg ↦ ?_⟩
    · by_cases hpR : p ∈ chainRecurrentSetOn U X
      · rw [Dynamics.orbitalDeriv_eq_inner_gradient, hgradR p hpR, inner_zero_left]
      · exact (hneg p ⟨hp, hpR⟩).le
    · have hp_notR : p ∉ chainRecurrentSetOn U X := fun hpR ↦ hg (hgradR p hpR)
      exact hneg p ⟨hp, hp_notR⟩
  have hdec : ∀ p ∈ U \ chainRecurrentSetOn U X, ∀ t > 0,
      (t, p) ∈ localFlowDomain U X → τ (localFlow U X t p) < τ p := by
    intro p hp t ht _
    have hlt := hlyap.strictAntiOn_comp_localFlow hl hU hX ht
      (fun s _ ↦ (isCompleteOn_iff.mp hc) p hp.1 s) fun s _ ↦ by
        have hsU : localFlow U X s p ∈ U := hc.localFlow_mem s hp.1
        have hs_notR : localFlow U X s p ∉ chainRecurrentSetOn U X := fun hsR ↦
          hp.2 ((localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX hc s hp.1).mp hsR)
        exact hneg _ ⟨hsU, hs_notR⟩
    rwa [localFlow_zero] at hlt
  have hcomp : IsCompleteLyapunovOn l U X τ :=
    ⟨hlyap, hdec, hnd, (forall_levelSet_eq_chainTransitiveComponentOn_iff).mpr hsep⟩
  have hgrad_set : {p ∈ U | gradient τ p = 0} = chainRecurrentSetOn U X := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpU, hg0⟩
      by_contra hp_notR
      have horb0 : Dynamics.orbitalDeriv X τ p = 0 := by
        rw [Dynamics.orbitalDeriv_eq_inner_gradient, hg0, inner_zero_left]
      exact (hneg p ⟨hpU, hp_notR⟩).ne horb0
    · exact fun hpR ↦ ⟨hpR.1, hgradR p hpR⟩
  exact ⟨hcomp, hgrad_set, hlyap.zero_set_orbitalDeriv_eq.trans hgrad_set⟩

/-- Transfer of completeness on $\mathcal{R}_X$: if $\tau_0$ is a complete $C^{l_0}$-Lyapunov
function for a complete $C^1$ vector field $X$ on open $U$, and $\tau$ is $C^l$ ($1 \le l$) on $U$,
agrees with $\tau_0$ on $\mathcal{R}_X$, has vanishing gradient on $\mathcal{R}_X$, and satisfies
`Dynamics.orbitalDeriv X τ p < 0` on $U \setminus \mathcal{R}_X$, then $\tau$ is a complete
$C^l$-Lyapunov function for $X$ on $U$. -/
theorem isCompleteLyapunovOn_of_eqOn_chainRecurrentSetOn {l₀ l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U)
    (hc : IsCompleteOn U X) {τ₀ τ : E → ℝ}
    (hτ₀ : IsCompleteLyapunovOn l₀ U X τ₀)
    (heq : EqOn τ τ₀ (chainRecurrentSetOn U X))
    (hcd : ContDiffOn ℝ l τ U)
    (hgradR : ∀ p ∈ chainRecurrentSetOn U X, gradient τ p = 0)
    (hneg : ∀ p ∈ U \ chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0) :
    IsCompleteLyapunovOn l U X τ := by
  have hnd : IsNowhereDense (τ '' chainRecurrentSetOn U X) := by
    rw [heq.image_eq]
    exact hτ₀.isNowhereDense_image
  have hsep : ∀ p ∈ chainRecurrentSetOn U X, ∀ q ∈ chainRecurrentSetOn U X,
      τ p = τ q ↔ ChainTransitiveRelOn U X p q := by
    intro p hp q hq
    rw [heq hp, heq hq]
    exact hτ₀.eq_iff_chainTransitiveRelOn hp hq
  exact (isCompleteLyapunovOn_of_orbitalDeriv_neg hl hU hX hc hcd hgradR hneg hnd hsep).1

end CompleteLyapunov

end ODE
