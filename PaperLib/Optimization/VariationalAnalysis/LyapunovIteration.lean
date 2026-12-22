/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.UnionUsc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lyapunov Functions and Global Convergence of Union USC Fixed-Point Iterations

This module develops extended-real Lyapunov functions and global subsequential, extrapolated,
full-sequence, component-identification, and $Q$-linear convergence theorems for union upper
semicontinuous set-valued operators:

1. **Lyapunov functions and lower semicontinuity**: `SetValuedMap.IsLyapunovFun`, closed-domain
   lower semicontinuity `SetValuedMap.lowerSemicontinuous_of_isClosed_dom`, and compact-fiber
   strict-descent criteria `SetValuedMap.IsLyapunovFun.of_strict_descent`.
2. **Global subsequential and extrapolated convergence**: `SetValuedMap.IsFixedPtSeq`,
   `SetValuedMap.IsAccelFixedPtSeq`, `SetValuedMap.isAccelFixedPtSeq_cluster_mem_fixedPoints`,
   `SetValuedMap.isFixedPtSeq_cluster_mem_fixedPoints`, and finite-visit avoidance of closed sets
   disjoint from fixed points (`SetValuedMap.finite_mem_of_isClosed_disjoint_fixedPoints`).
3. **Global full-sequence and $Q$-linear convergence under calmness**:
   `SetValuedMap.tendsto_of_isFixedPtSeq_of_eq_singleton_of_isCalmAtWithin` and
   `SetValuedMap.tendsto_of_isFixedPtSeq_of_isCalmAtWithin`.
4. **Non-vacuity and sharpness witnesses**: quadratic contraction Lyapunov witness, failure without
   a Lyapunov function, failure of full convergence without single-valuedness (`oscMap`), and
   necessity of lower semicontinuity when the effective domain of $V$ is not closed.

## Main declarations

- `SetValuedMap.IsLyapunovFun`, `SetValuedMap.lowerSemicontinuous_of_isClosed_dom`,
  `SetValuedMap.IsLyapunovFun.of_strict_descent`,
  `SetValuedMap.IsLyapunovFun.of_isUnionUsc_of_strict_descent`.
- `SetValuedMap.IsFixedPtSeq`, `SetValuedMap.IsAccelFixedPtSeq`,
  `SetValuedMap.isAccelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top`,
  `SetValuedMap.isAccelFixedPtSeq_cluster_mem_fixedPoints`,
  `SetValuedMap.isFixedPtSeq_cluster_mem_fixedPoints`,
  `SetValuedMap.finite_mem_of_isClosed_disjoint_fixedPoints`.
- `SetValuedMap.tendsto_of_isFixedPtSeq_of_eq_singleton_of_isCalmAtWithin`,
  `SetValuedMap.tendsto_of_isFixedPtSeq_of_isCalmAtWithin`.
- `SetValuedMap.isLyapunovFun_sq_half_singleton`,
  `SetValuedMap.not_exists_isLyapunovFun_notFixedWitnessMap`,
  `SetValuedMap.oscMap`, `SetValuedMap.oscLyapunov`, `SetValuedMap.not_exists_tendsto_oscIter`,
  `SetValuedMap.not_forall_isFixedPtSeq_cluster_mem_fixedPoints_without_lsc`.

## Source notes

None.

## References

* Jan Harold Alcantara, Ching-pei Lee, *Global convergence and acceleration of projection
  methods for feasibility problems involving union convex sets*, arXiv:2202.10052 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace SetValuedMap

open Filter Set Topology

section LyapunovConvergence

section LyapunovDefs
variable {X : Type*} [TopologicalSpace X] {T : X → Set X} {V : X → EReal}

/-- A function $V : X \to \overline{\mathbb{R}}$ is a Lyapunov function for $T$ if $V \ne \bot$,
$V.\mathrm{toReal}$ is continuous on $\{w \mid V(w) \ne \top\}$, $V$ is bounded below by a real
constant, $V(w^+) \le V(w)$ for $w^+ \in T(w)$, and $\sup_{w^+ \in T(w)} V(w^+) = V(w)$
implies $w \in \mathrm{Fix}(T)$. -/
def IsLyapunovFun (T : X → Set X) (V : X → EReal) : Prop :=
  (∀ w, V w ≠ ⊥) ∧ ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤} ∧
    (∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) ∧ (∀ w, ∀ w' ∈ T w, V w' ≤ V w) ∧
    (∀ w, (⨆ w' ∈ T w, V w') = V w → w ∈ fixedPoints T)

lemma isLyapunovFun_def (T : X → Set X) (V : X → EReal) :
    IsLyapunovFun T V ↔ (∀ w, V w ≠ ⊥) ∧ ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤} ∧
      (∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) ∧ (∀ w, ∀ w' ∈ T w, V w' ≤ V w) ∧
      (∀ w, (⨆ w' ∈ T w, V w') = V w → w ∈ fixedPoints T) := Iff.rfl

@[simp, grind =] lemma isLyapunovFun_iff :
    IsLyapunovFun T V ↔ (∀ w, V w ≠ ⊥) ∧ ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤} ∧
      (∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) ∧ (∀ w, ∀ w' ∈ T w, V w' ≤ V w) ∧
      (∀ w, (⨆ w' ∈ T w, V w') = V w → w ∈ fixedPoints T) := Iff.rfl

/-- Properness from below ($V(w) \ne \bot$) of a Lyapunov function. -/
lemma IsLyapunovFun.ne_bot (h : IsLyapunovFun T V) (w : X) : V w ≠ ⊥ := h.1 w

/-- Continuity of $V.\mathrm{toReal}$ on the effective domain $\{w \mid V(w) \ne \top\}$. -/
lemma IsLyapunovFun.continuousOn (h : IsLyapunovFun T V) :
    ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤} := h.2.1

/-- Uniform real lower bound on a Lyapunov function. -/
lemma IsLyapunovFun.bddBelow (h : IsLyapunovFun T V) : ∃ c : ℝ, ∀ w, (c : EReal) ≤ V w := h.2.2.1

/-- Monotone decrease $V(w^+) \le V(w)$ for $w^+ \in T(w)$. -/
lemma IsLyapunovFun.le_of_mem (h : IsLyapunovFun T V) {w wPlus : X} (hw : wPlus ∈ T w) :
    V wPlus ≤ V w := h.2.2.2.1 w wPlus hw

/-- Fixed-point attainment when $\sup_{w' \in T(w)} V(w') = V(w)$. -/
lemma IsLyapunovFun.mem_fixedPoints_of_iSup_eq (h : IsLyapunovFun T V) {w : X}
    (heq : (⨆ w' ∈ T w, V w') = V w) : w ∈ fixedPoints T := h.2.2.2.2 w heq

/-- Closed effective domain $\{w \mid V(w) \ne \top\}$ plus `ContinuousOn` yields
`LowerSemicontinuous V`. -/
theorem lowerSemicontinuous_of_isClosed_dom (hne_bot : ∀ w, V w ≠ ⊥)
    (hcont : ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤})
    (hdom : IsClosed {w | V w ≠ ⊤}) : LowerSemicontinuous V := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y using EReal.rec with
  | bot => convert isOpen_univ; ext w; simp [bot_lt_iff_ne_bot.mpr (hne_bot w)]
  | top => convert isOpen_empty; ext w; simp
  | coe r =>
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
      (isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hcont))
    have hpre_eq : V ⁻¹' Set.Ioi (r : EReal) = {w | V w ≠ ⊤}ᶜ ∪ U := by
      ext w; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_not]
      by_cases hw_top : V w = ⊤
      · simp [hw_top]
      · have hiff : r < (V w).toReal ↔ w ∈ U := by
          have h1 : (⟨w, hw_top⟩ : {w | V w ≠ ⊤}) ∈ Subtype.val ⁻¹' U ↔ w ∈ U := Iff.rfl
          rw [hU_eq] at h1
          simpa only [Set.mem_preimage, Set.mem_Ioi, Set.domRestrict_apply] using h1
        have hiff' : (r : EReal) < V w ↔ w ∈ U := by
          rw [← EReal.coe_toReal hw_top (hne_bot w), EReal.coe_lt_coe_iff, hiff]
        rw [hiff']; exact ⟨Or.inr, fun h ↦ h.elim (fun hc ↦ (hw_top hc).elim) id⟩
    rw [hpre_eq]; exact hdom.isOpen_compl.union hU_open

/-- Sufficient strict-descent criterion for `SetValuedMap.IsLyapunovFun` when every fiber
$T(w)$ is compact. -/
theorem IsLyapunovFun.of_strict_descent (hne_bot : ∀ w, V w ≠ ⊥)
    (hcont : ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤})
    (hbdd : ∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) (hle : ∀ w, ∀ w' ∈ T w, V w' ≤ V w)
    (hcomp : ∀ w, IsCompact (T w)) (hstrict : ∀ w ∉ fixedPoints T, ∀ w' ∈ T w, V w' < V w) :
    IsLyapunovFun T V := by
  refine ⟨hne_bot, hcont, hbdd, hle, fun w heq ↦ ?_⟩; by_contra hw_not
  rcases (T w).eq_empty_or_nonempty with hemp | hne
  · simp [hemp] at heq; exact hne_bot w heq.symm
  · have hsub : T w ⊆ {x | V x ≠ ⊤} := fun y hy htop ↦
      not_top_lt ((htop ▸ hstrict w hw_not y hy).trans_le le_top)
    obtain ⟨wPlus, hwPlusT, hwPlusMax⟩ := (hcomp w).exists_isMaxOn hne (hcont.mono hsub)
    have hsup_le : (⨆ y ∈ T w, V y) ≤ V wPlus := iSup₂_le fun y hy ↦ by
      rw [← EReal.coe_toReal (hsub hy) (hne_bot y),
        ← EReal.coe_toReal (hsub hwPlusT) (hne_bot wPlus)]
      exact EReal.coe_le_coe_iff.mpr (hwPlusMax hy)
    exact (hsup_le.trans_lt (hstrict w hw_not wPlus hwPlusT)).ne heq

/-- Sufficient strict-descent criterion for `SetValuedMap.IsLyapunovFun` when $T$ is union
upper semicontinuous. -/
theorem IsLyapunovFun.of_isUnionUsc_of_strict_descent (hT : IsUnionUsc T) (hne_bot : ∀ w, V w ≠ ⊥)
    (hcont : ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤})
    (hbdd : ∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) (hle : ∀ w, ∀ w' ∈ T w, V w' ≤ V w)
    (hstrict : ∀ w ∉ fixedPoints T, ∀ w' ∈ T w, V w' < V w) : IsLyapunovFun T V :=
  IsLyapunovFun.of_strict_descent hne_bot hcont hbdd hle hT.isCompact_apply hstrict

end LyapunovDefs

/-- A sequence $w : \mathbb{N} \to X$ is a fixed-point iteration sequence for $T$ if
$w_{k+1} \in T(w_k)$ for all $k$. -/
def IsFixedPtSeq {X : Type*} (T : X → Set X) (w : ℕ → X) : Prop := ∀ k, w (k + 1) ∈ T (w k)

lemma isFixedPtSeq_def {X : Type*} (T : X → Set X) (w : ℕ → X) :
    IsFixedPtSeq T w ↔ ∀ k, w (k + 1) ∈ T (w k) := Iff.rfl

@[simp, grind =] lemma isFixedPtSeq_iff {X : Type*} {T : X → Set X} {w : ℕ → X} :
    IsFixedPtSeq T w ↔ ∀ k, w (k + 1) ∈ T (w k) := Iff.rfl

/-- An accelerated fixed-point iteration sequence $(w_k, z_k, t_k)$ for $T$ with respect to $V$
and descent parameter $\sigma > 0$. -/
def IsAccelFixedPtSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → Set E) (V : E → EReal) (σ : ℝ) (w z : ℕ → E) (t : ℕ → ℝ) : Prop :=
  0 < σ ∧ (∀ k, 0 ≤ t k) ∧ z 0 = w 0 ∧ (∀ k ≥ 1, z k = w k + t k • (w k - w (k - 1))) ∧
    (∀ k ≥ 1,
      V (z k) + (((σ / 2) * (t k) ^ 2 * ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤ V (w k)) ∧
    (∀ k, w (k + 1) ∈ T (z k))

lemma isAccelFixedPtSeq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → Set E) (V : E → EReal) (σ : ℝ) (w z : ℕ → E) (t : ℕ → ℝ) :
    IsAccelFixedPtSeq T V σ w z t ↔
      0 < σ ∧ (∀ k, 0 ≤ t k) ∧ z 0 = w 0 ∧ (∀ k ≥ 1, z k = w k + t k • (w k - w (k - 1))) ∧
        (∀ k ≥ 1,
          V (z k) + (((σ / 2) * (t k) ^ 2 * ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤ V (w k)) ∧
        (∀ k, w (k + 1) ∈ T (z k)) := Iff.rfl

@[simp, grind =] lemma isAccelFixedPtSeq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ} :
    IsAccelFixedPtSeq T V σ w z t ↔
      0 < σ ∧ (∀ k, 0 ≤ t k) ∧ z 0 = w 0 ∧ (∀ k ≥ 1, z k = w k + t k • (w k - w (k - 1))) ∧
        (∀ k ≥ 1,
          V (z k) + (((σ / 2) * (t k) ^ 2 * ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤ V (w k)) ∧
        (∀ k, w (k + 1) ∈ T (z k)) := Iff.rfl

/-- Every plain fixed-point iteration is an accelerated fixed-point iteration with $t_k \equiv 0$.
-/
lemma IsFixedPtSeq.isAccelFixedPtSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Set E} (V : E → EReal) {w : ℕ → E} (hw : IsFixedPtSeq T w) :
    IsAccelFixedPtSeq T V 1 w w (fun _ ↦ 0) :=
  ⟨zero_lt_one, fun _ ↦ le_rfl, rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, hw⟩

private lemma ereal_antitone_tendsto {X : Type*} {V : X → EReal} (hne_bot : ∀ w, V w ≠ ⊥)
    (hbdd : ∃ c : ℝ, ∀ w, (c : EReal) ≤ V w) {u : ℕ → X}
    (hanti : ∀ k, V (u (k + 1)) ≤ V (u k)) (hu0 : V (u 0) ≠ ⊤) :
    (∀ k, V (u k) ≠ ⊤) ∧
      Tendsto (fun k ↦ (V (u k)).toReal) atTop (𝓝 (⨅ k, (V (u k)).toReal)) := by
  have hle0 : ∀ k, V (u k) ≤ V (u 0) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hanti k).trans ih
  have hne_top : ∀ k, V (u k) ≠ ⊤ := fun k htop ↦ hu0 (top_le_iff.mp (htop ▸ hle0 k))
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨hne_top, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦
    EReal.toReal_le_toReal (hanti k) (hne_bot _) (hne_top k)) ⟨c, fun _ ⟨k, hk⟩ ↦ hk ▸ by
      have h1 := hc (u k); rwa [← EReal.coe_toReal (hne_top k) (hne_bot _),
        EReal.coe_le_coe_iff] at h1⟩⟩

private lemma isAccelFixedPtSeq_step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ}
    (hV : IsLyapunovFun T V) (hacc : IsAccelFixedPtSeq T V σ w z t) :
    ∀ k, V (w (k + 1)) ≤ V (w k) := by
  obtain ⟨hσ, _, hz0, _, hV_dec, hstep⟩ := isAccelFixedPtSeq_iff.mp hacc; intro k
  refine (hV.le_of_mem (hstep k)).trans ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [hz0]
  · exact (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans
      (hV_dec k (Nat.one_le_iff_ne_zero.mpr hk))

private lemma ereal_le_of_lowerSemicontinuous_tendsto {X : Type*} [TopologicalSpace X]
    {V : X → EReal} (hV_lsc : LowerSemicontinuous V) (hne_bot : ∀ w, V w ≠ ⊥)
    {u : ℕ → X} {wStar : X} {L : ℝ} (hu : Tendsto u atTop (𝓝 wStar))
    (hV_ne : ∀ᶠ j in atTop, V (u j) ≠ ⊤)
    (hV_lim : Tendsto (fun j ↦ (V (u j)).toReal) atTop (𝓝 L)) : V wStar ≤ (L : EReal) := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨M, hLM, hMV⟩ : ∃ M : ℝ, L < M ∧ (M : EReal) < V wStar := by
    by_cases hw_top : V wStar = ⊤
    · exact ⟨L + 1, lt_add_one L, hw_top ▸ EReal.coe_lt_top _⟩
    · have hLV : L < (V wStar).toReal := by
        rwa [← EReal.coe_toReal hw_top (hne_bot wStar), EReal.coe_lt_coe_iff] at hlt
      have hMV : (((L + (V wStar).toReal) / 2 : ℝ) : EReal) < V wStar := by
        conv_rhs => rw [← EReal.coe_toReal hw_top (hne_bot wStar)]
        rw [EReal.coe_lt_coe_iff]; linarith
      exact ⟨(L + (V wStar).toReal) / 2, by linarith, hMV⟩
  obtain ⟨j, hj1, hj2, hjne⟩ := ((hu.eventually (hV_lsc wStar (M : EReal) hMV)).and
    ((hV_lim.eventually (gt_mem_nhds hLM)).and hV_ne)).exists
  rw [← EReal.coe_toReal hjne (hne_bot (u j)), gt_iff_lt, EReal.coe_lt_coe_iff] at hj1
  exact lt_irrefl M (lt_trans hj1 hj2)

private lemma cluster_mem_fixedPoints_aux {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {T : X → Set X} {V : X → EReal} (hT : IsUnionUsc T)
    (hV : IsLyapunovFun T V) {w z : ℕ → X} (hw_step : ∀ k, w (k + 1) ∈ T (z k))
    {wStar : X} {L : ℝ} (hV_ne : ∀ᶠ k in atTop, V (w k) ≠ ⊤)
    (hV_lim : Tendsto (fun k ↦ (V (w k)).toReal) atTop (𝓝 L))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hw_lim : Tendsto (w ∘ φ) atTop (𝓝 wStar))
    (hz_lim : Tendsto (z ∘ φ) atTop (𝓝 wStar)) (hwStar_top : V wStar ≠ ⊤) :
    wStar ∈ fixedPoints T := by
  classical
  obtain ⟨n, D, Tᵢ, hdecomp⟩ := isUnionUsc_iff.mp hT
  have hmem_all : ∀ j, ∃ i ∈ activeIndices D (z (φ j)), w (φ j + 1) ∈ Tᵢ i (z (φ j)) :=
    fun j ↦ let ⟨i, hi, hm⟩ :=
      Set.mem_iUnion₂.mp (by rw [← hdecomp.apply_eq]; exact hw_step (φ j)); ⟨i, hi, hm⟩
  let idx : ℕ → Fin n := fun j ↦ (hmem_all j).choose
  have hfreq : ∃ i : Fin n, ∃ᶠ j in atTop, idx j = i := by
    by_contra hno; push Not at hno
    obtain ⟨j, hj⟩ := (Filter.eventually_all.mpr hno).exists; exact hj (idx j) rfl
  obtain ⟨i, hi_freq⟩ := hfreq
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hi_freq
  have hzψ_mem : ∀ r, z (φ (ψ r)) ∈ D i := fun r ↦
    mem_activeIndices_iff.mp (hψ_eq r ▸ (hmem_all (ψ r)).choose_spec.1)
  have hwψ_mem : ∀ r, w (φ (ψ r) + 1) ∈ Tᵢ i (z (φ (ψ r))) :=
    fun r ↦ hψ_eq r ▸ (hmem_all (ψ r)).choose_spec.2
  have hzψ_lim := hz_lim.comp hψ_mono.tendsto_atTop
  have hwStar_Di : wStar ∈ D i :=
    (hdecomp.isClosed i).mem_of_tendsto hzψ_lim (Eventually.of_forall hzψ_mem)
  obtain ⟨wPlus, hwPlus_Ti, ρ, hρ_mono, hwPlus_lim⟩ :=
    (hdecomp.isUscWithin hwStar_Di).exists_subseq_tendsto_mem
      (hdecomp.isCompact_component hwStar_Di) hzψ_mem hzψ_lim hwψ_mem
  have hwPlus_T : wPlus ∈ T wStar := by
    rw [hdecomp.apply_eq wStar]
    exact Set.mem_biUnion (mem_activeIndices_iff.mpr hwStar_Di) hwPlus_Ti
  have hwPlus_top : V wPlus ≠ ⊤ := fun htop ↦
    (lt_of_le_of_lt (hV.le_of_mem hwPlus_T) hwStar_top.lt_top).ne' htop.symm
  have hwStar_real : (V wStar).toReal = L := tendsto_nhds_unique
    ((hV.continuousOn wStar hwStar_top).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw_lim, (hφ.tendsto_atTop.eventually hV_ne).mono fun _ hm ↦ hm⟩))
    (hV_lim.comp hφ.tendsto_atTop)
  let τ : ℕ → ℕ := fun s ↦ φ (ψ (ρ s)) + 1
  have hτ_tendsto : Tendsto τ atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hφ.comp (hψ_mono.comp hρ_mono)).tendsto_atTop
  have hwPlus_real : (V wPlus).toReal = L := tendsto_nhds_unique
    ((hV.continuousOn wPlus hwPlus_top).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hwPlus_lim, (hτ_tendsto.eventually hV_ne).mono fun _ hs ↦ hs⟩))
    (hV_lim.comp hτ_tendsto)
  have hV_eq : V wPlus = V wStar := by
    rw [← EReal.coe_toReal hwPlus_top (hV.ne_bot wPlus),
      ← EReal.coe_toReal hwStar_top (hV.ne_bot wStar), hwPlus_real, hwStar_real]
  exact hV.mem_fixedPoints_of_iSup_eq
    (le_antisymm (iSup₂_le fun y hy ↦ hV.le_of_mem hy) (hV_eq ▸ le_biSup (fun y ↦ V y) hwPlus_T))

/-- Subsequential convergence of the accelerated fixed-point iteration when $V(w_0) \ne \top$
and $V(w^*) \ne \top$. -/
theorem isAccelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ}
    {wStar : E} (hT : IsUnionUsc T) (hV : IsLyapunovFun T V)
    (hacc : IsAccelFixedPtSeq T V σ w z t) (hw0 : V (w 0) ≠ ⊤)
    (hwStar_top : V wStar ≠ ⊤) (hwStar : MapClusterPt wStar atTop w) : wStar ∈ fixedPoints T := by
  obtain ⟨hw_ne_top, hv_lim⟩ :=
    ereal_antitone_tendsto hV.ne_bot hV.bddBelow (isAccelFixedPtSeq_step_le hV hacc) hw0
  obtain ⟨hσ, ht_nonneg, _, hz_eq, hV_dec, hstep⟩ := isAccelFixedPtSeq_iff.mp hacc
  let d : ℕ → ℝ := fun k ↦ (σ / 2) * (t k) ^ 2 * ‖w k - w (k - 1)‖ ^ 2
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k ↦ (V (w k)).toReal - (V (w (k + 1))).toReal)
      (Eventually.of_forall fun k ↦ by dsimp [d]; positivity) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have h1 : V (w (k + 1)) + (d k : EReal) ≤ V (w k) :=
        (add_le_add (hV.le_of_mem (hstep k)) le_rfl).trans (hV_dec k hk)
      have h2 := EReal.toReal_le_toReal h1
        (EReal.add_ne_bot_iff.mpr ⟨hV.ne_bot _, EReal.coe_ne_bot _⟩) (hw_ne_top k)
      rw [EReal.toReal_add (hw_ne_top _) (hV.ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        EReal.toReal_coe] at h2; linarith
    · have h1 := hv_lim.sub (hv_lim.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at h1; exact h1
  have hnorm_diff_lim : Tendsto (fun k ↦ ‖z k - w k‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k ↦ ‖z k - w k‖ ^ 2) atTop (𝓝 0) := by
      have h_eq : ∀ᶠ k in atTop, ‖z k - w k‖ ^ 2 = (2 / σ) * d k := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [hz_eq k hk, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_nonneg k)]
        dsimp [d]; field_simp [hσ.ne']
      simpa only [mul_zero] using (hd_lim.const_mul (2 / σ)).congr' (h_eq.mono fun _ h ↦ h.symm)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  obtain ⟨φ, hφ_mono, hwφ_lim⟩ := hwStar.tendsto_subseq
  have hzφ_lim : Tendsto (z ∘ φ) atTop (𝓝 wStar) := by
    have hdiff0 :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_diff_lim.comp hφ_mono.tendsto_atTop)
    simpa [Function.comp_def, sub_add_cancel, zero_add] using hdiff0.add hwφ_lim
  exact cluster_mem_fixedPoints_aux hT hV hstep (Eventually.of_forall hw_ne_top) hv_lim
    hφ_mono hwφ_lim hzφ_lim hwStar_top

/-- **Global subsequential convergence of accelerated fixed-point iterations**: if $T$ is union
upper semicontinuous on a real normed space $E$, $V$ is a lower semicontinuous Lyapunov function
for $T$, $(w_k, z_k, t_k)$ is an accelerated sequence with $V(w_0) \ne \top$, and $w^*$ is a
cluster point of $(w_k)$, then $w^* \in \mathrm{Fix}(T)$. -/
theorem isAccelFixedPtSeq_cluster_mem_fixedPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E → Set E} {V : E → EReal} {σ : ℝ} {w z : ℕ → E} {t : ℕ → ℝ}
    {wStar : E} (hT : IsUnionUsc T) (hV : IsLyapunovFun T V)
    (hV_lsc : LowerSemicontinuous V) (hacc : IsAccelFixedPtSeq T V σ w z t)
    (hw0 : V (w 0) ≠ ⊤) (hwStar : MapClusterPt wStar atTop w) : wStar ∈ fixedPoints T := by
  obtain ⟨hw_ne_top, hv_lim⟩ :=
    ereal_antitone_tendsto hV.ne_bot hV.bddBelow (isAccelFixedPtSeq_step_le hV hacc) hw0
  obtain ⟨φ, hφ_mono, hwφ_lim⟩ := hwStar.tendsto_subseq
  have hwStar_le := ereal_le_of_lowerSemicontinuous_tendsto hV_lsc hV.ne_bot hwφ_lim
    (Eventually.of_forall fun _ ↦ hw_ne_top _) (hv_lim.comp hφ_mono.tendsto_atTop)
  exact isAccelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top hT hV hacc hw0
    (fun htop ↦ not_top_lt ((htop ▸ hwStar_le).trans_lt (EReal.coe_lt_top _))) hwStar

/-- **Global subsequential convergence of unaccelerated fixed-point iterations**: holds for any
initial point $w_0$ (even if $V(w_0) = \top$) whenever $T$ is union upper semicontinuous and
$V$ is a lower semicontinuous Lyapunov function. -/
theorem isFixedPtSeq_cluster_mem_fixedPoints {X : Type*} [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] {T : X → Set X} {V : X → EReal} {w : ℕ → X} {wStar : X}
    (hT : IsUnionUsc T) (hV : IsLyapunovFun T V) (hV_lsc : LowerSemicontinuous V)
    (hw : IsFixedPtSeq T w) (hwStar : MapClusterPt wStar atTop w) : wStar ∈ fixedPoints T := by
  have hw' := isFixedPtSeq_iff.mp hw
  by_cases hall_top : ∀ k, V (w k) = ⊤
  · refine (isClosed_fixedPoints_of_isUnionUsc hT).mem_of_mapClusterPt hwStar
      (Eventually.of_forall fun k ↦ hV.mem_fixedPoints_of_iSup_eq (le_antisymm
        (iSup₂_le fun _ hy ↦ hV.le_of_mem hy)
        (by rw [hall_top k, ← hall_top (k + 1)]; exact le_biSup (fun y ↦ V y) (hw' k))))
  · push Not at hall_top; obtain ⟨k₀, hk₀⟩ := hall_top
    let wShift : ℕ → X := fun m ↦ w (k₀ + m)
    obtain ⟨hw'_ne_top, hv'_lim⟩ := ereal_antitone_tendsto hV.ne_bot hV.bddBelow
      (fun m ↦ hV.le_of_mem (hw' (k₀ + m))) hk₀
    have hwStar' : MapClusterPt wStar atTop wShift := by
      rw [mapClusterPt_iff_frequently] at hwStar ⊢; intro U hU
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨k, _, hkU, hk₀k⟩ := (Filter.frequently_atTop.mp
        ((hwStar U hU).and_eventually (eventually_ge_atTop k₀))) (N + k₀)
      exact ⟨k - k₀, by omega, by simpa [wShift, Nat.add_sub_cancel' hk₀k] using hkU⟩
    obtain ⟨φ, hφ_mono, hwφ_lim⟩ := hwStar'.tendsto_subseq
    have hwStar_le := ereal_le_of_lowerSemicontinuous_tendsto hV_lsc hV.ne_bot hwφ_lim
      (Eventually.of_forall fun _ ↦ hw'_ne_top _) (hv'_lim.comp hφ_mono.tendsto_atTop)
    exact cluster_mem_fixedPoints_aux hT hV (fun m ↦ hw' (k₀ + m))
      (Eventually.of_forall hw'_ne_top) hv'_lim hφ_mono hwφ_lim hwφ_lim
      (fun htop ↦ not_top_lt ((htop ▸ hwStar_le).trans_lt (EReal.coe_lt_top _)))

/-- **Finite-visit avoidance of closed sets disjoint from cluster points**: if `closure (range w)`
is compact, every cluster point of `w` lies in `F`, and `D` is closed with `Disjoint D F`, then
`w` visits `D` at most finitely many times. -/
theorem finite_mem_of_isClosed_disjoint_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {w : ℕ → X} (hcomp : IsCompact (closure (Set.range w))) {F D : Set X} (hD : IsClosed D)
    (hdisj : Disjoint D F) (hcl : ∀ wStar, MapClusterPt wStar atTop w → wStar ∈ F) :
    {k : ℕ | w k ∈ D}.Finite := by
  by_contra hinf
  have hfreq : ∃ᶠ k in atTop, w k ∈ D := Filter.frequently_atTop.mpr fun N ↦
    let ⟨k, hk_mem, hk_gt⟩ := (Set.not_finite.mp hinf).exists_gt N
    ⟨k, hk_gt.le, hk_mem⟩
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
  have hK : IsCompact (closure (Set.range w) ∩ D) := hcomp.inter_right hD
  have hmemK : ∀ m, w (φ m) ∈ closure (Set.range w) ∩ D :=
    fun m ↦ ⟨subset_closure ⟨φ m, rfl⟩, hφ_mem m⟩
  obtain ⟨wStar, hwStarK, hcl_sub⟩ := hK (f := map (w ∘ φ) atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmemK)))
  have hwStar_cl : MapClusterPt wStar atTop w :=
    hcl_sub.mono (map_mono hφ_mono.tendsto_atTop)
  exact hdisj.le_bot ⟨hwStarK.2, hcl wStar hwStar_cl⟩

/-- **Component avoidance for bounded union USC fixed-point orbits**: in a proper metric space,
any closed set $D$ disjoint from $\mathrm{Fix}(T)$ contains at most finitely many iterates of a
bounded sequence whose cluster points lie in $\mathrm{Fix}(T)$. -/
theorem finite_mem_of_isClosed_disjoint_fixedPoints {X : Type*} [MetricSpace X] [ProperSpace X]
    {T : X → Set X} {w : ℕ → X} (hbdd : Bornology.IsBounded (Set.range w))
    (hcl : ∀ wStar, MapClusterPt wStar atTop w → wStar ∈ fixedPoints T)
    {D : Set X} (hD : IsClosed D) (hdisj : Disjoint D (fixedPoints T)) :
    {k : ℕ | w k ∈ D}.Finite :=
  finite_mem_of_isClosed_disjoint_of_isCompact_closure hbdd.isCompact_closure hD hdisj hcl

private lemma isFixedPtSeq_calm_bound {E ι : Type*} [NormedAddCommGroup E] [Finite ι]
    {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E}
    (hdecomp : IsUnionUscDecomp T D Tᵢ) {w : ℕ → E} (hw : IsFixedPtSeq T w) {wStar : E}
    (hwStar : MapClusterPt wStar atTop w) (hTwStar : T wStar = {wStar}) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hcalm : ∀ i ∈ activeIndices D wStar, IsCalmAtWithin (Tᵢ i) (D i) κ wStar) :
    Tendsto w atTop (𝓝 wStar) ∧ (∃ N, ∀ k ≥ N, activeIndices D (w k) ⊆ activeIndices D wStar) ∧
      (∃ N, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  classical
  have hw_step := isFixedPtSeq_iff.mp hw
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := exists_ball_activeIndices_subset hdecomp.isClosed wStar
  have hcalm_ball : ∀ i ∈ activeIndices D wStar, ∃ δ > 0,
      ∀ z ∈ D i, ‖z - wStar‖ < δ → ∀ y ∈ Tᵢ i z, ‖y - wStar‖ ≤ κ * ‖z - wStar‖ := fun i hi ↦ by
    obtain ⟨δᵢ, hδᵢ_pos, hbound⟩ := (hcalm i hi).exists_ball
    refine ⟨δᵢ, hδᵢ_pos, fun z hzi hzw y hy ↦ ?_⟩
    obtain ⟨y₀, hy₀_Ti, hle⟩ := hbound z hzi hzw y hy
    have hy₀_T : y₀ ∈ T wStar := by rw [hdecomp.apply_eq wStar]; exact Set.mem_biUnion hi hy₀_Ti
    rw [hTwStar, Set.mem_singleton_iff] at hy₀_T; rw [hy₀_T] at hle; exact hle
  choose δᵢ hδᵢ_pos hδᵢ_bound using hcalm_ball
  let sAct : Finset ι := (Set.toFinite (activeIndices D wStar)).toFinset
  have hsAct_ne : sAct.Nonempty :=
    let ⟨i, hi⟩ := hdecomp.activeIndices_nonempty wStar; ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  let δ : ℝ := min δ₁
    (sAct.inf' hsAct_ne fun i ↦ if hi : i ∈ activeIndices D wStar then δᵢ i hi else 1)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos ((Finset.lt_inf'_iff _).mpr fun i hi ↦ by
    have hi' := (Set.Finite.mem_toFinset _).mp hi
    simpa only [hi', ↓reduceDIte] using hδᵢ_pos i hi')
  have hδ_le_i : ∀ i (hi : i ∈ activeIndices D wStar), δ ≤ δᵢ i hi := fun i hi ↦
    (min_le_right _ _).trans (by
      simpa only [hi, ↓reduceDIte] using Finset.inf'_le
        (f := fun j ↦ if hj : j ∈ activeIndices D wStar then δᵢ j hj else 1)
        ((Set.Finite.mem_toFinset _).mpr hi))
  have hstep_ball : ∀ k, ‖w k - wStar‖ < δ →
      activeIndices D (w k) ⊆ activeIndices D wStar ∧ ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖ := by
    intro k hk
    have hact := hδ₁_sub (w k) (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hk.trans_le (min_le_left _ _))
    refine ⟨hact, ?_⟩
    obtain ⟨i, hi_k, hi_T⟩ := Set.mem_iUnion₂.mp (by rw [← hdecomp.apply_eq]; exact hw_step k)
    exact hδᵢ_bound i (hact hi_k) (w k) (mem_activeIndices_iff.mp hi_k)
      (hk.trans_le (hδ_le_i i (hact hi_k))) (w (k + 1)) hi_T
  have hfreq_ball : ∃ᶠ k in atTop, ‖w k - wStar‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hwStar.frequently (Metric.ball_mem_nhds wStar hδ_pos)
  obtain ⟨N, hN⟩ := hfreq_ball.exists
  have hall_ball : ∀ k ≥ N, ‖w k - wStar‖ < δ ∧ activeIndices D (w k) ⊆ activeIndices D wStar ∧
      ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖ := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hN, hstep_ball N hN⟩
    | succ m _ ih =>
      have hm1 : ‖w (m + 1) - wStar‖ < δ := (ih.2.2.trans
        (mul_le_mul_of_nonneg_right hκ1 (norm_nonneg _))).trans_lt (by simpa using ih.1)
      exact ⟨hm1, hstep_ball (m + 1) hm1⟩
  have htendsto : Tendsto w atTop (𝓝 wStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let u : ℕ → ℝ := fun m ↦ ‖w (N + m) - wStar‖
    have hu_anti : Antitone u := antitone_nat_of_succ_le fun m ↦
      ((hall_ball (N + m) (Nat.le_add_right N m)).2.2.trans
        (mul_le_mul_of_nonneg_right hκ1 (norm_nonneg _))).trans_eq (one_mul _)
    have hu_bdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨m, rfl⟩; exact norm_nonneg _⟩
    have hu_lim := tendsto_atTop_ciInf hu_anti hu_bdd
    have hinf_zero : (⨅ m, u m) = 0 := by
      refine le_antisymm ?_ (le_ciInf fun m ↦ norm_nonneg _)
      by_contra hpos; rw [not_le] at hpos
      obtain ⟨k, hkN, hklt⟩ := Filter.frequently_atTop.mp (by
        simpa only [Metric.mem_ball, dist_eq_norm] using
          hwStar.frequently (Metric.ball_mem_nhds wStar hpos) : ∃ᶠ k in atTop, ‖w k - wStar‖ < _) N
      exact ((ciInf_le hu_bdd (k - N)).trans_eq (by simp [u, Nat.add_sub_cancel' hkN])).not_gt hklt
    rw [hinf_zero] at hu_lim; rw [Metric.tendsto_atTop] at hu_lim ⊢
    intro ε hε; obtain ⟨M, hM⟩ := hu_lim ε hε
    refine ⟨N + M, fun k hk ↦ ?_⟩
    simpa [u, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right N M) hk)] using
      hM (k - N) (Nat.le_sub_of_add_le' hk)
  exact ⟨htendsto, ⟨N, fun k hk ↦ (hall_ball k hk).2.1⟩, ⟨N, fun k hk ↦ (hall_ball k hk).2.2⟩⟩

/-- Lyapunov-free convergence theorem when $T(w^*) = \{w^*\}$ and the active component operators
are calm at $w^*$ with constants in $[0, 1]$. -/
theorem tendsto_of_isFixedPtSeq_of_eq_singleton_of_isCalmAtWithin {E ι : Type*}
    [NormedAddCommGroup E] {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E}
    {w : ℕ → E} {wStar : E} (hdecomp : IsUnionUscDecomp T D Tᵢ) (hw : IsFixedPtSeq T w)
    (hwStar : MapClusterPt wStar atTop w) (hTwStar : T wStar = {wStar})
    (hcalm : ∀ i ∈ activeIndices D wStar,
      ∃ κᵢ ∈ Set.Icc (0 : ℝ) 1, IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) :
    Tendsto w atTop (𝓝 wStar) ∧ (∃ N, ∀ k ≥ N, activeIndices D (w k) ⊆ activeIndices D wStar) ∧
      ((∀ i ∈ activeIndices D wStar,
        ∃ κᵢ ∈ Set.Ico (0 : ℝ) 1, IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) →
        ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) := by
  classical
  have := hdecomp.finite
  obtain ⟨htend, hact, _⟩ := isFixedPtSeq_calm_bound hdecomp hw hwStar hTwStar le_rfl
    fun i hi ↦ let ⟨_, hκᵢ, hc⟩ := hcalm i hi; hc.mono_const hκᵢ.2
  refine ⟨htend, hact, fun hstrict ↦ ?_⟩
  choose κᵢ hκᵢ_mem hκᵢ_calm using fun i (hi : i ∈ activeIndices D wStar) ↦ hstrict i hi
  let sAct : Finset ι := (Set.toFinite (activeIndices D wStar)).toFinset
  have hsAct_ne : sAct.Nonempty :=
    let ⟨i, hi⟩ := hdecomp.activeIndices_nonempty wStar; ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  let κStar : ℝ :=
    sAct.sup' hsAct_ne fun i ↦ if hi : i ∈ activeIndices D wStar then κᵢ i hi else 0
  have hκStar_nonneg : 0 ≤ κStar := by
    obtain ⟨i, hi⟩ := hsAct_ne; have hi' := (Set.Finite.mem_toFinset _).mp hi
    have hle := Finset.le_sup' (fun j ↦ if hj : j ∈ activeIndices D wStar then κᵢ j hj else 0) hi
    simp only [hi', ↓reduceDIte] at hle; exact (hκᵢ_mem i hi').1.trans hle
  have hκStar_lt : κStar < 1 := by
    rw [Finset.sup'_lt_iff]; intro i hi
    have hi' := (Set.Finite.mem_toFinset _).mp hi
    simpa only [hi', ↓reduceDIte] using (hκᵢ_mem i hi').2
  obtain ⟨_, _, N, hN⟩ := isFixedPtSeq_calm_bound hdecomp hw hwStar hTwStar hκStar_lt.le
    fun i hi ↦ (hκᵢ_calm i hi).mono_const (by
      have his : i ∈ sAct := (Set.Finite.mem_toFinset _).mpr hi
      have hle := Finset.le_sup' (fun j ↦ if hj : j ∈ activeIndices D wStar then κᵢ j hj else 0) his
      simpa only [hi, ↓reduceDIte] using hle)
  exact ⟨N, κStar, ⟨hκStar_nonneg, hκStar_lt⟩, hN⟩

/-- **Global full-sequence convergence and local linear rate**: if $T$ admits a union upper
semicontinuous decomposition, $V$ is a lower semicontinuous Lyapunov function for $T$, $w^*$ is
a cluster point of `IsFixedPtSeq T w` where $T(w^*)$ is a singleton (`(T wStar).Subsingleton`),
and every active component $T_i$ ($i \in \phi_{\mathcal{D}}(w^*)$) is calm at $w^*$ within $D_i$
with constant $\kappa_i \in [0, 1]$, then $w_k \to w^*$, eventually
$\phi_{\mathcal{D}}(w_k) \subseteq \phi_{\mathcal{D}}(w^*)$, and if every $\kappa_i < 1$ then
convergence is locally $Q$-linear. -/
theorem tendsto_of_isFixedPtSeq_of_isCalmAtWithin {E ι : Type*} [NormedAddCommGroup E]
    {T : E → Set E} {D : ι → Set E} {Tᵢ : ι → E → Set E} {V : E → EReal}
    {w : ℕ → E} {wStar : E} (hdecomp : IsUnionUscDecomp T D Tᵢ) (hV : IsLyapunovFun T V)
    (hV_lsc : LowerSemicontinuous V) (hw : IsFixedPtSeq T w) (hwStar : MapClusterPt wStar atTop w)
    (hsingle : (T wStar).Subsingleton)
    (hcalm : ∀ i ∈ activeIndices D wStar,
      ∃ κᵢ ∈ Set.Icc (0 : ℝ) 1, IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) :
    Tendsto w atTop (𝓝 wStar) ∧ (∃ N, ∀ k ≥ N, activeIndices D (w k) ⊆ activeIndices D wStar) ∧
      ((∀ i ∈ activeIndices D wStar,
        ∃ κᵢ ∈ Set.Ico (0 : ℝ) 1, IsCalmAtWithin (Tᵢ i) (D i) κᵢ wStar) →
        ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) :=
  tendsto_of_isFixedPtSeq_of_eq_singleton_of_isCalmAtWithin hdecomp hw hwStar
    (hsingle.eq_singleton_of_mem (mem_fixedPoints_iff.mp
      (isFixedPtSeq_cluster_mem_fixedPoints (T := T) hdecomp.isUnionUsc hV hV_lsc hw hwStar)))
    hcalm

end LyapunovConvergence

section Witnesses

/-- The quadratic function $V(x) = x^2$ is a Lyapunov function for $x \mapsto \{x / 2\}$ on
$\mathbb{R}$. -/
theorem isLyapunovFun_sq_half_singleton :
    IsLyapunovFun (fun x : ℝ ↦ ({x / 2} : Set ℝ)) (fun x ↦ ((x ^ 2 : ℝ) : EReal)) := by
  refine IsLyapunovFun.of_isUnionUsc_of_strict_descent isUnionUsc_half_singleton
    (fun _ ↦ EReal.coe_ne_bot _) ?_ ⟨0, fun w ↦ EReal.coe_nonneg.mpr (sq_nonneg w)⟩ ?_ ?_
  · simpa only [EReal.toReal_coe] using (continuous_pow 2).continuousOn
  · intro w w' hw'
    rw [Set.mem_singleton_iff.mp hw', EReal.coe_le_coe_iff]; nlinarith [sq_nonneg w]
  · intro w hw w' hw'
    have hw0 : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
    rw [Set.mem_singleton_iff.mp hw', EReal.coe_lt_coe_iff]; nlinarith [sq_pos_of_ne_zero hw0]

/-- $x \mapsto (x^2 : \overline{\mathbb{R}})$ is lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_sq_ereal :
    LowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous

/-- The alternating sequence $w_k = (-1)^k$ is a fixed-point sequence for
`notFixedWitnessMap`. -/
theorem isFixedPtSeq_notFixedWitnessMap_negOnePow :
    IsFixedPtSeq notFixedWitnessMap (fun k : ℕ ↦ (-1 : ℝ) ^ k) := by
  rw [isFixedPtSeq_iff]; intro k; rw [notFixedWitnessMap_def]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (m + m + 1) = -1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]; split_ifs <;> norm_num at *
  · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]; split_ifs <;> norm_num at *

/-- $-1$ is a cluster point of $k \mapsto (-1)^k$. -/
theorem mapClusterPt_neg_one_negOnePow :
    MapClusterPt (-1 : ℝ) atTop (fun k : ℕ ↦ (-1 : ℝ) ^ k) := by
  rw [mapClusterPt_iff_frequently]; intro U hU
  rw [Filter.frequently_atTop]; intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  have hpow : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow]; exact mem_of_mem_nhds hU

/-- `notFixedWitnessMap` admits no Lyapunov function. -/
theorem not_exists_isLyapunovFun_notFixedWitnessMap :
    ¬ ∃ V : ℝ → EReal, IsLyapunovFun notFixedWitnessMap V := by
  rintro ⟨V, hV⟩
  have h1_mem : (1 : ℝ) ∈ notFixedWitnessMap (-1) := by
    rw [notFixedWitnessMap_def]; split_ifs <;> norm_num at *
  have hneg1_mem : (-1 : ℝ) ∈ notFixedWitnessMap 1 := by
    rw [notFixedWitnessMap_def]; split_ifs <;> norm_num at *
  have heq : V 1 = V (-1) := le_antisymm (hV.le_of_mem h1_mem) (hV.le_of_mem hneg1_mem)
  have hsup : (⨆ w' ∈ notFixedWitnessMap (-1), V w') = V (-1) :=
    le_antisymm (iSup₂_le fun y hy ↦ hV.le_of_mem hy) (heq ▸ le_biSup (fun y ↦ V y) h1_mem)
  exact neg_one_notMem_fixedPoints_notFixedWitnessMap (hV.mem_fixedPoints_of_iSup_eq hsup)

/-- First component operator $T_1(p) = \{(-1, p_1)\}$ on $\mathbb{R}^2$. -/
def oscMap₁ (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![(-1 : ℝ), p 1]}

/-- Second component operator $T_2(p) = \{(1, p_1)\}$ on $\mathbb{R}^2$. -/
def oscMap₂ (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, p 1]}

/-- Union operator $T(p) = T_1(p) \cup T_2(p)$ on $\mathbb{R}^2$. -/
def oscMap (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  oscMap₁ p ∪ oscMap₂ p

/-- Lyapunov function $V(p) = p_0^2 + \delta_{\{|x_0| = 1\}}(p)$ for `oscMap`. -/
noncomputable def oscLyapunov (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if |p 0| = 1 then ((p 0 ^ 2 : ℝ) : EReal) else ⊤

private lemma continuous_toLp_pair (c : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![c, p 1]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

/-- `oscMap` is union upper semicontinuous on $\mathbb{R}^2$. -/
theorem isUnionUsc_oscMap : IsUnionUsc oscMap := by
  rw [isUnionUsc_iff]
  refine ⟨2, fun _ ↦ Set.univ, fun i p ↦ if i = 0 then oscMap₁ p else oscMap₂ p, ?_⟩
  rw [isUnionUscDecomp_iff]
  refine ⟨inferInstance, fun _ ↦ ⟨isClosed_univ, Set.univ_nonempty⟩, by ext p; simp, ?_, fun p ↦ ?_⟩
  · intro i w _
    fin_cases i
    · exact ⟨isUscWithin_singleton_iff.mpr ⟨Set.mem_univ w,
        (continuous_toLp_pair (-1)).continuousWithinAt⟩, isCompact_singleton⟩
    · exact ⟨isUscWithin_singleton_iff.mpr ⟨Set.mem_univ w,
        (continuous_toLp_pair 1).continuousWithinAt⟩, isCompact_singleton⟩
  · ext y
    simp only [oscMap, oscMap₁, oscMap₂, Set.mem_union, Set.mem_iUnion, mem_activeIndices_iff,
      Set.mem_univ, exists_true_left, Fin.exists_fin_two]
    rfl

private lemma oscLyapunov_eq_one_of_abs {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 0| = 1) :
    oscLyapunov p = 1 := by
  have hsq : p 0 ^ 2 = 1 := by rcases abs_eq zero_le_one |>.mp hp with h | h <;> simp [h]
  simp only [oscLyapunov, hp, ↓reduceIte, hsq]; rfl

private lemma oscLyapunov_ne_bot (w : EuclideanSpace ℝ (Fin 2)) : oscLyapunov w ≠ ⊥ := by
  by_cases hw : |w 0| = 1
  · rw [oscLyapunov_eq_one_of_abs hw]; exact EReal.coe_ne_bot 1
  · simp [oscLyapunov, hw]

private lemma oscLyapunov_dom_eq :
    {w : EuclideanSpace ℝ (Fin 2) | oscLyapunov w ≠ ⊤} = {w | |w 0| = 1} := by
  ext w; simp only [Set.mem_ofPred_eq]
  by_cases hw : |w 0| = 1
  · rw [oscLyapunov_eq_one_of_abs hw]; simpa [hw] using EReal.coe_ne_top 1
  · simp [oscLyapunov, hw]

/-- `oscLyapunov` is a Lyapunov function for `oscMap`. -/
theorem isLyapunovFun_oscLyapunov : IsLyapunovFun oscMap oscLyapunov := by
  have hcont : ContinuousOn (fun w ↦ (oscLyapunov w).toReal) {w | oscLyapunov w ≠ ⊤} := by
    rw [oscLyapunov_dom_eq]
    refine (Continuous.pow (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) 2).continuousOn.congr
      fun w hw ↦ ?_
    have hw' : |w 0| = 1 := hw
    simp only [oscLyapunov, hw', ↓reduceIte, EReal.toReal_coe]; rfl
  rw [isLyapunovFun_iff]
  refine ⟨oscLyapunov_ne_bot, hcont, ⟨0, fun w ↦ ?_⟩, fun w w' hw' ↦ ?_, fun w heq ↦ ?_⟩
  · by_cases hw : |w 0| = 1
    · rw [oscLyapunov_eq_one_of_abs hw]; exact zero_le_one
    · simp [oscLyapunov, hw]
  · have hw'_one : |w' 0| = 1 := by
      rcases hw' with h1 | h2
      · rw [Set.mem_singleton_iff.mp h1]; norm_num
      · rw [Set.mem_singleton_iff.mp h2]; norm_num
    rw [oscLyapunov_eq_one_of_abs hw'_one]
    by_cases hw : |w 0| = 1
    · rw [oscLyapunov_eq_one_of_abs hw]
    · simp [oscLyapunov, hw]
  · rw [mem_fixedPoints_iff]
    have h_eq : oscLyapunov w ≤ 1 := by
      rw [← heq]
      refine iSup₂_le fun y hy ↦ ?_
      have hy_one : |y 0| = 1 := by
        rcases hy with h1 | h2
        · rw [Set.mem_singleton_iff.mp h1]; norm_num
        · rw [Set.mem_singleton_iff.mp h2]; norm_num
      rw [oscLyapunov_eq_one_of_abs hy_one]
    have hw_one : |w 0| = 1 := by
      by_contra hne
      simp only [oscLyapunov, hne, ↓reduceIte] at h_eq
      exact absurd h_eq (not_le_of_gt (EReal.coe_lt_top 1))
    rcases abs_eq zero_le_one |>.mp hw_one with hw_pos | hw_neg
    · right; ext i; fin_cases i
      · simpa using hw_pos
      · rfl
    · left; ext i; fin_cases i
      · simpa using hw_neg
      · rfl

/-- `oscLyapunov` is lower semicontinuous on $\mathbb{R}^2$. -/
theorem lowerSemicontinuous_oscLyapunov : LowerSemicontinuous oscLyapunov :=
  lowerSemicontinuous_of_isClosed_dom oscLyapunov_ne_bot isLyapunovFun_oscLyapunov.continuousOn
    (by rw [oscLyapunov_dom_eq]
        exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const)

/-- Alternating iterates $w_k = ((-1)^k, y_0)$ for `oscMap`. -/
def oscIter (y₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 : ℝ) ^ k, y₀]

/-- `oscIter y₀` is a fixed-point sequence for `oscMap`. -/
theorem isFixedPtSeq_oscMap_oscIter (y₀ : ℝ) : IsFixedPtSeq oscMap (oscIter y₀) := by
  rw [isFixedPtSeq_iff]; intro k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; ext i; fin_cases i
    · dsimp [oscIter, oscMap₁]; rw [← two_mul, pow_succ, pow_mul]; norm_num
    · simp [oscIter]
  · right; ext i; fin_cases i
    · dsimp [oscIter, oscMap₂]; rw [pow_succ, pow_succ, pow_mul]; norm_num
    · simp [oscIter]

/-- The alternating iterates `oscIter y₀` do not converge. -/
theorem not_exists_tendsto_oscIter (y₀ : ℝ) :
    ¬ ∃ l : EuclideanSpace ℝ (Fin 2), Tendsto (oscIter y₀) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hcoord : Tendsto (fun k ↦ (oscIter y₀ k) 0) atTop (𝓝 (l 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hl
  have hmul2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have heven : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (l 0)) :=
    (hcoord.comp hmul2).congr fun m ↦ by simp [oscIter, pow_mul]
  have hodd : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (l 0)) :=
    (hcoord.comp ((tendsto_add_atTop_nat 1).comp hmul2)).congr fun m ↦ by
      simp [oscIter, pow_succ, pow_mul]
  linarith [tendsto_const_nhds_iff.mp heven, tendsto_const_nhds_iff.mp hodd]

private noncomputable def nonClosedDomStep₀ (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max 1 (p 0), 0]

private noncomputable def nonClosedDomStep₁ (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max 1 (p 0 + 3), p 1 / (1 + |p 1|)]

private noncomputable def nonClosedDomStep₂ (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, p 1 / (1 + |p 1|)]

private noncomputable def nonClosedDomMap (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (if p 1 = 0 then {nonClosedDomStep₀ p} else ∅) ∪
    (if p 0 * |p 1| ≤ 2 then {nonClosedDomStep₁ p} else ∅) ∪
    (if 2 ≤ p 0 * |p 1| then {nonClosedDomStep₂ p} else ∅)

private noncomputable def nonClosedDomLyapunov (p : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if p 1 = 0 ∧ p 0 < 1 then ⊤ else ((p 1 ^ 2 : ℝ) : EReal)

private noncomputable def nonClosedDomSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1 / 2]
  | k + 1 => if (nonClosedDomSeq k) 0 * |(nonClosedDomSeq k) 1| ≤ 2 then
      nonClosedDomStep₁ (nonClosedDomSeq k) else nonClosedDomStep₂ (nonClosedDomSeq k)

private lemma isUnionUsc_nonClosedDomMap : IsUnionUsc nonClosedDomMap := by
  let D₀ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 * |p 1| ≤ 2}
  let D₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 2 ≤ p 0 * |p 1|}
  have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hprod : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 * |p 1|) := hp0.mul hp1.abs
  have hs0 : Continuous nonClosedDomStep₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.max hp0
      · exact continuous_const)
  have hs1 : Continuous nonClosedDomStep₁ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.max (hp0.add continuous_const)
      · exact hp1.div (continuous_const.add hp1.abs) fun p ↦ by positivity)
  have hs2 : Continuous nonClosedDomStep₂ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact hp1.div (continuous_const.add hp1.abs) fun p ↦ by positivity)
  rw [isUnionUsc_iff]
  refine ⟨3, ![D₀, D₁, D₂], ![fun p ↦ {nonClosedDomStep₀ p}, fun p ↦ {nonClosedDomStep₁ p},
    fun p ↦ {nonClosedDomStep₂ p}], ?_⟩
  rw [isUnionUscDecomp_iff]
  refine ⟨inferInstance, fun i ↦ ?_, ?_, fun i w hw ↦ ?_, fun w ↦ ?_⟩
  · fin_cases i
    · exact ⟨isClosed_eq hp1 continuous_const, ⟨0, rfl⟩⟩
    · exact ⟨isClosed_le hprod continuous_const, ⟨0, by simp [D₁]⟩⟩
    · exact ⟨isClosed_le continuous_const hprod, ⟨WithLp.toLp 2 ![2, 1], by simp [D₂]⟩⟩
  · ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact (le_total (p 0 * |p 1|) 2).elim (fun h ↦ ⟨1, h⟩) (fun h ↦ ⟨2, h⟩)
  · fin_cases i
    · exact ⟨isUscWithin_singleton_iff.mpr ⟨hw, hs0.continuousWithinAt⟩, isCompact_singleton⟩
    · exact ⟨isUscWithin_singleton_iff.mpr ⟨hw, hs1.continuousWithinAt⟩, isCompact_singleton⟩
    · exact ⟨isUscWithin_singleton_iff.mpr ⟨hw, hs2.continuousWithinAt⟩, isCompact_singleton⟩
  · ext y; simp only [nonClosedDomMap, Set.mem_union, Set.mem_iUnion, mem_activeIndices_iff]
    constructor
    · rintro ((h | h) | h) <;> split_ifs at h with hc
      · exact ⟨0, hc, h⟩
      · simp at h
      · exact ⟨1, hc, h⟩
      · simp at h
      · exact ⟨2, hc, h⟩
      · simp at h
    · rintro ⟨i, hc, h⟩; fin_cases i <;> dsimp [D₀, D₁, D₂] at hc h
      · exact Or.inl (Or.inl (by simp [hc, h]))
      · exact Or.inl (Or.inr (by simp [hc, h]))
      · exact Or.inr (by simp [hc, h])

private lemma nonClosedDomMap_mem_elim {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw' : w' ∈ nonClosedDomMap w) :
    (w' = nonClosedDomStep₀ w ∧ w 1 = 0) ∨ (w' = nonClosedDomStep₁ w ∧ w 0 * |w 1| ≤ 2) ∨
      (w' = nonClosedDomStep₂ w ∧ 2 ≤ w 0 * |w 1|) := by
  rcases hw' with (h | h) | h <;> split_ifs at h with hc
  · exact Or.inl ⟨h, hc⟩
  · simp at h
  · exact Or.inr (Or.inl ⟨h, hc⟩)
  · simp at h
  · exact Or.inr (Or.inr ⟨h, hc⟩)
  · simp at h

private lemma isLyapunovFun_nonClosedDomLyapunov :
    IsLyapunovFun nonClosedDomMap nonClosedDomLyapunov := by
  have hy_coord : ∀ {w w' : EuclideanSpace ℝ (Fin 2)}, w' ∈ nonClosedDomMap w →
      w' 1 = w 1 / (1 + |w 1|) := fun hw' ↦ by
    rcases nonClosedDomMap_mem_elim hw' with ⟨rfl, h0⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp [nonClosedDomStep₀, h0]
    · simp [nonClosedDomStep₁]
    · simp [nonClosedDomStep₂]
  have hne_bot : ∀ w, nonClosedDomLyapunov w ≠ ⊥ := fun w ↦ by
    by_cases hw : w 1 = 0 ∧ w 0 < 1
    · simp [nonClosedDomLyapunov, hw]
    · simp only [nonClosedDomLyapunov, hw, ↓reduceIte]; exact EReal.coe_ne_bot _
  have hcont : ContinuousOn (fun w ↦ (nonClosedDomLyapunov w).toReal)
      {w | nonClosedDomLyapunov w ≠ ⊤} := by
    refine (Continuous.pow (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) 2).continuousOn.congr
      fun w hw ↦ ?_
    have hnot : ¬ (w 1 = 0 ∧ w 0 < 1) := fun h ↦ hw (by simp [nonClosedDomLyapunov, h])
    simp only [nonClosedDomLyapunov, hnot, ↓reduceIte, EReal.toReal_coe]; rfl
  have hle : ∀ w, ∀ w' ∈ nonClosedDomMap w, nonClosedDomLyapunov w' ≤ nonClosedDomLyapunov w := by
    intro w w' hw'
    by_cases hw_top : w 1 = 0 ∧ w 0 < 1
    · simp [nonClosedDomLyapunov, hw_top]
    · rcases eq_or_ne (w 1) 0 with h1 | h1
      · have hw0_ge : 1 ≤ w 0 := not_lt.mp fun hlt ↦ hw_top ⟨h1, hlt⟩
        have hw'1 : w' 1 = 0 := by rw [hy_coord hw', h1]; simp
        have hw'0 : 1 ≤ w' 0 := by
          rcases nonClosedDomMap_mem_elim hw' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hge⟩
          · simp [nonClosedDomStep₀]
          · simp [nonClosedDomStep₁]
          · simp [h1] at hge; norm_num at hge
        simp only [nonClosedDomLyapunov, h1, hw'1, true_and, not_lt.mpr hw0_ge, not_lt.mpr hw'0,
          ↓reduceIte, le_rfl]
      · have hw'1 : w' 1 = w 1 / (1 + |w 1|) := hy_coord hw'
        have hw'1_ne : w' 1 ≠ 0 := by rw [hw'1]; positivity
        have hsq_le : w' 1 ^ 2 ≤ w 1 ^ 2 := by
          rw [hw'1, div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith [abs_nonneg (w 1)])
        simp only [nonClosedDomLyapunov, hw_top, hw'1_ne, false_and, ↓reduceIte,
          EReal.coe_le_coe_iff]
        exact hsq_le
  rw [isLyapunovFun_iff]
  refine ⟨hne_bot, hcont, ⟨0, fun w ↦ ?_⟩, hle, fun w heq ↦ ?_⟩
  · by_cases hw : w 1 = 0 ∧ w 0 < 1
    · simp [nonClosedDomLyapunov, hw]
    · simp only [nonClosedDomLyapunov, hw, ↓reduceIte]; exact EReal.coe_nonneg.mpr (sq_nonneg _)
  · by_cases hw1 : w 1 = 0
    · by_cases hw0 : w 0 < 1
      · have hsup_le : (⨆ w' ∈ nonClosedDomMap w, nonClosedDomLyapunov w') ≤ 0 := by
          refine iSup₂_le fun w' hw' ↦ ?_
          have hw'1 : w' 1 = 0 := by rw [hy_coord hw', hw1]; simp
          have hw'0 : 1 ≤ w' 0 := by
            rcases nonClosedDomMap_mem_elim hw' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hge⟩
            · simp [nonClosedDomStep₀]
            · simp [nonClosedDomStep₁]
            · simp [hw1] at hge; norm_num at hge
          simp only [nonClosedDomLyapunov, hw'1, true_and, not_lt.mpr hw'0, ↓reduceIte]; norm_num
        have hVw : nonClosedDomLyapunov w = ⊤ := by simp [nonClosedDomLyapunov, hw1, hw0]
        have htop : (⊤ : EReal) ≤ 0 := by rw [← hVw, ← heq]; exact hsup_le
        exact absurd htop (not_le_of_gt (EReal.coe_lt_top 0))
      · push Not at hw0
        have hfix : nonClosedDomStep₀ w = w := by
          ext i; fin_cases i
          · simp [nonClosedDomStep₀, max_eq_right hw0]
          · simp [nonClosedDomStep₀, hw1]
        rw [mem_fixedPoints_iff]; refine Or.inl (Or.inl ?_)
        simp only [hw1, ↓reduceIte, Set.mem_singleton_iff]; exact hfix.symm
    · have hw'1_ne : w 1 / (1 + |w 1|) ≠ 0 := div_ne_zero hw1 (by positivity)
      have hsq_lt : (w 1 / (1 + |w 1|)) ^ 2 < w 1 ^ 2 := by
        rw [div_pow]; exact div_lt_self (sq_pos_of_ne_zero hw1) (by nlinarith [abs_pos.mpr hw1])
      have hle_sup : (⨆ y ∈ nonClosedDomMap w, nonClosedDomLyapunov y) ≤
          (((w 1 / (1 + |w 1|)) ^ 2 : ℝ) : EReal) := iSup₂_le fun y hy ↦ by
        have hy1 : y 1 = w 1 / (1 + |w 1|) := hy_coord hy
        simp only [nonClosedDomLyapunov, hy1, hw'1_ne, false_and, ↓reduceIte, le_rfl]
      have hVw : nonClosedDomLyapunov w = ((w 1 ^ 2 : ℝ) : EReal) := by
        simp [nonClosedDomLyapunov, hw1]
      exact absurd heq (hle_sup.trans_lt (hVw ▸ EReal.coe_lt_coe_iff.mpr hsq_lt)).ne

/-- Sharpness of lower semicontinuity in `isFixedPtSeq_cluster_mem_fixedPoints`: without
`LowerSemicontinuous V` (or closed effective domain), `IsLyapunovFun T V` and `V (w 0) ≠ ⊤` do
not prevent a cluster point `wStar` with `V wStar = ⊤` from lying outside `fixedPoints T`. -/
theorem not_forall_isFixedPtSeq_cluster_mem_fixedPoints_without_lsc :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (V : EuclideanSpace ℝ (Fin 2) → EReal) (w : ℕ → EuclideanSpace ℝ (Fin 2))
      (wStar : EuclideanSpace ℝ (Fin 2)),
      IsUnionUsc T ∧ IsLyapunovFun T V ∧ IsFixedPtSeq T w ∧ V (w 0) ≠ ⊤ ∧
        MapClusterPt wStar atTop w ∧ wStar ∉ fixedPoints T := by
  refine ⟨nonClosedDomMap, nonClosedDomLyapunov, nonClosedDomSeq, 0, isUnionUsc_nonClosedDomMap,
    isLyapunovFun_nonClosedDomLyapunov, isFixedPtSeq_iff.mpr fun k ↦ ?_,
    by simp [nonClosedDomLyapunov, nonClosedDomSeq], ?_, ?_⟩
  · dsimp [nonClosedDomSeq]; split_ifs with h
    · exact Or.inl (Or.inr (by simp [h]))
    · exact Or.inr (by simp [le_of_not_ge h])
  · let x : ℕ → ℝ := fun k ↦ (nonClosedDomSeq k) 0
    let y : ℕ → ℝ := fun k ↦ (nonClosedDomSeq k) 1
    have hy_eq : ∀ k, y k = 1 / ((k : ℝ) + 2) := fun k ↦ by
      induction k with
      | zero => simp [y, nonClosedDomSeq]
      | succ k ih =>
        have hy_step : y (k + 1) = y k / (1 + |y k|) := by
          dsimp [y, nonClosedDomSeq]; split_ifs <;> simp [nonClosedDomStep₁, nonClosedDomStep₂]
        rw [hy_step, ih, abs_of_pos (by positivity)]; push_cast; field_simp; ring
    have hy_pos : ∀ k, 0 < y k := fun k ↦ by rw [hy_eq k]; positivity
    have hy_lim : Tendsto y atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        rw [hy_eq k]; simp; ring_nf
    have hfreq_reset : ∃ᶠ k in atTop, x (k + 1) = 0 := by
      rw [Filter.frequently_atTop]; intro N; by_contra hno; push Not at hno
      have hle2 : ∀ k ≥ N, x k * |y k| ≤ 2 := fun k hk ↦ by
        by_contra hgt; apply hno k hk
        dsimp [x, nonClosedDomSeq]; split_ifs with hcond
        · exact (hgt hcond).elim
        · simp [nonClosedDomStep₂]
      have hx_add : ∀ m : ℕ, 3 * (m : ℝ) ≤ x (N + m) := fun m ↦ by
        induction m with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          cases N with
          | zero => simp [x, nonClosedDomSeq]
          | succ n =>
            dsimp [x, nonClosedDomSeq]; split_ifs <;> simp [nonClosedDomStep₁, nonClosedDomStep₂]
        | succ m ih =>
          have hstep_le := hle2 (N + m) (Nat.le_add_right N m)
          rw [← add_assoc]
          have hnext : x (N + m + 1) = max 1 (x (N + m) + 3) := by
            dsimp [x, nonClosedDomSeq]; split_ifs with hcond
            · rfl
            · exact (hcond hstep_le).elim
          rw [hnext, Nat.cast_add, Nat.cast_one]
          exact le_trans (by linarith) (le_max_right 1 (x (N + m) + 3))
      let m : ℕ := 3 * N + 10
      have hle_m := hle2 (N + m) (Nat.le_add_right N m)
      rw [abs_of_pos (hy_pos (N + m)), hy_eq (N + m)] at hle_m
      have hmul : (3 * (m : ℝ)) * (1 / (((N + m : ℕ) : ℝ) + 2)) ≤ 2 :=
        (mul_le_mul_of_nonneg_right (hx_add m) (by positivity)).trans hle_m
      rw [mul_one_div, div_le_iff₀ (by positivity)] at hmul
      have hcast : ((N + m : ℕ) : ℝ) = (N : ℝ) + (3 * (N : ℝ) + 10) := by push_cast [m]; ring
      have hm_cast : (m : ℝ) = 3 * (N : ℝ) + 10 := by push_cast [m]; ring
      rw [hcast, hm_cast] at hmul; linarith
    rw [mapClusterPt_iff_frequently]; intro U hU
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hy_lim) ε hε
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨k, hk_ge, hk_eq⟩ := (Filter.frequently_atTop.mp hfreq_reset) (max N K)
    refine ⟨k + 1, by omega, hε_sub ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖nonClosedDomSeq (k + 1)‖ = y (k + 1) := by
      have hcoord0 : (nonClosedDomSeq (k + 1)).ofLp 0 = 0 := hk_eq
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, hcoord0, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact Real.sqrt_sq (hy_pos (k + 1)).le
    rw [hnorm]; simpa [Real.dist_eq, abs_of_pos (hy_pos (k + 1))] using hK (k + 1) (by omega)
  · rw [mem_fixedPoints_iff]; intro h0
    have hcoord0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hcoord1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rcases h0 with (h | h) | h <;> split_ifs at h with hc
    · have h0' :=
        congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (Set.mem_singleton_iff.mp h)
      simp [nonClosedDomStep₀] at h0'
    · exact hc rfl
    · have h0' :=
        congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (Set.mem_singleton_iff.mp h)
      simp [nonClosedDomStep₁] at h0'
    · simp at h
    · simp only [hcoord0, hcoord1, abs_zero, mul_zero] at hc; norm_num at hc
    · simp at h

end Witnesses

end SetValuedMap
