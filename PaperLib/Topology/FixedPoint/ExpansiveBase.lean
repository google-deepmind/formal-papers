module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Popescu Cauchy Extraction, Regular Ordered Spaces, and Jleli–Samet $\Theta$ Functions

This module develops foundational order-topological and control-function tools for expansive
fixed-point theory: Popescu's non-Cauchy subsequence extraction and right-limit power contradiction
lemma, regular ordered topological spaces (`IsRegularOrderedSpace`) with non-regular witness, and
the Jleli–Samet $\Theta$ control function class (`IsJleliSametTheta`) with positive/negative
models and polynomial lower bounds near $0^+$.

## Main declarations

- `exists_subseq_gt_dist_tendsto_of_not_cauchySeq`, `not_monotoneOn_rpow_of_tendsto_gt`:
  Popescu's strict non-Cauchy subsequence extraction and right-limit power contradiction lemma.
- `IsRegularOrderedSpace`, `IsRegularOrderedSpace.of_orderClosedTopology`,
  `exists_not_isRegularOrderedSpace_Icc`: regular ordered spaces, instance from
  `OrderClosedTopology`, and non-regular partial-order witness on $[0, 1]$.
- `IsJleliSametTheta`, `isJleliSametTheta_exp_sqrt`, `not_isJleliSametTheta_exp`,
  `IsJleliSametTheta.exists_lower_poly_bound`: Jleli–Samet $\Theta$ control functions, positive
  model $e^{\sqrt{t}}$, negative witness $e^t$, and polynomial lower bound near $0^+$.

## References

* Ovidiu Popescu, Cristina Maria Pacurar, *Some remarks on expansive mappings in metric spaces*,
  arXiv:2307.04524 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PopescuExtraction

open Set Filter
open scoped Topology

/-- Popescu's non-Cauchy subsequence extraction on a pseudometric space: if
$d(x_n, x_{n+1}) \to 0$ and $(x_n)$ is not Cauchy, there exist $\varepsilon > 0$ and index
sequences $(m_k), (n_k)$ with $k \le m_k < n_k$ such that both $d(x_{m_k}, x_{n_k})$ and
$d(x_{m_k+1}, x_{n_k+1})$ lie strictly above $\varepsilon$ and converge to $\varepsilon$. -/
theorem exists_subseq_gt_dist_tendsto_of_not_cauchySeq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k ≤ m k ∧ m k < n k) ∧
      (∀ k, ε < dist (x (m k)) (x (n k))) ∧
      (∀ k, ε < dist (x (m k + 1)) (x (n k + 1))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε₀, hε₀, hbad⟩ := hcauchy
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hex : ∀ k : ℕ, ∃ m n : ℕ, (k ≤ m ∧ m < n) ∧
      ε < dist (x m) (x n) ∧ ε < dist (x (m + 1)) (x (n + 1)) ∧
      dist (x m) (x n) < ε + 3 / ((k : ℝ) + 1) ∧
      dist (x (m + 1)) (x (n + 1)) < ε + 3 / ((k : ℝ) + 1) := fun k ↦ by
    let δ : ℝ := min (ε / 4) (1 / ((k : ℝ) + 1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
    have hδ_inv : δ ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hstep δ hδ
    let N₀ : ℕ := max k N₁
    have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < δ := fun j hj ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₁ j (le_trans (le_max_right k N₁) hj)
    obtain ⟨a, ha, b, hb, hab⟩ := hbad N₀
    have hab_ne : a ≠ b := by rintro rfl; rw [dist_self] at hab; linarith
    let m : ℕ := min a b
    let p : ℕ := max a b
    have hm_ge : N₀ ≤ m := le_min ha hb
    have hmp : m < p := min_lt_max.mpr hab_ne
    have hdist_mp : ε₀ ≤ dist (x m) (x p) := by
      rcases le_total a b with hle | hle
      · simpa [m, p, min_eq_left hle, max_eq_right hle] using hab
      · simpa [m, p, min_eq_right hle, max_eq_left hle, dist_comm] using hab
    let P : ℕ → Prop :=
      fun j ↦ ε < min (dist (x m) (x (m + j))) (dist (x (m + 1)) (x (m + j + 1)))
    have hP0 : ¬ P 0 := by
      simp only [P, Nat.add_zero, lt_min_iff, dist_self, not_and]; intro; linarith
    have hP_pm : P (p - m) := by
      have hm_add : m + (p - m) = p := Nat.add_sub_of_le hmp.le
      have hm_step : dist (x m) (x (m + 1)) < δ := hstep_lt m hm_ge
      have hp_step : dist (x (p + 1)) (x p) < δ := by
        rw [dist_comm]; exact hstep_lt p (le_trans hm_ge hmp.le)
      have htri : dist (x m) (x p) ≤
          dist (x m) (x (m + 1)) + dist (x (m + 1)) (x (p + 1)) + dist (x (p + 1)) (x p) := by
        have h1 := dist_triangle (x m) (x (m + 1)) (x p)
        have h2 := dist_triangle (x (m + 1)) (x (p + 1)) (x p)
        linarith
      dsimp only [P]
      rw [hm_add, lt_min_iff]
      exact ⟨by dsimp only [ε] at *; linarith, by dsimp only [ε] at *; linarith⟩
    let j : ℕ := Nat.find ⟨p - m, hP_pm⟩
    have hj : P j := Nat.find_spec ⟨p - m, hP_pm⟩
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hP0 (hj0 ▸ hj)
    have hj_prev : ¬ P (j - 1) := Nat.find_min ⟨p - m, hP_pm⟩ (Nat.sub_lt hj_pos zero_lt_one)
    let n : ℕ := m + j
    have hn_eq : m + (j - 1) + 1 = n := by omega
    have hmn_lt : m < n := by omega
    have hsm : dist (x m) (x (m + 1)) < δ := hstep_lt m hm_ge
    have hsn : dist (x n) (x (n + 1)) < δ := hstep_lt n (le_trans hm_ge hmn_lt.le)
    have hsprev : dist (x (m + (j - 1))) (x n) < δ := by
      simpa only [hn_eq] using hstep_lt (m + (j - 1)) (by omega)
    have hup : dist (x m) (x n) < ε + 3 * δ ∧ dist (x (m + 1)) (x (n + 1)) < ε + 3 * δ := by
      simp only [P, hn_eq, lt_min_iff, not_and_or, not_lt] at hj_prev
      rcases hj_prev with hle1 | hle2
      · have htri1 := dist_triangle (x m) (x (m + (j - 1))) (x n)
        have htri2 : dist (x (m + 1)) (x (n + 1)) ≤
            dist (x (m + 1)) (x m) + dist (x m) (x n) + dist (x n) (x (n + 1)) := by
          have h1 := dist_triangle (x (m + 1)) (x m) (x (n + 1))
          have h2 := dist_triangle (x m) (x n) (x (n + 1))
          linarith
        rw [dist_comm (x (m + 1)) (x m)] at htri2
        exact ⟨by linarith, by linarith⟩
      · have htri1 := dist_triangle (x m) (x (m + 1)) (x n)
        have htri2 := dist_triangle (x (m + 1)) (x n) (x (n + 1))
        exact ⟨by linarith, by linarith⟩
    have h3 : 3 * δ ≤ 3 / ((k : ℝ) + 1) := by
      calc 3 * δ ≤ 3 * (1 / ((k : ℝ) + 1)) := by linarith
        _ = 3 / ((k : ℝ) + 1) := by ring
    exact ⟨m, n, ⟨le_trans (le_max_left k N₁) hm_ge, hmn_lt⟩, (lt_min_iff.mp hj).1,
      (lt_min_iff.mp hj).2, by linarith [hup.1], by linarith [hup.2]⟩
  choose m n hmn hgt1 hgt2 hlt1 hlt2 using hex
  have htend_up : Tendsto (fun k : ℕ ↦ ε + 3 / ((k : ℝ) + 1)) atTop (nhds ε) := by
    have hzero : Tendsto (fun k : ℕ ↦ (3 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := ε)).add hzero
  exact ⟨ε, hε, m, n, hmn, hgt1, hgt2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up
      (fun k ↦ (hgt1 k).le) (fun k ↦ (hlt1 k).le),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up
      (fun k ↦ (hgt2 k).le) (fun k ↦ (hlt2 k).le)⟩

/-- Monotonicity and strict $> 1$ positivity on $(0, \infty)$ forbid $(\varphi(v_k))^\eta \le
\varphi(u_k)$ when $u_k, v_k$ approach $\varepsilon > 0$ from strictly above and $\eta > 1$. -/
theorem not_monotoneOn_rpow_of_tendsto_gt {φ : ℝ → ℝ} {η ε : ℝ} {u v : ℕ → ℝ}
    (hmono : MonotoneOn φ (Ioi 0)) (hgt : ∀ t > 0, 1 < φ t) (hη : 1 < η) (hε : 0 < ε)
    (hu_gt : ∀ k, ε < u k) (hv_gt : ∀ k, ε < v k)
    (hu_tend : Tendsto u atTop (nhds ε)) (hv_tend : Tendsto v atTop (nhds ε)) :
    ¬ ∀ k, (φ (v k)) ^ η ≤ φ (u k) := by
  intro hineq
  let S : Set ℝ := φ '' Ioi ε
  have hS_ne : S.Nonempty := ⟨φ (u 0), mem_image_of_mem φ (hu_gt 0)⟩
  have hS_bdd : BddBelow S := ⟨φ ε, fun y ⟨t, ht, hy⟩ ↦
    hy ▸ hmono (mem_Ioi.mpr hε) (mem_Ioi.mpr (lt_trans hε (mem_Ioi.mp ht))) (le_of_lt ht)⟩
  let L : ℝ := sInf S
  have hL_ge : φ ε ≤ L := le_csInf hS_ne fun y ⟨t, ht, hy⟩ ↦
    hy ▸ hmono (mem_Ioi.mpr hε) (mem_Ioi.mpr (lt_trans hε (mem_Ioi.mp ht))) (le_of_lt ht)
  have hL_one : 1 < L := lt_of_lt_of_le (hgt ε hε) hL_ge
  have hlim : ∀ {w : ℕ → ℝ}, (∀ k, ε < w k) → Tendsto w atTop (nhds ε) →
      Tendsto (fun k ↦ φ (w k)) atTop (nhds L) := fun {w} hw_gt hw_tend ↦ by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun k ↦
      lt_of_lt_of_le ha (csInf_le hS_bdd (mem_image_of_mem φ (hw_gt k))), fun b hb ↦ ?_⟩
    obtain ⟨y, ⟨t, ht, rfl⟩, hyt⟩ := exists_lt_of_csInf_lt hS_ne hb
    filter_upwards [hw_tend.eventually (gt_mem_nhds (mem_Ioi.mp ht))] with k hwt
    exact lt_of_le_of_lt (hmono (lt_trans hε (hw_gt k)) (lt_trans hε ht) hwt.le) hyt
  have hv_pow : Tendsto (fun k ↦ (φ (v k)) ^ η) atTop (nhds (L ^ η)) :=
    (Real.continuousAt_rpow_const L η (Or.inl (by linarith))).tendsto.comp (hlim hv_gt hv_tend)
  have hle_lim : L ^ η ≤ L := le_of_tendsto_of_tendsto' hv_pow (hlim hu_gt hu_tend) hineq
  have hlt_lim : L < L ^ η := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hL_one hη
  linarith

/-- Sequential step-decay under a monotone power inequality on $(0, \infty)$: any positive
sequence satisfying $(\varphi(d_{n+1}))^\eta \le \varphi(d_n)$ is strictly decreasing and converges
to $0$. -/
theorem tendsto_zero_of_strictAnti_rpow_le {φ : ℝ → ℝ} {η : ℝ}
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_step : ∀ n, (φ (d (n + 1))) ^ η ≤ φ (d n)) :
    (∀ n, d (n + 1) < d n) ∧ Tendsto d atTop (nhds 0) := by
  have hd_lt : ∀ n, d (n + 1) < d n := fun n ↦ by
    by_contra hle; push Not at hle
    have hphi_le : φ (d n) ≤ φ (d (n + 1)) := hφ_mono (hd_pos n) (hd_pos (n + 1)) hle
    have hpow_lt : φ (d (n + 1)) < (φ (d (n + 1))) ^ η := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (hφ_gt _ (hd_pos (n + 1))) hη
    linarith [hd_step n]
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ (hd_lt n).le
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hd_pos n).le⟩
  let L : ℝ := ⨅ n, d n
  have htend : Tendsto d atTop (nhds L) := tendsto_atTop_ciInf hd_anti hbdd
  rcases eq_or_lt_of_le (le_ciInf fun n ↦ (hd_pos n).le) with hL0 | hL_pos
  · exact ⟨hd_lt, hL0 ▸ htend⟩
  · exfalso
    have hL_lt : ∀ n, L < d n := fun n ↦ lt_of_le_of_lt (ciInf_le hbdd (n + 1)) (hd_lt n)
    exact not_monotoneOn_rpow_of_tendsto_gt hφ_mono hφ_gt hη hL_pos hL_lt
      (fun n ↦ hL_lt (n + 1)) htend ((tendsto_add_atTop_iff_nat 1).mpr htend) hd_step

/-- Monotone-function power-inequality Cauchy criterion when consecutive step lengths converge to
$0$. -/
theorem cauchySeq_of_tendsto_zero_of_monotoneOn_rpow_le {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {η : ℝ} (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0))
    (hη : 1 < η) {y : ℕ → X} (hstep_tend : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0))
    (hpair : ∀ m n, m < n → 0 < dist (y m) (y n) → 0 < dist (y (m + 1)) (y (n + 1)) →
      (φ (dist (y (m + 1)) (y (n + 1)))) ^ η ≤ φ (dist (y m) (y n))) :
    CauchySeq y := by
  by_contra hnot
  obtain ⟨ε, hε, m, n, hmn, hgt1, hgt2, ht1, ht2⟩ :=
    exists_subseq_gt_dist_tendsto_of_not_cauchySeq hstep_tend hnot
  exact not_monotoneOn_rpow_of_tendsto_gt hφ_mono hφ_gt hη hε hgt1 hgt2 ht1 ht2 fun k ↦
    hpair (m k) (n k) (hmn k).2 (lt_trans hε (hgt1 k)) (lt_trans hε (hgt2 k))

/-- Monotone-function power-inequality Cauchy criterion on a pseudometric space with strictly
positive consecutive steps. -/
theorem cauchySeq_of_monotoneOn_rpow_le {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {η : ℝ} (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0))
    (hη : 1 < η) {y : ℕ → X} (hstep_pos : ∀ n, 0 < dist (y n) (y (n + 1)))
    (hpair : ∀ m n, m < n → 0 < dist (y m) (y n) → 0 < dist (y (m + 1)) (y (n + 1)) →
      (φ (dist (y (m + 1)) (y (n + 1)))) ^ η ≤ φ (dist (y m) (y n))) :
    CauchySeq y :=
  cauchySeq_of_tendsto_zero_of_monotoneOn_rpow_le hφ_gt hφ_mono hη
    (tendsto_zero_of_strictAnti_rpow_le hφ_gt hφ_mono hη hstep_pos fun n ↦
      hpair n (n + 1) (Nat.lt_succ_self n) (hstep_pos n) (hstep_pos (n + 1))).2 hpair

end PopescuExtraction

section RegularOrderedSpace

open Filter Set
open scoped Topology

/-- An ordered topological space is *regularly ordered* if every monotone sequence converging to a
limit is bounded above by that limit: $x_n \to a$ with $(x_n)$ monotone implies $x_n \le a$ for
all $n$. -/
class IsRegularOrderedSpace (X : Type*) [TopologicalSpace X] [Preorder X] : Prop where
  /-- Every term of a monotone convergent sequence is bounded above by the limit. -/
  le_of_monotone_tendsto :
    ∀ {x : ℕ → X} {a : X}, Monotone x → Tendsto x atTop (nhds a) → ∀ n, x n ≤ a

/-- Characterization of `IsRegularOrderedSpace X`: every monotone convergent sequence in `X` is
bounded above by its limit. -/
@[grind =]
lemma isRegularOrderedSpace_iff (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsRegularOrderedSpace X ↔
      ∀ {x : ℕ → X} {a : X}, Monotone x → Tendsto x atTop (nhds a) → ∀ n, x n ≤ a :=
  ⟨fun h ↦ h.le_of_monotone_tendsto, fun h ↦ ⟨h⟩⟩

/-- Definitional equality unfolding `IsRegularOrderedSpace X` to its monotone-limit upper bound
property. -/
lemma isRegularOrderedSpace_def (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsRegularOrderedSpace X =
      ∀ {x : ℕ → X} {a : X}, Monotone x → Tendsto x atTop (nhds a) → ∀ n, x n ≤ a :=
  propext (isRegularOrderedSpace_iff X)

/-- Every ordered topological space with `[OrderClosedTopology X]` is a regular ordered space. -/
instance (priority := 100) IsRegularOrderedSpace.of_orderClosedTopology
    (X : Type*) [TopologicalSpace X] [Preorder X] [OrderClosedTopology X] :
    IsRegularOrderedSpace X where
  le_of_monotone_tendsto {_ _} hmono htend n :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨n, fun _ hk ↦ hmono hk⟩)

/-- Non-vacuity witness: $\mathbb{R}$ with its standard order and topology is a regular ordered
space. -/
theorem isRegularOrderedSpace_real : IsRegularOrderedSpace ℝ := inferInstance

/-- Non-regular witness on $[0, 1]$ with the Euclidean topology and the partial order
$x \preceq y \iff x = y \lor (x \le y \land y < 1)$. -/
theorem exists_not_isRegularOrderedSpace_Icc :
    ∃ po : PartialOrder (Icc (0 : ℝ) 1),
      ¬ @IsRegularOrderedSpace (Icc (0 : ℝ) 1) _ po.toPreorder := by
  let po : PartialOrder (Icc (0 : ℝ) 1) :=
    { le := fun x y ↦ x = y ∨ ((x : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < 1)
      lt := fun x y ↦ (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < 1
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | ⟨h1, h2⟩
        · exact hyz
        · rcases hyz with rfl | ⟨h3, h4⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1.trans h3, h4⟩
      lt_iff_le_not_ge := fun x y ↦ by
        constructor
        · rintro ⟨hxy, hy⟩
          refine ⟨Or.inr ⟨hxy.le, hy⟩, fun hyx ↦ ?_⟩
          rcases hyx with rfl | ⟨h1, _⟩
          · exact lt_irrefl _ hxy
          · linarith
        · rintro ⟨hxy, hyx⟩
          rcases hxy with rfl | ⟨h1, h2⟩
          · exact False.elim (hyx (Or.inl rfl))
          · exact ⟨lt_of_le_of_ne h1 fun heq ↦ hyx (Or.inl (Subtype.ext heq.symm)), h2⟩
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | ⟨h1, _⟩
        · rfl
        · rcases hyx with rfl | ⟨h3, _⟩
          · rfl
          · exact Subtype.ext (le_antisymm h1 h3) }
  refine ⟨po, fun hreg ↦ ?_⟩
  let x : ℕ → Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      exact ⟨by rw [sub_nonneg]; exact (div_le_one hpos).mpr (by linarith),
        sub_le_self 1 (by positivity)⟩⟩
  have hmono : @Monotone ℕ (Icc (0 : ℝ) 1) _ po.toPreorder x := by
    refine @monotone_nat_of_le_succ (Icc (0 : ℝ) 1) po.toPreorder x fun n ↦ ?_
    right
    have h1 : (n : ℝ) + 2 < ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨sub_le_sub_left (one_div_le_one_div_of_le hpos h1.le) 1, ?_⟩
    change (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1
    have hd : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 2) := by positivity
    linarith
  let one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have htend : Tendsto x atTop (nhds one) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have hcomp :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using hcomp
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hle :=
    @IsRegularOrderedSpace.le_of_monotone_tendsto _ _ po.toPreorder hreg x one hmono htend 0
  rcases hle with h0eq | ⟨_, hlt1⟩
  · have hv := congrArg Subtype.val h0eq
    norm_num [x, one] at hv
  · exact lt_irrefl (1 : ℝ) hlt1

end RegularOrderedSpace

section JleliSametTheta

open Set Filter

variable {θ : ℝ → ℝ}

/-- Jleli–Samet $\Theta$ control function class on $(0, \infty)$. -/
def IsJleliSametTheta (θ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 1 < θ t) ∧ MonotoneOn θ (Ioi 0) ∧
    (∀ u : ℕ → ℝ, (∀ n, 0 < u n) →
      (Tendsto (fun n ↦ θ (u n)) atTop (nhds 1) ↔ Tendsto u atTop (nhds 0))) ∧
    (∃ r ∈ Ioo (0 : ℝ) 1,
      (∃ l > 0, Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds l)) ∨
        Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) atTop)

/-- Definitional equality expanding `IsJleliSametTheta θ` into its four defining conditions on
$(0, \infty)$. -/
lemma isJleliSametTheta_def (θ : ℝ → ℝ) :
    IsJleliSametTheta θ =
      ((∀ t > 0, 1 < θ t) ∧ MonotoneOn θ (Ioi 0) ∧
        (∀ u : ℕ → ℝ, (∀ n, 0 < u n) →
          (Tendsto (fun n ↦ θ (u n)) atTop (nhds 1) ↔ Tendsto u atTop (nhds 0))) ∧
        (∃ r ∈ Ioo (0 : ℝ) 1,
          (∃ l > 0, Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds l)) ∨
            Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) atTop)) := rfl

/-- Equivalence characterization of `IsJleliSametTheta θ` via values $> 1$, monotonicity,
sequential convergence at $0^+$, and power-law growth near $0^+$. -/
@[grind =]
lemma isJleliSametTheta_iff :
    IsJleliSametTheta θ ↔
      (∀ t > 0, 1 < θ t) ∧ MonotoneOn θ (Ioi 0) ∧
        (∀ u : ℕ → ℝ, (∀ n, 0 < u n) →
          (Tendsto (fun n ↦ θ (u n)) atTop (nhds 1) ↔ Tendsto u atTop (nhds 0))) ∧
        (∃ r ∈ Ioo (0 : ℝ) 1,
          (∃ l > 0, Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds l)) ∨
            Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) atTop) := Iff.rfl

/-- Any Jleli–Samet $\Theta$ function satisfies $1 < \theta(t)$ for all $t > 0$. -/
lemma IsJleliSametTheta.one_lt (hθ : IsJleliSametTheta θ) {t : ℝ} (ht : 0 < t) : 1 < θ t :=
  hθ.1 t ht

/-- Any Jleli–Samet $\Theta$ function is monotone on $(0, \infty)$. -/
lemma IsJleliSametTheta.monotoneOn (hθ : IsJleliSametTheta θ) : MonotoneOn θ (Ioi 0) :=
  hθ.2.1

/-- For any positive sequence $(u_n)$ and $\theta \in \Theta$, $\theta(u_n) \to 1$ if and only
if $u_n \to 0$. -/
lemma IsJleliSametTheta.tendsto_one_iff (hθ : IsJleliSametTheta θ) {u : ℕ → ℝ}
    (hu : ∀ n, 0 < u n) :
    Tendsto (fun n ↦ θ (u n)) atTop (nhds 1) ↔ Tendsto u atTop (nhds 0) :=
  hθ.2.2.1 u hu

/-- Every Jleli–Samet $\Theta$ function admits $r \in (0, 1)$ such that $(\theta(t) - 1) / t^r$
has a positive finite limit or tends to $\infty$ as $t \to 0^+$. -/
lemma IsJleliSametTheta.exists_rpow_sub_one_div_tendsto (hθ : IsJleliSametTheta θ) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      (∃ l > 0, Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds l)) ∨
        Tendsto (fun t : ℝ ↦ (θ t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) atTop :=
  hθ.2.2.2

/-- Polynomial lower bound near $0^+$ for any Jleli–Samet function $\theta \in \Theta$: there exist
$r \in (0, 1)$, $c > 0$, and $\delta > 0$ such that $c t^r \le \theta(t) - 1$ on $(0, \delta)$. -/
theorem IsJleliSametTheta.exists_lower_poly_bound (hθ : IsJleliSametTheta θ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ t ∈ Ioo (0 : ℝ) δ, c * t ^ r ≤ θ t - 1 := by
  obtain ⟨r, hr, hlim⟩ := hθ.exists_rpow_sub_one_div_tendsto
  rcases hlim with ⟨l, hl, htl⟩ | htop
  · have hev : {t : ℝ | l / 2 ≤ (θ t - 1) / t ^ r} ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      htl.eventually (le_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨r, hr, l / 2, half_pos hl, δ, hδ, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball 0 δ ∩ Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 r)).mp (hsub hmem)
  · have hev : {t : ℝ | (1 : ℝ) ≤ (θ t - 1) / t ^ r} ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      htop.eventually (eventually_ge_atTop 1)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨r, hr, 1, zero_lt_one, δ, hδ, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball 0 δ ∩ Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 r)).mp (hsub hmem)

/-- `IsJleliSametTheta` is preserved under pointwise equality on $(0, \infty)$. -/
theorem IsJleliSametTheta.congr {θ₁ θ₂ : ℝ → ℝ} (hθ : IsJleliSametTheta θ₁)
    (heq : EqOn θ₁ θ₂ (Ioi 0)) : IsJleliSametTheta θ₂ := by
  refine ⟨fun t ht ↦ heq ht ▸ hθ.1 t ht, hθ.2.1.congr heq, fun u hu ↦ ?_, ?_⟩
  · have hseq : (fun n ↦ θ₂ (u n)) = fun n ↦ θ₁ (u n) := funext fun n ↦ (heq (hu n)).symm
    rw [hseq]; exact hθ.2.2.1 u hu
  · obtain ⟨r, hr, hlim⟩ := hθ.2.2.2
    have hev : (fun t : ℝ ↦ (θ₁ t - 1) / t ^ r) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun t : ℝ ↦ (θ₂ t - 1) / t ^ r := by
      filter_upwards [self_mem_nhdsWithin] with t ht; rw [heq ht]
    refine ⟨r, hr, ?_⟩
    rcases hlim with ⟨l, hl, htl⟩ | htop
    · exact Or.inl ⟨l, hl, htl.congr' hev⟩
    · exact Or.inr (htop.congr' hev)

/-- Equivalence of `IsJleliSametTheta` for two functions agreeing on $(0, \infty)$. -/
theorem isJleliSametTheta_congr {θ₁ θ₂ : ℝ → ℝ} (heq : EqOn θ₁ θ₂ (Ioi 0)) :
    IsJleliSametTheta θ₁ ↔ IsJleliSametTheta θ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

private lemma tendsto_exp_sub_one_div_nhdsWithin_zero :
    Tendsto (fun s : ℝ ↦ (Real.exp s - 1) / s) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hd := (Real.hasDerivAt_exp (0 : ℝ)).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] at hd
  exact hd.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)

/-- Canonical Jleli–Samet $\Theta$ model $\theta(t) = e^{\sqrt{t}}$. -/
theorem isJleliSametTheta_exp_sqrt : IsJleliSametTheta (fun t ↦ Real.exp (Real.sqrt t)) := by
  refine ⟨fun t ht ↦ Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr ht),
    Real.exp_monotone.comp_monotoneOn (Real.sqrt_monotone.monotoneOn _),
    fun u hu ↦ ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl ⟨1, zero_lt_one, ?_⟩⟩⟩
  · have hlog :
        Tendsto (fun n ↦ Real.log (Real.exp (Real.sqrt (u n)))) atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simp only [Real.log_exp, Real.log_one] at hlog
    have hsq : Tendsto (fun n ↦ (Real.sqrt (u n)) ^ 2) atTop (nhds ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp hlog
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      hsq.congr' (Eventually.of_forall fun n ↦ Real.sq_sqrt (hu n).le)
  · have hc : Continuous (fun t : ℝ ↦ Real.exp (Real.sqrt t)) :=
      Real.continuous_exp.comp Real.continuous_sqrt
    have ht := (hc.tendsto 0).comp h0
    simpa only [Function.comp_def, Real.sqrt_zero, Real.exp_zero] using ht
  · have hsqrt : Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.mpr ht
    refine (tendsto_exp_sub_one_div_nhdsWithin_zero.comp hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply, Real.sqrt_eq_rpow]

/-- `Real.exp` fails `IsJleliSametTheta` because $(\exp(t) - 1) / t^r \to 0$ as $t \to 0^+$. -/
theorem not_isJleliSametTheta_exp : ¬ IsJleliSametTheta Real.exp := by
  intro h
  obtain ⟨r, hr, hlim⟩ := h.exists_rpow_sub_one_div_tendsto
  have hpow : Tendsto (fun t : ℝ ↦ t ^ (1 - r)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    continuousWithinAt_id.tendsto.rpow_const_nhds_zero (sub_pos.mpr hr.2)
  have hprod : Tendsto (fun t : ℝ ↦ ((Real.exp t - 1) / t) * t ^ (1 - r))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 * 0)) :=
    tendsto_exp_sub_one_div_nhdsWithin_zero.mul hpow
  simp only [mul_zero] at hprod
  have hzero : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t ^ r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmul : t ^ r * t ^ (1 - r) = t := by
      rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
    have hp : t ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos ht (1 - r)).ne'
    calc ((Real.exp t - 1) / t) * t ^ (1 - r)
        = ((Real.exp t - 1) / (t ^ r * t ^ (1 - r))) * t ^ (1 - r) := by rw [hmul]
      _ = (Real.exp t - 1) / t ^ r := by field_simp
  rcases hlim with ⟨l, hl, htl⟩ | htop
  · linarith [tendsto_nhds_unique hzero htl]
  · exact not_tendsto_atTop_of_tendsto_nhds hzero htop

/-- The constant function $1$ does not satisfy `IsJleliSametTheta`. -/
theorem not_isJleliSametTheta_const_one : ¬ IsJleliSametTheta (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.one_lt zero_lt_one)

/-- Existence of a Jleli–Samet $\Theta$ control function. -/
theorem exists_isJleliSametTheta : ∃ θ : ℝ → ℝ, IsJleliSametTheta θ :=
  ⟨fun t ↦ Real.exp (Real.sqrt t), isJleliSametTheta_exp_sqrt⟩

/-- Existence of a real function failing `IsJleliSametTheta`. -/
theorem exists_not_isJleliSametTheta : ∃ θ : ℝ → ℝ, ¬ IsJleliSametTheta θ :=
  ⟨Real.exp, not_isJleliSametTheta_exp⟩

end JleliSametTheta
