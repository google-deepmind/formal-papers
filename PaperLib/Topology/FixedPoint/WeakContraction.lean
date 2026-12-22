module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Dynamics.FixedPoints.Topology
import PaperLib.Topology.FixedPoint.Geraghty

/-!
# Jungck Weakly Compatible Pairs, Rhoades Weak Contractions, and Beg–Abbas Common Fixed Points

This module develops Jungck's weak compatibility for pairs of self-mappings, the Alber–Guerre-
Delabrière / Rhoades control function class $\Psi$ (`IsWeakContractionFun`) with its sequence
convergence and Cauchy extraction lemmas, Rhoades's weakly contractive mappings on subsets and
global metric spaces together with Rhoades's rational non-Banach witness on $[0, \infty)$, and the
Beg–Abbas fixed-point theorem for weakly contractive and weakly compatible pairs of self-mappings.

## Main declarations

- `Function.WeaklyCompatible`, `Function.WeaklyCompatible.restrict`: Jungck's weak compatibility
  condition, symmetry, identity laws, relation to `Function.Commute`, and invariant-subset
  restriction.
- `IsWeakContractionFun`, `IsWeakContractionFun.antitone_and_tendsto_zero_of_le_sub`,
  `IsWeakContractionFun.cauchySeq_of_dist_succ_le_sub`: control functions $\psi : \mathbb{R} \to
  \mathbb{R}$ continuous, monotone, positive on $(0, \infty)$, vanishing at $0$, and diverging to
  $\infty$, with canonical models (`c * t`, `t ^ 2 / (1 + t)`) and negative witnesses (`0`, `1`,
  `min t 1`).
- `IsWeaklyContractiveOn`, `IsWeaklyContractive`, `ContractingWith.isWeaklyContractive`,
  `IsWeaklyContractive.existsUnique_fixedPt`, `IsWeaklyContractive.fixedPoint`,
  `IsWeaklyContractive.tendsto_iterate`, `IsWeaklyContractiveOn.existsUnique_fixedPt`,
  `rhoadesRationalMap`: Rhoades's weakly contractive fixed-point principle on complete metric
  spaces and complete subsets, plus the non-Banach witness $x \mapsto x / (1 + x)$ on $[0, \infty)$.
- `IsWeaklyContractiveWrt`, `IsWeaklyContractiveWrt.existsUnique_commonFixedPt`,
  `absDivDoubleMap`, `doubleAbsMap`, `exists_nontrivial_isWeaklyContractiveWrt_commonFixedPt`:
  Beg–Abbas weakly contractive pairs, existence and uniqueness of a common fixed point under weak
  compatibility and range completeness, and a concrete nontrivial non-commuting witness.

## References

* Babu G. V. R., Ratna Babu D, Alemayehu Negash, *Common Fixed Point Theorems Of Weakly
  Compatible Maps Satisfying (f,g)-Weakly Contractive Condition And Invariant Approximation
  Results*, arXiv:2510.16268 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Function

section WeaklyCompatible

/-- Two self-mappings $T, f : X \to X$ are *weakly compatible* (in the sense of Jungck) if they
commute at every coincidence point: $T x = f x$ implies $T (f x) = f (T x)$. -/
def WeaklyCompatible {X : Type*} (T f : X → X) : Prop :=
  ∀ x, T x = f x → T (f x) = f (T x)

/-- Unfolding identity for `Function.WeaklyCompatible T f`. -/
lemma weaklyCompatible_def {X : Type*} (T f : X → X) :
    WeaklyCompatible T f = ∀ x, T x = f x → T (f x) = f (T x) :=
  rfl

/-- Unfolding characterization of `Function.WeaklyCompatible T f`. -/
@[grind =]
lemma weaklyCompatible_iff {X : Type*} {T f : X → X} :
    WeaklyCompatible T f ↔ ∀ x, T x = f x → T (f x) = f (T x) :=
  Iff.rfl

/-- A weakly compatible pair commutes at any coincidence point $T x = f x$. -/
lemma WeaklyCompatible.commute_of_eq {X : Type*} {T f : X → X} (h : WeaklyCompatible T f)
    {x : X} (hx : T x = f x) : T (f x) = f (T x) :=
  h x hx

/-- Weak compatibility is symmetric in its two arguments. -/
lemma WeaklyCompatible.symm {X : Type*} {T f : X → X} (h : WeaklyCompatible T f) :
    WeaklyCompatible f T :=
  fun x hx ↦ (h x hx.symm).symm

/-- Symmetry equivalence for `Function.WeaklyCompatible`. -/
theorem weaklyCompatible_comm {X : Type*} {T f : X → X} :
    WeaklyCompatible T f ↔ WeaklyCompatible f T :=
  ⟨WeaklyCompatible.symm, WeaklyCompatible.symm⟩

/-- Every self-map is weakly compatible with itself. -/
@[simp]
theorem weaklyCompatible_self {X : Type*} (T : X → X) : WeaklyCompatible T T :=
  fun _ _ ↦ rfl

/-- The identity map is weakly compatible on the left with every self-map. -/
@[simp]
theorem weaklyCompatible_id_left {X : Type*} (T : X → X) : WeaklyCompatible id T :=
  fun _ _ ↦ rfl

/-- The identity map is weakly compatible on the right with every self-map. -/
@[simp]
theorem weaklyCompatible_id_right {X : Type*} (T : X → X) : WeaklyCompatible T id :=
  fun _ _ ↦ rfl

/-- Weak compatibility restricts to any common invariant subset. -/
theorem WeaklyCompatible.restrict {X : Type*} {T f : X → X} (h : WeaklyCompatible T f)
    {s : Set X} (hT : Set.MapsTo T s s) (hf : Set.MapsTo f s s) :
    WeaklyCompatible (hT.restrict T s s) (hf.restrict f s s) :=
  fun x hx ↦ Subtype.ext (h x.val (congr_arg Subtype.val hx))

/-- Every commuting pair of self-maps is weakly compatible. -/
theorem Commute.weaklyCompatible {X : Type*} {T f : X → X} (h : Function.Commute T f) :
    WeaklyCompatible T f :=
  fun x _ ↦ h x

/-- Weak compatibility is strictly weaker than global commutativity. -/
theorem exists_weaklyCompatible_not_commute :
    ∃ T f : ℝ → ℝ, WeaklyCompatible T f ∧ ¬ Function.Commute T f := by
  refine ⟨fun x ↦ max (x - 1) 0, fun x ↦ 2 * x, fun x hx ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : x = 0 := by
      rcases le_max_iff.mp (le_of_eq hx.symm) with _ | _
      · rcases max_cases (x - 1) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      · rcases max_cases (x - 1) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    subst hx0
    norm_num
  · have h1 := h 1
    norm_num at h1

/-- Not every pair of self-maps on $\mathbb{R}$ is weakly compatible. -/
theorem exists_not_weaklyCompatible : ∃ T f : ℝ → ℝ, ¬ WeaklyCompatible T f := by
  refine ⟨abs, fun x ↦ -x, fun h ↦ ?_⟩
  have hneg := h (-1) (by norm_num)
  norm_num at hneg

end WeaklyCompatible

end Function

section WeakContractionFun

open Set Filter
open scoped Topology

variable {ψ : ℝ → ℝ}

/-- A real function $\psi : \mathbb{R} \to \mathbb{R}$ is a *weak-contraction control function*
(class $\Psi$) if it maps $[0, \infty)$ into $[0, \infty)$, is continuous and nondecreasing on
$[0, \infty)$, satisfies $\psi(0) = 0$ and $\psi(t) > 0$ for $t > 0$, and diverges to $\infty$ as
$t \to \infty$. -/
def IsWeakContractionFun (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
    ψ 0 = 0 ∧ (∀ t > 0, 0 < ψ t) ∧ Tendsto ψ atTop atTop

/-- Unfolding identity for `IsWeakContractionFun ψ`. -/
lemma isWeakContractionFun_def (ψ : ℝ → ℝ) :
    IsWeakContractionFun ψ =
      (MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ψ 0 = 0 ∧ (∀ t > 0, 0 < ψ t) ∧ Tendsto ψ atTop atTop) :=
  rfl

/-- Unfolding characterization of `IsWeakContractionFun ψ`. -/
@[grind =]
lemma isWeakContractionFun_iff :
    IsWeakContractionFun ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ψ 0 = 0 ∧ (∀ t > 0, 0 < ψ t) ∧ Tendsto ψ atTop atTop :=
  Iff.rfl

namespace IsWeakContractionFun

/-- Every weak-contraction control function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma mapsTo (hψ : IsWeakContractionFun ψ) : MapsTo ψ (Ici 0) (Ici 0) :=
  hψ.1

/-- Every weak-contraction control function is continuous on $[0, \infty)$. -/
lemma continuousOn (hψ : IsWeakContractionFun ψ) : ContinuousOn ψ (Ici 0) :=
  hψ.2.1

/-- Every weak-contraction control function is nondecreasing on $[0, \infty)$. -/
lemma monotoneOn (hψ : IsWeakContractionFun ψ) : MonotoneOn ψ (Ici 0) :=
  hψ.2.2.1

/-- Every weak-contraction control function vanishes at $0$. -/
lemma map_zero (hψ : IsWeakContractionFun ψ) : ψ 0 = 0 :=
  hψ.2.2.2.1

/-- Every weak-contraction control function is strictly positive on $(0, \infty)$. -/
lemma map_pos (hψ : IsWeakContractionFun ψ) {t : ℝ} (ht : 0 < t) : 0 < ψ t :=
  hψ.2.2.2.2.1 t ht

/-- Every weak-contraction control function diverges to $\infty$ as $t \to \infty$. -/
lemma tendsto_atTop (hψ : IsWeakContractionFun ψ) : Tendsto ψ atTop atTop :=
  hψ.2.2.2.2.2

/-- Every weak-contraction control function is nonnegative on $[0, \infty)$. -/
lemma map_nonneg (hψ : IsWeakContractionFun ψ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t :=
  hψ.1 ht

/-- On $[0, \infty)$, a weak-contraction control function vanishes only at $0$. -/
lemma map_eq_zero_iff (hψ : IsWeakContractionFun ψ) {t : ℝ} (ht : 0 ≤ t) : ψ t = 0 ↔ t = 0 :=
  ⟨fun h ↦ ht.eq_or_lt.elim Eq.symm fun hpos ↦ absurd h (hψ.map_pos hpos).ne',
    fun h ↦ h ▸ hψ.map_zero⟩

/-- Congruence of `IsWeakContractionFun` under pointwise agreement on $[0, \infty)$. -/
theorem congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsWeakContractionFun ψ₁) (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsWeakContractionFun ψ₂ :=
  ⟨hψ.mapsTo.congr heq, hψ.continuousOn.congr heq.symm, hψ.monotoneOn.congr heq,
    (heq le_rfl).symm.trans hψ.map_zero, fun _ ht ↦ (heq (le_of_lt ht)) ▸ hψ.map_pos ht,
    hψ.tendsto_atTop.congr' (eventually_atTop.mpr ⟨0, fun _ ht ↦ heq ht⟩)⟩

/-- If a nonnegative sequence $(d_n)$ satisfies $d_{n+1} \le d_n - \psi(d_n)$ for all $n$ with
$\psi \in \Psi$, then $(d_n)$ is antitone and converges to $0$. -/
theorem antitone_and_tendsto_zero_of_le_sub (hψ : IsWeakContractionFun ψ) {d : ℕ → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hd_sub : ∀ n, d (n + 1) ≤ d n - ψ (d n)) :
    Antitone d ∧ Tendsto d atTop (𝓝 0) := by
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    have hnn : 0 ≤ ψ (d n) := hψ.map_nonneg (hd_nn n)
    linarith [hd_sub n]
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nn n⟩
  let r : ℝ := ⨅ n, d n
  have htend : Tendsto d atTop (𝓝 r) := tendsto_atTop_ciInf hd_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hd_nn
  have hψ_tend : Tendsto (fun n ↦ ψ (d n)) atTop (𝓝 (ψ r)) :=
    (hψ.continuousOn r hr_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hd_nn))
  have hdiff_tend : Tendsto (fun n ↦ d n - d (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using htend.sub ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have hψr_le : ψ r ≤ 0 :=
    le_of_tendsto_of_tendsto' hψ_tend hdiff_tend fun n ↦ by linarith [hd_sub n]
  have hψr_eq : ψ r = 0 := le_antisymm hψr_le (hψ.map_nonneg hr_nn)
  have hr0 : r = 0 := (hψ.map_eq_zero_iff hr_nn).mp hψr_eq
  exact ⟨hd_anti, hr0 ▸ htend⟩

/-- Cauchy criterion for sequences satisfying $d(z_{m+1}, z_{n+1}) \le d(z_m, z_n) -
\psi(d(z_m, z_n))$ for all $m, n \in \mathbb{N}$ with $\psi \in \Psi$. -/
theorem cauchySeq_of_dist_succ_le_sub {X : Type*} [PseudoMetricSpace X]
    (hψ : IsWeakContractionFun ψ) {z : ℕ → X}
    (hz : ∀ m n, dist (z (m + 1)) (z (n + 1)) ≤ dist (z m) (z n) - ψ (dist (z m) (z n))) :
    CauchySeq z := by
  have hstep : Tendsto (fun n ↦ dist (z n) (z (n + 1))) atTop (𝓝 0) :=
    (hψ.antitone_and_tendsto_zero_of_le_sub (fun _ ↦ dist_nonneg) fun n ↦ hz n (n + 1)).2
  by_contra hnot
  obtain ⟨ε, hε, m, n, hge, ht1, ht2⟩ := exists_subseq_dist_tendsto_of_not_cauchySeq hstep hnot
  let u : ℕ → ℝ := fun k ↦ dist (z (m k)) (z (n k))
  have hu_nn : ∀ k, u k ∈ Ici (0 : ℝ) := fun k ↦ le_trans (le_of_lt hε) (hge k)
  have hψ_tend : Tendsto (fun k ↦ ψ (u k)) atTop (𝓝 (ψ ε)) :=
    (hψ.continuousOn ε (le_of_lt hε)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1 (Eventually.of_forall hu_nn))
  have hrhs : Tendsto (fun k ↦ u k - ψ (u k)) atTop (𝓝 (ε - ψ ε)) := ht1.sub hψ_tend
  have hle_lim : ε ≤ ε - ψ ε := le_of_tendsto_of_tendsto' ht2 hrhs fun k ↦ hz (m k) (n k)
  linarith [hψ.map_pos hε]

end IsWeakContractionFun

/-- Two real functions agreeing on $[0, \infty)$ satisfy `IsWeakContractionFun` simultaneously. -/
theorem isWeakContractionFun_congr {ψ₁ ψ₂ : ℝ → ℝ} (heq : EqOn ψ₁ ψ₂ (Ici 0)) :
    IsWeakContractionFun ψ₁ ↔ IsWeakContractionFun ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- For any $c > 0$, the linear scaling function $t \mapsto c t$ belongs to $\Psi$. -/
theorem isWeakContractionFun_const_mul {c : ℝ} (hc : 0 < c) :
    IsWeakContractionFun (fun t ↦ c * t) :=
  ⟨fun _ ht ↦ mul_nonneg hc.le ht, (continuous_const.mul continuous_id).continuousOn,
    (monotone_id.const_mul hc.le).monotoneOn (Ici 0), mul_zero c, fun _ ht ↦ mul_pos hc ht,
    tendsto_id.const_mul_atTop hc⟩

/-- The rational control function $\psi(t) = t^2 / (1 + t)$ belongs to $\Psi$. -/
theorem isWeakContractionFun_sq_div_one_add :
    IsWeakContractionFun (fun t : ℝ ↦ t ^ 2 / (1 + t)) := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ by rw [mem_Ici]; positivity, ?_, ?_, by norm_num,
    fun t ht ↦ by positivity, ?_⟩
  · exact (continuousOn_pow 2).div (continuousOn_const.add continuousOn_id)
      fun t (ht : 0 ≤ t) ↦ by linarith
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hfact : 0 ≤ (y - x) * (y + x + x * y) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    linarith
  · have hhalf : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop := by
      simpa only [one_div, inv_mul_eq_div, id_eq] using
        tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have hfact : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr ht)
    linarith

/-- The constant zero function does not belong to $\Psi$. -/
theorem not_isWeakContractionFun_const_zero : ¬ IsWeakContractionFun (fun _ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.map_pos zero_lt_one)

/-- The constant function $1$ does not belong to $\Psi$. -/
theorem not_isWeakContractionFun_const_one : ¬ IsWeakContractionFun (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero h.map_zero

/-- The bounded control function $t \mapsto \min(t, 1)$ does not belong to $\Psi$ because it fails
to diverge to $\infty$. -/
theorem not_isWeakContractionFun_min_one : ¬ IsWeakContractionFun (fun t : ℝ ↦ min t 1) := by
  intro h
  obtain ⟨b, hb⟩ := eventually_atTop.mp (h.tendsto_atTop (Ici_mem_atTop (2 : ℝ)))
  have hle : (2 : ℝ) ≤ 1 := (hb b le_rfl).trans (min_le_right b 1)
  linarith

/-- Non-vacuity witness: there exists a control function in $\Psi$. -/
theorem exists_isWeakContractionFun : ∃ ψ, IsWeakContractionFun ψ :=
  ⟨fun t ↦ t ^ 2 / (1 + t), isWeakContractionFun_sq_div_one_add⟩

/-- Non-tautology witness: there exists a real function outside $\Psi$. -/
theorem exists_not_isWeakContractionFun : ∃ ψ, ¬ IsWeakContractionFun ψ :=
  ⟨fun t ↦ min t 1, not_isWeakContractionFun_min_one⟩

end WeakContractionFun

section RhoadesWeaklyContractive

open Set Filter Function
open scoped Topology NNReal

/-- A mapping $T : X \to X$ on a pseudometric space is *Rhoades weakly contractive on $K$* if
$K$ is nonempty, $T(K) \subseteq K$, and there exists $\psi \in \Psi$ such that
$d(Tx, Ty) \le d(x, y) - \psi(d(x, y))$ for all $x, y \in K$. -/
def IsWeaklyContractiveOn {X : Type*} [PseudoMetricSpace X] (K : Set X) (T : X → X) : Prop :=
  K.Nonempty ∧ MapsTo T K K ∧
    ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ dist x y - ψ (dist x y)

/-- Unfolding identity for `IsWeaklyContractiveOn K T`. -/
lemma isWeaklyContractiveOn_def {X : Type*} [PseudoMetricSpace X] (K : Set X) (T : X → X) :
    IsWeaklyContractiveOn K T =
      (K.Nonempty ∧ MapsTo T K K ∧
        ∃ ψ, IsWeakContractionFun ψ ∧
          ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ dist x y - ψ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsWeaklyContractiveOn K T`. -/
@[grind =]
lemma isWeaklyContractiveOn_iff {X : Type*} [PseudoMetricSpace X] {K : Set X} {T : X → X} :
    IsWeaklyContractiveOn K T ↔
      K.Nonempty ∧ MapsTo T K K ∧
        ∃ ψ, IsWeakContractionFun ψ ∧
          ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ dist x y - ψ (dist x y) :=
  Iff.rfl

/-- The invariant domain $K$ of a map satisfying `IsWeaklyContractiveOn K T` is nonempty. -/
lemma IsWeaklyContractiveOn.nonempty {X : Type*} [PseudoMetricSpace X] {K : Set X} {T : X → X}
    (h : IsWeaklyContractiveOn K T) : K.Nonempty :=
  h.1

/-- A map satisfying `IsWeaklyContractiveOn K T` maps $K$ into $K$. -/
lemma IsWeaklyContractiveOn.mapsTo {X : Type*} [PseudoMetricSpace X] {K : Set X} {T : X → X}
    (h : IsWeaklyContractiveOn K T) : MapsTo T K K :=
  h.2.1

/-- A self-mapping $T : X \to X$ on a pseudometric space is *Rhoades weakly contractive* if there
exists $\psi \in \Psi$ such that $d(Tx, Ty) \le d(x, y) - \psi(d(x, y))$ for all $x, y \in X$. -/
def IsWeaklyContractive {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x y, dist (T x) (T y) ≤ dist x y - ψ (dist x y)

/-- Unfolding identity for `IsWeaklyContractive T`. -/
lemma isWeaklyContractive_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsWeaklyContractive T =
      ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x y, dist (T x) (T y) ≤ dist x y - ψ (dist x y) :=
  rfl

/-- Unfolding characterization of `IsWeaklyContractive T`. -/
@[grind =]
lemma isWeaklyContractive_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyContractive T ↔
      ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x y, dist (T x) (T y) ≤ dist x y - ψ (dist x y) :=
  Iff.rfl

/-- On a nonempty pseudometric space, global weak contractivity is equivalent to weak
contractivity on `Set.univ`. -/
theorem isWeaklyContractive_iff_isWeaklyContractiveOn_univ {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {T : X → X} :
    IsWeaklyContractive T ↔ IsWeaklyContractiveOn univ T := by
  simp only [isWeaklyContractive_iff, isWeaklyContractiveOn_iff, univ_nonempty, mapsTo_univ,
    mem_univ, forall_true_left, true_and]

/-- Restriction of a map satisfying `IsWeaklyContractiveOn K T` to $K$ is globally weakly
contractive on $K$. -/
theorem IsWeaklyContractiveOn.isWeaklyContractive_restrict {X : Type*} [PseudoMetricSpace X]
    {K : Set X} {T : X → X} (h : IsWeaklyContractiveOn K T) :
    IsWeaklyContractive (h.mapsTo.restrict T K K) := by
  obtain ⟨_, _, ψ, hψ, hdist⟩ := h
  exact ⟨ψ, hψ, fun x y ↦ hdist x.val x.property y.val y.property⟩

/-- Every Banach `ContractingWith` self-map on a metric space is Rhoades weakly contractive with
control function $t \mapsto (1 - K) t$. -/
theorem _root_.ContractingWith.isWeaklyContractive {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsWeaklyContractive T := by
  have hc : 0 < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hT.1)
  refine ⟨fun t ↦ (1 - (K : ℝ)) * t, isWeakContractionFun_const_mul hc, fun x y ↦ ?_⟩
  linarith [hT.dist_le_mul x y]

namespace IsWeaklyContractive

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Every Rhoades weakly contractive mapping is nonexpansive ($1$-Lipschitz). -/
lemma dist_le (hT : IsWeaklyContractive T) (x y : X) : dist (T x) (T y) ≤ dist x y := by
  obtain ⟨ψ, hψ, hdist⟩ := hT
  exact (hdist x y).trans (sub_le_self _ (hψ.map_nonneg dist_nonneg))

/-- Every Rhoades weakly contractive mapping is $1$-Lipschitz. -/
lemma lipschitzWith_one (hT : IsWeaklyContractive T) : LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using hT.dist_le x y

/-- Every Rhoades weakly contractive mapping is continuous. -/
lemma continuous (hT : IsWeaklyContractive T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- Every Picard orbit of a Rhoades weakly contractive mapping on a pseudometric space is a
Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsWeaklyContractive T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  obtain ⟨ψ, hψ, hdist⟩ := hT
  exact hψ.cauchySeq_of_dist_succ_le_sub fun m n ↦ by
    simpa only [iterate_succ_apply'] using hdist (T^[m] x₀) (T^[n] x₀)

/-- Global Picard convergence toward any fixed point of a Rhoades weakly contractive map on a
pseudometric space. -/
theorem tendsto_iterate_of_isFixedPt (hT : IsWeaklyContractive T) {p : X} (hp : IsFixedPt T p)
    (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨ψ, hψ, hdist⟩ := hT
  rw [tendsto_iff_dist_tendsto_zero]
  refine (hψ.antitone_and_tendsto_zero_of_le_sub (fun _ ↦ dist_nonneg) fun n ↦ ?_).2
  conv_lhs => rw [iterate_succ_apply', ← hp.eq]
  exact hdist _ _

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- On a metric space, a Rhoades weakly contractive mapping strictly decreases distances between
distinct points. -/
lemma dist_lt_of_ne (hT : IsWeaklyContractive T) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y := by
  obtain ⟨ψ, hψ, hdist⟩ := hT
  linarith [hdist x y, hψ.map_pos (dist_pos.mpr hxy)]

/-- A Rhoades weakly contractive mapping on a metric space has at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsWeaklyContractive T) {p q : X} (hp : IsFixedPt T p)
    (hq : IsFixedPt T q) : p = q := by
  by_contra hne
  have hlt := hT.dist_lt_of_ne hne
  rw [hp.eq, hq.eq] at hlt
  exact lt_irrefl _ hlt

/-- The fixed-point set of a Rhoades weakly contractive mapping on a metric space is a
subsingleton. -/
theorem subsingleton_fixedPoints (hT : IsWeaklyContractive T) : (fixedPoints T).Subsingleton :=
  fun _ hx _ hy ↦ hT.eq_of_isFixedPt hx hy

variable [CompleteSpace X] [Nonempty X]

/-- **Rhoades's Fixed-Point Theorem (2001)**: every Rhoades weakly contractive mapping on a
nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (hT : IsWeaklyContractive T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := isFixedPt_of_tendsto_iterate hp hT.continuous.continuousAt
  exact ⟨p, hfp, fun q hq ↦ hT.eq_of_isFixedPt hq hfp⟩

/-- Distinguished unique fixed point of a Rhoades weakly contractive mapping on a nonempty complete
metric space. -/
noncomputable def fixedPoint (hT : IsWeaklyContractive T) : X :=
  hT.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsWeaklyContractive.fixedPoint`. -/
lemma fixedPoint_def (hT : IsWeaklyContractive T) :
    hT.fixedPoint = hT.existsUnique_fixedPt.choose :=
  rfl

/-- `IsWeaklyContractive.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsWeaklyContractive T) : IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsWeaklyContractive.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsWeaklyContractive T) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Rhoades weakly contractive mapping on a nonempty complete metric space
is the singleton `{hT.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hT : IsWeaklyContractive T) :
    fixedPoints T = {hT.fixedPoint} :=
  ext fun _ ↦ ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hq,
    fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of a Rhoades weakly contractive mapping on a nonempty complete metric space
converges to `IsWeaklyContractive.fixedPoint`. -/
theorem tendsto_iterate (hT : IsWeaklyContractive T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 hT.fixedPoint) :=
  hT.tendsto_iterate_of_isFixedPt hT.isFixedPt_fixedPoint x₀

end Metric

end IsWeaklyContractive

/-- **Subset form of Rhoades's Fixed-Point Theorem**: on a metric space, every mapping that is
Rhoades weakly contractive on a complete nonempty invariant subset $K$ admits a unique fixed point
in $K$. -/
theorem IsWeaklyContractiveOn.existsUnique_fixedPt {X : Type*} [MetricSpace X] {K : Set X}
    {T : X → X} (hT : IsWeaklyContractiveOn K T) (hK : IsComplete K) :
    ∃! z, z ∈ K ∧ IsFixedPt T z := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : Nonempty K := hT.nonempty.to_subtype
  obtain ⟨z, hz, huniq⟩ := hT.isWeaklyContractive_restrict.existsUnique_fixedPt
  refine ⟨z.val, ⟨z.property, congr_arg Subtype.val hz⟩, fun w ⟨hwK, hwfix⟩ ↦ ?_⟩
  exact congr_arg Subtype.val (huniq ⟨w, hwK⟩ (Subtype.ext hwfix))

/-- On a metric space, every Picard orbit starting in a complete invariant subset $K$ on which $T$
is weakly contractive converges to the unique fixed point of $T$ in $K$. -/
theorem IsWeaklyContractiveOn.tendsto_iterate_of_mem {X : Type*} [MetricSpace X] {K : Set X}
    {T : X → X} (hT : IsWeaklyContractiveOn K T) (hK : IsComplete K) {x₀ : X} (hx₀ : x₀ ∈ K) :
    ∃ z ∈ K, IsFixedPt T z ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 z) := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  let hres := hT.isWeaklyContractive_restrict
  let z := hres.fixedPoint
  have htend : Tendsto (fun n ↦ (hT.mapsTo.restrict T K K)^[n] ⟨x₀, hx₀⟩) atTop (𝓝 z) :=
    hres.tendsto_iterate ⟨x₀, hx₀⟩
  refine ⟨z.val, z.property, congr_arg Subtype.val hres.isFixedPt_fixedPoint, ?_⟩
  rw [show (fun n ↦ T^[n] x₀) = Subtype.val ∘ (fun n ↦ (hT.mapsTo.restrict T K K)^[n] ⟨x₀, hx₀⟩)
    from funext fun n ↦ by simp [MapsTo.iterate_restrict]]
  exact (continuous_subtypeVal.tendsto z).comp htend

/-- Rhoades's rational non-Banach weakly contractive mapping $T(x) = x / (1 + x)$ on $[0, \infty)$.
-/
noncomputable def rhoadesRationalMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨x.val / (1 + x.val), mem_Ici.mpr (by have hx : 0 ≤ x.val := x.property; positivity)⟩

/-- Unfolding identity for `rhoadesRationalMap`. -/
lemma rhoadesRationalMap_def :
    rhoadesRationalMap = fun x : Ici (0 : ℝ) ↦
      ⟨x.val / (1 + x.val), mem_Ici.mpr (by have hx : 0 ≤ x.val := x.property; positivity)⟩ :=
  rfl

/-- Underlying real value of `rhoadesRationalMap x`. -/
@[simp, grind =]
lemma coe_rhoadesRationalMap (x : Ici (0 : ℝ)) :
    (rhoadesRationalMap x : ℝ) = x.val / (1 + x.val) :=
  rfl

/-- $0$ is a fixed point of `rhoadesRationalMap`. -/
theorem isFixedPt_rhoadesRationalMap_zero :
    IsFixedPt rhoadesRationalMap ⟨0, le_rfl⟩ := by
  ext
  simp

/-- Distance inequality for `rhoadesRationalMap`:
$d(Tx, Ty) \le d(x, y) - d(x, y)^2 / (1 + d(x, y))$ for all $x, y \in [0, \infty)$. -/
theorem dist_rhoadesRationalMap_le (x y : Ici (0 : ℝ)) :
    dist (rhoadesRationalMap x) (rhoadesRationalMap y) ≤
      dist x y - dist x y ^ 2 / (1 + dist x y) := by
  have hx0 : 0 ≤ x.val := x.property
  have hy0 : 0 ≤ y.val := y.property
  have hdenx : 0 < 1 + x.val := by linarith
  have hdeny : 0 < 1 + y.val := by linarith
  have hden_xy : 0 < (1 + x.val) * (1 + y.val) := mul_pos hdenx hdeny
  have hdiff : x.val / (1 + x.val) - y.val / (1 + y.val) =
    (x.val - y.val) / ((1 + x.val) * (1 + y.val)) := by
    field_simp
    ring
  have hsub : dist x y - dist x y ^ 2 / (1 + dist x y) = dist x y / (1 + dist x y) := by
    have hden_d : 1 + dist x y ≠ 0 := by linarith [dist_nonneg (x := x) (y := y)]
    field_simp
    ring
  rw [hsub, Subtype.dist_eq, Subtype.dist_eq, coe_rhoadesRationalMap, coe_rhoadesRationalMap,
    Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_of_pos hden_xy]
  have hle_prod : 1 + |x.val - y.val| ≤ (1 + x.val) * (1 + y.val) := by
    have habs : |x.val - y.val| ≤ x.val + y.val :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hle_prod

/-- Rhoades's rational mapping on $[0, \infty)$ is weakly contractive with control function
$\psi(t) = t^2 / (1 + t)$. -/
theorem isWeaklyContractive_rhoadesRationalMap : IsWeaklyContractive rhoadesRationalMap :=
  ⟨fun t ↦ t ^ 2 / (1 + t), isWeakContractionFun_sq_div_one_add, dist_rhoadesRationalMap_le⟩

/-- `rhoadesRationalMap` fails the Lipschitz contraction bound for every $k \in [0, 1)$. -/
theorem not_dist_le_mul_rhoadesRationalMap :
    ∀ k ∈ Ico (0 : ℝ) 1,
      ¬ ∀ x y, dist (rhoadesRationalMap x) (rhoadesRationalMap y) ≤ k * dist x y := by
  rintro k ⟨_, hk1⟩ hle
  let yv : ℝ := (1 - k) / 2
  have hyv : 0 < yv := by simp only [yv]; linarith
  have h := hle ⟨0, le_rfl⟩ ⟨yv, hyv.le⟩
  simp only [Subtype.dist_eq, coe_rhoadesRationalMap, zero_div, Real.dist_eq,
    zero_sub, abs_neg, abs_div, abs_of_pos hyv, abs_of_pos (by linarith : 0 < 1 + yv)] at h
  rw [div_le_iff₀ (by linarith)] at h
  have hmul : 1 ≤ k * (1 + yv) :=
    le_of_mul_le_mul_right (by simpa only [one_mul, mul_right_comm] using h) hyv
  have hpoly : k * (1 + yv) < 1 := by
    have heq : 1 - k * (1 + yv) = (1 - k) * (2 - k) / 2 := by simp only [yv]; ring
    nlinarith
  linarith

/-- `rhoadesRationalMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_rhoadesRationalMap (K : ℝ≥0) :
    ¬ ContractingWith K rhoadesRationalMap :=
  fun hK ↦ not_dist_le_mul_rhoadesRationalMap (K : ℝ) ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1⟩
    hK.dist_le_mul

/-- The identity map on $\mathbb{R}$ is not Rhoades weakly contractive. -/
theorem not_isWeaklyContractive_id : ¬ IsWeaklyContractive (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Non-vacuity witness: there exists a Rhoades weakly contractive map on a `Nontrivial` complete
metric space that is not a Banach contraction. -/
theorem exists_nontrivial_isWeaklyContractive :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsWeaklyContractive X m.toPseudoMetricSpace T ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T := by
  have hnt : Nontrivial (Ici (0 : ℝ)) :=
    ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  exact ⟨Ici (0 : ℝ), inferInstance, rhoadesRationalMap, hnt, isClosed_Ici.completeSpace_coe,
    isWeaklyContractive_rhoadesRationalMap, not_contractingWith_rhoadesRationalMap⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ that is not Rhoades weakly
contractive. -/
theorem exists_not_isWeaklyContractive : ∃ T : ℝ → ℝ, ¬ IsWeaklyContractive T :=
  ⟨id, not_isWeaklyContractive_id⟩

end RhoadesWeaklyContractive

section BegAbbasWeaklyContractive

open Set Filter Function
open scoped Topology

/-- A mapping $T : X \to X$ on a pseudometric space is *Beg–Abbas weakly contractive with respect
to $f : X \to X$* if there exists $\psi \in \Psi$ such that
$d(Tx, Ty) \le d(fx, fy) - \psi(d(fx, fy))$ for all $x, y \in X$. -/
def IsWeaklyContractiveWrt {X : Type*} [PseudoMetricSpace X] (T f : X → X) : Prop :=
  ∃ ψ, IsWeakContractionFun ψ ∧ ∀ x y, dist (T x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y))

/-- Unfolding identity for `IsWeaklyContractiveWrt T f`. -/
lemma isWeaklyContractiveWrt_def {X : Type*} [PseudoMetricSpace X] (T f : X → X) :
    IsWeaklyContractiveWrt T f =
      ∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y)) :=
  rfl

/-- Unfolding characterization of `IsWeaklyContractiveWrt T f`. -/
@[grind =]
lemma isWeaklyContractiveWrt_iff {X : Type*} [PseudoMetricSpace X] {T f : X → X} :
    IsWeaklyContractiveWrt T f ↔
      ∃ ψ, IsWeakContractionFun ψ ∧
        ∀ x y, dist (T x) (T y) ≤ dist (f x) (f y) - ψ (dist (f x) (f y)) :=
  Iff.rfl

/-- Weak contractivity with respect to the identity map coincides with `IsWeaklyContractive`. -/
theorem isWeaklyContractiveWrt_id_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsWeaklyContractiveWrt T id ↔ IsWeaklyContractive T :=
  Iff.rfl

/-- Nonexpansiveness relative to $f$: any map weakly contractive with respect to $f$ satisfies
$d(Tx, Ty) \le d(fx, fy)$. -/
lemma IsWeaklyContractiveWrt.dist_le {X : Type*} [PseudoMetricSpace X] {T f : X → X}
    (h : IsWeaklyContractiveWrt T f) (x y : X) : dist (T x) (T y) ≤ dist (f x) (f y) := by
  obtain ⟨ψ, hψ, hdist⟩ := h
  exact (hdist x y).trans (sub_le_self _ (hψ.map_nonneg dist_nonneg))

/-- **Beg–Abbas Common Fixed-Point Theorem (2006)**: on a nonempty metric space, if $T$ is weakly
contractive with respect to $f$, $T$ and $f$ are weakly compatible, $T(X) \subseteq f(X)$, and
$f(X)$ is complete, then $T$ and $f$ admit a unique common fixed point. -/
theorem IsWeaklyContractiveWrt.existsUnique_commonFixedPt {X : Type*} [MetricSpace X] [Nonempty X]
    {T f : X → X} (h : IsWeaklyContractiveWrt T f) (hcompat : WeaklyCompatible T f)
    (hrange : range T ⊆ range f) (hcomp : IsComplete (range f)) :
    ∃! z : X, T z = z ∧ f z = z := by
  classical
  obtain ⟨ψ, hψ, hdist⟩ := h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlift : ∀ x : X, ∃ y : X, f y = T x := fun x ↦ hrange ⟨x, rfl⟩
  choose g hg using hlift
  let x : ℕ → X := Nat.rec x₀ (fun _ prev ↦ g prev)
  have hx_succ : ∀ n, f (x (n + 1)) = T (x n) := fun n ↦ hg (x n)
  let z : ℕ → X := fun n ↦ f (x n)
  have hz_cauchy : CauchySeq z := hψ.cauchySeq_of_dist_succ_le_sub fun m n ↦ by
    simpa only [z, hx_succ] using hdist (x m) (x n)
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    cauchySeq_tendsto_of_isComplete hcomp (fun n ↦ ⟨x n, rfl⟩) hz_cauchy
  obtain ⟨v, hv⟩ := hu_mem
  have hTv_tend : Tendsto (fun n ↦ z (n + 1)) atTop (𝓝 (T v)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hu_tend)
    calc dist (z (n + 1)) (T v)
        = dist (T (x n)) (T v) := by simp only [z, hx_succ]
      _ ≤ dist (f (x n)) (f v) - ψ (dist (f (x n)) (f v)) := hdist (x n) v
      _ ≤ dist (f (x n)) (f v) := sub_le_self _ (hψ.map_nonneg dist_nonneg)
      _ = dist (z n) u := by rw [hv]
  have hTv_eq : T v = u := tendsto_nhds_unique hTv_tend ((tendsto_add_atTop_iff_nat 1).mpr hu_tend)
  have hTu_eq_fu : T u = f u := by
    simpa only [hv, hTv_eq] using hcompat.commute_of_eq (hTv_eq.trans hv.symm)
  have hle_Tu : dist (T u) u ≤ dist (T u) u - ψ (dist (T u) u) := by
    calc dist (T u) u
        = dist (T u) (T v) := by rw [hTv_eq]
      _ ≤ dist (f u) (f v) - ψ (dist (f u) (f v)) := hdist u v
      _ = dist (T u) u - ψ (dist (T u) u) := by rw [← hTu_eq_fu, hv]
  have hTu_dist : dist (T u) u = 0 :=
    (hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg))
  have hTu : T u = u := dist_eq_zero.mp hTu_dist
  have hfu : f u = u := hTu_eq_fu.symm.trans hTu
  refine ⟨u, ⟨hTu, hfu⟩, fun w ⟨hTw, hfw⟩ ↦ ?_⟩
  have hle_wu : dist w u ≤ dist w u - ψ (dist w u) := by
    calc dist w u
        = dist (T w) (T u) := by rw [hTw, hTu]
      _ ≤ dist (f w) (f u) - ψ (dist (f w) (f u)) := hdist w u
      _ = dist w u - ψ (dist w u) := by rw [hfw, hfu]
  exact dist_eq_zero.mp
    ((hψ.map_eq_zero_iff dist_nonneg).mp (le_antisymm (by linarith) (hψ.map_nonneg dist_nonneg)))

/-- Witness self-map $T(x) = 2|x| / (1 + 2|x|)$ on $\mathbb{R}$ for the Beg–Abbas theorem. -/
noncomputable def absDivDoubleMap (x : ℝ) : ℝ := 2 * |x| / (1 + 2 * |x|)

/-- Unfolding identity for `absDivDoubleMap`. -/
lemma absDivDoubleMap_def : absDivDoubleMap = fun x : ℝ ↦ 2 * |x| / (1 + 2 * |x|) := rfl

/-- Evaluation formula for `absDivDoubleMap x`. -/
@[simp, grind =]
lemma absDivDoubleMap_apply (x : ℝ) : absDivDoubleMap x = 2 * |x| / (1 + 2 * |x|) := rfl

/-- Witness companion map $f(x) = 2|x|$ on $\mathbb{R}$ for the Beg–Abbas theorem. -/
def doubleAbsMap (x : ℝ) : ℝ := 2 * |x|

/-- Unfolding identity for `doubleAbsMap`. -/
lemma doubleAbsMap_def : doubleAbsMap = fun x : ℝ ↦ 2 * |x| := rfl

/-- Evaluation formula for `doubleAbsMap x`. -/
@[simp, grind =]
lemma doubleAbsMap_apply (x : ℝ) : doubleAbsMap x = 2 * |x| := rfl

/-- `absDivDoubleMap` and `doubleAbsMap` are weakly compatible on $\mathbb{R}$. -/
theorem weaklyCompatible_absDivDoubleMap_doubleAbsMap :
    WeaklyCompatible absDivDoubleMap doubleAbsMap := by
  intro x hx
  simp only [absDivDoubleMap_apply, doubleAbsMap_apply] at hx
  have hden : 0 < 1 + 2 * |x| := by positivity
  have hsq : (2 * |x|) ^ 2 = 0 := by
    have hmul := congr_arg (fun t ↦ t * (1 + 2 * |x|)) hx
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hx0 : x = 0 := by
    have habs : |x| = 0 := by nlinarith [sq_nonneg (2 * |x|)]
    exact abs_eq_zero.mp habs
  subst hx0
  norm_num

/-- `absDivDoubleMap` and `doubleAbsMap` do not commute globally on $\mathbb{R}$. -/
theorem not_commute_absDivDoubleMap_doubleAbsMap :
    ¬ Function.Commute absDivDoubleMap doubleAbsMap := by
  intro h
  have h1 := h 1
  norm_num at h1

/-- The range of `doubleAbsMap` is the closed half-line $[0, \infty)$. -/
theorem range_doubleAbsMap : range doubleAbsMap = Ici (0 : ℝ) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y / 2, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    simp only [mem_Ici, doubleAbsMap_apply]
    positivity
  · simp only [doubleAbsMap_apply, abs_of_nonneg (by linarith [mem_Ici.mp hy] : 0 ≤ y / 2)]
    ring

/-- The range of `absDivDoubleMap` is contained in the range of `doubleAbsMap`. -/
theorem range_absDivDoubleMap_subset : range absDivDoubleMap ⊆ range doubleAbsMap := by
  rw [range_doubleAbsMap]
  rintro _ ⟨x, rfl⟩
  simp only [mem_Ici, absDivDoubleMap_apply]
  positivity

/-- `absDivDoubleMap` is Beg–Abbas weakly contractive with respect to `doubleAbsMap` using
$\psi(t) = t^2 / (1 + t)$. -/
theorem isWeaklyContractiveWrt_absDivDoubleMap_doubleAbsMap :
    IsWeaklyContractiveWrt absDivDoubleMap doubleAbsMap := by
  refine ⟨fun t ↦ t ^ 2 / (1 + t), isWeakContractionFun_sq_div_one_add, fun x y ↦ ?_⟩
  let x' : Ici (0 : ℝ) := ⟨doubleAbsMap x, by simp only [mem_Ici, doubleAbsMap_apply]; positivity⟩
  let y' : Ici (0 : ℝ) := ⟨doubleAbsMap y, by simp only [mem_Ici, doubleAbsMap_apply]; positivity⟩
  have h := dist_rhoadesRationalMap_le x' y'
  simpa [x', y', Subtype.dist_eq] using h

/-- `absDivDoubleMap` is not a linear $k$-contraction relative to `doubleAbsMap` for any
$k \in [0, 1)$. -/
theorem not_dist_le_mul_absDivDoubleMap_doubleAbsMap :
    ∀ k ∈ Ico (0 : ℝ) 1,
      ¬ ∀ x y, dist (absDivDoubleMap x) (absDivDoubleMap y) ≤
        k * dist (doubleAbsMap x) (doubleAbsMap y) := by
  intro k hk hle
  refine not_dist_le_mul_rhoadesRationalMap k hk fun x y ↦ ?_
  have hx : 0 ≤ x.val / 2 := by linarith [mem_Ici.mp x.property]
  have hy : 0 ≤ y.val / 2 := by linarith [mem_Ici.mp y.property]
  have h := hle (x.val / 2) (y.val / 2)
  simpa [Subtype.dist_eq, abs_of_nonneg hx, abs_of_nonneg hy, mul_div_cancel₀] using h

/-- Nontrivial non-commuting witness for the Beg–Abbas common fixed-point theorem with $f \ne
\mathrm{id}$ and proper closed range $f(X) = [0, \infty) \subsetneq \mathbb{R}$. -/
theorem exists_nontrivial_isWeaklyContractiveWrt_commonFixedPt :
    ∃ (X : Type) (m : MetricSpace X) (T f : X → X),
      Nontrivial X ∧ f ≠ id ∧ WeaklyCompatible T f ∧ ¬ Function.Commute T f ∧
        range T ⊆ range f ∧ @IsComplete X m.toUniformSpace (range f) ∧
        @IsWeaklyContractiveWrt X m.toPseudoMetricSpace T f ∧ ∃! z : X, T z = z ∧ f z = z := by
  have hf_ne : doubleAbsMap ≠ id := fun h ↦ by
    have h1 := congr_fun h 1
    norm_num at h1
  have hcomp : IsComplete (range doubleAbsMap) := by
    rw [range_doubleAbsMap]
    exact isClosed_Ici.isComplete
  exact ⟨ℝ, inferInstance, absDivDoubleMap, doubleAbsMap, inferInstance, hf_ne,
    weaklyCompatible_absDivDoubleMap_doubleAbsMap, not_commute_absDivDoubleMap_doubleAbsMap,
    range_absDivDoubleMap_subset, hcomp, isWeaklyContractiveWrt_absDivDoubleMap_doubleAbsMap,
    isWeaklyContractiveWrt_absDivDoubleMap_doubleAbsMap.existsUnique_commonFixedPt
      weaklyCompatible_absDivDoubleMap_doubleAbsMap range_absDivDoubleMap_subset hcomp⟩

end BegAbbasWeaklyContractive
