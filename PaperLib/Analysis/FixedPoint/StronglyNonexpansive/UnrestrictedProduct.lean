module

public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Defs

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Unrestricted Products of Strongly Nonexpansive Operators

This module formalizes ordered range products `PaperLib.StronglyNonexpansive.rangeOpProd`,
unrestricted operator products `PaperLib.StronglyNonexpansive.unrestrictedProd`,
$M$-quasi-periodic selection sequences `PaperLib.StronglyNonexpansive.IsQuasiPeriodic`,
weak cluster-point subsequence extraction in Hilbert spaces, Dye–Reich's technical fixed-point
and cluster lemmata, and the Dye–Reich weak convergence theorems for unrestricted products of
strongly nonexpansive operators (for arbitrary finite families under $M$-quasi-periodicity, and
for two operators under arbitrary infinite visitation).

## Main definitions

- `PaperLib.StronglyNonexpansive.rangeOpProd`: finite ordered range products $T_{q'} \cdots T_p$.
- `PaperLib.StronglyNonexpansive.unrestrictedProd`: unrestricted operator product
  $P_n = T_{h(n)} \circ \dots \circ T_{h(0)}$.
- `PaperLib.StronglyNonexpansive.IsQuasiPeriodic`: $M$-quasi-periodic (intermittent) selection
  schedules.

## Main results

- `PaperLib.StronglyNonexpansive.rangeOpProd_def`,
  `PaperLib.StronglyNonexpansive.rangeOpProd_of_lt`,
  `PaperLib.StronglyNonexpansive.rangeOpProd_of_le`,
  `PaperLib.StronglyNonexpansive.rangeOpProd_self`,
  `PaperLib.StronglyNonexpansive.rangeOpProd_split`,
  `PaperLib.StronglyNonexpansive.lipschitzWith_one_rangeOpProd`,
  `PaperLib.StronglyNonexpansive.mem_fixedPoints_rangeOpProd`: splitting, nonexpansiveness, and
  common fixed-point invariance for ordered range products.
- `PaperLib.StronglyNonexpansive.unrestrictedProd_zero`,
  `PaperLib.StronglyNonexpansive.unrestrictedProd_succ`,
  `PaperLib.StronglyNonexpansive.unrestrictedProd_eq_rangeOpProd`,
  `PaperLib.StronglyNonexpansive.unrestrictedProd_split`,
  `PaperLib.StronglyNonexpansive.lipschitzWith_one_unrestrictedProd`,
  `PaperLib.StronglyNonexpansive.iInter_fixedPoints_subset_unrestrictedProd`,
  `PaperLib.StronglyNonexpansive.isFejerMonotone_unrestrictedProd`: splitting and Fejér
  monotonicity of unrestricted products.
- `PaperLib.StronglyNonexpansive.isQuasiPeriodic_def`,
  `PaperLib.StronglyNonexpansive.isQuasiPeriodic_iff`,
  `PaperLib.StronglyNonexpansive.IsQuasiPeriodic.pos`,
  `PaperLib.StronglyNonexpansive.isQuasiPeriodic_of_periodic`: basic properties of
  $M$-quasi-periodic schedules.
- `PaperLib.StronglyNonexpansive.isFixedPt_of_tendsto_toWeakSpace_of_tendsto_norm_sub`:
  weak fixed-point criterion for nonexpansive maps.
- `PaperLib.StronglyNonexpansive.eq_of_tendsto_subseq_toWeakSpace_unrestrictedProd`: uniqueness of
  common fixed-point weak cluster limits of unrestricted products.
- `PaperLib.StronglyNonexpansive.exists_strictMono_finSeq_of_isQuasiPeriodic`,
  `PaperLib.StronglyNonexpansive.tendsto_toWeakSpace_finComp_of_isStronglyNonexpansive`,
  `PaperLib.StronglyNonexpansive.mem_iInter_fixedPoints_of_mapClusterPt_unrestrictedProd`:
  Dye–Reich block-extraction, finite prefix convergence, and weak cluster fixed-point lemmata.
- `PaperLib.StronglyNonexpansive.tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic`,
  `PaperLib.StronglyNonexpansive.tendsto_toWeakSpace_unrestrictedProd_two`: the Dye–Reich weak
  convergence theorems for unrestricted products of $m$ strongly nonexpansive operators
  ($M$-quasi-periodic schedule) and of two strongly nonexpansive operators (infinite-visitation
  schedule).

## References

- J. M. Dye and S. Reich, *Unrestricted iterations of nonexpansive mappings in Hilbert space*,
  Nonlinear Anal. **18** (1992), no. 2, 199–207, DOI `10.1016/0362-546x(92)90094-u`.
- A. Pazy, *On the asymptotic behavior of iterates of nonexpansive mappings in Hilbert space*,
  Israel J. Math. **26** (1977), no. 2, 197–204, DOI `10.1007/bf03007669`.
- S. Reich and S. Sabach, *Two strong convergence theorems for Bregman strongly nonexpansive
  operators in reflexive Banach spaces*, Nonlinear Anal. **73** (2010), no. 1, 122–135,
  DOI `10.1016/j.na.2010.03.005`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, DOI `10.1007/978-3-319-48311-5`.
- A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer, Berlin,
  2012, DOI `10.1007/978-3-642-30901-4`.
* Kay Barshad, Aviv Gibali, Simeon Reich, *Unrestricted Douglas-Rachford algorithms for solving
  convex feasibility problems in Hilbert space*, arXiv:2204.00275 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.StronglyNonexpansive

open Filter Topology Bornology
open scoped InnerProductSpace

/-! ### Ordered Range Products, Unrestricted Products, and Quasi-Periodicity -/

section ProductDefinitions

/-- The ordered range product $T_{q'} \cdots T_p$ of an integer-indexed family of operators,
equal to $\mathrm{Id}$ if $q' < p$ and $T_{q'} \circ (T_{q'-1} \cdots T_p)$ if $p \le q'$. -/
@[expose]
def rangeOpProd {X : Type*} (T : ℤ → X → X) (p q : ℤ) : X → X :=
  Nat.rec id (fun n prev ↦ T (p + n) ∘ prev) (q + 1 - p).toNat

/-- If $q' < p$, then $T_{q'} \cdots T_p = \mathrm{Id}$. -/
@[simp, grind =]
theorem rangeOpProd_of_lt {X : Type*} (T : ℤ → X → X) {p q : ℤ} (hq : q < p) :
    rangeOpProd T p q = id := by
  have hle : q + 1 - p ≤ 0 := by omega
  rw [rangeOpProd, Int.toNat_of_nonpos hle]
  rfl

/-- If $p \le q'$, then $T_{q'} \cdots T_p = T_{q'} \circ (T_{q'-1} \cdots T_p)$. -/
theorem rangeOpProd_of_le {X : Type*} (T : ℤ → X → X) {p q : ℤ} (hpq : p ≤ q) :
    rangeOpProd T p q = T q ∘ rangeOpProd T p (q - 1) := by
  have hsplit : (q + 1 - p).toNat = ((q - 1) + 1 - p).toNat + 1 := by omega
  have hq : p + (((q - 1) + 1 - p).toNat : ℤ) = q := by omega
  rw [rangeOpProd, hsplit]
  dsimp only
  rw [hq]
  rfl

/-- Piecewise recursive equation for `rangeOpProd`. -/
theorem rangeOpProd_def {X : Type*} (T : ℤ → X → X) (p q : ℤ) :
    rangeOpProd T p q = if q < p then id else T q ∘ rangeOpProd T p (q - 1) := by
  split_ifs with hq
  · exact rangeOpProd_of_lt T hq
  · exact rangeOpProd_of_le T (not_lt.mp hq)

/-- Singleton range product $T_p \cdots T_p = T_p$. -/
@[simp]
theorem rangeOpProd_self {X : Type*} (T : ℤ → X → X) (p : ℤ) :
    rangeOpProd T p p = T p := by
  rw [rangeOpProd_of_le T le_rfl, rangeOpProd_of_lt T (by omega), Function.comp_id]

/-- Splitting an ordered range product at an intermediate index $m \in [p - 1, q]$. -/
theorem rangeOpProd_split {X : Type*} (T : ℤ → X → X) {p m q : ℤ}
    (hpm : p - 1 ≤ m) (hmq : m ≤ q) :
    rangeOpProd T p q = rangeOpProd T (m + 1) q ∘ rangeOpProd T p m := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmq)
  have hqk : q = m + k := by omega
  subst hqk
  clear hmq hk
  induction k with
  | zero =>
    have hlt : m + ((0 : ℕ) : ℤ) < m + 1 := by omega
    have hz : m + ((0 : ℕ) : ℤ) = m := by omega
    rw [rangeOpProd_of_lt T hlt, Function.id_comp, hz]
  | succ k ih =>
    have hpm1 : p ≤ m + ((k + 1 : ℕ) : ℤ) := by omega
    have hm1 : m + 1 ≤ m + ((k + 1 : ℕ) : ℤ) := by omega
    rw [rangeOpProd_of_le T hpm1, rangeOpProd_of_le T hm1]
    have hsub : m + ((k + 1 : ℕ) : ℤ) - 1 = m + (k : ℕ) := by omega
    rw [hsub, ih, Function.comp_assoc]

/-- Range products of $1$-Lipschitz operators are $1$-Lipschitz. -/
theorem lipschitzWith_one_rangeOpProd {E : Type*} [SeminormedAddCommGroup E]
    (T : ℤ → E → E) (hT : ∀ i : ℤ, LipschitzWith 1 (T i)) (p q : ℤ) :
    LipschitzWith 1 (rangeOpProd T p q) := by
  rw [rangeOpProd]
  induction (q + 1 - p).toNat with
  | zero => exact LipschitzWith.id
  | succ n ih =>
    simpa only [mul_one] using (hT (p + n)).comp ih

/-- Common fixed points of `{T i | i ∈ [p, q]}` are fixed by `rangeOpProd T p q`. -/
theorem mem_fixedPoints_rangeOpProd {X : Type*} (T : ℤ → X → X) {p q : ℤ} {z : X}
    (hz : ∀ i ∈ Set.Icc p q, z ∈ Function.fixedPoints (T i)) :
    z ∈ Function.fixedPoints (rangeOpProd T p q) := by
  by_cases hpq : p ≤ q
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hpq)
    have hqk : q = p + k := by omega
    rw [hqk] at hz ⊢
    clear hpq hqk hk
    induction k with
    | zero =>
      simpa using hz p ⟨le_rfl, by omega⟩
    | succ k ih =>
      have hz_prev : ∀ i ∈ Set.Icc p (p + (k : ℤ)), z ∈ Function.fixedPoints (T i) := fun i hi ↦
        hz i ⟨hi.1, hi.2.trans (by push_cast; omega)⟩
      have hprev := ih hz_prev
      rw [rangeOpProd_of_le T (by push_cast; omega : p ≤ p + ((k + 1 : ℕ) : ℤ))]
      have hsub : p + ((k + 1 : ℕ) : ℤ) - 1 = p + (k : ℕ) := by push_cast; omega
      change T (p + ((k + 1 : ℕ) : ℤ)) (rangeOpProd T p (p + ((k + 1 : ℕ) : ℤ) - 1) z) = z
      rw [hsub, hprev.eq, (hz (p + ((k + 1 : ℕ) : ℤ)) ⟨by push_cast; omega, le_rfl⟩).eq]
  · rw [rangeOpProd_of_lt T (lt_of_not_ge hpq)]
    rfl

/-- The *unrestricted product* $(P_n)_{n \ge 0}$ of a family $(T_\alpha)_{\alpha \in I}$
determined by $h : \mathbb{N} \to I$, defined recursively by $P_0 = T_{h(0)}$ and
$P_{n+1} = T_{h(n+1)} \circ P_n$. -/
@[expose]
def unrestrictedProd {ι X : Type*} (T : ι → X → X) (h : ℕ → ι) : ℕ → X → X
  | 0 => T (h 0)
  | n + 1 => T (h (n + 1)) ∘ unrestrictedProd T h n

/-- Definitional equality for `unrestrictedProd` at $0$. -/
@[simp, grind =]
theorem unrestrictedProd_zero {ι X : Type*} (T : ι → X → X) (h : ℕ → ι) :
    unrestrictedProd T h 0 = T (h 0) :=
  rfl

/-- Recursive step for `unrestrictedProd` at $n + 1$. -/
@[simp, grind =]
theorem unrestrictedProd_succ {ι X : Type*} (T : ι → X → X) (h : ℕ → ι) (n : ℕ) :
    unrestrictedProd T h (n + 1) = T (h (n + 1)) ∘ unrestrictedProd T h n :=
  rfl

/-- Identification of `unrestrictedProd T h n` with the range product
`rangeOpProd (fun k ↦ T (h k.toNat)) 0 n`. -/
theorem unrestrictedProd_eq_rangeOpProd {ι X : Type*} (T : ι → X → X) (h : ℕ → ι) (n : ℕ) :
    unrestrictedProd T h n = rangeOpProd (fun k ↦ T (h k.toNat)) 0 n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [rangeOpProd_of_le _ (by omega)]
    have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [hsub, ← ih, unrestrictedProd_succ]
    rfl

/-- Splitting an unrestricted product $P_b$ at an earlier index $a \le b$. -/
theorem unrestrictedProd_split {ι X : Type*} (T : ι → X → X) (h : ℕ → ι) {a b : ℕ}
    (hab : a ≤ b) :
    unrestrictedProd T h b =
      rangeOpProd (fun k ↦ T (h k.toNat)) ((a : ℤ) + 1) b ∘ unrestrictedProd T h a := by
  rw [unrestrictedProd_eq_rangeOpProd, unrestrictedProd_eq_rangeOpProd]
  exact rangeOpProd_split (fun k ↦ T (h k.toNat)) (by omega) (by omega)

/-- Unrestricted products of $1$-Lipschitz operators are $1$-Lipschitz. -/
theorem lipschitzWith_one_unrestrictedProd {ι E : Type*} [SeminormedAddCommGroup E]
    (T : ι → E → E) (hT : ∀ α : ι, LipschitzWith 1 (T α)) (h : ℕ → ι) (n : ℕ) :
    LipschitzWith 1 (unrestrictedProd T h n) := by
  induction n with
  | zero => exact hT (h 0)
  | succ n ih =>
    simpa only [unrestrictedProd_succ, mul_one] using (hT (h (n + 1))).comp ih

/-- Common fixed points of $(T_\alpha)_{\alpha \in I}$ are fixed by every $P_n$. -/
theorem iInter_fixedPoints_subset_unrestrictedProd {ι X : Type*} (T : ι → X → X) (h : ℕ → ι)
    (n : ℕ) :
    (⋂ α : ι, Function.fixedPoints (T α)) ⊆ Function.fixedPoints (unrestrictedProd T h n) := by
  intro z hz
  rw [Set.mem_iInter] at hz
  induction n with
  | zero => exact hz (h 0)
  | succ n ih =>
    change T (h (n + 1)) (unrestrictedProd T h n z) = z
    rw [ih.eq, (hz (h (n + 1))).eq]

/-- Unrestricted products of $1$-Lipschitz operators generate Fejér monotone trajectories toward
$\bigcap_{\alpha \in I} \mathrm{Fix}(T_\alpha)$. -/
theorem isFejerMonotone_unrestrictedProd {ι E : Type*} [SeminormedAddCommGroup E]
    (T : ι → E → E) (hT : ∀ α : ι, LipschitzWith 1 (T α)) (h : ℕ → ι) (x : E) :
    Metric.IsFejerMonotone (⋂ α : ι, Function.fixedPoints (T α))
      (fun n ↦ unrestrictedProd T h n x) := by
  rw [Metric.isFejerMonotone_iff]
  intro z hz n
  rw [Set.mem_iInter] at hz
  rw [unrestrictedProd_succ, Function.comp_apply]
  have hd := (hT (h (n + 1))).dist_le_mul (unrestrictedProd T h n x) z
  rwa [(hz (h (n + 1))).eq, NNReal.coe_one, one_mul] at hd

/-- A map $h : \mathbb{N} \to \alpha$ is *$M$-quasi-periodic* if $M > 0$ and for every
$n \in \mathbb{N}$, $h(\{n, \dots, n + M - 1\}) = h(\mathbb{N})$. -/
@[expose]
def IsQuasiPeriodic {α : Type*} (M : ℕ) (h : ℕ → α) : Prop :=
  0 < M ∧ ∀ n : ℕ, h '' Set.Icc n (n + M - 1) = Set.range h

/-- Definitional equality for `IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_def {α : Type*} (M : ℕ) (h : ℕ → α) :
    IsQuasiPeriodic M h = (0 < M ∧ ∀ n : ℕ, h '' Set.Icc n (n + M - 1) = Set.range h) :=
  rfl

/-- Characterization of `IsQuasiPeriodic`. -/
@[grind =]
theorem isQuasiPeriodic_iff {α : Type*} {M : ℕ} {h : ℕ → α} :
    IsQuasiPeriodic M h ↔ 0 < M ∧ ∀ n : ℕ, h '' Set.Icc n (n + M - 1) = Set.range h :=
  Iff.rfl

/-- Every $M$-quasi-periodic map has positive window length $M > 0$. -/
theorem IsQuasiPeriodic.pos {α : Type*} {M : ℕ} {h : ℕ → α} (hh : IsQuasiPeriodic M h) : 0 < M :=
  hh.1

/-- Every periodic sequence $h(n + M) = h(n)$ with period $M > 0$ is $M$-quasi-periodic. -/
theorem isQuasiPeriodic_of_periodic {α : Type*} {M : ℕ} (hM : 0 < M) {h : ℕ → α}
    (hper : ∀ n : ℕ, h (n + M) = h n) :
    IsQuasiPeriodic M h := by
  refine ⟨hM, fun n ↦ Set.Subset.antisymm (Set.image_subset_range h _) ?_⟩
  rintro _ ⟨k, rfl⟩
  have hshift : ∀ q t : ℕ, h (t + q * M) = h t := fun q t ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_mul, one_mul, ← add_assoc, hper, ih]
  let r : ℤ := ((k : ℤ) - n) % (M : ℤ)
  have hM_pos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hM_pos.ne'
  have hrM : r < M := Int.emod_lt_of_pos _ hM_pos
  let m : ℕ := n + r.toNat
  have hm_mem : m ∈ Set.Icc n (n + M - 1) := ⟨Nat.le_add_right n r.toNat, by omega⟩
  refine ⟨m, hm_mem, ?_⟩
  let qz : ℤ := ((k : ℤ) - n) / M
  have hdiv : (M : ℤ) * qz + r = (k : ℤ) - n := Int.mul_ediv_add_emod ((k : ℤ) - n) M
  have hm_int : (m : ℤ) = n + r := by omega
  rcases le_or_gt 0 qz with hq | hq
  · have hqz : (qz.toNat : ℤ) = qz := Int.toNat_of_nonneg hq
    have hk_eq_int : (k : ℤ) = (m : ℤ) + (qz.toNat : ℤ) * (M : ℤ) := by
      rw [hqz, hm_int]; linarith
    have hk_eq : k = m + qz.toNat * M := by exact_mod_cast hk_eq_int
    rw [hk_eq, hshift]
  · have hqz : ((-qz).toNat : ℤ) = -qz := Int.toNat_of_nonneg (by omega)
    have hm_eq_int : (m : ℤ) = (k : ℤ) + ((-qz).toNat : ℤ) * (M : ℤ) := by
      rw [hqz, hm_int]; linarith
    have hm_eq : m = k + (-qz).toNat * M := by exact_mod_cast hm_eq_int
    rw [hm_eq, hshift]

end ProductDefinitions

/-! ### Dye–Reich Lemmata and Weak Convergence Theorems -/

section DyeReich

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Weak fixed-point criterion for nonexpansive operators**: if $T : E \to E$ is $1$-Lipschitz
(nonexpansive) on a real inner product space, $v_n \rightharpoonup v$, $T(v_n) \rightharpoonup v$,
and $\|v_n\| - \|T(v_n)\| \to 0$, then $T(v) = v$. -/
theorem isFixedPt_of_tendsto_toWeakSpace_of_tendsto_norm_sub {T : E → E}
    (hT : LipschitzWith 1 T) {v : ℕ → E} {v_star : E}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E v_star)))
    (hTv : Tendsto (fun n ↦ toWeakSpace ℝ E (T (v n))) atTop (𝓝 (toWeakSpace ℝ E v_star)))
    (hnorm : Tendsto (fun n ↦ ‖v n‖ - ‖T (v n)‖) atTop (𝓝 0)) :
    v_star ∈ Function.fixedPoints T := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hv.isBounded_range_of_toWeakSpace
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hTv.isBounded_range_of_toWeakSpace
  have hsum_bdd : ∀ n : ℕ, ‖‖v n‖ + ‖T (v n)‖‖ ≤ |C| + |D| := fun n ↦ by
    have hv_le : ‖v n‖ ≤ |C| := (hC _ (Set.mem_range_self n)).trans (le_abs_self C)
    have hTv_le : ‖T (v n)‖ ≤ |D| := (hD _ (Set.mem_range_self n)).trans (le_abs_self D)
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hsq_diff : Tendsto (fun n ↦ ‖v n‖ ^ 2 - ‖T (v n)‖ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (‖v n‖ + ‖T (v n)‖) * (‖v n‖ - ‖T (v n)‖)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) ((hnorm.norm.const_mul (|C| + |D|)).trans (by simp))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hsum_bdd n) (norm_nonneg _)
    refine hmul.congr fun n ↦ ?_
    ring
  have hinner_v : Tendsto (fun n ↦ ⟪v_star, v n⟫_ℝ) atTop (𝓝 ⟪v_star, v_star⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv) (innerSL ℝ v_star)
  have hinner_Tv : Tendsto (fun n ↦ ⟪T v_star, T (v n)⟫_ℝ) atTop (𝓝 ⟪T v_star, v_star⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hTv) (innerSL ℝ (T v_star))
  have hlhs_tend :
      Tendsto (fun n ↦ 2 * ⟪v_star, v n⟫_ℝ - 2 * ⟪T v_star, T (v n)⟫_ℝ +
        ‖T v_star‖ ^ 2 - ‖v_star‖ ^ 2) atTop
        (𝓝 (2 * ⟪v_star, v_star⟫_ℝ - 2 * ⟪T v_star, v_star⟫_ℝ + ‖T v_star‖ ^ 2 - ‖v_star‖ ^ 2)) :=
    (((hinner_v.const_mul 2).sub (hinner_Tv.const_mul 2)).add tendsto_const_nhds).sub
      tendsto_const_nhds
  have hstep : ∀ n : ℕ,
      2 * ⟪v_star, v n⟫_ℝ - 2 * ⟪T v_star, T (v n)⟫_ℝ + ‖T v_star‖ ^ 2 - ‖v_star‖ ^ 2 ≤
        ‖v n‖ ^ 2 - ‖T (v n)‖ ^ 2 := fun n ↦ by
    have hd : ‖T (v n) - T v_star‖ ≤ ‖v n - v_star‖ := by
      simpa [dist_eq_norm] using hT.dist_le_mul (v n) v_star
    have hsq : ‖T (v n) - T v_star‖ ^ 2 ≤ ‖v n - v_star‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [norm_sub_sq_real (T (v n)) (T v_star), norm_sub_sq_real (v n) v_star,
      real_inner_comm v_star (v n), real_inner_comm (T v_star) (T (v n))] at hsq
    linarith
  have hlim_le :
      2 * ⟪v_star, v_star⟫_ℝ - 2 * ⟪T v_star, v_star⟫_ℝ + ‖T v_star‖ ^ 2 - ‖v_star‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs_tend hsq_diff (Eventually.of_forall hstep)
  rw [real_inner_self_eq_norm_sq] at hlim_le
  have hnorm_sq : ‖T v_star - v_star‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real (T v_star) v_star]
    linarith
  have hzero : T v_star - v_star = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (T v_star - v_star)])
  exact sub_eq_zero.mp hzero

/-- **Uniqueness of common fixed-point weak cluster limits**: if $(T_\alpha)_{\alpha \in I}$ are
$1$-Lipschitz (nonexpansive) on a real inner product space,
$x_1, x_2 \in \bigcap_{\alpha \in I} \mathrm{Fix}(T_\alpha)$, and two subsequences of the
unrestricted product $(P_n x)$ converge weakly to $x_1$ and $x_2$, then $x_1 = x_2$. -/
theorem eq_of_tendsto_subseq_toWeakSpace_unrestrictedProd {ι : Type*}
    (T : ι → E → E) (hT : ∀ α : ι, LipschitzWith 1 (T α)) (h : ℕ → ι) (x : E)
    {n₁ n₂ : ℕ → ℕ} (hn₁ : StrictMono n₁) (hn₂ : StrictMono n₂)
    {x₁ x₂ : E}
    (hx₁ : x₁ ∈ ⋂ α : ι, Function.fixedPoints (T α))
    (hx₂ : x₂ ∈ ⋂ α : ι, Function.fixedPoints (T α))
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T h (n₁ k) x)) atTop
      (𝓝 (toWeakSpace ℝ E x₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T h (n₂ k) x)) atTop
      (𝓝 (toWeakSpace ℝ E x₂))) :
    x₁ = x₂ :=
  (isFejerMonotone_unrestrictedProd T hT h x).eq_of_tendsto_subseq_toWeakSpace hn₁ hn₂ hx₁ hx₂
    hlim₁ hlim₂

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- **Dye–Reich block-extraction lemma**: given an $M$-quasi-periodic map $h : \mathbb{N} \to
\mathrm{Fin}\, m$ onto $\mathrm{Fin}\, m$ and a strictly increasing sequence $(n_k)_{k \ge 0}$ with
$n_k \ge n_{k-1} + M$ for $k \ge 1$, there exist a strictly increasing subsequence
$(n'_k)_{k \ge 0}$ and a block $l : \mathrm{Fin}\, M \to \mathrm{Fin}\, m$ with
$\mathrm{range}(l) = \mathrm{Fin}\, m$ matching $h$ on $\{n_{n'_k} + 1, \dots, n_{n'_k} + M\}$ and
factoring $P_{n_{n'_{k+1}}}$ through $P_{n_{n'_k}}$ and $l$. -/
theorem exists_strictMono_finSeq_of_isQuasiPeriodic {m M : ℕ} {h : ℕ → Fin m}
    (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_gap : ∀ k : ℕ, 1 ≤ k → n (k - 1) + M ≤ n k) :
    ∃ (n' : ℕ → ℕ) (l : Fin M → Fin m),
      StrictMono n' ∧
      Set.range l = Set.univ ∧
      (∀ k : ℕ, ∀ i : Fin M, h (n (n' k) + i.val + 1) = l i) ∧
      ∀ (T : Fin m → E → E) (k : ℕ),
        unrestrictedProd T h (n (n' (k + 1))) =
          rangeOpProd (fun j ↦ T (h j.toNat)) ((n (n' k) : ℤ) + M + 1) (n (n' (k + 1))) ∘
            finComp M (fun i ↦ T (l i)) ∘
              unrestrictedProd T h (n (n' k)) := by
  classical
  let blocks : ℕ → Fin M → Fin m := fun k i ↦ h (n k + i.val + 1)
  obtain ⟨l, hl_inf⟩ := Finite.exists_infinite_fiber blocks
  have hS : (blocks ⁻¹' {l}).Infinite := Set.infinite_coe_iff.mp hl_inf
  let n' : ℕ → ℕ := Nat.rec (Classical.choose (hS.exists_gt 0)) fun _ prev ↦
    Classical.choose (hS.exists_gt prev)
  have hn'_mono : StrictMono n' := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hS.exists_gt (n' k))).2
  have hn'_mem : ∀ k : ℕ, blocks (n' k) = l := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hS.exists_gt 0)).1
    | succ k => exact (Classical.choose_spec (hS.exists_gt (n' k))).1
  have hl_eq : ∀ k : ℕ, ∀ i : Fin M, h (n (n' k) + i.val + 1) = l i := fun k i ↦
    congrFun (hn'_mem k) i
  have hl_range : Set.range l = Set.univ := by
    ext a
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := honto a
    have ha_range : a ∈ Set.range h := ⟨t, ht⟩
    rw [← hqp.2 (n (n' 0) + 1)] at ha_range
    obtain ⟨j, hj, hj_eq⟩ := ha_range
    have hj_ge : n (n' 0) + 1 ≤ j := hj.1
    have hj_le : j ≤ n (n' 0) + 1 + M - 1 := hj.2
    have hj_lt : j - (n (n' 0) + 1) < M := by omega
    refine ⟨⟨j - (n (n' 0) + 1), hj_lt⟩, ?_⟩
    rw [← hl_eq 0 ⟨j - (n (n' 0) + 1), hj_lt⟩]
    have hj_id : n (n' 0) + (j - (n (n' 0) + 1)) + 1 = j := by omega
    rw [hj_id, hj_eq]
  refine ⟨n', l, hn'_mono, hl_range, hl_eq, fun T k ↦ ?_⟩
  have hstep_gap : ∀ a b : ℕ, a < b → n a + M ≤ n b := fun a b hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_iff_add_one_le.mp hab)
    induction d with
    | zero => simpa using hn_gap (a + 1) (by omega)
    | succ d ih =>
      have heq : (a + 1 + d) + 1 = a + 1 + (d + 1) := by omega
      have hlt : n (a + 1 + d) < n (a + 1 + (d + 1)) := heq ▸ hn_mono (Nat.lt_succ_self _)
      omega
  have hgap : n (n' k) + M ≤ n (n' (k + 1)) := hstep_gap (n' k) (n' (k + 1))
    (hn'_mono (Nat.lt_succ_self k))
  have hsplit1 := unrestrictedProd_split T h hgap
  have hsplit2 := unrestrictedProd_split T h (Nat.le_add_right (n (n' k)) M)
  have hmid :
      rangeOpProd (fun j ↦ T (h j.toNat)) ((n (n' k) : ℤ) + 1) ((n (n' k) + M : ℕ) : ℤ) =
        finComp M (fun i ↦ T (l i)) := by
    have haux : ∀ s : ℕ, (hs : s ≤ M) →
        rangeOpProd (fun j ↦ T (h j.toNat)) ((n (n' k) : ℤ) + 1) ((n (n' k) + s : ℕ) : ℤ) =
          finComp s (fun i : Fin s ↦ T (l ⟨i.val, lt_of_lt_of_le i.isLt hs⟩)) := fun s hs ↦ by
      induction s with
      | zero =>
        have hlt : ((n (n' k) + 0 : ℕ) : ℤ) < (n (n' k) : ℤ) + 1 := by omega
        rw [rangeOpProd_of_lt _ hlt, finComp_zero]
      | succ s ih =>
        have ih' := ih (Nat.le_of_succ_le hs)
        have hle : (n (n' k) : ℤ) + 1 ≤ ((n (n' k) + (s + 1) : ℕ) : ℤ) := by omega
        rw [rangeOpProd_of_le _ hle]
        have hsub : ((n (n' k) + (s + 1) : ℕ) : ℤ) - 1 = ((n (n' k) + s : ℕ) : ℤ) := by omega
        rw [hsub, ih', finComp_succ_last]
        have hidx_eq : ((n (n' k) + (s + 1) : ℕ) : ℤ).toNat = n (n' k) + s + 1 := by omega
        have hval : h (((n (n' k) + (s + 1) : ℕ) : ℤ).toNat) = l ⟨s, hs⟩ := by
          rw [hidx_eq]
          exact hl_eq k ⟨s, hs⟩
        congr 1
        exact congrArg T hval
    simpa using haux M le_rfl
  have heq_cast : ((n (n' k) + M : ℕ) : ℤ) + 1 = (n (n' k) : ℤ) + M + 1 := by omega
  rw [hsplit1, heq_cast, hsplit2, hmid]

/-- **Finite-product weak-cluster invariance**: if $(v_n)$ is bounded in a real inner product
space $E$, $(T_i)_{i=0}^{m-1}$ are strongly nonexpansive fixing $0$, $v_n \rightharpoonup v$, and
$\|(T_{i-1} \cdots T_0)(v_n)\| - \|(T_i \cdots T_0)(v_n)\| \to 0$ for every $i < m$, then
$(T_{m-1} \cdots T_0)(v_n) \rightharpoonup v$ and $v \in \bigcap_{i} \mathrm{Fix}(T_i)$. -/
theorem tendsto_toWeakSpace_finComp_of_isStronglyNonexpansive :
    ∀ (m : ℕ) (T : Fin m → E → E),
      (∀ i : Fin m, IsStronglyNonexpansive (T i)) →
      (∀ i : Fin m, T i 0 = 0) →
      ∀ {v : ℕ → E} {v_star : E},
        IsBounded (Set.range v) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E v_star)) →
        (∀ (i : ℕ) (hi : i < m), Tendsto (fun n ↦
          ‖finComp i (fun j : Fin i ↦ T ⟨j.val, lt_trans j.isLt hi⟩) (v n)‖ -
            ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) (v n)‖)
          atTop (𝓝 0)) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (finComp m T (v n))) atTop
          (𝓝 (toWeakSpace ℝ E v_star)) ∧
          v_star ∈ ⋂ i : Fin m, Function.fixedPoints (T i) := by
  intro m
  induction m with
  | zero =>
    intro T _ _ v v_star _ hv _
    exact ⟨hv, Set.mem_iInter.mpr fun i ↦ i.elim0⟩
  | succ m ih =>
    intro T hT hT0 v v_star hbdd hv hdiff
    let T' : Fin m → E → E := fun i ↦ T i.castSucc
    have hT' : ∀ i : Fin m, IsStronglyNonexpansive (T' i) := fun i ↦ hT i.castSucc
    have hT'0 : ∀ i : Fin m, T' i 0 = 0 := fun i ↦ hT0 i.castSucc
    have hdiff' : ∀ (i : ℕ) (hi : i < m), Tendsto (fun n ↦
        ‖finComp i (fun j : Fin i ↦ T' ⟨j.val, lt_trans j.isLt hi⟩) (v n)‖ -
          ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T' ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) (v n)‖)
        atTop (𝓝 0) := fun i hi ↦ hdiff i (Nat.lt_succ_of_lt hi)
    obtain ⟨ih_weak, ih_fix⟩ := ih T' hT' hT'0 hbdd hv hdiff'
    let u : ℕ → E := fun n ↦ finComp m T' (v n)
    have hfix0_T' : ∀ i : Fin m, (0 : E) ∈ Function.fixedPoints (T' i) := hT'0
    have hu_fix0 : finComp m T' 0 = 0 :=
      (iInter_fixedPoints_subset_fixedPoints_finComp m T' (Set.mem_iInter.mpr hfix0_T')).eq
    have hlip_prev : LipschitzWith 1 (finComp m T') :=
      lipschitzWith_one_finComp m T' fun i ↦ (hT' i).lipschitzWith_one
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hubdd : IsBounded (Set.range fun n ↦ u n - (0 : E)) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [sub_zero]
      have hd := hlip_prev.dist_le_mul (v n) 0
      rw [hu_fix0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hd
      exact hd.trans (hC _ (Set.mem_range_self n))
    have hlast_diff := hdiff m (Nat.lt_succ_self m)
    have hu_norm_diff : Tendsto (fun n ↦ ‖u n - 0‖ - ‖T (Fin.last m) (u n) - T (Fin.last m) 0‖)
        atTop (𝓝 0) := by
      refine hlast_diff.congr fun n ↦ ?_
      rw [sub_zero, hT0 (Fin.last m), sub_zero]
      have h1 : finComp m (fun j : Fin m ↦ T ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self m)⟩) (v n) =
          u n := rfl
      have h2 : finComp (m + 1)
          (fun j : Fin (m + 1) ↦ T ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_succ_self m)⟩) (v n) =
          T (Fin.last m) (u n) := by
        rw [finComp_succ_last, Function.comp_apply]
      rw [h1, h2]
    have hcondS :=
      (hT (Fin.last m)).satisfiesConditionS u (fun _ ↦ 0) hubdd hu_norm_diff
    have hres_last : Tendsto (fun n ↦ u n - T (Fin.last m) (u n)) atTop (𝓝 0) := by
      refine hcondS.congr fun n ↦ ?_
      rw [sub_zero, hT0 (Fin.last m), sub_zero]
    have hTu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (T (Fin.last m) (u n))) atTop
        (𝓝 (toWeakSpace ℝ E v_star)) := by
      have hres_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n - T (Fin.last m) (u n))) atTop
          (𝓝 (toWeakSpace ℝ E 0)) :=
        (toWeakSpaceCLM ℝ E).continuous.continuousAt.tendsto.comp hres_last
      have hsub := ih_weak.sub hres_weak
      simp only [map_zero, sub_zero] at hsub
      exact hsub.congr fun n ↦ by
        dsimp only [u]
        rw [← map_sub, sub_sub_cancel]
    have hlast_norm_diff : Tendsto (fun n ↦ ‖u n‖ - ‖T (Fin.last m) (u n)‖) atTop (𝓝 0) := by
      simpa only [sub_zero, hT0 (Fin.last m)] using hu_norm_diff
    have hv_last_fix : v_star ∈ Function.fixedPoints (T (Fin.last m)) :=
      isFixedPt_of_tendsto_toWeakSpace_of_tendsto_norm_sub (hT (Fin.last m)).lipschitzWith_one
        ih_weak hTu_weak hlast_norm_diff
    refine ⟨?_, ?_⟩
    · refine hTu_weak.congr fun n ↦ ?_
      rw [finComp_succ_last, Function.comp_apply]
    · rw [Set.mem_iInter] at ih_fix ⊢
      refine Fin.lastCases hv_last_fix ih_fix

omit [InnerProductSpace ℝ E] in
private lemma norm_finComp_le_prefix :
    ∀ (M s : ℕ) (hs : s ≤ M) (T : Fin M → E → E),
      (∀ i : Fin M, LipschitzWith 1 (T i)) → (∀ i : Fin M, T i 0 = 0) →
      ∀ y : E,
        ‖finComp M T y‖ ≤
          ‖finComp s (fun j : Fin s ↦ T ⟨j.val, lt_of_lt_of_le j.isLt hs⟩) y‖ := by
  intro M
  induction M with
  | zero =>
    intro s hs T _ _ y
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    exact le_rfl
  | succ M ih =>
    intro s hs T hT hT0 y
    by_cases hsm : s = M + 1
    · subst hsm
      exact le_rfl
    · have hs' : s ≤ M := Nat.le_of_lt_succ (lt_of_le_of_ne hs hsm)
      have h1 : ‖finComp (M + 1) T y‖ ≤
          ‖finComp M (fun j : Fin M ↦ T j.castSucc) y‖ := by
        rw [finComp_succ_last, Function.comp_apply]
        have hd := (hT (Fin.last M)).dist_le_mul (finComp M (fun j ↦ T j.castSucc) y) 0
        rwa [hT0 (Fin.last M), NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hd
      have h2 := ih s hs' (fun j ↦ T j.castSucc) (fun j ↦ hT j.castSucc)
        (fun j ↦ hT0 j.castSucc) y
      exact h1.trans h2

private lemma exists_strictMono_tendsto_toWeakSpace_of_mapClusterPt [CompleteSpace E]
    {u : ℕ → E} (hbdd : IsBounded (Set.range u)) {v : E}
    (hclust : MapClusterPt (toWeakSpace ℝ E v) atTop (fun n ↦ toWeakSpace ℝ E (u n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E v)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let K : Set E := closure (Submodule.span ℝ (Set.range u)) ∩ Metric.closedBall 0 R
  have hK_sep : TopologicalSpace.IsSeparable K :=
    (Set.countable_range u).isSeparable.span.closure.mono Set.inter_subset_left
  have hK_cl : IsClosed K := isClosed_closure.inter Metric.isClosed_closedBall
  have hK_conv : Convex ℝ K :=
    (Submodule.span ℝ (Set.range u)).convex.closure.inter (convex_closedBall 0 R)
  have hK_bdd : IsBounded K := Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hK_comp : IsCompact (toWeakSpace ℝ E '' K) := by
    rw [← hK_cl.closure_eq, hK_conv.toWeakSpace_closure ℝ]
    exact TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hK_bdd
  have hu_mem : ∀ n : ℕ, u n ∈ K := fun n ↦
    ⟨subset_closure (Submodule.subset_span (Set.mem_range_self n)),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hR _ (Set.mem_range_self n))⟩
  have hv_mem : toWeakSpace ℝ E v ∈ toWeakSpace ℝ E '' K := by
    have hv_cl : toWeakSpace ℝ E v ∈ closure (Set.range fun n ↦ toWeakSpace ℝ E (u n)) :=
      mem_closure_iff_clusterPt.mpr (by
        rw [← Filter.map_top (f := fun n ↦ toWeakSpace ℝ E (u n))]
        exact hclust.mono (Filter.map_mono le_top))
    exact hK_comp.isClosed.closure_subset_iff.mpr
      (Set.range_subset_iff.mpr fun n ↦ Set.mem_image_of_mem _ (hu_mem n)) hv_cl
  have _ : TopologicalSpace.MetrizableSpace (toWeakSpace ℝ E '' K) :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hK_sep hK_comp
  let uK : ℕ → ↥(toWeakSpace ℝ E '' K) := fun n ↦
    ⟨toWeakSpace ℝ E (u n), Set.mem_image_of_mem _ (hu_mem n)⟩
  let vK : ↥(toWeakSpace ℝ E '' K) := ⟨toWeakSpace ℝ E v, hv_mem⟩
  have hclustK : MapClusterPt vK atTop uK := by
    rw [MapClusterPt, clusterPt_iff_nonempty]
    intro U hU V hV
    rw [nhds_subtype_eq_comap] at hU
    obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
    have hfreq : ∃ᶠ n in atTop, toWeakSpace ℝ E (u n) ∈ W := hclust.frequently hW
    obtain ⟨n, hnW, hnV⟩ := (hfreq.and_eventually (mem_map.mp hV)).exists
    exact ⟨uK n, hWU hnW, hnV⟩
  obtain ⟨φ, hφ, hlimK⟩ := hclustK.tendsto_subseq
  exact ⟨φ, hφ, (continuous_subtypeVal.tendsto vK).comp hlimK⟩

/-- **Weak cluster fixed-point lemma for $M$-quasi-periodic products**: if $(T_i)_{i=0}^{m-1}$
are strongly nonexpansive on a real Hilbert space $E$ with $0 \in \bigcap_i \mathrm{Fix}(T_i)$ and
$h : \mathbb{N} \to \mathrm{Fin}\, m$ is $M$-quasi-periodic onto $\mathrm{Fin}\, m$, then every
weak cluster point of $(P_n x)$ lies in $\bigcap_i \mathrm{Fix}(T_i)$. -/
theorem mem_iInter_fixedPoints_of_mapClusterPt_unrestrictedProd [CompleteSpace E] {m M : ℕ}
    (T : Fin m → E → E) (hT : ∀ i : Fin m, IsStronglyNonexpansive (T i))
    (hT0 : ∀ i : Fin m, T i 0 = 0)
    {h : ℕ → Fin m} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (x v : E)
    (hclust : MapClusterPt (toWeakSpace ℝ E v) atTop
      (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x))) :
    v ∈ ⋂ i : Fin m, Function.fixedPoints (T i) := by
  let u : ℕ → E := fun n ↦ unrestrictedProd T h n x
  have hlip : ∀ i : Fin m, LipschitzWith 1 (T i) := fun i ↦ (hT i).lipschitzWith_one
  have hfejer0 : Metric.IsFejerMonotone (⋂ i : Fin m, Function.fixedPoints (T i)) u :=
    isFejerMonotone_unrestrictedProd T hlip h x
  have hz0 : (0 : E) ∈ ⋂ i : Fin m, Function.fixedPoints (T i) :=
    Set.mem_iInter.mpr hT0
  have hbdd : IsBounded (Set.range u) := hfejer0.isBounded_range ⟨0, hz0⟩
  obtain ⟨mSeq, hmSeq_mono, hmSeq_weak⟩ :=
    exists_strictMono_tendsto_toWeakSpace_of_mapClusterPt hbdd hclust
  let nSeq : ℕ → ℕ := fun k ↦ mSeq (k * M)
  have hnSeq_mono : StrictMono nSeq := fun a b hab ↦
    hmSeq_mono (Nat.mul_lt_mul_of_pos_right hab hqp.pos)
  have hmono_add : ∀ a d : ℕ, mSeq a + d ≤ mSeq (a + d) := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hlt : mSeq (a + d) < mSeq (a + (d + 1)) := hmSeq_mono (by omega)
      omega
  have hnSeq_gap : ∀ k : ℕ, 1 ≤ k → nSeq (k - 1) + M ≤ nSeq k := fun k hk ↦ by
    dsimp only [nSeq]
    have hmul : (k - 1) * M + M = k * M := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      calc (k - 1) * M + M = (k - 1 + 1) * M := by ring
        _ = k * M := by rw [hk1]
    rw [← hmul]
    exact hmono_add ((k - 1) * M) M
  obtain ⟨n', l, hn'_mono, hl_range, _, hfactor⟩ :=
    exists_strictMono_finSeq_of_isQuasiPeriodic (E := E) hqp honto hnSeq_mono hnSeq_gap
  let vSub : ℕ → E := fun k ↦ u (nSeq (n' k))
  have hvSub_bdd : IsBounded (Set.range vSub) :=
    hbdd.subset (Set.range_subset_iff.mpr fun k ↦ Set.mem_range_self _)
  have hvSub_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (vSub k)) atTop (𝓝 (toWeakSpace ℝ E v)) := by
    have hidx : Tendsto (fun k ↦ n' k * M) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ ?_⟩
      have h1 : B ≤ n' k := hk.trans (hn'_mono.id_le k)
      calc B = B * 1 := (mul_one B).symm
        _ ≤ n' k * M := Nat.mul_le_mul h1 hqp.pos
    exact hmSeq_weak.comp hidx
  have hnorm_lim : ∃ L : ℝ, Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 L) := by
    obtain ⟨L, -, hL⟩ := hfejer0.exists_tendsto_dist hz0
    exact ⟨L, by simpa only [dist_zero_right] using hL⟩
  obtain ⟨L, hL⟩ := hnorm_lim
  have hL_sub : Tendsto (fun k ↦ ‖vSub k‖) atTop (𝓝 L) :=
    hL.comp (hnSeq_mono.comp hn'_mono).tendsto_atTop
  have hL_next : Tendsto (fun k ↦ ‖u (nSeq (n' (k + 1)))‖) atTop (𝓝 L) :=
    hL_sub.comp (tendsto_add_atTop_nat 1)
  have hdiff_prefix : ∀ (i : ℕ) (hi : i < M), Tendsto (fun k ↦
      ‖finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)‖ -
        ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T (l ⟨j.val, lt_of_lt_of_le j.isLt hi⟩))
          (vSub k)‖) atTop (𝓝 0) := by
    intro i hi
    have hle1 : ∀ k : ℕ, ‖u (nSeq (n' (k + 1)))‖ ≤ ‖finComp M (fun r ↦ T (l r)) (vSub k)‖ :=
      fun k ↦ by
        dsimp only [u, vSub]
        rw [hfactor T k, Function.comp_apply, Function.comp_apply]
        let tail := rangeOpProd (fun j ↦ T (h j.toNat)) ((nSeq (n' k) : ℤ) + M + 1)
          (nSeq (n' (k + 1)))
        have htail_lip : LipschitzWith 1 tail :=
          lipschitzWith_one_rangeOpProd _ (fun j ↦ hlip _) _ _
        have htail_0 : tail 0 = 0 :=
          (mem_fixedPoints_rangeOpProd _ (fun j _ ↦ hT0 (h j.toNat))).eq
        have hd := htail_lip.dist_le_mul
          (finComp M (fun r ↦ T (l r)) (unrestrictedProd T h (nSeq (n' k)) x)) 0
        rwa [htail_0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hd
    have hle2 : ∀ k : ℕ, ‖finComp M (fun r ↦ T (l r)) (vSub k)‖ ≤
        ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T (l ⟨j.val, lt_of_lt_of_le j.isLt hi⟩))
          (vSub k)‖ := fun k ↦
      norm_finComp_le_prefix M (i + 1) hi (fun r ↦ T (l r)) (fun r ↦ hlip _) (fun r ↦ hT0 _)
        (vSub k)
    have hle3 : ∀ k : ℕ,
        ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T (l ⟨j.val, lt_of_lt_of_le j.isLt hi⟩)) (vSub k)‖ ≤
          ‖finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)‖ := fun k ↦ by
      rw [finComp_succ_last, Function.comp_apply]
      have hd := (hlip (l ⟨i, hi⟩)).dist_le_mul
        (finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)) 0
      rwa [hT0 (l ⟨i, hi⟩), NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hd
    have hle4 : ∀ k : ℕ,
        ‖finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)‖ ≤ ‖vSub k‖ := by
      intro k
      have hl_lip := lipschitzWith_one_finComp i
        (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) fun j ↦ hlip _
      have h0 := (iInter_fixedPoints_subset_fixedPoints_finComp i
        (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩))
        (Set.mem_iInter.mpr fun j ↦ hT0 _)).eq
      have hd := hl_lip.dist_le_mul (vSub k) 0
      rwa [h0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hd
    have hnonneg : ∀ k : ℕ, 0 ≤
        ‖finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)‖ -
          ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T (l ⟨j.val, lt_of_lt_of_le j.isLt hi⟩))
            (vSub k)‖ := fun k ↦ sub_nonneg.mpr (hle3 k)
    have hupper : ∀ k : ℕ,
        ‖finComp i (fun j : Fin i ↦ T (l ⟨j.val, lt_trans j.isLt hi⟩)) (vSub k)‖ -
          ‖finComp (i + 1) (fun j : Fin (i + 1) ↦ T (l ⟨j.val, lt_of_lt_of_le j.isLt hi⟩))
            (vSub k)‖ ≤
          ‖vSub k‖ - ‖u (nSeq (n' (k + 1)))‖ := fun k ↦ by
      linarith [hle1 k, hle2 k, hle3 k, hle4 k]
    exact squeeze_zero hnonneg hupper (by simpa [sub_self] using hL_sub.sub hL_next)
  obtain ⟨_, hv_fix_l⟩ := tendsto_toWeakSpace_finComp_of_isStronglyNonexpansive M
    (fun r ↦ T (l r)) (fun r ↦ hT (l r)) (fun r ↦ hT0 (l r)) hvSub_bdd hvSub_weak hdiff_prefix
  rw [Set.mem_iInter] at hv_fix_l ⊢
  intro a
  have ha : a ∈ Set.range l := by rw [hl_range]; exact Set.mem_univ _
  obtain ⟨r, rfl⟩ := ha
  exact hv_fix_l r

/-- **Dye–Reich convergence theorem for $M$-quasi-periodic unrestricted products**: let
$(T_i)_{i=0}^{m-1}$ be strongly nonexpansive operators on a real Hilbert space $E$ with
$\bigcap_i \mathrm{Fix}(T_i) \ne \emptyset$, and let $h : \mathbb{N} \to \mathrm{Fin}\, m$ be
$M$-quasi-periodic onto $\mathrm{Fin}\, m$. Then for every $x \in E$, $(P_n x)$ converges weakly
to a unique common fixed point $x_* \in \bigcap_i \mathrm{Fix}(T_i)$. -/
theorem tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic [CompleteSpace E] {m M : ℕ}
    (T : Fin m → E → E) (hT : ∀ i : Fin m, IsStronglyNonexpansive (T i))
    (hfix : (⋂ i : Fin m, Function.fixedPoints (T i)).Nonempty)
    {h : ℕ → Fin m} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, Function.fixedPoints (T i) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  obtain ⟨z, hz⟩ := hfix
  let T' : Fin m → E → E := fun i y ↦ T i (y + z) - z
  have hT' : ∀ i : Fin m, IsStronglyNonexpansive (T' i) := fun i ↦ (hT i).comp_shift z
  have hT'0 : ∀ i : Fin m, T' i 0 = 0 := fun i ↦ by
    dsimp only [T']
    rw [zero_add, (Set.mem_iInter.mp hz i).eq, sub_self]
  have hshift_prod : ∀ n : ℕ, unrestrictedProd T' h n (x - z) = unrestrictedProd T h n x - z := by
    intro n
    induction n with
    | zero =>
      simp only [unrestrictedProd_zero, T', sub_add_cancel]
    | succ n ih =>
      simp only [unrestrictedProd_succ, Function.comp_apply, T']
      rw [ih, sub_add_cancel]
  have hlip : ∀ i : Fin m, LipschitzWith 1 (T i) := fun i ↦ (hT i).lipschitzWith_one
  have hfejer := isFejerMonotone_unrestrictedProd T hlip h x
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace ⟨z, hz⟩ fun φ hφ w hw ↦ ?_
  have hw_sub : Tendsto (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T' h (φ k) (x - z))) atTop
      (𝓝 (toWeakSpace ℝ E (w - z))) := by
    have hconst : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ E z) atTop (𝓝 (toWeakSpace ℝ E z)) :=
      tendsto_const_nhds
    have hsub := hw.sub hconst
    rw [← map_sub] at hsub
    exact hsub.congr fun k ↦ by rw [← map_sub, hshift_prod]
  have hclust : MapClusterPt (toWeakSpace ℝ E (w - z)) atTop
      (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T' h n (x - z))) := by
    have hm :
        Filter.map (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T' h (φ k) (x - z))) atTop ≤
          Filter.map (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T' h n (x - z))) atTop := by
      have hcomp :
          (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T' h (φ k) (x - z))) =
            (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T' h n (x - z))) ∘ φ := rfl
      rw [hcomp, ← Filter.map_map]
      exact Filter.map_mono hφ.tendsto_atTop
    exact ClusterPt.mono hw_sub.mapClusterPt hm
  have hw_fix' :=
    mem_iInter_fixedPoints_of_mapClusterPt_unrestrictedProd T' hT' hT'0 hqp honto (x - z) (w - z)
      hclust
  rw [Set.mem_iInter] at hw_fix' ⊢
  intro i
  have hi := (hw_fix' i).eq
  dsimp only [T'] at hi
  rw [sub_add_cancel, sub_eq_iff_eq_add, sub_add_cancel] at hi
  exact hi

/-- **Dye–Reich two-operator unrestricted product theorem**: let $T_0, T_1$ be strongly
nonexpansive operators on a real Hilbert space $E$ with $\mathrm{Fix}(T_0) \cap \mathrm{Fix}(T_1)
\ne \emptyset$, and let $h : \mathbb{N} \to \mathrm{Fin}\, 2$ visit both $0$ and $1$ infinitely
often. Then for every $x \in E$, $(P_n x)$ converges weakly to a unique common fixed point
$x_* \in \mathrm{Fix}(T_0) \cap \mathrm{Fix}(T_1)$. -/
theorem tendsto_toWeakSpace_unrestrictedProd_two [CompleteSpace E]
    (T : Fin 2 → E → E) (hT : ∀ i : Fin 2, IsStronglyNonexpansive (T i))
    (hfix : (⋂ i : Fin 2, Function.fixedPoints (T i)).Nonempty)
    {h : ℕ → Fin 2} (hinf : ∀ i : Fin 2, (h ⁻¹' {i}).Infinite)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin 2, Function.fixedPoints (T i) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) := by
  classical
  let F : Set E := ⋂ i : Fin 2, Function.fixedPoints (T i)
  let u : ℕ → E := fun n ↦ unrestrictedProd T h n x
  have hlip : ∀ i : Fin 2, LipschitzWith 1 (T i) := fun i ↦ (hT i).lipschitzWith_one
  have hfejer : Metric.IsFejerMonotone F u := isFejerMonotone_unrestrictedProd T hlip h x
  have hfix' : F.Nonempty := hfix
  obtain ⟨z₀, hz₀⟩ := hfix'
  have hbdd : IsBounded (Set.range u) := hfejer.isBounded_range ⟨z₀, hz₀⟩
  let S : Set ℕ := {n : ℕ | h n ≠ h (n + 1)}
  have hS_above : ∀ N : ℕ, ∃ n ∈ S, N ≤ n := fun N ↦ by
    obtain ⟨a, ha0, haN⟩ := (hinf 0).exists_gt N
    have hex1 : ∃ b : ℕ, a < b ∧ h b = 1 := by
      obtain ⟨b, hb1, hba⟩ := (hinf 1).exists_gt a
      exact ⟨b, hba, hb1⟩
    let c : ℕ := Nat.find hex1
    have hc_spec : a < c ∧ h c = 1 := Nat.find_spec hex1
    have hc1_ge : a ≤ c - 1 := by omega
    have hcm1_ne : h (c - 1) ≠ 1 := by
      by_cases hca : c - 1 = a
      · rw [hca]
        have ha_eq : h a = 0 := ha0
        rw [ha_eq]
        decide
      · have hlt : a < c - 1 := by omega
        have hnot : ¬ (a < c - 1 ∧ h (c - 1) = 1) := Nat.find_min hex1 (by omega)
        intro heq
        exact hnot ⟨hlt, heq⟩
    refine ⟨c - 1, ?_, le_trans haN.le hc1_ge⟩
    change h (c - 1) ≠ h (c - 1 + 1)
    rw [show c - 1 + 1 = c by omega, hc_spec.2]
    exact hcm1_ne
  have hS_inf : S.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
    obtain ⟨n, hnS, hnN⟩ := hS_above (N + 1)
    exact ⟨n, hnS, by omega⟩
  let s : ℕ → ℕ := Nat.rec (Nat.find hS_inf.nonempty) fun _ prev ↦
    Nat.find (hS_inf.exists_gt prev)
  have hs_mem : ∀ k : ℕ, s k ∈ S := fun k ↦ by
    cases k with
    | zero => exact Nat.find_spec hS_inf.nonempty
    | succ k => exact (Nat.find_spec (hS_inf.exists_gt (s k))).1
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun (k : ℕ) ↦ by
    have hspec := Nat.find_spec (hS_inf.exists_gt (s k))
    exact hspec.2
  have hs_no_gap : ∀ (k m : ℕ), s k < m → m < s (k + 1) → m ∉ S := fun k m h1 h2 hmS ↦ by
    have hnot := Nat.find_min (hS_inf.exists_gt (s k)) h2
    exact hnot ⟨hmS, h1⟩
  have hs_min0 : ∀ m : ℕ, m < s 0 → m ∉ S := fun m hm hmS ↦
    Nat.find_min hS_inf.nonempty hm hmS
  have hswitch_const : ∀ (φ : ℕ → ℕ) (w : E), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E w)) →
      ∀ (i₀ : Fin 2), (∀ k : ℕ, h (φ k) = i₀) → w ∈ Function.fixedPoints (T i₀) := by
    intro φ w hφ hw_lim i₀ hi₀
    have hnorm_lim : ∃ L : ℝ, Tendsto (fun n ↦ ‖u n - z₀‖) atTop (𝓝 L) :=
      hfejer.exists_tendsto_dist hz₀ |>.imp fun L h ↦ by simpa only [dist_eq_norm] using h.2
    obtain ⟨L, hL⟩ := hnorm_lim
    have hbdd_shift : IsBounded (Set.range fun k ↦ u (φ (k + 1) - 1) - z₀) := by
      rw [isBounded_iff_forall_norm_le]
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      refine ⟨|C| + ‖z₀‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : ‖u (φ (k + 1) - 1)‖ ≤ |C| :=
        (hC _ (Set.mem_range_self _)).trans (le_abs_self C)
      have htri : ‖u (φ (k + 1) - 1) - z₀‖ ≤ ‖u (φ (k + 1) - 1)‖ + ‖z₀‖ := norm_sub_le _ _
      dsimp only
      linarith
    have hge1 : ∀ k : ℕ, 1 ≤ φ (k + 1) := fun k ↦ by
      have h0 : 0 ≤ φ 0 := Nat.zero_le _
      have hlt : φ 0 < φ (k + 1) := hφ (Nat.succ_pos k)
      omega
    have hdiff_shift : Tendsto (fun k ↦
        ‖u (φ (k + 1) - 1) - z₀‖ - ‖T i₀ (u (φ (k + 1) - 1)) - T i₀ z₀‖) atTop (𝓝 0) := by
      have hz₀_fix : T i₀ z₀ = z₀ := (Set.mem_iInter.mp hz₀ i₀).eq
      have hsub1 : Tendsto (fun k ↦ φ (k + 1) - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by
          have hk1 : B + 1 ≤ φ (k + 1) := by
            have hle : k + 1 ≤ φ (k + 1) := hφ.id_le (k + 1)
            omega
          omega⟩
      have hL1 := hL.comp hsub1
      have hL2 := hL.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
      have hsub_t : Tendsto (fun k ↦ ‖u (φ (k + 1) - 1) - z₀‖ - ‖u (φ (k + 1)) - z₀‖)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using hL1.sub hL2
      refine hsub_t.congr fun k ↦ ?_
      have hk1 : 1 ≤ φ (k + 1) := hge1 k
      have hu_eq : u (φ (k + 1)) = T i₀ (u (φ (k + 1) - 1)) := by
        have hpred : φ (k + 1) = (φ (k + 1) - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        dsimp only [u]
        conv_lhs => rw [hpred, unrestrictedProd_succ, Function.comp_apply, ← hpred, hi₀ (k + 1)]
      rw [hz₀_fix, ← hu_eq]
    have hcondS := (hT i₀).satisfiesConditionS (fun k ↦ u (φ (k + 1) - 1)) (fun _ ↦ z₀)
      hbdd_shift hdiff_shift
    have hres_shift : Tendsto (fun k ↦ u (φ (k + 1) - 1) - T i₀ (u (φ (k + 1) - 1)))
        atTop (𝓝 0) := by
      have hz₀_fix : T i₀ z₀ = z₀ := (Set.mem_iInter.mp hz₀ i₀).eq
      refine hcondS.congr fun k ↦ ?_
      rw [hz₀_fix]
      abel
    have hprev_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ (k + 1) - 1))) atTop
        (𝓝 (toWeakSpace ℝ E w)) := by
      have hstep_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ (k + 1) - 1) - u (φ (k + 1))))
          atTop (𝓝 (toWeakSpace ℝ E 0)) := by
        refine (toWeakSpaceCLM ℝ E).continuous.continuousAt.tendsto.comp ?_
        refine hres_shift.congr fun k ↦ ?_
        have hk1 : 1 ≤ φ (k + 1) := hge1 k
        have hu_eq : u (φ (k + 1)) = T i₀ (u (φ (k + 1) - 1)) := by
          have hpred : φ (k + 1) = (φ (k + 1) - 1) + 1 := (Nat.sub_add_cancel hk1).symm
          dsimp only [u]
          conv_lhs => rw [hpred, unrestrictedProd_succ, Function.comp_apply, ← hpred, hi₀ (k + 1)]
        rw [hu_eq]
      have hnext_weak := hw_lim.comp (tendsto_add_atTop_nat 1)
      have hadd := hstep_weak.add hnext_weak
      simp only [map_zero, zero_add] at hadd
      exact hadd.congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [← map_add, sub_add_cancel]
    exact isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero (hT i₀).lipschitzWith_one
      hprev_weak (tendsto_zero_iff_norm_tendsto_zero.mp hres_shift)
  have hnext_fix : ∀ (φ : ℕ → ℕ) (w : E), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E w)) →
      ∀ (i₁ : Fin 2), (∀ k : ℕ, h (φ k + 1) = i₁) → w ∈ Function.fixedPoints (T i₁) := by
    intro φ w hφ hw_lim i₁ hi₁
    have hnorm_lim : ∃ L : ℝ, Tendsto (fun n ↦ ‖u n - z₀‖) atTop (𝓝 L) :=
      hfejer.exists_tendsto_dist hz₀ |>.imp fun L h ↦ by simpa only [dist_eq_norm] using h.2
    obtain ⟨L, hL⟩ := hnorm_lim
    have hbdd_shift : IsBounded (Set.range fun k ↦ u (φ k) - z₀) := by
      rw [isBounded_iff_forall_norm_le]
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
      refine ⟨|C| + ‖z₀‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 : ‖u (φ k)‖ ≤ |C| := (hC _ (Set.mem_range_self _)).trans (le_abs_self C)
      have htri : ‖u (φ k) - z₀‖ ≤ ‖u (φ k)‖ + ‖z₀‖ := norm_sub_le _ _
      dsimp only
      linarith
    have hdiff_next : Tendsto (fun k ↦
        ‖u (φ k) - z₀‖ - ‖T i₁ (u (φ k)) - T i₁ z₀‖) atTop (𝓝 0) := by
      have hz₀_fix : T i₁ z₀ = z₀ := (Set.mem_iInter.mp hz₀ i₁).eq
      have hL1 := hL.comp hφ.tendsto_atTop
      have hphi1 : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ by
          have hle : k ≤ φ k := hφ.id_le k
          omega⟩
      have hL2 := hL.comp hphi1
      have hsub_t : Tendsto (fun k ↦ ‖u (φ k) - z₀‖ - ‖u (φ k + 1) - z₀‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using hL1.sub hL2
      refine hsub_t.congr fun k ↦ ?_
      have hu_eq : u (φ k + 1) = T i₁ (u (φ k)) := by
        dsimp only [u]
        rw [unrestrictedProd_succ, Function.comp_apply, hi₁ k]
      rw [hz₀_fix, ← hu_eq]
    have hcondS := (hT i₁).satisfiesConditionS (fun k ↦ u (φ k)) (fun _ ↦ z₀)
      hbdd_shift hdiff_next
    have hres_next : Tendsto (fun k ↦ u (φ k) - T i₁ (u (φ k))) atTop (𝓝 0) := by
      have hz₀_fix : T i₁ z₀ = z₀ := (Set.mem_iInter.mp hz₀ i₁).eq
      refine hcondS.congr fun k ↦ ?_
      rw [hz₀_fix]
      abel
    exact isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero (hT i₁).lipschitzWith_one
      hw_lim (tendsto_zero_iff_norm_tendsto_zero.mp hres_next)
  have hfejer_s : Metric.IsFejerMonotone F (fun k ↦ u (s k)) := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz k
    have hs_le : s k ≤ s (k + 1) := (hs_mono (Nat.lt_succ_self k)).le
    exact hfejer.dist_le_of_le hz hs_le
  have hs_cluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (s (φ k)))) atTop (𝓝 (toWeakSpace ℝ E w)) →
      w ∈ F := by
    intro φ hφ w hw_lim
    obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber (fun k ↦ h (s (φ k)))
    have hS0 : ((fun k ↦ h (s (φ k))) ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀_inf
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hS0.exists_gt 0)) fun _ prev ↦
      Classical.choose (hS0.exists_gt prev)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hS0.exists_gt (ψ k))).2
    have hψ_eq : ∀ k : ℕ, h (s (φ (ψ k))) = i₀ := fun k ↦ by
      cases k with
      | zero => exact (Classical.choose_spec (hS0.exists_gt 0)).1
      | succ k => exact (Classical.choose_spec (hS0.exists_gt (ψ k))).1
    have hw_sub : Tendsto (fun k ↦ toWeakSpace ℝ E (u (s (φ (ψ k))))) atTop
        (𝓝 (toWeakSpace ℝ E w)) := hw_lim.comp hψ_mono.tendsto_atTop
    have hw0 : w ∈ Function.fixedPoints (T i₀) :=
      hswitch_const (fun k ↦ s (φ (ψ k))) w (hs_mono.comp (hφ.comp hψ_mono)) hw_sub i₀ hψ_eq
    let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
    have hi₁_eq : ∀ k : ℕ, h (s (φ (ψ k)) + 1) = i₁ := fun k ↦ by
      have hne := hs_mem (φ (ψ k))
      change h (s (φ (ψ k))) ≠ h (s (φ (ψ k)) + 1) at hne
      rw [hψ_eq k] at hne
      let jval : Fin 2 := h (s (φ (ψ k)) + 1)
      change jval = i₁
      have hne' : i₀ ≠ jval := hne
      have hj2 := jval.isLt
      fin_cases i₀
      · have hif : (if (0 : Fin 2) = 0 then (1 : Fin 2) else 0) = 1 := by decide
        change jval = if (0 : Fin 2) = 0 then 1 else 0
        rw [hif]
        have h0 : jval.val ≠ 0 := fun h0 ↦ hne' (Fin.ext h0.symm)
        exact Fin.ext (by omega)
      · have hif : (if (1 : Fin 2) = 0 then (1 : Fin 2) else 0) = 0 := by decide
        change jval = if (1 : Fin 2) = 0 then 1 else 0
        rw [hif]
        have h1 : jval.val ≠ 1 := fun h1 ↦ hne' (Fin.ext h1.symm)
        exact Fin.ext (by omega)
    have hw1 : w ∈ Function.fixedPoints (T i₁) :=
      hnext_fix (fun k ↦ s (φ (ψ k))) w (hs_mono.comp (hφ.comp hψ_mono)) hw_sub i₁ hi₁_eq
    rw [Set.mem_iInter]
    intro i
    fin_cases i <;> fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.isValue] at hw0 hw1 ⊢ <;>
      first | exact hw0 | exact hw1
  obtain ⟨w_star, ⟨hw_star_mem, hs_lim⟩, _⟩ :=
    hfejer_s.existsUnique_mem_and_tendsto_toWeakSpace hfix hs_cluster
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix fun φ hφ v hv_lim ↦ ?_
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber (fun k ↦ h (φ k))
  have hS0 : ((fun k ↦ h (φ k)) ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀_inf
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hS0.exists_gt 0)) fun _ prev ↦
    Classical.choose (hS0.exists_gt prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hS0.exists_gt (ψ k))).2
  have hψ_eq : ∀ k : ℕ, h (φ (ψ k)) = i₀ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hS0.exists_gt 0)).1
    | succ k => exact (Classical.choose_spec (hS0.exists_gt (ψ k))).1
  have hv_sub : Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ (ψ k)))) atTop (𝓝 (toWeakSpace ℝ E v)) :=
    hv_lim.comp hψ_mono.tendsto_atTop
  have hv_fix : v ∈ Function.fixedPoints (T i₀) :=
    hswitch_const (fun k ↦ φ (ψ k)) v (hφ.comp hψ_mono) hv_sub i₀ hψ_eq
  have hb_ex : ∀ j : ℕ, ∃ k : ℕ, φ (ψ j) ≤ s k ∧ ∀ t < k, s t < φ (ψ j) := fun j ↦ by
    have hex : ∃ k : ℕ, φ (ψ j) ≤ s k := ⟨φ (ψ j), hs_mono.id_le _⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht ↦ not_le.mp (Nat.find_min hex ht)⟩
  let b : ℕ → ℕ := fun j ↦ Classical.choose (hb_ex j)
  have hb_le : ∀ j : ℕ, φ (ψ j) ≤ s (b j) := fun j ↦ (Classical.choose_spec (hb_ex j)).1
  have hb_min : ∀ j t : ℕ, t < b j → s t < φ (ψ j) := fun j t ht ↦
    (Classical.choose_spec (hb_ex j)).2 t ht
  have hb_no_switch : ∀ (j m : ℕ), φ (ψ j) ≤ m → m < s (b j) → m ∉ S := fun j m hm1 hm2 ↦ by
    cases hb0 : b j with
    | zero =>
      rw [hb0] at hm2
      exact hs_min0 m hm2
    | succ k =>
      rw [hb0] at hm2
      have hlt_sk : s k < φ (ψ j) := hb_min j k (by rw [hb0]; exact Nat.lt_succ_self k)
      exact hs_no_gap k m (lt_of_lt_of_le hlt_sk hm1) hm2
  have hconst_block : ∀ (j m : ℕ), φ (ψ j) ≤ m → m ≤ s (b j) → h m = i₀ := by
    intro j m hm1 hm2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm1
    subst hd
    clear hm1
    revert hm2
    induction d with
    | zero =>
      intro _
      simpa using hψ_eq j
    | succ d ih =>
      intro hm2
      have hlt_s : φ (ψ j) + d < s (b j) := by omega
      have hnotS := hb_no_switch j (φ (ψ j) + d) (Nat.le_add_right _ _) hlt_s
      change ¬ (h (φ (ψ j) + d) ≠ h (φ (ψ j) + d + 1)) at hnotS
      rw [not_ne_iff] at hnotS
      rw [← add_assoc, ← hnotS]
      exact ih (by omega)
  have hnorm_block : ∀ j : ℕ, ‖u (s (b j)) - v‖ ≤ ‖u (φ (ψ j)) - v‖ := fun j ↦ by
    have hstep : ∀ d : ℕ, φ (ψ j) + d ≤ s (b j) →
        ‖u (φ (ψ j) + d) - v‖ ≤ ‖u (φ (ψ j)) - v‖ := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd_le
        have ih' := ih (by omega)
        have hh_eq : h (φ (ψ j) + d + 1) = i₀ :=
          hconst_block j (φ (ψ j) + d + 1) (by omega) hd_le
        have hu_succ : u (φ (ψ j) + (d + 1)) = T i₀ (u (φ (ψ j) + d)) := by
          dsimp only [u]
          rw [show φ (ψ j) + (d + 1) = (φ (ψ j) + d) + 1 by omega, unrestrictedProd_succ,
            Function.comp_apply, hh_eq]
        have hstep_le : ‖T i₀ (u (φ (ψ j) + d)) - v‖ ≤ ‖u (φ (ψ j) + d) - v‖ := by
          have hd := (hlip i₀).dist_le_mul (u (φ (ψ j) + d)) v
          rwa [hv_fix.eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hd
        rw [hu_succ]
        exact hstep_le.trans ih'
    have hdiff_eq : φ (ψ j) + (s (b j) - φ (ψ j)) = s (b j) := Nat.add_sub_of_le (hb_le j)
    simpa only [hdiff_eq] using hstep (s (b j) - φ (ψ j)) (by omega)
  have hb_tend : Tendsto b atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨s B + 1, fun j hj ↦ ?_⟩
    by_contra hlt
    have hleB : b j ≤ B := (not_le.mp hlt).le
    have hs_le : s (b j) ≤ s B := hs_mono.monotone hleB
    have hphi_ge : s B + 1 ≤ φ (ψ j) := hj.trans ((hφ.comp hψ_mono).id_le j)
    have := hb_le j
    omega
  have hv_eq : v = w_star := by
    by_contra hne
    obtain ⟨L, -, hL_dist⟩ := hfejer.exists_tendsto_dist hw_star_mem
    have hL : Tendsto (fun n ↦ ‖u n - w_star‖) atTop (𝓝 L) := by
      simpa only [dist_eq_norm] using hL_dist
    have hs_b_lim : Tendsto (fun j ↦ toWeakSpace ℝ E (u (s (b j)))) atTop
        (𝓝 (toWeakSpace ℝ E w_star)) :=
      hs_lim.comp hb_tend
    have hlim_sb : Tendsto (fun j ↦ ‖u (s (b j)) - w_star‖) atTop (𝓝 L) :=
      hL.comp (hs_mono.tendsto_atTop.comp hb_tend)
    have hlim_phi : Tendsto (fun j ↦ ‖u (φ (ψ j)) - w_star‖) atTop (𝓝 L) :=
      hL.comp (hφ.comp hψ_mono).tendsto_atTop
    have hlt1 :
        liminf (fun j ↦ ‖u (s (b j)) - w_star‖) atTop <
          liminf (fun j ↦ ‖u (s (b j)) - v‖) atTop :=
      liminf_norm_sub_lt_of_tendsto_toWeakSpace hs_b_lim hne
    have hlt2 :
        liminf (fun j ↦ ‖u (φ (ψ j)) - v‖) atTop <
          liminf (fun j ↦ ‖u (φ (ψ j)) - w_star‖) atTop :=
      liminf_norm_sub_lt_of_tendsto_toWeakSpace hv_sub (Ne.symm hne)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hbdd_below_sb : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖u (s (b j)) - v‖) :=
      isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
    have hphi_le : ∀ j : ℕ, ‖u (φ (ψ j)) - v‖ ≤ |C| + ‖v‖ := fun j ↦ by
      have h1 : ‖u (φ (ψ j))‖ ≤ |C| := (hC _ (Set.mem_range_self _)).trans (le_abs_self C)
      have htri : ‖u (φ (ψ j)) - v‖ ≤ ‖u (φ (ψ j))‖ + ‖v‖ := norm_sub_le _ _
      linarith
    have hcobdd_phi : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ ‖u (φ (ψ j)) - v‖) :=
      isCoboundedUnder_ge_of_le atTop hphi_le
    have hle_mid :
        liminf (fun j ↦ ‖u (s (b j)) - v‖) atTop ≤
          liminf (fun j ↦ ‖u (φ (ψ j)) - v‖) atTop :=
      liminf_le_liminf (Eventually.of_forall hnorm_block) hbdd_below_sb hcobdd_phi
    rw [hlim_sb.liminf_eq] at hlt1
    rw [hlim_phi.liminf_eq] at hlt2
    linarith
  exact hv_eq ▸ hw_star_mem

end DyeReich

end PaperLib.StronglyNonexpansive
