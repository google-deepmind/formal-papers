module

public import PaperLib.Dynamics.Attractor.Continuity
public import PaperLib.Dynamics.Interval.UnimodalMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Real

/-!
# Domain-Restricted Discrete Attractors and Period-Doubling Cascade Carriers

This module defines domain-restricted discrete metric attractors, proves dense-basin uniqueness
and hyperbolic periodic-orbit attraction, and introduces saddle-node and period-doubling cascade
carriers for the logistic family $L_r(x) = r x (1 - x)$:

1. **Domain-restricted discrete metric attractors (`Dynamics.IsDiscreteAttractorOn`)**:
   complete `_def`/`_iff` and projection APIs, global equivalence with
   `Dynamics.IsDiscreteAttractor` on `Set.univ`, dense-basin uniqueness
   (`Dynamics.IsDiscreteAttractorOn.eq_of_dense_basin`), characterization of finite discrete
   attractors as single periodic orbits
   (`Dynamics.IsDiscreteAttractorOn.exists_minimalPeriod_orbit_of_finite`), and sufficient
   conditions for hyperbolic periodic orbits
   (`Dynamics.isDiscreteAttractorOn_hyperbolic_periodicOrbit`).
2. **Saddle-node and logistic cascade carriers**:
   smooth non-degenerate saddle-node bifurcations of any period $k \ge 1$
   (`Dynamics.HasSmoothNondegSaddleNode`), the derivative-only period $k > 1$ condition
   (`Dynamics.HasNondegSaddleNode`), stable periodic attractors of the logistic map
   (`Dynamics.IsLogisticStablePeriodicAttractor`), the periodic and hyperbolic parameter loci
   (`Dynamics.logisticPeriodicParamSet`, `Dynamics.logisticHyperbolicParamSet`),
   period-doubling cascades defined as the connected components of
   `Dynamics.logisticPeriodicParamSet` (`Dynamics.IsLogisticCascade`), and basic examples
   (`Dynamics.zero_mem_logisticHyperbolicParamSet`,
   `Dynamics.not_isDiscreteAttractorOn_id_singleton`).

## Main declarations

- `Dynamics.IsDiscreteAttractorOn`, `Dynamics.isDiscreteAttractorOn_def`,
  `Dynamics.isDiscreteAttractorOn_iff`, `Dynamics.isDiscreteAttractorOn_univ_iff`,
  `Dynamics.IsDiscreteAttractorOn.eq_of_dense_basin`,
  `Dynamics.IsDiscreteAttractorOn.exists_minimalPeriod_orbit_of_finite`,
  `Dynamics.isDiscreteAttractorOn_hyperbolic_periodicOrbit`.
- `Dynamics.HasSmoothNondegSaddleNode`, `Dynamics.hasSmoothNondegSaddleNode_iff`,
  `Dynamics.HasNondegSaddleNode`, `Dynamics.hasNondegSaddleNode_def`,
  `Dynamics.hasNondegSaddleNode_iff`.
- `Dynamics.IsLogisticStablePeriodicAttractor`, `Dynamics.logisticPeriodicParamSet`,
  `Dynamics.logisticHyperbolicParamSet`,
  `Dynamics.logisticHyperbolicParamSet_subset_logisticPeriodicParamSet`,
  `Dynamics.IsLogisticCascade`, `Dynamics.IsLogisticCascade.ordConnected`,
  `Dynamics.IsLogisticCascade.eq_of_not_disjoint`.
- `Dynamics.zero_mem_logisticHyperbolicParamSet`,
  `Dynamics.not_isDiscreteAttractorOn_id_singleton`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace Dynamics

/-! ### 1. Domain-restricted discrete metric attractors and dense-basin uniqueness -/

section DomainAttractor

variable {X : Type*} [MetricSpace X]

/-- A subset $A \subseteq D$ of a metric space is a **domain-restricted discrete metric attractor**
for $f : X \to X$ on $D$ if $A$ is compact, $f(A) = A$, $A$ admits a dense forward orbit of $f$,
and there exists an attraction radius $r > 0$ such that every $x \in D \cap B_r(A)$ satisfies
$\mathrm{infDist}(f^{[n]}(x), A) \to 0$ as $n \to \infty$. -/
@[expose]
def IsDiscreteAttractorOn (D : Set X) (f : X → X) (A : Set X) : Prop :=
  A ⊆ D ∧ IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
    ∃ r > 0, ∀ x ∈ D ∩ Metric.cthickening r A,
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)

/-- Definitional equality for `Dynamics.IsDiscreteAttractorOn`. -/
lemma isDiscreteAttractorOn_def (D : Set X) (f : X → X) (A : Set X) :
    IsDiscreteAttractorOn D f A =
      (A ⊆ D ∧ IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
        ∃ r > 0, ∀ x ∈ D ∩ Metric.cthickening r A,
          Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsDiscreteAttractorOn`. -/
lemma isDiscreteAttractorOn_iff {D : Set X} {f : X → X} {A : Set X} :
    IsDiscreteAttractorOn D f A ↔
      A ⊆ D ∧ IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
        ∃ r > 0, ∀ x ∈ D ∩ Metric.cthickening r A,
          Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0) :=
  Iff.rfl

/-- Every domain-restricted discrete metric attractor on $D$ is contained in $D$. -/
lemma IsDiscreteAttractorOn.subset {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : A ⊆ D :=
  h.1

/-- Every domain-restricted discrete metric attractor is compact. -/
lemma IsDiscreteAttractorOn.isCompact {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : IsCompact A :=
  h.2.1

/-- Every domain-restricted discrete metric attractor is closed. -/
lemma IsDiscreteAttractorOn.isClosed {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : IsClosed A :=
  h.2.1.isClosed

/-- Every domain-restricted discrete metric attractor is nonempty. -/
lemma IsDiscreteAttractorOn.nonempty {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : A.Nonempty :=
  h.2.2.2.1.nonempty

/-- Every domain-restricted discrete metric attractor satisfies $f(A) = A$. -/
lemma IsDiscreteAttractorOn.image_eq {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : f '' A = A :=
  h.2.2.1

/-- Every domain-restricted discrete metric attractor is forward-invariant under $f$. -/
lemma IsDiscreteAttractorOn.mapsTo {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : MapsTo f A A := by
  intro x hx
  rw [← h.2.2.1]
  exact ⟨x, hx, rfl⟩

/-- Every domain-restricted discrete metric attractor contains a dense forward orbit of $f$. -/
lemma IsDiscreteAttractorOn.hasDenseForwardOrbitOn {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : HasDenseForwardOrbitOn f A :=
  h.2.2.2.1

/-- Every domain-restricted discrete metric attractor attracts $D \cap B_r(A)$ for some $r > 0$. -/
lemma IsDiscreteAttractorOn.exists_cthickening_tendsto {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) :
    ∃ r > 0, ∀ x ∈ D ∩ Metric.cthickening r A,
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0) :=
  h.2.2.2.2

/-- Packages a domain-restricted discrete metric attractor as an element of
`TopologicalSpace.NonemptyCompacts X`. -/
@[expose]
def IsDiscreteAttractorOn.toNonemptyCompacts {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : NonemptyCompacts X :=
  ⟨⟨A, h.isCompact⟩, h.nonempty⟩

@[simp, grind =]
lemma IsDiscreteAttractorOn.coe_toNonemptyCompacts {D : Set X} {f : X → X} {A : Set X}
    (h : IsDiscreteAttractorOn D f A) : (h.toNonemptyCompacts : Set X) = A :=
  rfl

/-- Domain-restricted attraction on `Set.univ` coincides with `Dynamics.IsDiscreteAttractor`. -/
theorem isDiscreteAttractorOn_univ_iff {f : X → X} {A : Set X} :
    IsDiscreteAttractorOn Set.univ f A ↔ IsDiscreteAttractor f A := by
  simp only [isDiscreteAttractorOn_iff, isDiscreteAttractor_iff, subset_univ, true_and, univ_inter]

/-- Auxiliary containment lemma: if $B$ is closed with $f(B) = B$ and $B \subseteq
\overline{\mathrm{orbit}(x_0)}$ for some $x_0 \in B$ whose forward orbit satisfies
$\mathrm{infDist}(f^{[n]}(x_0), A) \to 0$ toward a nonempty closed forward-invariant set $A$, then
$B \subseteq A$. -/
private lemma subset_of_dense_orbit_tendsto_infDist {f : X → X} {A B : Set X} {x₀ : X}
    (hA_cl : IsClosed A) (hA_ne : A.Nonempty) (hA_maps : MapsTo f A A)
    (hB_img : f '' B = B) (hx₀B : x₀ ∈ B)
    (hB_dense : B ⊆ closure (Set.range fun n : ℕ ↦ f^[n] x₀))
    (htend : Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x₀) A) atTop (𝓝 0)) :
    B ⊆ A := by
  have hx₀A : x₀ ∈ A := by
    by_contra hx₀_notA
    have hmem_range : ∀ z ∈ B \ A, z ∈ Set.range fun n : ℕ ↦ f^[n] x₀ := by
      intro z ⟨hzB, hz_notA⟩
      have hdz_pos : 0 < Metric.infDist z A :=
        (hA_cl.notMem_iff_infDist_pos hA_ne).mp hz_notA
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) (Metric.infDist z A / 2) (half_pos hdz_pos)
      by_contra hz_not_orb
      have hfar : ∀ n : ℕ, 0 < dist z (f^[n] x₀) := fun n ↦
        dist_pos.mpr fun heq ↦ hz_not_orb ⟨n, heq.symm⟩
      let δ : ℝ :=
        if hK0 : K = 0 then Metric.infDist z A / 2
        else min (Metric.infDist z A / 2)
          ((Finset.range K).inf' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩
            fun n ↦ dist z (f^[n] x₀))
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with hK0
        · exact half_pos hdz_pos
        · exact lt_min (half_pos hdz_pos)
            ((Finset.lt_inf'_iff _).mpr fun n _ ↦ hfar n)
      obtain ⟨y, ⟨n, rfl⟩, hdist_lt⟩ := Metric.mem_closure_iff.mp (hB_dense hzB) δ hδ_pos
      rcases lt_or_ge n K with hn_lt | hn_ge
      · have hK0 : K ≠ 0 := by omega
        have hle1 : δ ≤ (Finset.range K).inf' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩
            fun m ↦ dist z (f^[m] x₀) := by
          simp only [δ, hK0, ↓reduceDIte]
          exact min_le_right _ _
        have hle2 := Finset.inf'_le (f := fun m ↦ dist z (f^[m] x₀)) (Finset.mem_range.mpr hn_lt)
        linarith
      · have hδ_le : δ ≤ Metric.infDist z A / 2 := by
          dsimp only [δ]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
        have hfn_lt : Metric.infDist (f^[n] x₀) A < Metric.infDist z A / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hK n hn_ge
        have htri : Metric.infDist z A ≤ Metric.infDist (f^[n] x₀) A + dist z (f^[n] x₀) :=
          Metric.infDist_le_infDist_add_dist
        linarith
    obtain ⟨w, hwB, hfw⟩ : x₀ ∈ f '' B := hB_img.symm ▸ hx₀B
    have hw_notA : w ∉ A := fun hwA ↦ hx₀_notA (hfw ▸ hA_maps hwA)
    obtain ⟨m, rfl⟩ := hmem_range w ⟨hwB, hw_notA⟩
    have hper : Function.IsPeriodicPt f (m + 1) x₀ := by
      change f^[m + 1] x₀ = x₀
      rw [Function.iterate_succ_apply']
      exact hfw
    have hd0_pos : 0 < Metric.infDist x₀ A :=
      (hA_cl.notMem_iff_infDist_pos hA_ne).mp hx₀_notA
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (Metric.infDist x₀ A / 2) (half_pos hd0_pos)
    have hmul_ge : N ≤ (m + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos m)
    have hiter_eq : f^[(m + 1) * N] x₀ = x₀ := hper.mul_const N
    have hlt := hN ((m + 1) * N) hmul_ge
    rw [hiter_eq, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hlt
    linarith
  have horb_sub : (Set.range fun n : ℕ ↦ f^[n] x₀) ⊆ A := by
    rintro _ ⟨n, rfl⟩
    exact hA_maps.iterate n hx₀A
  exact hB_dense.trans (closure_minimal horb_sub hA_cl)

/-- **Dense-Basin Uniqueness of Domain-Restricted Attractors**: if $A$ is a domain-restricted
discrete metric attractor on $D$ whose basin of attraction
$\{x \in D \mid \mathrm{infDist}(f^{[n]}(x), A) \to 0\}$ is dense in $D$ (`D ⊆ closure ...`), then
every domain-restricted discrete metric attractor $B$ on $D$ equals $A$. -/
theorem IsDiscreteAttractorOn.eq_of_dense_basin {D : Set X} {f : X → X} {A B : Set X}
    (hA : IsDiscreteAttractorOn D f A) (hB : IsDiscreteAttractorOn D f B)
    (hdense : D ⊆ closure {x ∈ D | Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)}) :
    B = A := by
  obtain ⟨rA, hrA, hattrA⟩ := hA.exists_cthickening_tendsto
  obtain ⟨rB, hrB, hattrB⟩ := hB.exists_cthickening_tendsto
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  obtain ⟨z, ⟨hzD, hz_tendA⟩, hzb₀⟩ :=
    Metric.mem_closure_iff.mp (hdense (hB.subset hb₀)) rB hrB
  have hz_memB : z ∈ D ∩ Metric.cthickening rB B :=
    ⟨hzD, Metric.mem_cthickening_of_dist_le z b₀ rB B hb₀ (dist_comm b₀ z ▸ hzb₀.le)⟩
  have hz_tendB : Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] z) B) atTop (𝓝 0) :=
    hattrB z hz_memB
  have hex_inter : (A ∩ B).Nonempty := by
    choose a haA hadist using fun n : ℕ ↦
      hA.isCompact.exists_infDist_eq_dist hA.nonempty (f^[n] z)
    obtain ⟨w, hwA, φ, hφ_mono, hφ_tend⟩ := hA.isCompact.tendsto_subseq haA
    have hfn_tend : Tendsto (fun k : ℕ ↦ f^[φ k] z) atTop (𝓝 w) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hd1 : Tendsto (fun k : ℕ ↦ dist (f^[φ k] z) (a (φ k))) atTop (𝓝 0) := by
        have hcomp := hz_tendA.comp hφ_mono.tendsto_atTop
        dsimp only [Function.comp_def] at hcomp
        simpa only [← hadist] using hcomp
      have hd2 : Tendsto (fun k : ℕ ↦ dist (a (φ k)) w) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hφ_tend
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_triangle (f^[φ k] z) (a (φ k)) w) ?_
      simpa using hd1.add hd2
    have hinf_w : Metric.infDist w B = 0 := by
      have hcont : Continuous (fun y : X ↦ Metric.infDist y B) :=
        Metric.continuous_infDist_pt B
      exact tendsto_nhds_unique ((hcont.tendsto w).comp hfn_tend)
        (hz_tendB.comp hφ_mono.tendsto_atTop)
    exact ⟨w, hwA, (hB.isClosed.mem_iff_infDist_zero hB.nonempty).mpr hinf_w⟩
  obtain ⟨w, hwA, hwB⟩ := hex_inter
  obtain ⟨x₀, hx₀B, hx₀_dense⟩ := hB.hasDenseForwardOrbitOn
  obtain ⟨y, ⟨N, rfl⟩, hyw⟩ := Metric.mem_closure_iff.mp (hx₀_dense hwB) rA hrA
  have hfNx₀_mem : f^[N] x₀ ∈ D ∩ Metric.cthickening rA A :=
    ⟨hB.subset (hB.mapsTo.iterate N hx₀B),
      Metric.mem_cthickening_of_dist_le (f^[N] x₀) w rA A hwA (dist_comm w _ ▸ hyw.le)⟩
  have hx₀_tendA : Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x₀) A) atTop (𝓝 0) := by
    have hshift := hattrA (f^[N] x₀) hfNx₀_mem
    have heq : (fun n : ℕ ↦ Metric.infDist (f^[n] (f^[N] x₀)) A) =
        fun n : ℕ ↦ Metric.infDist (f^[n + N] x₀) A := by
      ext n; rw [Function.iterate_add_apply]
    rw [heq] at hshift
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  have hBA : B ⊆ A := subset_of_dense_orbit_tendsto_infDist
    hA.isClosed hA.nonempty hA.mapsTo hB.image_eq hx₀B hx₀_dense hx₀_tendA
  obtain ⟨a₀, ha₀A, ha₀_dense⟩ := hA.hasDenseForwardOrbitOn
  obtain ⟨u, ⟨M, rfl⟩, huw⟩ := Metric.mem_closure_iff.mp (ha₀_dense hwA) rB hrB
  have hfMa₀_mem : f^[M] a₀ ∈ D ∩ Metric.cthickening rB B :=
    ⟨hA.subset (hA.mapsTo.iterate M ha₀A),
      Metric.mem_cthickening_of_dist_le (f^[M] a₀) w rB B hwB (dist_comm w _ ▸ huw.le)⟩
  have ha₀_tendB : Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] a₀) B) atTop (𝓝 0) := by
    have hshift := hattrB (f^[M] a₀) hfMa₀_mem
    have heq : (fun n : ℕ ↦ Metric.infDist (f^[n] (f^[M] a₀)) B) =
        fun n : ℕ ↦ Metric.infDist (f^[n + M] a₀) B := by
      ext n; rw [Function.iterate_add_apply]
    rw [heq] at hshift
    exact (tendsto_add_atTop_iff_nat M).mp hshift
  have hAB : A ⊆ B := subset_of_dense_orbit_tendsto_infDist
    hB.isClosed hB.nonempty hB.mapsTo hA.image_eq ha₀A ha₀_dense ha₀_tendB
  exact Subset.antisymm hBA hAB

/-- Every **finite** domain-restricted discrete metric attractor $A$ of $f$ is the single periodic
orbit $\{f^{[j]}(p) \mid j < k\}$ of a periodic point $p \in A$ of minimal period $k \ge 1$. -/
theorem IsDiscreteAttractorOn.exists_minimalPeriod_orbit_of_finite {D : Set X} {f : X → X}
    {A : Set X} (hA : IsDiscreteAttractorOn D f A) (hfin : A.Finite) :
    ∃ p ∈ A, ∃ k ≥ 1, Function.minimalPeriod f p = k ∧
      A = (fun j : Fin k ↦ f^[j.val] p) '' Set.univ := by
  obtain ⟨p, hpA, hp_dense⟩ := hA.hasDenseForwardOrbitOn
  have horb_sub : (Set.range fun n : ℕ ↦ f^[n] p) ⊆ A := by
    rintro _ ⟨n, rfl⟩
    exact hA.mapsTo.iterate n hpA
  have horb_cl : IsClosed (Set.range fun n : ℕ ↦ f^[n] p) :=
    (hfin.subset horb_sub).isClosed
  have hA_eq_range : A = Set.range fun n : ℕ ↦ f^[n] p :=
    Subset.antisymm (hp_dense.trans horb_cl.closure_eq.le) horb_sub
  obtain ⟨w, hwA, hfw⟩ := hA.image_eq.symm ▸ hpA
  obtain ⟨m, rfl⟩ : w ∈ Set.range fun n : ℕ ↦ f^[n] p := hA_eq_range ▸ hwA
  have hper : Function.IsPeriodicPt f (m + 1) p := by
    change f^[m + 1] p = p
    rw [Function.iterate_succ_apply']
    exact hfw
  let k := Function.minimalPeriod f p
  have hk_pos : 1 ≤ k :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨m + 1, Nat.succ_pos m, hper⟩
  refine ⟨p, hpA, k, hk_pos, rfl, Subset.antisymm ?_ ?_⟩
  · rw [hA_eq_range]
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨n % k, Nat.mod_lt n hk_pos⟩, trivial, ?_⟩
    change f^[n % k] p = f^[n] p
    exact Function.iterate_mod_minimalPeriod_eq
  · rintro _ ⟨j, -, rfl⟩
    exact hA.mapsTo.iterate j.val hpA

end DomainAttractor

/-! ### 2. Hyperbolic periodic attractors, saddle-node bifurcations, and logistic cascades -/

section HyperbolicAndCascades

private lemma contDiff_one_iterate_real {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∀ k : ℕ, ContDiff ℝ 1 (f^[k])
  | 0 => contDiff_id
  | k + 1 => by simpa only [Function.iterate_succ'] using hf.comp (contDiff_one_iterate_real hf k)

/-- **Hyperbolic Attracting Periodic Orbit Theorem**: if $f : \mathbb{R} \to \mathbb{R}$ is $C^1$,
$p$ is a periodic point of period $k \ge 1$ with $|(f^{[k]})'(p)| < 1$, and its orbit
$\mathcal{O} = \{f^{[j]}(p) \mid j < k\}$ lies in $D \subseteq \mathbb{R}$, then $\mathcal{O}$ is a
domain-restricted discrete metric attractor on $D$. -/
theorem isDiscreteAttractorOn_hyperbolic_periodicOrbit {D : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hper : Function.IsPeriodicPt f k p)
    (hderiv : |deriv (f^[k]) p| < 1) (hD : ∀ j < k, f^[j] p ∈ D) :
    IsDiscreteAttractorOn D f ((fun j : Fin k ↦ f^[j.val] p) '' Set.univ) := by
  set O : Set ℝ := (fun j : Fin k ↦ f^[j.val] p) '' Set.univ
  have hk0 : 0 < k := hk
  have hper_eq : f^[k] p = p := hper
  have hO_finite : O.Finite := Set.finite_univ.image _
  have hO_compact : IsCompact O := hO_finite.isCompact
  have hO_sub : O ⊆ D := by rintro _ ⟨j, -, rfl⟩; exact hD j.val j.isLt
  have hO_inv : f '' O = O := by
    ext y
    constructor
    · rintro ⟨_, ⟨j, -, rfl⟩, rfl⟩
      rw [← Function.iterate_succ_apply' f j.val p]
      by_cases hlt : j.val + 1 < k
      · exact ⟨⟨j.val + 1, hlt⟩, trivial, rfl⟩
      · have heq : j.val.succ = k := by omega
        rw [heq, hper_eq]
        exact ⟨⟨0, hk0⟩, trivial, rfl⟩
    · rintro ⟨j, -, rfl⟩
      rcases Nat.eq_zero_or_pos j.val with h0 | hpos
      · refine ⟨f^[k - 1] p, ⟨⟨k - 1, by omega⟩, trivial, rfl⟩, ?_⟩
        change f (f^[k - 1] p) = f^[j.val] p
        rw [← Function.iterate_succ_apply' f (k - 1) p, show (k - 1).succ = k by omega, hper_eq, h0]
        rfl
      · refine ⟨f^[j.val - 1] p, ⟨⟨j.val - 1, by omega⟩, trivial, rfl⟩, ?_⟩
        change f (f^[j.val - 1] p) = f^[j.val] p
        rw [← Function.iterate_succ_apply' f (j.val - 1) p, show (j.val - 1).succ = j.val by omega]
  have hO_dense : HasDenseForwardOrbitOn f O := by
    refine ⟨p, ⟨⟨0, hk0⟩, trivial, rfl⟩, ?_⟩
    rintro _ ⟨j, -, rfl⟩
    exact subset_closure ⟨j.val, rfl⟩
  have hfk_cd : ContDiff ℝ 1 (f^[k]) := contDiff_one_iterate_real hf k
  set θ := (|deriv (f^[k]) p| + 1) / 2 with hθ_def
  have hθ_lt : θ < 1 := by rw [hθ_def]; linarith
  have hθ_nonneg : 0 ≤ θ := by rw [hθ_def]; linarith [abs_nonneg (deriv (f^[k]) p)]
  have hθ_gt : |deriv (f^[k]) p| < θ := by rw [hθ_def]; linarith
  have hd_cont : Continuous (deriv (f^[k])) := hfk_cd.continuous_deriv (by norm_num)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
    Metric.eventually_nhds_iff.mp (hd_cont.abs.continuousAt.eventually (gt_mem_nhds hθ_gt))
  have hlip : ∀ x, |x - p| ≤ ρ₀ / 2 → |(f^[k]) x - p| ≤ θ * |x - p| := by
    intro x hx
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f^[k]) (deriv (f^[k])) hlt
        hfk_cd.continuous.continuousOn
        (fun y _ ↦ ((hfk_cd.differentiable (by norm_num)) y).hasDerivAt)
      have hdiff : (f^[k]) x - p = deriv (f^[k]) c * (x - p) := by
        have hne : p - x ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        rw [hper_eq] at this; linarith
      rw [hdiff, abs_mul]
      have hcd : dist c p < ρ₀ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hc.2])]
        have : p - x ≤ ρ₀ / 2 := by rw [abs_of_neg (by linarith)] at hx; linarith
        linarith [hc.1]
      exact mul_le_mul_of_nonneg_right (hρ₀ hcd).le (abs_nonneg _)
    · simp [hper_eq]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f^[k]) (deriv (f^[k])) hgt
        hfk_cd.continuous.continuousOn
        (fun y _ ↦ ((hfk_cd.differentiable (by norm_num)) y).hasDerivAt)
      have hdiff : (f^[k]) x - p = deriv (f^[k]) c * (x - p) := by
        have hne : x - p ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        rw [hper_eq] at this; linarith
      rw [hdiff, abs_mul]
      have hcd : dist c p < ρ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
        have : x - p ≤ ρ₀ / 2 := by rw [abs_of_pos (by linarith)] at hx; linarith
        linarith [hc.2]
      exact mul_le_mul_of_nonneg_right (hρ₀ hcd).le (abs_nonneg _)
  have hp_tend : ∀ y, |y - p| ≤ ρ₀ / 2 →
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] y) O) atTop (𝓝 0) := by
    intro y hy
    have hpow_le : ∀ m : ℕ, |(f^[k])^[m] y - p| ≤ θ ^ m * |y - p| ∧
        |(f^[k])^[m] y - p| ≤ ρ₀ / 2 := by
      intro m
      induction m with
      | zero => simp [hy]
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hlip ((f^[k])^[m] y) ih.2
        have h2 : θ * |(f^[k])^[m] y - p| ≤ θ ^ (m + 1) * |y - p| := by
          rw [pow_succ']
          exact (mul_le_mul_of_nonneg_left ih.1 hθ_nonneg).trans_eq (mul_assoc _ _ _).symm
        refine ⟨h1.trans h2, h1.trans ?_⟩
        calc θ * |(f^[k])^[m] y - p| ≤ 1 * (ρ₀ / 2) :=
            mul_le_mul hθ_lt.le ih.2 (abs_nonneg _) zero_le_one
          _ = ρ₀ / 2 := one_mul _
    have hkm_tend : Tendsto (fun m : ℕ ↦ (f^[k])^[m] y) atTop (𝓝 p) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
        (by simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt).mul_const |y - p|)
      rw [Real.dist_eq]
      exact (hpow_le m).1
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrem : ∀ r : Fin k,
        Tendsto (fun m : ℕ ↦ f^[r.val] ((f^[k])^[m] y)) atTop (𝓝 (f^[r.val] p)) := fun r ↦
      ((hf.continuous.iterate r.val).tendsto p).comp hkm_tend
    choose M hM using fun r : Fin k ↦ (Metric.tendsto_atTop.mp (hrem r)) ε hε
    let M₀ : ℕ := Finset.univ.sup M
    refine ⟨M₀ * k, fun n hn ↦ ?_⟩
    let m := n / k
    let r : Fin k := ⟨n % k, Nat.mod_lt n hk0⟩
    have hm_ge : M r ≤ m := (Finset.le_sup (Finset.mem_univ r)).trans
      ((Nat.le_div_iff_mul_le hk0).mpr hn)
    have hn_eq : f^[n] y = f^[r.val] ((f^[k])^[m] y) := by
      have hdiv : n = r.val + k * m := (Nat.mod_add_div n k).symm
      rw [hdiv, Function.iterate_add_apply, Function.iterate_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, hn_eq]
    have hmemO : f^[r.val] p ∈ O := ⟨r, trivial, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmemO).trans_lt (hM r m hm_ge)
  have hpull : ∀ j : Fin k, ∃ δ > 0, ∀ x, dist x (f^[j.val] p) < δ →
      |f^[k - j.val] x - p| ≤ ρ₀ / 2 := by
    intro j
    have htarget_eq : f^[k - j.val] (f^[j.val] p) = p := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel j.isLt.le, hper_eq]
    have hcont : ContinuousAt (f^[k - j.val]) (f^[j.val] p) :=
      (hf.continuous.iterate (k - j.val)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ρ₀ / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hlt := hδ hx
    rw [htarget_eq, Real.dist_eq] at hlt
    exact hlt.le
  choose δ hδ_pos hδ_pull using hpull
  have hFin_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  let δ₀ : ℝ := (Finset.univ.inf' hFin_ne δ) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ ↦ hδ_pos j)
  refine ⟨hO_sub, hO_compact, hO_inv, hO_dense, δ₀, hδ₀_pos, fun x ⟨_, hx_cthick⟩ ↦ ?_⟩
  have hO_ne : O.Nonempty := ⟨p, ⟨⟨0, hk0⟩, trivial, rfl⟩⟩
  obtain ⟨q, hqO, hxq⟩ := hO_compact.exists_infDist_eq_dist hO_ne x
  obtain ⟨j, -, rfl⟩ := hqO
  have hinf_le : Metric.infDist x O ≤ δ₀ := by
    rw [Metric.mem_cthickening_iff] at hx_cthick
    rw [Metric.infDist]
    exact (ENNReal.toReal_le_of_le_ofReal hδ₀_pos.le hx_cthick)
  have hdist_lt : dist x (f^[j.val] p) < δ j := by
    rw [← hxq]
    calc Metric.infDist x O ≤ δ₀ := hinf_le
      _ < 2 * δ₀ := by linarith
      _ = Finset.univ.inf' hFin_ne δ := mul_div_cancel₀ _ two_ne_zero
      _ ≤ δ j := Finset.inf'_le _ (Finset.mem_univ j)
  have hshift := hp_tend (f^[k - j.val] x) (hδ_pull j x hdist_lt)
  have heq : (fun n : ℕ ↦ Metric.infDist (f^[n] (f^[k - j.val] x)) O) =
      fun n : ℕ ↦ Metric.infDist (f^[n + (k - j.val)] x) O := by
    ext n; rw [Function.iterate_add_apply]
  rw [heq] at hshift
  exact (tendsto_add_atTop_iff_nat (k - j.val)).mp hshift

/-- A parametric family $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies the
derivative-only **non-degenerate saddle-node condition of period $k > 1$** at $(\mu_0, p_0)$ if
$p_0$ has minimal period $k > 1$ under $f_{\mu_0}$ and the $k$-th return map
$g(\mu, x) = f_\mu^{[k]}(x)$ satisfies $\partial_x g(\mu_0, p_0) = 1$,
$\partial_{xx} g(\mu_0, p_0) \neq 0$, and $\partial_\mu g(\mu_0, p_0) \neq 0$.

This predicate records only the pointwise derivative conditions for $k > 1$ without requiring
joint $C^2$ regularity; see `Dynamics.HasSmoothNondegSaddleNode` for the canonical jointly $C^2$
predicate covering all periods $k \ge 1$. -/
@[expose]
def HasNondegSaddleNode (f : ℝ → ℝ → ℝ) (k : ℕ) (μ₀ p₀ : ℝ) : Prop :=
  1 < k ∧
  Function.minimalPeriod (f μ₀) p₀ = k ∧
  deriv ((f μ₀)^[k]) p₀ = 1 ∧
  deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
  deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0

/-- Definitional equality for `Dynamics.HasNondegSaddleNode`. -/
lemma hasNondegSaddleNode_def (f : ℝ → ℝ → ℝ) (k : ℕ) (μ₀ p₀ : ℝ) :
    HasNondegSaddleNode f k μ₀ p₀ =
      (1 < k ∧ Function.minimalPeriod (f μ₀) p₀ = k ∧
        deriv ((f μ₀)^[k]) p₀ = 1 ∧
        deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
        deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0) :=
  rfl

/-- Equivalence characterizing `Dynamics.HasNondegSaddleNode`. -/
lemma hasNondegSaddleNode_iff {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ} :
    HasNondegSaddleNode f k μ₀ p₀ ↔
      1 < k ∧ Function.minimalPeriod (f μ₀) p₀ = k ∧
      deriv ((f μ₀)^[k]) p₀ = 1 ∧
      deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
      deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0 :=
  Iff.rfl

/-- A parametric family $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ undergoes a
**smooth non-degenerate saddle-node bifurcation of period $k \ge 1$** at $(\mu_0, p_0)$ if
$p_0$ has minimal period $k \ge 1$ under $f_{\mu_0}$, the $k$-th return map
$g(\mu, x) = f_\mu^{[k]}(x)$ is jointly $C^2$ at $(\mu_0, p_0)$, and it satisfies
$\partial_x g(\mu_0, p_0) = 1$, $\partial_{xx} g(\mu_0, p_0) \neq 0$, and
$\partial_\mu g(\mu_0, p_0) \neq 0$. -/
@[expose]
def HasSmoothNondegSaddleNode (f : ℝ → ℝ → ℝ) (k : ℕ) (μ₀ p₀ : ℝ) : Prop :=
  1 ≤ k ∧
  Function.minimalPeriod (f μ₀) p₀ = k ∧
  ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (f q.1)^[k] q.2) (μ₀, p₀) ∧
  deriv ((f μ₀)^[k]) p₀ = 1 ∧
  deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
  deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0

/-- Equivalence characterizing `Dynamics.HasSmoothNondegSaddleNode`. -/
lemma hasSmoothNondegSaddleNode_iff {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ} :
    HasSmoothNondegSaddleNode f k μ₀ p₀ ↔
      1 ≤ k ∧
      Function.minimalPeriod (f μ₀) p₀ = k ∧
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (f q.1)^[k] q.2) (μ₀, p₀) ∧
      deriv ((f μ₀)^[k]) p₀ = 1 ∧
      deriv (deriv ((f μ₀)^[k])) p₀ ≠ 0 ∧
      deriv (fun μ ↦ (f μ)^[k] p₀) μ₀ ≠ 0 :=
  Iff.rfl

/-- At a smooth non-degenerate saddle-node bifurcation, the $k$-th return map is jointly $C^2$ at
$(\mu_0, p_0)$. -/
lemma HasSmoothNondegSaddleNode.contDiffAt {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ}
    (h : HasSmoothNondegSaddleNode f k μ₀ p₀) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (f q.1)^[k] q.2) (μ₀, p₀) :=
  h.2.2.1

/-- At a smooth non-degenerate saddle-node bifurcation, the spatial return map $f_{\mu_0}^{[k]}$
is $C^2$ at $p_0$. -/
lemma HasSmoothNondegSaddleNode.contDiffAt_space {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ}
    (h : HasSmoothNondegSaddleNode f k μ₀ p₀) :
    ContDiffAt ℝ 2 ((f μ₀)^[k]) p₀ :=
  h.2.2.1.comp p₀ ((contDiffAt_const (c := μ₀)).prodMk contDiffAt_id)

/-- At a smooth non-degenerate saddle-node bifurcation, the parameter slice
$\mu \mapsto f_\mu^{[k]}(p_0)$ is $C^2$ at $\mu_0$. -/
lemma HasSmoothNondegSaddleNode.contDiffAt_param {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ}
    (h : HasSmoothNondegSaddleNode f k μ₀ p₀) :
    ContDiffAt ℝ 2 (fun μ ↦ (f μ)^[k] p₀) μ₀ :=
  h.2.2.1.comp μ₀ (contDiffAt_id.prodMk (contDiffAt_const (c := p₀)))

/-- A smooth non-degenerate saddle-node bifurcation of period $k > 1$ satisfies
`Dynamics.HasNondegSaddleNode`. -/
lemma HasSmoothNondegSaddleNode.hasNondegSaddleNode {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ}
    (h : HasSmoothNondegSaddleNode f k μ₀ p₀) (hk : 1 < k) :
    HasNondegSaddleNode f k μ₀ p₀ :=
  ⟨hk, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A family satisfying `Dynamics.HasNondegSaddleNode` whose $k$-th return map is jointly $C^2$ at
$(\mu_0, p_0)$ satisfies `Dynamics.HasSmoothNondegSaddleNode`. -/
lemma HasNondegSaddleNode.hasSmoothNondegSaddleNode {f : ℝ → ℝ → ℝ} {k : ℕ} {μ₀ p₀ : ℝ}
    (h : HasNondegSaddleNode f k μ₀ p₀)
    (hsmooth : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (f q.1)^[k] q.2) (μ₀, p₀)) :
    HasSmoothNondegSaddleNode f k μ₀ p₀ :=
  ⟨h.1.le, h.2.1, hsmooth, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A subset $A \subseteq [0, 1]$ is a **stable periodic attractor** of `Dynamics.logisticMap r`
on $[0, 1]$ if $A$ is finite and is a domain-restricted discrete metric attractor of $L_r$ on
$[0, 1]$ (equivalently, by `exists_minimalPeriod_orbit_of_finite`, $A$ is a single periodic orbit
in $[0, 1]$ attracting a relative neighborhood in $[0, 1]$). -/
@[expose]
def IsLogisticStablePeriodicAttractor (r : ℝ) (A : Set ℝ) : Prop :=
  A.Finite ∧ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) A

/-- Definitional equality for `Dynamics.IsLogisticStablePeriodicAttractor`. -/
lemma isLogisticStablePeriodicAttractor_def (r : ℝ) (A : Set ℝ) :
    IsLogisticStablePeriodicAttractor r A =
      (A.Finite ∧ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) A) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsLogisticStablePeriodicAttractor`. -/
lemma isLogisticStablePeriodicAttractor_iff {r : ℝ} {A : Set ℝ} :
    IsLogisticStablePeriodicAttractor r A ↔
      A.Finite ∧ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) A :=
  Iff.rfl

/-- The **periodic parameter locus** of the logistic family in $[0, 4]$: the set of parameters
$r \in [0, 4]$ for which $L_r$ admits a stable periodic attractor on $[0, 1]$. -/
@[expose]
def logisticPeriodicParamSet : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 4 | ∃ A : Set ℝ, IsLogisticStablePeriodicAttractor r A}

/-- Definitional equality for `Dynamics.logisticPeriodicParamSet`. -/
lemma logisticPeriodicParamSet_def :
    logisticPeriodicParamSet =
      {r ∈ Set.Icc (0 : ℝ) 4 | ∃ A : Set ℝ, IsLogisticStablePeriodicAttractor r A} :=
  rfl

/-- Membership characterization for `Dynamics.logisticPeriodicParamSet`. -/
lemma mem_logisticPeriodicParamSet_iff {r : ℝ} :
    r ∈ logisticPeriodicParamSet ↔
      r ∈ Set.Icc (0 : ℝ) 4 ∧ ∃ A : Set ℝ, IsLogisticStablePeriodicAttractor r A :=
  Iff.rfl

/-- The **hyperbolic parameter locus** of the logistic family in $[0, 4]$: the set of parameters
$r \in [0, 4]$ admitting a periodic point $p \in [0, 1]$ of period $n \ge 1$ with multiplier
$|(L_r^{[n]})'(p)| < 1$. -/
@[expose]
def logisticHyperbolicParamSet : Set ℝ :=
  {r ∈ Set.Icc (0 : ℝ) 4 | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ n ≥ 1,
    Function.IsPeriodicPt (logisticMap r) n p ∧ |deriv ((logisticMap r)^[n]) p| < 1}

/-- Definitional equality for `Dynamics.logisticHyperbolicParamSet`. -/
lemma logisticHyperbolicParamSet_def :
    logisticHyperbolicParamSet =
      {r ∈ Set.Icc (0 : ℝ) 4 | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ n ≥ 1,
        Function.IsPeriodicPt (logisticMap r) n p ∧ |deriv ((logisticMap r)^[n]) p| < 1} :=
  rfl

/-- Membership characterization for `Dynamics.logisticHyperbolicParamSet`. -/
lemma mem_logisticHyperbolicParamSet_iff {r : ℝ} :
    r ∈ logisticHyperbolicParamSet ↔
      r ∈ Set.Icc (0 : ℝ) 4 ∧ ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ n ≥ 1,
        Function.IsPeriodicPt (logisticMap r) n p ∧ |deriv ((logisticMap r)^[n]) p| < 1 :=
  Iff.rfl

/-- For every $r \in \mathbb{R}$, `Dynamics.logisticMap r` is smooth ($C^n$ for all $n$). -/
lemma contDiff_logisticMap {n : WithTop ℕ∞} (r : ℝ) : ContDiff ℝ n (logisticMap r) := by
  have heq : logisticMap r = fun x : ℝ ↦ r * x * (1 - x) := funext (logisticMap_apply r)
  rw [heq]
  exact ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))

/-- Every hyperbolic parameter $r \in \mathrm{logisticHyperbolicParamSet}$ belongs to
`Dynamics.logisticPeriodicParamSet`. -/
theorem logisticHyperbolicParamSet_subset_logisticPeriodicParamSet :
    logisticHyperbolicParamSet ⊆ logisticPeriodicParamSet := by
  rintro r ⟨⟨hr0, hr4⟩, p, hp, n, hn, hper, hderiv⟩
  refine ⟨⟨hr0, hr4⟩, (fun j : Fin n ↦ (logisticMap r)^[j.val] p) '' Set.univ,
    Set.finite_univ.image _,
    isDiscreteAttractorOn_hyperbolic_periodicOrbit (contDiff_logisticMap r) hn hper hderiv ?_⟩
  intro j _
  exact (mapsTo_logisticMap_unitInterval hr0 hr4).iterate j hp

/-- A subset $C \subseteq \mathbb{R}$ is a **period-doubling cascade** of the logistic map if $C$
is a connected component of `Dynamics.logisticPeriodicParamSet`. -/
@[expose]
def IsLogisticCascade (C : Set ℝ) : Prop :=
  ∃ r ∈ logisticPeriodicParamSet, C = connectedComponentIn logisticPeriodicParamSet r

/-- Definitional equality for `Dynamics.IsLogisticCascade`. -/
lemma isLogisticCascade_def (C : Set ℝ) :
    IsLogisticCascade C =
      (∃ r ∈ logisticPeriodicParamSet, C = connectedComponentIn logisticPeriodicParamSet r) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsLogisticCascade`. -/
lemma isLogisticCascade_iff {C : Set ℝ} :
    IsLogisticCascade C ↔
      ∃ r ∈ logisticPeriodicParamSet, C = connectedComponentIn logisticPeriodicParamSet r :=
  Iff.rfl

/-- Every logistic cascade is contained in `Dynamics.logisticPeriodicParamSet` (hence in
$[0, 4]$). -/
lemma IsLogisticCascade.subset_periodicParamSet {C : Set ℝ} (hC : IsLogisticCascade C) :
    C ⊆ logisticPeriodicParamSet := by
  obtain ⟨r, -, rfl⟩ := hC
  exact connectedComponentIn_subset logisticPeriodicParamSet r

/-- Every logistic cascade is contained in $[0, 4]$. -/
lemma IsLogisticCascade.subset_Icc {C : Set ℝ} (hC : IsLogisticCascade C) :
    C ⊆ Set.Icc 0 4 :=
  fun _ hr ↦ (hC.subset_periodicParamSet hr).1

/-- Every logistic cascade is nonempty. -/
lemma IsLogisticCascade.nonempty {C : Set ℝ} (hC : IsLogisticCascade C) : C.Nonempty := by
  obtain ⟨r, hr, rfl⟩ := hC
  exact ⟨r, mem_connectedComponentIn hr⟩

/-- Every logistic cascade is connected. -/
lemma IsLogisticCascade.isConnected {C : Set ℝ} (hC : IsLogisticCascade C) : IsConnected C := by
  obtain ⟨r, hr, rfl⟩ := hC
  exact isConnected_connectedComponentIn_iff.mpr hr

/-- Every logistic cascade is order-connected (an interval in $\mathbb{R}$). -/
lemma IsLogisticCascade.ordConnected {C : Set ℝ} (hC : IsLogisticCascade C) : C.OrdConnected :=
  isPreconnected_iff_ordConnected.mp hC.isConnected.isPreconnected

/-- Distinct logistic cascades are disjoint: if two cascades meet, they are equal. -/
theorem IsLogisticCascade.eq_of_not_disjoint {C₁ C₂ : Set ℝ}
    (h₁ : IsLogisticCascade C₁) (h₂ : IsLogisticCascade C₂)
    (hne : (C₁ ∩ C₂).Nonempty) : C₁ = C₂ := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  have hsub : ∀ {a b : ℝ}, a ∈ logisticPeriodicParamSet →
      b ∈ connectedComponentIn logisticPeriodicParamSet a →
      connectedComponentIn logisticPeriodicParamSet a =
        connectedComponentIn logisticPeriodicParamSet b := by
    intro a b ha hb
    refine Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hb
        (connectedComponentIn_subset _ _)) ?_
    have ha_in_b : a ∈ connectedComponentIn logisticPeriodicParamSet b :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hb
        (connectedComponentIn_subset _ _)) (mem_connectedComponentIn ha)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn ha_in_b
      (connectedComponentIn_subset _ _)
  exact (hsub hr₁ hx₁).trans (hsub hr₂ hx₂).symm

/-- The parameter $r = 0$ belongs to `Dynamics.logisticHyperbolicParamSet` (and hence to
`Dynamics.logisticPeriodicParamSet`). -/
theorem zero_mem_logisticHyperbolicParamSet : (0 : ℝ) ∈ logisticHyperbolicParamSet := by
  refine ⟨⟨le_rfl, by norm_num⟩, 0, ⟨le_rfl, zero_le_one⟩, 1, le_rfl, ?_, ?_⟩
  · simp [Function.IsPeriodicPt, Function.IsFixedPt]
  · rw [Function.iterate_one, deriv_logisticMap]
    norm_num

/-- The singleton `{0}` is not a domain-restricted discrete metric attractor of `id` on
$[0, 1]$. -/
theorem not_isDiscreteAttractorOn_id_singleton :
    ¬ IsDiscreteAttractorOn (Set.Icc (0 : ℝ) 1) id {0} := by
  rintro ⟨_, _, _, _, r, hr_pos, hattr⟩
  let x := min (r / 2) 1
  have hx_pos : 0 < x := lt_min (half_pos hr_pos) zero_lt_one
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 ∩ Metric.cthickening r {0} := by
    refine ⟨⟨hx_pos.le, min_le_right _ _⟩, ?_⟩
    refine Metric.mem_cthickening_of_dist_le x 0 r {0} (mem_singleton 0) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans (by linarith)
  have htend := hattr x hx_mem
  have hconst : (fun n : ℕ ↦ Metric.infDist (id^[n] x) {0}) = fun _ ↦ x := by
    ext n
    rw [Function.iterate_id, id_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos hx_pos]
  rw [hconst] at htend
  exact hx_pos.ne' (tendsto_nhds_unique tendsto_const_nhds htend)

end HyperbolicAndCascades

end Dynamics
