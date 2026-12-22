module

public import PaperLib.Topology.MetricSpace.FMetricSpace.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Ball-Generated Topology, Completeness, and Compactness in $\mathcal{F}$-Metric Spaces

Building on `PaperLib.Topology.MetricSpace.FMetricSpace.Basic`, this module develops the
topological, completeness, and compactness theory of Jleli--Samet $\mathcal{F}$-metric spaces
$(X, D)$:

1. **Closed balls, $\limsup$ lower-bound regularity, sequential compactness, and total
   boundedness**: `PaperLib.FMetric.closedBall`, `PaperLib.FMetric.HasLimsupLowerBound` (together
   with its real-valued equivalence `PaperLib.FMetric.hasLimsupLowerBound_iff_real` under upper
   boundedness), `PaperLib.FMetric.IsSeqCompact`, and `PaperLib.FMetric.IsTotallyBounded`.
2. **Ball-generated topology `BMetric.inducedTopology D`**: sequential characterization of closed
   sets (`PaperLib.FMetric.IsFMetric.isClosed_inducedTopology_iff_seq`), closedness of closed
   balls under $\limsup$ lower-bound regularity (`PaperLib.FMetric.IsFMetric.isClosed_closedBall`),
   closure intersection with open balls
   (`PaperLib.FMetric.IsFMetric.bBall_inter_nonempty_of_mem_closure`), neighborhood membership of
   open balls (`PaperLib.FMetric.IsFMetric.bBall_mem_nhds_inducedTopology`), first-countability
   (`PaperLib.FMetric.IsFMetric.firstCountableTopology_inducedTopology`), and Hausdorff separation
   (`PaperLib.FMetric.IsFMetric.t2Space_inducedTopology`).
3. **Convergence, Cauchyness, completeness, and compactness**: equivalence of topological and
   sequential convergence (`PaperLib.FMetric.IsFMetric.tendsto_inducedTopology_iff_convergesTo`),
   uniqueness of limits (`PaperLib.FMetric.IsFMetric.convergesTo_unique`), Cauchyness of
   convergent sequences (`PaperLib.FMetric.IsFMetric.isCauchySeq_of_convergesTo`), completeness of
   closed subsets (`PaperLib.FMetric.IsFMetric.isComplete_subtype_of_isClosed`), equivalence of
   compactness and sequential compactness (`PaperLib.FMetric.IsFMetric.isCompact_iff_isSeqCompact`),
   and total boundedness of compact subsets
   (`PaperLib.FMetric.IsFMetric.isTotallyBounded_of_isCompact`).

## Main definitions

- `PaperLib.FMetric.closedBall`: closed ball $\mathbf{B}_D(a, r) = \{x \in X \mid D(a, x) \le r\}$.
- `PaperLib.FMetric.HasLimsupLowerBound`: $\limsup$ lower-bound regularity for $D$.
- `PaperLib.FMetric.IsSeqCompact`: sequential compactness with respect to $D$.
- `PaperLib.FMetric.IsTotallyBounded`: total boundedness with respect to open $D$-balls.

## Main results

- `PaperLib.FMetric.closedBall_def`, `PaperLib.FMetric.mem_closedBall_iff`,
  `PaperLib.FMetric.mem_closedBall_self`, `PaperLib.FMetric.bBall_subset_closedBall`,
  `PaperLib.FMetric.closedBall_subset_bBall`.
- `PaperLib.FMetric.hasLimsupLowerBound_def`, `PaperLib.FMetric.hasLimsupLowerBound_iff`,
  `PaperLib.FMetric.hasLimsupLowerBound_iff_real`.
- `PaperLib.FMetric.isSeqCompact_def`, `PaperLib.FMetric.isSeqCompact_iff`,
  `PaperLib.FMetric.isTotallyBounded_def`, `PaperLib.FMetric.isTotallyBounded_iff`.
- `PaperLib.FMetric.IsFMetric.convergesTo_iff_eps`, `PaperLib.FMetric.IsFMetric.convergesTo_const`,
  `PaperLib.FMetric.IsFMetric.isClosed_inducedTopology_iff_seq`,
  `PaperLib.FMetric.IsFMetric.isClosed_closedBall`,
  `PaperLib.FMetric.IsFMetric.bBall_inter_nonempty_of_mem_closure`,
  `PaperLib.FMetric.IsFMetric.bBall_mem_nhds_inducedTopology`,
  `PaperLib.FMetric.IsFMetric.firstCountableTopology_inducedTopology`,
  `PaperLib.FMetric.IsFMetric.t2Space_inducedTopology`.
- `PaperLib.FMetric.IsFMetric.tendsto_inducedTopology_iff_convergesTo`,
  `PaperLib.FMetric.IsFMetric.convergesTo_unique`,
  `PaperLib.FMetric.IsFMetric.isCauchySeq_of_convergesTo`,
  `PaperLib.FMetric.IsFMetric.isComplete_subtype_of_isClosed`,
  `PaperLib.FMetric.IsFMetric.isCompact_iff_isSeqCompact`,
  `PaperLib.FMetric.IsFMetric.isTotallyBounded_of_isCompact`.

## References

- M. Jleli and B. Samet, *On a new generalization of metric spaces*, Journal of Fixed Point Theory
  and Applications **20** (2018), Article 128, `doi:10.1007/s11784-018-0606-6`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  `ISBN:3-88538-006-4`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FMetric

/-! ### Closed Balls, Limsup Lower Bound, Sequential Compactness, and Total Boundedness -/

section Definitions

variable {X : Type*}

/-- The closed ball $\mathbf{B}_D(a, r) = \{x \in X \mid D(a, x) \le r\}$ centered at $a$ of
radius $r$ with respect to $D \colon X \times X \to \mathbb{R}$. -/
@[expose]
def closedBall {X : Type*} (D : X → X → ℝ) (a : X) (r : ℝ) : Set X :=
  {x | D a x ≤ r}

/-- Definitional unfolding of `PaperLib.FMetric.closedBall`. -/
lemma closedBall_def (D : X → X → ℝ) (a : X) (r : ℝ) :
    closedBall D a r = {x | D a x ≤ r} := rfl

/-- Membership criterion for `PaperLib.FMetric.closedBall`. -/
@[simp, grind =]
lemma mem_closedBall_iff {D : X → X → ℝ} {a x : X} {r : ℝ} :
    x ∈ closedBall D a r ↔ D a x ≤ r := Iff.rfl

/-- Every center lies in its closed ball of nonnegative radius in an $\mathcal{F}$-metric space. -/
lemma mem_closedBall_self {D : X → X → ℝ} (hD : IsFMetric D) (a : X) {r : ℝ} (hr : 0 ≤ r) :
    a ∈ closedBall D a r := by
  simpa [mem_closedBall_iff, hD.self a] using hr

/-- Every open ball `BMetric.bBall D a r₁` is contained in `PaperLib.FMetric.closedBall D a r₂`
whenever $r_1 \le r_2$. -/
lemma bBall_subset_closedBall {D : X → X → ℝ} {a : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    BMetric.bBall D a r₁ ⊆ closedBall D a r₂ :=
  fun _ hx ↦ le_of_lt (lt_of_lt_of_le hx hr)

/-- Every closed ball `PaperLib.FMetric.closedBall D a r₁` is contained in `BMetric.bBall D a r₂`
whenever $r_1 < r_2$. -/
lemma closedBall_subset_bBall {D : X → X → ℝ} {a : X} {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    closedBall D a r₁ ⊆ BMetric.bBall D a r₂ :=
  fun _ hx ↦ lt_of_le_of_lt hx hr

/-- A distance function $D \colon X \times X \to \mathbb{R}$ satisfies the *limsup lower-bound
property* (`PaperLib.FMetric.HasLimsupLowerBound`) if for every sequence $(x_n)$ converging to $l$
and every $y \in X$, $D(l, y) \le \limsup_{n \to \infty} D(x_n, y)$ in $[0, +\infty]$. -/
@[expose]
def HasLimsupLowerBound {X : Type*} (D : X → X → ℝ) : Prop :=
  ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
    ∀ y : X, ENNReal.ofReal (D l y) ≤ limsup (fun n ↦ ENNReal.ofReal (D (x n) y)) atTop

/-- Definitional unfolding of `PaperLib.FMetric.HasLimsupLowerBound`. -/
lemma hasLimsupLowerBound_def (D : X → X → ℝ) :
    HasLimsupLowerBound D =
      (∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
        ∀ y : X, ENNReal.ofReal (D l y) ≤ limsup (fun n ↦ ENNReal.ofReal (D (x n) y)) atTop) :=
  rfl

/-- Unfolding characterization of `PaperLib.FMetric.HasLimsupLowerBound`. -/
@[grind =]
lemma hasLimsupLowerBound_iff {D : X → X → ℝ} :
    HasLimsupLowerBound D ↔
      ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
        ∀ y : X, ENNReal.ofReal (D l y) ≤ limsup (fun n ↦ ENNReal.ofReal (D (x n) y)) atTop :=
  Iff.rfl

/-- For any nonnegative distance function $D \colon X \times X \to \mathbb{R}$, the extended
nonnegative $\limsup$ lower-bound condition `PaperLib.FMetric.HasLimsupLowerBound D` is equivalent
to the real-valued $\limsup$ inequality $D(l, y) \le \limsup_{n \to \infty} D(x_n, y)$ restricted
to sequences for which $n \mapsto D(x_n, y)$ is eventually bounded above. -/
theorem hasLimsupLowerBound_iff_real {D : X → X → ℝ} (hnonneg : ∀ u v : X, 0 ≤ D u v) :
    HasLimsupLowerBound D ↔
      ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
        ∀ y : X, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ D (x n) y) →
          D l y ≤ limsup (fun n ↦ D (x n) y) atTop := by
  rw [hasLimsupLowerBound_iff]
  refine ⟨fun h x l hx y hbdd_le ↦ ?_, fun h x l hx y ↦ ?_⟩
  · set u : ℕ → ℝ := fun n ↦ D (x n) y
    have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ hnonneg (x n) y
    have hlim_nn : 0 ≤ limsup u atTop := by
      refine le_limsup_of_le hbdd_le fun b hb ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp hb
      exact (hu_nn N).trans (hN N le_rfl)
    by_contra hlt
    push Not at hlt
    let m : ℝ := (limsup u atTop + D l y) / 2
    have hm_eq : m = (limsup u atTop + D l y) / 2 := rfl
    have hm_pos : 0 < m := by linarith
    have hm_gt : limsup u atTop < m := by linarith
    have hbdd_le' : IsBoundedUnder (fun x1 x2 ↦ x2 ≥ x1) atTop u := hbdd_le
    have hev : ∀ᶠ n in atTop, u n < m :=
      eventually_lt_of_limsup_lt hm_gt hbdd_le'
    have hev_enn : ∀ᶠ n in atTop, ENNReal.ofReal (u n) ≤ ENNReal.ofReal m :=
      hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le
    have hbot_enn : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ENNReal.ofReal (u n)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ bot_le)⟩
    have hsup_le : limsup (fun n ↦ ENNReal.ofReal (u n)) atTop ≤ ENNReal.ofReal m :=
      limsup_le_of_le hbot_enn.isCobounded_le hev_enn
    have hof_le : ENNReal.ofReal (D l y) ≤ ENNReal.ofReal m := (h x l hx y).trans hsup_le
    have hle : D l y ≤ m := (ENNReal.ofReal_le_ofReal_iff hm_pos.le).mp hof_le
    linarith
  · set u : ℕ → ℝ := fun n ↦ D (x n) y
    set S : ENNReal := limsup (fun n ↦ ENNReal.ofReal (u n)) atTop
    rcases eq_or_ne S ⊤ with htop | hne
    · rw [htop]
      exact le_top
    · let M : ℝ := S.toReal + 1
      have hM_pos : 0 < M := by linarith [ENNReal.toReal_nonneg (a := S)]
      have hS_lt_M : S < ENNReal.ofReal M := by
        calc
          S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hne).symm
          _ < ENNReal.ofReal M :=
            (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
      have htop_enn : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ENNReal.ofReal (u n)) :=
        ⟨⊤, eventually_map.mpr (Eventually.of_forall fun _ ↦ le_top)⟩
      have htop_enn' :
          IsBoundedUnder (fun x1 x2 ↦ x2 ≥ x1) atTop (fun n ↦ ENNReal.ofReal (u n)) :=
        htop_enn
      have hev_enn : ∀ᶠ n in atTop, ENNReal.ofReal (u n) < ENNReal.ofReal M :=
        eventually_lt_of_limsup_lt hS_lt_M htop_enn'
      have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := by
        refine ⟨M, hev_enn.mono fun n hn ↦ ?_⟩
        exact (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hn.le
      have hreal_le : D l y ≤ limsup u atTop := h x l hx y hbdd_le
      rcases le_or_gt (D l y) 0 with hle0 | _
      · simp [ENNReal.ofReal_of_nonpos hle0]
      · refine (ENNReal.ofReal_le_iff_le_toReal hne).mpr ?_
        by_contra hlt
        push Not at hlt
        let c : ℝ := (S.toReal + D l y) / 2
        have hc_eq : c = (S.toReal + D l y) / 2 := rfl
        have hc_gt : S.toReal < c := by linarith
        have hc_lt : c < limsup u atTop := by linarith
        have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
          ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ hnonneg (x n) y)⟩
        have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop u := hbdd_ge.isCobounded_le
        have hfreq : ∃ᶠ n in atTop, c < u n :=
          frequently_lt_of_lt_limsup hcobdd_le hc_lt
        have hfreq_enn : ∃ᶠ n in atTop, ENNReal.ofReal c ≤ ENNReal.ofReal (u n) :=
          hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le
        have hle_S : ENNReal.ofReal c ≤ S := by
          refine le_limsup_of_le htop_enn fun b hb ↦ ?_
          obtain ⟨n, hn⟩ := (hfreq_enn.and_eventually hb).exists
          exact hn.1.trans hn.2
        have hc_le : c ≤ S.toReal := (ENNReal.ofReal_le_iff_le_toReal hne).mp hle_S
        linarith

/-- A subset $A \subseteq X$ is *sequentially compact* with respect to $D$
(`PaperLib.FMetric.IsSeqCompact`) if every sequence in $A$ admits a subsequence converging to a
point of $A$. -/
@[expose]
def IsSeqCompact {X : Type*} (D : X → X → ℝ) (A : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ A) →
    ∃ (φ : ℕ → ℕ) (l : X), StrictMono φ ∧ l ∈ A ∧ BMetric.ConvergesTo D (x ∘ φ) l

/-- Definitional unfolding of `PaperLib.FMetric.IsSeqCompact`. -/
lemma isSeqCompact_def (D : X → X → ℝ) (A : Set X) :
    IsSeqCompact D A =
      (∀ x : ℕ → X, (∀ n, x n ∈ A) →
        ∃ (φ : ℕ → ℕ) (l : X), StrictMono φ ∧ l ∈ A ∧ BMetric.ConvergesTo D (x ∘ φ) l) :=
  rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsSeqCompact`. -/
@[grind =]
lemma isSeqCompact_iff {D : X → X → ℝ} {A : Set X} :
    IsSeqCompact D A ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) →
        ∃ (φ : ℕ → ℕ) (l : X), StrictMono φ ∧ l ∈ A ∧ BMetric.ConvergesTo D (x ∘ φ) l :=
  Iff.rfl

/-- A subset $A \subseteq X$ is *totally bounded* with respect to $D$
(`PaperLib.FMetric.IsTotallyBounded`) if for every $r > 0$ there is a finite subset $s \subseteq A$
whose $r$-balls cover $A$. -/
@[expose]
def IsTotallyBounded {X : Type*} (D : X → X → ℝ) (A : Set X) : Prop :=
  ∀ r > 0, ∃ s : Finset X, (↑s : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ s, BMetric.bBall D x r

/-- Definitional unfolding of `PaperLib.FMetric.IsTotallyBounded`. -/
lemma isTotallyBounded_def (D : X → X → ℝ) (A : Set X) :
    IsTotallyBounded D A =
      (∀ r > 0, ∃ s : Finset X, (↑s : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ s, BMetric.bBall D x r) :=
  rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsTotallyBounded`. -/
@[grind =]
lemma isTotallyBounded_iff {D : X → X → ℝ} {A : Set X} :
    IsTotallyBounded D A ↔
      ∀ r > 0, ∃ s : Finset X, (↑s : Set X) ⊆ A ∧ A ⊆ ⋃ x ∈ s, BMetric.bBall D x r :=
  Iff.rfl

end Definitions

/-! ### Ball-Generated Topology on $\mathcal{F}$-Metric Spaces -/

section InducedTopology

variable {X : Type*}

/-- $\varepsilon$-$N$ characterization of `BMetric.ConvergesTo` for any $\mathcal{F}$-metric. -/
theorem IsFMetric.convergesTo_iff_eps {D : X → X → ℝ} (hD : IsFMetric D)
    {x : ℕ → X} {l : X} :
    BMetric.ConvergesTo D x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, D (x n) l < ε := by
  rw [BMetric.convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg (x n) l)] at hdist
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg (x n) l)]
    exact hN n hn

/-- Every constant sequence converges to its value in an $\mathcal{F}$-metric space. -/
theorem IsFMetric.convergesTo_const {D : X → X → ℝ} (hD : IsFMetric D) (c : X) :
    BMetric.ConvergesTo D (fun _ ↦ c) c := by
  rw [BMetric.convergesTo_iff]
  simp [hD.self c]

/-- A subset $A \subseteq X$ is closed in `BMetric.inducedTopology D` if and only if it is
sequentially closed under `BMetric.ConvergesTo D`. -/
theorem IsFMetric.isClosed_inducedTopology_iff_seq {D : X → X → ℝ} (hD : IsFMetric D)
    {A : Set X} :
    @IsClosed X (BMetric.inducedTopology D) A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → BMetric.ConvergesTo D x l → l ∈ A := by
  rw [← @isOpen_compl_iff X A (BMetric.inducedTopology D), BMetric.isOpen_inducedTopology_iff]
  constructor
  · intro hopen x l hx hl
    by_contra hlA
    obtain ⟨r, hr, hsub⟩ := hopen l hlA
    obtain ⟨N, hN⟩ := (hD.convergesTo_iff_eps.mp hl) r hr
    have hmem : x N ∈ BMetric.bBall D l r := by
      rw [BMetric.mem_bBall_iff, hD.symm l (x N)]
      exact hN N le_rfl
    exact hsub hmem (hx N)
  · intro hseq l hlA
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y ∈ A, D l y < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨y, hyB, hycompl⟩ :=
        Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
      rw [mem_compl_iff, not_not] at hycompl
      exact ⟨y, hycompl, hyB⟩
    choose x hxA hxd using hex
    have hconv : BMetric.ConvergesTo D x l := by
      rw [hD.convergesTo_iff_eps]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hD.symm (x n) l]
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (hxd n).trans (hle.trans_lt hN)
    exact hlA (hseq x l hxA hconv)

/-- Under the $\limsup$ lower-bound property `PaperLib.FMetric.HasLimsupLowerBound D`, every
closed ball `PaperLib.FMetric.closedBall D a r` of positive radius $r > 0$ is closed in
`BMetric.inducedTopology D`. -/
theorem IsFMetric.isClosed_closedBall {D : X → X → ℝ} (hD : IsFMetric D)
    (hlim : HasLimsupLowerBound D) (a : X) {r : ℝ} (hr : 0 < r) :
    @IsClosed X (BMetric.inducedTopology D) (closedBall D a r) := by
  rw [hD.isClosed_inducedTopology_iff_seq]
  intro x l hx hconv
  rw [mem_closedBall_iff, hD.symm a l]
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal (D (x n) a) ≤ ENNReal.ofReal r := by
    refine Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_
    rw [hD.symm (x n) a]
    exact hx n
  have hbot_enn : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ENNReal.ofReal (D (x n) a)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ bot_le)⟩
  have hsup : limsup (fun n ↦ ENNReal.ofReal (D (x n) a)) atTop ≤ ENNReal.ofReal r :=
    limsup_le_of_le hbot_enn.isCobounded_le hev
  exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp ((hlim x l hconv a).trans hsup)

/-- Every point $x$ in the $\tau_D$-closure of $A$ satisfies $B_D(x, r) \cap A \ne \emptyset$ for
all $r > 0$. -/
theorem IsFMetric.bBall_inter_nonempty_of_mem_closure {D : X → X → ℝ} (hD : IsFMetric D)
    {A : Set X} {x : X} (hx : x ∈ @closure X (BMetric.inducedTopology D) A)
    {r : ℝ} (hr : 0 < r) :
    (BMetric.bBall D x r ∩ A).Nonempty := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  let A' : Set X := {z | ∀ ρ > 0, (BMetric.bBall D z ρ ∩ A).Nonempty}
  have hsub : A ⊆ A' := fun a ha ρ hρ ↦
    ⟨a, ⟨by simpa [BMetric.mem_bBall_iff, hD.self a] using hρ, ha⟩⟩
  have hclosed : IsClosed A' := by
    rw [hD.isClosed_inducedTopology_iff_seq]
    intro u l hu hconv ρ hρ
    obtain ⟨f, α, hf⟩ := hD
    obtain ⟨δ, hδ, hlt⟩ := hf.isControlFunction.exists_delta_lt (α := α) hρ
    obtain ⟨N, hN⟩ := (hf.isFMetric.convergesTo_iff_eps.mp hconv) (δ / 3) (by positivity)
    obtain ⟨a, haB, haA⟩ := hu N (δ / 3) (by positivity)
    refine ⟨a, ⟨?_, haA⟩⟩
    rw [BMetric.mem_bBall_iff] at haB ⊢
    rcases (hf.nonneg l a).eq_or_lt with hzero | hpos
    · rwa [← hzero]
    · have hsum_pos : 0 < D l (u N) + D (u N) a := by
        by_contra hle
        push Not at hle
        have h1 : D l (u N) = 0 :=
          le_antisymm (by linarith [hf.nonneg (u N) a]) (hf.nonneg l (u N))
        have h2 : D (u N) a = 0 :=
          le_antisymm (by linarith [hf.nonneg l (u N)]) (hf.nonneg (u N) a)
        have hl_eq : l = u N := hf.eq_zero_iff.mp h1
        have ha_eq : u N = a := hf.eq_zero_iff.mp h2
        rw [hl_eq, ha_eq, hf.self a] at hpos
        exact lt_irrefl 0 hpos
      have hsum_lt : D l (u N) + D (u N) a < δ := by
        have h1 : D l (u N) < δ / 3 := by
          rw [hf.symm l (u N)]
          exact hN N le_rfl
        linarith
      have htri := hf.triangle l a (u N) hpos
      have hf_lt : f (D l a) < f ρ := by
        linarith [hlt hsum_pos hsum_lt]
      exact hf.isControlFunction.lt_of_lt_of_pos hρ hf_lt
  exact (closure_minimal hsub hclosed) hx r hr

/-- Every open ball `BMetric.bBall D x r` of positive radius $r > 0$ belongs to the neighborhood
filter of $x$ in `BMetric.inducedTopology D`. -/
theorem IsFMetric.bBall_mem_nhds_inducedTopology {D : X → X → ℝ} (hD : IsFMetric D)
    (x : X) {r : ℝ} (hr : 0 < r) :
    BMetric.bBall D x r ∈ @nhds X (BMetric.inducedTopology D) x := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  rw [← mem_interior_iff_mem_nhds, interior_eq_compl_closure_compl]
  intro hxcl
  obtain ⟨y, hyB, hyC⟩ := hD.bBall_inter_nonempty_of_mem_closure hxcl hr
  exact hyC hyB

/-- The topology `BMetric.inducedTopology D` induced by any $\mathcal{F}$-metric is
first-countable. -/
theorem IsFMetric.firstCountableTopology_inducedTopology {D : X → X → ℝ} (hD : IsFMetric D) :
    @FirstCountableTopology X (BMetric.inducedTopology D) := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  refine ⟨fun x ↦ ?_⟩
  have hbasis : (nhds x).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ BMetric.bBall D x (1 / ((n : ℝ) + 1))) := by
    rw [Filter.hasBasis_iff]
    intro U
    simp only [true_and]
    constructor
    · intro hU
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
      obtain ⟨r, hr, hball⟩ := BMetric.isOpen_inducedTopology_iff.mp hVopen x hxV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, (BMetric.bBall_subset_bBall hn.le).trans (hball.trans hVU)⟩
    · rintro ⟨n, hn⟩
      exact Filter.mem_of_superset (hD.bBall_mem_nhds_inducedTopology x (by positivity)) hn
  exact hbasis.isCountablyGenerated

/-- The topology `BMetric.inducedTopology D` induced by any $\mathcal{F}$-metric is Hausdorff
(`T2Space`). -/
theorem IsFMetric.t2Space_inducedTopology {D : X → X → ℝ} (hD : IsFMetric D) :
    @T2Space X (BMetric.inducedTopology D) := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  obtain ⟨f, α, hf⟩ := hD
  have hpos : 0 < D x y := hf.pos_of_ne hxy
  obtain ⟨δ, hδ, hlt⟩ := hf.isControlFunction.exists_delta_lt (α := α) hpos
  have hr : 0 < δ / 2 := half_pos hδ
  refine Filter.disjoint_of_disjoint_of_mem ?_
    (hf.isFMetric.bBall_mem_nhds_inducedTopology x hr)
    (hf.isFMetric.bBall_mem_nhds_inducedTopology y hr)
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [BMetric.mem_bBall_iff] at hzx hzy
  have hzy' : D z y < δ / 2 := by
    rw [hf.symm z y]
    exact hzy
  have hsum_pos : 0 < D x z + D z y := by
    by_contra hle
    push Not at hle
    have h1 : D x z = 0 := le_antisymm (by linarith [hf.nonneg z y]) (hf.nonneg x z)
    have h2 : D z y = 0 := le_antisymm (by linarith [hf.nonneg x z]) (hf.nonneg z y)
    exact hxy ((hf.eq_zero_iff.mp h1).trans (hf.eq_zero_iff.mp h2))
  have hsum_lt : D x z + D z y < δ := by linarith
  have htri := hf.triangle x y z hpos
  linarith [hlt hsum_pos hsum_lt]

end InducedTopology

/-! ### Convergence, Cauchyness, Completeness, and Compactness -/

section ConvergenceAndCompactness

variable {X : Type*}

/-- Sequential convergence in `BMetric.inducedTopology D` coincides with `BMetric.ConvergesTo D`
for every $\mathcal{F}$-metric $D$. -/
theorem IsFMetric.tendsto_inducedTopology_iff_convergesTo {D : X → X → ℝ} (hD : IsFMetric D)
    {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l) ↔ BMetric.ConvergesTo D x l := by
  rw [hD.convergesTo_iff_eps]
  constructor
  · intro h ε hε
    have hmem : x ⁻¹' BMetric.bBall D l ε ∈ atTop :=
      h (hD.bBall_mem_nhds_inducedTopology l hε)
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp hmem
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : D l (x n) < ε := hN n hn
    rwa [hD.symm (x n) l]
  · intro h U hU
    obtain ⟨V, hVU, hVopen, hlV⟩ := (@mem_nhds_iff X (BMetric.inducedTopology D) l U).mp hU
    obtain ⟨r, hr, hball⟩ := BMetric.isOpen_inducedTopology_iff.mp hVopen l hlV
    obtain ⟨N, hN⟩ := h r hr
    refine mem_atTop_sets.mpr ⟨N, fun n hn ↦ hVU (hball ?_)⟩
    rw [BMetric.mem_bBall_iff, hD.symm l (x n)]
    exact hN n hn

/-- Limits of convergent sequences in an $\mathcal{F}$-metric space are unique. -/
theorem IsFMetric.convergesTo_unique {D : X → X → ℝ} (hD : IsFMetric D)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : BMetric.ConvergesTo D x l₁)
    (hl₂ : BMetric.ConvergesTo D x l₂) : l₁ = l₂ := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  have _ : T2Space X := hD.t2Space_inducedTopology
  exact tendsto_nhds_unique
    (hD.tendsto_inducedTopology_iff_convergesTo.mpr hl₁)
    (hD.tendsto_inducedTopology_iff_convergesTo.mpr hl₂)

/-- Every convergent sequence in an $\mathcal{F}$-metric space is Cauchy. -/
theorem IsFMetric.isCauchySeq_of_convergesTo {D : X → X → ℝ} (hD : IsFMetric D)
    {x : ℕ → X} {l : X} (hx : BMetric.ConvergesTo D x l) : BMetric.IsCauchySeq D x := by
  obtain ⟨f, α, hf⟩ := hD
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := hf.isControlFunction.exists_delta_lt (α := α) hε
  obtain ⟨N, hN⟩ := (hf.isFMetric.convergesTo_iff_eps.mp hx) (δ / 2) (half_pos hδ)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  by_cases hmn : x m = x n
  · rw [hmn, hf.self (x n)]
    exact hε
  · have hpos : 0 < D (x m) (x n) := hf.pos_of_ne hmn
    have hm_lt : D (x m) l < δ / 2 := hN m hm
    have hn_lt : D l (x n) < δ / 2 := by
      rw [hf.symm l (x n)]
      exact hN n hn
    have hsum_pos : 0 < D (x m) l + D l (x n) := by
      by_contra hle
      push Not at hle
      have h1 : D (x m) l = 0 := le_antisymm (by linarith [hf.nonneg l (x n)]) (hf.nonneg (x m) l)
      have h2 : D l (x n) = 0 := le_antisymm (by linarith [hf.nonneg (x m) l]) (hf.nonneg l (x n))
      exact hmn ((hf.eq_zero_iff.mp h1).trans (hf.eq_zero_iff.mp h2))
    have hsum_lt : D (x m) l + D l (x n) < δ := by linarith
    have htri := hf.triangle (x m) (x n) l hpos
    have hf_lt : f (D (x m) (x n)) < f ε := by
      linarith [hlt hsum_pos hsum_lt]
    exact hf.isControlFunction.lt_of_lt_of_pos hε hf_lt

/-- Every $\tau_D$-closed subset of a complete $\mathcal{F}$-metric space is complete with respect
to the restricted $\mathcal{F}$-metric. -/
theorem IsFMetric.isComplete_subtype_of_isClosed {D : X → X → ℝ} (hD : IsFMetric D)
    (hc : BMetric.IsComplete D) {Y : Set X}
    (hY : @IsClosed X (BMetric.inducedTopology D) Y) :
    BMetric.IsComplete (fun x y : Y ↦ D x.val y.val) := by
  intro x hx
  have hx_amb : BMetric.IsCauchySeq D (fun n ↦ (x n : X)) := hx
  obtain ⟨l, hl⟩ := hc (fun n ↦ (x n : X)) hx_amb
  have hlY : l ∈ Y := (hD.isClosed_inducedTopology_iff_seq.mp hY)
    (fun n ↦ (x n : X)) l (fun n ↦ (x n).property) hl
  exact ⟨⟨l, hlY⟩, hl⟩

private lemma IsSeqCompact.isTotallyBounded {D : X → X → ℝ} (hD : IsFMetric D)
    {A : Set X} (hA : A.Nonempty) (hseq : IsSeqCompact D A) :
    IsTotallyBounded D A := by
  intro r hr
  by_contra hno
  obtain ⟨a₀, _⟩ := hA
  classical
  let pick : List X → X := fun L ↦
    if h : ∃ y ∈ A, ∀ z ∈ L, r ≤ D z y then h.choose else a₀
  have hpick_spec : ∀ L : List X, (∀ z ∈ L, z ∈ A) →
      pick L ∈ A ∧ ∀ z ∈ L, r ≤ D z (pick L) := by
    intro L hL
    have hex : ∃ y ∈ A, ∀ z ∈ L, r ≤ D z y := by
      have hsA : (↑L.toFinset : Set X) ⊆ A := fun z hz ↦
        hL z (List.mem_toFinset.mp hz)
      have hnot_cov : ¬ (A ⊆ ⋃ x ∈ L.toFinset, BMetric.bBall D x r) :=
        fun hcov ↦ hno ⟨L.toFinset, hsA, hcov⟩
      obtain ⟨y, hyA, hy_not⟩ := Set.not_subset.mp hnot_cov
      refine ⟨y, hyA, fun z hzL ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      exact hy_not (mem_iUnion₂.mpr ⟨z, List.mem_toFinset.mpr hzL, hlt⟩)
    dsimp only [pick]
    split_ifs
    exact hex.choose_spec
  let seq : ℕ → List X := Nat.rec [] fun _ L ↦ pick L :: L
  have hseq_prop : ∀ n : ℕ,
      (∀ z ∈ seq n, z ∈ A) ∧
      (∀ m < n, pick (seq m) ∈ seq n) ∧
      pick (seq n) ∈ A ∧
      ∀ m < n, r ≤ D (pick (seq m)) (pick (seq n)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun z hz ↦ False.elim (List.not_mem_nil hz), fun m hm ↦ by omega,
        (hpick_spec [] (fun _ hz ↦ False.elim (List.not_mem_nil hz))).1,
        fun m hm ↦ by omega⟩
    | succ n ih =>
      rcases ih with ⟨ihA, ih_mem, ih_pick, _⟩
      have hsuccA : ∀ z ∈ seq (n + 1), z ∈ A := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ih_pick
        · exact ihA z hz'
      have hsucc_mem : ∀ m < n + 1, pick (seq m) ∈ seq (n + 1) := by
        intro m hm
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hmn
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih_mem m hmn)
      obtain ⟨hpA, hp_dist⟩ := hpick_spec (seq (n + 1)) hsuccA
      exact ⟨hsuccA, hsucc_mem, hpA, fun m hm ↦ hp_dist _ (hsucc_mem m hm)⟩
  let x : ℕ → X := fun n ↦ pick (seq n)
  have hxA : ∀ n, x n ∈ A := fun n ↦ (hseq_prop n).2.2.1
  obtain ⟨φ, l, hφ, _, hconv⟩ := hseq x hxA
  obtain ⟨N, hN⟩ := (hD.isCauchySeq_of_convergesTo hconv) r hr
  have hlt_dist : D (x (φ N)) (x (φ (N + 1))) < r := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge_dist : r ≤ D (x (φ N)) (x (φ (N + 1))) :=
    (hseq_prop (φ (N + 1))).2.2.2 (φ N) (hφ (Nat.lt_succ_self N))
  linarith

/-- On any $\mathcal{F}$-metric space $(X, D)$, a nonempty subset $A \subseteq X$ is compact in
`BMetric.inducedTopology D` if and only if it is sequentially compact
(`PaperLib.FMetric.IsSeqCompact D A`). -/
theorem IsFMetric.isCompact_iff_isSeqCompact {D : X → X → ℝ} (hD : IsFMetric D)
    {A : Set X} (hA : A.Nonempty) :
    @IsCompact X (BMetric.inducedTopology D) A ↔ IsSeqCompact D A := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  have _ : FirstCountableTopology X := hD.firstCountableTopology_inducedTopology
  constructor
  · intro hc x hx
    obtain ⟨l, hlA, φ, hφ, htend⟩ := hc.isSeqCompact hx
    exact ⟨φ, l, hφ, hlA, hD.tendsto_inducedTopology_iff_convergesTo.mp htend⟩
  · intro hseq
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    have hlebesgue : ∃ r₀ > 0, ∀ x ∈ A, ∃ i : ι, BMetric.bBall D x r₀ ⊆ U i := by
      by_contra hno
      push Not at hno
      have hx : ∀ n : ℕ, ∃ x ∈ A, ∀ i : ι,
          ¬ (BMetric.bBall D x (1 / ((n : ℝ) + 1)) ⊆ U i) :=
        fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
      choose x hxA hxU using hx
      obtain ⟨φ, l, hφ, hlA, hconv⟩ := hseq x hxA
      obtain ⟨j, hlj⟩ := mem_iUnion.mp (hcov hlA)
      obtain ⟨r, hr, hball⟩ := BMetric.isOpen_inducedTopology_iff.mp (hU j) l hlj
      obtain ⟨f, α, hf⟩ := hD
      obtain ⟨δ, hδ, hlt⟩ := hf.isControlFunction.exists_delta_lt (α := α) hr
      obtain ⟨K₁, hK₁⟩ := (hf.isFMetric.convergesTo_iff_eps.mp hconv) (δ / 2) (half_pos hδ)
      obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hδ)
      set k : ℕ := max K₁ K₂
      have hsub_ball : BMetric.bBall D (x (φ k)) (1 / ((φ k : ℝ) + 1)) ⊆
          BMetric.bBall D l r := by
        intro y hy
        rw [BMetric.mem_bBall_iff] at hy ⊢
        have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) + 1 := by positivity
        have hφ_ge : K₂ ≤ φ k := (le_max_right K₁ K₂).trans (hφ.id_le k)
        have hdiv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K₂ : ℝ) + 1) :=
          one_div_le_one_div_of_le hK₂_pos (by exact_mod_cast Nat.add_le_add_right hφ_ge 1)
        have hy_lt : D (x (φ k)) y < δ / 2 := hy.trans (hdiv_le.trans_lt hK₂)
        have hl_lt : D l (x (φ k)) < δ / 2 := by
          rw [hf.symm l (x (φ k))]
          exact hK₁ k (le_max_left K₁ K₂)
        rcases (hf.nonneg l y).eq_or_lt with hzero | hpos
        · rwa [← hzero]
        · have hsum_pos : 0 < D l (x (φ k)) + D (x (φ k)) y := by
            by_contra hle
            push Not at hle
            have h1 : D l (x (φ k)) = 0 :=
              le_antisymm (by linarith [hf.nonneg (x (φ k)) y]) (hf.nonneg l (x (φ k)))
            have h2 : D (x (φ k)) y = 0 :=
              le_antisymm (by linarith [hf.nonneg l (x (φ k))]) (hf.nonneg (x (φ k)) y)
            have hly : l = y := (hf.eq_zero_iff.mp h1).trans (hf.eq_zero_iff.mp h2)
            rw [hly, hf.self y] at hpos
            exact lt_irrefl 0 hpos
          have hsum_lt : D l (x (φ k)) + D (x (φ k)) y < δ := by linarith [hl_lt, hy_lt]
          have htri := hf.triangle l y (x (φ k)) hpos
          have hf_lt : f (D l y) < f r := by
            linarith [hlt hsum_pos hsum_lt]
          exact hf.isControlFunction.lt_of_lt_of_pos hr hf_lt
      exact hxU (φ k) j (hsub_ball.trans hball)
    obtain ⟨r₀, hr₀, hleb⟩ := hlebesgue
    obtain ⟨s, hsA, hscov⟩ := hseq.isTotallyBounded hD hA r₀ hr₀
    choose idx hidx using fun x : s ↦ hleb x.val (hsA x.property)
    classical
    refine ⟨s.attach.image idx, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hscov hy)
    exact mem_iUnion₂.mpr ⟨idx ⟨x, hx⟩, Finset.mem_image_of_mem idx (Finset.mem_attach s ⟨x, hx⟩),
      hidx ⟨x, hx⟩ hyx⟩

/-- Every nonempty compact subset in `BMetric.inducedTopology D` of an $\mathcal{F}$-metric space
$(X, D)$ is totally bounded (`PaperLib.FMetric.IsTotallyBounded D A`). -/
theorem IsFMetric.isTotallyBounded_of_isCompact {D : X → X → ℝ} (hD : IsFMetric D)
    {A : Set X} (hA : A.Nonempty)
    (hc : @IsCompact X (BMetric.inducedTopology D) A) :
    IsTotallyBounded D A :=
  ((hD.isCompact_iff_isSeqCompact hA).mp hc).isTotallyBounded hD hA

end ConvergenceAndCompactness

end PaperLib.FMetric
