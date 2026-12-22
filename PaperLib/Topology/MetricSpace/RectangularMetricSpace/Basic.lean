module

public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

/-!
# Branciari Rectangular Metric Spaces, Cauchy Limit Uniqueness, and Convergence-Reflecting Maps

This module develops the foundational theory of Branciari rectangular metric spaces (generalized
metric spaces of order $2$, replacing the three-point triangle inequality with the four-point
quadrilateral inequality over pairwise distinct intermediate points), sequential and Cauchy
convergence, completeness, the infinite complete non-Hausdorff Branciari witness on `Bool ⊕ ℕ`, and
sequential/subsequential convergence-reflecting self-mappings:

1. **Topological convergence-reflecting self-mappings**: `PaperLib.IsSeqConvergentMap` and
   `PaperLib.IsSubseqConvergentMap` on general topological spaces, closure under identity and
   composition, and sufficient criteria on sequentially compact and compact Hausdorff spaces.
2. **Rectangular metrics**: `PaperLib.RectangularMetric.IsRectangularMetric`, set-difference
   characterization, metric embedding `PaperLib.RectangularMetric.isRectangularMetric_dist`, and
   nontrivial separation from the zero function.
3. **Sequences, completeness, and Cauchy limit uniqueness**:
   `PaperLib.RectangularMetric.ConvergesTo`, `PaperLib.RectangularMetric.IsCauchySeq`,
   `PaperLib.RectangularMetric.IsComplete`, metric-space equivalences, finite-carrier eventual
   constancy and completeness, and Cauchy limit uniqueness
   `PaperLib.RectangularMetric.IsRectangularMetric.convergesTo_unique_of_isCauchySeq`.
4. **Infinite complete non-Hausdorff Branciari witness**:
   `PaperLib.RectangularMetric.nonHausdorffDist` on `Bool ⊕ ℕ`, establishing completeness alongside
   non-unique limits of a non-Cauchy sequence and failure of the ordinary metric triangle
   inequality.
5. **Continuity, convergence-reflecting maps, and Kannan contractions on $(X, d)$**:
   `PaperLib.RectangularMetric.IsContinuous`, `PaperLib.RectangularMetric.IsSeqContinuous` (and
   their equivalence on any rectangular metric space),
   `PaperLib.RectangularMetric.IsSeqConvergent`, `PaperLib.RectangularMetric.IsSubseqConvergent`,
   metric bridges, finite-carrier criteria, and `PaperLib.RectangularMetric.IsKannanContraction`.

## Main definitions

- `PaperLib.IsSeqConvergentMap`, `PaperLib.IsSubseqConvergentMap`.
- `PaperLib.RectangularMetric.IsRectangularMetric`, `PaperLib.RectangularMetric.finThreeDist`,
  `PaperLib.RectangularMetric.ConvergesTo`, `PaperLib.RectangularMetric.IsCauchySeq`,
  `PaperLib.RectangularMetric.IsComplete`, `PaperLib.RectangularMetric.nonHausdorffDist`.
- `PaperLib.RectangularMetric.IsContinuous`, `PaperLib.RectangularMetric.IsSeqContinuous`,
  `PaperLib.RectangularMetric.IsSeqConvergent`, `PaperLib.RectangularMetric.IsSubseqConvergent`,
  `PaperLib.RectangularMetric.IsKannanContraction`.

## Main results

- `PaperLib.IsSeqConvergentMap.isSubseqConvergentMap`,
  `PaperLib.IsSubseqConvergentMap.of_seqCompactSpace`,
  `PaperLib.IsSeqConvergentMap.of_compactSpace_of_continuous_of_injective`.
- `PaperLib.RectangularMetric.isRectangularMetric_iff_mem_diff`,
  `PaperLib.RectangularMetric.isRectangularMetric_dist`,
  `PaperLib.RectangularMetric.IsRectangularMetric.convergesTo_unique_of_isCauchySeq`.
- `PaperLib.RectangularMetric.isRectangularMetric_nonHausdorffDist`,
  `PaperLib.RectangularMetric.not_triangle_nonHausdorffDist`,
  `PaperLib.RectangularMetric.isComplete_nonHausdorffDist`,
  `PaperLib.RectangularMetric.convergesTo_nonHausdorffDist_false`,
  `PaperLib.RectangularMetric.convergesTo_nonHausdorffDist_true`,
  `PaperLib.RectangularMetric.not_isCauchySeq_nonHausdorffDist_inr`.
- `PaperLib.RectangularMetric.IsRectangularMetric.isContinuous_iff_isSeqContinuous`.

## References

- A. Branciari, *A fixed point theorem of Banach-Caccioppoli type on a class of generalized metric
  spaces*, Publ. Math. Debrecen **57** (2000), 31–37, doi:10.5486/pmd.2000.2133.
- I. R. Sarma, J. M. Rao, and S. S. Rao, *Contractions over generalized metric spaces*,
  J. Nonlinear Sci. Appl. **2** (2009), 180–182, doi:10.22436/jnsa.002.03.06.
- A. Azam and M. Arshad, *Kannan fixed point theorem on generalized metric spaces*,
  J. Nonlinear Sci. Appl. **1** (2008), 45–48, doi:10.22436/jnsa.001.01.07.
- A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, *Two Fixed-Point Theorems for Special
  Mappings*, preprint (2009).
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  doi:10.1007/978-3-319-10927-5.
* S. Moradi, *Kannan Fixed-Point Theorem On Complete Metric Spaces And On Generalized Metric
  Spaces Depended an Another Function*, arXiv:0903.1577 (2009) (source licensed under CC BY
  3.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Topological Sequential and Subsequential Convergence-Reflecting Maps -/

namespace PaperLib

section TopologicalMaps

variable {X : Type*} [TopologicalSpace X]

/-- A self-mapping $T : X \to X$ on a topological space is *sequentially convergent* if every
sequence $(u_n)_{n \in \mathbb{N}}$ in $X$ whose image $(T(u_n))_{n \in \mathbb{N}}$ converges in
$X$ itself converges in $X$. -/
@[expose]
def IsSeqConvergentMap (T : X → X) : Prop :=
  ∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
    ∃ a : X, Tendsto u atTop (nhds a)

lemma isSeqConvergentMap_def (T : X → X) :
    IsSeqConvergentMap T = (∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
      ∃ a : X, Tendsto u atTop (nhds a)) := rfl

lemma isSeqConvergentMap_iff {T : X → X} :
    IsSeqConvergentMap T ↔ ∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
      ∃ a : X, Tendsto u atTop (nhds a) := Iff.rfl

/-- A self-mapping $T : X \to X$ on a topological space is *subsequentially convergent* if every
sequence $(u_n)_{n \in \mathbb{N}}$ in $X$ whose image $(T(u_n))_{n \in \mathbb{N}}$ converges in
$X$ admits a strictly monotone subsequence converging in $X$. -/
@[expose]
def IsSubseqConvergentMap (T : X → X) : Prop :=
  ∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
    ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (nhds a)

lemma isSubseqConvergentMap_def (T : X → X) :
    IsSubseqConvergentMap T = (∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
      ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (nhds a)) := rfl

lemma isSubseqConvergentMap_iff {T : X → X} :
    IsSubseqConvergentMap T ↔ ∀ u : ℕ → X, (∃ v : X, Tendsto (fun n ↦ T (u n)) atTop (nhds v)) →
      ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k ↦ u (φ k)) atTop (nhds a) := Iff.rfl

/-- Every sequentially convergent self-mapping on a topological space is subsequentially convergent
(witnessed by $\varphi = \mathrm{id}$). -/
theorem IsSeqConvergentMap.isSubseqConvergentMap {T : X → X} (h : IsSeqConvergentMap T) :
    IsSubseqConvergentMap T := fun u hu ↦
  let ⟨a, ha⟩ := h u hu
  ⟨a, id, strictMono_id, ha⟩

/-- The identity self-mapping on any topological space is sequentially convergent. -/
@[simp] theorem isSeqConvergentMap_id : IsSeqConvergentMap (id : X → X) := fun _ hu ↦ hu

/-- The identity self-mapping on any topological space is subsequentially convergent. -/
@[simp] theorem isSubseqConvergentMap_id : IsSubseqConvergentMap (id : X → X) :=
  isSeqConvergentMap_id.isSubseqConvergentMap

/-- Sequential convergence of self-mappings is closed under composition. -/
theorem IsSeqConvergentMap.comp {T S : X → X} (hT : IsSeqConvergentMap T)
    (hS : IsSeqConvergentMap S) : IsSeqConvergentMap (T ∘ S) :=
  fun u hu ↦ hS u (hT (fun n ↦ S (u n)) hu)

/-- Subsequential convergence of self-mappings is closed under composition. -/
theorem IsSubseqConvergentMap.comp {T S : X → X} (hT : IsSubseqConvergentMap T)
    (hS : IsSubseqConvergentMap S) : IsSubseqConvergentMap (T ∘ S) := by
  intro u hu
  rcases hT (fun n ↦ S (u n)) hu with ⟨w, φ₁, hφ₁, hw⟩
  rcases hS (fun k ↦ u (φ₁ k)) ⟨w, hw⟩ with ⟨a, φ₂, hφ₂, ha⟩
  exact ⟨a, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ha⟩

/-- On a sequentially compact space, every self-mapping is subsequentially convergent. -/
theorem IsSubseqConvergentMap.of_seqCompactSpace [SeqCompactSpace X] (T : X → X) :
    IsSubseqConvergentMap T :=
  fun u _ ↦ SeqCompactSpace.tendsto_subseq u

/-- Every continuous injective self-mapping on a compact Hausdorff space is sequentially
convergent. -/
theorem IsSeqConvergentMap.of_compactSpace_of_continuous_of_injective [CompactSpace X] [T2Space X]
    {T : X → X} (hcont : Continuous T) (hinj : Function.Injective T) :
    IsSeqConvergentMap T := by
  have hemb := hcont.isClosedEmbedding hinj
  intro u ⟨v, hv⟩
  rcases hemb.isClosed_range.mem_of_tendsto hv
    (Eventually.of_forall fun n ↦ mem_range_self (u n)) with ⟨a, rfl⟩
  exact ⟨a, hemb.isInducing.tendsto_nhds_iff.mpr hv⟩

end TopologicalMaps

end PaperLib

namespace PaperLib.RectangularMetric

/-! ### Branciari Rectangular Metrics -/

section Definition

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *Branciari rectangular metric* (generalized
metric of order $2$) if $d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d$ is symmetric, and
$d(x, y) \le d(x, w) + d(w, z) + d(z, y)$ whenever $w, z \in X \setminus \{x, y\}$ satisfy
$w \ne z$. -/
@[expose]
def IsRectangularMetric (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z → d x y ≤ d x w + d w z + d z y

/-- Definitional unfolding of `PaperLib.RectangularMetric.IsRectangularMetric`. -/
lemma isRectangularMetric_def (d : X → X → ℝ) :
    IsRectangularMetric d =
      ((∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z → d x y ≤ d x w + d w z + d z y) := rfl

/-- Unfolding characterization of `PaperLib.RectangularMetric.IsRectangularMetric`. -/
lemma isRectangularMetric_iff {d : X → X → ℝ} :
    IsRectangularMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y w z, w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z → d x y ≤ d x w + d w z + d z y :=
  Iff.rfl

/-- Equivalent set-difference formulation of `PaperLib.RectangularMetric.IsRectangularMetric`
quantifying $w, z \in X \setminus \{x, y\}$ with $w \ne z$. -/
theorem isRectangularMetric_iff_mem_diff {d : X → X → ℝ} :
    IsRectangularMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y, ∀ w ∈ (Set.univ : Set X) \ {x, y}, ∀ z ∈ (Set.univ : Set X) \ {x, y},
          w ≠ z → d x y ≤ d x w + d w z + d z y := by
  simp only [isRectangularMetric_iff, Set.mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff,
    not_or, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x y w hw z hz hwz ↦ h x y w z hw.1 hw.2 hz.1 hz.2 hwz,
    fun h x y w z hwx hwy hzx hzy hwz ↦ h x y w ⟨hwx, hwy⟩ z ⟨hzx, hzy⟩ hwz⟩

/-- Characterization of `PaperLib.RectangularMetric.IsRectangularMetric` restricting the
quadrilateral inequality to quadruples of pairwise distinct points ($x \ne y$ in addition to
$w, z \in X \setminus \{x, y\}$ with $w \ne z$). -/
theorem isRectangularMetric_iff_pairwise_ne {d : X → X → ℝ} :
    IsRectangularMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        ∀ x y w z, x ≠ y → w ≠ x → w ≠ y → z ≠ x → z ≠ y → w ≠ z →
          d x y ≤ d x w + d w z + d z y := by
  rw [isRectangularMetric_iff]
  refine and_congr_right fun hnonneg ↦ and_congr_right fun heq ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y w z _ hwx hwy hzx hzy hwz ↦ h x y w z hwx hwy hzx hzy hwz,
    fun h x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [(heq x x).mpr rfl]
    linarith [hnonneg x w, hnonneg w z, hnonneg z x]
  · exact h x y w z hxy hwx hwy hzx hzy hwz

/-- On any finite carrier of cardinality at most $3$, the quadrilateral inequality is vacuous on
pairwise distinct quadruples, so any nonnegative symmetric point-separating function is a
Branciari rectangular metric. -/
theorem isRectangularMetric_of_card_le_three [Fintype X] (hcard : Fintype.card X ≤ 3)
    {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) (heq : ∀ x y, d x y = 0 ↔ x = y)
    (hsymm : ∀ x y, d x y = d y x) : IsRectangularMetric d := by
  rw [isRectangularMetric_iff_pairwise_ne]
  refine ⟨hnonneg, heq, hsymm, fun x y w z hxy hwx hwy hzx hzy hwz ↦ ?_⟩
  let f : Fin 4 → X := fun i ↦
    match i.val with
    | 0 => x
    | 1 => y
    | 2 => w
    | _ => z
  have hfinj : Function.Injective f := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩ hij <;> try omega
    all_goals first | exact absurd hij hxy | exact absurd hij hxy.symm |
      exact absurd hij hwx | exact absurd hij hwx.symm |
      exact absurd hij hwy | exact absurd hij hwy.symm |
      exact absurd hij hzx | exact absurd hij hzx.symm |
      exact absurd hij hzy | exact absurd hij hzy.symm |
      exact absurd hij hwz | exact absurd hij hwz.symm
  have h4 : Fintype.card (Fin 4) ≤ Fintype.card X := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at h4
  omega

/-- Every rectangular metric takes nonnegative values. -/
lemma IsRectangularMetric.nonneg {d : X → X → ℝ} (hd : IsRectangularMetric d) (x y : X) :
    0 ≤ d x y := hd.1 x y

/-- A rectangular metric vanishes if and only if its arguments are equal. -/
lemma IsRectangularMetric.eq_zero_iff {d : X → X → ℝ} (hd : IsRectangularMetric d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.1 x y

/-- Self-distance vanishes in any rectangular metric space. -/
lemma IsRectangularMetric.self {d : X → X → ℝ} (hd : IsRectangularMetric d) (x : X) :
    d x x = 0 := hd.eq_zero_iff.mpr rfl

/-- Distinct points in a rectangular metric space have strictly positive distance. -/
lemma IsRectangularMetric.pos_of_ne {d : X → X → ℝ} (hd : IsRectangularMetric d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- Symmetry of a rectangular metric. -/
lemma IsRectangularMetric.symm {d : X → X → ℝ} (hd : IsRectangularMetric d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Quadrilateral (rectangular) inequality of a rectangular metric for distinct intermediate points
$w, z \notin \{x, y\}$. -/
lemma IsRectangularMetric.rect {d : X → X → ℝ} (hd : IsRectangularMetric d) {x y w z : X}
    (hwx : w ≠ x) (hwy : w ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (hwz : w ≠ z) :
    d x y ≤ d x w + d w z + d z y :=
  hd.2.2.2 x y w z hwx hwy hzx hzy hwz

/-- Every ordinary metric space $(X, \mathrm{dist})$ is a rectangular metric space. -/
theorem isRectangularMetric_dist [MetricSpace X] : IsRectangularMetric (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm,
    fun x y w z _ _ _ _ _ ↦ dist_triangle4 x w z y⟩

/-- Pulling back a rectangular metric along an injective map yields a rectangular metric. -/
theorem IsRectangularMetric.comp_injective {Y : Type*} {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {f : Y → X} (hf : Function.Injective f) :
    IsRectangularMetric (fun y₁ y₂ ↦ d (f y₁) (f y₂)) :=
  ⟨fun y₁ y₂ ↦ hd.nonneg (f y₁) (f y₂),
    fun _ _ ↦ hd.eq_zero_iff.trans hf.eq_iff,
    fun y₁ y₂ ↦ hd.symm (f y₁) (f y₂),
    fun _ _ _ _ hwx hwy hzx hzy hwz ↦
      hd.rect (hf.ne hwx) (hf.ne hwy) (hf.ne hzx) (hf.ne hzy) (hf.ne hwz)⟩

/-- Restricting a rectangular metric on $X$ to any subset $Y \subseteq X$ yields a rectangular
metric on $Y$. -/
theorem IsRectangularMetric.restrict {d : X → X → ℝ} (hd : IsRectangularMetric d) (Y : Set X) :
    IsRectangularMetric (fun x y : Y ↦ d x.val y.val) :=
  hd.comp_injective Subtype.val_injective

/-- Scaling a rectangular metric by a positive real constant $c > 0$ yields a rectangular metric. -/
theorem IsRectangularMetric.const_mul {d : X → X → ℝ} (hd : IsRectangularMetric d) {c : ℝ}
    (hc : 0 < c) : IsRectangularMetric (fun x y ↦ c * d x y) := by
  refine ⟨fun x y ↦ mul_nonneg hc.le (hd.nonneg x y), fun x y ↦ ?_,
    fun x y ↦ congrArg (c * ·) (hd.symm x y), fun x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hd.eq_zero_iff]
  · calc c * d x y ≤ c * (d x w + d w z + d z y) :=
          mul_le_mul_of_nonneg_left (hd.rect hwx hwy hzx hzy hwz) hc.le
      _ = c * d x w + c * d w z + c * d z y := by rw [mul_add, mul_add]

/-- On any nontrivial carrier, the identically zero function is not a rectangular metric. -/
theorem not_isRectangularMetric_const_zero [Nontrivial X] :
    ¬ IsRectangularMetric (fun _ _ : X ↦ (0 : ℝ)) := fun hd ↦
  let ⟨_, _, hxy⟩ := exists_pair_ne X
  hxy (hd.eq_zero_iff.mp rfl)

end Definition

/-- Concrete rectangular metric on `Fin 3` setting $d(x, x) = 0$, $d(0, 2) = d(2, 0) = 3$, and
$d(0, 1) = d(1, 0) = d(1, 2) = d(2, 1) = 1$, which satisfies the rectangular inequality vacuously
while violating the three-point metric triangle inequality. -/
@[expose]
def finThreeDist (x y : Fin 3) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3
  else 1

lemma finThreeDist_def (x y : Fin 3) :
    finThreeDist x y =
      if x = y then 0
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3
      else 1 := rfl

@[simp, grind =] lemma finThreeDist_self (x : Fin 3) : finThreeDist x x = 0 := by
  simp [finThreeDist_def]

/-- `PaperLib.RectangularMetric.finThreeDist` is a Branciari rectangular metric on `Fin 3`. -/
theorem isRectangularMetric_finThreeDist : IsRectangularMetric finThreeDist := by
  refine isRectangularMetric_of_card_le_three (by simp) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_)
  · rw [finThreeDist_def]; split_ifs <;> norm_num
  · rw [finThreeDist_def]
    split_ifs with h1 _
    · simp [h1]
    · norm_num [h1]
    · norm_num [h1]
  · rcases x with ⟨_ | _ | _ | x, hx⟩ <;> rcases y with ⟨_ | _ | _ | y, hy⟩ <;> try omega
    all_goals norm_num [finThreeDist_def, Fin.ext_iff]

/-- `PaperLib.RectangularMetric.finThreeDist` violates the ordinary three-point metric triangle
inequality $d(0, 2) \le d(0, 1) + d(1, 2)$. -/
theorem not_triangle_finThreeDist :
    ¬ ∀ x y z : Fin 3, finThreeDist x y ≤ finThreeDist x z + finThreeDist z y := by
  intro htri
  have h := htri 0 2 1
  norm_num [finThreeDist_def, Fin.ext_iff] at h

/-! ### Sequences, Completeness, and Cauchy Limit Uniqueness -/

section Sequences

variable {X : Type*}

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, d)$ *converges* to $a \in X$ if
$\lim_{n \to \infty} d(u_n, a) = 0$. -/
@[expose]
def ConvergesTo (d : X → X → ℝ) (u : ℕ → X) (a : X) : Prop :=
  Tendsto (fun n ↦ d (u n) a) atTop (nhds 0)

lemma convergesTo_def (d : X → X → ℝ) (u : ℕ → X) (a : X) :
    ConvergesTo d u a = Tendsto (fun n ↦ d (u n) a) atTop (nhds 0) := rfl

@[grind =] lemma convergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ Tendsto (fun n ↦ d (u n) a) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of sequential convergence in a rectangular metric space. -/
theorem IsRectangularMetric.convergesTo_iff_eps {d : X → X → ℝ} (hd : IsRectangularMetric d)
    {u : ℕ → X} {a : X} :
    ConvergesTo d u a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) a < ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u n) a)] at hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u n) a)]
    exact hN n hn

/-- Every constant sequence converges to its constant value in a rectangular metric space. -/
theorem IsRectangularMetric.convergesTo_const {d : X → X → ℝ} (hd : IsRectangularMetric d)
    (c : X) : ConvergesTo d (fun _ ↦ c) c := by
  rw [convergesTo_iff]; simp [hd.self c]

/-- Any sequence eventually equal to $a$ converges to $a$ in a rectangular metric space. -/
theorem IsRectangularMetric.convergesTo_of_eventually_eq {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {u : ℕ → X} {a : X} (h : ∀ᶠ n in atTop, u n = a) :
    ConvergesTo d u a :=
  (hd.convergesTo_const a).congr' (h.mono fun _ hn ↦ congrArg (fun x ↦ d x a) hn.symm)

/-- Shifting a sequence by $k$ steps preserves convergence in $(X, d)$. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a) (k : ℕ) :
    ConvergesTo d (fun n ↦ u (n + k)) a :=
  hu.comp (tendsto_add_atTop_nat k)

/-- Every subsequence along $\varphi : \mathbb{N} \to \mathbb{N}$ tending to $+\infty$ of a
convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : ConvergesTo d (fun k ↦ u (φ k)) a :=
  hu.comp hφ

/-- Every strictly monotone subsequence of a convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq_strictMono {d : X → X → ℝ} {u : ℕ → X} {a : X} (hu : ConvergesTo d u a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ConvergesTo d (fun k ↦ u (φ k)) a :=
  hu.subseq hφ.tendsto_atTop

/-- On a metric space, `PaperLib.RectangularMetric.ConvergesTo dist u a` agrees with standard
topological convergence `Tendsto u atTop (nhds a)`. -/
theorem convergesTo_dist_iff [MetricSpace X] {u : ℕ → X} {a : X} :
    ConvergesTo (dist : X → X → ℝ) u a ↔ Tendsto u atTop (nhds a) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ in $(X, d)$ is *Cauchy* if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(u_m, u_n) < \varepsilon$ for all $m, n \ge N$. -/
@[expose]
def IsCauchySeq (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε

lemma isCauchySeq_def (d : X → X → ℝ) (u : ℕ → X) :
    IsCauchySeq d u = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) := rfl

lemma isCauchySeq_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε := Iff.rfl

/-- Every constant sequence in a rectangular metric space is Cauchy. -/
theorem IsRectangularMetric.isCauchySeq_const {d : X → X → ℝ} (hd : IsRectangularMetric d)
    (c : X) : IsCauchySeq d (fun _ ↦ c) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [hd.self c] using hε⟩

/-- Shifting a Cauchy sequence by $k$ steps preserves Cauchyness in $(X, d)$. -/
theorem IsCauchySeq.shift {d : X → X → ℝ} {u : ℕ → X} (h : IsCauchySeq d u) (k : ℕ) :
    IsCauchySeq d (fun n ↦ u (n + k)) := fun ε hε ↦
  let ⟨N, hN⟩ := h ε hε
  ⟨N, fun m hm n hn ↦ hN (m + k) (hm.trans (Nat.le_add_right m k))
    (n + k) (hn.trans (Nat.le_add_right n k))⟩

/-- Every strictly monotone subsequence of a Cauchy sequence in $(X, d)$ is Cauchy. -/
theorem IsCauchySeq.subseq_strictMono {d : X → X → ℝ} {u : ℕ → X} (hu : IsCauchySeq d u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsCauchySeq d (fun k ↦ u (φ k)) := fun ε hε ↦
  let ⟨N, hN⟩ := hu ε hε
  ⟨N, fun m hm n hn ↦ hN (φ m) (hm.trans (hφ.id_le m)) (φ n) (hn.trans (hφ.id_le n))⟩

/-- Adjacent distances $d(u_n, u_{n+1})$ tend to $0$ along any Cauchy sequence in a rectangular
metric space. -/
theorem IsRectangularMetric.tendsto_succ_of_isCauchySeq {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    Tendsto (fun n ↦ d (u n) (u (n + 1))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (Nat.le_succ_of_le hn)

/-- On a metric space, `PaperLib.RectangularMetric.IsCauchySeq dist u` agrees with `CauchySeq u`. -/
theorem isCauchySeq_dist_iff [MetricSpace X] {u : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff, isCauchySeq_iff]

/-- A rectangular metric space $(X, d)$ is *complete* if every Cauchy sequence in $(X, d)$
converges to some limit in $X$. -/
@[expose]
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a

lemma isComplete_def (d : X → X → ℝ) :
    IsComplete d = (∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a) := rfl

lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ u : ℕ → X, IsCauchySeq d u → ∃ a : X, ConvergesTo d u a := Iff.rfl

/-- On a metric space, `PaperLib.RectangularMetric.IsComplete dist` agrees with
`CompleteSpace X`. -/
theorem isComplete_dist_iff [MetricSpace X] :
    IsComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    rcases h u (isCauchySeq_dist_iff.mpr hu) with ⟨a, ha⟩
    exact ⟨a, convergesTo_dist_iff.mp ha⟩
  · intro h u hu
    have : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_dist_iff.mp hu) with ⟨a, ha⟩
    exact ⟨a, convergesTo_dist_iff.mpr ha⟩

private lemma exists_frequently_eq_of_finite [Finite X] (u : ℕ → X) :
    ∃ a : X, ∃ᶠ n in atTop, u n = a := by
  by_contra hnone
  push Not at hnone
  rcases (eventually_all.mpr hnone).exists with ⟨n, hn⟩
  exact hn (u n) rfl

/-- On a finite rectangular metric space, every sequence converging to $a$ is eventually equal to
$a$. -/
theorem IsRectangularMetric.eventually_eq_of_convergesTo_of_finite [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {u : ℕ → X} {a : X} (hu : ConvergesTo d u a) :
    ∀ᶠ n in atTop, u n = a := by
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases (hd.convergesTo_iff_eps.mp hu) (d x a) (hd.pos_of_ne hxa) with ⟨N, hN⟩
    exact eventually_atTop.mpr ⟨N, fun n hn hun ↦ lt_irrefl _ (hun ▸ hN n hn)⟩
  exact (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl

/-- On a finite rectangular metric space, every Cauchy sequence is eventually constant. -/
theorem IsRectangularMetric.eventually_const_of_isCauchySeq_of_finite [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {u : ℕ → X} (hu : IsCauchySeq d u) :
    ∃ a : X, ∀ᶠ n in atTop, u n = a := by
  rcases exists_frequently_eq_of_finite u with ⟨a, ha⟩
  have hall : ∀ x : {x : X // x ≠ a}, ∀ᶠ n in atTop, u n ≠ x.val := fun ⟨x, hxa⟩ ↦ by
    rcases hu (d a x) (hd.pos_of_ne hxa.symm) with ⟨N, hN⟩
    rcases (frequently_atTop.mp ha) N with ⟨m, hm, hum⟩
    refine eventually_atTop.mpr ⟨N, fun n hn hun ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [hum, hun] at hlt
    exact lt_irrefl _ hlt
  exact ⟨a, (eventually_all.mpr hall).mono fun n hn ↦ by_contra fun hne ↦ hn ⟨u n, hne⟩ rfl⟩

/-- Every finite rectangular metric space is complete. -/
theorem IsRectangularMetric.isComplete_of_finite [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) : IsComplete d := fun _ hu ↦
  let ⟨a, ha⟩ := hd.eventually_const_of_isCauchySeq_of_finite hu
  ⟨a, hd.convergesTo_of_eventually_eq ha⟩

/-- In any rectangular metric space, limits of *Cauchy* sequences are unique: if $(u_n)$ is Cauchy
and converges to both $a$ and $b$, then $a = b$. -/
theorem IsRectangularMetric.convergesTo_unique_of_isCauchySeq {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {u : ℕ → X} {a b : X} (hc : IsCauchySeq d u)
    (ha : ConvergesTo d u a) (hb : ConvergesTo d u b) : a = b := by
  by_contra hab
  have hpos : 0 < d a b := hd.pos_of_ne hab
  have hε : 0 < d a b / 4 := by linarith
  rcases (hd.convergesTo_iff_eps.mp ha) (d a b / 4) hε with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hb) (d a b / 4) hε with ⟨N₂, hN₂⟩
  rcases hc (d a b / 4) hε with ⟨N₃, hN₃⟩
  let N := max (max N₁ N₂) N₃
  have hN_ge₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_left _ N₃)
  have hN_ge₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_left _ N₃)
  have hN_ge₃ : N₃ ≤ N := le_max_right _ N₃
  have hne_a : ∀ k ≥ N, u k ≠ a := fun k hk heq ↦ by
    have hlt := hN₂ k (hN_ge₂.trans hk); rw [heq] at hlt; linarith
  have hne_b : ∀ k ≥ N, u k ≠ b := fun k hk heq ↦ by
    have hlt := hN₁ k (hN_ge₁.trans hk); rw [heq, hd.symm b a] at hlt; linarith
  by_cases hex : ∃ n ≥ N, u n ≠ u N
  · rcases hex with ⟨n, hn, hne⟩
    have hrect := hd.rect (hne_a N le_rfl) (hne_b N le_rfl) (hne_a n hn) (hne_b n hn) hne.symm
    rw [hd.symm a (u N)] at hrect
    linarith [hN₁ N hN_ge₁, hN₃ N hN_ge₃ n (hN_ge₃.trans hn), hN₂ n (hN_ge₂.trans hn)]
  · push Not at hex
    rcases (hd.convergesTo_iff_eps.mp ha) (d (u N) a) (hd.pos_of_ne (hne_a N le_rfl)) with ⟨M, hM⟩
    have hlt := hM (max N M) (le_max_right N M)
    rw [hex (max N M) (le_max_left N M)] at hlt
    exact lt_irrefl _ hlt

end Sequences

/-! ### Infinite Complete Non-Hausdorff Branciari Witness (`Bool ⊕ ℕ`) -/

/-- Canonical infinite Branciari rectangular metric on `Bool ⊕ ℕ`: distinct points inside `Bool`
or inside `ℕ` sit at unit distance $1$, while each `Sum.inl b` lies at distance $1 / (n + 2)$ from
`Sum.inr n`. -/
@[expose]
noncomputable def nonHausdorffDist : Bool ⊕ ℕ → Bool ⊕ ℕ → ℝ
  | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 0 else 1
  | Sum.inr m, Sum.inr n => if m = n then 0 else 1
  | Sum.inl _, Sum.inr n => 1 / ((n : ℝ) + 2)
  | Sum.inr n, Sum.inl _ => 1 / ((n : ℝ) + 2)

lemma nonHausdorffDist_def (x y : Bool ⊕ ℕ) :
    nonHausdorffDist x y =
      match x, y with
      | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 0 else 1
      | Sum.inr m, Sum.inr n => if m = n then 0 else 1
      | Sum.inl _, Sum.inr n => 1 / ((n : ℝ) + 2)
      | Sum.inr n, Sum.inl _ => 1 / ((n : ℝ) + 2) := rfl

@[simp, grind =] lemma nonHausdorffDist_self (x : Bool ⊕ ℕ) : nonHausdorffDist x x = 0 := by
  cases x <;> simp [nonHausdorffDist_def]

@[simp, grind =] lemma nonHausdorffDist_inl_inl (b₁ b₂ : Bool) :
    nonHausdorffDist (Sum.inl b₁) (Sum.inl b₂) = if b₁ = b₂ then 0 else 1 := rfl

@[simp, grind =] lemma nonHausdorffDist_inr_inr (m n : ℕ) :
    nonHausdorffDist (Sum.inr m) (Sum.inr n) = if m = n then 0 else 1 := rfl

@[simp, grind =] lemma nonHausdorffDist_inl_inr (b : Bool) (n : ℕ) :
    nonHausdorffDist (Sum.inl b) (Sum.inr n) = 1 / ((n : ℝ) + 2) := rfl

@[simp, grind =] lemma nonHausdorffDist_inr_inl (n : ℕ) (b : Bool) :
    nonHausdorffDist (Sum.inr n) (Sum.inl b) = 1 / ((n : ℝ) + 2) := rfl

private lemma nonHausdorffDist_nonneg (x y : Bool ⊕ ℕ) : 0 ≤ nonHausdorffDist x y := by
  cases x <;> cases y <;> simp only [nonHausdorffDist_inl_inl, nonHausdorffDist_inr_inr,
    nonHausdorffDist_inl_inr, nonHausdorffDist_inr_inl]
  · split_ifs <;> norm_num
  · positivity
  · positivity
  · split_ifs <;> norm_num

private lemma nonHausdorffDist_le_one (x y : Bool ⊕ ℕ) : nonHausdorffDist x y ≤ 1 := by
  cases x with
  | inl b₁ =>
    cases y with
    | inl b₂ => simp only [nonHausdorffDist_inl_inl]; split_ifs <;> norm_num
    | inr n =>
      simp only [nonHausdorffDist_inl_inr, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  | inr m =>
    cases y with
    | inl b₂ =>
      simp only [nonHausdorffDist_inr_inl, div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    | inr n => simp only [nonHausdorffDist_inr_inr]; split_ifs <;> norm_num

private lemma one_le_nonHausdorffDist_of_same_side {u v : Bool ⊕ ℕ} (huv : u ≠ v)
    (hside : u.isLeft = v.isLeft) : 1 ≤ nonHausdorffDist u v := by
  cases u with
  | inl b₁ =>
    cases v with
    | inl b₂ => simp [show b₁ ≠ b₂ from fun h ↦ huv (congrArg Sum.inl h)]
    | inr _ => simp at hside
  | inr m =>
    cases v with
    | inl _ => simp at hside
    | inr n => simp [show m ≠ n from fun h ↦ huv (congrArg Sum.inr h)]

/-- `PaperLib.RectangularMetric.nonHausdorffDist` is a Branciari rectangular metric on
`Bool ⊕ ℕ`. -/
theorem isRectangularMetric_nonHausdorffDist : IsRectangularMetric nonHausdorffDist := by
  refine ⟨nonHausdorffDist_nonneg, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y w z hwx hwy hzx hzy hwz ↦ ?_⟩
  · cases x with
    | inl b₁ =>
      cases y with
      | inl b₂ => simp only [nonHausdorffDist_inl_inl, Sum.inl.injEq]; split_ifs with h <;> simp [h]
      | inr n => simp only [nonHausdorffDist_inl_inr, reduceCtorEq, iff_false]; positivity
    | inr m =>
      cases y with
      | inl b₂ => simp only [nonHausdorffDist_inr_inl, reduceCtorEq, iff_false]; positivity
      | inr n => simp only [nonHausdorffDist_inr_inr, Sum.inr.injEq]; split_ifs with h <;> simp [h]
  · cases x <;> cases y <;> simp [eq_comm]
  · by_cases hxy : x = y
    · subst hxy; rw [nonHausdorffDist_self]
      linarith [nonHausdorffDist_nonneg x w, nonHausdorffDist_nonneg w z,
        nonHausdorffDist_nonneg z x]
    · by_cases hxw_side : x.isLeft = w.isLeft
      · linarith [nonHausdorffDist_le_one x y,
          one_le_nonHausdorffDist_of_same_side hwx.symm hxw_side,
          nonHausdorffDist_nonneg w z, nonHausdorffDist_nonneg z y]
      · by_cases hwz_side : w.isLeft = z.isLeft
        · linarith [nonHausdorffDist_le_one x y,
            one_le_nonHausdorffDist_of_same_side hwz hwz_side,
            nonHausdorffDist_nonneg x w, nonHausdorffDist_nonneg z y]
        · by_cases hzy_side : z.isLeft = y.isLeft
          · linarith [nonHausdorffDist_le_one x y,
              one_le_nonHausdorffDist_of_same_side hzy hzy_side,
              nonHausdorffDist_nonneg x w, nonHausdorffDist_nonneg w z]
          · match x, w, z, y with
            | Sum.inl _, Sum.inr m, Sum.inl _, Sum.inr n =>
              simp only [nonHausdorffDist_inl_inr, nonHausdorffDist_inr_inl]
              have hm : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
              linarith
            | Sum.inr m, Sum.inl _, Sum.inr n, Sum.inl _ =>
              simp only [nonHausdorffDist_inl_inr, nonHausdorffDist_inr_inl]
              have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
              linarith
            | Sum.inl _, Sum.inl _, _, _ => simp at hxw_side
            | Sum.inr _, Sum.inr _, _, _ => simp at hxw_side
            | _, Sum.inl _, Sum.inl _, _ => simp at hwz_side
            | _, Sum.inr _, Sum.inr _, _ => simp at hwz_side
            | _, _, Sum.inl _, Sum.inl _ => simp at hzy_side
            | _, _, Sum.inr _, Sum.inr _ => simp at hzy_side

/-- `PaperLib.RectangularMetric.nonHausdorffDist` fails the three-point metric triangle inequality
(witnessed by `Sum.inl false`, `Sum.inl true`, and `Sum.inr 1`). -/
theorem not_triangle_nonHausdorffDist :
    ¬ ∀ x y z : Bool ⊕ ℕ, nonHausdorffDist x y ≤ nonHausdorffDist x z + nonHausdorffDist z y := by
  intro htri
  have h := htri (Sum.inl false) (Sum.inl true) (Sum.inr 1)
  norm_num at h

private lemma eq_of_nonHausdorffDist_lt_half_same_side {p q : Bool ⊕ ℕ}
    (hlt : nonHausdorffDist p q < 1 / 2) (hside : p.isLeft = q.isLeft) : p = q := by
  by_contra hne
  linarith [one_le_nonHausdorffDist_of_same_side hne hside]

/-- Every Cauchy sequence in `(Bool ⊕ ℕ, nonHausdorffDist)` is eventually constant. -/
theorem eventually_const_of_isCauchySeq_nonHausdorffDist {u : ℕ → Bool ⊕ ℕ}
    (hc : IsCauchySeq nonHausdorffDist u) : ∃ a : Bool ⊕ ℕ, ∀ᶠ n in atTop, u n = a := by
  rcases hc (1 / 2) (by norm_num) with ⟨N, hN⟩
  by_cases hex : ∃ m ≥ N, u m ≠ u N
  · rcases hex with ⟨M, hM, hMN⟩
    have hside_ne : (u M).isLeft ≠ (u N).isLeft :=
      fun hs ↦ hMN (eq_of_nonHausdorffDist_lt_half_same_side (hN M hM N le_rfl) hs)
    have hmem : ∀ n ≥ N, u n = u N ∨ u n = u M := fun n hn ↦ by
      by_cases hs : (u n).isLeft = (u N).isLeft
      · exact Or.inl (eq_of_nonHausdorffDist_lt_half_same_side (hN n hn N le_rfl) hs)
      · have hsM : (u n).isLeft = (u M).isLeft := by
          revert hs hside_ne
          cases (u n).isLeft <;> cases (u N).isLeft <;> cases (u M).isLeft <;> decide
        exact Or.inr (eq_of_nonHausdorffDist_lt_half_same_side (hN n hn M hM) hsM)
    rcases hc (nonHausdorffDist (u N) (u M))
      (isRectangularMetric_nonHausdorffDist.pos_of_ne hMN.symm) with ⟨N₂, hN₂⟩
    let K := max N N₂
    have hKN : N ≤ K := le_max_left N N₂
    have hKN₂ : N₂ ≤ K := le_max_right N N₂
    refine ⟨u K, eventually_atTop.mpr ⟨K, fun n hn ↦ by_contra fun hne ↦ ?_⟩⟩
    have hlt := hN₂ K hKN₂ n (hKN₂.trans hn)
    rcases hmem K hKN with hK | hK <;> rcases hmem n (hKN.trans hn) with hn' | hn'
    · exact hne (hn'.trans hK.symm)
    · rw [hK, hn'] at hlt; exact lt_irrefl _ hlt
    · rw [hK, hn', isRectangularMetric_nonHausdorffDist.symm (u M) (u N)] at hlt
      exact lt_irrefl _ hlt
    · exact hne (hn'.trans hK.symm)
  · push Not at hex
    exact ⟨u N, eventually_atTop.mpr ⟨N, hex⟩⟩

/-- The infinite Branciari rectangular metric space `(Bool ⊕ ℕ, nonHausdorffDist)` is complete. -/
theorem isComplete_nonHausdorffDist : IsComplete nonHausdorffDist := fun _ hc ↦
  let ⟨a, ha⟩ := eventually_const_of_isCauchySeq_nonHausdorffDist hc
  ⟨a, isRectangularMetric_nonHausdorffDist.convergesTo_of_eventually_eq ha⟩

private lemma convergesTo_nonHausdorffDist_inl (b : Bool) :
    ConvergesTo nonHausdorffDist Sum.inr (Sum.inl b) := by
  rw [isRectangularMetric_nonHausdorffDist.convergesTo_iff_eps]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [nonHausdorffDist_inr_inl, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hε).mp hN]

/-- The sequence $n \mapsto \mathrm{inr}(n)$ converges to $\mathrm{inl}(\mathrm{false})$ in
`(Bool ⊕ ℕ, nonHausdorffDist)`. -/
theorem convergesTo_nonHausdorffDist_false :
    ConvergesTo nonHausdorffDist Sum.inr (Sum.inl false) :=
  convergesTo_nonHausdorffDist_inl false

/-- The sequence $n \mapsto \mathrm{inr}(n)$ also converges to $\mathrm{inl}(\mathrm{true})$ in
`(Bool ⊕ ℕ, nonHausdorffDist)`, witnessing non-Hausdorff sequential convergence of a non-Cauchy
sequence in a complete rectangular metric space. -/
theorem convergesTo_nonHausdorffDist_true :
    ConvergesTo nonHausdorffDist Sum.inr (Sum.inl true) :=
  convergesTo_nonHausdorffDist_inl true

/-- The sequence $n \mapsto \mathrm{inr}(n)$ is not Cauchy in `(Bool ⊕ ℕ, nonHausdorffDist)`. -/
theorem not_isCauchySeq_nonHausdorffDist_inr : ¬ IsCauchySeq nonHausdorffDist Sum.inr := by
  intro hc
  rcases hc 1 zero_lt_one with ⟨N, hN⟩
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  simp at hlt

/-- Distance to `Sum.inl true` fails to be sequentially continuous along
`Sum.inr n → Sum.inl false`: `nonHausdorffDist (Sum.inr n) (Sum.inl true) → 0`, whereas
`nonHausdorffDist (Sum.inl false) (Sum.inl true) = 1`. -/
theorem not_tendsto_nonHausdorffDist_true_inr :
    ¬ Tendsto (fun n : ℕ ↦ nonHausdorffDist (Sum.inr n) (Sum.inl true)) atTop
        (nhds (nonHausdorffDist (Sum.inl false) (Sum.inl true))) := by
  intro ht
  have h01 : nonHausdorffDist (Sum.inl false) (Sum.inl true) = 0 :=
    tendsto_nhds_unique ht (convergesTo_iff.mp convergesTo_nonHausdorffDist_true)
  norm_num at h01

/-- Open `nonHausdorffDist`-balls of arbitrary positive radii $r_1, r_2 > 0$ around `Sum.inl false`
and `Sum.inl true` always intersect (witnessed by `Sum.inr n` for large $n$), failing Hausdorff
separation of balls. -/
theorem exists_mem_nonHausdorffDist_balls {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ z : Bool ⊕ ℕ,
      nonHausdorffDist (Sum.inl false) z < r₁ ∧ nonHausdorffDist (Sum.inl true) z < r₂ := by
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  rcases (isRectangularMetric_nonHausdorffDist.convergesTo_iff_eps.mp
    convergesTo_nonHausdorffDist_false) (min r₁ r₂) hr with ⟨n, hn⟩
  have hlt : 1 / ((n : ℝ) + 2) < min r₁ r₂ := by
    simpa only [nonHausdorffDist_inr_inl] using hn n le_rfl
  exact ⟨Sum.inr n, hlt.trans_le (min_le_left r₁ r₂), hlt.trans_le (min_le_right r₁ r₂)⟩

/-! ### Continuity, Sequential/Subsequential Convergence, and Kannan Contractions on $(X, d)$ -/

section Maps

variable {X : Type*}

/-- A self-mapping $T : X \to X$ on $(X, d)$ is *$\varepsilon$-$\delta$ continuous* if for every
$x \in X$ and $\varepsilon > 0$ there exists $\delta > 0$ such that $d(x, y) < \delta$ implies
$d(Tx, Ty) < \varepsilon$. -/
@[expose]
def IsContinuous (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, d x y < δ → d (T x) (T y) < ε

lemma isContinuous_def (d : X → X → ℝ) (T : X → X) :
    IsContinuous d T = (∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, d x y < δ → d (T x) (T y) < ε) := rfl

lemma isContinuous_iff {d : X → X → ℝ} {T : X → X} :
    IsContinuous d T ↔ ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, d x y < δ → d (T x) (T y) < ε :=
  Iff.rfl

/-- Symmetric-argument characterization of `PaperLib.RectangularMetric.IsContinuous` on a
rectangular metric space: for every $a \in X$ and $\varepsilon > 0$ there exists $\delta > 0$
such that
$d(x, a) < \delta$ implies $d(Tx, Ta) < \varepsilon$. -/
theorem IsRectangularMetric.isContinuous_iff_swap {d : X → X → ℝ} (hd : IsRectangularMetric d)
    {T : X → X} :
    IsContinuous d T ↔ ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X, d x a < δ → d (T x) (T a) < ε := by
  rw [isContinuous_iff]
  refine forall_congr' fun a ↦ forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [hd.symm a x, hd.symm (T a) (T x)]

/-- A self-mapping $T : X \to X$ on $(X, d)$ is *sequentially continuous* if $u_n \to a$ in
$(X, d)$ implies $T(u_n) \to T(a)$ in $(X, d)$. -/
@[expose]
def IsSeqContinuous (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ (u : ℕ → X) (a : X), ConvergesTo d u a → ConvergesTo d (fun n ↦ T (u n)) (T a)

lemma isSeqContinuous_def (d : X → X → ℝ) (T : X → X) :
    IsSeqContinuous d T =
      (∀ (u : ℕ → X) (a : X), ConvergesTo d u a → ConvergesTo d (fun n ↦ T (u n)) (T a)) := rfl

lemma isSeqContinuous_iff {d : X → X → ℝ} {T : X → X} :
    IsSeqContinuous d T ↔
      ∀ (u : ℕ → X) (a : X), ConvergesTo d u a → ConvergesTo d (fun n ↦ T (u n)) (T a) := Iff.rfl

/-- In any rectangular metric space, $\varepsilon$-$\delta$ continuity (`IsContinuous`) is
equivalent to sequential continuity (`IsSeqContinuous`). -/
theorem IsRectangularMetric.isContinuous_iff_isSeqContinuous {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T : X → X} :
    IsContinuous d T ↔ IsSeqContinuous d T := by
  constructor
  · intro hcont u a hu
    rw [hd.convergesTo_iff_eps]
    intro ε hε
    rcases hcont a ε hε with ⟨δ, hδ, hTδ⟩
    rcases (hd.convergesTo_iff_eps.mp hu) δ hδ with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [hd.symm (T (u n)) (T a)]
    exact hTδ (u n) (hd.symm a (u n) ▸ hN n hn)
  · intro hseq
    by_contra hnot
    rw [isContinuous_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨x, ε, hε, hbad⟩
    choose u hu_lt hu_ge using fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
    have hu_conv : ConvergesTo d u x := by
      rw [hd.convergesTo_iff_eps]
      intro η hη
      rcases exists_nat_gt (1 / η) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hd.symm (u n) x]
      refine (hu_lt n).trans ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hη).mp hN]
    rcases (hd.convergesTo_iff_eps.mp (hseq u x hu_conv)) ε hε with ⟨N, hN⟩
    have hlt := hN N le_rfl
    rw [hd.symm (T (u N)) (T x)] at hlt
    linarith [hu_ge N]

/-- The identity self-mapping is $\varepsilon$-$\delta$ continuous for any
$d : X \times X \to \mathbb{R}$. -/
@[simp] theorem isContinuous_id (d : X → X → ℝ) : IsContinuous d (id : X → X) :=
  fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ hy⟩

/-- Composition of $\varepsilon$-$\delta$ continuous self-mappings on $(X, d)$ is
$\varepsilon$-$\delta$ continuous. -/
theorem IsContinuous.comp {d : X → X → ℝ} {T S : X → X} (hT : IsContinuous d T)
    (hS : IsContinuous d S) : IsContinuous d (T ∘ S) := fun x ε hε ↦
  let ⟨η, hη, hTη⟩ := hT (S x) ε hε
  let ⟨δ, hδ, hSδ⟩ := hS x η hη
  ⟨δ, hδ, fun y hy ↦ hTη (S y) (hSδ y hy)⟩

/-- On a metric space, `PaperLib.RectangularMetric.IsContinuous dist T` agrees with topological
`Continuous T`. -/
theorem isContinuous_dist_iff [MetricSpace X] {T : X → X} :
    IsContinuous (dist : X → X → ℝ) T ↔ Continuous T := by
  rw [Metric.continuous_iff, isContinuous_iff]
  refine forall_congr' fun x ↦ forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [dist_comm x y, dist_comm (T x) (T y)]

/-- On a metric space, `PaperLib.RectangularMetric.IsSeqContinuous dist T` agrees with topological
`Continuous T`. -/
theorem isSeqContinuous_dist_iff [MetricSpace X] {T : X → X} :
    IsSeqContinuous (dist : X → X → ℝ) T ↔ Continuous T :=
  isRectangularMetric_dist.isContinuous_iff_isSeqContinuous.symm.trans isContinuous_dist_iff

/-- Every self-mapping on a finite rectangular metric space is $\varepsilon$-$\delta$ continuous. -/
theorem IsRectangularMetric.isContinuous_of_finite [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) (T : X → X) : IsContinuous d T := by
  rw [hd.isContinuous_iff_isSeqContinuous]
  exact fun _ _ hu ↦ hd.convergesTo_of_eventually_eq
    ((hd.eventually_eq_of_convergesTo_of_finite hu).mono fun _ hn ↦ congrArg T hn)

/-- A self-mapping $T : X \to X$ on $(X, d)$ is *sequentially convergent* if every sequence
$(u_n)_{n \in \mathbb{N}}$ whose image $(T(u_n))_{n \in \mathbb{N}}$ converges in $(X, d)$ itself
converges in $(X, d)$. -/
@[expose]
def IsSeqConvergent (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) → ∃ a : X, ConvergesTo d u a

lemma isSeqConvergent_def (d : X → X → ℝ) (T : X → X) :
    IsSeqConvergent d T = (∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) →
      ∃ a : X, ConvergesTo d u a) := rfl

lemma isSeqConvergent_iff {d : X → X → ℝ} {T : X → X} :
    IsSeqConvergent d T ↔
      ∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) → ∃ a : X, ConvergesTo d u a :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on $(X, d)$ is *subsequentially convergent* if every sequence
$(u_n)_{n \in \mathbb{N}}$ whose image $(T(u_n))_{n \in \mathbb{N}}$ converges in $(X, d)$ admits a
strictly monotone subsequence converging in $(X, d)$. -/
@[expose]
def IsSubseqConvergent (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) →
    ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ ConvergesTo d (fun k ↦ u (φ k)) a

lemma isSubseqConvergent_def (d : X → X → ℝ) (T : X → X) :
    IsSubseqConvergent d T = (∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) →
      ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ ConvergesTo d (fun k ↦ u (φ k)) a) := rfl

lemma isSubseqConvergent_iff {d : X → X → ℝ} {T : X → X} :
    IsSubseqConvergent d T ↔ ∀ u : ℕ → X, (∃ v : X, ConvergesTo d (fun n ↦ T (u n)) v) →
      ∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧ ConvergesTo d (fun k ↦ u (φ k)) a := Iff.rfl

/-- Every sequentially convergent self-mapping on $(X, d)$ is subsequentially convergent. -/
theorem IsSeqConvergent.isSubseqConvergent {d : X → X → ℝ} {T : X → X}
    (h : IsSeqConvergent d T) : IsSubseqConvergent d T := fun u hu ↦
  let ⟨a, ha⟩ := h u hu
  ⟨a, id, strictMono_id, ha⟩

/-- The identity self-mapping on $(X, d)$ is sequentially convergent. -/
@[simp] theorem isSeqConvergent_id (d : X → X → ℝ) : IsSeqConvergent d (id : X → X) := fun _ hu ↦ hu

/-- The identity self-mapping on $(X, d)$ is subsequentially convergent. -/
@[simp] theorem isSubseqConvergent_id (d : X → X → ℝ) : IsSubseqConvergent d (id : X → X) :=
  (isSeqConvergent_id d).isSubseqConvergent

/-- Sequential convergence of self-mappings on $(X, d)$ is closed under composition. -/
theorem IsSeqConvergent.comp {d : X → X → ℝ} {T S : X → X} (hT : IsSeqConvergent d T)
    (hS : IsSeqConvergent d S) : IsSeqConvergent d (T ∘ S) :=
  fun u hu ↦ hS u (hT (fun n ↦ S (u n)) hu)

/-- Subsequential convergence of self-mappings on $(X, d)$ is closed under composition. -/
theorem IsSubseqConvergent.comp {d : X → X → ℝ} {T S : X → X} (hT : IsSubseqConvergent d T)
    (hS : IsSubseqConvergent d S) : IsSubseqConvergent d (T ∘ S) := by
  intro u hu
  rcases hT (fun n ↦ S (u n)) hu with ⟨w, φ₁, hφ₁, hw⟩
  rcases hS (fun k ↦ u (φ₁ k)) ⟨w, hw⟩ with ⟨a, φ₂, hφ₂, ha⟩
  exact ⟨a, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ha⟩

/-- On a metric space, `PaperLib.RectangularMetric.IsSeqConvergent dist T` agrees with topological
`PaperLib.IsSeqConvergentMap T`. -/
theorem isSeqConvergent_dist_iff [MetricSpace X] {T : X → X} :
    IsSeqConvergent (dist : X → X → ℝ) T ↔ IsSeqConvergentMap T := by
  simp only [isSeqConvergent_iff, isSeqConvergentMap_iff, convergesTo_dist_iff]

/-- On a metric space, `PaperLib.RectangularMetric.IsSubseqConvergent dist T` agrees with
topological `PaperLib.IsSubseqConvergentMap T`. -/
theorem isSubseqConvergent_dist_iff [MetricSpace X] {T : X → X} :
    IsSubseqConvergent (dist : X → X → ℝ) T ↔ IsSubseqConvergentMap T := by
  simp only [isSubseqConvergent_iff, isSubseqConvergentMap_iff, convergesTo_dist_iff]

/-- Every injective self-mapping on a finite rectangular metric space is sequentially convergent. -/
theorem IsRectangularMetric.isSeqConvergent_of_finite_of_injective [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T : X → X} (hinj : Function.Injective T) :
    IsSeqConvergent d T := by
  intro u ⟨v, hv⟩
  have hev : ∀ᶠ n in atTop, T (u n) = v := hd.eventually_eq_of_convergesTo_of_finite hv
  rcases hev.exists with ⟨N, hN⟩
  exact ⟨u N, hd.convergesTo_of_eventually_eq (hev.mono fun _ hn ↦ hinj (hn.trans hN.symm))⟩

/-- Every self-mapping on a finite rectangular metric space is subsequentially convergent. -/
theorem IsRectangularMetric.isSubseqConvergent_of_finite [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) (T : X → X) : IsSubseqConvergent d T := by
  intro u _
  rcases exists_frequently_eq_of_finite u with ⟨a, ha⟩
  rcases extraction_of_frequently_atTop ha with ⟨φ, hφ_mono, hφ_eq⟩
  exact ⟨a, φ, hφ_mono, hd.convergesTo_of_eventually_eq (Eventually.of_forall hφ_eq)⟩

/-- A self-mapping $S : X \to X$ on $(X, d)$ is a *Kannan contraction* with parameter
$a \in [0, 1/2)$ if $d(Sx, Sy) \le a \bigl(d(x, Sx) + d(y, Sy)\bigr)$ for all $x, y \in X$. -/
@[expose]
def IsKannanContraction (d : X → X → ℝ) (a : ℝ) (S : X → X) : Prop :=
  0 ≤ a ∧ a < 1 / 2 ∧ ∀ x y : X, d (S x) (S y) ≤ a * (d x (S x) + d y (S y))

lemma isKannanContraction_def (d : X → X → ℝ) (a : ℝ) (S : X → X) :
    IsKannanContraction d a S =
      (0 ≤ a ∧ a < 1 / 2 ∧ ∀ x y : X, d (S x) (S y) ≤ a * (d x (S x) + d y (S y))) := rfl

lemma isKannanContraction_iff {d : X → X → ℝ} {a : ℝ} {S : X → X} :
    IsKannanContraction d a S ↔
      0 ≤ a ∧ a < 1 / 2 ∧ ∀ x y : X, d (S x) (S y) ≤ a * (d x (S x) + d y (S y)) := Iff.rfl

/-- The parameter $a$ of a Kannan contraction satisfies $0 \le a$. -/
lemma IsKannanContraction.nonneg {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) : 0 ≤ a := hS.1

/-- The parameter $a$ of a Kannan contraction satisfies $a < 1 / 2$. -/
lemma IsKannanContraction.lt_half {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) : a < 1 / 2 := hS.2.1

/-- Pointwise Kannan contraction estimate $d(Sx, Sy) \le a (d(x, Sx) + d(y, Sy))$. -/
lemma IsKannanContraction.map_le {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (x y : X) :
    d (S x) (S y) ≤ a * (d x (S x) + d y (S y)) := hS.2.2 x y

end Maps

end PaperLib.RectangularMetric
