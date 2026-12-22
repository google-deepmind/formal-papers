module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic

/-!
# $q$-Hyperconvex Spaces, Tight Extensions, and the Minimal-Pair Hull

This module develops the Kemajou--Künzi--Olela Otafudu (2012) and
Agyingi--Haihambo--Künzi (2014) theory of $q$-hyperconvex spaces, tight extensions, and the
minimal-pair $q$-hyperconvex hull $Q(X)$ of a nonempty $T_0$-quasi-metric space $(X, d)$.

## Main declarations

- `Metric.closedForwardBall`, `Metric.closedBackwardBall`: closed forward and backward balls
  $B_d^+[x, r] = \{y \mid d(x, y) \le r\}$ and $B_d^-[x, s] = \{y \mid d(y, x) \le s\}$.
- `Metric.IsQHyperconvex`, `Metric.IsQHyperconvex.iInter_nonempty`,
  `Metric.IsQHyperconvex.exists_one_point_extension`,
  `Metric.IsQHyperconvex.exists_nonexpansive_extension`, `Metric.IsQHyperconvex.isBicomplete`:
  $q$-hyperconvex spaces, universe-polymorphic family intersection, one-point and Zorn
  nonexpansive extensions along quasi-metric isometric embeddings, and bicompleteness.
- `Metric.IsTightExtension`, `Metric.IsTightExtension.isQuasiMetricEmbedding_of_nonexpansive`:
  tight extensions of quasi-metric spaces and propagation of quasi-metric isometric embeddings
  from the embedded copy.
- `Metric.IsAmplePair`, `Metric.extremalFirst`, `Metric.extremalSecond`,
  `Metric.IsMinimalAmplePair`, `Metric.isMinimalAmplePair_iff_extremal`,
  `Metric.IsAmplePair.exists_le_isMinimalAmplePair`: ample function pairs, extremality
  characterization of minimality, directional $1$-Lipschitz bounds, and Zorn existence of minimal
  ample minorants.
- `Metric.QuasiHyperconvexHull`, `Metric.hullDist`, `Metric.hullSymmIsometryEquiv`,
  `Metric.hullEmbedding`: the minimal-pair hull $Q(X)$ with $T_0$-quasi-metric `Metric.hullDist`,
  associated symmetrized `MetricSpace` structure, and canonical Kuratowski--Isbell embedding.
- `Metric.isQHyperconvex_hullDist`, `Metric.isTightExtension_hullEmbedding`,
  `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension`: $q$-hyperconvexity and tightness of
  $(Q(X), D, e)$ together with universal characterization and distance-profile uniqueness among
  $q$-hyperconvex tight extensions.

## References

* Collins Amburo Agyingi, *Nonexpansive Bijections in $T_0$-Quasi-Metric Spaces and Their
  $q$-Hyperconvex Hulls*, arXiv:2610.10077 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Set

open Metric

namespace PaperLib.Metric

/-! ### Closed Forward and Backward Balls -/

section ClosedBalls

variable {X : Type*}

/-- The *closed forward ball* $B_d^+[x, r] = \{y \in X \mid d(x, y) \le r\}$ centered at $x$ of
radius $r$. -/
@[expose]
def closedForwardBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  QuasiUniformity.forwardClosedBall d x r

lemma closedForwardBall_def (d : X → X → ℝ) (x : X) (r : ℝ) :
    closedForwardBall d x r = {y : X | d x y ≤ r} :=
  QuasiUniformity.forwardClosedBall_def d x r

/-- Alignment of `Metric.closedForwardBall` with `QuasiUniformity.forwardClosedBall`. -/
theorem closedForwardBall_eq_forwardClosedBall (d : X → X → ℝ) (x : X) (r : ℝ) :
    closedForwardBall d x r = QuasiUniformity.forwardClosedBall d x r := rfl

@[simp, grind =]
lemma mem_closedForwardBall {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ closedForwardBall d x r ↔ d x y ≤ r := Iff.rfl

/-- On any pseudometric space $X$, `Metric.closedForwardBall` for `dist` coincides with
`Metric.closedBall`. -/
@[simp, grind =]
theorem closedForwardBall_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    closedForwardBall (dist : X → X → ℝ) x r = Metric.closedBall x r :=
  QuasiUniformity.forwardClosedBall_dist x r

/-- Radius monotonicity for `Metric.closedForwardBall`. -/
theorem closedForwardBall_mono {d : X → X → ℝ} (x : X) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedForwardBall d x r₁ ⊆ closedForwardBall d x r₂ :=
  fun _ hy ↦ (mem_closedForwardBall.mp hy).trans h

/-- The *closed backward ball* $B_d^-[x, s] = \{y \in X \mid d(y, x) \le s\}$ centered at $x$ of
radius $s$. -/
@[expose]
def closedBackwardBall (d : X → X → ℝ) (x : X) (s : ℝ) : Set X :=
  QuasiUniformity.forwardClosedBall (QuasiUniformity.dualPremetric d) x s

lemma closedBackwardBall_def (d : X → X → ℝ) (x : X) (s : ℝ) :
    closedBackwardBall d x s = {y : X | d y x ≤ s} := rfl

/-- Characterization of `Metric.closedBackwardBall` as the forward closed ball of the dual
premetric `QuasiUniformity.dualPremetric d`. -/
theorem closedBackwardBall_eq_closedForwardBall_dualPremetric (d : X → X → ℝ) (x : X) (s : ℝ) :
    closedBackwardBall d x s = closedForwardBall (QuasiUniformity.dualPremetric d) x s := rfl

@[simp, grind =]
lemma mem_closedBackwardBall {d : X → X → ℝ} {x y : X} {s : ℝ} :
    y ∈ closedBackwardBall d x s ↔ d y x ≤ s := Iff.rfl

/-- On any pseudometric space $X$, `Metric.closedBackwardBall` for `dist` coincides with
`Metric.closedBall`. -/
@[simp, grind =]
theorem closedBackwardBall_dist [PseudoMetricSpace X] (x : X) (s : ℝ) :
    closedBackwardBall (dist : X → X → ℝ) x s = Metric.closedBall x s := by
  ext y; simp [Metric.mem_closedBall]

/-- Radius monotonicity for `Metric.closedBackwardBall`. -/
theorem closedBackwardBall_mono {d : X → X → ℝ} (x : X) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    closedBackwardBall d x s₁ ⊆ closedBackwardBall d x s₂ :=
  fun _ hy ↦ (mem_closedBackwardBall.mp hy).trans h

end ClosedBalls

/-! ### $q$-Hyperconvex Spaces and Tight Extensions -/

section QHyperconvexAndTight

universe u v

/-- A space $(M, d)$ is *$q$-hyperconvex* if every compatible family $(x_i, r_i, s_i)_{i \in I}$
with $r_i, s_i \ge 0$ and $d(x_i, x_j) \le r_i + s_j$ admits a point $w \in M$ in the
intersection $\bigcap_{i \in I} (B_d^+[x_i, r_i] \cap B_d^-[x_i, s_i])$. Applying this to the
empty index type forces $M$ to be nonempty. -/
@[expose]
def IsQHyperconvex {M : Type u} (d : M → M → ℝ) : Prop :=
  ∀ ⦃I : Type u⦄ (x : I → M) (r s : I → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ s i) →
    (∀ i j, d (x i) (x j) ≤ r i + s j) →
    (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty

lemma isQHyperconvex_def {M : Type u} (d : M → M → ℝ) :
    IsQHyperconvex d =
      (∀ ⦃I : Type u⦄ (x : I → M) (r s : I → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ s i) →
        (∀ i j, d (x i) (x j) ≤ r i + s j) →
        (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty) :=
  rfl

@[grind =]
lemma isQHyperconvex_iff {M : Type u} {d : M → M → ℝ} :
    IsQHyperconvex d ↔
      ∀ ⦃I : Type u⦄ (x : I → M) (r s : I → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ s i) →
        (∀ i j, d (x i) (x j) ≤ r i + s j) →
        (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty :=
  Iff.rfl

/-- Every $q$-hyperconvex space is nonempty, obtained by evaluating the double-ball intersection on
the empty index type `PEmpty`. -/
theorem IsQHyperconvex.nonempty {M : Type u} {d : M → M → ℝ} (hhyp : IsQHyperconvex d) :
    Nonempty M := by
  obtain ⟨w, -⟩ := hhyp (I := PEmpty.{u + 1}) PEmpty.elim PEmpty.elim PEmpty.elim
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
  exact ⟨w⟩

/-- Universe-polymorphic double-ball intersection property of a $q$-hyperconvex space for an
arbitrary index sort `I : Sort v`. -/
theorem IsQHyperconvex.iInter_nonempty {M : Type u} {I : Sort v} {d : M → M → ℝ}
    (hhyp : IsQHyperconvex d) (x : I → M) (r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hcompat : ∀ i j, d (x i) (x j) ≤ r i + s j) :
    (⋂ i, closedForwardBall d (x i) (r i) ∩ closedBackwardBall d (x i) (s i)).Nonempty := by
  by_cases hI : Nonempty I
  · let S : Set M := Set.range x
    let R : S → ℝ := fun p ↦ ⨅ i : {i : I // x i = p.val}, r i.val
    let T : S → ℝ := fun p ↦ ⨅ i : {i : I // x i = p.val}, s i.val
    have hne : ∀ p : S, Nonempty {i : I // x i = p.val} := fun p ↦ let ⟨i, hi⟩ :=
        p.property; ⟨⟨i, hi⟩⟩
    have hBddR : ∀ p : S, BddBelow (Set.range fun i : {i : I // x i = p.val} ↦ r i.val) := fun _ ↦
      ⟨0, Set.forall_mem_range.mpr fun i ↦ hr i.val⟩
    have hBddT : ∀ p : S, BddBelow (Set.range fun i : {i : I // x i = p.val} ↦ s i.val) := fun _ ↦
      ⟨0, Set.forall_mem_range.mpr fun i ↦ hs i.val⟩
    have hR : ∀ p : S, 0 ≤ R p := fun p ↦ @le_ciInf _ _ _ (hne p) _ _ fun i ↦ hr i.val
    have hT : ∀ p : S, 0 ≤ T p := fun p ↦ @le_ciInf _ _ _ (hne p) _ _ fun i ↦ hs i.val
    have hcompatS : ∀ p q : S, d p.val q.val ≤ R p + T q := fun p q ↦ by
      have hstep : d p.val q.val - T q ≤ R p := by
        refine @le_ciInf _ _ _ (hne p) _ _ fun i ↦ ?_
        have hstep' : d p.val q.val - r i.val ≤ T q := by
          refine @le_ciInf _ _ _ (hne q) _ _ fun j ↦ ?_
          have hle := hcompat i.val j.val; rw [i.property, j.property] at hle; linarith
        linarith
      linarith
    obtain ⟨w, hw⟩ := hhyp (fun p : S ↦ p.val) R T hR hT hcompatS
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hwp := Set.mem_iInter.mp hw ⟨x i, ⟨i, rfl⟩⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwp ⊢
    exact ⟨hwp.1.trans (ciInf_le (hBddR ⟨x i, ⟨i, rfl⟩⟩) ⟨i, rfl⟩),
      hwp.2.trans (ciInf_le (hBddT ⟨x i, ⟨i, rfl⟩⟩) ⟨i, rfl⟩)⟩
  · obtain ⟨w⟩ := hhyp.nonempty
    exact ⟨w, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

private lemma isQHyperconvex_of_quasiMetricEquiv {M : Type u} {N : Type v}
    {dM : M → M → ℝ} {dN : N → N → ℝ} (e : QuasiMetricEquiv dM dN)
    (hM : IsQHyperconvex dM) : IsQHyperconvex dN := by
  intro I y r s hr hs hcompat
  have hcompat' : ∀ i j, dM (e.symm (y i)) (e.symm (y j)) ≤ r i + s j := fun i j ↦ by
    rw [← e.map_dist (e.symm (y i)) (e.symm (y j)), e.apply_symm_apply, e.apply_symm_apply]
    exact hcompat i j
  obtain ⟨w, hw⟩ := hM.iInter_nonempty (fun i ↦ e.symm (y i)) r s hr hs hcompat'
  refine ⟨e w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwi ⊢
  exact ⟨by rw [← e.apply_symm_apply (y i), e.map_dist]; exact hwi.1,
    by rw [← e.apply_symm_apply (y i), e.map_dist]; exact hwi.2⟩

/-- $q$-hyperconvexity is invariant under `Metric.QuasiMetricEquiv`. -/
theorem QuasiMetricEquiv.isQHyperconvex_iff {M : Type u} {N : Type v}
    {dM : M → M → ℝ} {dN : N → N → ℝ} (e : QuasiMetricEquiv dM dN) :
    IsQHyperconvex dM ↔ IsQHyperconvex dN :=
  ⟨isQHyperconvex_of_quasiMetricEquiv e, isQHyperconvex_of_quasiMetricEquiv e.symm⟩

private lemma isQHyperconvex_dualPremetric_of {M : Type u} {d : M → M → ℝ}
    (hd : IsQHyperconvex d) : IsQHyperconvex (QuasiUniformity.dualPremetric d) := by
  intro I x r s hr hs hcompat
  obtain ⟨w, hw⟩ := hd x s r hs hr fun i j ↦ by rw [add_comm]; exact hcompat j i
  refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := Set.mem_iInter.mp hw i
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwi ⊢
  exact ⟨hwi.2, hwi.1⟩

/-- A space $(M, d)$ is $q$-hyperconvex if and only if its dual $(M, d^*)$ is $q$-hyperconvex. -/
theorem isQHyperconvex_dualPremetric_iff {M : Type u} {d : M → M → ℝ} :
    IsQHyperconvex (QuasiUniformity.dualPremetric d) ↔ IsQHyperconvex d :=
  ⟨fun h ↦ QuasiUniformity.dualPremetric_dualPremetric d ▸ isQHyperconvex_dualPremetric_of h,
    isQHyperconvex_dualPremetric_of⟩

/-- **One-point nonexpansive extension** into a $q$-hyperconvex space: any nonexpansive map from
a subset $A \subseteq Z$ into a $q$-hyperconvex space $(M, d_M)$ extends to any point $z \in Z$
satisfying the forward and backward distance bounds from $A$. -/
theorem IsQHyperconvex.exists_one_point_extension {Z : Type*} {M : Type u}
    {dZ : Z → Z → ℝ} {dM : M → M → ℝ} (hhyp : IsQHyperconvex dM)
    (hdZ : QuasiUniformity.IsQuasiPseudometric dZ) (A : Set Z) (z : Z) (g : A → M)
    (hg : IsQuasiNonexpansive (restrictQuasiMetric dZ A) dM g) :
    ∃ w : M, ∀ a : A, dM (g a) w ≤ dZ a.val z ∧ dM w (g a) ≤ dZ z a.val := by
  have hcompat : ∀ a b : A, dM (g a) (g b) ≤ dZ a.val z + dZ z b.val := fun a b ↦
    (hg a b).trans (by simpa [restrictQuasiMetric_apply] using hdZ.triangle a.val z b.val)
  obtain ⟨w, hw⟩ := hhyp.iInter_nonempty g (fun a : A ↦ dZ a.val z) (fun a : A ↦ dZ z a.val)
    (fun a ↦ hdZ.isPremetric.nonneg a.val z) (fun a ↦ hdZ.isPremetric.nonneg z a.val) hcompat
  exact ⟨w, fun a ↦ by
    simpa [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] using
      Set.mem_iInter.mp hw a⟩

/-- **Zorn nonexpansive extension property** of $q$-hyperconvex $T_0$-quasi-metric spaces: every
quasi-nonexpansive map $f : (A, d_A) \to (M, d_M)$ into a $q$-hyperconvex $T_0$-quasi-metric
space extends along any quasi-metric isometric embedding $\iota : (A, d_A) \to (B, d_B)$ to a
quasi-nonexpansive map $F : (B, d_B) \to (M, d_M)$ satisfying $F \circ \iota = f$. -/
theorem IsQHyperconvex.exists_nonexpansive_extension {A : Type*} {B : Type*} {M : Type u}
    {dA : A → A → ℝ} {dB : B → B → ℝ} {dM : M → M → ℝ} [IsT0QuasiMetric dM]
    (hhyp : IsQHyperconvex dM) (hdB : QuasiUniformity.IsQuasiPseudometric dB)
    {ι : A → B} (hι : IsQuasiMetricEmbedding dA dB ι) {f : A → M}
    (hf : IsQuasiNonexpansive dA dM f) :
    ∃ F : B → M, IsQuasiNonexpansive dB dM F ∧ ∀ a : A, F (ι a) = f a := by
  classical
  let Pset : Set (Set (B × M)) :=
    {P | (∀ b m₁ m₂, (b, m₁) ∈ P → (b, m₂) ∈ P → m₁ = m₂) ∧
      (∀ b₁ m₁ b₂ m₂, (b₁, m₁) ∈ P → (b₂, m₂) ∈ P → dM m₁ m₂ ≤ dB b₁ b₂) ∧
      (∀ a : A, (ι a, f a) ∈ P)}
  let P₀ : Set (B × M) := Set.range fun a : A ↦ (ι a, f a)
  have hP₀ : P₀ ∈ Pset := by
    refine ⟨?_, ?_, fun a ↦ ⟨a, rfl⟩⟩
    · rintro b m₁ m₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
      have hb : ι a₁ = ι a₂ := (Prod.ext_iff.mp h₁).1.trans (Prod.ext_iff.mp h₂).1.symm
      have hm₁ : f a₁ = m₁ := (Prod.ext_iff.mp h₁).2
      have hm₂ : f a₂ = m₂ := (Prod.ext_iff.mp h₂).2
      have hd₁ : dA a₁ a₂ = 0 := by rw [← hι a₁ a₂, hb, hdB.isPremetric.self (ι a₂)]
      have hd₂ : dA a₂ a₁ = 0 := by rw [← hι a₂ a₁, hb, hdB.isPremetric.self (ι a₂)]
      rw [← hm₁, ← hm₂]
      exact IsT0QuasiMetric.eq_of_eq_zero
        (le_antisymm ((hf a₁ a₂).trans_eq hd₁) (IsT0QuasiMetric.nonneg dM _ _))
        (le_antisymm ((hf a₂ a₁).trans_eq hd₂) (IsT0QuasiMetric.nonneg dM _ _))
    · rintro b₁ m₁ b₂ m₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂
      exact (hf a₁ a₂).trans_eq (hι a₁ a₂).symm
  have hchain : ∀ c ⊆ Pset, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Pset, ∀ P ∈ c, P ⊆ ub := by
    intro c hcP hc ⟨P₁, hP₁⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, fun a ↦ Set.mem_sUnion_of_mem ((hcP hP₁).2.2 a) hP₁⟩,
      fun P hP ↦ Set.subset_sUnion_of_mem hP⟩
    · rintro b m₁ m₂ ⟨Q₁, hQ₁, hm₁⟩ ⟨Q₂, hQ₂, hm₂⟩
      rcases hc.total hQ₁ hQ₂ with h₁₂ | h₂₁
      · exact (hcP hQ₂).1 b m₁ m₂ (h₁₂ hm₁) hm₂
      · exact (hcP hQ₁).1 b m₁ m₂ hm₁ (h₂₁ hm₂)
    · rintro b₁ m₁ b₂ m₂ ⟨Q₁, hQ₁, hm₁⟩ ⟨Q₂, hQ₂, hm₂⟩
      rcases hc.total hQ₁ hQ₂ with h₁₂ | h₂₁
      · exact (hcP hQ₂).2.1 b₁ m₁ b₂ m₂ (h₁₂ hm₁) hm₂
      · exact (hcP hQ₁).2.1 b₁ m₁ b₂ m₂ hm₁ (h₂₁ hm₂)
  obtain ⟨Mmax, -, hmax⟩ := zorn_subset_nonempty Pset hchain P₀ hP₀
  have hMmax : Mmax ∈ Pset := hmax.prop
  have hdom : ∀ b : B, ∃ m : M, (b, m) ∈ Mmax := by
    intro b; by_contra hb
    have hcompat : ∀ p q : Mmax, dM p.val.2 q.val.2 ≤ dB p.val.1 b + dB b q.val.1 := fun p q ↦
      (hMmax.2.1 p.val.1 p.val.2 q.val.1 q.val.2 p.property q.property).trans
          (hdB.triangle p.val.1 b q.val.1)
    obtain ⟨w, hw⟩ := hhyp.iInter_nonempty (fun p : Mmax ↦ p.val.2) (fun p : Mmax ↦ dB p.val.1 b)
      (fun p : Mmax ↦ dB b p.val.1) (fun p ↦ hdB.isPremetric.nonneg p.val.1 b)
      (fun p ↦ hdB.isPremetric.nonneg b p.val.1) hcompat
    let M' : Set (B × M) := insert (b, w) Mmax
    have hM' : M' ∈ Pset := by
      refine ⟨?_, ?_, fun a ↦ Set.mem_insert_of_mem _ (hMmax.2.2 a)⟩
      · rintro b' m₁ m₂ hm₁ hm₂
        rcases Set.mem_insert_iff.mp hm₁ with h₁ | h₁ <;>
          rcases Set.mem_insert_iff.mp hm₂ with h₂ | h₂
        · exact (Prod.ext_iff.mp h₁).2.trans (Prod.ext_iff.mp h₂).2.symm
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁; exact False.elim (hb ⟨m₂, h₂⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂; exact False.elim (hb ⟨m₁, h₁⟩)
        · exact hMmax.1 b' m₁ m₂ h₁ h₂
      · rintro b₁ m₁ b₂ m₂ hm₁ hm₂
        rcases Set.mem_insert_iff.mp hm₁ with h₁ | h₁ <;>
          rcases Set.mem_insert_iff.mp hm₂ with h₂ | h₂
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂
          rw [IsT0QuasiMetric.self dM, hdB.isPremetric.self]
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₁
          exact mem_closedBackwardBall.mp (Set.mem_iInter.mp hw ⟨(b₂, m₂), h₂⟩).2
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂
          exact mem_closedForwardBall.mp (Set.mem_iInter.mp hw ⟨(b₁, m₁), h₁⟩).1
        · exact hMmax.2.1 b₁ m₁ b₂ m₂ h₁ h₂
    exact hb ⟨w, hmax.eq_of_ge hM' (Set.subset_insert (b, w) Mmax) ▸ Set.mem_insert (b, w) Mmax⟩
  let F : B → M := fun b ↦ Classical.choose (hdom b)
  have hFmem : ∀ b : B, (b, F b) ∈ Mmax := fun b ↦ Classical.choose_spec (hdom b)
  exact ⟨F, fun b₁ b₂ ↦ hMmax.2.1 b₁ (F b₁) b₂ (F b₂) (hFmem b₁) (hFmem b₂),
    fun a ↦ hMmax.1 (ι a) (F (ι a)) (f a) (hFmem (ι a)) (hMmax.2.2 a)⟩

/-- Every $q$-hyperconvex $T_0$-quasi-metric space is bicomplete. -/
theorem IsQHyperconvex.isBicomplete {M : Type u} {d : M → M → ℝ} [IsT0QuasiMetric d]
    (hhyp : IsQHyperconvex d) : IsBicomplete d := by
  rw [isBicomplete_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let r : ℕ → ℝ := fun n ↦ ⨆ k : ℕ, dist (u n) (u (n + k))
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ ↦ dist (u n) (u (n + k))) := fun n ↦ by
    let B₀ : ℝ := (Finset.range (N₁ + 1)).fold max 0 fun j ↦ dist (u n) (u j)
    refine ⟨max (dist (u n) (u N₁) + 1) B₀, fun y ⟨k, hk⟩ ↦ hk ▸ ?_⟩
    by_cases hkn : n + k ≤ N₁
    · exact le_trans ((Finset.le_fold_max _).mpr
        (Or.inr ⟨n + k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), le_rfl⟩)) (le_max_right _ _)
    · have htri := dist_triangle (u n) (u N₁) (u (n + k))
      have hlt := hN₁ N₁ le_rfl (n + k) (le_of_not_ge hkn)
      exact le_trans (by linarith) (le_max_left _ _)
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦ le_trans (by simp) (le_ciSup (hbdd n) 0)
  have hcompat : ∀ m n : ℕ, d (ofSymm d (u m)) (ofSymm d (u n)) ≤ r m + r n := fun m n ↦ by
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1 : d (ofSymm d (u m)) (ofSymm d (u (m + k))) ≤ dist (u m) (u (m + k)) := by
        rw [dist_symmetrized_def]; exact le_symmetrizeDist_left d _ _
      exact h1.trans ((le_ciSup (hbdd m) k).trans (le_add_of_nonneg_right (hr_nonneg (m + k))))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h1 : d (ofSymm d (u (n + k))) (ofSymm d (u n)) ≤ dist (u n) (u (n + k)) := by
        rw [dist_symmetrized_def]; exact le_symmetrizeDist_right d _ _
      exact h1.trans ((le_ciSup (hbdd n) k).trans (le_add_of_nonneg_left (hr_nonneg (n + k))))
  obtain ⟨w, hw⟩ := hhyp.iInter_nonempty (fun n ↦ ofSymm d (u n)) r r hr_nonneg hr_nonneg hcompat
  refine ⟨toSymm d w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrn : r n ≤ ε / 2 := ciSup_le fun k ↦ (hN n hn (n + k) (hn.trans (Nat.le_add_right n k))).le
  have hwn := Set.mem_iInter.mp hw n
  rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwn
  have hdist : dist (u n) (toSymm d w) ≤ r n := by
    rw [dist_symmetrized_def, ofSymm_toSymm, symmetrizeDist_apply]; exact max_le hwn.1 hwn.2
  linarith

/-- An extension $(Y, d_Y, \iota)$ of $(X, d_X)$ is a *tight extension* if $\iota$ is a
quasi-metric isometric embedding and every quasi-pseudometric $\delta \le d_Y$ on $Y$ agreeing with
$d_Y$ on $\iota(X) \times \iota(X)$ coincides with $d_Y$. -/
@[expose]
def IsTightExtension {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (ι : X → Y) : Prop :=
  IsQuasiMetricEmbedding dX dY ι ∧
    ∀ δ : Y → Y → ℝ, QuasiUniformity.IsQuasiPseudometric δ →
      (∀ p q, δ p q ≤ dY p q) → (∀ x y, δ (ι x) (ι y) = dY (ι x) (ι y)) → δ = dY

lemma isTightExtension_def {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (ι : X → Y) :
    IsTightExtension dX dY ι =
      (IsQuasiMetricEmbedding dX dY ι ∧
        ∀ δ : Y → Y → ℝ, QuasiUniformity.IsQuasiPseudometric δ →
          (∀ p q, δ p q ≤ dY p q) → (∀ x y, δ (ι x) (ι y) = dY (ι x) (ι y)) → δ = dY) := rfl

@[grind =]
lemma isTightExtension_iff {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {ι : X → Y} :
    IsTightExtension dX dY ι ↔
      IsQuasiMetricEmbedding dX dY ι ∧
        ∀ δ : Y → Y → ℝ, QuasiUniformity.IsQuasiPseudometric δ →
          (∀ p q, δ p q ≤ dY p q) → (∀ x y, δ (ι x) (ι y) = dY (ι x) (ι y)) → δ = dY := Iff.rfl

lemma IsTightExtension.isQuasiMetricEmbedding {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {ι : X → Y} (h : IsTightExtension dX dY ι) : IsQuasiMetricEmbedding dX dY ι := h.1

lemma IsTightExtension.eq_of_isQuasiPseudometric_le {X Y : Type*} {dX : X → X → ℝ}
    {dY : Y → Y → ℝ} {ι : X → Y} (h : IsTightExtension dX dY ι) {δ : Y → Y → ℝ}
    (hδ : QuasiUniformity.IsQuasiPseudometric δ) (hle : ∀ p q, δ p q ≤ dY p q)
    (heq : ∀ x y, δ (ι x) (ι y) = dY (ι x) (ι y)) : δ = dY := h.2 δ hδ hle heq

/-- **Tightness propagation of quasi-metric isometric embeddings**: if $(Y, d_Y, \iota)$ is a
tight extension of $(X, d_X)$ and $\Psi : (Y, d_Y) \to (W, d_W)$ is quasi-nonexpansive into a
quasi-pseudometric space $(W, d_W)$ such that $\Psi \circ \iota$ is a quasi-metric isometric
embedding, then $\Psi$ is a quasi-metric isometric embedding on all of $Y$. -/
theorem IsTightExtension.isQuasiMetricEmbedding_of_nonexpansive {X Y W : Type*}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dW : W → W → ℝ} {ι : X → Y}
    (htight : IsTightExtension dX dY ι) (hdW : QuasiUniformity.IsQuasiPseudometric dW)
    {Ψ : Y → W} (hΨ : IsQuasiNonexpansive dY dW Ψ)
    (hcomp : IsQuasiMetricEmbedding dX dW (Ψ ∘ ι)) : IsQuasiMetricEmbedding dY dW Ψ := by
  let δ : Y → Y → ℝ := fun p q ↦ dW (Ψ p) (Ψ q)
  have hδ : QuasiUniformity.IsQuasiPseudometric δ :=
    ⟨⟨fun p q ↦ hdW.isPremetric.nonneg (Ψ p) (Ψ q), fun p ↦ hdW.isPremetric.self (Ψ p)⟩,
      fun p q r ↦ hdW.triangle (Ψ p) (Ψ q) (Ψ r)⟩
  have hδ_eq : δ = dY := htight.eq_of_isQuasiPseudometric_le hδ hΨ fun x y ↦
    (hcomp x y).trans (htight.isQuasiMetricEmbedding x y).symm
  exact fun p q ↦ congrFun (congrFun hδ_eq p) q

end QHyperconvexAndTight

/-! ### Ample Pairs, Minimal Ample Pairs, and `QuasiHyperconvexHull` -/

section AmplePairsAndHull

universe u

section AmplePairs

variable {X : Type*}

/-- A pair $f = (f_1, f_2)$ of real-valued functions on $X$ is an *ample pair* for $d$ if
$f_1, f_2 \ge 0$ pointwise and $d(x, y) \le f_2(x) + f_1(y)$ for all $x, y \in X$. -/
@[expose]
def IsAmplePair (d : X → X → ℝ) (f : (X → ℝ) × (X → ℝ)) : Prop :=
  (∀ x, 0 ≤ f.1 x) ∧ (∀ x, 0 ≤ f.2 x) ∧ ∀ x y, d x y ≤ f.2 x + f.1 y

lemma isAmplePair_def (d : X → X → ℝ) (f : (X → ℝ) × (X → ℝ)) :
    IsAmplePair d f =
      ((∀ x, 0 ≤ f.1 x) ∧ (∀ x, 0 ≤ f.2 x) ∧ ∀ x y, d x y ≤ f.2 x + f.1 y) := rfl

@[grind =]
lemma isAmplePair_iff {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} :
    IsAmplePair d f ↔ (∀ x, 0 ≤ f.1 x) ∧ (∀ x, 0 ≤ f.2 x) ∧ ∀ x y, d x y ≤ f.2 x + f.1 y :=
  Iff.rfl

lemma IsAmplePair.fst_nonneg {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} (hf : IsAmplePair d f)
    (x : X) : 0 ≤ f.1 x := hf.1 x

lemma IsAmplePair.snd_nonneg {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} (hf : IsAmplePair d f)
    (x : X) : 0 ≤ f.2 x := hf.2.1 x

lemma IsAmplePair.le_add {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} (hf : IsAmplePair d f)
    (x y : X) : d x y ≤ f.2 x + f.1 y := hf.2.2 x y

/-- The first extremal transform $\widetilde{f}_1(x) = \sup_{y \in X} \max(d(y, x) - f_2(y), 0)$.
Callers should guard boundedness via `Metric.bddAbove_range_extremalFirst`. -/
@[expose]
noncomputable def extremalFirst (d : X → X → ℝ) (f₂ : X → ℝ) (x : X) : ℝ :=
  ⨆ y : X, max (d y x - f₂ y) 0

lemma extremalFirst_def (d : X → X → ℝ) (f₂ : X → ℝ) (x : X) :
    extremalFirst d f₂ x = ⨆ y : X, max (d y x - f₂ y) 0 := rfl

/-- The second extremal transform $\widetilde{f}_2(x) = \sup_{y \in X} \max(d(x, y) - f_1(y), 0)$.
Callers should guard boundedness via `Metric.bddAbove_range_extremalSecond`. -/
@[expose]
noncomputable def extremalSecond (d : X → X → ℝ) (f₁ : X → ℝ) (x : X) : ℝ :=
  ⨆ y : X, max (d x y - f₁ y) 0

lemma extremalSecond_def (d : X → X → ℝ) (f₁ : X → ℝ) (x : X) :
    extremalSecond d f₁ x = ⨆ y : X, max (d x y - f₁ y) 0 := rfl

/-- Boundedness above of the family defining `Metric.extremalFirst` for an ample pair $f$, bounded
by $f_1(x)$. -/
theorem bddAbove_range_extremalFirst {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) (x : X) :
    BddAbove (Set.range fun y : X ↦ max (d y x - f.2 y) 0) :=
  ⟨f.1 x, Set.forall_mem_range.mpr fun y ↦
    max_le (sub_le_iff_le_add'.mpr (hf.le_add y x)) (hf.fst_nonneg x)⟩

/-- Boundedness above of the family defining `Metric.extremalSecond` for an ample pair $f$, bounded
by $f_2(x)$. -/
theorem bddAbove_range_extremalSecond {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) (x : X) :
    BddAbove (Set.range fun y : X ↦ max (d x y - f.1 y) 0) :=
  ⟨f.2 x, Set.forall_mem_range.mpr fun y ↦
    max_le (sub_le_iff_le_add.mpr (hf.le_add x y)) (hf.snd_nonneg x)⟩

private lemma extremalFirst_le {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) (x : X) : extremalFirst d f.2 x ≤ f.1 x :=
  have : Nonempty X := ⟨x⟩
  ciSup_le fun y ↦ max_le (sub_le_iff_le_add'.mpr (hf.le_add y x)) (hf.fst_nonneg x)

private lemma extremalSecond_le {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) (x : X) : extremalSecond d f.1 x ≤ f.2 x :=
  have : Nonempty X := ⟨x⟩
  ciSup_le fun y ↦ max_le (sub_le_iff_le_add.mpr (hf.le_add x y)) (hf.snd_nonneg x)

private lemma isAmplePair_extremalFirst {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) : IsAmplePair d (extremalFirst d f.2, f.2) :=
  ⟨fun x ↦ le_trans (le_max_right (d x x - f.2 x) 0)
      (le_ciSup (bddAbove_range_extremalFirst hf x) x),
    hf.snd_nonneg,
    fun x y ↦ by
      have hle : d x y - f.2 x ≤ extremalFirst d f.2 y :=
        (le_max_left _ _).trans (le_ciSup (bddAbove_range_extremalFirst hf y) x)
      change d x y ≤ f.2 x + extremalFirst d f.2 y
      linarith⟩

private lemma isAmplePair_extremalSecond {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) : IsAmplePair d (f.1, extremalSecond d f.1) :=
  ⟨hf.fst_nonneg,
    fun x ↦ le_trans (le_max_right (d x x - f.1 x) 0)
      (le_ciSup (bddAbove_range_extremalSecond hf x) x),
    fun x y ↦ by
      have hle : d x y - f.1 y ≤ extremalSecond d f.1 x :=
        (le_max_left _ _).trans (le_ciSup (bddAbove_range_extremalSecond hf x) y)
      change d x y ≤ extremalSecond d f.1 x + f.1 y
      linarith⟩

/-- A pair $f = (f_1, f_2)$ is a *minimal ample pair* for $d$ if it is minimal with respect to the
coordinatewise pointwise order among ample pairs for $d$. -/
@[expose]
def IsMinimalAmplePair (d : X → X → ℝ) (f : (X → ℝ) × (X → ℝ)) : Prop :=
  Minimal (IsAmplePair d) f

lemma isMinimalAmplePair_def (d : X → X → ℝ) (f : (X → ℝ) × (X → ℝ)) :
    IsMinimalAmplePair d f = Minimal (IsAmplePair d) f := rfl

@[grind =]
lemma isMinimalAmplePair_iff {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} :
    IsMinimalAmplePair d f ↔ IsAmplePair d f ∧ ∀ ⦃g⦄, IsAmplePair d g → g ≤ f → f ≤ g :=
  Iff.rfl

lemma IsMinimalAmplePair.isAmplePair {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) : IsAmplePair d f := hf.prop

lemma IsMinimalAmplePair.eq_of_le {d : X → X → ℝ} {f g : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) (hg : IsAmplePair d g) (hle : g ≤ f) : g = f :=
  Minimal.eq_of_le hf hg hle

/-- First extremality identity $f_1(x) = \sup_{y \in X} \max(d(y, x) - f_2(y), 0)$ for a minimal
ample pair. -/
theorem IsMinimalAmplePair.fst_eq_extremalFirst {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) (x : X) : f.1 x = extremalFirst d f.2 x :=
  (congrFun (congrArg Prod.fst (hf.eq_of_le (isAmplePair_extremalFirst hf.isAmplePair)
    ⟨extremalFirst_le hf.isAmplePair, fun _ ↦ le_rfl⟩)) x).symm

/-- Second extremality identity $f_2(x) = \sup_{y \in X} \max(d(x, y) - f_1(y), 0)$ for a minimal
ample pair. -/
theorem IsMinimalAmplePair.snd_eq_extremalSecond {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) (x : X) : f.2 x = extremalSecond d f.1 x :=
  (congrFun (congrArg Prod.snd (hf.eq_of_le (isAmplePair_extremalSecond hf.isAmplePair)
    ⟨fun _ ↦ le_rfl, extremalSecond_le hf.isAmplePair⟩)) x).symm

/-- **Extremality characterization of minimal ample pairs**: $f = (f_1, f_2)$ is a minimal ample
pair for $d$ if and only if $f$ is ample and satisfies both extremality equations
$f_1(x) = \sup_{y \in X} \max(d(y, x) - f_2(y), 0)$ and
$f_2(x) = \sup_{y \in X} \max(d(x, y) - f_1(y), 0)$ for all $x \in X$. -/
theorem isMinimalAmplePair_iff_extremal {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)} :
    IsMinimalAmplePair d f ↔
      IsAmplePair d f ∧ (∀ x, f.1 x = extremalFirst d f.2 x) ∧
        (∀ x, f.2 x = extremalSecond d f.1 x) := by
  refine ⟨fun hf ↦ ⟨hf.isAmplePair, hf.fst_eq_extremalFirst, hf.snd_eq_extremalSecond⟩,
    fun ⟨hf, h1, h2⟩ ↦ ⟨hf, fun g hg hgf ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · have : Nonempty X := ⟨x⟩
    rw [h1 x, extremalFirst_def]
    exact ciSup_le fun y ↦ max_le (by linarith [hg.le_add y x, hgf.2 y]) (hg.fst_nonneg x)
  · have : Nonempty X := ⟨x⟩
    rw [h2 x, extremalSecond_def]
    exact ciSup_le fun y ↦ max_le (by linarith [hg.le_add x y, hgf.1 y]) (hg.snd_nonneg x)

/-- Directional $1$-Lipschitz bound $\max(f_1(y) - f_1(x), 0) \le d(x, y)$ for a minimal ample
pair with respect to a quasi-pseudometric $d$. -/
theorem IsMinimalAmplePair.max_fst_sub_le {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) {f : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) (x y : X) : max (f.1 y - f.1 x) 0 ≤ d x y := by
  have : Nonempty X := ⟨x⟩
  have h1 : f.1 y ≤ f.1 x + d x y := by
    rw [hf.fst_eq_extremalFirst y, extremalFirst_def]
    exact ciSup_le fun z ↦ max_le (by linarith [hd.triangle z x y, hf.isAmplePair.le_add z x])
      (add_nonneg (hf.isAmplePair.fst_nonneg x) (hd.isPremetric.nonneg x y))
  exact max_le (sub_le_iff_le_add'.mpr h1) (hd.isPremetric.nonneg x y)

/-- Directional $1$-Lipschitz bound $\max(f_2(y) - f_2(x), 0) \le d(y, x)$ for a minimal ample
pair with respect to a quasi-pseudometric $d$. -/
theorem IsMinimalAmplePair.max_snd_sub_le {d : X → X → ℝ}
    (hd : QuasiUniformity.IsQuasiPseudometric d) {f : (X → ℝ) × (X → ℝ)}
    (hf : IsMinimalAmplePair d f) (x y : X) : max (f.2 y - f.2 x) 0 ≤ d y x := by
  have : Nonempty X := ⟨x⟩
  have h2 : f.2 y ≤ f.2 x + d y x := by
    rw [hf.snd_eq_extremalSecond y, extremalSecond_def]
    exact ciSup_le fun z ↦ max_le (by linarith [hd.triangle y x z, hf.isAmplePair.le_add x z])
      (add_nonneg (hf.isAmplePair.snd_nonneg x) (hd.isPremetric.nonneg y x))
  exact max_le (sub_le_iff_le_add'.mpr h2) (hd.isPremetric.nonneg y x)

/-- **Zorn existence of minimal ample pairs**: every ample pair $f$ on $(X, d)$ dominates some
minimal ample pair $g \le f$. -/
theorem IsAmplePair.exists_le_isMinimalAmplePair {d : X → X → ℝ} {f : (X → ℝ) × (X → ℝ)}
    (hf : IsAmplePair d f) : ∃ g : (X → ℝ) × (X → ℝ), IsMinimalAmplePair d g ∧ g ≤ f := by
  have hz : ∀ c ⊆ {g : (X → ℝ) × (X → ℝ) | IsAmplePair d g},
      IsChain (· ≥ ·) c → ∀ y ∈ c,
      ∃ lb ∈ {g : (X → ℝ) × (X → ℝ) | IsAmplePair d g}, ∀ z ∈ c, lb ≤ z := by
    intro c hc hc_chain y hy
    have hne : Nonempty c := ⟨⟨y, hy⟩⟩
    let p : (X → ℝ) × (X → ℝ) := (fun x ↦ ⨅ g : c, g.val.1 x, fun x ↦ ⨅ g : c, g.val.2 x)
    have hbdd₁ : ∀ x : X, BddBelow (Set.range fun g : c ↦ g.val.1 x) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun g ↦ (hc g.property).fst_nonneg x⟩
    have hbdd₂ : ∀ x : X, BddBelow (Set.range fun g : c ↦ g.val.2 x) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun g ↦ (hc g.property).snd_nonneg x⟩
    refine ⟨p, ⟨fun x ↦ le_ciInf fun g ↦ (hc g.property).fst_nonneg x,
      fun x ↦ le_ciInf fun g ↦ (hc g.property).snd_nonneg x, fun x x' ↦
        le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
      fun z hz ↦ ⟨fun x ↦ ciInf_le (hbdd₁ x) ⟨z, hz⟩, fun x ↦ ciInf_le (hbdd₂ x) ⟨z, hz⟩⟩⟩
    obtain ⟨g₁, hg₁⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (p.2 x) (half_pos hε) : p.2 x < p.2 x + ε / 2)
    obtain ⟨g₂, hg₂⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (p.1 x') (half_pos hε) : p.1 x' < p.1 x' + ε / 2)
    rcases hc_chain.total g₁.property g₂.property with h₂₁ | h₁₂
    · have := (hc g₂.property).le_add x x'; have := h₂₁.2 x; linarith
    · have := (hc g₁.property).le_add x x'; have := h₁₂.1 x'; linarith
  obtain ⟨g, hgf, hmin⟩ := zorn_ge_nonempty₀ {g : (X → ℝ) × (X → ℝ) | IsAmplePair d g} hz f hf
  exact ⟨g, hmin, hgf⟩

end AmplePairs

/-- The *minimal-pair $q$-hyperconvex hull* $Q(X)$ of $(X, d)$, consisting of minimal ample
function pairs $(f_1, f_2)$ on $(X, d)$. -/
@[ext]
structure QuasiHyperconvexHull {X : Type u} (d : X → X → ℝ) : Type u where
  /-- First coordinate function $f_1 : X \to \mathbb{R}$ of the minimal ample pair. -/
  fst : X → ℝ
  /-- Second coordinate function $f_2 : X \to \mathbb{R}$ of the minimal ample pair. -/
  snd : X → ℝ
  /-- Proof that `(fst, snd)` is a minimal ample pair for $d$. -/
  isMinimalAmple : IsMinimalAmplePair d (fst, snd)

namespace QuasiHyperconvexHull

variable {X : Type u} {d : X → X → ℝ}

lemma isAmplePair (f : QuasiHyperconvexHull d) : IsAmplePair d (f.fst, f.snd) :=
  f.isMinimalAmple.isAmplePair

lemma fst_nonneg (f : QuasiHyperconvexHull d) (x : X) : 0 ≤ f.fst x := f.isAmplePair.fst_nonneg x

lemma snd_nonneg (f : QuasiHyperconvexHull d) (x : X) : 0 ≤ f.snd x := f.isAmplePair.snd_nonneg x

lemma le_add (f : QuasiHyperconvexHull d) (x y : X) : d x y ≤ f.snd x + f.fst y :=
  f.isAmplePair.le_add x y

lemma fst_eq_extremalFirst (f : QuasiHyperconvexHull d) (x : X) :
    f.fst x = extremalFirst d f.snd x := f.isMinimalAmple.fst_eq_extremalFirst x

lemma snd_eq_extremalSecond (f : QuasiHyperconvexHull d) (x : X) :
    f.snd x = extremalSecond d f.fst x := f.isMinimalAmple.snd_eq_extremalSecond x

lemma max_fst_sub_le (hd : QuasiUniformity.IsQuasiPseudometric d)
    (f : QuasiHyperconvexHull d) (x y : X) : max (f.fst y - f.fst x) 0 ≤ d x y :=
  f.isMinimalAmple.max_fst_sub_le hd x y

lemma max_snd_sub_le (hd : QuasiUniformity.IsQuasiPseudometric d)
    (f : QuasiHyperconvexHull d) (x y : X) : max (f.snd y - f.snd x) 0 ≤ d y x :=
  f.isMinimalAmple.max_snd_sub_le hd x y

end QuasiHyperconvexHull

section HullMetric

variable {X : Type u} {d : X → X → ℝ}

/-- The canonical quasi-metric $D(f, g) = \max\bigl(\sup_{x \in X} (f_1(x) - g_1(x))^+,\,
\sup_{x \in X} (g_2(x) - f_2(x))^+\bigr)$ on `Metric.QuasiHyperconvexHull d`. -/
@[expose]
noncomputable def hullDist {X : Type u} (d : X → X → ℝ) (f g : QuasiHyperconvexHull d) : ℝ :=
  max (⨆ x : X, max (f.fst x - g.fst x) 0) (⨆ x : X, max (g.snd x - f.snd x) 0)

lemma hullDist_def (d : X → X → ℝ) (f g : QuasiHyperconvexHull d) :
    hullDist d f g =
      max (⨆ x : X, max (f.fst x - g.fst x) 0) (⨆ x : X, max (g.snd x - f.snd x) 0) := rfl

private lemma posPart_fst_sub_le (hd : QuasiUniformity.IsQuasiPseudometric d)
    (f g : QuasiHyperconvexHull d) (x₀ y : X) : max (f.fst y - g.fst y) 0 ≤ f.fst x₀ + g.snd x₀ :=
  max_le (by linarith [(le_max_left _ _).trans (f.max_fst_sub_le hd x₀ y), g.le_add x₀ y])
    (add_nonneg (f.fst_nonneg x₀) (g.snd_nonneg x₀))

private lemma posPart_snd_sub_le (hd : QuasiUniformity.IsQuasiPseudometric d)
    (f g : QuasiHyperconvexHull d) (x₀ y : X) : max (g.snd y - f.snd y) 0 ≤ f.fst x₀ + g.snd x₀ :=
  max_le (by linarith [(le_max_left _ _).trans (g.max_snd_sub_le hd x₀ y), f.le_add y x₀])
    (add_nonneg (f.fst_nonneg x₀) (g.snd_nonneg x₀))

/-- Boundedness above of $\{ \max(f_1(x) - g_1(x), 0) \mid x \in X \}$ for a $T_0$-quasi-metric
$d$. -/
theorem bddAbove_range_posPart_fst_sub [IsT0QuasiMetric d] (f g : QuasiHyperconvexHull d) :
    BddAbove (Set.range fun x : X ↦ max (f.fst x - g.fst x) 0) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact ⟨f.fst x₀ + g.snd x₀, Set.forall_mem_range.mpr
      (posPart_fst_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀)⟩
  · exact ⟨0, fun _ ⟨x, _⟩ ↦ False.elim (hX ⟨x⟩)⟩

/-- Boundedness above of $\{ \max(g_2(x) - f_2(x), 0) \mid x \in X \}$ for a $T_0$-quasi-metric
$d$. -/
theorem bddAbove_range_posPart_snd_sub [IsT0QuasiMetric d] (f g : QuasiHyperconvexHull d) :
    BddAbove (Set.range fun x : X ↦ max (g.snd x - f.snd x) 0) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    exact ⟨f.fst x₀ + g.snd x₀, Set.forall_mem_range.mpr
      (posPart_snd_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀)⟩
  · exact ⟨0, fun _ ⟨x, _⟩ ↦ False.elim (hX ⟨x⟩)⟩

/-- Finiteness upper bound $D(f, g) \le f_1(x_0) + g_2(x_0)$ for every $x_0 \in X$. -/
theorem hullDist_le_fst_add_snd [IsT0QuasiMetric d] (f g : QuasiHyperconvexHull d) (x₀ : X) :
    hullDist d f g ≤ f.fst x₀ + g.snd x₀ :=
  have : Nonempty X := ⟨x₀⟩
  max_le (ciSup_le (posPart_fst_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀))
    (ciSup_le (posPart_snd_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀))

private lemma bddAbove_range_abs_fst_sub [IsT0QuasiMetric d] (f g : QuasiHyperconvexHull d)
    (x₀ : X) : BddAbove (Set.range fun x : X ↦ |f.fst x - g.fst x|) :=
  ⟨max (f.fst x₀ + g.snd x₀) (g.fst x₀ + f.snd x₀), Set.forall_mem_range.mpr fun x ↦
    abs_sub_le_iff.mpr
      ⟨(le_max_left _ _).trans
        ((posPart_fst_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀ x).trans (le_max_left _ _)),
      (le_max_left _ _).trans
        ((posPart_fst_sub_le IsT0QuasiMetric.isQuasiPseudometric g f x₀ x).trans
          (le_max_right _ _))⟩⟩

private lemma bddAbove_range_abs_snd_sub [IsT0QuasiMetric d] (f g : QuasiHyperconvexHull d)
    (x₀ : X) : BddAbove (Set.range fun x : X ↦ |f.snd x - g.snd x|) :=
  ⟨max (f.fst x₀ + g.snd x₀) (g.fst x₀ + f.snd x₀), Set.forall_mem_range.mpr fun x ↦
    abs_sub_le_iff.mpr
      ⟨(le_max_left _ _).trans
        ((posPart_snd_sub_le IsT0QuasiMetric.isQuasiPseudometric g f x₀ x).trans
          (le_max_right _ _)),
      (le_max_left _ _).trans
        ((posPart_snd_sub_le IsT0QuasiMetric.isQuasiPseudometric f g x₀ x).trans
          (le_max_left _ _))⟩⟩

/-- Supremum-norm formula for the maximum symmetrization of `Metric.hullDist`:
$D^s(f, g) = \max\bigl(\sup_{x \in X} |f_1(x) - g_1(x)|,\,
\sup_{x \in X} |f_2(x) - g_2(x)|\bigr)$. -/
theorem symmetrizeDist_hullDist_eq [Nonempty X] [IsT0QuasiMetric d]
    (f g : QuasiHyperconvexHull d) :
    symmetrizeDist (hullDist d) f g =
      max (⨆ x : X, |f.fst x - g.fst x|) (⨆ x : X, |f.snd x - g.snd x|) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hbdd_fst := bddAbove_range_abs_fst_sub f g x₀
  have hbdd_snd := bddAbove_range_abs_snd_sub f g x₀
  refine le_antisymm ?_ ?_
  · rw [symmetrizeDist_apply]
    refine max_le
      (max_le
        (le_trans (ciSup_mono hbdd_fst fun x ↦ max_le (le_abs_self _) (abs_nonneg _))
          (le_max_left _ _))
        (le_trans (ciSup_mono hbdd_snd fun x ↦
          max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)) (le_max_right _ _)))
      (max_le
        (le_trans (ciSup_mono hbdd_fst fun x ↦
          max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)) (le_max_left _ _))
        (le_trans (ciSup_mono hbdd_snd fun x ↦ max_le (le_abs_self _) (abs_nonneg _))
          (le_max_right _ _)))
  · refine max_le (ciSup_le fun x ↦ abs_le.mpr ⟨?_, ?_⟩) (ciSup_le fun x ↦ abs_le.mpr ⟨?_, ?_⟩)
    · have hle := ((le_max_left _ _).trans (le_ciSup (bddAbove_range_posPart_fst_sub g f) x)).trans
        ((le_max_left _ _).trans (le_symmetrizeDist_right (hullDist d) f g))
      linarith
    · exact ((le_max_left _ _).trans (le_ciSup (bddAbove_range_posPart_fst_sub f g) x)).trans
        ((le_max_left _ _).trans (le_symmetrizeDist_left (hullDist d) f g))
    · have hle := ((le_max_left _ _).trans (le_ciSup (bddAbove_range_posPart_snd_sub f g) x)).trans
        ((le_max_right _ _).trans (le_symmetrizeDist_left (hullDist d) f g))
      linarith
    · exact ((le_max_left _ _).trans (le_ciSup (bddAbove_range_posPart_snd_sub g f) x)).trans
        ((le_max_right _ _).trans (le_symmetrizeDist_right (hullDist d) f g))

private lemma isQuasiPseudometric_hullDist [IsT0QuasiMetric d] :
    QuasiUniformity.IsQuasiPseudometric (hullDist d) := by
  have hnonneg : ∀ f g, 0 ≤ hullDist d f g := fun f g ↦
    le_trans (Real.iSup_nonneg fun _ ↦ le_max_right _ _) (le_max_left _ _)
  refine ⟨⟨hnonneg, fun f ↦ ?_⟩, fun f g h ↦ ?_⟩
  · have h0 : ∀ a : X → ℝ, (⨆ x : X, max (a x - a x) 0) = 0 := fun a ↦ le_antisymm
      (Real.iSup_le (fun _ ↦ by simp) le_rfl) (Real.iSup_nonneg fun _ ↦ le_max_right _ _)
    rw [hullDist_def, h0 f.fst, h0 f.snd, max_self]
  · have hnn : 0 ≤ hullDist d f g + hullDist d g h := add_nonneg (hnonneg f g) (hnonneg g h)
    rw [hullDist_def]
    refine max_le (Real.iSup_le (fun x ↦ max_le ?_ hnn) hnn)
      (Real.iSup_le (fun x ↦ max_le ?_ hnn) hnn)
    · have hfg : f.fst x - g.fst x ≤ hullDist d f g := (le_max_left _ _).trans
        ((le_ciSup (bddAbove_range_posPart_fst_sub f g) x).trans (le_max_left _ _))
      have hgh : g.fst x - h.fst x ≤ hullDist d g h := (le_max_left _ _).trans
        ((le_ciSup (bddAbove_range_posPart_fst_sub g h) x).trans (le_max_left _ _))
      linarith
    · have hgh : h.snd x - g.snd x ≤ hullDist d g h := (le_max_left _ _).trans
        ((le_ciSup (bddAbove_range_posPart_snd_sub g h) x).trans (le_max_right _ _))
      have hfg : g.snd x - f.snd x ≤ hullDist d f g := (le_max_left _ _).trans
        ((le_ciSup (bddAbove_range_posPart_snd_sub f g) x).trans (le_max_right _ _))
      linarith

/-- The hull distance `Metric.hullDist d` is a $T_0$-quasi-metric on
`Metric.QuasiHyperconvexHull d`. -/
instance instIsT0QuasiMetricHullDist [Nonempty X] [IsT0QuasiMetric d] :
    IsT0QuasiMetric (hullDist d) where
  isQuasiPseudometric := isQuasiPseudometric_hullDist
  eq_of_eq_zero {f g} hfg hgf := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsymm : symmetrizeDist (hullDist d) f g = 0 := by
      rw [symmetrizeDist_apply, hfg, hgf, max_self]
    rw [symmetrizeDist_hullDist_eq] at hsymm
    have h1 : ⨆ x : X, |f.fst x - g.fst x| = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hsymm) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    have h2 : ⨆ x : X, |f.snd x - g.snd x| = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hsymm) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    ext x
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((le_ciSup (bddAbove_range_abs_fst_sub f g x₀) x).trans_eq h1) (abs_nonneg _)))
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((le_ciSup (bddAbove_range_abs_snd_sub f g x₀) x).trans_eq h2) (abs_nonneg _)))

/-- Canonical `MetricSpace` structure on `Metric.QuasiHyperconvexHull d` with distance
`Metric.symmetrizeDist (Metric.hullDist d)`. -/
noncomputable instance instMetricSpaceQuasiHyperconvexHull [Nonempty X] [IsT0QuasiMetric d] :
    MetricSpace (QuasiHyperconvexHull d) where
  dist := symmetrizeDist (hullDist d)
  dist_self f := by simp [symmetrizeDist_apply, IsT0QuasiMetric.self (hullDist d) f]
  dist_comm f g := symmetrizeDist_comm (hullDist d) f g
  dist_triangle f g h :=
    (isQuasiPseudometric_symmetrizeDist
      (IsT0QuasiMetric.isQuasiPseudometric (d := hullDist d))).triangle f g h
  eq_of_dist_eq_zero hfg := (isMetricDist_symmetrizeDist (hullDist d)).eq_of_eq_zero hfg

lemma dist_quasiHyperconvexHull_def [Nonempty X] [IsT0QuasiMetric d]
    (f g : QuasiHyperconvexHull d) : dist f g = symmetrizeDist (hullDist d) f g := rfl

/-- Isometric equivalence `QuasiHyperconvexHull d ≃ᵢ Symmetrized (hullDist d)` identifying the
canonical `MetricSpace` structure on $Q(X)$ with the symmetrization of `Metric.hullDist d`. -/
@[expose]
noncomputable def hullSymmIsometryEquiv (d : X → X → ℝ) [Nonempty X] [IsT0QuasiMetric d] :
    QuasiHyperconvexHull d ≃ᵢ Symmetrized (hullDist d) :=
  isometryEquivSymmetrized (hullDist d) fun _ _ ↦ rfl

@[simp]
lemma hullSymmIsometryEquiv_apply [Nonempty X] [IsT0QuasiMetric d]
    (f : QuasiHyperconvexHull d) : hullSymmIsometryEquiv d f = toSymm (hullDist d) f := rfl

@[simp]
lemma hullSymmIsometryEquiv_symm_apply [Nonempty X] [IsT0QuasiMetric d]
    (p : Symmetrized (hullDist d)) :
    (hullSymmIsometryEquiv d).symm p = ofSymm (hullDist d) p := rfl

end HullMetric

section HullEmbedding

variable {X : Type u}

/-- The canonical Kuratowski--Isbell embedding $e : X \to Q(X)$ sending $x \in X$ to the
minimal ample pair $(d(x, \cdot), d(\cdot, x))$. -/
@[expose]
def hullEmbedding (d : X → X → ℝ) [IsT0QuasiMetric d] (x : X) : QuasiHyperconvexHull d where
  fst y := d x y
  snd y := d y x
  isMinimalAmple := by
    refine ⟨⟨fun y ↦ IsT0QuasiMetric.nonneg d x y, fun y ↦ IsT0QuasiMetric.nonneg d y x,
      fun u v ↦ IsT0QuasiMetric.triangle d u x v⟩, fun g hg hgf ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · have hgx : g.2 x ≤ d x x := hgf.2 x
      rw [IsT0QuasiMetric.self d x] at hgx
      linarith [hg.le_add x y, hg.snd_nonneg x]
    · have hgx : g.1 x ≤ d x x := hgf.1 x
      rw [IsT0QuasiMetric.self d x] at hgx
      linarith [hg.le_add y x, hg.fst_nonneg x]

@[simp, grind =]
lemma hullEmbedding_fst {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : X) :
    (hullEmbedding d x).fst y = d x y := rfl

@[simp, grind =]
lemma hullEmbedding_snd {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : X) :
    (hullEmbedding d x).snd y = d y x := rfl

/-- Right evaluation identity $D(f, e(x)) = f_1(x)$ for $f \in Q(X)$ and $x \in X$. -/
@[simp, grind =]
theorem hullDist_hullEmbedding_right {d : X → X → ℝ} [IsT0QuasiMetric d]
    (f : QuasiHyperconvexHull d) (x : X) : hullDist d f (hullEmbedding d x) = f.fst x := by
  have : Nonempty X := ⟨x⟩
  rw [hullDist_def]
  have h1 : ⨆ y : X, max (f.fst y - (hullEmbedding d x).fst y) 0 ≤ f.fst x :=
    ciSup_le fun y ↦ max_le (by
      have hlip := f.max_fst_sub_le IsT0QuasiMetric.isQuasiPseudometric x y
      rw [hullEmbedding_fst]; linarith [le_max_left (f.fst y - f.fst x) 0]) (f.fst_nonneg x)
  have h2 : ⨆ y : X, max ((hullEmbedding d x).snd y - f.snd y) 0 = f.fst x := by
    simp only [hullEmbedding_snd]; rw [f.fst_eq_extremalFirst x, extremalFirst_def]
  rw [h2]; exact max_eq_right h1

/-- Left evaluation identity $D(e(x), f) = f_2(x)$ for $x \in X$ and $f \in Q(X)$. -/
@[simp, grind =]
theorem hullDist_hullEmbedding_left {d : X → X → ℝ} [IsT0QuasiMetric d]
    (x : X) (f : QuasiHyperconvexHull d) : hullDist d (hullEmbedding d x) f = f.snd x := by
  have : Nonempty X := ⟨x⟩
  rw [hullDist_def]
  have h1 : ⨆ y : X, max ((hullEmbedding d x).fst y - f.fst y) 0 = f.snd x := by
    simp only [hullEmbedding_fst]; rw [f.snd_eq_extremalSecond x, extremalSecond_def]
  have h2 : ⨆ y : X, max (f.snd y - (hullEmbedding d x).snd y) 0 ≤ f.snd x :=
    ciSup_le fun y ↦ max_le (by
      have hlip := f.max_snd_sub_le IsT0QuasiMetric.isQuasiPseudometric x y
      rw [hullEmbedding_snd]; linarith [le_max_left (f.snd y - f.snd x) 0]) (f.snd_nonneg x)
  rw [h1]; exact max_eq_left h2

/-- Isometric preservation of $d$ by `Metric.hullEmbedding d`:
$D(e(x), e(y)) = d(x, y)$. -/
@[grind =]
theorem hullDist_hullEmbedding_hullEmbedding {d : X → X → ℝ} [IsT0QuasiMetric d] (x y : X) :
    hullDist d (hullEmbedding d x) (hullEmbedding d y) = d x y := by
  rw [hullDist_hullEmbedding_right, hullEmbedding_fst]

/-- The canonical map `Metric.hullEmbedding d` is a quasi-metric isometric embedding. -/
theorem isQuasiMetricEmbedding_hullEmbedding (d : X → X → ℝ) [IsT0QuasiMetric d] :
    IsQuasiMetricEmbedding d (hullDist d) (hullEmbedding d) :=
  fun x y ↦ hullDist_hullEmbedding_hullEmbedding x y

/-- The canonical map `Metric.hullEmbedding d` is injective. -/
theorem hullEmbedding_injective (d : X → X → ℝ) [IsT0QuasiMetric d] :
    Injective (hullEmbedding d) := fun x y hxy ↦ by
  have h1 : d x y = 0 := by
    simpa [IsT0QuasiMetric.self d y] using congrArg (fun f : QuasiHyperconvexHull d ↦ f.fst y) hxy
  have h2 : d y x = 0 := by
    simpa [IsT0QuasiMetric.self d x] using
      (congrArg (fun f : QuasiHyperconvexHull d ↦ f.fst x) hxy).symm
  exact IsT0QuasiMetric.eq_of_eq_zero h1 h2

/-- Nonemptiness of `Metric.QuasiHyperconvexHull d` when $X$ is nonempty. -/
instance instNonemptyQuasiHyperconvexHull {d : X → X → ℝ} [Nonempty X] [IsT0QuasiMetric d] :
    Nonempty (QuasiHyperconvexHull d) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨hullEmbedding d x₀⟩

end HullEmbedding

end AmplePairsAndHull

/-! ### Kemajou--Künzi--Olela Otafudu & Agyingi--Haihambo--Künzi Hull Theorems -/

section HullTheorems

universe u v

/-- **Kemajou--Künzi--Olela Otafudu**: for every nonempty $T_0$-quasi-metric space $(X, d)$,
`(QuasiHyperconvexHull d, hullDist d)` is $q$-hyperconvex. -/
theorem isQHyperconvex_hullDist {X : Type u} {d : X → X → ℝ} [Nonempty X] [IsT0QuasiMetric d] :
    IsQHyperconvex (hullDist d) := by
  intro I f r s hr hs hcompat
  by_cases hI : Nonempty I
  · let g₁ : X → ℝ := fun x ↦ ⨅ i : I, ((f i).fst x + s i)
    let g₂ : X → ℝ := fun x ↦ ⨅ j : I, ((f j).snd x + r j)
    have hg : IsAmplePair d (g₁, g₂) := by
      refine ⟨fun x ↦ le_ciInf fun i ↦ add_nonneg ((f i).fst_nonneg x) (hs i),
        fun x ↦ le_ciInf fun j ↦ add_nonneg ((f j).snd_nonneg x) (hr j), fun x y ↦ ?_⟩
      have hstep : d x y - g₁ y ≤ g₂ x := le_ciInf fun j ↦ by
        have hstep' : d x y - ((f j).snd x + r j) ≤ g₁ y := le_ciInf fun i ↦ by
          have h1 : (f j).fst y - (f i).fst y ≤ hullDist d (f j) (f i) := (le_max_left _ _).trans
            ((le_ciSup (bddAbove_range_posPart_fst_sub (f j) (f i)) y).trans (le_max_left _ _))
          linarith [hcompat j i, (f j).le_add x y]
        linarith
      linarith
    obtain ⟨wPair, hwMin, hwle⟩ := hg.exists_le_isMinimalAmplePair
    let w : QuasiHyperconvexHull d := ⟨wPair.1, wPair.2, hwMin⟩
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
    have hbdd₁ : ∀ x : X, BddBelow (Set.range fun j : I ↦ (f j).fst x + s j) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun j ↦ add_nonneg ((f j).fst_nonneg x) (hs j)⟩
    have hbdd₂ : ∀ x : X, BddBelow (Set.range fun j : I ↦ (f j).snd x + r j) := fun x ↦
      ⟨0, Set.forall_mem_range.mpr fun j ↦ add_nonneg ((f j).snd_nonneg x) (hr j)⟩
    have hw_fst : ∀ x : X, w.fst x ≤ (f i).fst x + s i :=
      fun x ↦ (hwle.1 x).trans (ciInf_le (hbdd₁ x) i)
    have hw_snd : ∀ x : X, w.snd x ≤ (f i).snd x + r i :=
      fun x ↦ (hwle.2 x).trans (ciInf_le (hbdd₂ x) i)
    have hf_fst : ∀ x : X, (f i).fst x ≤ w.fst x + r i := fun x ↦ by
      rw [(f i).fst_eq_extremalFirst x, extremalFirst_def]
      exact ciSup_le fun y ↦ max_le (by linarith [w.le_add y x, hw_snd y])
        (add_nonneg (w.fst_nonneg x) (hr i))
    have hf_snd : ∀ x : X, (f i).snd x ≤ w.snd x + s i := fun x ↦ by
      rw [(f i).snd_eq_extremalSecond x, extremalSecond_def]
      exact ciSup_le fun y ↦ max_le (by linarith [w.le_add x y, hw_fst y])
        (add_nonneg (w.snd_nonneg x) (hs i))
    rw [hullDist_def, hullDist_def]
    exact ⟨max_le (ciSup_le fun x ↦ max_le (by linarith [hf_fst x]) (hr i))
        (ciSup_le fun x ↦ max_le (by linarith [hw_snd x]) (hr i)),
      max_le (ciSup_le fun x ↦ max_le (by linarith [hw_fst x]) (hs i))
        (ciSup_le fun x ↦ max_le (by linarith [hf_snd x]) (hs i))⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (QuasiHyperconvexHull d))
    exact ⟨w, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

/-- For every nonempty $T_0$-quasi-metric space $(X, d)$, `Metric.hullDist d` is bicomplete. -/
theorem isBicomplete_hullDist {X : Type u} {d : X → X → ℝ} [Nonempty X] [IsT0QuasiMetric d] :
    IsBicomplete (hullDist d) :=
  isQHyperconvex_hullDist.isBicomplete

/-- **Tightness of the minimal-pair hull**: `Metric.hullEmbedding d` is a tight extension of
$(X, d)$ into `(QuasiHyperconvexHull d, hullDist d)`. -/
theorem isTightExtension_hullEmbedding {X : Type u} {d : X → X → ℝ} [Nonempty X]
    [IsT0QuasiMetric d] : IsTightExtension d (hullDist d) (hullEmbedding d) := by
  refine ⟨isQuasiMetricEmbedding_hullEmbedding d, fun δ hδ hle heq ↦ ?_⟩
  have hpair : ∀ f : QuasiHyperconvexHull d, ∀ x : X,
      δ f (hullEmbedding d x) = f.fst x ∧ δ (hullEmbedding d x) f = f.snd x := by
    intro f x
    let p : (X → ℝ) × (X → ℝ) :=
      (fun y ↦ δ f (hullEmbedding d y), fun y ↦ δ (hullEmbedding d y) f)
    have hp_ample : IsAmplePair d p :=
      ⟨fun y ↦ hδ.isPremetric.nonneg f (hullEmbedding d y),
        fun y ↦ hδ.isPremetric.nonneg (hullEmbedding d y) f, fun u v ↦ by
        calc d u v
          _ = hullDist d (hullEmbedding d u) (hullEmbedding d v) :=
              (hullDist_hullEmbedding_hullEmbedding u v).symm
          _ = δ (hullEmbedding d u) (hullEmbedding d v) := (heq u v).symm
          _ ≤ δ (hullEmbedding d u) f + δ f (hullEmbedding d v) :=
              hδ.triangle (hullEmbedding d u) f (hullEmbedding d v)⟩
    have hp_eq := f.isMinimalAmple.eq_of_le hp_ample
      ⟨fun y ↦ (hle f (hullEmbedding d y)).trans_eq (hullDist_hullEmbedding_right f y),
       fun y ↦ (hle (hullEmbedding d y) f).trans_eq (hullDist_hullEmbedding_left y f)⟩
    exact ⟨congrFun (congrArg Prod.fst hp_eq) x, congrFun (congrArg Prod.snd hp_eq) x⟩
  funext f g
  refine le_antisymm (hle f g) ?_
  rw [hullDist_def]
  exact max_le
    (ciSup_le fun x ↦ max_le
      (by linarith [(hpair f x).1, (hpair g x).1, hδ.triangle f g (hullEmbedding d x)])
      (hδ.isPremetric.nonneg f g))
    (ciSup_le fun x ↦ max_le
      (by linarith [(hpair f x).2, (hpair g x).2, hδ.triangle (hullEmbedding d x) f g])
      (hδ.isPremetric.nonneg f g))

private lemma hull_nonexpansive_eq_id {X : Type u} {d : X → X → ℝ} [IsT0QuasiMetric d]
    {Θ : QuasiHyperconvexHull d → QuasiHyperconvexHull d}
    (hΘ : IsQuasiNonexpansive (hullDist d) (hullDist d) Θ)
    (hfix : ∀ x : X, Θ (hullEmbedding d x) = hullEmbedding d x) : Θ = id := by
  funext f
  have hle : ((Θ f).fst, (Θ f).snd) ≤ (f.fst, f.snd) := ⟨
    fun x ↦ by
      calc (Θ f).fst x
        _ = hullDist d (Θ f) (hullEmbedding d x) := (hullDist_hullEmbedding_right (Θ f) x).symm
        _ = hullDist d (Θ f) (Θ (hullEmbedding d x)) := by rw [hfix x]
        _ ≤ hullDist d f (hullEmbedding d x) := hΘ f (hullEmbedding d x)
        _ = f.fst x := hullDist_hullEmbedding_right f x,
    fun x ↦ by
      calc (Θ f).snd x
        _ = hullDist d (hullEmbedding d x) (Θ f) := (hullDist_hullEmbedding_left x (Θ f)).symm
        _ = hullDist d (Θ (hullEmbedding d x)) (Θ f) := by rw [hfix x]
        _ ≤ hullDist d (hullEmbedding d x) f := hΘ (hullEmbedding d x) f
        _ = f.snd x := hullDist_hullEmbedding_left x f⟩
  have heq := f.isMinimalAmple.eq_of_le (Θ f).isAmplePair hle
  exact QuasiHyperconvexHull.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

private lemma exists_quasiMetricIsometry_to_hull {X : Type u} {H : Type v} [Nonempty X]
    {d : X → X → ℝ} [IsT0QuasiMetric d] {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) :
    ∃ Φ : H → QuasiHyperconvexHull d,
      IsQuasiMetricIsometry dH (hullDist d) Φ ∧ ∀ x : X, Φ (ι x) = hullEmbedding d x := by
  obtain ⟨Φ, hΦne, hΦcoe⟩ := isQHyperconvex_hullDist.exists_nonexpansive_extension
    IsT0QuasiMetric.isQuasiPseudometric htight.isQuasiMetricEmbedding
    (isQuasiMetricEmbedding_hullEmbedding d).isQuasiNonexpansive
  obtain ⟨Ψ, hΨne, hΨcoe⟩ := hhyp.exists_nonexpansive_extension
    IsT0QuasiMetric.isQuasiPseudometric (isQuasiMetricEmbedding_hullEmbedding d)
    htight.isQuasiMetricEmbedding.isQuasiNonexpansive
  have hΦemb : IsQuasiMetricEmbedding dH (hullDist d) Φ :=
    htight.isQuasiMetricEmbedding_of_nonexpansive IsT0QuasiMetric.isQuasiPseudometric hΦne
      fun x y ↦ by rw [comp_apply, comp_apply, hΦcoe x, hΦcoe y,
        hullDist_hullEmbedding_hullEmbedding]
  have hcomp : Φ ∘ Ψ = id :=
    hull_nonexpansive_eq_id (hΦne.comp hΨne) fun x ↦ by rw [comp_apply, hΨcoe x, hΦcoe x]
  exact ⟨Φ, ⟨⟨hΦemb.injective, fun f ↦ ⟨Ψ f, congrFun hcomp f⟩⟩, hΦemb⟩, hΦcoe⟩

private lemma distance_profile_eq_of_isQuasiNonexpansive {X : Type u} {H : Type v}
    {d : X → X → ℝ} [IsT0QuasiMetric d] {dH : H → H → ℝ} {ι : X → H}
    (htight : IsTightExtension d dH ι) {Φ : H → QuasiHyperconvexHull d}
    (hΦ : IsQuasiNonexpansive dH (hullDist d) Φ)
    (hΦcoe : ∀ x : X, Φ (ι x) = hullEmbedding d x) (u : H) :
    ∀ x : X, (Φ u).fst x = dH u (ι x) ∧ (Φ u).snd x = dH (ι x) u := by
  have hΦemb : IsQuasiMetricEmbedding dH (hullDist d) Φ :=
    htight.isQuasiMetricEmbedding_of_nonexpansive isQuasiPseudometric_hullDist hΦ
      fun x y ↦ by rw [comp_apply, comp_apply, hΦcoe x, hΦcoe y,
        hullDist_hullEmbedding_hullEmbedding]
  exact fun x ↦ ⟨by rw [← hullDist_hullEmbedding_right (Φ u) x, ← hΦcoe x, hΦemb u (ι x)],
    by rw [← hullDist_hullEmbedding_left x (Φ u), ← hΦcoe x, hΦemb (ι x) u]⟩

/-- In any $q$-hyperconvex tight extension $(H, d_H, \iota)$ of a nonempty $T_0$-quasi-metric
space $(X, d)$, the distance profile $\bigl(d_H(u, \iota(\cdot)),\, d_H(\iota(\cdot), u)\bigr)$
of any point $u \in H$ is a minimal ample pair on $(X, d)$. -/
theorem isMinimalAmplePair_distance_profile {X : Type u} {H : Type v} [Nonempty X]
    {d : X → X → ℝ} [IsT0QuasiMetric d] {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) (u : H) :
    IsMinimalAmplePair d (fun x ↦ dH u (ι x), fun x ↦ dH (ι x) u) := by
  obtain ⟨Φ, hΦ, hΦcoe⟩ := exists_quasiMetricIsometry_to_hull hhyp htight
  have hp := distance_profile_eq_of_isQuasiNonexpansive htight hΦ.2.isQuasiNonexpansive hΦcoe u
  have heq : (fun x ↦ dH u (ι x), fun x ↦ dH (ι x) u) = ((Φ u).fst, (Φ u).snd) := by
    ext x <;> [exact (hp x).1.symm; exact (hp x).2.symm]
  exact heq ▸ (Φ u).isMinimalAmple

/-- The explicit distance-profile map
$u \mapsto \bigl(d_H(u, \iota(\cdot)),\, d_H(\iota(\cdot), u)\bigr)$ from a $q$-hyperconvex tight
extension $(H, d_H, \iota)$ into `Metric.QuasiHyperconvexHull d` is a quasi-metric isometry. -/
theorem isQuasiMetricIsometry_distance_profile {X : Type u} {H : Type v} [Nonempty X]
    {d : X → X → ℝ} [IsT0QuasiMetric d] {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) :
    IsQuasiMetricIsometry dH (hullDist d) (fun u : H ↦
      ⟨fun x ↦ dH u (ι x), fun x ↦ dH (ι x) u,
        isMinimalAmplePair_distance_profile hhyp htight u⟩) := by
  obtain ⟨Φ, hΦ, hΦcoe⟩ := exists_quasiMetricIsometry_to_hull hhyp htight
  have heq : (fun u : H ↦ (⟨fun x ↦ dH u (ι x), fun x ↦ dH (ι x) u,
      isMinimalAmplePair_distance_profile hhyp htight u⟩ : QuasiHyperconvexHull d)) = Φ := by
    funext u
    have hp := distance_profile_eq_of_isQuasiNonexpansive htight hΦ.2.isQuasiNonexpansive hΦcoe u
    ext x <;> [exact (hp x).1.symm; exact (hp x).2.symm]
  exact heq ▸ hΦ

/-- **Universal uniqueness of the $q$-hyperconvex hull** (Kemajou--Künzi--Olela Otafudu 2012,
Agyingi--Haihambo--Künzi 2014): every $q$-hyperconvex tight extension $(H, d_H, \iota)$ of a
nonempty $T_0$-quasi-metric space $(X, d)$ is canonically quasi-metric isometric to
`(QuasiHyperconvexHull d, hullDist d)` via the explicit distance-profile map
$u \mapsto \bigl(d_H(u, \iota(\cdot)),\, d_H(\iota(\cdot), u)\bigr)$ sending $\iota(x) \mapsto
e(x)$. -/
@[expose]
noncomputable def QuasiMetricEquiv.ofIsQHyperconvexTightExtension
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) :
    QuasiMetricEquiv dH (hullDist d) :=
  QuasiMetricEquiv.ofBijectiveIsometry (isQuasiMetricIsometry_distance_profile hhyp htight)

/-- First coordinate evaluation of `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension`. -/
@[simp]
theorem QuasiMetricEquiv.ofIsQHyperconvexTightExtension_fst
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) (u : H) (x : X) :
    (QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight u).fst x = dH u (ι x) := rfl

/-- Second coordinate evaluation of `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension`. -/
@[simp]
theorem QuasiMetricEquiv.ofIsQHyperconvexTightExtension_snd
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) (u : H) (x : X) :
    (QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight u).snd x = dH (ι x) u := rfl

/-- The canonical equivalence `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension` sends
$\iota(x)$ to `Metric.hullEmbedding d x` for every $x \in X$. -/
theorem QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) (x : X) :
    QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight (ι x) = hullEmbedding d x := by
  ext y <;> simp [htight.isQuasiMetricEmbedding x y, htight.isQuasiMetricEmbedding y x]

/-- The canonical equivalence `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension` maps the
range of $\iota$ onto the canonical copy `Set.range (Metric.hullEmbedding d)`. -/
theorem QuasiMetricEquiv.image_range_ofIsQHyperconvexTightExtension
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) :
    (QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight) '' Set.range ι =
      Set.range (hullEmbedding d) := by
  ext f
  simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe hhyp htight x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨ι x, ⟨x, rfl⟩, QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe hhyp htight x⟩

/-- Uniqueness of nonexpansive maps from a tight extension $(H, d_H, \iota)$ into $Q(X)$ sending
$\iota(x) \mapsto e(x)$: any two such nonexpansive maps are identical. -/
theorem eq_of_isQuasiNonexpansive_comp_eq_hullEmbedding {X : Type u} {H : Type v}
    {d : X → X → ℝ} [IsT0QuasiMetric d] {dH : H → H → ℝ} {ι : X → H}
    (htight : IsTightExtension d dH ι) {Φ₁ Φ₂ : H → QuasiHyperconvexHull d}
    (hΦ₁ : IsQuasiNonexpansive dH (hullDist d) Φ₁)
    (hΦ₂ : IsQuasiNonexpansive dH (hullDist d) Φ₂)
    (hcoe₁ : ∀ x : X, Φ₁ (ι x) = hullEmbedding d x)
    (hcoe₂ : ∀ x : X, Φ₂ (ι x) = hullEmbedding d x) : Φ₁ = Φ₂ := by
  funext u
  have hp₁ := distance_profile_eq_of_isQuasiNonexpansive htight hΦ₁ hcoe₁ u
  have hp₂ := distance_profile_eq_of_isQuasiNonexpansive htight hΦ₂ hcoe₂ u
  ext x <;> [exact (hp₁ x).1.trans (hp₂ x).1.symm; exact (hp₁ x).2.trans (hp₂ x).2.symm]

/-- Every quasi-nonexpansive map $\Phi : (H, d_H) \to (Q(X), D)$ satisfying
$\Phi(\iota(x)) = e(x)$ coincides with `Metric.QuasiMetricEquiv.ofIsQHyperconvexTightExtension`. -/
theorem eq_ofIsQHyperconvexTightExtension_of_isQuasiNonexpansive
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι)
    {Φ : H → QuasiHyperconvexHull d} (hΦ : IsQuasiNonexpansive dH (hullDist d) Φ)
    (hcoe : ∀ x : X, Φ (ι x) = hullEmbedding d x) :
    Φ = QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight :=
  eq_of_isQuasiNonexpansive_comp_eq_hullEmbedding htight hΦ
    (IsQuasiMetricEmbedding.isQuasiNonexpansive
      (QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight).isQuasiMetricEmbedding)
    hcoe (QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe hhyp htight)

/-- Unique existence of a `Metric.QuasiMetricEquiv` between a $q$-hyperconvex tight extension
$(H, d_H, \iota)$ of $(X, d)$ and `(QuasiHyperconvexHull d, hullDist d)` intertwining $\iota$ and
`Metric.hullEmbedding d`. -/
theorem existsUnique_quasiMetricEquiv_of_isQHyperconvexTightExtension
    {X : Type u} {H : Type v} [Nonempty X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    {dH : H → H → ℝ} [IsT0QuasiMetric dH] {ι : X → H}
    (hhyp : IsQHyperconvex dH) (htight : IsTightExtension d dH ι) :
    ∃! Φ : QuasiMetricEquiv dH (hullDist d), ∀ x : X, Φ (ι x) = hullEmbedding d x := by
  refine ⟨QuasiMetricEquiv.ofIsQHyperconvexTightExtension hhyp htight,
    QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe hhyp htight, fun Φ' hΦ' ↦ ?_⟩
  exact QuasiMetricEquiv.ext (congrFun (eq_ofIsQHyperconvexTightExtension_of_isQuasiNonexpansive
    hhyp htight Φ'.isQuasiMetricEmbedding.isQuasiNonexpansive hΦ'))

end HullTheorems

/-! ### Positive and Negative $q$-Hyperconvexity and Tight-Hull Witnesses -/

section Witnesses

/-- Positive witness: the canonical upper quasi-metric line $(\mathbb{R}, u)$ is
$q$-hyperconvex. -/
theorem isQHyperconvex_upperQuasiMetric : IsQHyperconvex upperQuasiMetric := by
  intro I x r s hr hs hcompat
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have hle : ∀ i j : I, x j - s j ≤ x i + r i := fun i j ↦ by
      have h := hcompat i j; rw [upperQuasiMetric_apply] at h; linarith [le_max_left (x j - x i) 0]
    have hbdd : BddAbove (Set.range fun j : I ↦ x j - s j) :=
      ⟨x i₀ + r i₀, Set.forall_mem_range.mpr (hle i₀)⟩
    let w : ℝ := ⨆ j : I, (x j - s j)
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall,
      upperQuasiMetric_apply, upperQuasiMetric_apply]
    have h1 : w ≤ x i + r i := by have : Nonempty I := ⟨i⟩; exact ciSup_le fun j ↦ hle i j
    have h2 : x i - s i ≤ w := le_ciSup hbdd i
    exact ⟨max_le (by linarith) (hr i), max_le (by linarith) (hs i)⟩
  · exact ⟨0, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

/-- Negative witness: no nontrivial symmetric `MetricSpace` is $q$-hyperconvex. -/
theorem not_isQHyperconvex_dist {M : Type*} [MetricSpace M] [Nontrivial M] :
    ¬ IsQHyperconvex (dist : M → M → ℝ) := by
  intro hhyp
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne M
  let L : ℝ := dist x₁ x₂
  have hL : 0 < L := dist_pos.mpr hne
  let x : Bool → M := fun b ↦ if b then x₁ else x₂
  let r : Bool → ℝ := fun _ ↦ (2 / 3 : ℝ) * L
  let s : Bool → ℝ := fun _ ↦ (1 / 3 : ℝ) * L
  have hcompat : ∀ i j : Bool, dist (x i) (x j) ≤ r i + s j := fun i j ↦ by
    cases i <;> cases j <;> simp only [x, r, s, Bool.false_eq_true, ↓reduceIte]
    · simp only [dist_self]; linarith
    · rw [dist_comm]; change L ≤ (2 / 3 : ℝ) * L + (1 / 3 : ℝ) * L; linarith
    · change L ≤ (2 / 3 : ℝ) * L + (1 / 3 : ℝ) * L; linarith
    · simp only [dist_self]; linarith
  obtain ⟨w, hw⟩ := hhyp.iInter_nonempty x r s (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    hcompat
  have hw₁ := Set.mem_iInter.mp hw true
  have hw₂ := Set.mem_iInter.mp hw false
  rw [Set.mem_inter_iff, mem_closedBackwardBall] at hw₁ hw₂
  have h1 : dist x₁ w ≤ (1 / 3 : ℝ) * L := by simpa [x, s, dist_comm] using hw₁.2
  have h2 : dist w x₂ ≤ (1 / 3 : ℝ) * L := by simpa [x, s] using hw₂.2
  linarith [dist_triangle x₁ w x₂]

/-- Negative witness: Euclidean $(\mathbb{R}, \mathrm{dist})$ is not $q$-hyperconvex. -/
theorem not_isQHyperconvex_dist_real : ¬ IsQHyperconvex (dist : ℝ → ℝ → ℝ) :=
  not_isQHyperconvex_dist

/-- Concrete non-degenerate tight extension: $(\mathbb{R}, u)$ is a tight extension of
$(\mathbb{Z}, u_{\mathbb{Z}})$ along `Int.cast : ℤ → ℝ`. -/
theorem isTightExtension_upperQuasiMetric_int :
    IsTightExtension upperQuasiMetricInt upperQuasiMetric (Int.cast : ℤ → ℝ) := by
  refine ⟨fun _ _ ↦ rfl, fun δ hδ hle heq ↦ ?_⟩
  funext s t
  refine le_antisymm (hle s t) ?_
  rcases le_or_gt t s with hts | hst
  · have hu : upperQuasiMetric s t = 0 := by
      rw [upperQuasiMetric_apply]; exact max_eq_right (by linarith)
    exact hu ▸ hδ.isPremetric.nonneg s t
  · let m : ℤ := ⌊s⌋
    let n : ℤ := ⌈t⌉
    have hm : (m : ℝ) ≤ s := Int.floor_le s
    have hn : t ≤ (n : ℝ) := Int.le_ceil t
    have hmn : (n : ℝ) - (m : ℝ) = δ (m : ℝ) (n : ℝ) := by
      rw [heq m n, upperQuasiMetric_apply, max_eq_left (by linarith)]
    have hms : δ (m : ℝ) s ≤ s - (m : ℝ) := by
      have h := hle (m : ℝ) s; rwa [upperQuasiMetric_apply, max_eq_left (by linarith)] at h
    have htn : δ t (n : ℝ) ≤ (n : ℝ) - t := by
      have h := hle t (n : ℝ); rwa [upperQuasiMetric_apply, max_eq_left (by linarith)] at h
    have htri : δ (m : ℝ) (n : ℝ) ≤ δ (m : ℝ) s + δ s t + δ t (n : ℝ) := by
      linarith [hδ.triangle (m : ℝ) s (n : ℝ), hδ.triangle s t (n : ℝ)]
    rw [upperQuasiMetric_apply, max_eq_left (by linarith)]
    linarith

/-- Concrete non-degenerate hull identification: `Metric.QuasiMetricEquiv` identifying
$(\mathbb{R}, u)$ with the minimal-pair $q$-hyperconvex hull $Q(\mathbb{Z}, u_{\mathbb{Z}})$. -/
@[expose]
noncomputable def hullEquivUpperQuasiMetricInt :
    QuasiMetricEquiv upperQuasiMetric (hullDist upperQuasiMetricInt) :=
  QuasiMetricEquiv.ofIsQHyperconvexTightExtension
    isQHyperconvex_upperQuasiMetric isTightExtension_upperQuasiMetric_int

end Witnesses

end PaperLib.Metric

end
