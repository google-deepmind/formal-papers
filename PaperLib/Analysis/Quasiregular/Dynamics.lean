module

public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Quasiregular Iteration: Conformal Capacity Zero, Julia and Quasi-Fatou Sets

This module develops the foundational conformal-capacity and topological dynamics framework for
iterated mappings $f : \mathbb{R}^n \to \mathbb{R}^n$ ($n \ge 2$) following Bergweiler–Nicks
(*Foundations for an iteration theory of entire quasiregular maps*, Israel J. Math. 201 (2014))
and Nicks–Sixsmith (*Hollow quasi-Fatou components of quasiregular maps*, Math. Proc. Camb.
Philos. Soc. 162 (2017)).

We formalize sets of conformal capacity zero `MeasureTheory.IsConformalCapacityZero` via
`MeasureTheory.conformalModulusExt` of condenser curve families, prove empty, monotonicity,
singleton, countable-union, compact-exhaustion, and nonempty-interior criteria, define the
blowing-up Julia set `Dynamics.blowupJuliaSet` and its complementary quasi-Fatou set
`Dynamics.quasiFatouSet`, establish topological openness/closedness, continuous backward invariance
and open-map forward invariance of `Dynamics.quasiFatouSet`, and introduce hollow, full,
boundary-component, and wandering-component predicates bridged to `TauCeti.filledHull` and
`TauCeti.frontier_connectedComponentIn_subset_compl`.

## Main declarations

- `MeasureTheory.IsConformalCapacityZero`: conformal capacity zero in $\mathbb{R}^n$ via vanishing
  of condenser curve-family moduli `MeasureTheory.conformalModulusExt`.
- `MeasureTheory.isConformalCapacityZero_empty`, `MeasureTheory.isConformalCapacityZero_singleton`,
  `MeasureTheory.isConformalCapacityZero_iUnion`,
  `MeasureTheory.isConformalCapacityZero_of_countable`,
  `MeasureTheory.isConformalCapacityZero_iff_forall_isCompact`,
  `MeasureTheory.not_isConformalCapacityZero_of_ball_subset`,
  `MeasureTheory.not_isConformalCapacityZero_of_nonempty_interior`: capacity-zero calculus, compact
  characterization, and positive-capacity ball/interior obstructions.
- `Dynamics.blowupJuliaSet`, `Dynamics.quasiFatouSet`, `Dynamics.quasiFatouComponent`,
  `Dynamics.IsQuasiFatouComponent`: the blowing-up Julia set $J(f)$, the quasi-Fatou set $QF(f)$,
  and quasi-Fatou components.
- `Dynamics.isClosed_blowupJuliaSet`, `Dynamics.isOpen_quasiFatouSet`,
  `Continuous.preimage_quasiFatouSet_subset`, `IsOpenMap.image_quasiFatouSet_subset`,
  `Dynamics.complete_invariance_quasiFatouSet`: openness, Julia blow-up and quasi-Fatou trapping
  criteria, and complete invariance.
- `Dynamics.IsHollow`, `Dynamics.IsFull`, `Dynamics.IsBoundaryComponent`,
  `Dynamics.IsWanderingComponent`, `Dynamics.isHollow_iff_filledHull_sdiff_nonempty`,
  `Dynamics.isHollow_of_subset_sphere_of_notMem_ball`,
  `Dynamics.isBoundaryComponent_of_subset_frontier_of_connectedComponentIn`: hollowness, filled-hull
  equivalence, spherical separation, boundary components, and wandering domains.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

section ConformalCapacityZero

/-- A subset $E \subseteq \mathbb{R}^n$ has **conformal capacity zero** if for every open ball
$B(x_0, r)$ ($r > 0$), every subset $K \subseteq E \cap B(x_0, r)$ satisfies
$M_n(\Gamma(K, S(x_0, r), B(x_0, r))) = 0$. -/
def IsConformalCapacityZero {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ E ∩ ball x₀ r →
      conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = 0

/-- Definitional equation for `MeasureTheory.IsConformalCapacityZero`. -/
lemma isConformalCapacityZero_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    IsConformalCapacityZero E =
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ E ∩ ball x₀ r →
          conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = 0 := rfl

/-- Characterization of `MeasureTheory.IsConformalCapacityZero`. -/
@[simp, grind =]
lemma isConformalCapacityZero_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} :
    IsConformalCapacityZero E ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ E ∩ ball x₀ r →
          conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = 0 := Iff.rfl

private lemma conformalModulusExt_connectingCurves_empty {n : ℕ} (hn : 0 < n)
    (F D : Set (EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n (connectingCurves ∅ F D) = 0 := by
  have hfam : connectingCurves (∅ : Set (EuclideanSpace ℝ (Fin n))) F D = ∅ := by
    ext γ; simp
  rw [hfam, conformalModulusExt_def, conformalPModulusExt_def,
    curvePModulus_empty volume (Nat.cast_pos.mpr hn)]

/-- For $n \ge 1$, the empty set has conformal capacity zero. -/
theorem isConformalCapacityZero_empty {n : ℕ} (hn : 0 < n) :
    IsConformalCapacityZero (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x₀ r _ K hK
  rw [empty_inter, subset_empty_iff] at hK
  subst hK
  exact conformalModulusExt_connectingCurves_empty hn (sphere x₀ r) (ball x₀ r)

/-- Conformal capacity zero is downward closed under set inclusion. -/
theorem isConformalCapacityZero_mono {n : ℕ} {E F : Set (EuclideanSpace ℝ (Fin n))}
    (hEF : E ⊆ F) (hF : IsConformalCapacityZero F) : IsConformalCapacityZero E :=
  fun x₀ r hr K hKsub ↦ hF x₀ r hr K (hKsub.trans (inter_subset_inter_left _ hEF))

private lemma conformalModulusExt_subset_ball_le_ball {n : ℕ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {r s : ℝ} (hs : 0 < s)
    (hsub : ball y s ⊆ ball x₀ r) (K : Set (EuclideanSpace ℝ (Fin n))) (hKy : K ⊆ ball y s) :
    conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) ≤
      conformalModulusExt n (connectingCurves K (sphere y s) (ball y s)) := by
  refine conformalModulusExt_le_of_minorized ?_
  have hdisj : Disjoint (sphere x₀ r) (ball y s) := by
    rw [disjoint_left]
    intro z hzS hzB
    exact (mem_sphere.mp hzS).not_lt (mem_ball.mp (hsub hzB))
  have hent := curveFamilyMinorized_connectingCurves_exit (E := K)
    (F := sphere x₀ r) (D := ball x₀ r) (A := ball y s) isOpen_ball hKy hdisj
  refine hent.trans (curveFamilyMinorized_of_subset ?_)
  refine connectingCurves_mono Subset.rfl ?_ inter_subset_left
  rcases eq_or_ne n 0 with rfl | hn
  · intro z hz
    have heq : z = y := Subsingleton.elim z y
    subst heq
    have hmem : z ∈ interior (ball z s) := by rw [isOpen_ball.interior_eq]; exact mem_ball_self hs
    exact False.elim (hz.2 hmem)
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using Nat.pos_of_ne_zero hn)
    rw [frontier_ball y hs.ne']

/-- For $n \ge 2$, every singleton in $\mathbb{R}^n$ has conformal capacity zero. -/
theorem isConformalCapacityZero_singleton {n : ℕ} (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    IsConformalCapacityZero ({y} : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn0 : 0 < n := Nat.zero_lt_two.trans_le hn
  intro x₀ r _ K hK
  rcases K.eq_empty_or_nonempty with rfl | ⟨z, hzK⟩
  · exact conformalModulusExt_connectingCurves_empty hn0 (sphere x₀ r) (ball x₀ r)
  · have hz_eq : z = y := mem_singleton_iff.mp (hK hzK).1
    subst hz_eq
    have hyB : z ∈ ball x₀ r := (hK hzK).2
    have hKsub : K ⊆ {z} := hK.trans inter_subset_left
    obtain ⟨s, hs, hsB⟩ := Metric.isOpen_iff.mp isOpen_ball z hyB
    rw [← nonpos_iff_eq_zero]
    calc conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r))
        ≤ conformalModulusExt n (connectingCurves {z} (sphere x₀ r) (ball x₀ r)) :=
          conformalModulusExt_mono (connectingCurves_mono hKsub Subset.rfl Subset.rfl)
      _ ≤ conformalModulusExt n (connectingCurves {z} (sphere z s) (ball z s)) :=
          conformalModulusExt_subset_ball_le_ball hs hsB {z}
            (singleton_subset_iff.mpr (mem_ball_self hs))
      _ = 0 := conformalModulusExt_puncturedBall hn z hs

private lemma connectingCurves_iUnion_left {X : Type*} [TopologicalSpace X]
    (E : ℕ → Set X) (F D : Set X) :
    connectingCurves (⋃ k, E k) F D = ⋃ k, connectingCurves (E k) F D := by
  ext γ
  simp only [mem_connectingCurves_iff, mem_iUnion]
  exact ⟨fun ⟨hc, ⟨k, h0⟩, h1, hi⟩ ↦ ⟨k, hc, h0, h1, hi⟩,
    fun ⟨k, hc, h0, h1, hi⟩ ↦ ⟨hc, ⟨k, h0⟩, h1, hi⟩⟩

/-- For $n \ge 1$, countable unions of sets of conformal capacity zero have conformal capacity
zero. -/
theorem isConformalCapacityZero_iUnion {n : ℕ} (hn : 0 < n)
    (E : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hE : ∀ k, IsConformalCapacityZero (E k)) :
    IsConformalCapacityZero (⋃ k, E k) := by
  intro x₀ r hr K hKsub
  have hKeq : K = ⋃ k, (K ∩ E k) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := mem_iUnion.mp (hKsub hx).1; ⟨k, hx, hk⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hsub : connectingCurves K (sphere x₀ r) (ball x₀ r) =
      ⋃ k, connectingCurves (K ∩ E k) (sphere x₀ r) (ball x₀ r) := by
    conv_lhs => rw [hKeq, connectingCurves_iUnion_left]
  rw [← nonpos_iff_eq_zero, hsub]
  refine (conformalModulusExt_iUnion_le hn _).trans ?_
  have hzero : ∀ k, conformalModulusExt n
      (connectingCurves (K ∩ E k) (sphere x₀ r) (ball x₀ r)) = 0 := fun k ↦
    hE k x₀ r hr (K ∩ E k) (subset_inter inter_subset_right
      (inter_subset_left.trans (hKsub.trans inter_subset_right)))
  simp [hzero]

/-- For $n \ge 2$, every countable subset of $\mathbb{R}^n$ has conformal capacity zero. -/
theorem isConformalCapacityZero_of_countable {n : ℕ} (hn : 2 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : E.Countable) :
    IsConformalCapacityZero E := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact isConformalCapacityZero_empty (Nat.zero_lt_two.trans_le hn)
  · obtain ⟨f, rfl⟩ := hE.exists_eq_range hne
    rw [range_eq_iUnion]
    exact isConformalCapacityZero_iUnion (Nat.zero_lt_two.trans_le hn) _ fun k ↦
      isConformalCapacityZero_singleton hn (f k)

/-- Exhaustion equivalence for `MeasureTheory.IsConformalCapacityZero`: for $n \ge 1$,
$E \subseteq \mathbb{R}^n$ has conformal capacity zero if and only if for every open ball
$B(x_0, r)$ ($r > 0$) and every $K \subseteq E \cap B(x_0, r)$ lying inside a compact subset of
$B(x_0, r)$, $M_n(\Gamma(K, S(x_0, r), B(x_0, r))) = 0$. -/
theorem isConformalCapacityZero_iff_forall_isCompact {n : ℕ} (hn : 0 < n)
    {E : Set (EuclideanSpace ℝ (Fin n))} :
    IsConformalCapacityZero E ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ ball x₀ r →
          ∀ K ⊆ E ∩ L,
            conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = 0 := by
  refine ⟨fun hE x₀ r hr L _ hL K hK ↦
    hE x₀ r hr K (hK.trans (inter_subset_inter_right _ hL)), fun h x₀ r hr K hK ↦ ?_⟩
  let rSeq : ℕ → ℝ := fun k ↦ r * (1 - (2 : ℝ)⁻¹ ^ (k + 1))
  have hr_lt : ∀ k, rSeq k < r := fun k ↦
    mul_lt_of_lt_one_right hr (sub_lt_self 1 (by positivity))
  have hKeq : K = ⋃ k : ℕ, (K ∩ closedBall x₀ (rSeq k)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hlt : dist x x₀ < r := mem_ball.mp (hK hx).2
    have hpos : 0 < (r - dist x x₀) / r := div_pos (sub_pos.mpr hlt) hr
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨k, hx, ?_⟩
    have hk' : (2 : ℝ)⁻¹ ^ (k + 1) < (r - dist x x₀) / r :=
      (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)).trans hk
    have hmul := (lt_div_iff₀ hr).mp hk'
    dsimp [rSeq]
    nlinarith
  have hsub : connectingCurves K (sphere x₀ r) (ball x₀ r) =
      ⋃ k, connectingCurves (K ∩ closedBall x₀ (rSeq k)) (sphere x₀ r) (ball x₀ r) := by
    conv_lhs => rw [hKeq, connectingCurves_iUnion_left]
  rw [← nonpos_iff_eq_zero, hsub]
  refine (conformalModulusExt_iUnion_le hn _).trans ?_
  have hzero : ∀ k, conformalModulusExt n
      (connectingCurves (K ∩ closedBall x₀ (rSeq k)) (sphere x₀ r) (ball x₀ r)) = 0 := fun k ↦
    h x₀ r hr (closedBall x₀ (rSeq k)) (isCompact_closedBall x₀ (rSeq k))
      (closedBall_subset_ball (hr_lt k)) (K ∩ closedBall x₀ (rSeq k))
      (subset_inter (inter_subset_left.trans (hK.trans inter_subset_left)) inter_subset_right)
  simp [hzero]

/-- If $E \subseteq \mathbb{R}^n$ ($n \ge 2$) contains an open ball $B(x_0, r)$ ($r > 0$), then $E$
does not have conformal capacity zero. -/
theorem not_isConformalCapacityZero_of_ball_subset {n : ℕ} (hn : 2 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ r ⊆ E) : ¬ IsConformalCapacityZero E := by
  intro hcap
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : closedBall x₀ (r / 2) ⊆ E ∩ ball x₀ r := fun x hx ↦ by
    have hxb : x ∈ ball x₀ r := closedBall_subset_ball (by linarith) hx
    exact ⟨hball hxb, hxb⟩
  have hzero := hcap x₀ r hr (closedBall x₀ (r / 2)) hsub
  rw [conformalModulusExt_ballCondenser hn x₀ hr2 (by linarith)] at hzero
  have hdiv : 1 < r / (r / 2) := by
    rw [lt_div_iff₀ hr2]; linarith
  have hpos : 0 < unitSphereArea n / Real.log (r / (r / 2)) ^ (n - 1) :=
    div_pos (unitSphereArea_pos (Nat.zero_lt_two.trans_le hn))
      (pow_pos (Real.log_pos hdiv) (n - 1))
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero

/-- If $E \subseteq \mathbb{R}^n$ ($n \ge 2$) has nonempty interior, then $E$ does not have
conformal capacity zero. -/
theorem not_isConformalCapacityZero_of_nonempty_interior {n : ℕ} (hn : 2 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hint : (interior E).Nonempty) :
    ¬ IsConformalCapacityZero E := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  exact not_isConformalCapacityZero_of_ball_subset hn hr (hball.trans interior_subset)

/-- Auxiliary ball-excision estimate: cutting a small ball $B(y, \delta)$ out of $K \subseteq
B(x_0, r)$ decreases the condenser modulus to $S(x_0, r)$ by at most the modulus of an enclosing
spherical ring around $y$. -/
private lemma conformalModulusExt_sdiff_ball_add_le {n : ℕ} (hn : 2 ≤ n)
    {x₀ y : EuclideanSpace ℝ (Fin n)} {r δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ)
    (hρ_ball : ball y ρ ⊆ ball x₀ r) (K : Set (EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) ≤
      conformalModulusExt n (connectingCurves (K \ ball y δ) (sphere x₀ r) (ball x₀ r)) +
        ENNReal.ofReal (unitSphereArea n / Real.log (ρ / δ) ^ (n - 1)) := by
  have hn0 : 0 < n := Nat.zero_lt_two.trans_le hn
  let Γ : ℕ → Set (ℝ → EuclideanSpace ℝ (Fin n)) := fun k ↦
    if k = 0 then connectingCurves (K \ ball y δ) (sphere x₀ r) (ball x₀ r)
    else if k = 1 then connectingCurves (closedBall y δ) (sphere x₀ r) (ball x₀ r)
    else ∅
  have hcov : connectingCurves K (sphere x₀ r) (ball x₀ r) ⊆ ⋃ k : ℕ, Γ k := by
    intro γ hγ
    rw [mem_connectingCurves_iff] at hγ
    by_cases hzb : γ 0 ∈ ball y δ
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      change γ ∈ connectingCurves (closedBall y δ) (sphere x₀ r) (ball x₀ r)
      exact ⟨hγ.1, ball_subset_closedBall hzb, hγ.2.2⟩
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      change γ ∈ connectingCurves (K \ ball y δ) (sphere x₀ r) (ball x₀ r)
      exact ⟨hγ.1, ⟨hγ.2.1, hzb⟩, hγ.2.2⟩
  have hle_sum : conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) ≤
      conformalModulusExt n (connectingCurves (K \ ball y δ) (sphere x₀ r) (ball x₀ r)) +
        conformalModulusExt n (connectingCurves (closedBall y δ) (sphere x₀ r) (ball x₀ r)) := by
    refine (conformalModulusExt_mono hcov).trans ?_
    refine (conformalModulusExt_iUnion_le hn0 Γ).trans_eq ?_
    have hsupp : ∀ k ∉ ({0, 1} : Finset ℕ), conformalModulusExt n (Γ k) = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hΓk : Γ k = ∅ := by simp [Γ, hk.1, hk.2]
      rw [hΓk]
      exact (conformalModulusExt_def n ∅).trans
        ((conformalPModulusExt_def n (n : ℝ) ∅).trans
          (curvePModulus_empty volume (Nat.cast_pos.mpr hn0)))
    rw [tsum_eq_sum hsupp, Finset.sum_pair zero_ne_one]
    rfl
  have hring : conformalModulusExt n (connectingCurves (closedBall y δ) (sphere x₀ r) (ball x₀ r)) ≤
      ENNReal.ofReal (unitSphereArea n / Real.log (ρ / δ) ^ (n - 1)) := by
    rw [← conformalModulusExt_ballCondenser hn y hδ hδρ]
    exact conformalModulusExt_subset_ball_le_ball (hδ.trans hδρ) hρ_ball (closedBall y δ)
      (closedBall_subset_ball hδρ)
  exact hle_sum.trans (add_le_add_right hring _)

/-- If $E \subseteq \mathbb{R}^n$ ($n \ge 2$) does not have conformal capacity zero, then for every
point $y \in \mathbb{R}^n$ there exists $\delta > 0$ such that $E \setminus B(y, \delta)$ still
does not have conformal capacity zero. -/
protected theorem exists_ball_sdiff_not_isConformalCapacityZero {n : ℕ} (hn : 2 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : ¬ IsConformalCapacityZero E)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ δ > 0, ¬ IsConformalCapacityZero (E \ ball y δ) := by
  have hn0 : 0 < n := Nat.zero_lt_two.trans_le hn
  rw [isConformalCapacityZero_iff_forall_isCompact hn0] at hE
  push Not at hE
  obtain ⟨x₀, r, hr, L, hL, hL_ball, K, hK_EL, hne0⟩ := hE
  have hpos : 0 < conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) :=
    pos_iff_ne_zero.mpr hne0
  by_cases hy : y ∈ ball x₀ r
  · obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
    by_cases htop : conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = ⊤
    · refine ⟨ρ / 2, half_pos hρ, fun hcap ↦ ?_⟩
      have hring_lt : ENNReal.ofReal (unitSphereArea n / Real.log (ρ / (ρ / 2)) ^ (n - 1)) < ⊤ :=
        ENNReal.ofReal_lt_top
      have hle := conformalModulusExt_sdiff_ball_add_le hn (half_pos hρ) (by linarith) hρ_ball K
      have hzero : conformalModulusExt n
          (connectingCurves (K \ ball y (ρ / 2)) (sphere x₀ r) (ball x₀ r)) = 0 :=
        hcap x₀ r hr (K \ ball y (ρ / 2))
          (fun z hz ↦ ⟨⟨(hK_EL hz.1).1, hz.2⟩, hL_ball (hK_EL hz.1).2⟩)
      rw [htop, hzero, zero_add, top_le_iff] at hle
      exact hring_lt.ne hle
    · set M := conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r))
      have hM_real : 0 < M.toReal := ENNReal.toReal_pos hpos.ne' htop
      let B : ℝ := max 1 (unitSphereArea n / (M.toReal / 2) + 1)
      have hB_pos : 0 < B := lt_max_of_lt_left zero_lt_one
      let δ : ℝ := ρ * Real.exp (-B)
      have hδ_pos : 0 < δ := mul_pos hρ (Real.exp_pos _)
      have hδ_lt : δ < ρ := mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.mpr (by linarith))
      have hlog_eq : Real.log (ρ / δ) = B := by
        have hdiv : ρ / δ = Real.exp B := by
          dsimp [δ]; rw [div_mul_eq_div_div, div_self hρ.ne', one_div, ← Real.exp_neg, neg_neg]
        rw [hdiv, Real.log_exp]
      have hring_le : ENNReal.ofReal (unitSphereArea n / Real.log (ρ / δ) ^ (n - 1)) ≤
          ENNReal.ofReal (M.toReal / 2) := by
        rw [hlog_eq]
        have hB_pow : B ≤ B ^ (n - 1) := le_self_pow₀ (le_max_left _ _) (by omega)
        have h1 : unitSphereArea n / B ^ (n - 1) ≤ unitSphereArea n / B :=
          div_le_div_of_nonneg_left (unitSphereArea_nonneg n) hB_pos hB_pow
        have h2 : unitSphereArea n / B ≤ M.toReal / 2 := by
          rw [div_le_iff₀ hB_pos]
          have hB_gt : unitSphereArea n / (M.toReal / 2) < B :=
            lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
          linarith [(div_lt_iff₀ (half_pos hM_real)).mp hB_gt]
        exact ENNReal.ofReal_le_ofReal (h1.trans h2)
      refine ⟨δ, hδ_pos, fun hcap ↦ ?_⟩
      have hle := conformalModulusExt_sdiff_ball_add_le hn hδ_pos hδ_lt hρ_ball K
      have hzero : conformalModulusExt n
          (connectingCurves (K \ ball y δ) (sphere x₀ r) (ball x₀ r)) = 0 :=
        hcap x₀ r hr (K \ ball y δ)
          (fun z hz ↦ ⟨⟨(hK_EL hz.1).1, hz.2⟩, hL_ball (hK_EL hz.1).2⟩)
      rw [hzero, zero_add] at hle
      have hM_real_le : M.toReal ≤ M.toReal / 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hring_le)
        rwa [ENNReal.toReal_ofReal (half_pos hM_real).le] at h
      linarith
  · have hy_compl : ({y} : Set (EuclideanSpace ℝ (Fin n))) ⊆ Lᶜ :=
      singleton_subset_iff.mpr fun hyL ↦ hy (hL_ball hyL)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      isCompact_singleton.exists_thickening_subset_open hL.isClosed.isOpen_compl hy_compl
    rw [thickening_singleton] at hδ_sub
    refine ⟨δ, hδ_pos, fun hcap ↦ ?_⟩
    have hdisj : Disjoint K (ball y δ) :=
      disjoint_left.mpr fun z hzK hzB ↦ hδ_sub hzB (hK_EL hzK).2
    have hzero : conformalModulusExt n (connectingCurves K (sphere x₀ r) (ball x₀ r)) = 0 := by
      rw [← hdisj.sdiff_eq_left]
      exact hcap x₀ r hr (K \ ball y δ)
        (fun z hz ↦ ⟨⟨(hK_EL hz.1).1, hz.2⟩, hL_ball (hK_EL hz.1).2⟩)
    exact hpos.ne' hzero

end ConformalCapacityZero

end MeasureTheory

namespace Dynamics

open MeasureTheory

section BlowupJuliaAndQuasiFatou

/-- The **blowing-up Julia set** $J(f)$ of a self-map $f : \mathbb{R}^n \to \mathbb{R}^n$, defined
following Bergweiler–Nicks (2014) as the set of points $x \in \mathbb{R}^n$ such that for every open
neighborhood $U$ of $x$, the omitted forward-orbit set
$\mathbb{R}^n \setminus \bigcup_{k = 0}^\infty f^{[k + 1]}(U)$ has conformal capacity zero. -/
def blowupJuliaSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → x ∈ U →
    IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ)}

/-- Definitional equation for `Dynamics.blowupJuliaSet`. -/
lemma blowupJuliaSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    blowupJuliaSet f = {x | ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → x ∈ U →
      IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ)} := rfl

/-- Membership characterization for `Dynamics.blowupJuliaSet`. -/
@[simp, grind =] lemma mem_blowupJuliaSet_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ blowupJuliaSet f ↔ ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → x ∈ U →
      IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ) := Iff.rfl

/-- Filter-neighborhood characterization of `Dynamics.blowupJuliaSet`. -/
theorem mem_blowupJuliaSet_iff_nhds {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ blowupJuliaSet f ↔ ∀ U ∈ 𝓝 x, IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ) := by
  rw [mem_blowupJuliaSet_iff]
  refine ⟨fun hx U hU ↦ ?_, fun hx U hUo hxU ↦ hx U (hUo.mem_nhds hxU)⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  exact isConformalCapacityZero_mono
    (compl_subset_compl.mpr (iUnion_mono fun k ↦ image_mono hVU)) (hx V hVo hxV)

/-- The **quasi-Fatou set** $QF(f) = \mathbb{R}^n \setminus J(f)$ of a self-map
$f : \mathbb{R}^n \to \mathbb{R}^n$. -/
def quasiFatouSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := (blowupJuliaSet f)ᶜ

/-- Definitional equation for `Dynamics.quasiFatouSet`. -/
lemma quasiFatouSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    quasiFatouSet f = (blowupJuliaSet f)ᶜ := rfl

/-- Membership characterization for `Dynamics.quasiFatouSet`. -/
@[simp, grind =] lemma mem_quasiFatouSet_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ quasiFatouSet f ↔ x ∉ blowupJuliaSet f := Iff.rfl

/-- Neighborhood-witness characterization of `Dynamics.quasiFatouSet`. -/
theorem mem_quasiFatouSet_iff_nhds {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ quasiFatouSet f ↔
      ∃ U ∈ 𝓝 x, ¬ IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ) := by
  rw [mem_quasiFatouSet_iff, mem_blowupJuliaSet_iff_nhds]; push Not; rfl

/-- The complement of `Dynamics.blowupJuliaSet` is `Dynamics.quasiFatouSet`. -/
@[simp] theorem compl_blowupJuliaSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (blowupJuliaSet f)ᶜ = quasiFatouSet f := rfl

/-- The complement of `Dynamics.quasiFatouSet` is `Dynamics.blowupJuliaSet`. -/
@[simp] theorem compl_quasiFatouSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (quasiFatouSet f)ᶜ = blowupJuliaSet f := compl_compl (blowupJuliaSet f)

/-- The connected component of `Dynamics.quasiFatouSet f` containing $x$. -/
noncomputable def quasiFatouComponent {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn (quasiFatouSet f) x

/-- Definitional equation for `Dynamics.quasiFatouComponent`. -/
lemma quasiFatouComponent_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    quasiFatouComponent f x = connectedComponentIn (quasiFatouSet f) x := rfl

/-- A subset $\Omega \subseteq \mathbb{R}^n$ is a **quasi-Fatou component** of $f$ if it is the
connected component in `Dynamics.quasiFatouSet f` of some point $x \in QF(f)$. -/
def IsQuasiFatouComponent {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ x ∈ quasiFatouSet f, Ω = quasiFatouComponent f x

/-- Definitional equation for `Dynamics.IsQuasiFatouComponent`. -/
lemma isQuasiFatouComponent_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiFatouComponent f Ω = (∃ x ∈ quasiFatouSet f, Ω = quasiFatouComponent f x) := rfl

/-- Characterization of `Dynamics.IsQuasiFatouComponent`. -/
@[simp, grind =] lemma isQuasiFatouComponent_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiFatouComponent f Ω ↔ ∃ x ∈ quasiFatouSet f, Ω = quasiFatouComponent f x := Iff.rfl

/-- The quasi-Fatou set $QF(f)$ is open in $\mathbb{R}^n$. -/
theorem isOpen_quasiFatouSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsOpen (quasiFatouSet f) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_quasiFatouSet_iff, mem_blowupJuliaSet_iff] at hx
  push Not at hx
  obtain ⟨U, hUo, hxU, hncap⟩ := hx
  exact ⟨U, fun y hyU hJ ↦ hncap (hJ U hUo hyU), hUo, hxU⟩

/-- The blowing-up Julia set $J(f)$ is closed in $\mathbb{R}^n$. -/
theorem isClosed_blowupJuliaSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsClosed (blowupJuliaSet f) :=
  compl_quasiFatouSet f ▸ (isOpen_quasiFatouSet f).isClosed_compl

/-- The quasi-Fatou set $QF(f)$ and blowing-up Julia set $J(f)$ are disjoint. -/
theorem disjoint_quasiFatouSet_blowupJuliaSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Disjoint (quasiFatouSet f) (blowupJuliaSet f) := disjoint_compl_left

/-- The quasi-Fatou set $QF(f)$ and blowing-up Julia set $J(f)$ partition $\mathbb{R}^n$. -/
@[simp] theorem quasiFatouSet_union_blowupJuliaSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    quasiFatouSet f ∪ blowupJuliaSet f = univ := compl_union_self (blowupJuliaSet f)

/-- Every `Dynamics.quasiFatouComponent` is contained in `Dynamics.quasiFatouSet`. -/
theorem quasiFatouComponent_subset_quasiFatouSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    quasiFatouComponent f x ⊆ quasiFatouSet f := connectedComponentIn_subset (quasiFatouSet f) x

/-- Every `Dynamics.quasiFatouComponent` is open in $\mathbb{R}^n$. -/
theorem isOpen_quasiFatouComponent {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    IsOpen (quasiFatouComponent f x) := (isOpen_quasiFatouSet f).connectedComponentIn

/-- **Full blow-up Julia criterion**: for $n \ge 1$, if the forward images of every neighborhood of
$x$ cover all of $\mathbb{R}^n$, then $x \in J(f)$. -/
theorem mem_blowupJuliaSet_of_forall_nhds_iUnion_eq_univ {n : ℕ} (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hblow : ∀ U ∈ 𝓝 x, (⋃ k : ℕ, f^[k + 1] '' U) = univ) :
    x ∈ blowupJuliaSet f := by
  rw [mem_blowupJuliaSet_iff_nhds]
  intro U hU
  rw [hblow U hU, compl_univ]
  exact isConformalCapacityZero_empty hn

/-- **Omitted-ball quasi-Fatou criterion**: for $n \ge 2$, if $x$ has a neighborhood $U$ whose
forward iterates $f^{[k + 1]}(U)$ all miss a fixed open ball $B(x_0, r)$ ($r > 0$), then
$x \in QF(f)$. -/
theorem mem_quasiFatouSet_of_nhds_disjoint_ball {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 x)
    (hdisj : ∀ k : ℕ, Disjoint (f^[k + 1] '' U) (ball x₀ r)) :
    x ∈ quasiFatouSet f := by
  rw [mem_quasiFatouSet_iff_nhds]
  refine ⟨U, hU, not_isConformalCapacityZero_of_ball_subset (x₀ := x₀) hn hr ?_⟩
  intro y hy
  simp only [mem_compl_iff, mem_iUnion]
  rintro ⟨k, hk⟩
  exact disjoint_left.mp (hdisj k) hk hy

/-- **Forward-invariant trapping quasi-Fatou criterion**: for $n \ge 2$, if $f$ maps $S$ into $S$
and $S$ omits an open ball $B(x_0, r)$ ($r > 0$), then $\mathrm{interior}(S) \subseteq QF(f)$. -/
theorem subset_quasiFatouSet_of_continuous_mapsTo {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hmaps : MapsTo f S S) (hdisj : Disjoint S (ball x₀ r)) :
    interior S ⊆ quasiFatouSet f := by
  have hiter : ∀ k : ℕ, MapsTo (f^[k + 1]) (interior S) S := fun k ↦ by
    have hS : MapsTo (f^[k + 1]) S S := hmaps.iterate (k + 1)
    exact fun y hy ↦ hS (interior_subset hy)
  intro x hx
  refine mem_quasiFatouSet_of_nhds_disjoint_ball (x₀ := x₀) hn hr (isOpen_interior.mem_nhds hx)
    fun k ↦ ?_
  exact disjoint_left.mpr fun y ⟨z, hz, hy⟩ hyB ↦
    disjoint_left.mp hdisj (hy ▸ hiter k hz) hyB

end BlowupJuliaAndQuasiFatou

end Dynamics

namespace Continuous

/-- **Backward invariance of the quasi-Fatou set** for any continuous self-map on $\mathbb{R}^n$
($n \ge 2$): $f^{-1}(QF(f)) \subseteq QF(f)$. -/
theorem preimage_quasiFatouSet_subset {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    f ⁻¹' Dynamics.quasiFatouSet f ⊆ Dynamics.quasiFatouSet f := by
  intro x hfx
  rw [mem_preimage, Dynamics.mem_quasiFatouSet_iff, Dynamics.mem_blowupJuliaSet_iff] at hfx
  push Not at hfx
  obtain ⟨V, hVo, hfxV, hncap⟩ := hfx
  obtain ⟨δ, hδ, hncap_δ⟩ := MeasureTheory.exists_ball_sdiff_not_isConformalCapacityZero hn hncap
    (f x)
  let V' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ ball (f x) δ
  have hV'_open : IsOpen V' := hVo.inter isOpen_ball
  have hfxV' : f x ∈ V' := ⟨hfxV, mem_ball_self hδ⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := f ⁻¹' V'
  have hU_open : IsOpen U := hV'_open.preimage hf
  have hxU : x ∈ U := hfxV'
  rw [Dynamics.mem_quasiFatouSet_iff]
  intro hJ
  have hcapU : MeasureTheory.IsConformalCapacityZero ((⋃ k : ℕ, f^[k + 1] '' U)ᶜ) :=
    (Dynamics.mem_blowupJuliaSet_iff.mp hJ) U hU_open hxU
  refine hncap_δ (MeasureTheory.isConformalCapacityZero_mono ?_ hcapU)
  intro z ⟨hz_compl, hz_ball⟩
  simp only [mem_compl_iff, mem_iUnion] at hz_compl ⊢
  rintro ⟨k, y, hyU, rfl⟩
  cases k with
  | zero =>
    exact hz_ball hyU.2
  | succ m =>
    apply hz_compl
    exact ⟨m, f y, hyU.1, Function.iterate_succ_apply f (m + 1) y⟩

/-- **Forward invariance of the blowing-up Julia set** for any continuous self-map on $\mathbb{R}^n$
($n \ge 2$): $f(J(f)) \subseteq J(f)$. -/
theorem mapsTo_blowupJuliaSet {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    MapsTo f (Dynamics.blowupJuliaSet f) (Dynamics.blowupJuliaSet f) := by
  intro x hx
  by_contra hfx
  exact (Dynamics.mem_quasiFatouSet_iff.mp
    (hf.preimage_quasiFatouSet_subset hn (Dynamics.mem_quasiFatouSet_iff.mpr hfx))) hx

end Continuous

namespace IsOpenMap

/-- **Backward invariance of the blowing-up Julia set** for an open map $f : \mathbb{R}^n \to
\mathbb{R}^n$: $f^{-1}(J(f)) \subseteq J(f)$. -/
theorem preimage_blowupJuliaSet_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hopen : IsOpenMap f) :
    f ⁻¹' Dynamics.blowupJuliaSet f ⊆ Dynamics.blowupJuliaSet f := by
  intro x hfx
  rw [mem_preimage] at hfx
  rw [Dynamics.mem_blowupJuliaSet_iff]
  intro U hUo hxU
  have hfU_open : IsOpen (f '' U) := hopen U hUo
  have hfx_mem : f x ∈ f '' U := mem_image_of_mem f hxU
  have hsub : (⋃ k : ℕ, f^[k + 1] '' U)ᶜ ⊆ (⋃ k : ℕ, f^[k + 1] '' (f '' U))ᶜ := by
    refine compl_subset_compl.mpr ?_
    intro z hz
    obtain ⟨k, w, ⟨y, hyU, rfl⟩, rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨k + 1, y, hyU, (Function.iterate_succ_apply f (k + 1) y).symm⟩
  exact MeasureTheory.isConformalCapacityZero_mono hsub
    ((Dynamics.mem_blowupJuliaSet_iff.mp hfx) (f '' U) hfU_open hfx_mem)

/-- **Forward invariance of the quasi-Fatou set** for an open map $f : \mathbb{R}^n \to
\mathbb{R}^n$: $f(QF(f)) \subseteq QF(f)$. -/
theorem image_quasiFatouSet_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hopen : IsOpenMap f) :
    f '' Dynamics.quasiFatouSet f ⊆ Dynamics.quasiFatouSet f := by
  rintro _ ⟨x, hx, rfl⟩ hfx
  exact (Dynamics.mem_quasiFatouSet_iff.mp hx) (hopen.preimage_blowupJuliaSet_subset hfx)

end IsOpenMap

namespace Dynamics

open MeasureTheory

section BlowupJuliaCompleteInvariance

/-- **Complete invariance of the quasi-Fatou set** for any continuous open self-map on
$\mathbb{R}^n$ ($n \ge 2$): $f^{-1}(QF(f)) = QF(f)$. -/
theorem complete_invariance_quasiFatouSet {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (hopen : IsOpenMap f) :
    f ⁻¹' quasiFatouSet f = quasiFatouSet f :=
  Subset.antisymm (hf.preimage_quasiFatouSet_subset hn)
    (image_subset_iff.mp hopen.image_quasiFatouSet_subset)

/-- **Complete invariance of the blowing-up Julia set** for any continuous open self-map on
$\mathbb{R}^n$ ($n \ge 2$): $f^{-1}(J(f)) = J(f)$. -/
theorem complete_invariance_blowupJuliaSet {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (hopen : IsOpenMap f) :
    f ⁻¹' blowupJuliaSet f = blowupJuliaSet f := by
  rw [← compl_quasiFatouSet, preimage_compl, complete_invariance_quasiFatouSet hn hf hopen,
    compl_quasiFatouSet]

end BlowupJuliaCompleteInvariance

section HollowFullAndComponents

/-- A subset $U$ of a topological space with a bornology is **hollow** if its complement $U^c$ has
at least one bounded connected component (Nicks–Sixsmith 2017). -/
def IsHollow {E : Type*} [TopologicalSpace E] [Bornology E] (U : Set E) : Prop :=
  ∃ x ∈ Uᶜ, Bornology.IsBounded (connectedComponentIn Uᶜ x)

/-- Definitional equation for `Dynamics.IsHollow`. -/
lemma isHollow_def {E : Type*} [TopologicalSpace E] [Bornology E] (U : Set E) :
    IsHollow U = (∃ x ∈ Uᶜ, Bornology.IsBounded (connectedComponentIn Uᶜ x)) := rfl

/-- Characterization of `Dynamics.IsHollow`. -/
@[simp, grind =]
lemma isHollow_iff {E : Type*} [TopologicalSpace E] [Bornology E] {U : Set E} :
    IsHollow U ↔ ∃ x ∈ Uᶜ, Bornology.IsBounded (connectedComponentIn Uᶜ x) := Iff.rfl

/-- A subset $U$ of a topological space with a bornology is **full** if no connected component of
its complement $U^c$ is bounded. -/
def IsFull {E : Type*} [TopologicalSpace E] [Bornology E] (U : Set E) : Prop :=
  ∀ x ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ x)

/-- Definitional equation for `Dynamics.IsFull`. -/
lemma isFull_def {E : Type*} [TopologicalSpace E] [Bornology E] (U : Set E) :
    IsFull U = (∀ x ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ x)) := rfl

/-- Characterization of `Dynamics.IsFull`. -/
@[simp, grind =]
lemma isFull_iff {E : Type*} [TopologicalSpace E] [Bornology E] {U : Set E} :
    IsFull U ↔ ∀ x ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ x) := Iff.rfl

/-- A set $U$ is full if and only if it is not hollow. -/
theorem isFull_iff_not_isHollow {E : Type*} [TopologicalSpace E] [Bornology E] {U : Set E} :
    IsFull U ↔ ¬ IsHollow U := by
  rw [isFull_iff, isHollow_iff]
  push Not
  rfl

/-- Bridge to `TauCeti.filledHull`: $U$ is hollow if and only if `TauCeti.filledHull U \ U` is
nonempty. -/
theorem isHollow_iff_filledHull_sdiff_nonempty {E : Type*} [TopologicalSpace E] [Bornology E]
    {U : Set E} :
    IsHollow U ↔ (TauCeti.filledHull U \ U).Nonempty := by
  rw [isHollow_iff]
  refine ⟨fun ⟨x, hxU, hbdd⟩ ↦ ⟨x, TauCeti.mem_filledHull_iff.mpr hbdd, hxU⟩,
    fun ⟨x, hxH, hxU⟩ ↦ ⟨x, hxU, TauCeti.mem_filledHull_iff.mp hxH⟩⟩

/-- Bridge to `TauCeti.filledHull`: $U$ is full if and only if `TauCeti.filledHull U = U`. -/
theorem isFull_iff_filledHull_eq {E : Type*} [TopologicalSpace E] [Bornology E] {U : Set E} :
    IsFull U ↔ TauCeti.filledHull U = U := by
  rw [isFull_iff_not_isHollow, isHollow_iff_filledHull_sdiff_nonempty, not_nonempty_iff_eq_empty,
    sdiff_eq_empty]
  exact ⟨fun h ↦ Subset.antisymm h TauCeti.subset_filledHull, fun h ↦ h.le⟩

/-- A subset $\Gamma \subseteq E$ is a **boundary component** of $\Omega \subseteq E$ if $\Gamma$ is
a connected component of `frontier Ω`. -/
def IsBoundaryComponent {E : Type*} [TopologicalSpace E] (Γ Ω : Set E) : Prop :=
  ∃ x ∈ frontier Ω, Γ = connectedComponentIn (frontier Ω) x

/-- Definitional equation for `Dynamics.IsBoundaryComponent`. -/
lemma isBoundaryComponent_def {E : Type*} [TopologicalSpace E] (Γ Ω : Set E) :
    IsBoundaryComponent Γ Ω = (∃ x ∈ frontier Ω, Γ = connectedComponentIn (frontier Ω) x) := rfl

/-- Characterization of `Dynamics.IsBoundaryComponent`. -/
@[simp, grind =]
lemma isBoundaryComponent_iff {E : Type*} [TopologicalSpace E] {Γ Ω : Set E} :
    IsBoundaryComponent Γ Ω ↔ ∃ x ∈ frontier Ω, Γ = connectedComponentIn (frontier Ω) x := Iff.rfl

/-- A subset $\Omega \subseteq X$ is a **wandering component** of $S \subseteq X$ under
$f : X \to X$ if $\Omega$ is a nonempty connected component of $S$ and for all distinct indices
$m \ne k$, the connected components in $S$ containing $f^{[m]}(\Omega)$ and $f^{[k]}(\Omega)$ are
disjoint. -/
def IsWanderingComponent {X : Type*} [TopologicalSpace X]
    (f : X → X) (S Ω : Set X) : Prop :=
  (∃ x ∈ S, Ω = connectedComponentIn S x) ∧
    ∀ m k : ℕ, m ≠ k →
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        Disjoint (connectedComponentIn S (f^[m] x)) (connectedComponentIn S (f^[k] y))

/-- Definitional equation for `Dynamics.IsWanderingComponent`. -/
lemma isWanderingComponent_def {X : Type*} [TopologicalSpace X]
    (f : X → X) (S Ω : Set X) :
    IsWanderingComponent f S Ω =
      ((∃ x ∈ S, Ω = connectedComponentIn S x) ∧
        ∀ m k : ℕ, m ≠ k →
          ∀ x ∈ Ω, ∀ y ∈ Ω,
            Disjoint (connectedComponentIn S (f^[m] x)) (connectedComponentIn S (f^[k] y))) := rfl

/-- Characterization of `Dynamics.IsWanderingComponent`. -/
@[simp, grind =]
lemma isWanderingComponent_iff {X : Type*} [TopologicalSpace X]
    {f : X → X} {S Ω : Set X} :
    IsWanderingComponent f S Ω ↔
      (∃ x ∈ S, Ω = connectedComponentIn S x) ∧
        ∀ m k : ℕ, m ≠ k →
          ∀ x ∈ Ω, ∀ y ∈ Ω,
            Disjoint (connectedComponentIn S (f^[m] x)) (connectedComponentIn S (f^[k] y)) :=
  Iff.rfl

/-- Spherical Jordan-type separation (inner component): in any seminormed group, if $x \in
B(x_0, s)$, then the connected component of $x$ in the complement of the sphere $S(x_0, s)$ lies
inside $B(x_0, s)$. -/
theorem connectedComponentIn_compl_sphere_subset_ball {E : Type*} [SeminormedAddCommGroup E]
    {x₀ x : E} {s : ℝ} (hx : x ∈ ball x₀ s) :
    connectedComponentIn (sphere x₀ s)ᶜ x ⊆ ball x₀ s := by
  intro y hy
  rw [mem_ball] at hx ⊢
  by_contra hge
  rw [not_lt] at hge
  have hxC : x ∈ connectedComponentIn (sphere x₀ s)ᶜ x :=
    mem_connectedComponentIn (mem_compl fun h ↦ hx.ne (mem_sphere.mp h))
  have hcont : ContinuousOn (fun z : E ↦ dist z x₀) (connectedComponentIn (sphere x₀ s)ᶜ x) :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨z, hzC, hzs⟩ := isPreconnected_connectedComponentIn.intermediate_value hxC hy hcont
    ⟨hx.le, hge⟩
  exact connectedComponentIn_subset (sphere x₀ s)ᶜ x hzC (mem_sphere.mpr hzs)

/-- Spherical Jordan-type separation (outer component): in any seminormed group, if
$s < \mathrm{dist}(y, x_0)$, then the connected component of $y$ in the complement of the sphere
$S(x_0, s)$ is disjoint from $\overline{B(x_0, s)}$. -/
theorem connectedComponentIn_compl_sphere_disjoint_ball {E : Type*} [SeminormedAddCommGroup E]
    {x₀ y : E} {s : ℝ} (hy : s < dist y x₀) :
    Disjoint (connectedComponentIn (sphere x₀ s)ᶜ y) (closedBall x₀ s) := by
  rw [disjoint_left]
  intro z hzC hzb
  rw [mem_closedBall] at hzb
  have hyC : y ∈ connectedComponentIn (sphere x₀ s)ᶜ y :=
    mem_connectedComponentIn (mem_compl fun h ↦ hy.ne' (mem_sphere.mp h))
  have hcont : ContinuousOn (fun w : E ↦ dist w x₀) (connectedComponentIn (sphere x₀ s)ᶜ y) :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨w, hwC, hws⟩ := isPreconnected_connectedComponentIn.intermediate_value hzC hyC hcont
    ⟨hzb, hy.le⟩
  exact connectedComponentIn_subset (sphere x₀ s)ᶜ y hwC (mem_sphere.mpr hws)

/-- If a sphere $S(x_0, s)$ lies outside $S \subseteq E$, $x \in B(x_0, s)$, and
$s < \mathrm{dist}(y, x_0)$, then the connected components of $x$ and $y$ in $S$ are disjoint. -/
theorem disjoint_connectedComponentIn_of_sphere_subset_compl {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} {x₀ x y : E} {s : ℝ} (hsphere : sphere x₀ s ⊆ Sᶜ) (hx : x ∈ ball x₀ s)
    (hy : s < dist y x₀) :
    Disjoint (connectedComponentIn S x) (connectedComponentIn S y) := by
  have hS : S ⊆ (sphere x₀ s)ᶜ := fun z hzS hzSp ↦ hsphere hzSp hzS
  have hsub_x : connectedComponentIn S x ⊆ ball x₀ s :=
    (connectedComponentIn_mono x hS).trans (connectedComponentIn_compl_sphere_subset_ball hx)
  have hdisj_y : Disjoint (connectedComponentIn S y) (closedBall x₀ s) :=
    (connectedComponentIn_compl_sphere_disjoint_ball hy).mono_left (connectedComponentIn_mono y hS)
  exact (hdisj_y.mono_right ball_subset_closedBall).symm.mono_left hsub_x

/-- **Spherical hollowness criterion**: if $U \subseteq E$ contains a sphere $S(x_0, s)$ and misses
at least one point $p \in B(x_0, s)$ inside that sphere, then $U$ is hollow. -/
theorem isHollow_of_subset_sphere_of_notMem_ball {E : Type*} [SeminormedAddCommGroup E]
    {U : Set E} {x₀ p : E} {s : ℝ} (hsphere : sphere x₀ s ⊆ U) (hp_ball : p ∈ ball x₀ s)
    (hpU : p ∉ U) :
    IsHollow U := by
  rw [isHollow_iff]
  refine ⟨p, hpU, (isBounded_ball (x := x₀) (r := s)).subset ?_⟩
  exact (connectedComponentIn_mono p (compl_subset_compl.mpr hsphere)).trans
    (connectedComponentIn_compl_sphere_subset_ball hp_ball)

/-- **Spherical boundedness criterion**: if a preconnected set $\Omega \subseteq E$ is disjoint from
$S(x_0, s)$ and meets $B(x_0, s)$, then $\Omega$ is bounded (and contained in $B(x_0, s)$). -/
theorem isBounded_of_disjoint_sphere_of_mem_ball {E : Type*} [SeminormedAddCommGroup E]
    {Ω : Set E} {x₀ x : E} {s : ℝ} (hΩ : IsPreconnected Ω) (hdisj : Disjoint Ω (sphere x₀ s))
    (hxΩ : x ∈ Ω) (hx_ball : x ∈ ball x₀ s) :
    Bornology.IsBounded Ω := by
  have hsub : Ω ⊆ connectedComponentIn (sphere x₀ s)ᶜ x :=
    hΩ.subset_connectedComponentIn hxΩ (disjoint_left.mp hdisj)
  exact (isBounded_ball (x := x₀) (r := s)).subset
    (hsub.trans (connectedComponentIn_compl_sphere_subset_ball hx_ball))

/-- If $\Gamma \subseteq \mathrm{frontier}(\Omega)$ is nonempty, `frontier Ω ⊆ J`, and $\Gamma$ is
a connected component of $J$, then $\Gamma$ is a boundary component of $\Omega$. -/
theorem isBoundaryComponent_of_subset_frontier_of_connectedComponentIn {E : Type*}
    [TopologicalSpace E] {Γ Ω J : Set E} {x : E} (hxΓ : x ∈ Γ) (hΓ_fr : Γ ⊆ frontier Ω)
    (hfr_J : frontier Ω ⊆ J) (hΓ_comp : Γ = connectedComponentIn J x) :
    IsBoundaryComponent Γ Ω := by
  have hx_fr : x ∈ frontier Ω := hΓ_fr hxΓ
  refine ⟨x, hx_fr, Subset.antisymm ?_ (connectedComponentIn_mono x hfr_J |>.trans hΓ_comp.symm.le)⟩
  have hpre : IsPreconnected Γ := hΓ_comp ▸ isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn hxΓ hΓ_fr

/-- By `TauCeti.frontier_connectedComponentIn_subset_compl`, the frontier of every quasi-Fatou
component lies inside the blowing-up Julia set $J(f)$. -/
theorem frontier_quasiFatouComponent_subset_blowupJuliaSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    frontier (quasiFatouComponent f x) ⊆ blowupJuliaSet f := by
  have h := TauCeti.frontier_connectedComponentIn_subset_compl (isOpen_quasiFatouSet f) x
  rwa [compl_quasiFatouSet] at h

/-- If $\Gamma$ is a connected component of $J(f)$ contained in the closure of a quasi-Fatou
component $\Omega = \mathrm{quasiFatouComponent}\, f\, z$, then $\Gamma$ is a boundary component of
$\Omega$. -/
theorem isBoundaryComponent_quasiFatouComponent_of_connectedComponentIn_blowupJuliaSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {x z : EuclideanSpace ℝ (Fin n)}
    (hxJ : x ∈ blowupJuliaSet f) (hΓ_comp : Γ = connectedComponentIn (blowupJuliaSet f) x)
    (hΓ_cl : Γ ⊆ closure (quasiFatouComponent f z)) :
    IsBoundaryComponent Γ (quasiFatouComponent f z) := by
  have hxΓ : x ∈ Γ := hΓ_comp ▸ mem_connectedComponentIn hxJ
  have hΓ_J : Γ ⊆ blowupJuliaSet f :=
    hΓ_comp ▸ connectedComponentIn_subset (blowupJuliaSet f) x
  have hΓ_fr : Γ ⊆ frontier (quasiFatouComponent f z) := fun y hy ↦ by
    rw [frontier, (isOpen_quasiFatouComponent f z).interior_eq]
    exact ⟨hΓ_cl hy, fun hyΩ ↦
      disjoint_left.mp (disjoint_quasiFatouSet_blowupJuliaSet f)
        (quasiFatouComponent_subset_quasiFatouSet f z hyΩ) (hΓ_J hy)⟩
  exact isBoundaryComponent_of_subset_frontier_of_connectedComponentIn hxΓ hΓ_fr
    (frontier_quasiFatouComponent_subset_blowupJuliaSet f z) hΓ_comp

/-- **Nested-neighborhood connected-component criterion**: if $\Gamma \subseteq J$ is a preconnected
subset with $x \in \Gamma$ that equals $\bigcap_{m \in \mathbb{N}} \mathrm{closure}(A_m)$ for sets
$A_m$ satisfying $\Gamma \subseteq \mathrm{interior}(A_m)$ and
$\mathrm{Disjoint}(\mathrm{frontier}(A_m), J)$, then $\mathrm{connectedComponentIn}\, J\, x =
\Gamma$. -/
theorem connectedComponentIn_eq_self_of_iInter_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {J Γ : Set X} {A : ℕ → Set X} {x : X} (hΓ_pre : IsPreconnected Γ) (hxΓ : x ∈ Γ)
    (hΓJ : Γ ⊆ J) (hΓ_eq : (⋂ m : ℕ, closure (A m)) = Γ)
    (hΓ_int : ∀ m : ℕ, Γ ⊆ interior (A m))
    (hfr_disj : ∀ m : ℕ, Disjoint (frontier (A m)) J) :
    connectedComponentIn J x = Γ := by
  refine Subset.antisymm ?_ (hΓ_pre.subset_connectedComponentIn hxΓ hΓJ)
  rw [← hΓ_eq]
  refine subset_iInter fun m ↦ ?_
  have hsub_int : connectedComponentIn J x ⊆ interior (A m) := by
    by_contra hnot
    obtain ⟨y, hyC, hy_not_int⟩ := not_subset.mp hnot
    have hxC : x ∈ connectedComponentIn J x := mem_connectedComponentIn (hΓJ hxΓ)
    obtain ⟨z, hzC, hz_fr⟩ := isPreconnected_connectedComponentIn.inter_frontier_nonempty
      ⟨x, hxC, hΓ_int m hxΓ⟩ ⟨y, hyC, hy_not_int⟩
    exact disjoint_left.mp (hfr_disj m) (frontier_interior_subset hz_fr)
      (connectedComponentIn_subset J x hzC)
  exact hsub_int.trans interior_subset_closure

/-- If $\Omega = \mathrm{connectedComponentIn}\, S\, x_0$ ($x_0 \in S$) and its forward images lie
in pairwise disjoint components for $m < k$, then $\Omega$ is a wandering component of $S$. -/
theorem isWanderingComponent_of_lt_disjoint {X : Type*} [TopologicalSpace X]
    {f : X → X} {S Ω : Set X} {x₀ : X} (hx₀ : x₀ ∈ S) (hΩ : Ω = connectedComponentIn S x₀)
    (hsep : ∀ m k : ℕ, m < k → ∀ x ∈ Ω, ∀ y ∈ Ω,
      Disjoint (connectedComponentIn S (f^[m] x)) (connectedComponentIn S (f^[k] y))) :
    IsWanderingComponent f S Ω := by
  refine ⟨⟨x₀, hx₀, hΩ⟩, fun m k hne x hx y hy ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsep m k hlt x hx y hy
  · exact (hsep k m hgt y hy x hx).symm

/-- Positive and negative witnesses on $\mathbb{R}^2$ for `MeasureTheory.IsConformalCapacityZero`:
the origin singleton has conformal capacity zero, whereas the unit ball does not. -/
theorem exists_isConformalCapacityZero_and_not_mem :
    IsConformalCapacityZero ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsConformalCapacityZero (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨isConformalCapacityZero_singleton (le_refl 2) 0,
    not_isConformalCapacityZero_of_ball_subset (le_refl 2) zero_lt_one Subset.rfl⟩

/-- Positive and negative witnesses on $\mathbb{R}^2$ for `Dynamics.IsHollow` and `Dynamics.IsFull`:
the punctured complement $\{0\}^c$ is hollow, whereas the empty set is full. -/
theorem exists_isHollow_and_isFull_euclidean :
    IsHollow ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsFull (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · refine isHollow_of_subset_sphere_of_notMem_ball (x₀ := 0) (p := 0) (s := 1) ?_
      (mem_ball_self zero_lt_one) (by simp)
    intro x hx
    rw [mem_compl_iff, mem_singleton_iff]
    intro hx0
    subst hx0
    simpa using mem_sphere.mp hx
  · rw [isFull_iff_filledHull_eq]
    refine TauCeti.filledHull_eq_self ?_ ?_
    · rw [compl_empty]; exact isPreconnected_univ
    · rw [compl_empty]
      have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
      exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2))

end HollowFullAndComponents

end Dynamics
