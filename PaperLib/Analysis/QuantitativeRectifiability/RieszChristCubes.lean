module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Christ–Hytönen–Kairema Dyadic Cubes and Bilateral Flatness

This module constructs a finite-branching, exact Borel dyadic cube system on compact slices of an
$(n, C)$-Ahlfors–David regular set $E \subseteq \mathbb{R}^{n+1}$ via the Hytönen–Kairema
nearest-parent closure construction with scale factor $1/10$, and defines the bilateral flatness
functional `MeasureTheory.bilateralBeta` together with its scaling, isometry, and Hausdorff
upper-semicontinuity properties.

## Main declarations

* `MeasureTheory.tenScale`: scale $\ell_k = 10^{-k}$.
* `MeasureTheory.NetHierarchy`: exact Borel dyadic cube decomposition of a compact subset
  $K \subseteq \mathbb{R}^{n+1}$, with exact nesting, pairwise disjointness, inner ball
  $K \cap B(x, \frac{1}{3} 10^{-k}) \subseteq Q(x, k)$, outer ball
  $Q(x, k) \subseteq \overline{B}(x, \frac{10}{9} 10^{-k})$, and ADR measure bounds.
* `MeasureTheory.bilateralBeta`: bilateral $\beta_\infty$-number on closed balls, with attainment,
  translation/dilation/isometry invariance, and local Hausdorff upper semicontinuity.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section DyadicScale

/-- Dyadic-style geometric scale $\ell_k = 10^{-k}$ for $k \in \mathbb{N}$. -/
noncomputable def tenScale (k : ℕ) : ℝ := (10 : ℝ) ^ (-(k : ℤ))

@[simp] lemma dyadicScale_zero : tenScale 0 = 1 := by
  simp [tenScale]

lemma tenScale_pos (k : ℕ) : 0 < tenScale k := by
  unfold tenScale
  positivity

lemma tenScale_succ (k : ℕ) : tenScale (k + 1) = tenScale k / 10 := by
  unfold tenScale
  rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]

lemma dyadicScale_eq_pow (k : ℕ) : tenScale k = (1 / 10 : ℝ) ^ k := by
  rw [tenScale, zpow_neg, zpow_natCast, one_div, inv_pow]

lemma dyadicScale_add (a b : ℕ) : tenScale (a + b) = tenScale a * tenScale b := by
  rw [dyadicScale_eq_pow, dyadicScale_eq_pow, dyadicScale_eq_pow, pow_add]

lemma dyadicScale_antitone : Antitone tenScale := by
  intro a b hab
  unfold tenScale
  have hle : (-(b : ℤ)) ≤ -(a : ℤ) := by omega
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hle

lemma dyadicScale_geom_tail (k : ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, tenScale (k + 1 + j) ≤ tenScale k / 9 := by
  have hterm : ∀ j : ℕ, tenScale (k + 1 + j) = (tenScale k / 10) * ((1 / 10 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp [tenScale_succ]
    | succ j ih =>
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega, tenScale_succ, ih, pow_succ]
      ring
  have hsum : ∑ j ∈ Finset.range m, tenScale (k + 1 + j) =
      (tenScale k / 10) * ∑ j ∈ Finset.range m, (1 / 10 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
  have hpos : 0 < tenScale k := tenScale_pos k
  have hpow : 0 ≤ (1 / 10 : ℝ) ^ m := by positivity
  have hfrac : ((1 / 10 : ℝ) ^ m - 1) / ((1 / 10 : ℝ) - 1) =
      (10 / 9 : ℝ) * (1 - (1 / 10 : ℝ) ^ m) := by ring
  rw [hfrac]
  nlinarith

end DyadicScale

section MaximalNet

variable {E_space : Type*} [PseudoMetricSpace E_space]

/-- Existence of a finite maximal $r$-separated subset of a compact set $K$. -/
lemma exists_finset_maximal_separated {K : Set E_space} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset E_space,
      (↑F : Set E_space) ⊆ K ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ dist x y) ∧
      (∀ z ∈ K, ∃ x ∈ F, dist z x < r) := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (r / 2) (half_pos hr)
  have hcard_le : ∀ F : Finset E_space, (↑F : Set E_space) ⊆ K →
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ dist x y) → F.card ≤ ht_fin.toFinset.card := by
    intro F hFK hsep
    have hmap : ∀ x ∈ F, ∃ c ∈ ht_fin.toFinset, x ∈ Metric.ball c (r / 2) := by
      intro x hx
      have hmem := ht_cov (hFK hx)
      simp only [mem_iUnion₂] at hmem
      obtain ⟨c, hc, hxc⟩ := hmem
      exact ⟨c, ht_fin.mem_toFinset.mpr hc, hxc⟩
    choose f hf_mem hf_ball using hmap
    have hinj : Function.Injective (fun x : {x // x ∈ F} ↦ f x.val x.property) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      dsimp only at hxy
      apply Subtype.ext
      by_contra hne
      have h1 : dist x (f x hx) < r / 2 := Metric.mem_ball.mp (hf_ball x hx)
      have h2 : dist y (f y hy) < r / 2 := Metric.mem_ball.mp (hf_ball y hy)
      rw [← hxy] at h2
      have h3 : dist x y ≤ dist x (f x hx) + dist (f x hx) y := dist_triangle _ _ _
      rw [dist_comm (f x hx) y] at h3
      linarith [hsep x hx y hy hne]
    have hcard_att : F.attach.card ≤ ht_fin.toFinset.card :=
      Finset.card_le_card_of_injOn (fun x : {x // x ∈ F} ↦ f x.val x.property)
        (fun x _ ↦ hf_mem x.val x.property) (fun _ _ _ _ h ↦ hinj h)
    simpa only [Finset.card_attach] using hcard_att
  let P : ℕ → Prop := fun m ↦ ∃ F : Finset E_space, F.card = m ∧ (↑F : Set E_space) ⊆ K ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r ≤ dist x y)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hPbdd : ∀ m, P m → m ≤ ht_fin.toFinset.card := by
    rintro m ⟨F, rfl, hFK, hsep⟩
    exact hcard_le F hFK hsep
  let S : Finset ℕ := (Finset.range (ht_fin.toFinset.card + 1)).filter
    (fun m ↦ @Decidable.decide (P m) (Classical.propDecidable _))
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [hP0]⟩⟩
  let m_max := S.max' hS_ne
  have hm_mem : m_max ∈ S := Finset.max'_mem S hS_ne
  have hm_P : P m_max := by
    have h := (Finset.mem_filter.mp hm_mem).2
    simpa using h
  obtain ⟨F, hF_card, hFK, hsep⟩ := hm_P
  refine ⟨F, hFK, hsep, fun z hz ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hz_not : z ∉ F := by
    intro hzF
    have := hno z hzF
    simp only [dist_self] at this
    linarith
  let F' : Finset E_space := F.cons z hz_not
  have hF'_sub : (↑F' : Set E_space) ⊆ K := by
    intro w hw
    simp only [F', Finset.coe_cons, mem_insert_iff] at hw
    rcases hw with rfl | hw
    · exact hz
    · exact hFK hw
  have hF'_sep : ∀ x ∈ F', ∀ y ∈ F', x ≠ y → r ≤ dist x y := by
    intro x hx y hy hne
    simp only [F', Finset.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hne rfl).elim
    · exact hno y hy
    · rw [dist_comm]; exact hno x hx
    · exact hsep x hx y hy hne
  have hF'_card : F'.card = m_max + 1 := by
    rw [Finset.card_cons, hF_card]
  have hP_succ : P (m_max + 1) := ⟨F', hF'_card, hF'_sub, hF'_sep⟩
  have hle_top : m_max + 1 ≤ ht_fin.toFinset.card := hPbdd _ hP_succ
  have hmem_S : m_max + 1 ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_top), by simp [hP_succ]⟩
  have hle_max : m_max + 1 ≤ m_max := Finset.le_max' S _ hmem_S
  omega

end MaximalNet

section DyadicCubes

variable {n : ℕ}

/-- Hierarchy of nested maximal `10^{-k}`-separated nets on a compact set `K ⊆ ℝ^{n+1}`,
with nearest-neighbor parent links and an enumeration at each scale. -/
structure NetHierarchy (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) where
  /-- Finite maximal `10^{-k}`-separated net at scale `k`. -/
  net : ℕ → Finset (EuclideanSpace ℝ (Fin (n + 1)))
  /-- Each net lies in `K`. -/
  subset : ∀ k, (↑(net k) : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ K
  /-- Each net is nonempty. -/
  nonempty : ∀ k, (net k).Nonempty
  /-- `10^{-k}`-separation at scale `k`. -/
  separated : ∀ k, ∀ x ∈ net k, ∀ y ∈ net k, x ≠ y → tenScale k ≤ dist x y
  /-- `10^{-k}`-covering of `K` at scale `k`. -/
  covering : ∀ k, ∀ z ∈ K, ∃ x ∈ net k, dist z x < tenScale k
  /-- Nearest-neighbor parent map from scale `k + 1` to scale `k`. -/
  parent : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))
  /-- Parent of a scale-`(k+1)` net point lies in the scale-`k` net. -/
  parent_mem : ∀ k, ∀ y ∈ net (k + 1), parent k y ∈ net k
  /-- Parent minimizes distance to `net k`. -/
  parent_le : ∀ k, ∀ y ∈ net (k + 1), ∀ x ∈ net k, dist y (parent k y) ≤ dist y x
  /-- Distance to parent is strictly less than `10^{-k}`. -/
  parent_dist_lt : ∀ k, ∀ y ∈ net (k + 1), dist y (parent k y) < tenScale k
  /-- An enumeration (linear order) of each finite net `net k`. -/
  rank : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℕ
  /-- `rank k` is injective on `net k`. -/
  rank_inj : ∀ k, ∀ x ∈ net k, ∀ y ∈ net k, rank k x = rank k y → x = y

/-- Build a `NetHierarchy` on any nonempty compact subset `K ⊆ ℝ^{n+1}`. -/
noncomputable def buildNetHierarchy {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : IsCompact K) (hKne : K.Nonempty) : NetHierarchy K := by
  have hnets : ∀ k : ℕ, ∃ F : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (↑F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ K ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → tenScale k ≤ dist x y) ∧
      (∀ z ∈ K, ∃ x ∈ F, dist z x < tenScale k) :=
    fun k ↦ exists_finset_maximal_separated hK (tenScale_pos k)
  choose net hsub hsep hcov using hnets
  have hne : ∀ k, (net k).Nonempty := by
    intro k
    obtain ⟨z₀, hz₀⟩ := hKne
    obtain ⟨x, hx, _⟩ := hcov k z₀ hz₀
    exact ⟨x, hx⟩
  have hpar : ∀ k (y : EuclideanSpace ℝ (Fin (n + 1))),
      ∃ p : EuclideanSpace ℝ (Fin (n + 1)),
        y ∈ net (k + 1) → p ∈ net k ∧ (∀ x ∈ net k, dist y p ≤ dist y x) ∧
          dist y p < tenScale k := by
    intro k y
    by_cases hy : y ∈ net (k + 1)
    · obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image (net k) (fun x ↦ dist y x) (hne k)
      obtain ⟨x₀, hx₀, hx₀_lt⟩ := hcov k y (hsub (k + 1) hy)
      exact ⟨p, fun _ ↦ ⟨hp_mem, hp_min, (hp_min x₀ hx₀).trans_lt hx₀_lt⟩⟩
    · exact ⟨0, fun h ↦ (hy h).elim⟩
  choose parent hpar_spec using hpar
  have hrank : ∀ k, ∃ r : EuclideanSpace ℝ (Fin (n + 1)) → ℕ,
      ∀ x ∈ net k, ∀ y ∈ net k, r x = r y → x = y := by
    intro k
    let e := (net k).equivFin
    refine ⟨fun x ↦ if hx : x ∈ net k then (e ⟨x, hx⟩).val else 0, ?_⟩
    intro x hx y hy hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    have hfin : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext hxy
    exact congrArg Subtype.val (e.injective hfin)
  choose rank hrank_inj using hrank
  exact
    { net := net
      subset := hsub
      nonempty := hne
      separated := hsep
      covering := hcov
      parent := parent
      parent_mem := fun k y hy ↦ (hpar_spec k y hy).1
      parent_le := fun k y hy ↦ (hpar_spec k y hy).2.1
      parent_dist_lt := fun k y hy ↦ (hpar_spec k y hy).2.2
      rank := rank
      rank_inj := hrank_inj }

namespace NetHierarchy

variable {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Iterated ancestor map from level `k + j` up to level `k`. -/
def ancestor (H : NetHierarchy K) (k : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))
  | 0, y => y
  | j + 1, y => H.ancestor k j (H.parent (k + j) y)

lemma ancestor_zero (H : NetHierarchy K) (k : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancestor k 0 y = y := rfl

lemma ancestor_succ (H : NetHierarchy K) (k j : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancestor k (j + 1) y = H.ancestor k j (H.parent (k + j) y) := rfl

lemma ancestor_one (H : NetHierarchy K) (k : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancestor k 1 y = H.parent k y := rfl

lemma ancestor_mem (H : NetHierarchy K) (k j : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ H.net (k + j)) : H.ancestor k j y ∈ H.net k := by
  induction j generalizing y with
  | zero => simpa [ancestor] using hy
  | succ j ih =>
    rw [ancestor_succ]
    exact ih (H.parent_mem (k + j) y hy)

lemma ancestor_add (H : NetHierarchy K) (k j₁ j₂ : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    H.ancestor k (j₁ + j₂) y = H.ancestor k j₁ (H.ancestor (k + j₁) j₂ y) := by
  induction j₂ generalizing y with
  | zero => rfl
  | succ j₂ ih =>
    rw [← Nat.add_assoc, ancestor_succ, ancestor_succ, ← ih]
    congr 1
    rw [Nat.add_assoc]

/-- Distance from `y ∈ net (k + j)` to its ancestor `ancestor k j y`. -/
lemma dist_ancestor_le (H : NetHierarchy K) (k j : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ H.net (k + j)) :
    dist y (H.ancestor k j y) ≤ ∑ i ∈ Finset.range j, tenScale (k + i) := by
  induction j generalizing y with
  | zero => simp [ancestor]
  | succ j ih =>
    rw [ancestor_succ, Finset.sum_range_succ]
    have h1 : dist y (H.parent (k + j) y) ≤ tenScale (k + j) :=
      (H.parent_dist_lt (k + j) y hy).le
    have h2 : dist (H.parent (k + j) y) (H.ancestor k j (H.parent (k + j) y)) ≤
        ∑ i ∈ Finset.range j, tenScale (k + i) :=
      ih (H.parent_mem (k + j) y hy)
    linarith [dist_triangle y (H.parent (k + j) y) (H.ancestor k j (H.parent (k + j) y))]

lemma dist_ancestor_le_tail (H : NetHierarchy K) (k j : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ H.net (k + 1 + j)) :
    dist y (H.ancestor (k + 1) j y) ≤ tenScale k / 9 :=
  (H.dist_ancestor_le (k + 1) j hy).trans (dyadicScale_geom_tail k j)

lemma dist_ancestor_le_ten_ninths (H : NetHierarchy K) (k j : ℕ)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ H.net (k + j)) :
    dist y (H.ancestor k j y) ≤ (10 / 9 : ℝ) * tenScale k := by
  cases j with
  | zero =>
    simp only [ancestor_zero, dist_self]
    have := tenScale_pos k
    linarith
  | succ j =>
    have h1 := H.dist_ancestor_le k (j + 1) hy
    rw [Finset.sum_range_succ'] at h1
    simp only [add_zero] at h1
    have h2 : ∑ i ∈ Finset.range j, tenScale (k + (i + 1)) ≤ tenScale k / 9 := by
      have hcongr : ∑ i ∈ Finset.range j, tenScale (k + (i + 1)) =
          ∑ i ∈ Finset.range j, tenScale (k + 1 + i) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      rw [hcongr]
      exact dyadicScale_geom_tail k j
    linarith

/-- Key separation lemma: any descendant `w ∈ net (k + j)` whose ancestor at level `k` is
`x' ≠ x` satisfies `dist w x ≥ (7 / 18) * tenScale k`. -/
lemma seven_eighteenths_le_dist_of_ancestor_ne (H : NetHierarchy K) (k j : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ H.net (k + j))
    (hne : H.ancestor k j w ≠ x) :
    (7 / 18 : ℝ) * tenScale k ≤ dist w x := by
  cases j with
  | zero =>
    rw [ancestor_zero] at hne
    have hsep := H.separated k w hw x hx hne
    have hpos := tenScale_pos k
    linarith
  | succ j =>
    let y := H.ancestor (k + 1) j w
    have hw' : w ∈ H.net (k + 1 + j) := by
      rwa [show k + 1 + j = k + (j + 1) by omega]
    have hy_mem : y ∈ H.net (k + 1) := H.ancestor_mem (k + 1) j hw'
    have hpar_eq : H.parent k y = H.ancestor k (j + 1) w := by
      have h := H.ancestor_add k 1 j w
      rw [show 1 + j = j + 1 by omega] at h
      rw [h, ancestor_one]
    have hpar_ne : H.parent k y ≠ x := hpar_eq.symm ▸ hne
    have hsep : tenScale k ≤ dist (H.parent k y) x :=
      H.separated k (H.parent k y) (H.parent_mem k y hy_mem) x hx hpar_ne
    have hmin : dist y (H.parent k y) ≤ dist y x := H.parent_le k y hy_mem x hx
    have htri : dist (H.parent k y) x ≤ dist (H.parent k y) y + dist y x := dist_triangle _ _ _
    rw [dist_comm (H.parent k y) y] at htri
    have hy_dist : tenScale k / 2 ≤ dist y x := by linarith
    have hwy : dist w y ≤ tenScale k / 9 := H.dist_ancestor_le_tail k j hw'
    have htri2 : dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
    rw [dist_comm y w] at htri2
    linarith

/-- Children of `x ∈ net k` at level `k + 1`. -/
noncomputable def children (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
  (H.net (k + 1)).filter (fun y ↦ @Decidable.decide (H.parent k y = x) (Classical.propDecidable _))

lemma mem_children_iff (H : NetHierarchy K) {k : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ H.children k x ↔ y ∈ H.net (k + 1) ∧ H.parent k y = x := by
  simp [children]

/-- The set of all descendants of `(x, k)` across scales `k + j` (`j ≥ 0`). -/
def descSet (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {w | ∃ j : ℕ, w ∈ H.net (k + j) ∧ H.ancestor k j w = x}

/-- Compact tree-closure `K(x, k)` of descendants of `(x, k)`. -/
def closedCube (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  closure (H.descSet k x)

lemma isClosed_closedCube (H : NetHierarchy K) (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsClosed (H.closedCube k x) := isClosed_closure

lemma closedCube_subset_K (H : NetHierarchy K) (hK : IsClosed K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : H.closedCube k x ⊆ K := by
  refine closure_minimal ?_ hK
  rintro w ⟨j, hw, _⟩
  exact H.subset (k + j) hw

lemma closedCube_subset_closedBall (H : NetHierarchy K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.closedCube k x ⊆ Metric.closedBall x ((10 / 9 : ℝ) * tenScale k) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  rintro w ⟨j, hw, rfl⟩
  exact H.dist_ancestor_le_ten_ninths k j hw

lemma seven_eighteenths_le_dist_of_mem_closedCube_ne (H : NetHierarchy K) (k : ℕ)
    {x x' : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) (hne : x' ≠ x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ H.closedCube k x') :
    (7 / 18 : ℝ) * tenScale k ≤ dist z x := by
  have hsub : H.descSet k x' ⊆ {w | (7 / 18 : ℝ) * tenScale k ≤ dist w x} := by
    rintro w ⟨j, hw, hanc⟩
    exact H.seven_eighteenths_le_dist_of_ancestor_ne k j hx hw (hanc.symm ▸ hne)
  have hcl : IsClosed
      {w : EuclideanSpace ℝ (Fin (n + 1)) | (7 / 18 : ℝ) * tenScale k ≤ dist w x} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  exact closure_minimal hsub hcl hz

/-- The union of `closedCube k x` over `x ∈ net k` covers `K`. -/
lemma subset_biUnion_closedCube (H : NetHierarchy K) (k : ℕ) :
    K ⊆ ⋃ x ∈ H.net k, H.closedCube k x := by
  intro z hz
  have hw : ∀ m : ℕ, ∃ w ∈ H.net (k + m), dist z w < tenScale (k + m) :=
    fun m ↦ H.covering (k + m) z hz
  choose w hw_mem hw_dist using hw
  let f : ℕ → {x // x ∈ H.net k} := fun m ↦ ⟨H.ancestor k m (w m), H.ancestor_mem k m (hw_mem m)⟩
  obtain ⟨⟨x, hx_mem⟩, hx_inf⟩ := Finite.exists_infinite_fiber f
  refine mem_biUnion hx_mem ?_
  rw [closedCube, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, tenScale (k + m₀) < ε := by
    have htend : Tendsto (fun m : ℕ ↦ (10 : ℝ) ^ (-(k + m : ℤ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 10 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul := h0.const_mul (tenScale k)
      rw [mul_zero] at hmul
      refine hmul.congr fun m ↦ ?_
      unfold tenScale
      rw [neg_add, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
        zpow_neg, zpow_natCast, one_div, inv_pow]
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨m₀, ?_⟩
    have h := hm₀ m₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    have heq : (-(k + m₀ : ℤ)) = -((k + m₀ : ℕ) : ℤ) := by push_cast; ring
    simpa [tenScale, heq] using h
  obtain ⟨m, hm_fib, hm_ge⟩ := (Set.infinite_coe_iff.mp hx_inf).exists_gt m₀
  have hm_anc : H.ancestor k m (w m) = x := congrArg Subtype.val hm_fib
  refine ⟨w m, ⟨m, hw_mem m, hm_anc⟩, ?_⟩
  exact (hw_dist m).trans_le ((dyadicScale_antitone (by omega : k + m₀ ≤ k + m)).trans hm₀.le)

/-- Every `closedCube k x` equals the finite union of its children's `closedCube (k + 1) y`. -/
lemma closedCube_eq_biUnion_children (H : NetHierarchy K) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) :
    H.closedCube k x = ⋃ y ∈ H.children k x, H.closedCube (k + 1) y := by
  apply Subset.antisymm
  · have hcl_union : IsClosed (⋃ y ∈ H.children k x, H.closedCube (k + 1) y) :=
      (H.children k x).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    refine closure_minimal ?_ hcl_union
    rintro w ⟨j, hw, hanc⟩
    cases j with
    | zero =>
      rw [ancestor_zero] at hanc
      subst hanc
      have hxK : w ∈ K := H.subset k hw
      obtain ⟨y, hy_net, hxy⟩ := mem_iUnion₂.mp (H.subset_biUnion_closedCube (k + 1) hxK)
      have hpar_eq : H.parent k y = w := by
        by_contra hne
        have hsub : H.closedCube (k + 1) y ⊆ H.closedCube k (H.parent k y) := by
          refine closure_minimal ?_ isClosed_closure
          rintro u ⟨m, hu, hu_anc⟩
          refine subset_closure ⟨m + 1, ?_, ?_⟩
          · rwa [show k + (m + 1) = k + 1 + m by omega]
          · have h := H.ancestor_add k 1 m u
            rw [show 1 + m = m + 1 by omega] at h
            rw [h, hu_anc, ancestor_one]
        have hdist := H.seven_eighteenths_le_dist_of_mem_closedCube_ne k hw hne (hsub hxy)
        simp only [dist_self] at hdist
        linarith [tenScale_pos k]
      exact mem_biUnion (H.mem_children_iff.mpr ⟨hy_net, hpar_eq⟩) hxy
    | succ j =>
      let y := H.ancestor (k + 1) j w
      have hw' : w ∈ H.net (k + 1 + j) := by rwa [show k + 1 + j = k + (j + 1) by omega]
      have hy_net : y ∈ H.net (k + 1) := H.ancestor_mem (k + 1) j hw'
      have hpar_eq : H.parent k y = x := by
        have h := H.ancestor_add k 1 j w
        rw [show 1 + j = j + 1 by omega] at h
        rw [← hanc, h, ancestor_one]
      exact mem_biUnion (H.mem_children_iff.mpr ⟨hy_net, hpar_eq⟩)
        (subset_closure ⟨j, hw', rfl⟩)
  · refine iUnion₂_subset fun y hy ↦ ?_
    obtain ⟨_, hpar⟩ := H.mem_children_iff.mp hy
    refine closure_minimal ?_ isClosed_closure
    rintro w ⟨m, hw, hanc⟩
    refine subset_closure ⟨m + 1, ?_, ?_⟩
    · rwa [show k + (m + 1) = k + 1 + m by omega]
    · have h := H.ancestor_add k 1 m w
      rw [show 1 + m = m + 1 by omega] at h
      rw [h, hanc, ancestor_one, hpar]

/-- Exact Borel dyadic cubes `Q(k, x)` defined inductively from scale `0` downwards by breaking ties
according to `H.rank k`. -/
noncomputable def cube (H : NetHierarchy K) :
    ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))
  | 0, x =>
    if @Decidable.decide (x ∈ H.net 0) (Classical.propDecidable _) then
      H.closedCube 0 x \ ⋃ x' ∈ (H.net 0).filter (fun x' ↦ H.rank 0 x' < H.rank 0 x),
        H.closedCube 0 x'
    else ∅
  | k + 1, y =>
    if @Decidable.decide (y ∈ H.net (k + 1)) (Classical.propDecidable _) then
      H.cube k (H.parent k y) ∩
        (H.closedCube (k + 1) y \
          ⋃ y' ∈ (H.children k (H.parent k y)).filter
            (fun y' ↦ H.rank (k + 1) y' < H.rank (k + 1) y),
            H.closedCube (k + 1) y')
    else ∅

lemma cube_zero_of_mem (H : NetHierarchy K) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ H.net 0) :
    H.cube 0 x = H.closedCube 0 x \
      ⋃ x' ∈ (H.net 0).filter (fun x' ↦ H.rank 0 x' < H.rank 0 x), H.closedCube 0 x' := by
  simp [cube, hx]

lemma cube_succ_of_mem (H : NetHierarchy K) (k : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ H.net (k + 1)) :
    H.cube (k + 1) y = H.cube k (H.parent k y) ∩
      (H.closedCube (k + 1) y \
        ⋃ y' ∈ (H.children k (H.parent k y)).filter
          (fun y' ↦ H.rank (k + 1) y' < H.rank (k + 1) y),
          H.closedCube (k + 1) y') := by
  simp [cube, hy]

lemma cube_subset_closedCube (H : NetHierarchy K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.cube k x ⊆ H.closedCube k x := by
  cases k with
  | zero =>
    by_cases hx : x ∈ H.net 0
    · rw [H.cube_zero_of_mem hx]; exact sdiff_subset
    · simp [cube, hx]
  | succ k =>
    by_cases hy : x ∈ H.net (k + 1)
    · rw [H.cube_succ_of_mem k hy]; exact inter_subset_right.trans sdiff_subset
    · simp [cube, hy]

lemma cube_subset_K (H : NetHierarchy K) (hK : IsClosed K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : H.cube k x ⊆ K :=
  (H.cube_subset_closedCube k x).trans (H.closedCube_subset_K hK k x)

lemma cube_subset_closedBall (H : NetHierarchy K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    H.cube k x ⊆ Metric.closedBall x ((10 / 9 : ℝ) * tenScale k) :=
  (H.cube_subset_closedCube k x).trans (H.closedCube_subset_closedBall k x)

lemma measurableSet_cube (H : NetHierarchy K) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : MeasurableSet (H.cube k x) := by
  induction k generalizing x with
  | zero =>
    by_cases hx : x ∈ H.net 0
    · rw [H.cube_zero_of_mem hx]
      exact isClosed_closure.measurableSet.diff
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ isClosed_closure.measurableSet)
    · simp [cube, hx]
  | succ k ih =>
    by_cases hy : x ∈ H.net (k + 1)
    · rw [H.cube_succ_of_mem k hy]
      exact (ih _).inter (isClosed_closure.measurableSet.diff
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ ↦ isClosed_closure.measurableSet))
    · simp [cube, hy]

/-- Exact parent-child union identity: `Q(k, x) = ⋃_{y ∈ children k x} Q(k + 1, y)`. -/
lemma cube_eq_biUnion_children (H : NetHierarchy K) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) :
    H.cube k x = ⋃ y ∈ H.children k x, H.cube (k + 1) y := by
  apply Subset.antisymm
  · intro z hz
    have hz_cl : z ∈ H.closedCube k x := H.cube_subset_closedCube k x hz
    rw [H.closedCube_eq_biUnion_children k hx] at hz_cl
    let S := (H.children k x).filter
      (fun y ↦ @Decidable.decide (z ∈ H.closedCube (k + 1) y) (Classical.propDecidable _))
    have hS_ne : S.Nonempty := by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz_cl
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, by simp [hzy]⟩⟩
    obtain ⟨y, hyS, hy_min⟩ := Finset.exists_min_image S (H.rank (k + 1)) hS_ne
    obtain ⟨hy_ch, hzy'⟩ := Finset.mem_filter.mp hyS
    have hzy : z ∈ H.closedCube (k + 1) y := by simpa using hzy'
    obtain ⟨hy_net, hpar⟩ := H.mem_children_iff.mp hy_ch
    refine mem_biUnion hy_ch ?_
    rw [H.cube_succ_of_mem k hy_net, hpar]
    refine ⟨hz, hzy, ?_⟩
    intro hmem
    obtain ⟨y', hy'f, hzy'⟩ := mem_iUnion₂.mp hmem
    obtain ⟨hy'_ch, hlt⟩ := Finset.mem_filter.mp hy'f
    have hy'S : y' ∈ S := Finset.mem_filter.mpr ⟨hy'_ch, by simp [hzy']⟩
    have hle := hy_min y' hy'S
    omega
  · refine iUnion₂_subset fun y hy ↦ ?_
    obtain ⟨hy_net, hpar⟩ := H.mem_children_iff.mp hy
    rw [H.cube_succ_of_mem k hy_net, hpar]
    exact inter_subset_left

/-- Exact pairwise disjointness of `Q(k, x)` for distinct `x, x' ∈ net k`. -/
lemma pairwiseDisjoint_cube (H : NetHierarchy K) (k : ℕ) :
    (↑(H.net k) : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint (H.cube k) := by
  induction k with
  | zero =>
    intro x hx x' hx' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzx'
    rw [H.cube_zero_of_mem hx] at hzx
    rw [H.cube_zero_of_mem hx'] at hzx'
    have hneq : H.rank 0 x ≠ H.rank 0 x' := fun h ↦ hne (H.rank_inj 0 x hx x' hx' h)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact hzx'.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hx, hlt⟩) hzx.1)
    · exact hzx.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hx', hgt⟩) hzx'.1)
  | succ k ih =>
    intro y hy y' hy' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hzy hzy'
    rw [H.cube_succ_of_mem k hy] at hzy
    rw [H.cube_succ_of_mem k hy'] at hzy'
    by_cases hp : H.parent k y = H.parent k y'
    · have hneq : H.rank (k + 1) y ≠ H.rank (k + 1) y' :=
        fun h ↦ hne (H.rank_inj (k + 1) y hy y' hy' h)
      have hy_ch : y ∈ H.children k (H.parent k y') := H.mem_children_iff.mpr ⟨hy, hp⟩
      have hy'_ch : y' ∈ H.children k (H.parent k y) := H.mem_children_iff.mpr ⟨hy', hp.symm⟩
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact hzy'.2.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hy_ch, hlt⟩) hzy.2.1)
      · exact hzy.2.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hy'_ch, hgt⟩) hzy'.2.1)
    · have hdisj := ih (H.parent_mem k y hy) (H.parent_mem k y' hy') hp
      exact Set.disjoint_left.mp hdisj hzy.1 hzy'.1

/-- At every scale `k`, the cubes `{Q(k, x) : x ∈ net k}` partition `K` exactly. -/
lemma biUnion_cube_eq (H : NetHierarchy K) (hK : IsClosed K) (k : ℕ) :
    (⋃ x ∈ H.net k, H.cube k x) = K := by
  induction k with
  | zero =>
    apply Subset.antisymm
    · exact iUnion₂_subset fun x _ ↦ H.cube_subset_K hK 0 x
    · intro z hz
      have hz_cov := H.subset_biUnion_closedCube 0 hz
      let S := (H.net 0).filter
        (fun x ↦ @Decidable.decide (z ∈ H.closedCube 0 x) (Classical.propDecidable _))
      have hS_ne : S.Nonempty := by
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz_cov
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [hzx]⟩⟩
      obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S (H.rank 0) hS_ne
      obtain ⟨hx_net, hzx'⟩ := Finset.mem_filter.mp hxS
      have hzx : z ∈ H.closedCube 0 x := by simpa using hzx'
      refine mem_biUnion hx_net ?_
      rw [H.cube_zero_of_mem hx_net]
      refine ⟨hzx, ?_⟩
      intro hmem
      obtain ⟨x', hx'f, hzx'⟩ := mem_iUnion₂.mp hmem
      obtain ⟨hx'_net, hlt⟩ := Finset.mem_filter.mp hx'f
      have hx'S : x' ∈ S := Finset.mem_filter.mpr ⟨hx'_net, by simp [hzx']⟩
      have hle := hx_min x' hx'S
      omega
  | succ k ih =>
    calc (⋃ y ∈ H.net (k + 1), H.cube (k + 1) y)
        = ⋃ x ∈ H.net k, H.cube k x := by
          apply Subset.antisymm
          · refine iUnion₂_subset fun y hy ↦ ?_
            refine Subset.trans ?_ (subset_biUnion_of_mem (H.parent_mem k y hy))
            rw [H.cube_eq_biUnion_children k (H.parent_mem k y hy)]
            exact subset_biUnion_of_mem (H.mem_children_iff.mpr ⟨hy, rfl⟩)
          · refine iUnion₂_subset fun x hx ↦ ?_
            rw [H.cube_eq_biUnion_children k hx]
            refine iUnion₂_subset fun y hy ↦ ?_
            exact subset_biUnion_of_mem (H.mem_children_iff.mp hy).1
      _ = K := ih

/-- Inner-ball containment: `K ∩ B(x, (1/3) 10^{-k}) ⊆ Q(k, x)` for every `x ∈ net k`. -/
lemma inter_ball_subset_cube (H : NetHierarchy K) (hK : IsClosed K) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) :
    K ∩ Metric.ball x ((1 / 3 : ℝ) * tenScale k) ⊆ H.cube k x := by
  intro z ⟨hzK, hzB⟩
  have hmem := (H.biUnion_cube_eq hK k).symm ▸ hzK
  obtain ⟨x', hx'_net, hzx'⟩ := mem_iUnion₂.mp hmem
  by_cases heq : x' = x
  · rwa [← heq]
  · have hdist : (7 / 18 : ℝ) * tenScale k ≤ dist z x :=
      H.seven_eighteenths_le_dist_of_mem_closedCube_ne k hx heq
        (H.cube_subset_closedCube k x' hzx')
    have hlt : dist z x < (1 / 3 : ℝ) * tenScale k := Metric.mem_ball.mp hzB
    linarith [tenScale_pos k]

/-- Exact finite additivity of any measure on a cube and its children. -/
lemma measure_cube_eq_sum_children (H : NetHierarchy K)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) :
    μ (H.cube k x) = ∑ y ∈ H.children k x, μ (H.cube (k + 1) y) := by
  rw [H.cube_eq_biUnion_children k hx]
  refine measure_biUnion_finset ?_ (fun y _ ↦ H.measurableSet_cube (k + 1) y)
  intro y hy y' hy' hne
  exact H.pairwiseDisjoint_cube (k + 1)
    (H.mem_children_iff.mp hy).1 (H.mem_children_iff.mp hy').1 hne

/-- Upper and lower ADR bounds for `μH[n] (H.cube k x)` when `K = E ∩ closedBall 0 4` and
`‖x‖ ≤ 3`. -/
lemma hausdorffMeasure_cube_bounds (H : NetHierarchy K) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsADRegularSetWith n C E) (hK : K = E ∩ Metric.closedBall 0 4)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ H.net k) (hx3 : ‖x‖ ≤ 3) :
    ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * tenScale k) ^ n) ≤ μH[n] (H.cube k x) ∧
    μH[n] (H.cube k x) ≤ ENNReal.ofReal (C * ((2 : ℝ) * tenScale k) ^ n) := by
  have hK_closed : IsClosed K := hK ▸ hE.isClosed.inter Metric.isClosed_closedBall
  have hxE : x ∈ E := (hK ▸ H.subset k hx).1
  have hsc_pos : 0 < tenScale k := tenScale_pos k
  have hsc_le1 : tenScale k ≤ 1 := by
    simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
  constructor
  · have hsub_ball : E ∩ Metric.ball x ((1 / 3 : ℝ) * tenScale k) ⊆ H.cube k x := by
      refine Subset.trans ?_ (H.inter_ball_subset_cube hK_closed k hx)
      intro z ⟨hzE, hzB⟩
      refine ⟨?_, hzB⟩
      rw [hK]
      refine ⟨hzE, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd : dist z x < (1 / 3 : ℝ) * tenScale k := Metric.mem_ball.mp hzB
      have htri : ‖z‖ ≤ ‖x‖ + dist z x := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x
      linarith
    have hr_pos : 0 < (1 / 3 : ℝ) * tenScale k := by positivity
    have hr_diam : ENNReal.ofReal ((1 / 3 : ℝ) * tenScale k) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
    exact (hE.lower_bound hxE hr_pos hr_diam).trans (measure_mono hsub_ball)
  · have hsub_ball : H.cube k x ⊆ E ∩ Metric.ball x ((2 : ℝ) * tenScale k) := by
      intro z hz
      have hzK : z ∈ K := H.cube_subset_K hK_closed k x hz
      have hzE : z ∈ E := (hK ▸ hzK).1
      have hzd : dist z x ≤ (10 / 9 : ℝ) * tenScale k := H.cube_subset_closedBall k x hz
      exact ⟨hzE, Metric.mem_ball.mpr (by linarith)⟩
    have hr_pos : 0 < (2 : ℝ) * tenScale k := by positivity
    have hr_diam : ENNReal.ofReal ((2 : ℝ) * tenScale k) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
    exact (measure_mono hsub_ball).trans (hE.upper_bound hxE hr_pos hr_diam)

end NetHierarchy

end DyadicCubes

section BilateralBeta

variable {n : ℕ}

/-- An affine hyperplane in `ℝ^{n+1}` through `p₀ ∈ closedBall x (r / 2)` with unit normal `ν`,
approximating `E` bilaterally on `closedBall x r` within tolerance `t * r`. -/
def IsBilateralFlatWith (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (p₀ ν : EuclideanSpace ℝ (Fin (n + 1))),
    ‖ν‖ = 1 ∧ dist p₀ x ≤ r / 2 ∧
    (∀ y ∈ E ∩ Metric.closedBall x r, |⟪y - p₀, ν⟫| ≤ t * r) ∧
    (∀ z ∈ Metric.closedBall x r, ⟪z - p₀, ν⟫ = 0 → ∃ y ∈ E, dist y z ≤ t * r)

/-- The bilateral flatness number `bβ_∞(E; x, r)` on `closedBall x r`. -/
noncomputable def bilateralBeta (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) : ℝ :=
  sInf {t : ℝ | IsBilateralFlatWith E x r t}

lemma isBilateralFlatWith_mono {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r t₁ t₂ : ℝ} (hr : 0 ≤ r) (ht : t₁ ≤ t₂)
    (h : IsBilateralFlatWith E x r t₁) : IsBilateralFlatWith E x r t₂ := by
  obtain ⟨ht₁, p₀, ν, hν, hp₀, h1, h2⟩ := h
  refine ⟨ht₁.trans ht, p₀, ν, hν, hp₀,
    fun y hy ↦ (h1 y hy).trans (mul_le_mul_of_nonneg_right ht hr), fun z hz hzp ↦ ?_⟩
  obtain ⟨y, hyE, hyd⟩ := h2 z hz hzp
  exact ⟨y, hyE, hyd.trans (mul_le_mul_of_nonneg_right ht hr)⟩

/-- Whenever `E` meets `closedBall x r`, `IsBilateralFlatWith E x r 2` holds (taking `p₀ = x`). -/
lemma isBilateralFlatWith_two {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (hne : (E ∩ Metric.closedBall x r).Nonempty) :
    IsBilateralFlatWith E x r 2 := by
  obtain ⟨y₀, hy₀E, hy₀B⟩ := hne
  let ν : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  refine ⟨by norm_num, x, ν, hν, by rw [dist_self]; positivity, fun y hy ↦ ?_, fun z hz _ ↦ ?_⟩
  · have hcs : |⟪y - x, ν⟫| ≤ ‖y - x‖ * ‖ν‖ := abs_real_inner_le_norm (y - x) ν
    rw [hν, mul_one, ← dist_eq_norm] at hcs
    have h1 : dist y x ≤ r := Metric.mem_closedBall.mp hy.2
    linarith
  · refine ⟨y₀, hy₀E, ?_⟩
    have htri : dist y₀ z ≤ dist y₀ x + dist x z := dist_triangle y₀ x z
    rw [dist_comm x z] at htri
    have h1 : dist y₀ x ≤ r := Metric.mem_closedBall.mp hy₀B
    have h2 : dist z x ≤ r := Metric.mem_closedBall.mp hz
    linarith

lemma bilateralBeta_nonneg (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    0 ≤ bilateralBeta E x r :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

lemma bilateralBeta_le_of_isBilateralFlatWith {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r t : ℝ} (h : IsBilateralFlatWith E x r t) :
    bilateralBeta E x r ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ h

lemma exists_isBilateralFlatWith_of_bilateralBeta_lt {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {r t : ℝ} (hr : 0 < r)
    (hne : (E ∩ Metric.closedBall x r).Nonempty)
    (hlt : bilateralBeta E x r < t) :
    IsBilateralFlatWith E x r t := by
  have hne_set : {s : ℝ | IsBilateralFlatWith E x r s}.Nonempty :=
    ⟨2, isBilateralFlatWith_two hr hne⟩
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne_set hlt
  exact isBilateralFlatWith_mono hr.le hst.le hs

/-- Helper: given `p, ν` with `‖ν‖ = 1` and `dist p x ≤ r / 2`, any point `z ∈ closedBall x r`
can be perturbed to a point `z' ∈ closedBall x r` on `{w | ⟪w - p, ν⟫ = 0}` with
`dist z' z ≤ 5 * |⟪z - p, ν⟫|` (for `r > 0`). -/
lemma exists_proj_on_hyperplane_in_closedBall {x p ν z : EuclideanSpace ℝ (Fin (n + 1))}
    {r : ℝ} (hr : 0 < r) (hν : ‖ν‖ = 1) (hp : dist p x ≤ r / 2)
    (hz : z ∈ Metric.closedBall x r) :
    ∃ z' ∈ Metric.closedBall x r, ⟪z' - p, ν⟫ = 0 ∧ dist z' z ≤ 5 * |⟪z - p, ν⟫| := by
  let δ : ℝ := |⟪z - p, ν⟫|
  let zp : EuclideanSpace ℝ (Fin (n + 1)) := z - ⟪z - p, ν⟫ • ν
  have hzp_eq : ⟪zp - p, ν⟫ = 0 := by
    have hsub : zp - p = (z - p) - ⟪z - p, ν⟫ • ν := by simp [zp]; abel
    rw [hsub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν]
    simp
  have hzp_dist : dist zp z = δ := by
    rw [dist_eq_norm]
    have hsub : zp - z = -(⟪z - p, ν⟫ • ν) := by simp [zp]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, hν, mul_one]
  have hden_pos : 0 < r / 2 + δ := by positivity
  let s : ℝ := δ / (r / 2 + δ)
  have hs0 : 0 ≤ s := div_nonneg (abs_nonneg _) hden_pos.le
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
  let z' : EuclideanSpace ℝ (Fin (n + 1)) := (1 - s) • zp + s • p
  refine ⟨z', ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : z' - x = (1 - s) • (zp - x) + s • (p - x) := by
      simp only [z']
      module
    rw [hsub]
    have hzp_x : ‖zp - x‖ ≤ r + δ := by
      rw [← dist_eq_norm]
      calc dist zp x ≤ dist zp z + dist z x := dist_triangle zp z x
        _ ≤ δ + r := by linarith [hzp_dist, Metric.mem_closedBall.mp hz]
        _ = r + δ := add_comm _ _
    have hpx : ‖p - x‖ ≤ r / 2 := by rwa [← dist_eq_norm]
    have h1 : ‖(1 - s) • (zp - x) + s • (p - x)‖ ≤ (1 - s) * (r + δ) + s * (r / 2) := by
      calc ‖(1 - s) • (zp - x) + s • (p - x)‖
          ≤ ‖(1 - s) • (zp - x)‖ + ‖s • (p - x)‖ := norm_add_le _ _
        _ = (1 - s) * ‖zp - x‖ + s * ‖p - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
        _ ≤ (1 - s) * (r + δ) + s * (r / 2) := by gcongr
    have hcalc : (1 - s) * (r + δ) + s * (r / 2) = r := by
      have hden_ne : r / 2 + δ ≠ 0 := hden_pos.ne'
      have h1 : (1 - s) * (r + δ) + s * (r / 2) = r + δ - s * (r / 2 + δ) := by ring
      rw [h1]
      simp only [s]
      rw [div_mul_cancel₀ _ hden_ne]
      ring
    linarith
  · have hsub : z' - p = (1 - s) • (zp - p) := by
      simp only [z']
      module
    rw [hsub, inner_smul_left, hzp_eq, mul_zero]
  · have htri : dist z' z ≤ dist z' zp + dist zp z := dist_triangle z' zp z
    have hz'zp : dist z' zp = s * dist p zp := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : z' - zp = s • (p - zp) := by
        simp only [z']
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg hs0]
    have hpzp : dist p zp ≤ r / 2 + r + δ := by
      calc dist p zp ≤ dist p x + dist x z + dist z zp := by
            linarith [dist_triangle p x z, dist_triangle p z zp]
        _ ≤ r / 2 + r + δ := by
            rw [dist_comm x z, dist_comm z zp]
            linarith [hp, Metric.mem_closedBall.mp hz, hzp_dist]
    have hs_mul : s * (r / 2 + r + δ) ≤ 4 * δ := by
      simp only [s]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      nlinarith [abs_nonneg ⟪z - p, ν⟫]
    calc dist z' z ≤ s * dist p zp + δ := by linarith [htri, hz'zp, hzp_dist]
      _ ≤ s * (r / 2 + r + δ) + δ := by gcongr
      _ ≤ 4 * δ + δ := by linarith
      _ = 5 * δ := by ring

/-- Attainment of `bilateralBeta` on closed sets. -/
lemma isBilateralFlatWith_of_bilateralBeta_le {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : IsClosed E) {x : EuclideanSpace ℝ (Fin (n + 1))} {r t : ℝ} (hr : 0 < r)
    (hne : (E ∩ Metric.closedBall x r).Nonempty) (hle : bilateralBeta E x r ≤ t) :
    IsBilateralFlatWith E x r t := by
  have hstep : ∀ k : ℕ, IsBilateralFlatWith E x r (t + 1 / (k + 1 : ℝ)) := fun k ↦
    exists_isBilateralFlatWith_of_bilateralBeta_lt hr hne (by
      have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith)
  choose _ p ν hν hp h1 h2 using hstep
  let Kpair : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.closedBall x (r / 2) ×ˢ Metric.sphere 0 1
  have hKpair : IsCompact Kpair :=
    (isCompact_closedBall x (r / 2)).prod (isCompact_sphere 0 1)
  have hmem_pair : ∀ k, (p k, ν k) ∈ Kpair := fun k ↦ ⟨hp k, by simp [hν k]⟩
  obtain ⟨⟨p₀, ν₀⟩, ⟨hp₀, hν₀_mem⟩, φ, hφ_mono, hφ_tend⟩ := hKpair.tendsto_subseq hmem_pair
  have hν₀ : ‖ν₀‖ = 1 := by simpa using hν₀_mem
  have hp_tend : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 p₀) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hν_tend : Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 ν₀) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hinv_tend : Tendsto (fun k ↦ t + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add (h0.comp hφ_mono.tendsto_atTop)
  have ht_nonneg : 0 ≤ t := (bilateralBeta_nonneg E x r).trans hle
  refine ⟨ht_nonneg, p₀, ν₀, hν₀, hp₀, ?_, ?_⟩
  · intro y hy
    have hL : Tendsto (fun k ↦ |⟪y - p (φ k), ν (φ k)⟫|) atTop (𝓝 |⟪y - p₀, ν₀⟫|) :=
      ((tendsto_const_nhds.sub hp_tend).inner (𝕜 := ℝ) hν_tend).abs
    have hR : Tendsto (fun k ↦ (t + 1 / ((φ k : ℝ) + 1)) * r) atTop (𝓝 (t * r)) :=
      hinv_tend.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using h1 (φ k) y hy)
  · intro z hz hzp
    have hex : ∀ k : ℕ, ∃ y ∈ E, dist y z ≤
        (t + 1 / ((φ k : ℝ) + 1)) * r + 5 * |⟪z - p (φ k), ν (φ k)⟫| := by
      intro k
      obtain ⟨zk, hzkB, hzkP, hzk_dist⟩ :=
        exists_proj_on_hyperplane_in_closedBall hr (hν (φ k)) (hp (φ k)) hz
      obtain ⟨yk, hykE, hyk_dist⟩ := h2 (φ k) zk hzkB hzkP
      refine ⟨yk, hykE, ?_⟩
      have htri : dist yk z ≤ dist yk zk + dist zk z := dist_triangle yk zk z
      have hhyk : dist yk zk ≤ (t + 1 / ((φ k : ℝ) + 1)) * r := by
        simpa [Nat.cast_add, Nat.cast_one] using hyk_dist
      linarith
    choose y hyE hy_dist using hex
    have hδ_tend : Tendsto (fun k ↦ |⟪z - p (φ k), ν (φ k)⟫|) atTop (𝓝 0) := by
      have h := (((tendsto_const_nhds (x := z)).sub hp_tend).inner (𝕜 := ℝ) hν_tend).abs
      rwa [hzp, abs_zero] at h
    have hR_tend : Tendsto
        (fun k ↦ (t + 1 / ((φ k : ℝ) + 1)) * r + 5 * |⟪z - p (φ k), ν (φ k)⟫|)
        atTop (𝓝 (t * r)) := by
      simpa using (hinv_tend.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hδ_tend)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k, dist (y k) z ≤ M := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_tend 1 zero_lt_one
      have hne_r : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      let M₀ : ℝ := (Finset.range (N + 1)).sup' hne_r (fun k ↦ dist (y k) z)
      refine ⟨max (t * r + 1) M₀, fun k ↦ ?_⟩
      by_cases hk : k < N + 1
      · exact (Finset.le_sup' (fun j ↦ dist (y j) z) (Finset.mem_range.mpr hk)).trans
          (le_max_right _ _)
      · refine le_trans (hy_dist k) ?_
        have hkn : N ≤ k := by omega
        have hclose := hN k hkn
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2, le_max_left (t * r + 1) M₀]
    obtain ⟨y₀, _, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_closedBall z M).tendsto_subseq (fun k ↦ Metric.mem_closedBall.mpr (hM k))
    refine ⟨y₀, hE.mem_of_tendsto hψ_tend (Eventually.of_forall fun k ↦ hyE (ψ k)), ?_⟩
    exact le_of_tendsto_of_tendsto (hψ_tend.dist tendsto_const_nhds)
      (hR_tend.comp hψ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ hy_dist (ψ k))

/-- Affine isometries preserve `IsBilateralFlatWith`. -/
lemma isBilateralFlatWith_image_isometry {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin (n + 1))) {x : EuclideanSpace ℝ (Fin (n + 1))} {r t : ℝ}
    (h : IsBilateralFlatWith E x r t) :
    IsBilateralFlatWith ((fun y ↦ Φ y + a) '' E) (Φ x + a) r t := by
  obtain ⟨ht, p₀, ν, hν, hp₀, h1, h2⟩ := h
  refine ⟨ht, Φ p₀ + a, Φ ν, by simp [hν], ?_, ?_, ?_⟩
  · simpa [dist_eq_norm, ← map_sub] using hp₀
  · rintro _ ⟨⟨y, hyE, rfl⟩, hyB⟩
    have hyB' : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hyB ⊢
      simpa [← map_sub] using hyB
    have hsub : (Φ y + a) - (Φ p₀ + a) = Φ (y - p₀) := by rw [map_sub]; abel
    rw [hsub, Φ.inner_map_map]
    exact h1 y ⟨hyE, hyB'⟩
  · intro z hz hzp
    let z₀ := Φ.symm (z - a)
    have hz_eq : Φ z₀ + a = z := by simp [z₀]
    have hz₀B : z₀ ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have hsub : z₀ - x = Φ.symm (z - (Φ x + a)) := by
        simp only [z₀, map_sub, map_add, LinearIsometryEquiv.symm_apply_apply]
        abel
      rw [hsub, Φ.symm.norm_map]
      exact hz
    have hz₀p : ⟪z₀ - p₀, ν⟫ = 0 := by
      have hsub : z - (Φ p₀ + a) = Φ (z₀ - p₀) := by
        rw [map_sub, ← hz_eq]; abel
      rwa [hsub, Φ.inner_map_map] at hzp
    obtain ⟨y, hyE, hyd⟩ := h2 z₀ hz₀B hz₀p
    refine ⟨Φ y + a, ⟨y, hyE, rfl⟩, ?_⟩
    rw [← hz_eq, dist_eq_norm]
    simpa [dist_eq_norm, ← map_sub] using hyd

/-- Positive dilations preserve `IsBilateralFlatWith`. -/
lemma isBilateralFlatWith_smul {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {c r t : ℝ} (hc : 0 < c)
    (h : IsBilateralFlatWith E x r t) :
    IsBilateralFlatWith ((fun y ↦ c • y) '' E) (c • x) (c * r) t := by
  obtain ⟨ht, p₀, ν, hν, hp₀, h1, h2⟩ := h
  refine ⟨ht, c • p₀, ν, hν, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_left hp₀ hc.le]
  · rintro _ ⟨⟨y, hyE, rfl⟩, hyB⟩
    have hyB' : y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hc.le, ← dist_eq_norm] at hyB
      exact Metric.mem_closedBall.mpr (le_of_mul_le_mul_left hyB hc)
    rw [← smul_sub, inner_smul_left, conj_trivial, abs_mul, abs_of_pos hc]
    have := mul_le_mul_of_nonneg_left (h1 y ⟨hyE, hyB'⟩) hc.le
    linarith
  · intro z hz hzp
    let z₀ := c⁻¹ • z
    have hz_eq : c • z₀ = z := by simp [z₀, hc.ne']
    have hz₀B : z₀ ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      rw [show z₀ - x = c⁻¹ • (z - c • x) by simp [z₀, smul_sub, hc.ne'],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact (inv_mul_le_iff₀ hc).mpr hz
    have hz₀p : ⟪z₀ - p₀, ν⟫ = 0 := by
      have hsub : z - c • p₀ = c • (z₀ - p₀) := by rw [smul_sub, hz_eq]
      rw [hsub, inner_smul_left, conj_trivial, mul_eq_zero] at hzp
      exact hzp.resolve_left hc.ne'
    obtain ⟨y, hyE, hyd⟩ := h2 z₀ hz₀B hz₀p
    refine ⟨c • y, ⟨y, hyE, rfl⟩, ?_⟩
    rw [← hz_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hyd hc.le
    linarith

/-- Local Hausdorff perturbation bound (upper semicontinuity of `bilateralBeta`):
if `E₁` is `t`-bilaterally flat on `closedBall x₁ (r + 2 * δ)`, `dist x₁ x₂ ≤ δ`, and
`E₁, E₂` are locally `δ`-close, then `E₂` is `(t * (1 + 2 * δ / r) + 15 * δ / r)`-bilaterally
flat on `closedBall x₂ r`. -/
lemma isBilateralFlatWith_of_local_hausdorff
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin (n + 1))} {r t δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ)
    (hx : dist x₁ x₂ ≤ δ)
    (h12 : ∀ y ∈ E₁ ∩ Metric.closedBall x₁ (r + 2 * δ + t * (r + 2 * δ)),
      ∃ w ∈ E₂, dist y w ≤ δ)
    (h21 : ∀ w ∈ E₂ ∩ Metric.closedBall x₂ r, ∃ y ∈ E₁, dist w y ≤ δ)
    (hflat : IsBilateralFlatWith E₁ x₁ (r + 2 * δ) t) :
    IsBilateralFlatWith E₂ x₂ r (t * (1 + 2 * δ / r) + 15 * δ / r) := by
  obtain ⟨ht, p₀, ν, hν, hp₀, h1, h2⟩ := hflat
  have hr2 : 0 < r + 2 * δ := by linarith
  have hr4 : 0 < r + 4 * δ := by linarith
  let c : ℝ := r / (r + 4 * δ)
  have hc0 : 0 ≤ c := div_nonneg hr.le hr4.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) hr4.le
  let p₁ : EuclideanSpace ℝ (Fin (n + 1)) := x₂ + c • (p₀ - x₂)
  have hp₀x₂ : dist p₀ x₂ ≤ (r + 4 * δ) / 2 := by
    have htri := dist_triangle p₀ x₁ x₂
    linarith
  have hp₁ : dist p₁ x₂ ≤ r / 2 := by
    rw [dist_eq_norm, show p₁ - x₂ = c • (p₀ - x₂) by simp [p₁], norm_smul,
      Real.norm_of_nonneg hc0, ← dist_eq_norm]
    have hmul : c * dist p₀ x₂ ≤ c * ((r + 4 * δ) / 2) :=
      mul_le_mul_of_nonneg_left hp₀x₂ hc0
    have hcalc : c * ((r + 4 * δ) / 2) = r / 2 := by
      simp only [c]; field_simp [hr4.ne']
    linarith
  have hp₁p₀ : dist p₁ p₀ ≤ 2 * δ := by
    rw [dist_eq_norm]
    have hsub : p₁ - p₀ = (1 - c) • (x₂ - p₀) := by
      simp only [p₁]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm x₂ p₀]
    have h1c : 1 - c = 4 * δ / (r + 4 * δ) := by
      simp only [c]; field_simp [hr4.ne']; ring
    rw [h1c]
    have hcoef_nn : 0 ≤ 4 * δ / (r + 4 * δ) := div_nonneg (by linarith) hr4.le
    have hmul : (4 * δ / (r + 4 * δ)) * dist p₀ x₂ ≤
        (4 * δ / (r + 4 * δ)) * ((r + 4 * δ) / 2) :=
      mul_le_mul_of_nonneg_left hp₀x₂ hcoef_nn
    have hcalc : (4 * δ / (r + 4 * δ)) * ((r + 4 * δ) / 2) = 2 * δ := by
      field_simp [hr4.ne']; ring
    linarith
  have htr_eq : (t * (1 + 2 * δ / r) + 15 * δ / r) * r = t * (r + 2 * δ) + 15 * δ := by
    field_simp [hr.ne']
  refine ⟨by positivity, p₁, ν, hν, hp₁, ?_, ?_⟩
  · intro w ⟨hwE₂, hwB₂⟩
    obtain ⟨y, hyE₁, hwy⟩ := h21 w ⟨hwE₂, hwB₂⟩
    have hyB₁ : y ∈ Metric.closedBall x₁ (r + 2 * δ) := by
      rw [Metric.mem_closedBall]
      calc dist y x₁ ≤ dist y w + dist w x₂ + dist x₂ x₁ := by
            linarith [dist_triangle y w x₂, dist_triangle y x₂ x₁]
        _ ≤ δ + r + δ := by
            rw [dist_comm y w, dist_comm x₂ x₁]
            linarith [hwy, Metric.mem_closedBall.mp hwB₂, hx]
        _ = r + 2 * δ := by ring
    have hy_in : |⟪y - p₀, ν⟫| ≤ t * (r + 2 * δ) := h1 y ⟨hyE₁, hyB₁⟩
    have hsplit : w - p₁ = (y - p₀) + (w - y) + (p₀ - p₁) := by abel
    rw [hsplit, inner_add_left, inner_add_left, htr_eq]
    have ha1 : |⟪w - y, ν⟫| ≤ δ := by
      have hcs := abs_real_inner_le_norm (w - y) ν
      rw [hν, mul_one, ← dist_eq_norm] at hcs
      exact hcs.trans hwy
    have ha2 : |⟪p₀ - p₁, ν⟫| ≤ 2 * δ := by
      have hcs := abs_real_inner_le_norm (p₀ - p₁) ν
      rw [hν, mul_one, ← dist_eq_norm, dist_comm] at hcs
      exact hcs.trans hp₁p₀
    calc |⟪y - p₀, ν⟫ + ⟪w - y, ν⟫ + ⟪p₀ - p₁, ν⟫|
        ≤ |⟪y - p₀, ν⟫ + ⟪w - y, ν⟫| + |⟪p₀ - p₁, ν⟫| := abs_add_le _ _
      _ ≤ |⟪y - p₀, ν⟫| + |⟪w - y, ν⟫| + |⟪p₀ - p₁, ν⟫| := by
          linarith [abs_add_le ⟪y - p₀, ν⟫ ⟪w - y, ν⟫]
      _ ≤ t * (r + 2 * δ) + δ + 2 * δ := by linarith
      _ ≤ t * (r + 2 * δ) + 15 * δ := by linarith
  · intro z hzB₂ hzp₁
    have hzB₁ : z ∈ Metric.closedBall x₁ (r + 2 * δ) := by
      rw [Metric.mem_closedBall]
      have htri := dist_triangle z x₂ x₁
      rw [dist_comm x₂ x₁] at htri
      linarith [Metric.mem_closedBall.mp hzB₂, hx]
    have hz_off : |⟪z - p₀, ν⟫| ≤ 2 * δ := by
      have hsplit : z - p₀ = (z - p₁) + (p₁ - p₀) := by abel
      rw [hsplit, inner_add_left, hzp₁, zero_add]
      have hcs := abs_real_inner_le_norm (p₁ - p₀) ν
      rw [hν, mul_one, ← dist_eq_norm] at hcs
      exact hcs.trans hp₁p₀
    obtain ⟨z', hz'B₁, hz'P₀, hz'z⟩ :=
      exists_proj_on_hyperplane_in_closedBall hr2 hν hp₀ hzB₁
    obtain ⟨y, hyE₁, hyz'⟩ := h2 z' hz'B₁ hz'P₀
    have hyB₁ : y ∈ Metric.closedBall x₁ (r + 2 * δ + t * (r + 2 * δ)) := by
      rw [Metric.mem_closedBall]
      have htri := dist_triangle y z' x₁
      linarith [hyz', Metric.mem_closedBall.mp hz'B₁]
    obtain ⟨w, hwE₂, hyw⟩ := h12 y ⟨hyE₁, hyB₁⟩
    refine ⟨w, hwE₂, ?_⟩
    rw [htr_eq]
    have htri1 := dist_triangle w y z'
    have htri2 := dist_triangle w z' z
    rw [dist_comm w y] at htri1
    linarith [hyw, hyz', hz'z, hz_off]

end BilateralBeta

end MeasureTheory
