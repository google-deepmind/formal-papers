module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset

/-!
# Discrete Riesz Energy and Minimum Pairwise Distance

This module develops the theory of unordered-pair discrete Riesz `s`-energy and minimum
pairwise distance on finite subsets of metric and pseudometric spaces under standard Lean
axioms. Given a finite subset `S` of a space with a distance function and a real exponent `s`,
the discrete Riesz `s`-energy sums `dist u v ^ (-s)` over all unordered pairs of distinct
points of `S` (vanishing when `S.card ≤ 1`), while the minimum pairwise distance takes the
infimum of `edist u v` over distinct pairs of `S` (equal to `⊤` when `S.card ≤ 1`).

We establish subset monotonicity, disjoint-union decomposition with cross-interaction terms,
constant cross-distance factorization, uniform upper and lower pairwise-distance bounds,
isometry invariance, positive-scalar homogeneity in normed spaces, the logarithmic threshold
characterization for inverse-power dominance, the large-exponent convergence of discrete Riesz
`s`-energy minimizers to minimum-pairwise-distance maximizers, and the isosceles-triple
characterization of ultrametric spaces.

## Main definitions

* `PaperLib.Metric.rieszEnergy`: unordered-pair discrete Riesz `s`-energy of a finite set `S`.
* `PaperLib.Metric.crossRieszEnergy`: cross Riesz `s`-energy between two finite sets `A` and `B`.
* `PaperLib.Metric.minPairwiseDist`: minimum extended pairwise distance of a finite set `S`,
  taking value `⊤` when `S.card ≤ 1`.

## Main results

* `PaperLib.Metric.rieszEnergy_eq_sum_powersetCard_two`: equivalence with the sum over
  two-element subsets of `S`.
* `PaperLib.Metric.rieszEnergy_disjoint_union_of_dist_eq`: additive decomposition for disjoint
  finite sets at constant cross distance.
* `PaperLib.Metric.rieszEnergy_image_smul`: scaling homogeneity `E_s(c • S) = c ^ (-s) E_s(S)`.
* `PaperLib.Metric.mul_rpow_neg_lt_rpow_neg_iff`: logarithmic threshold characterization of
  `c * b ^ (-u) < a ^ (-u)`.
* `PaperLib.Metric.exists_forall_ge_minPairwiseDist_max_of_rieszEnergy_min`: for large `s`,
  every minimizer of `rieszEnergy s` among `k`-subsets of a finite set maximizes
  `minPairwiseDist`.
* `PaperLib.Metric.isUltrametricDist_iff_two_largest_eq`: a pseudometric is an ultrametric if
  and only if in every triple of points the two largest pairwise distances coincide.

## References

* S. V. Borodachov, D. P. Hardin, and E. B. Saff, *Discrete Energy on Rectifiable Sets*,
  Springer Monographs in Mathematics, Springer, New York, 2019, Chapters 2–3,
  doi:10.1007/978-0-387-84808-0.
* J. S. Brauchart and P. J. Grabner, *Distributing many points on spheres: minimal energy and
  designs*, Journal of Complexity 31 (2015), no. 3, 293–326, doi:10.1016/j.jco.2015.02.001.
* Michael T. M. Emmerich, Ksenia Pereverdieva, André Deutz, *On the Complexity of Minimum Riesz
  s-Energy Subset Selection in Euclidean and Ultrametric Spaces*, arXiv:2605.04715 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace PaperLib.Metric

section Dist

variable {X : Type*} [Dist X]

/-- Unordered-pair discrete Riesz `s`-energy of a finite subset `S`, defined as half the sum
of `dist u v ^ (-s)` over all ordered pairs `(u, v)` of distinct elements of `S`, and hence
equal to `0` when `S.card ≤ 1`. -/
noncomputable def rieszEnergy (s : ℝ) (S : Finset X) : ℝ :=
  let _ : DecidableEq X := Classical.typeDecidableEq X
  (∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s)) / 2

/-- Cross Riesz `s`-energy `∑ a ∈ A, ∑ b ∈ B, dist a b ^ (-s)` between two finite sets. -/
noncomputable def crossRieszEnergy (s : ℝ) (A B : Finset X) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, dist a b ^ (-s)

private theorem offDiag_congr {α : Type*} (inst₁ inst₂ : DecidableEq α) (S : Finset α) :
    (let _ := inst₁; S.offDiag) = (let _ := inst₂; S.offDiag) := by
  cases Subsingleton.elim inst₁ inst₂; rfl

/-- Ordered off-diagonal formula for `rieszEnergy` under any `DecidableEq` instance. -/
theorem rieszEnergy_eq_sum_offDiag_div_two (s : ℝ) (S : Finset X) :
    let _ : DecidableEq X := Classical.typeDecidableEq X
    rieszEnergy s S = (∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s)) / 2 := by
  rfl

/-- Iterated sum representation `E_s(S) = (1 / 2) * ∑ u ∈ S, ∑ v ∈ S \ {u}, dist u v ^ (-s)`. -/
theorem rieszEnergy_eq_half_sum_erase [inst : DecidableEq X] (s : ℝ) (S : Finset X) :
    rieszEnergy s S = (1 / 2 : ℝ) * ∑ u ∈ S, ∑ v ∈ S.erase u, dist u v ^ (-s) := by
  rw [rieszEnergy, offDiag_congr (Classical.typeDecidableEq X) inst S, div_eq_inv_mul, one_div]
  congr 1
  calc
    ∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s)
        = ∑ p ∈ S ×ˢ S, if p.1 = p.2 then (0 : ℝ) else dist p.1 p.2 ^ (-s) := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext ⟨u, v⟩
          simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
    _ = ∑ u ∈ S, ∑ v ∈ S, if u = v then (0 : ℝ) else dist u v ^ (-s) :=
          Finset.sum_product S S fun p ↦ if p.1 = p.2 then (0 : ℝ) else dist p.1 p.2 ^ (-s)
    _ = ∑ u ∈ S, ∑ v ∈ S.erase u, dist u v ^ (-s) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]

/-- The discrete Riesz energy of the empty set is `0`. -/
@[simp]
theorem rieszEnergy_empty (s : ℝ) : rieszEnergy s (∅ : Finset X) = 0 := by
  classical
  simp only [rieszEnergy_eq_sum_offDiag_div_two, Finset.offDiag_empty, Finset.sum_empty, zero_div]

/-- The discrete Riesz energy of a singleton is `0`. -/
@[simp]
theorem rieszEnergy_singleton (s : ℝ) (x : X) : rieszEnergy s ({x} : Finset X) = 0 := by
  classical
  simp only [rieszEnergy_eq_sum_offDiag_div_two, Finset.offDiag_singleton, Finset.sum_empty,
    zero_div]

/-- Any finite subset of cardinality at most `1` has discrete Riesz energy `0`. -/
theorem rieszEnergy_of_card_le_one (s : ℝ) {S : Finset X} (hS : S.card ≤ 1) :
    rieszEnergy s S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact rieszEnergy_empty s
  · have hSeq : S = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ Finset.card_le_one.mp hS y hy x hx⟩
    rw [hSeq]
    exact rieszEnergy_singleton s x

/-- Cross Riesz energy with an empty left factor vanishes. -/
@[simp]
theorem crossRieszEnergy_empty_left (s : ℝ) (B : Finset X) :
    crossRieszEnergy s ∅ B = 0 := by
  simp only [crossRieszEnergy, Finset.sum_empty]

/-- Cross Riesz energy with an empty right factor vanishes. -/
@[simp]
theorem crossRieszEnergy_empty_right (s : ℝ) (A : Finset X) :
    crossRieszEnergy s A ∅ = 0 := by
  simp only [crossRieszEnergy, Finset.sum_empty, Finset.sum_const_zero]

/-- When all cross distances between `A` and `B` equal `Δ`, the cross Riesz `s`-energy reduces
to `|A| * |B| * Δ ^ (-s)`. -/
theorem crossRieszEnergy_eq_card_mul_rpow (s : ℝ) {A B : Finset X} {Δ : ℝ}
    (hΔ : ∀ a ∈ A, ∀ b ∈ B, dist a b = Δ) :
    crossRieszEnergy s A B = (A.card : ℝ) * (B.card : ℝ) * Δ ^ (-s) := by
  unfold crossRieszEnergy
  have hsum : (∑ a ∈ A, ∑ b ∈ B, dist a b ^ (-s)) = ∑ _a ∈ A, ∑ _b ∈ B, Δ ^ (-s) :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hΔ a ha b hb]
  rw [hsum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Dist

section EDist

variable {X : Type*} [EDist X]

/-- Minimum extended pairwise distance `min_{u ≠ v ∈ S} edist u v` of a finite subset `S`,
with convention `minPairwiseDist S = ⊤` when `S.card ≤ 1`. -/
noncomputable def minPairwiseDist (S : Finset X) : ℝ≥0∞ :=
  let _ : DecidableEq X := Classical.typeDecidableEq X
  S.offDiag.inf fun p ↦ edist p.1 p.2

/-- Off-diagonal infimum formula for `minPairwiseDist`. -/
theorem minPairwiseDist_eq_inf_offDiag (S : Finset X) :
    let _ : DecidableEq X := Classical.typeDecidableEq X
    minPairwiseDist S = S.offDiag.inf fun p ↦ edist p.1 p.2 := by
  rfl

/-- The minimum pairwise distance of the empty set is `⊤`. -/
@[simp]
theorem minPairwiseDist_empty : minPairwiseDist (∅ : Finset X) = ⊤ := by
  classical
  simp only [minPairwiseDist_eq_inf_offDiag, Finset.offDiag_empty, Finset.inf_empty]

/-- The minimum pairwise distance of a singleton is `⊤`. -/
@[simp]
theorem minPairwiseDist_singleton (x : X) : minPairwiseDist ({x} : Finset X) = ⊤ := by
  classical
  simp only [minPairwiseDist_eq_inf_offDiag, Finset.offDiag_singleton, Finset.inf_empty]

/-- Any finite subset with at most one element has minimum pairwise distance `⊤`. -/
theorem minPairwiseDist_of_card_le_one {S : Finset X} (hS : S.card ≤ 1) :
    minPairwiseDist S = ⊤ := by
  classical
  rw [minPairwiseDist_eq_inf_offDiag]
  have hemp : S.offDiag = ∅ :=
    Finset.eq_empty_of_forall_notMem fun p hp ↦
      (Finset.mem_offDiag.mp hp).2.2
        (Finset.card_le_one.mp hS p.1 (Finset.mem_offDiag.mp hp).1 p.2
          (Finset.mem_offDiag.mp hp).2.1)
  rw [hemp, Finset.inf_empty]

/-- Minimum pairwise distance is antitone under subset inclusion. -/
@[gcongr]
theorem minPairwiseDist_anti {S T : Finset X} (hST : S ⊆ T) :
    minPairwiseDist T ≤ minPairwiseDist S := by
  classical
  rw [minPairwiseDist_eq_inf_offDiag, minPairwiseDist_eq_inf_offDiag]
  exact Finset.inf_mono (Finset.offDiag_mono hST)

/-- Minimum pairwise distance bounds `edist u v` from below for any distinct `u, v ∈ S`. -/
theorem minPairwiseDist_le_edist {S : Finset X} {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) : minPairwiseDist S ≤ edist u v := by
  classical
  rw [minPairwiseDist_eq_inf_offDiag]
  have hmem : (u, v) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
  exact Finset.inf_le (f := fun p : X × X ↦ edist p.1 p.2) hmem

/-- Lower-bound characterization of `minPairwiseDist`. -/
theorem le_minPairwiseDist_iff {S : Finset X} {d : ℝ≥0∞} :
    d ≤ minPairwiseDist S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ edist u v := by
  classical
  rw [minPairwiseDist_eq_inf_offDiag, Finset.le_inf_iff]
  constructor
  · intro h u hu v hv huv
    exact h (u, v) (Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩)
  · rintro h ⟨u, v⟩ hp
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
    exact h u hu v hv huv

/-- Every finite subset with at least two elements attains its minimum pairwise distance. -/
theorem exists_mem_edist_eq_minPairwiseDist {S : Finset X} (hS : 1 < S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edist u v = minPairwiseDist S := by
  classical
  rw [minPairwiseDist_eq_inf_offDiag]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hS
  have hne : S.offDiag.Nonempty := ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.exists_mem_eq_inf S.offDiag hne fun p ↦ edist p.1 p.2
  obtain ⟨ha, hb, hne'⟩ := Finset.mem_offDiag.mp hab
  exact ⟨a, ha, b, hb, hne', heq.symm⟩

end EDist

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The minimum pairwise distance of a two-element subset `{u, v}` is `edist u v`. -/
theorem minPairwiseDist_pair [DecidableEq X] {u v : X} (huv : u ≠ v) :
    minPairwiseDist ({u, v} : Finset X) = edist u v := by
  refine le_antisymm ?_ (le_minPairwiseDist_iff.mpr ?_)
  · exact minPairwiseDist_le_edist (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact le_rfl
    · rw [edist_comm]
    · exact (hab rfl).elim

/-- The discrete Riesz `s`-energy of a two-element subset `{u, v}` is `dist u v ^ (-s)`. -/
theorem rieszEnergy_pair [DecidableEq X] (s : ℝ) {u v : X} (huv : u ≠ v) :
    rieszEnergy s ({u, v} : Finset X) = dist u v ^ (-s) := by
  rw [rieszEnergy_eq_half_sum_erase, Finset.sum_pair huv]
  have h1 : ({u, v} : Finset X).erase u = {v} := by
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr huv)]
  have h2 : ({u, v} : Finset X).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr huv.symm)]
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton, dist_comm v u]
  ring

/-- Unordered-pair sum representation: `rieszEnergy s S` is the sum of `d(u, v) ^ (-s)` over
all two-element subsets `{u, v} ⊆ S`. -/
theorem rieszEnergy_eq_sum_powersetCard_two (s : ℝ) (S : Finset X) :
    rieszEnergy s S = ∑ t ∈ S.powersetCard 2, (minPairwiseDist t).toReal ^ (-s) := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two, div_eq_iff (two_ne_zero' ℝ)]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := fun p : X × X ↦ ({p.1, p.2} : Finset X))
    (s := S.offDiag) (t := S.powersetCard 2)
    (fun p hp ↦ by
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · exact (Finset.mem_singleton.mp hx) ▸ h2)
    (fun p ↦ dist p.1 p.2 ^ (-s))
  rw [← hfib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨htS, htc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp htc
  have hu : u ∈ S := htS (Finset.mem_insert_self u {v})
  have hv : v ∈ S := htS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hfilt : ({p ∈ S.offDiag | ({p.1, p.2} : Finset X) = {u, v}} : Finset (X × X)) =
      {(u, v), (v, u)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hab⟩, heq⟩
      have ha : a = u ∨ a = v := by
        have hmem : a ∈ ({u, v} : Finset X) := heq ▸ Finset.mem_insert_self a {b}
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
      have hb : b = u ∨ b = v := by
        have hmem : b ∈ ({u, v} : Finset X) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hab rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hu, hv, huv⟩, rfl⟩
      · exact ⟨⟨hv, hu, huv.symm⟩, Finset.pair_comm a b⟩
  rw [hfilt, Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1),
    minPairwiseDist_pair huv, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm v u]
  ring

/-- Discrete Riesz energy is always nonnegative. -/
theorem rieszEnergy_nonneg (s : ℝ) (S : Finset X) : 0 ≤ rieszEnergy s S := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) zero_le_two

/-- Cross Riesz energy is always nonnegative. -/
theorem crossRieszEnergy_nonneg (s : ℝ) (A B : Finset X) : 0 ≤ crossRieszEnergy s A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _

/-- Cross Riesz energy is symmetric in its two set arguments. -/
theorem crossRieszEnergy_comm (s : ℝ) (A B : Finset X) :
    crossRieszEnergy s A B = crossRieszEnergy s B A := by
  unfold crossRieszEnergy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [dist_comm]

/-- Discrete Riesz energy is monotone with respect to subset inclusion. -/
@[gcongr]
theorem rieszEnergy_mono (s : ℝ) {S T : Finset X} (hST : S ⊆ T) :
    rieszEnergy s S ≤ rieszEnergy s T := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two, rieszEnergy_eq_sum_offDiag_div_two]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.offDiag_mono hST)
      fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg _)
    zero_le_two

/-- Disjoint-union decomposition of discrete Riesz `s`-energy into self-energies and cross
Riesz `s`-energy. -/
theorem rieszEnergy_disjoint_union [DecidableEq X] (s : ℝ) {A B : Finset X}
    (hAB : Disjoint A B) :
    rieszEnergy s (A ∪ B) = rieszEnergy s A + rieszEnergy s B + crossRieszEnergy s A B := by
  rw [rieszEnergy_eq_sum_offDiag_div_two, rieszEnergy_eq_sum_offDiag_div_two,
    rieszEnergy_eq_sum_offDiag_div_two]
  have hpart : (A ∪ B).offDiag = A.offDiag ∪ B.offDiag ∪ (A ×ˢ B ∪ B ×ˢ A) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
    constructor
    · rintro ⟨hu | hu, hv | hv, huv⟩
      · exact Or.inl (Or.inl ⟨hu, hv, huv⟩)
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inr ⟨hu, hv⟩)
      · exact Or.inl (Or.inr ⟨hu, hv, huv⟩)
    · rintro ((⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩))
      · exact ⟨Or.inl hu, Or.inl hv, huv⟩
      · exact ⟨Or.inr hu, Or.inr hv, huv⟩
      · exact ⟨Or.inl hu, Or.inr hv, fun h ↦ Finset.disjoint_left.mp hAB hu (h ▸ hv)⟩
      · exact ⟨Or.inr hu, Or.inl hv, fun h ↦ Finset.disjoint_left.mp hAB hv (h.symm ▸ hu)⟩
  have hd1 : Disjoint A.offDiag B.offDiag :=
    Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦
      Finset.disjoint_left.mp hAB (Finset.mem_offDiag.mp h1).1 (Finset.mem_offDiag.mp h2).1
  have hd2 : Disjoint (A ×ˢ B) (B ×ˢ A) :=
    Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦
      Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hd3 : Disjoint (A.offDiag ∪ B.offDiag) (A ×ˢ B ∪ B ×ˢ A) := by
    refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ ?_
    simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_product] at h1 h2
    rcases h1 with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;> rcases h2 with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · exact Finset.disjoint_left.mp hAB hv hv'
    · exact Finset.disjoint_left.mp hAB hu hu'
    · exact Finset.disjoint_left.mp hAB hu' hu
    · exact Finset.disjoint_left.mp hAB hv' hv
  rw [hpart, Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2,
    Finset.sum_product, Finset.sum_product]
  have hsym : (∑ b ∈ B, ∑ a ∈ A, dist b a ^ (-s)) = crossRieszEnergy s A B := by
    change crossRieszEnergy s B A = crossRieszEnergy s A B
    exact crossRieszEnergy_comm s B A
  rw [hsym]
  change (_ + _ + (crossRieszEnergy s A B + crossRieszEnergy s A B)) / 2 = _
  ring

/-- Ultrametric constant-cross-distance formula: when `A` and `B` are disjoint and every pair
`(a, b) ∈ A × B` lies at distance `Δ`, `E_s(A ∪ B) = E_s(A) + E_s(B) + |A| * |B| * Δ ^ (-s)`. -/
theorem rieszEnergy_disjoint_union_of_dist_eq [DecidableEq X] (s : ℝ) {A B : Finset X}
    {Δ : ℝ} (hAB : Disjoint A B) (hΔ : ∀ a ∈ A, ∀ b ∈ B, dist a b = Δ) :
    rieszEnergy s (A ∪ B) =
      rieszEnergy s A + rieszEnergy s B + (A.card : ℝ) * (B.card : ℝ) * Δ ^ (-s) := by
  rw [rieszEnergy_disjoint_union s hAB, crossRieszEnergy_eq_card_mul_rpow s hΔ]

/-- Incremental cost of inserting a new point `x ∉ S` into a finite subset `S`. -/
theorem rieszEnergy_insert [DecidableEq X] (s : ℝ) {x : X} {S : Finset X} (hx : x ∉ S) :
    rieszEnergy s (insert x S) = rieszEnergy s S + ∑ y ∈ S, dist x y ^ (-s) := by
  have hdisj : Disjoint ({x} : Finset X) S := Finset.disjoint_singleton_left.mpr hx
  have hunion : insert x S = ({x} : Finset X) ∪ S := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  rw [hunion, rieszEnergy_disjoint_union s hdisj, rieszEnergy_singleton, zero_add,
    crossRieszEnergy, Finset.sum_singleton]

/-- Inverse-power monotonicity: if `0 < s` and `0 < a ≤ b`, then `b ^ (-s) ≤ a ^ (-s)`. -/
theorem rpow_neg_le_rpow_neg_of_le {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs.le)

/-- Strict inverse-power monotonicity: if `0 < s` and `0 < a < b`, then `b ^ (-s) < a ^ (-s)`. -/
theorem rpow_neg_lt_rpow_neg_of_lt {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b) :
    b ^ (-s) < a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans hab).le, Real.rpow_neg ha.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_lt_rpow ha.le hab hs)

private theorem mul_self_sub_eq_two_mul_choose_two (m : ℕ) :
    ((m * m - m : ℕ) : ℝ) = 2 * (m.choose 2 : ℝ) := by
  rw [Nat.choose_two_right]
  rcases m with _ | n
  · simp
  · have hdiv : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    have hnat : (n + 1) * (n + 1) - (n + 1) = 2 * ((n + 1) * n / 2) := by omega
    exact_mod_cast hnat

/-- Upper bound on `rieszEnergy s S` when all distinct pairs in `S` have distance at least
`D > 0`: `E_s(S) ≤ (S.card.choose 2) * D ^ (-s)`. -/
theorem rieszEnergy_le_choose_mul_rpow {s D : ℝ} (hs : 0 < s) (hD : 0 < D) {S : Finset X}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → D ≤ dist u v) :
    rieszEnergy s S ≤ (S.card.choose 2 : ℝ) * D ^ (-s) := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two]
  calc
    (∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s)) / 2
        ≤ (∑ _p ∈ S.offDiag, D ^ (-s)) / 2 := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) zero_le_two
          obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
          exact rpow_neg_le_rpow_neg_of_le hs hD (hS p.1 hu p.2 hv huv)
    _ = (S.card.choose 2 : ℝ) * D ^ (-s) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
            mul_self_sub_eq_two_mul_choose_two]
          ring

/-- Single-pair lower bound on `rieszEnergy s S`: any distinct pair `u, v ∈ S` with
`0 < dist u v ≤ δ` contributes at least `δ ^ (-s)` to `E_s(S)`. -/
theorem rpow_le_rieszEnergy_of_dist_le {s δ : ℝ} (hs : 0 < s) {S : Finset X} {u v : X}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hpos : 0 < dist u v) (hle : dist u v ≤ δ) :
    δ ^ (-s) ≤ rieszEnergy s S := by
  classical
  calc
    δ ^ (-s) ≤ dist u v ^ (-s) := rpow_neg_le_rpow_neg_of_le hs hpos hle
    _ = rieszEnergy s ({u, v} : Finset X) := (rieszEnergy_pair s huv).symm
    _ ≤ rieszEnergy s S := by
          refine rieszEnergy_mono s fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hu
          · exact (Finset.mem_singleton.mp hx) ▸ hv

/-- Discrete Riesz energy is invariant under isometric embeddings. -/
theorem rieszEnergy_map_isometry {Y : Type*} [PseudoMetricSpace Y] (s : ℝ) {f : X ↪ Y}
    (hf : Isometry f) (S : Finset X) :
    rieszEnergy s (S.map f) = rieszEnergy s S := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two, rieszEnergy_eq_sum_offDiag_div_two]
  congr 1
  symm
  refine Finset.sum_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_map_of_mem f ha, Finset.mem_map_of_mem f hb,
      f.injective.ne hab⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    exact Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, fun h : a = b ↦ huv (congrArg f h)⟩, rfl⟩
  · rintro ⟨a, b⟩ _
    rw [hf.dist_eq]

/-- Scaling homogeneity of discrete Riesz `s`-energy in a real normed space:
`E_s(c • S) = c ^ (-s) * E_s(S)` for every `c > 0`. -/
theorem rieszEnergy_image_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [inst : DecidableEq E] (s : ℝ) {c : ℝ} (hc : 0 < c) (S : Finset E) :
    rieszEnergy s (S.image (c • ·)) = c ^ (-s) * rieszEnergy s S := by
  have hinj : Function.Injective (fun x : E ↦ c • x) := smul_right_injective E hc.ne'
  rw [rieszEnergy, rieszEnergy,
    offDiag_congr (Classical.typeDecidableEq E) inst (S.image (c • ·)),
    offDiag_congr (Classical.typeDecidableEq E) inst S, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p _ ↦ (c • p.1, c • p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv, hinj.ne huv⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (hinj (Prod.mk.inj h).1) (hinj (Prod.mk.inj h).2)
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, fun h : u = v ↦ hab (congrArg (c • ·) h)⟩, rfl⟩
  · rintro ⟨u, v⟩ _
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [Real.mul_rpow hc.le (norm_nonneg _)]

/-- Isosceles-triple characterization of ultrametric spaces: a pseudometric satisfies the strong
triangle inequality `dist x z ≤ max (dist x y) (dist y z)` for all `x, y, z` if and only if for
every triple of points the two largest pairwise distances are equal. -/
theorem isUltrametricDist_iff_two_largest_eq :
    IsUltrametricDist X ↔
      ∀ x y z : X,
        (dist x y = dist y z ∧ dist x z ≤ dist x y) ∨
        (dist x z = dist y z ∧ dist x y ≤ dist x z) ∨
        (dist x y = dist x z ∧ dist y z ≤ dist x y) := by
  constructor
  · intro h x y z
    have hxz : dist x z ≤ max (dist x y) (dist y z) := h.dist_triangle_max x y z
    have hxy : dist x y ≤ max (dist x z) (dist z y) := by
      simpa only [dist_comm z y] using h.dist_triangle_max x z y
    have hyz : dist y z ≤ max (dist y x) (dist x z) := by
      simpa only [dist_comm y x] using h.dist_triangle_max y x z
    rw [dist_comm z y] at hxy
    rw [dist_comm y x] at hyz
    rcases le_total (dist x y) (dist y z) with h1 | h1 <;>
      rcases le_total (dist x z) (dist y z) with h2 | h2
    · rcases le_total (dist x y) (dist x z) with h3 | h3
      · have hle : dist y z ≤ dist x z := by simpa only [max_eq_right h3] using hyz
        exact Or.inr (Or.inl ⟨le_antisymm h2 hle, h3⟩)
      · have hle : dist y z ≤ dist x y := by simpa only [max_eq_left h3] using hyz
        exact Or.inl ⟨le_antisymm h1 hle, h3⟩
    · have hle : dist x z ≤ dist y z := by simpa only [max_eq_right h1] using hxz
      exact Or.inr (Or.inl ⟨le_antisymm hle h2, h1.trans h2⟩)
    · have hle : dist x y ≤ dist y z := by simpa only [max_eq_right h2] using hxy
      exact Or.inl ⟨le_antisymm hle h1, h2.trans h1⟩
    · have hle1 : dist x z ≤ dist x y := by simpa only [max_eq_left h1] using hxz
      have hle2 : dist x y ≤ dist x z := by simpa only [max_eq_left h2] using hxy
      exact Or.inr (Or.inr ⟨le_antisymm hle2 hle1, h1⟩)
  · intro h
    refine ⟨fun x y z ↦ ?_⟩
    rcases h x y z with ⟨heq, hle⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hle.trans (le_max_left _ _)
    · exact heq.le.trans (le_max_right _ _)
    · exact heq.symm.le.trans (le_max_left _ _)

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- Any finite subset of a metric space with at least two points has strictly positive discrete
Riesz energy. -/
theorem rieszEnergy_pos_of_one_lt_card (s : ℝ) {S : Finset X} (hS : 1 < S.card) :
    0 < rieszEnergy s S := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hS
  have hpos : 0 < dist u v ^ (-s) := Real.rpow_pos_of_pos (dist_pos.mpr huv) (-s)
  refine hpos.trans_le ?_
  rw [← rieszEnergy_pair s huv]
  refine rieszEnergy_mono s fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hu
  · exact (Finset.mem_singleton.mp hx) ▸ hv

/-- Uniform lower bound on `rieszEnergy s S` in a metric space when all pairwise distances are at
most `D`: `(S.card.choose 2) * D ^ (-s) ≤ E_s(S)`. -/
theorem choose_mul_rpow_le_rieszEnergy {s D : ℝ} (hs : 0 < s) {S : Finset X}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v ≤ D) :
    (S.card.choose 2 : ℝ) * D ^ (-s) ≤ rieszEnergy s S := by
  classical
  rw [rieszEnergy_eq_sum_offDiag_div_two]
  calc
    (S.card.choose 2 : ℝ) * D ^ (-s)
        = (∑ _p ∈ S.offDiag, D ^ (-s)) / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
              mul_self_sub_eq_two_mul_choose_two]
            ring
    _ ≤ (∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s)) / 2 := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) zero_le_two
          obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
          exact rpow_neg_le_rpow_neg_of_le hs (dist_pos.mpr huv) (hS p.1 hu p.2 hv huv)

/-- Equality holds in the uniform lower bound `choose_mul_rpow_le_rieszEnergy` if and only if
every pair of distinct elements of `S` lies at distance `D`. -/
theorem rieszEnergy_le_choose_mul_rpow_iff_forall_dist_eq {s D : ℝ} (hs : 0 < s) {S : Finset X}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v ≤ D) :
    rieszEnergy s S ≤ (S.card.choose 2 : ℝ) * D ^ (-s) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dist u v = D := by
  classical
  constructor
  · intro hle u hu v hv huv
    by_contra hne
    have hlt : dist u v < D := lt_of_le_of_ne (hS u hu v hv huv) hne
    have hterm : D ^ (-s) < dist u v ^ (-s) :=
      rpow_neg_lt_rpow_neg_of_lt hs (dist_pos.mpr huv) hlt
    have hsum : (∑ _p ∈ S.offDiag, D ^ (-s)) < ∑ p ∈ S.offDiag, dist p.1 p.2 ^ (-s) :=
      Finset.sum_lt_sum
        (fun p hp ↦ by
          obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
          exact rpow_neg_le_rpow_neg_of_le hs (dist_pos.mpr hab) (hS p.1 ha p.2 hb hab))
        ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, hterm⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
      mul_self_sub_eq_two_mul_choose_two] at hsum
    rw [rieszEnergy_eq_sum_offDiag_div_two] at hle
    linarith
  · intro heq
    rcases le_or_gt S.card 1 with hc | hc
    · rw [rieszEnergy_of_card_le_one s hc]
      have h0 : S.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [h0, Nat.cast_zero, zero_mul, le_refl]
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
      have hD : 0 < D := heq u hu v hv huv ▸ dist_pos.mpr huv
      exact rieszEnergy_le_choose_mul_rpow hs hD fun a ha b hb hab ↦ (heq a ha b hb hab).ge

/-- For a subset `S` with `2 ≤ S.card` in a metric space, `minPairwiseDist S` is finite and
strictly positive. -/
theorem toReal_minPairwiseDist_pos {S : Finset X} (hS : 1 < S.card) :
    0 < (minPairwiseDist S).toReal ∧ minPairwiseDist S ≠ ⊤ := by
  obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_mem_edist_eq_minPairwiseDist hS
  rw [← heq, edist_dist]
  exact ⟨by simpa only [ENNReal.toReal_ofReal dist_nonneg] using dist_pos.mpr huv,
    ENNReal.ofReal_ne_top⟩

/-- Logarithmic threshold characterization: for `c > 0` and `0 < a < b`,
`c * b ^ (-u) < a ^ (-u)` holds if and only if `log c / (log b - log a) < u`. -/
theorem mul_rpow_neg_lt_rpow_neg_iff {a b c u : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    c * b ^ (-u) < a ^ (-u) ↔ Real.log c / (Real.log b - Real.log a) < u := by
  have hb : 0 < b := ha.trans hab
  have hlog : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have hlpos : 0 < c * b ^ (-u) := mul_pos hc (Real.rpow_pos_of_pos hb (-u))
  have hrpos : 0 < a ^ (-u) := Real.rpow_pos_of_pos ha (-u)
  rw [← Real.log_lt_log_iff hlpos hrpos,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hb (-u)).ne',
    Real.log_rpow hb, Real.log_rpow ha, div_lt_iff₀ hlog]
  constructor <;> intro h <;> linarith

/-- Monotone persistence of the inverse-power threshold: if `u₀ > log c / (log b - log a)` and
`u ≥ u₀`, then `c * b ^ (-u) < a ^ (-u)`. -/
theorem mul_rpow_neg_lt_rpow_neg_of_le {a b c u₀ u : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hu₀ : Real.log c / (Real.log b - Real.log a) < u₀) (hu : u₀ ≤ u) :
    c * b ^ (-u) < a ^ (-u) :=
  (mul_rpow_neg_lt_rpow_neg_iff hc ha hab).mpr (hu₀.trans_le hu)

/-- Large-exponent convergence of discrete Riesz `s`-energy subset selection to minimum
pairwise distance maximization: for any finite subset `U` of a metric space and any `k : ℕ`,
there exists `s₀ > 0` such that for every `s ≥ s₀`, every minimizer of `rieszEnergy s` over
`k`-subsets of `U` also maximizes `minPairwiseDist` over `k`-subsets of `U`. -/
theorem exists_forall_ge_minPairwiseDist_max_of_rieszEnergy_min (U : Finset X) (k : ℕ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∀ S ∈ U.powersetCard k,
        (∀ T ∈ U.powersetCard k, rieszEnergy s S ≤ rieszEnergy s T) →
        ∀ T ∈ U.powersetCard k, minPairwiseDist T ≤ minPairwiseDist S := by
  classical
  rcases le_or_gt k 1 with hk | hk
  · refine ⟨1, zero_lt_one, fun s _ S hS _ T hT ↦ ?_⟩
    have hSc : S.card ≤ 1 := (Finset.mem_powersetCard.mp hS).2.trans_le hk
    have hTc : T.card ≤ 1 := (Finset.mem_powersetCard.mp hT).2.trans_le hk
    rw [minPairwiseDist_of_card_le_one hSc, minPairwiseDist_of_card_le_one hTc]
  set fam := U.powersetCard k
  rcases fam.eq_empty_or_nonempty with hemp | hfam
  · exact ⟨1, zero_lt_one, fun _ _ S hS ↦ (Finset.notMem_empty S (hemp ▸ hS)).elim⟩
  set Dstar : ℝ≥0∞ := fam.sup minPairwiseDist
  obtain ⟨Tstar, hTstar_mem, hTstar_eq⟩ := Finset.exists_mem_eq_sup fam hfam minPairwiseDist
  have hTstar_card : 1 < Tstar.card := (Finset.mem_powersetCard.mp hTstar_mem).2.symm ▸ hk
  obtain ⟨hD_pos, hD_top⟩ : 0 < Dstar.toReal ∧ Dstar ≠ ⊤ := by
    change 0 < (fam.sup minPairwiseDist).toReal ∧ fam.sup minPairwiseDist ≠ ⊤
    rw [hTstar_eq]
    exact toReal_minPairwiseDist_pos hTstar_card
  set sub := ({S ∈ fam | minPairwiseDist S < Dstar} : Finset (Finset X))
  rcases sub.eq_empty_or_nonempty with hsub_emp | hsub
  · refine ⟨1, zero_lt_one, fun _ _ S hS _ T hT ↦ ?_⟩
    have hle : minPairwiseDist S ≤ Dstar := Finset.le_sup hS
    have hnotlt : ¬minPairwiseDist S < Dstar := fun hlt ↦
      Finset.notMem_empty S (hsub_emp ▸ Finset.mem_filter.mpr ⟨hS, hlt⟩)
    have hSeq : minPairwiseDist S = Dstar := le_antisymm hle (not_lt.mp hnotlt)
    rw [hSeq]
    exact Finset.le_sup hT
  set R : ℝ≥0∞ := sub.sup minPairwiseDist
  obtain ⟨Ssub, hSsub_mem, hSsub_eq⟩ := Finset.exists_mem_eq_sup sub hsub minPairwiseDist
  obtain ⟨hSsub_fam, hSsub_lt⟩ := Finset.mem_filter.mp hSsub_mem
  have hR_lt : R < Dstar := by
    change sub.sup minPairwiseDist < Dstar
    rw [hSsub_eq]
    exact hSsub_lt
  have hSsub_card : 1 < Ssub.card := (Finset.mem_powersetCard.mp hSsub_fam).2.symm ▸ hk
  obtain ⟨hR_pos, hR_top⟩ : 0 < R.toReal ∧ R ≠ ⊤ := by
    change 0 < (sub.sup minPairwiseDist).toReal ∧ sub.sup minPairwiseDist ≠ ⊤
    rw [hSsub_eq]
    exact toReal_minPairwiseDist_pos hSsub_card
  have hR_lt_real : R.toReal < Dstar.toReal := ENNReal.toReal_strict_mono hD_top hR_lt
  have hc_pos : (0 : ℝ) < (k.choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ k))
  set s₀ : ℝ := max 1 (1 + Real.log (k.choose 2 : ℝ) / (Real.log Dstar.toReal - Real.log R.toReal))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs₀_thresh :
      Real.log (k.choose 2 : ℝ) / (Real.log Dstar.toReal - Real.log R.toReal) < s₀ :=
    lt_of_lt_of_le (lt_add_of_pos_left _ zero_lt_one) (le_max_right _ _)
  refine ⟨s₀, hs₀_pos, fun s hs S hS hmin T hT ↦ ?_⟩
  have hs_pos : 0 < s := hs₀_pos.trans_le hs
  have hT_le : minPairwiseDist T ≤ Dstar := Finset.le_sup hT
  by_contra hnot
  have hS_lt : minPairwiseDist S < Dstar := lt_of_lt_of_le (lt_of_not_ge hnot) hT_le
  have hS_sub : S ∈ sub := Finset.mem_filter.mpr ⟨hS, hS_lt⟩
  have hS_le_R : minPairwiseDist S ≤ R := Finset.le_sup hS_sub
  -- Upper bound on `rieszEnergy s Tstar`.
  have hTstar_ub : rieszEnergy s Tstar ≤ (k.choose 2 : ℝ) * Dstar.toReal ^ (-s) := by
    rw [← (Finset.mem_powersetCard.mp hTstar_mem).2]
    refine rieszEnergy_le_choose_mul_rpow hs_pos hD_pos fun u hu v hv huv ↦ ?_
    have hed : Dstar ≤ edist u v := by
      change fam.sup minPairwiseDist ≤ edist u v
      rw [hTstar_eq]
      exact minPairwiseDist_le_edist hu hv huv
    rw [edist_dist] at hed
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  -- Lower bound on `rieszEnergy s S`.
  have hScard : 1 < S.card := (Finset.mem_powersetCard.mp hS).2.symm ▸ hk
  obtain ⟨u, hu, v, hv, huv, huv_eq⟩ := exists_mem_edist_eq_minPairwiseDist hScard
  have huv_le : dist u v ≤ R.toReal := by
    have hed : edist u v ≤ R := huv_eq.le.trans hS_le_R
    rw [edist_dist] at hed
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hR_top hed
  have hS_lb : R.toReal ^ (-s) ≤ rieszEnergy s S :=
    rpow_le_rieszEnergy_of_dist_le hs_pos hu hv huv (dist_pos.mpr huv) huv_le
  -- Gap inequality between `Tstar` and `S`.
  have hgap : (k.choose 2 : ℝ) * Dstar.toReal ^ (-s) < R.toReal ^ (-s) :=
    mul_rpow_neg_lt_rpow_neg_of_le hc_pos hR_pos hR_lt_real hs₀_thresh hs
  have hS_le_Tstar : rieszEnergy s S ≤ rieszEnergy s Tstar := hmin Tstar hTstar_mem
  linarith

end MetricSpace

end PaperLib.Metric
