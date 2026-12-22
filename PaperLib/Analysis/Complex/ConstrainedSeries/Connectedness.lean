module

public import PaperLib.Analysis.Complex.ConstrainedSeries.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Nakajima's Difference Graph and Connectedness of Unit-Leading Root Sets

This module develops Nakajima's graph-theoretic criterion for local connectedness and connectedness
of the unit-leading constrained power series root set `ConstrainedPowerSeries.unitSigmaSet S` for
a finite coefficient alphabet `S : Set ℂ` containing `1`.

## Main declarations

* `ConstrainedPowerSeries.diffSet`: the difference set `S - S = {a - b | a ∈ S, b ∈ S}` of a
  complex coefficient alphabet `S`, with `diffSet_def`, `mem_diffSet`, `sub_mem_diffSet`,
  `neg_mem_diffSet`, `neg_diffSet`, and `diffSet_eq_sub`.
* `ConstrainedPowerSeries.nakajimaGraph`: the Nakajima simple graph on vertex type `S` joining
  distinct `a, b : S` whenever `((a : ℂ) - (b : ℂ)) * s ∈ diffSet S` for all `s ∈ S`, with
  `nakajimaGraph_adj` and `nakajimaGraph_adj_iff_smul_subset`.
* `ConstrainedPowerSeries.tsum_nakajima_factorization`,
  `ConstrainedPowerSeries.exists_nakajima_edge_factorization`: block-recursive coefficient
  factorization along an edge of `nakajimaGraph S`, yielding
  `G(z) = (1 - (a - b) * z ^ (m + 1)) * F(z)` on `Metric.ball (0 : ℂ) 1`.
* `ConstrainedPowerSeries.tailSeries`, `ConstrainedPowerSeries.prefixCylinder`,
  `ConstrainedPowerSeries.prefixCylinder_eq_empty_or_eq_of_isClopen`,
  `ConstrainedPowerSeries.prefixCylinder_tailSeries_zero_dichotomy`: product-space cylinder
  representation of unit-leading power series, the cylinder monochromaticity principle, and the
  Hurwitz-analytic clopen bridge lemma.
* `ConstrainedPowerSeries.locallyConnectedSpace_unitSigmaSet`: local connectedness of
  `unitSigmaSet S` when `S` is finite, `(1 : ℂ) ∈ S`, and `nakajimaGraph S` is connected.
* `ConstrainedPowerSeries.isConnected_unitSigmaSet_of_annulus_subset`: connectedness of
  `unitSigmaSet S` when `unitSigmaSet S` additionally contains an outer open annulus
  `{z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1}` (`0 ≤ L < 1`).

## References

* Jacob Kewarth, *On the Rigidity of the Roots of Power Series with Constrained Coefficients*,
  arXiv:2505.18317 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Pointwise

namespace ConstrainedPowerSeries

section NakajimaGraph

/-- The difference set $\Delta S = S - S = \{a - b : a, b \in S\}$ of a subset `S : Set ℂ`. -/
def diffSet (S : Set ℂ) : Set ℂ :=
  {d : ℂ | ∃ a ∈ S, ∃ b ∈ S, a - b = d}

/-- Definitional equation for `ConstrainedPowerSeries.diffSet`. -/
theorem diffSet_def (S : Set ℂ) :
    diffSet S = {d : ℂ | ∃ a ∈ S, ∃ b ∈ S, a - b = d} :=
  rfl

@[simp, grind =]
theorem mem_diffSet {S : Set ℂ} {d : ℂ} :
    d ∈ diffSet S ↔ ∃ a ∈ S, ∃ b ∈ S, a - b = d :=
  Iff.rfl

/-- Every difference `a - b` of elements `a, b ∈ S` belongs to `diffSet S`. -/
theorem sub_mem_diffSet {S : Set ℂ} {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    a - b ∈ diffSet S :=
  ⟨a, ha, b, hb, rfl⟩

/-- `diffSet S` is closed under negation. -/
theorem neg_mem_diffSet {S : Set ℂ} {d : ℂ} (hd : d ∈ diffSet S) : -d ∈ diffSet S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hd
  exact ⟨b, hb, a, ha, by ring⟩

/-- Negating `diffSet S` leaves it unchanged. -/
theorem neg_diffSet (S : Set ℂ) : -diffSet S = diffSet S := by
  ext d
  simp only [Set.mem_neg, mem_diffSet]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, by linear_combination -hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, by linear_combination -hab⟩

/-- `diffSet S` coincides with the pointwise set difference `S - S`. -/
theorem diffSet_eq_sub (S : Set ℂ) : diffSet S = S - S := by
  ext d
  simp only [mem_diffSet, Set.mem_sub]

/-- The Nakajima difference graph on vertex type `S : Set ℂ`, where two distinct vertices
`a, b : S` are adjacent iff `((a : ℂ) - (b : ℂ)) * s ∈ diffSet S` for every `s ∈ S`. -/
def nakajimaGraph (S : Set ℂ) : SimpleGraph S where
  Adj a b := (a : ℂ) ≠ (b : ℂ) ∧ ∀ s ∈ S, ((a : ℂ) - (b : ℂ)) * s ∈ diffSet S
  symm := ⟨fun a b hab ↦ by
    refine ⟨hab.1.symm, fun s hs ↦ ?_⟩
    have hmul : ((b : ℂ) - (a : ℂ)) * s = -(((a : ℂ) - (b : ℂ)) * s) := by ring
    rw [hmul]
    exact neg_mem_diffSet (hab.2 s hs)⟩
  loopless := ⟨fun a ha ↦ ha.1 rfl⟩

@[simp, grind =]
theorem nakajimaGraph_adj {S : Set ℂ} {a b : S} :
    (nakajimaGraph S).Adj a b ↔
      (a : ℂ) ≠ (b : ℂ) ∧ ∀ s ∈ S, ((a : ℂ) - (b : ℂ)) * s ∈ diffSet S :=
  Iff.rfl

/-- Characterization of adjacency in `nakajimaGraph S` via scalar-set inclusion into
`diffSet S`. -/
theorem nakajimaGraph_adj_iff_smul_subset {S : Set ℂ} {a b : S} :
    (nakajimaGraph S).Adj a b ↔
      (a : ℂ) ≠ (b : ℂ) ∧ ((a : ℂ) - (b : ℂ)) • S ⊆ diffSet S := by
  simp only [nakajimaGraph_adj, Set.subset_def, Set.mem_smul_set, smul_eq_mul]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rintro x ⟨s, hs, rfl⟩
    exact h s hs
  · exact fun s hs ↦ h _ ⟨s, hs, rfl⟩

end NakajimaGraph

section NakajimaFactorization

private def nakajimaSeqF {S : Set ℂ} (hone : (1 : ℂ) ∈ S) (m : ℕ) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ S) {a : ℂ} (ha : a ∈ S) (u : S → S) : ℕ → S
  | 0 => ⟨1, hone⟩
  | n + 1 =>
    if h : n < m then ⟨w ⟨n, h⟩, hw ⟨n, h⟩⟩
    else if n = m then ⟨a, ha⟩
    else u (nakajimaSeqF hone m hw ha u (n - m))
decreasing_by
  omega

private def nakajimaSeqG {S : Set ℂ} (hone : (1 : ℂ) ∈ S) (m : ℕ) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ S) {b : ℂ} (hb : b ∈ S) (v : S → S) (f : ℕ → S) : ℕ → S
  | 0 => ⟨1, hone⟩
  | n + 1 =>
    if h : n < m then ⟨w ⟨n, h⟩, hw ⟨n, h⟩⟩
    else if n = m then ⟨b, hb⟩
    else v (f (n - m))

/-- Power series factorization identity for any pair of bounded coefficient sequences `f, g`
sharing a prefix up to `m` and satisfying the block-recursive difference relation
`f (m + 1 + k) - g (m + 1 + k) = (a - b) * f k` for `k ≥ 1`. -/
theorem tsum_nakajima_factorization {S : Set ℂ} (hS : Bornology.IsBounded S)
    {m : ℕ} {a b : ℂ} {f g : ℕ → ℂ} (hf : ∀ n, f n ∈ S) (hg : ∀ n, g n ∈ S)
    (hf0 : f 0 = 1) (hprefix : ∀ j ≤ m, f j = g j)
    (hstep : f (m + 1) = a) (hgstep : g (m + 1) = b)
    (hrec : ∀ k, 1 ≤ k → f (m + 1 + k) - g (m + 1 + k) = (a - b) * f k)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n, g n * z ^ n) = (1 - (a - b) * z ^ (m + 1)) * ∑' n, f n * z ^ n := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hf_sum : Summable (fun n ↦ f n * z ^ n) := summable_powerSeries_of_isBounded hS hf hz1
  have hg_sum : Summable (fun n ↦ g n * z ^ n) := summable_powerSeries_of_isBounded hS hg hz1
  have hdiff_sum : Summable (fun n ↦ (f n - g n) * z ^ n) :=
    (hf_sum.sub hg_sum).congr fun n ↦ by ring
  have hsplit := hdiff_sum.sum_add_tsum_nat_add (m + 1)
  have hhead : ∑ j ∈ Finset.range (m + 1), (f j - g j) * z ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hprefix j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sub_self, zero_mul]
  have htail_eq :
      (fun k : ℕ ↦ (f (k + (m + 1)) - g (k + (m + 1))) * z ^ (k + (m + 1))) =
        fun k : ℕ ↦ ((a - b) * z ^ (m + 1)) * (f k * z ^ k) := by
    ext k
    have hcoeff : f (k + (m + 1)) - g (k + (m + 1)) = (a - b) * f k := by
      rcases k with _ | k
      · simp only [zero_add, hstep, hgstep, hf0, mul_one]
      · rw [add_comm (k + 1) (m + 1)]
        exact hrec (k + 1) (Nat.succ_pos k)
    rw [hcoeff, pow_add]
    ring
  have hdiff_tsum :
      (∑' n, f n * z ^ n) - ∑' n, g n * z ^ n =
        (a - b) * z ^ (m + 1) * ∑' n, f n * z ^ n := by
    calc (∑' n, f n * z ^ n) - ∑' n, g n * z ^ n
        = ∑' n, (f n - g n) * z ^ n := by
            rw [← hf_sum.tsum_sub hg_sum]
            exact tsum_congr fun n ↦ by ring
      _ = (∑ j ∈ Finset.range (m + 1), (f j - g j) * z ^ j) +
            ∑' k, (f (k + (m + 1)) - g (k + (m + 1))) * z ^ (k + (m + 1)) := hsplit.symm
      _ = ∑' k, ((a - b) * z ^ (m + 1)) * (f k * z ^ k) := by
            rw [hhead, zero_add, htail_eq]
      _ = (a - b) * z ^ (m + 1) * ∑' n, f n * z ^ n := tsum_mul_left
  linear_combination -hdiff_tsum

/-- **Block-recursive factorization along a Nakajima edge.** Given `(1 : ℂ) ∈ S`, a prefix
`w : Fin m → ℂ` in `S`, and `a, b ∈ S` with `(a - b) * s ∈ diffSet S` for all `s ∈ S`, there
exist coefficient sequences `f, g : ℕ → ℂ` in `S` matching `1` at `0`, `w` on `1..m`, `a` and `b`
at `m + 1`, and satisfying `f (m + 1 + k) - g (m + 1 + k) = (a - b) * f k` for all `k ≥ 1`.
When `S` is bounded, their power series satisfy `G(z) = (1 - (a - b) * z ^ (m + 1)) * F(z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_nakajima_edge_factorization {S : Set ℂ} (hone : (1 : ℂ) ∈ S) (m : ℕ)
    {w : Fin m → ℂ} (hw : ∀ i, w i ∈ S) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hadj : ∀ s ∈ S, (a - b) * s ∈ diffSet S) :
    ∃ f g : ℕ → ℂ, (∀ n, f n ∈ S) ∧ (∀ n, g n ∈ S) ∧ f 0 = 1 ∧ g 0 = 1 ∧
      (∀ i : Fin m, f ((i : ℕ) + 1) = w i ∧ g ((i : ℕ) + 1) = w i) ∧
      f (m + 1) = a ∧ g (m + 1) = b ∧
      (∀ k, 1 ≤ k → f (m + 1 + k) - g (m + 1 + k) = (a - b) * f k) ∧
      (Bornology.IsBounded S → ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (∑' n, g n * z ^ n) = (1 - (a - b) * z ^ (m + 1)) * ∑' n, f n * z ^ n) := by
  classical
  have huv_ex : ∀ s : S, ∃ u v : S, (u : ℂ) - (v : ℂ) = (a - b) * (s : ℂ) := fun s ↦ by
    obtain ⟨u0, hu0, v0, hv0, huv⟩ := (mem_diffSet).mp (hadj s.val s.property)
    exact ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩, huv⟩
  choose u v huv using huv_ex
  let fSub := nakajimaSeqF hone m hw ha u
  let gSub := nakajimaSeqG hone m hw hb v fSub
  let f : ℕ → ℂ := fun n ↦ (fSub n : ℂ)
  let g : ℕ → ℂ := fun n ↦ (gSub n : ℂ)
  have hf_mem : ∀ n, f n ∈ S := fun n ↦ (fSub n).property
  have hg_mem : ∀ n, g n ∈ S := fun n ↦ (gSub n).property
  have hf0 : f 0 = 1 := by simp [f, fSub, nakajimaSeqF]
  have hg0 : g 0 = 1 := by simp [g, gSub, nakajimaSeqG]
  have hprefix_fin : ∀ i : Fin m, f ((i : ℕ) + 1) = w i ∧ g ((i : ℕ) + 1) = w i := fun i ↦ by
    dsimp only [f, g, fSub, gSub]
    rw [nakajimaSeqF, nakajimaSeqG]
    simp [i.isLt]
  have hstep : f (m + 1) = a := by
    dsimp only [f, fSub]
    rw [nakajimaSeqF]
    simp
  have hgstep : g (m + 1) = b := by
    dsimp only [g, gSub]
    rw [nakajimaSeqG]
    simp
  have hrec : ∀ k, 1 ≤ k → f (m + 1 + k) - g (m + 1 + k) = (a - b) * f k := by
    intro k hk
    have h1 : ¬ (m + k < m) := by omega
    have h2 : m + k ≠ m := by omega
    have h3 : m + k - m = k := by omega
    have hm1k : m + 1 + k = (m + k) + 1 := by omega
    have hfval : f (m + 1 + k) = (u (fSub k) : ℂ) := by
      dsimp only [f, fSub]
      rw [hm1k, nakajimaSeqF]
      simp [h1, (Nat.ne_of_gt hk), h3]
    have hgval : g (m + 1 + k) = (v (fSub k) : ℂ) := by
      dsimp only [g, gSub]
      rw [hm1k, nakajimaSeqG]
      simp [h1, (Nat.ne_of_gt hk), h3]
    rw [hfval, hgval, huv (fSub k)]
  refine ⟨f, g, hf_mem, hg_mem, hf0, hg0, hprefix_fin, hstep, hgstep, hrec, ?_⟩
  intro hS z hz
  have hprefix_le : ∀ j ≤ m, f j = g j := fun j hj ↦ by
    rcases j with _ | j
    · exact hf0.trans hg0.symm
    · have hjlt : j < m := Nat.lt_of_succ_le hj
      exact (hprefix_fin ⟨j, hjlt⟩).1.trans (hprefix_fin ⟨j, hjlt⟩).2.symm
  exact tsum_nakajima_factorization hS hf_mem hg_mem hf0 hprefix_le hstep hgstep hrec hz

end NakajimaFactorization

section CylinderAndHurwitz

/-- The unit-leading power series `1 + ∑' j, (ω j : ℂ) * z ^ (j + 1)` associated with a tail
coefficient sequence `ω : ℕ → S`. -/
noncomputable def tailSeries {S : Set ℂ} (ω : ℕ → S) (z : ℂ) : ℂ :=
  1 + ∑' j : ℕ, (ω j : ℂ) * z ^ (j + 1)

/-- Definitional equation for `ConstrainedPowerSeries.tailSeries`. -/
theorem tailSeries_def {S : Set ℂ} (ω : ℕ → S) (z : ℂ) :
    tailSeries ω z = 1 + ∑' j : ℕ, (ω j : ℂ) * z ^ (j + 1) :=
  rfl

@[simp]
theorem tailSeries_zero {S : Set ℂ} (ω : ℕ → S) : tailSeries ω 0 = 1 := by
  simp [tailSeries]

/-- Expresses `∑' n, f n * z ^ n` as `tailSeries ω z` when `f 0 = 1`, `f (j + 1) = (ω j : ℂ)`, and
`S` is bounded. -/
theorem tsum_eq_tailSeries {S : Set ℂ} (hS : Bornology.IsBounded S) {f : ℕ → ℂ}
    (hf : ∀ n, f n ∈ S) (hf0 : f 0 = 1) (ω : ℕ → S) (hω : ∀ j, f (j + 1) = (ω j : ℂ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n, f n * z ^ n) = tailSeries ω z := by
  have hsum : Summable (fun n ↦ f n * z ^ n) :=
    summable_powerSeries_of_isBounded hS hf (mem_ball_zero_iff.mp hz)
  rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, hf0, tailSeries_def]
  congr 1
  exact tsum_congr fun j ↦ by rw [hω j]

/-- Membership in `unitSigmaSet S` for bounded `S` containing `1`, expressed in terms of zeros of
`tailSeries ω` on `Metric.ball (0 : ℂ) 1`. -/
theorem mem_unitSigmaSet_iff_exists_tailSeries {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hone : (1 : ℂ) ∈ S) {z : ℂ} :
    z ∈ unitSigmaSet S ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ ω : ℕ → S, tailSeries ω z = 0 := by
  rw [mem_unitSigmaSet_iff_of_isBounded hS, mem_ball_zero_iff]
  constructor
  · rintro ⟨hz, p, hp, hp0, hroot⟩
    refine ⟨hz, fun j ↦ ⟨p (j + 1), hp (j + 1)⟩, ?_⟩
    rw [← tsum_eq_tailSeries hS hp hp0 (fun j ↦ ⟨p (j + 1), hp (j + 1)⟩) (fun _ ↦ rfl)
      (mem_ball_zero_iff.mpr hz), hroot]
  · rintro ⟨hz, ω, hroot⟩
    let p : ℕ → ℂ := fun n ↦ match n with | 0 => 1 | j + 1 => (ω j : ℂ)
    have hp : ∀ n, p n ∈ S := fun n ↦ by
      cases n with
      | zero => exact hone
      | succ j => exact (ω j).property
    refine ⟨hz, p, hp, rfl, ?_⟩
    rw [tsum_eq_tailSeries hS hp rfl ω (fun _ ↦ rfl) (mem_ball_zero_iff.mpr hz), hroot]

/-- The basic prefix cylinder `{ω : ℕ → S | ∀ i : Fin m, ω i = w i}` determined by a finite
prefix `w : Fin m → S`. -/
def prefixCylinder {S : Set ℂ} (m : ℕ) (w : Fin m → S) : Set (ℕ → S) :=
  {ω : ℕ → S | ∀ i : Fin m, ω i = w i}

/-- Definitional equation for `ConstrainedPowerSeries.prefixCylinder`. -/
theorem prefixCylinder_def {S : Set ℂ} (m : ℕ) (w : Fin m → S) :
    prefixCylinder m w = {ω : ℕ → S | ∀ i : Fin m, ω i = w i} :=
  rfl

@[simp, grind =]
theorem mem_prefixCylinder {S : Set ℂ} {m : ℕ} {w : Fin m → S} {ω : ℕ → S} :
    ω ∈ prefixCylinder m w ↔ ∀ i : Fin m, ω i = w i :=
  Iff.rfl

/-- The empty-prefix cylinder equals `Set.univ`. -/
@[simp]
theorem prefixCylinder_zero {S : Set ℂ} (w : Fin 0 → S) :
    prefixCylinder 0 w = Set.univ := by
  ext ω
  simp

/-- Every prefix cylinder in `ℕ → S` is open when `S` is finite. -/
theorem isOpen_prefixCylinder {S : Set ℂ} (hfin : S.Finite) (m : ℕ) (w : Fin m → S) :
    IsOpen (prefixCylinder m w) := by
  have : Finite S := hfin.to_subtype
  have : DiscreteTopology S := Finite.instDiscreteTopology
  have heq : prefixCylinder m w = ⋂ i : Fin m, (fun ω : ℕ → S ↦ ω (i : ℕ)) ⁻¹' {w i} := by
    ext ω
    simp [Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete {w i}).preimage (continuous_apply (i : ℕ))

/-- Every prefix cylinder in `ℕ → S` is closed. -/
theorem isClosed_prefixCylinder {S : Set ℂ} (m : ℕ) (w : Fin m → S) :
    IsClosed (prefixCylinder m w) := by
  have heq : prefixCylinder m w = ⋂ i : Fin m, (fun ω : ℕ → S ↦ ω (i : ℕ)) ⁻¹' {w i} := by
    ext ω
    simp [Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply (i : ℕ))

/-- **Cylinder monochromaticity principle.** If `S` is finite and `nakajimaGraph S` is connected,
then every clopen subset `Λ` of a prefix cylinder `prefixCylinder m w` satisfying the
Nakajima-edge bridge property is either empty or equal to `prefixCylinder m w`. -/
theorem prefixCylinder_eq_empty_or_eq_of_isClopen {S : Set ℂ} (hfin : S.Finite)
    (hG : (nakajimaGraph S).Connected) {m : ℕ} {w : Fin m → S} {Λ : Set (ℕ → S)}
    (hΛ_sub : Λ ⊆ prefixCylinder m w) (hΛ_open : IsOpen Λ) (hΛ_closed : IsClosed Λ)
    (hbridge : ∀ (k : ℕ) (hmk : m ≤ k) (u : Fin k → S),
      (∀ i : Fin m, u (Fin.castLE hmk i) = w i) →
      ∀ a b : S, (nakajimaGraph S).Adj a b →
        prefixCylinder (k + 1) (Fin.snoc u a) ⊆ Λ →
        (prefixCylinder (k + 1) (Fin.snoc u b) ∩ Λ).Nonempty) :
    Λ = ∅ ∨ Λ = prefixCylinder m w := by
  classical
  have : Finite S := hfin.to_subtype
  have : DiscreteTopology S := Finite.instDiscreteTopology
  have : CompactSpace S := isCompact_iff_compactSpace.mp hfin.isCompact
  have hΛ_cpt : IsCompact Λ := hΛ_closed.isCompact
  have hcyl_cover : ∀ ω ∈ Λ, ∃ N ≥ m, prefixCylinder N (fun i : Fin N ↦ ω i) ⊆ Λ := by
    intro ω hω
    have hmem : Λ ∈ 𝓝 ω := hΛ_open.mem_nhds hω
    rw [nhds_pi, Filter.mem_pi] at hmem
    obtain ⟨I, hI, t, ht, htΛ⟩ := hmem
    let N : ℕ := max m (hI.toFinset.sup id + 1)
    refine ⟨N, le_max_left _ _, fun τ hτ ↦ htΛ fun i hi ↦ ?_⟩
    have hi_fin : i ∈ hI.toFinset := hI.mem_toFinset.mpr hi
    have hi_le : i ≤ hI.toFinset.sup id := Finset.le_sup (f := id) hi_fin
    have hi_lt : i < N := lt_of_lt_of_le (Nat.lt_succ_of_le hi_le) (le_max_right _ _)
    have hτi : τ i = ω i := (mem_prefixCylinder.mp hτ) ⟨i, hi_lt⟩
    rw [hτi]
    exact mem_of_mem_nhds (ht i)
  let N_of : (ℕ → S) → ℕ := fun ω ↦
    if hω : ω ∈ Λ then (hcyl_cover ω hω).choose else m
  let U_of : (ℕ → S) → Set (ℕ → S) := fun ω ↦
    prefixCylinder (N_of ω) (fun i : Fin (N_of ω) ↦ ω i)
  have hU_open : ∀ ω : ℕ → S, IsOpen (U_of ω) := fun ω ↦ isOpen_prefixCylinder hfin _ _
  have hΛ_in_sUnion : Λ ⊆ ⋃ ω ∈ Λ, U_of ω := fun ω hω ↦
    Set.mem_biUnion hω (by simp [U_of])
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hΛ_cpt.elim_finite_subcover_image (fun ω _ ↦ hU_open ω)
    hΛ_in_sUnion
  let Fs : Finset (ℕ → S) := hF_fin.toFinset
  let N : ℕ := max m (Fs.sup N_of)
  have hmN : m ≤ N := le_max_left _ _
  have hN_mono : ∀ u : Fin N → S, prefixCylinder N u ⊆ Λ ∨ prefixCylinder N u ∩ Λ = ∅ := by
    intro u
    by_cases hne : (prefixCylinder N u ∩ Λ).Nonempty
    · left
      obtain ⟨ω, hωu, hωΛ⟩ := hne
      obtain ⟨ω₀, hω₀F, hω₀U⟩ := Set.mem_iUnion₂.mp (hF_cov hωΛ)
      have hω₀Λ : ω₀ ∈ Λ := hF_sub hω₀F
      have hN₀_le : N_of ω₀ ≤ N :=
        le_trans (Finset.le_sup (hF_fin.mem_toFinset.mpr hω₀F)) (le_max_right _ _)
      intro τ hτu
      apply (hcyl_cover ω₀ hω₀Λ).choose_spec.2
      intro i
      have hN₀_eq : N_of ω₀ = (hcyl_cover ω₀ hω₀Λ).choose := by simp [N_of, hω₀Λ]
      have hiN_of : (i : ℕ) < N_of ω₀ := lt_of_lt_of_eq i.isLt hN₀_eq.symm
      have hiN : (i : ℕ) < N := lt_of_lt_of_le hiN_of hN₀_le
      have h1 : τ (i : ℕ) = u ⟨i, hiN⟩ := (mem_prefixCylinder.mp hτu) ⟨i, hiN⟩
      have h2 : ω (i : ℕ) = u ⟨i, hiN⟩ := (mem_prefixCylinder.mp hωu) ⟨i, hiN⟩
      have h3 : ω (i : ℕ) = ω₀ (i : ℕ) := (mem_prefixCylinder.mp hω₀U) ⟨i, hiN_of⟩
      exact h1.trans (h2.symm.trans h3)
    · right
      exact Set.not_nonempty_iff_eq_empty.mp hne
  have hdown : ∀ d : ℕ, ∀ k : ℕ, ∀ hmk : m ≤ k, k + d = N → ∀ u : Fin k → S,
      (∀ i : Fin m, u (Fin.castLE hmk i) = w i) →
      prefixCylinder k u ⊆ Λ ∨ prefixCylinder k u ∩ Λ = ∅ := by
    intro d
    induction d with
    | zero =>
      intro k _ hkd u _
      have hkN : k = N := by omega
      subst hkN
      exact hN_mono u
    | succ d ih =>
      intro k hmk hkd u huw
      have hm_succ : m ≤ k + 1 := Nat.le_succ_of_le hmk
      have hkd' : (k + 1) + d = N := by omega
      have hchild : ∀ a : S,
          prefixCylinder (k + 1) (Fin.snoc u a) ⊆ Λ ∨
            prefixCylinder (k + 1) (Fin.snoc u a) ∩ Λ = ∅ := fun a ↦ by
        refine ih (k + 1) hm_succ hkd' (Fin.snoc u a) fun i ↦ ?_
        have hcast : Fin.castLE hm_succ i = Fin.castSucc (Fin.castLE hmk i) := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc, huw i]
      have hmem_snoc : ∀ {ω : ℕ → S}, ω ∈ prefixCylinder k u →
          ω ∈ prefixCylinder (k + 1) (Fin.snoc u (ω k)) := fun {ω} hω ↦ by
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last, Fin.val_last]
        · rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hω i
      by_cases hall_empty : ∀ a : S, prefixCylinder (k + 1) (Fin.snoc u a) ∩ Λ = ∅
      · right
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hωu hωΛ
        have hbad : ω ∈ prefixCylinder (k + 1) (Fin.snoc u (ω k)) ∩ Λ :=
          ⟨hmem_snoc hωu, hωΛ⟩
        rw [hall_empty (ω k)] at hbad
        exact hbad
      · push Not at hall_empty
        obtain ⟨a₀, ha₀_ne⟩ := hall_empty
        have ha₀_sub : prefixCylinder (k + 1) (Fin.snoc u a₀) ⊆ Λ :=
          (hchild a₀).resolve_right (Set.ne_empty_iff_nonempty.mpr ha₀_ne)
        have hwalk : ∀ {x y : S} (p : (nakajimaGraph S).Walk x y),
            prefixCylinder (k + 1) (Fin.snoc u x) ⊆ Λ →
            prefixCylinder (k + 1) (Fin.snoc u y) ⊆ Λ := by
          intro x y p
          induction p with
          | nil => exact id
          | @cons x y z hadj _ ih =>
            intro hsubx
            have hne_y : (prefixCylinder (k + 1) (Fin.snoc u y) ∩ Λ).Nonempty :=
              hbridge k hmk u huw x y hadj hsubx
            exact ih ((hchild y).resolve_right (Set.ne_empty_iff_nonempty.mpr hne_y))
        have hall_sub : ∀ b : S, prefixCylinder (k + 1) (Fin.snoc u b) ⊆ Λ := fun b ↦
          hwalk (hG.preconnected a₀ b).some ha₀_sub
        left
        intro ω hωu
        exact hall_sub (ω k) (hmem_snoc hωu)
  have hm_dich := hdown (N - m) m le_rfl (Nat.add_sub_of_le hmN) w fun i ↦ rfl
  rcases hm_dich with hsub | hempty
  · right
    exact Subset.antisymm hΛ_sub hsub
  · left
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hωΛ
    have hbad : ω ∈ prefixCylinder m w ∩ Λ := ⟨hΛ_sub hωΛ, hωΛ⟩
    rw [hempty] at hbad
    exact hbad

private lemma continuousOn_tailSeries {S : Set ℂ} (hfin : S.Finite) :
    ContinuousOn (fun p : (ℕ → S) × ℂ ↦ tailSeries p.1 p.2)
      ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_le_of_isBounded hfin.isBounded
  rintro ⟨ω₀, z₀⟩ ⟨_, hz₀⟩
  obtain ⟨R, hz₀R, hR1⟩ := exists_between (mem_ball_zero_iff.mp hz₀)
  have hR0 : 0 ≤ R := (norm_nonneg z₀).trans hz₀R.le
  have hU_open : IsOpen ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R) :=
    isOpen_univ.prod isOpen_ball
  have hmemU : (ω₀, z₀) ∈ (Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R :=
    ⟨Set.mem_univ ω₀, mem_ball_zero_iff.mpr hz₀R⟩
  have hgeom : Summable (fun j : ℕ ↦ M * R ^ (j + 1)) := by
    refine ((summable_geometric_of_lt_one hR0 hR1).mul_left (M * R)).congr fun j ↦ ?_
    rw [pow_succ']
    ring
  have hsum_unif : TendstoUniformlyOn
      (fun N (p : (ℕ → S) × ℂ) ↦ ∑ j ∈ Finset.range N, (p.1 j : ℂ) * p.2 ^ (j + 1))
      (fun p : (ℕ → S) × ℂ ↦ ∑' j, (p.1 j : ℂ) * p.2 ^ (j + 1)) atTop
      ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R) := by
    refine tendstoUniformlyOn_tsum_nat hgeom fun j p hp ↦ ?_
    have hpz : ‖p.2‖ < R := mem_ball_zero_iff.mp hp.2
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hM _ (p.1 j).property) (pow_le_pow_left₀ (norm_nonneg _) hpz.le (j + 1))
      (pow_nonneg (norm_nonneg _) (j + 1)) hM0
  have hcont_partial : ∀ N : ℕ, ContinuousOn
      (fun p : (ℕ → S) × ℂ ↦ ∑ j ∈ Finset.range N, (p.1 j : ℂ) * p.2 ^ (j + 1))
      ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R) := fun N ↦ by
    refine Continuous.continuousOn ?_
    fun_prop
  have htail_cont : ContinuousOn (fun p : (ℕ → S) × ℂ ↦ ∑' j, (p.1 j : ℂ) * p.2 ^ (j + 1))
      ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R) :=
    hsum_unif.continuousOn (Eventually.of_forall hcont_partial).frequently
  have hcontOn : ContinuousOn (fun p : (ℕ → S) × ℂ ↦ tailSeries p.1 p.2)
      ((Set.univ : Set (ℕ → S)) ×ˢ Metric.ball (0 : ℂ) R) :=
    continuousOn_const.add htail_cont
  exact (hcontOn.continuousAt (hU_open.mem_nhds hmemU)).continuousWithinAt

private lemma isCompact_zeroLocus_tailSeries {S : Set ℂ} (hfin : S.Finite)
    {KΩ : Set (ℕ → S)} (hKΩ : IsCompact KΩ) {KZ : Set ℂ} (hKZ : IsCompact KZ)
    (hKZ_ball : KZ ⊆ Metric.ball (0 : ℂ) 1) :
    IsCompact {p : (ℕ → S) × ℂ | p.1 ∈ KΩ ∧ p.2 ∈ KZ ∧ tailSeries p.1 p.2 = 0} := by
  have hprod_cpt : IsCompact (KΩ ×ˢ KZ) := hKΩ.prod hKZ
  have : CompactSpace (KΩ ×ˢ KZ) := isCompact_iff_compactSpace.mp hprod_cpt
  let g : (KΩ ×ˢ KZ) → ℂ := fun q ↦ tailSeries q.val.1 q.val.2
  have hg_cont : Continuous g := by
    refine (continuousOn_tailSeries hfin).comp_continuous continuous_subtypeVal fun q ↦ ?_
    exact ⟨Set.mem_univ _, hKZ_ball q.property.2⟩
  have hclosed_sub : IsClosed (g ⁻¹' {(0 : ℂ)}) := isClosed_singleton.preimage hg_cont
  have himg_eq :
      Subtype.val '' (g ⁻¹' {(0 : ℂ)}) =
        {p : (ℕ → S) × ℂ | p.1 ∈ KΩ ∧ p.2 ∈ KZ ∧ tailSeries p.1 p.2 = 0} := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
      Set.mem_prod, exists_and_right, exists_eq_right, Set.mem_ofPred_eq, g]
    tauto
  rw [← himg_eq]
  exact hclosed_sub.isCompact.image continuous_subtypeVal

private lemma norm_tailSeries_sub_le {S : Set ℂ} {M R : ℝ} (hM : ∀ s ∈ S, ‖s‖ ≤ M)
    (hM0 : 0 ≤ M) (hR1 : R < 1) {N : ℕ} {ω ω' : ℕ → S}
    (hagree : ω' ∈ prefixCylinder (N + 1) (fun i : Fin (N + 1) ↦ ω i))
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖tailSeries ω z - tailSeries ω' z‖ ≤ 2 * M * R ^ (N + 1) / (1 - R) := by
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  have hpart_eq :
      ∑ j ∈ Finset.range (N + 1), (ω' j : ℂ) * z ^ j =
        ∑ j ∈ Finset.range (N + 1), (ω j : ℂ) * z ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(mem_prefixCylinder.mp hagree) ⟨j, Finset.mem_range.mp hj⟩]
  have htail_eq : ∀ τ : ℕ → S,
      (∑' j : ℕ, (τ j : ℂ) * z ^ (j + 1)) = z * ∑' j : ℕ, (τ j : ℂ) * z ^ j := fun τ ↦ by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_succ']; ring
  have hdiff_eq :
      tailSeries ω z - tailSeries ω' z =
        z * (((∑' j, (ω j : ℂ) * z ^ j) - ∑ j ∈ Finset.range (N + 1), (ω j : ℂ) * z ^ j) -
          ((∑' j, (ω' j : ℂ) * z ^ j) - ∑ j ∈ Finset.range (N + 1), (ω' j : ℂ) * z ^ j)) := by
    rw [tailSeries_def, tailSeries_def, htail_eq ω, htail_eq ω', hpart_eq]
    ring
  have h1 := norm_tsum_pow_sub_partialSum_le (fun j ↦ hM _ (ω j).property) hM0 hzR hR1 N
  have h2 := norm_tsum_pow_sub_partialSum_le (fun j ↦ hM _ (ω' j).property) hM0 hzR hR1 N
  rw [hdiff_eq, norm_mul]
  calc ‖z‖ *
        ‖((∑' j, (ω j : ℂ) * z ^ j) - ∑ j ∈ Finset.range (N + 1), (ω j : ℂ) * z ^ j) -
          ((∑' j, (ω' j : ℂ) * z ^ j) - ∑ j ∈ Finset.range (N + 1), (ω' j : ℂ) * z ^ j)‖
      ≤ 1 * (M * R ^ (N + 1) / (1 - R) + M * R ^ (N + 1) / (1 - R)) :=
        mul_le_mul hz1.le ((norm_sub_le _ _).trans (add_le_add h1 h2))
          (norm_nonneg _) zero_le_one
    _ = 2 * M * R ^ (N + 1) / (1 - R) := by ring

private lemma tendstoLocallyUniformlyOn_tailSeries {S : Set ℂ} (hfin : S.Finite)
    (ω : ℕ → S) :
    TendstoLocallyUniformlyOn (fun ω' z ↦ tailSeries ω' z) (tailSeries ω)
      (𝓝 ω) (Metric.ball (0 : ℂ) 1) := by
  have : Finite S := hfin.to_subtype
  have : DiscreteTopology S := Finite.instDiscreteTopology
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_le_of_isBounded hfin.isBounded
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hK hKc ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨z₀, hz₀, hzmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    set R : ℝ := ‖z₀‖
    have hR0 : 0 ≤ R := norm_nonneg z₀
    have hR1 : R < 1 := mem_ball_zero_iff.mp (hK hz₀)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have htail_lim : Tendsto (fun N : ℕ ↦ 2 * M * R ^ (N + 1) / (1 - R)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (2 * M * R / (1 - R)) * R ^ N) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1)
      refine h0.congr fun N ↦ ?_
      rw [pow_succ]
      ring
    obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds hε)).exists
    let cyl : Set (ℕ → S) := prefixCylinder (N + 1) (fun i : Fin (N + 1) ↦ ω i)
    have hcyl_mem : cyl ∈ 𝓝 ω :=
      (isOpen_prefixCylinder hfin (N + 1) _).mem_nhds fun _ ↦ rfl
    refine Filter.eventually_iff_exists_mem.mpr ⟨cyl, hcyl_mem, fun ω' hω' z hzK ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_tailSeries_sub_le hM hM0 hR1 hω' (hzmax hzK)).trans_lt hN
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

private lemma differentiableOn_tailSeries {S : Set ℂ} (hfin : S.Finite) (ω : ℕ → S) :
    DifferentiableOn ℂ (tailSeries ω) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_le_of_isBounded hfin.isBounded
  have hdiff_pow : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' j : ℕ, (ω j : ℂ) * z ^ j)
      (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_tsum_pow_of_norm_le fun j ↦ hM _ (ω j).property
  have heq : EqOn (tailSeries ω) (fun z ↦ 1 + z * ∑' j : ℕ, (ω j : ℂ) * z ^ j)
      (Metric.ball (0 : ℂ) 1) := fun z _ ↦ by
    dsimp only
    rw [tailSeries_def]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_succ']; ring
  exact ((differentiableOn_const 1).add (differentiableOn_id.mul hdiff_pow)).congr heq

/-- **Hurwitz clopen-cylinder dichotomy.** If `S` is finite with `(1 : ℂ) ∈ S` and
`nakajimaGraph S` is connected, `V ⊆ Metric.ball (0 : ℂ) 1` is open, and the zero locus of
`prefixCylinder m w`-series inside `V` is compact, then the set of `ω ∈ prefixCylinder m w`
for which `tailSeries ω` vanishes somewhere in `V` is either empty or all of
`prefixCylinder m w`. -/
theorem prefixCylinder_tailSeries_zero_dichotomy {S : Set ℂ} (hfin : S.Finite)
    (hone : (1 : ℂ) ∈ S) (hG : (nakajimaGraph S).Connected) {m : ℕ} {w : Fin m → S}
    {V : Set ℂ} (hVopen : IsOpen V) (hVsub : V ⊆ Metric.ball (0 : ℂ) 1)
    (hZ : IsCompact {z ∈ V | ∃ ω ∈ prefixCylinder m w, tailSeries ω z = 0}) :
    {ω ∈ prefixCylinder m w | ∃ z ∈ V, tailSeries ω z = 0} = ∅ ∨
      {ω ∈ prefixCylinder m w | ∃ z ∈ V, tailSeries ω z = 0} = prefixCylinder m w := by
  let cyl : Set (ℕ → S) := prefixCylinder m w
  let Z : Set ℂ := {z ∈ V | ∃ ω ∈ cyl, tailSeries ω z = 0}
  let Λ : Set (ℕ → S) := {ω ∈ cyl | ∃ z ∈ V, tailSeries ω z = 0}
  have hΛ_sub : Λ ⊆ cyl := fun _ h ↦ h.1
  have hΛ_closed : IsClosed Λ := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hfin.isCompact
    have hZ_ball : Z ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ hVsub hz.1
    have hP_cpt := isCompact_zeroLocus_tailSeries hfin (isClosed_prefixCylinder m w).isCompact
      hZ hZ_ball
    have himg : Prod.fst '' {p : (ℕ → S) × ℂ | p.1 ∈ cyl ∧ p.2 ∈ Z ∧ tailSeries p.1 p.2 = 0} =
        Λ := by
      ext ω
      simp only [Set.mem_image]
      constructor
      · rintro ⟨⟨ω', z⟩, ⟨hω', hzZ, hzero⟩, rfl⟩
        exact ⟨hω', z, hzZ.1, hzero⟩
      · rintro ⟨hω, z, hzV, hzero⟩
        exact ⟨(ω, z), ⟨hω, ⟨hzV, ω, hω, hzero⟩, hzero⟩, rfl⟩
    rw [← himg]
    exact (hP_cpt.image continuous_fst).isClosed
  have hΛ_open : IsOpen Λ := by
    refine isOpen_iff_mem_nhds.mpr fun ω ⟨hω_cyl, z₀, hz₀V, hz₀_root⟩ ↦ ?_
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hVopen z₀ hz₀V
    have hF_diff : ∀ᶠ ω' in 𝓝 ω, DifferentiableOn ℂ (tailSeries ω') (Metric.ball (0 : ℂ) 1) :=
      Eventually.of_forall (differentiableOn_tailSeries hfin)
    have hnc : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, tailSeries ω z = 0 := by
      intro hall
      have h0 := hall 0 (mem_ball_self zero_lt_one)
      rw [tailSeries_zero] at h0
      exact one_ne_zero h0
    have hhurw := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected hF_diff (tendstoLocallyUniformlyOn_tailSeries hfin ω)
      (hVsub hz₀V) hz₀_root hnc hε
    have hcyl_nhds : cyl ∈ 𝓝 ω := (isOpen_prefixCylinder hfin m w).mem_nhds hω_cyl
    filter_upwards [hcyl_nhds, hhurw] with ω' hω'_cyl ⟨z, hz_inter, hz_root⟩
    exact ⟨hω'_cyl, z, hball_sub hz_inter.2, hz_root⟩
  have hbridge : ∀ (k : ℕ) (hmk : m ≤ k) (u : Fin k → S),
      (∀ i : Fin m, u (Fin.castLE hmk i) = w i) →
      ∀ a b : S, (nakajimaGraph S).Adj a b →
        prefixCylinder (k + 1) (Fin.snoc u a) ⊆ Λ →
        (prefixCylinder (k + 1) (Fin.snoc u b) ∩ Λ).Nonempty := by
    intro k hmk u huw a b hadj hsub_a
    obtain ⟨f, g, hf_mem, hg_mem, hf0, hg0, hpref, hstep, hgstep, _, hseries⟩ :=
      exists_nakajima_edge_factorization hone k (fun i ↦ (u i).property) a.property b.property
        ((nakajimaGraph_adj.mp hadj).2)
    let ω₁ : ℕ → S := fun j ↦ ⟨f (j + 1), hf_mem (j + 1)⟩
    let ω₂ : ℕ → S := fun j ↦ ⟨g (j + 1), hg_mem (j + 1)⟩
    have hω₁_cyl : ω₁ ∈ prefixCylinder (k + 1) (Fin.snoc u a) := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · apply Subtype.ext
        simpa only [ω₁, Fin.snoc_last, Fin.val_last] using hstep
      · apply Subtype.ext
        simpa only [ω₁, Fin.snoc_castSucc, Fin.val_castSucc] using (hpref i).1
    have hω₂_cyl : ω₂ ∈ prefixCylinder (k + 1) (Fin.snoc u b) := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · apply Subtype.ext
        simpa only [ω₂, Fin.snoc_last, Fin.val_last] using hgstep
      · apply Subtype.ext
        simpa only [ω₂, Fin.snoc_castSucc, Fin.val_castSucc] using (hpref i).2
    have hω₂_base : ω₂ ∈ cyl := by
      intro i
      have h1 := hω₂_cyl (Fin.castSucc (Fin.castLE hmk i))
      rw [Fin.snoc_castSucc, Fin.val_castSucc] at h1
      exact h1.trans (huw i)
    obtain ⟨_, z, hzV, hz_root⟩ := hsub_a hω₁_cyl
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hVsub hzV
    have hF_eq : (∑' n, f n * z ^ n) = tailSeries ω₁ z :=
      tsum_eq_tailSeries hfin.isBounded hf_mem hf0 ω₁ (fun _ ↦ rfl) hz_ball
    have hG_eq : (∑' n, g n * z ^ n) = tailSeries ω₂ z :=
      tsum_eq_tailSeries hfin.isBounded hg_mem hg0 ω₂ (fun _ ↦ rfl) hz_ball
    have hz_root₂ : tailSeries ω₂ z = 0 := by
      rw [← hG_eq, hseries hfin.isBounded z hz_ball, hF_eq, hz_root, mul_zero]
    exact ⟨ω₂, hω₂_cyl, hω₂_base, z, hzV, hz_root₂⟩
  exact prefixCylinder_eq_empty_or_eq_of_isClopen hfin hG hΛ_sub hΛ_open hΛ_closed hbridge

end CylinderAndHurwitz

section ConnectednessMain

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ a ∈ s, r ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, hr₀, le_rfl, by simp⟩
  | @insert a s has ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨r, hr_pos, hr_le, hrs⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min r (f a), lt_min hr_pos ha_pos, (min_le_left _ _).trans hr_le, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hrs x hxs)

private lemma isConnected_prefixCylinder_zeroLocus {S : Set ℂ} (hfin : S.Finite)
    (hone : (1 : ℂ) ∈ S) (hG : (nakajimaGraph S).Connected) {z₀ : ℂ} {ρ : ℝ} {m : ℕ}
    {ω : ℕ → S} (hρ_ball : Metric.closedBall z₀ ρ ⊆ Metric.ball (0 : ℂ) 1)
    (hunique : ∀ z ∈ Metric.closedBall z₀ ρ, z ≠ z₀ → tailSeries ω z ≠ 0)
    (K : Set ℂ)
    (hK_eq : K = {z ∈ Metric.closedBall z₀ ρ |
      ∃ ω' ∈ prefixCylinder m (fun i : Fin m ↦ ω i), tailSeries ω' z = 0})
    (hz₀K : z₀ ∈ K) (hK_sub : K ⊆ Metric.ball z₀ ρ) (hK_cpt : IsCompact K) :
    IsConnected K := by
  let cyl : Set (ℕ → S) := prefixCylinder m (fun i : Fin m ↦ ω i)
  refine ⟨⟨z₀, hz₀K⟩, ?_⟩
  by_contra hnot
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK_cpt.isClosed] at hnot
  push Not at hnot
  obtain ⟨A₀, A₁, hA₀_cl, hA₁_cl, hK_sub_A, hA_disj, hnA₀, hnA₁⟩ := hnot
  let U₀ : Set ℂ := K ∩ A₀
  let U₁ : Set ℂ := K ∩ A₁
  have hU₀_cl : IsClosed U₀ := hK_cpt.isClosed.inter hA₀_cl
  have hU₁_cl : IsClosed U₁ := hK_cpt.isClosed.inter hA₁_cl
  have hU_union : K = U₀ ∪ U₁ := by
    ext z
    simp only [U₀, U₁, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hz ↦ (hK_sub_A hz).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hU_disj : Disjoint U₀ U₁ := hA_disj.mono inter_subset_right inter_subset_right
  have hU₀_ne : U₀.Nonempty := by
    obtain ⟨z, hzK, hzA₁⟩ := Set.not_subset.mp hnA₁
    exact ⟨z, hzK, (hK_sub_A hzK).resolve_right hzA₁⟩
  have hU₁_ne : U₁.Nonempty := by
    obtain ⟨z, hzK, hzA₀⟩ := Set.not_subset.mp hnA₀
    exact ⟨z, hzK, (hK_sub_A hzK).resolve_left hzA₀⟩
  suffices hcontra : ∀ (B₀ B₁ : Set ℂ), IsClosed B₀ → IsClosed B₁ → K = B₀ ∪ B₁ →
      Disjoint B₀ B₁ → B₀.Nonempty → z₀ ∈ B₁ → False by
    rcases hU_union ▸ hz₀K with hz₀U₀ | hz₀U₁
    · exact hcontra U₁ U₀ hU₁_cl hU₀_cl (hU_union.trans (Set.union_comm _ _)) hU_disj.symm
        hU₁_ne hz₀U₀
    · exact hcontra U₀ U₁ hU₀_cl hU₁_cl hU_union hU_disj hU₀_ne hz₀U₁
  intro B₀ B₁ hB₀_cl hB₁_cl hKB hB_disj hB₀_ne hz₀B₁
  let V : Set ℂ := Metric.ball z₀ ρ \ B₁
  have hV_open : IsOpen V := isOpen_ball.sdiff hB₁_cl
  have hV_sub : V ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ hρ_ball (ball_subset_closedBall hz.1)
  have hZ_eq : {z ∈ V | ∃ ω' ∈ cyl, tailSeries ω' z = 0} = B₀ := by
    ext z
    simp only [V, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz_ball, hzB₁⟩, ω', hω', hroot⟩
      have hzK : z ∈ K := hK_eq ▸ ⟨ball_subset_closedBall hz_ball, ω', hω', hroot⟩
      rw [hKB] at hzK
      exact hzK.resolve_right hzB₁
    · intro hzB₀
      have hzK : z ∈ K := hKB.symm ▸ Or.inl hzB₀
      have hz_mem := hK_eq ▸ hzK
      exact ⟨⟨hK_sub hzK, Set.disjoint_left.mp hB_disj hzB₀⟩, hz_mem.2⟩
  have hZ_cpt : IsCompact {z ∈ V | ∃ ω' ∈ cyl, tailSeries ω' z = 0} := by
    rw [hZ_eq]
    exact hK_cpt.of_isClosed_subset hB₀_cl (fun z hz ↦ hKB.symm ▸ Or.inl hz)
  rcases prefixCylinder_tailSeries_zero_dichotomy hfin hone hG hV_open hV_sub hZ_cpt with
      hempty | hfull
  · obtain ⟨z, hzB₀⟩ := hB₀_ne
    obtain ⟨hzV, ω', hω', hroot⟩ := show z ∈ {z ∈ V | ∃ ω' ∈ cyl, tailSeries ω' z = 0} from
      hZ_eq ▸ hzB₀
    have hbad : ω' ∈ {ω' ∈ cyl | ∃ z ∈ V, tailSeries ω' z = 0} := ⟨hω', z, hzV, hroot⟩
    rw [hempty] at hbad
    exact hbad
  · have hω_in : ω ∈ {ω' ∈ cyl | ∃ z ∈ V, tailSeries ω' z = 0} := by
      rw [hfull]
      exact fun _ ↦ rfl
    obtain ⟨_, z, hzV, hz_root⟩ := hω_in
    have hzeq : z = z₀ := by_contra fun hne ↦ hunique z (ball_subset_closedBall hzV.1) hne hz_root
    exact hzV.2 (hzeq ▸ hz₀B₁)

private lemma exists_connected_nbhd_of_tailSeries_zero {S : Set ℂ} (hfin : S.Finite)
    (hone : (1 : ℂ) ∈ S) (hG : (nakajimaGraph S).Connected) {z₀ : ℂ}
    (hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε)
    (hR1 : ‖z₀‖ + ε < 1) {ω : ℕ → S} (hω_root : tailSeries ω z₀ = 0) :
    ∃ (ρ : ℝ) (m : ℕ), 0 < ρ ∧ ρ < ε ∧
      let K : Set ℂ :=
        {z ∈ Metric.closedBall z₀ ρ |
          ∃ ω' ∈ prefixCylinder m (fun i : Fin m ↦ ω i), tailSeries ω' z = 0}
      z₀ ∈ K ∧ K ⊆ Metric.ball z₀ ρ ∧ IsCompact K ∧ IsConnected K := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hfin.isCompact
  have hgA : AnalyticOnNhd ℂ (tailSeries ω) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_tailSeries hfin ω).analyticOnNhd isOpen_ball
  have hnc : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, tailSeries ω z = 0 := by
    intro hall
    have h0 := hall 0 (mem_ball_self zero_lt_one)
    rw [tailSeries_zero] at h0
    exact one_ne_zero h0
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, tailSeries ω z ≠ 0 :=
    not_frequently.mp fun h ↦ hnc fun z hz ↦
      hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball h hz
  obtain ⟨ρ, hρ_pos, hρ_spec⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((isOpen_ball.eventually_mem (mem_ball_self hε)).and (eventually_nhdsWithin_iff.mp hpunct))
  have hρ_lt : ρ < ε := by
    have h2 : z₀ + (ρ : ℂ) ∈ Metric.closedBall z₀ ρ := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]
    have h3 := mem_ball_iff_norm.mp (hρ_spec h2).1
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at h3
    exact h3
  have hρ_ball : Metric.closedBall z₀ ρ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have h1 : ‖z - z₀‖ < ε := mem_ball_iff_norm.mp (hρ_spec hz).1
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hsph_ne : (Metric.sphere z₀ ρ).Nonempty :=
    ⟨z₀ + (ρ : ℂ), by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]⟩
  have hcont_norm : ContinuousOn (fun z ↦ ‖tailSeries ω z‖) (Metric.sphere z₀ ρ) :=
    ((differentiableOn_tailSeries hfin ω).continuousOn.mono
      (sphere_subset_closedBall.trans hρ_ball)).norm
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_sphere z₀ ρ).exists_isMinOn hsph_ne hcont_norm
  set μ : ℝ := ‖tailSeries ω z_min‖
  have hμ_pos : 0 < μ :=
    norm_pos_iff.mpr ((hρ_spec (sphere_subset_closedBall hz_min_mem)).2
      (ne_of_mem_sphere hz_min_mem hρ_pos.ne'))
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_le_of_isBounded hfin.isBounded
  set R : ℝ := ‖z₀‖ + ε
  have hR0 : 0 ≤ R := by positivity
  have htail_lim : Tendsto (fun N : ℕ ↦ 2 * M * R ^ (N + 1) / (1 - R)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (2 * M * R / (1 - R)) * R ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1)
    refine h0.congr fun N ↦ ?_
    rw [pow_succ]
    ring
  obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds hμ_pos)).exists
  let m : ℕ := N + 1
  let cyl : Set (ℕ → S) := prefixCylinder m (fun i : Fin m ↦ ω i)
  let K : Set ℂ := {z ∈ Metric.closedBall z₀ ρ | ∃ ω' ∈ cyl, tailSeries ω' z = 0}
  have hno_sph : ∀ z ∈ Metric.sphere z₀ ρ, ∀ ω' ∈ cyl, tailSeries ω' z ≠ 0 := by
    intro z hz_sph ω' hω' hroot
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z - z₀‖ < ε := mem_ball_iff_norm.mp (hρ_spec (sphere_subset_closedBall hz_sph)).1
      dsimp only [R]
      linarith
    have hlt_mu : ‖tailSeries ω z - tailSeries ω' z‖ < μ :=
      (norm_tailSeries_sub_le hM hM0 hR1 hω' hzR).trans_lt hN
    rw [hroot, sub_zero] at hlt_mu
    exact absurd (hz_min hz_sph) (not_le_of_gt hlt_mu)
  have hz₀K : z₀ ∈ K := ⟨mem_closedBall_self hρ_pos.le, ω, fun _ ↦ rfl, hω_root⟩
  have hK_sub : K ⊆ Metric.ball z₀ ρ := fun z ⟨hz_cb, ω', hω', hroot⟩ ↦ by
    rw [← Metric.closedBall_sdiff_sphere]
    exact ⟨hz_cb, fun hz_sph ↦ hno_sph z hz_sph ω' hω' hroot⟩
  have hK_cpt : IsCompact K := by
    have hP_cpt := isCompact_zeroLocus_tailSeries hfin
      (isClosed_prefixCylinder m (fun i : Fin m ↦ ω i)).isCompact
      (isCompact_closedBall z₀ ρ) hρ_ball
    have himg : Prod.snd '' {p : (ℕ → S) × ℂ |
        p.1 ∈ cyl ∧ p.2 ∈ Metric.closedBall z₀ ρ ∧ tailSeries p.1 p.2 = 0} = K := by
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨⟨ω', z'⟩, ⟨hω', hz_cb, hroot⟩, rfl⟩
        exact ⟨hz_cb, ω', hω', hroot⟩
      · rintro ⟨hz_cb, ω', hω', hroot⟩
        exact ⟨(ω', z), ⟨hω', hz_cb, hroot⟩, rfl⟩
    rw [← himg]
    exact hP_cpt.image continuous_snd
  have hK_conn : IsConnected K :=
    isConnected_prefixCylinder_zeroLocus hfin hone hG hρ_ball
      (fun z hz hne ↦ (hρ_spec hz).2 hne) K rfl hz₀K hK_sub hK_cpt
  exact ⟨ρ, m, hρ_pos, hρ_lt, hz₀K, hK_sub, hK_cpt, hK_conn⟩

/-- **Nakajima's local connectedness criterion.** If `S : Set ℂ` is finite with `(1 : ℂ) ∈ S`
and `nakajimaGraph S` is connected, then `unitSigmaSet S` (equipped with the subspace topology
from `ℂ`) is locally connected. -/
theorem locallyConnectedSpace_unitSigmaSet {S : Set ℂ} (hfin : S.Finite) (hone : (1 : ℂ) ∈ S)
    (hG : (nakajimaGraph S).Connected) : LocallyConnectedSpace (unitSigmaSet S) := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hfin.isCompact
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨z₀, hz₀⟩ U hU
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨t, ht_nhds, htU⟩ := hU
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := (unitSigmaSet_subset_sigmaSet S hz₀).1
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_ball
  let ε : ℝ := min ε₀ ((1 - ‖z₀‖) / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos (sub_pos.mpr hz₀_norm))
  have hR1 : ‖z₀‖ + ε < 1 := by
    have : ε ≤ (1 - ‖z₀‖) / 2 := min_le_right _ _
    linarith
  have hε_ball : Metric.closedBall z₀ ε ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have hz_d : ‖z - z₀‖ ≤ ε := mem_closedBall_iff_norm.mp hz
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hε_sub : Metric.ball z₀ ε ⊆ t := (Metric.ball_subset_ball (min_le_left _ _)).trans hε₀_sub
  let Ωz : Set (ℕ → S) := {ω : ℕ → S | tailSeries ω z₀ = 0}
  have hΩz_ne : Ωz.Nonempty :=
    ((mem_unitSigmaSet_iff_exists_tailSeries hfin.isBounded hone).mp hz₀).2
  have hΩz_cpt : IsCompact Ωz := by
    have hcont : Continuous (fun ω : ℕ → S ↦ tailSeries ω z₀) := by
      refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
      have hca := (continuousOn_tailSeries hfin).continuousAt
        ((isOpen_univ.prod isOpen_ball).mem_nhds (Set.mk_mem_prod (Set.mem_univ ω) hz₀_ball))
      have hprod : Continuous (fun τ : ℕ → S ↦ (τ, z₀)) :=
        continuous_id.prodMk continuous_const
      exact ContinuousAt.comp (g := fun p : (ℕ → S) × ℂ ↦ tailSeries p.1 p.2)
        (f := fun τ : ℕ → S ↦ (τ, z₀)) hca (hprod.continuousAt (x := ω))
    exact (isClosed_singleton.preimage hcont).isCompact
  have hcover_ex : ∀ ω ∈ Ωz, ∃ (ρ : ℝ) (m : ℕ), 0 < ρ ∧ ρ < ε ∧
      let K : Set ℂ :=
        {z ∈ Metric.closedBall z₀ ρ |
          ∃ ω' ∈ prefixCylinder m (fun i : Fin m ↦ ω i), tailSeries ω' z = 0}
      z₀ ∈ K ∧ K ⊆ Metric.ball z₀ ρ ∧ IsCompact K ∧ IsConnected K :=
    fun ω hω ↦ exists_connected_nbhd_of_tailSeries_zero hfin hone hG hz₀_ball hε_pos hR1 hω
  choose! ρ_fn m_fn hρ_pos hρ_lt hz₀K hK_sub hK_cpt hK_conn using hcover_ex
  let cyl_fn : (ℕ → S) → Set (ℕ → S) := fun ω ↦
    prefixCylinder (m_fn ω) (fun i : Fin (m_fn ω) ↦ ω i)
  let K_fn : (ℕ → S) → Set ℂ := fun ω ↦
    {z ∈ Metric.closedBall z₀ (ρ_fn ω) | ∃ ω' ∈ cyl_fn ω, tailSeries ω' z = 0}
  have hΩ_sub : Ωz ⊆ ⋃ ω ∈ Ωz, cyl_fn ω := fun ω hω ↦
    Set.mem_biUnion hω (fun _ ↦ rfl)
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hΩz_cpt.elim_finite_subcover_image
    (fun ω _ ↦ isOpen_prefixCylinder hfin (m_fn ω) _) hΩ_sub
  let Fs : Finset (ℕ → S) := hF_fin.toFinset
  let 𝒰 : Set (ℕ → S) := ⋃ ω ∈ F, cyl_fn ω
  have h𝒰_open : IsOpen 𝒰 := isOpen_biUnion fun ω _ ↦ isOpen_prefixCylinder hfin (m_fn ω) _
  have h𝒰_compl_cpt : IsCompact 𝒰ᶜ := h𝒰_open.isClosed_compl.isCompact
  have hcompl_ex : ∀ τ ∈ 𝒰ᶜ, ∃ O : Set (ℕ → S), IsOpen O ∧ τ ∈ O ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ' ∈ O, ∀ z ∈ Metric.ball z₀ δ, tailSeries τ' z ≠ 0 := by
    intro τ hτ
    have hτ_not_Ω : τ ∉ Ωz := fun h ↦ hτ (hF_cov h)
    have hne : tailSeries τ z₀ ≠ 0 := hτ_not_Ω
    have hca := (continuousOn_tailSeries hfin).continuousAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds (Set.mk_mem_prod (Set.mem_univ τ) hz₀_ball))
    have hnhds : {p : (ℕ → S) × ℂ | tailSeries p.1 p.2 ≠ 0} ∈ 𝓝 (τ, z₀) :=
      hca.preimage_mem_nhds (isOpen_ne.mem_nhds hne)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨O₀, hO₀, V₀, hV₀, hOV⟩ := hnhds
    obtain ⟨O, hO_sub, hO_open, hτO⟩ := mem_nhds_iff.mp hO₀
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV₀
    refine ⟨O, hO_open, hτO, δ, hδ_pos, fun τ' hτ' z hz ↦ ?_⟩
    exact hOV (Set.mk_mem_prod (hO_sub hτ') (hδ_sub hz))
  choose! O_fn hO_open hτO δ_fn hδ_pos hno_zero using hcompl_ex
  obtain ⟨G, hG_sub, hG_fin, hG_cov⟩ := h𝒰_compl_cpt.elim_finite_subcover_image
    (fun τ hτ ↦ hO_open τ hτ) (fun τ hτ ↦ Set.mem_biUnion hτ (hτO τ hτ))
  let Gs : Finset (ℕ → S) := hG_fin.toFinset
  obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_all⟩ := exists_pos_le_finset Fs ρ_fn
    (fun ω hω ↦ hρ_pos ω (hF_sub (hF_fin.mem_toFinset.mp hω))) hε_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀_all⟩ := exists_pos_le_finset Gs δ_fn
    (fun τ hτ ↦ hδ_pos τ (hG_sub (hG_fin.mem_toFinset.mp hτ))) hr₁_pos
  let W_C : Set ℂ := ⋃ ω ∈ F, K_fn ω
  have hW_C_sub : W_C ⊆ unitSigmaSet S := by
    intro z hz
    obtain ⟨ω, hωF, hzK⟩ := Set.mem_iUnion₂.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      hε_ball (ball_subset_closedBall ((Metric.ball_subset_ball (hρ_lt ω (hF_sub hωF)).le)
        (hK_sub ω (hF_sub hωF) hzK)))
    exact (mem_unitSigmaSet_iff_exists_tailSeries hfin.isBounded hone).mpr
      ⟨hz_ball, hzK.2.choose, hzK.2.choose_spec.2⟩
  let W : Set (unitSigmaSet S) := Subtype.val ⁻¹' W_C
  refine ⟨W, ?_, ?_, ?_⟩
  · have hball_sub_W : Subtype.val ⁻¹' Metric.ball z₀ δ₀ ⊆ W := by
      rintro ⟨z, hz⟩ hz_ball
      have hz_mem := (mem_unitSigmaSet_iff_exists_tailSeries hfin.isBounded hone).mp hz
      obtain ⟨τ, hτ_root⟩ := hz_mem.2
      have hτ_in_𝒰 : τ ∈ 𝒰 := by
        by_contra hτ_not
        obtain ⟨τ₀, hτ₀G, hτO₀⟩ := Set.mem_iUnion₂.mp (hG_cov hτ_not)
        have hδ_le : δ₀ ≤ δ_fn τ₀ := hδ₀_all τ₀ (hG_fin.mem_toFinset.mpr hτ₀G)
        have hz_in_δ : z ∈ Metric.ball z₀ (δ_fn τ₀) :=
          Metric.ball_subset_ball hδ_le hz_ball
        exact hno_zero τ₀ (hG_sub hτ₀G) τ hτO₀ z hz_in_δ hτ_root
      obtain ⟨ω, hωF, hτ_cyl⟩ := Set.mem_iUnion₂.mp hτ_in_𝒰
      have hz_cb : z ∈ Metric.closedBall z₀ (ρ_fn ω) := by
        have hle1 : δ₀ ≤ ρ_fn ω := hδ₀_le.trans (hr₁_all ω (hF_fin.mem_toFinset.mpr hωF))
        exact ball_subset_closedBall (Metric.ball_subset_ball hle1 hz_ball)
      exact Set.mem_biUnion hωF ⟨hz_cb, τ, hτ_cyl, hτ_root⟩
    exact Filter.mem_of_superset
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds z₀ hδ₀_pos))
      hball_sub_W
  · have hW_C_pre : IsPreconnected W_C := by
      have hF_ne : F.Nonempty := by
        obtain ⟨ω, hω⟩ := hΩz_ne
        obtain ⟨ω₀, hω₀F, _⟩ := Set.mem_iUnion₂.mp (hF_cov hω)
        exact ⟨ω₀, hω₀F⟩
      rw [show W_C = ⋃ ω : F, K_fn ω.val by
        ext z
        simp [W_C]]
      refine isPreconnected_iUnion ?_ fun ω ↦ (hK_conn ω.val (hF_sub ω.property)).isPreconnected
      refine ⟨z₀, Set.mem_iInter.mpr fun ω ↦ hz₀K ω.val (hF_sub ω.property)⟩
    have himg : Subtype.val '' W = W_C := by
      ext z
      simp only [W, Set.mem_image, Subtype.exists, Set.mem_preimage, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hW_C_sub hz, hz⟩⟩
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ hW_C_pre)
  · intro ⟨z, hz⟩ hzW
    apply htU
    obtain ⟨ω, hωF, hzK⟩ := Set.mem_iUnion₂.mp hzW
    exact hε_sub ((Metric.ball_subset_ball (hρ_lt ω (hF_sub hωF)).le)
      (hK_sub ω (hF_sub hωF) hzK))

private lemma isConnected_annulus {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1) :
    IsConnected {z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1} := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp continuous_snd |>.mul
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const |>.cexp)
  have himg : f '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo L 1) = {z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioo,
      Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨θ, ρ, ⟨hρL, hρ1⟩, hz_eq⟩
      have hρ_pos : 0 < ρ := lt_of_le_of_lt hL0 hρL
      have hnorm : ‖f (θ, ρ)‖ = ρ := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [← hz_eq, hnorm]
      exact ⟨hρL, hρ1⟩
    · rintro ⟨hzL, hz1⟩
      refine ⟨z.arg, ‖z‖, ⟨hzL, hz1⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact (isConnected_univ.prod (isConnected_Ioo hL1)).image f hf_cont.continuousOn

/-- **Nakajima's connectedness criterion.** If `S : Set ℂ` is finite with `(1 : ℂ) ∈ S`,
`nakajimaGraph S` is connected, and `unitSigmaSet S` contains an outer open annulus
`{z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1}` for some `0 ≤ L < 1`, then `unitSigmaSet S` is connected. -/
theorem isConnected_unitSigmaSet_of_annulus_subset {S : Set ℂ} (hfin : S.Finite)
    (hone : (1 : ℂ) ∈ S) (hG : (nakajimaGraph S).Connected) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hann : {z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1} ⊆ unitSigmaSet S) :
    IsConnected (unitSigmaSet S) := by
  let A : Set ℂ := {z : ℂ | L < ‖z‖ ∧ ‖z‖ < 1}
  have hA_conn : IsConnected A := isConnected_annulus hL0 hL1
  have hne : (unitSigmaSet S).Nonempty := hA_conn.nonempty.mono hann
  refine ⟨hne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro O₀ O₁ hO₀_open hO₁_open hsub hdisj
  by_contra hnot
  push Not at hnot
  have hA_sub_or : A ⊆ O₀ ∨ A ⊆ O₁ := by
    refine isPreconnected_iff_subset_of_disjoint.mp hA_conn.isPreconnected O₀ O₁ hO₀_open hO₁_open
      (hann.trans hsub) ?_
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hzA, hz0, hz1⟩
    have hbad : z ∈ unitSigmaSet S ∩ (O₀ ∩ O₁) := ⟨hann hzA, hz0, hz1⟩
    rw [hdisj] at hbad
    exact hbad
  suffices hcontra : ∀ (P₀ P₁ : Set ℂ), IsOpen P₀ → IsOpen P₁ → unitSigmaSet S ⊆ P₀ ∪ P₁ →
      unitSigmaSet S ∩ (P₀ ∩ P₁) = ∅ → ¬ unitSigmaSet S ⊆ P₁ → A ⊆ P₁ → False by
    rcases hA_sub_or with hA0 | hA1
    · exact hcontra O₁ O₀ hO₁_open hO₀_open (hsub.trans (Set.union_comm _ _).subset)
        (by rwa [Set.inter_comm O₁ O₀]) hnot.1 hA0
    · exact hcontra O₀ O₁ hO₀_open hO₁_open hsub hdisj hnot.2 hA1
  intro P₀ P₁ hP₀_open hP₁_open hS_sub hS_disj hnS_P₁ hA_P₁
  let U₀ : Set ℂ := unitSigmaSet S \ P₁
  let U₁ : Set ℂ := unitSigmaSet S \ P₀
  have hU₀_ne : U₀.Nonempty := Set.not_subset.mp hnS_P₁
  have hU₀_sub_L : U₀ ⊆ Metric.closedBall (0 : ℂ) L := by
    rintro z ⟨hzS, hzP₁⟩
    have hz_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (unitSigmaSet_subset_sigmaSet S hzS).1
    have hz_nA : z ∉ A := fun hzA ↦ hzP₁ (hA_P₁ hzA)
    have hle : ‖z‖ ≤ L := by
      by_contra hlt
      push Not at hlt
      exact hz_nA ⟨hlt, hz_lt1⟩
    exact mem_closedBall_zero_iff.mpr hle
  let R : ℝ := (1 + L) / 2
  have hLR : L < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hcpt_R : IsCompact (unitSigmaSet S ∩ Metric.closedBall (0 : ℂ) R) :=
    isCompact_unitSigmaSet_inter_closedBall hfin.isCompact hR1
  have hU₀_cpt : IsCompact U₀ := by
    have heq : U₀ = (unitSigmaSet S ∩ Metric.closedBall (0 : ℂ) R) \ P₁ := by
      ext z
      simp only [U₀, Set.mem_sdiff, Set.mem_inter_iff]
      refine ⟨fun ⟨hzS, hzP₁⟩ ↦ ⟨⟨hzS, ?_⟩, hzP₁⟩, fun ⟨⟨hzS, _⟩, hzP₁⟩ ↦ ⟨hzS, hzP₁⟩⟩
      exact closedBall_subset_closedBall hLR.le (hU₀_sub_L ⟨hzS, hzP₁⟩)
    rw [heq]
    exact hcpt_R.diff hP₁_open
  have hK₁_cpt : IsCompact (U₁ ∩ Metric.closedBall (0 : ℂ) R) := by
    have heq : U₁ ∩ Metric.closedBall (0 : ℂ) R =
        (unitSigmaSet S ∩ Metric.closedBall (0 : ℂ) R) \ P₀ := by
      ext z
      simp only [U₁, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [heq]
    exact hcpt_R.diff hP₀_open
  let V : Set ℂ := Metric.ball (0 : ℂ) R \ (U₁ ∩ Metric.closedBall (0 : ℂ) R)
  have hV_open : IsOpen V := isOpen_ball.sdiff hK₁_cpt.isClosed
  have hV_sub : V ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ Metric.ball_subset_ball hR1.le hz.1
  have hV_inter : V ∩ unitSigmaSet S = U₀ := by
    ext z
    simp only [V, U₀, U₁, Set.mem_inter_iff, Set.mem_sdiff, not_and]
    constructor
    · rintro ⟨⟨hzR, hz_not⟩, hzS⟩
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := ball_subset_closedBall hzR
      refine ⟨hzS, fun hzP₁ ↦ ?_⟩
      have hz_nP₀ : z ∉ P₀ := fun hzP₀ ↦ by
        have hbad : z ∈ unitSigmaSet S ∩ (P₀ ∩ P₁) := ⟨hzS, hzP₀, hzP₁⟩
        rw [hS_disj] at hbad
        exact hbad
      exact hz_not ⟨hzS, hz_nP₀⟩ hz_cb
    · rintro ⟨hzS, hz_nP₁⟩
      have hzR : z ∈ Metric.ball (0 : ℂ) R := by
        have hle := mem_closedBall_zero_iff.mp (hU₀_sub_L ⟨hzS, hz_nP₁⟩)
        exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hle hLR)
      have hzP₀ : z ∈ P₀ := (hS_sub hzS).resolve_right hz_nP₁
      exact ⟨⟨hzR, fun ⟨_, hz_nP₀⟩ _ ↦ hz_nP₀ hzP₀⟩, hzS⟩
  have hZ_eq : {z ∈ V | ∃ ω : ℕ → S, tailSeries ω z = 0} = U₀ := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzV, ω, hroot⟩
      have hzS : z ∈ unitSigmaSet S :=
        (mem_unitSigmaSet_iff_exists_tailSeries hfin.isBounded hone).mpr
          ⟨hV_sub hzV, ω, hroot⟩
      exact hV_inter ▸ ⟨hzV, hzS⟩
    · intro hzU₀
      have hzV : z ∈ V := (hV_inter.symm ▸ hzU₀).1
      have hzS : z ∈ unitSigmaSet S := (hV_inter.symm ▸ hzU₀).2
      obtain ⟨_, ω, hroot⟩ := (mem_unitSigmaSet_iff_exists_tailSeries hfin.isBounded hone).mp hzS
      exact ⟨hzV, ω, hroot⟩
  have hZ_cpt : IsCompact {z ∈ V | ∃ ω ∈ prefixCylinder 0 (Fin.elim0 : Fin 0 → S),
      tailSeries ω z = 0} := by
    convert hU₀_cpt using 1
    rw [← hZ_eq]
    ext z
    simp
  have hdich := prefixCylinder_tailSeries_zero_dichotomy hfin hone hG hV_open hV_sub hZ_cpt
  rw [prefixCylinder_zero] at hdich
  rcases hdich with hempty | hfull
  · obtain ⟨z, hzU₀⟩ := hU₀_ne
    have hzZ : z ∈ {z ∈ V | ∃ ω : ℕ → S, tailSeries ω z = 0} := hZ_eq ▸ hzU₀
    obtain ⟨hzV, ω, hroot⟩ := hzZ
    have hbad : ω ∈ {ω ∈ Set.univ | ∃ z ∈ V, tailSeries ω z = 0} := ⟨Set.mem_univ ω, z, hzV, hroot⟩
    rw [hempty] at hbad
    exact hbad
  · let ω₁ : ℕ → S := fun _ ↦ ⟨1, hone⟩
    have hω₁_in : ω₁ ∈ {ω ∈ Set.univ | ∃ z ∈ V, tailSeries ω z = 0} := by
      rw [hfull]
      exact Set.mem_univ ω₁
    obtain ⟨_, z, hzV, hz_root⟩ := hω₁_in
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hV_sub hzV)
    have hgeom : (∑' n : ℕ, z ^ n) = (1 - z)⁻¹ := tsum_geometric_of_norm_lt_one hz1
    have hsum_geom : Summable (fun n : ℕ ↦ z ^ n) := summable_geometric_of_norm_lt_one hz1
    have htail_one : tailSeries ω₁ z = (1 - z)⁻¹ := by
      rw [← hgeom, hsum_geom.tsum_eq_zero_add, pow_zero, tailSeries_def]
      congr 1
      exact tsum_congr fun j ↦ by simp [ω₁]
    have h1z_ne : 1 - z ≠ 0 := by
      intro h0
      have hz_eq : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz_eq, norm_one] at hz1
      exact lt_irrefl 1 hz1
    rw [htail_one] at hz_root
    exact inv_ne_zero h1z_ne hz_root

end ConnectednessMain

end ConstrainedPowerSeries
