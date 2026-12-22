module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Floor
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import PaperLib.Combinatorics.Hypergraph.BaranyaiPartition

/-!
# Baranyai's Hypergraph Partition and Regular Factorization Theorem

This module formalizes Baranyai's theorem (1975) on degree-almost-regular partitions of complete
uniform hypergraphs and its regular factorization corollary for complete `h`-uniform hypergraphs:

1. **Vertex-subset regularity (`IsRegularOn`)**: `IsRegularOn E K r` asserts that every vertex
   `v ∈ K` belongs to exactly `r` hyperedges of `E`, together with `isRegularOn_def`,
   `isRegularOn_iff`, spanning and handshaking lemmas (`IsRegularOn.biUnion_eq`,
   `IsRegularOn.card_mul_eq_mul_card`), and embedding transport (`IsRegularOn.map`).
2. **Binomial divisibility identities**: `dvd_choose_div_gcd`, `dvd_choose_sub_one_div_gcd`, and
   `choose_div_eq_choose_sub_one_div` for `1 ≤ h ≤ n`.
3. **Baranyai's partition theorem (`baranyai_partition`)**: for any `n h s : ℕ` and any
   `a : Fin s → ℕ` with `∑ j, a j = Nat.choose n h`, the family
   `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into `s` pairwise disjoint parts
   `E j` of cardinalities `#(E j) = a j` such that every vertex `v : Fin n` has degree in `E j`
   within `{⌊(h * a j : ℚ) / n⌋, ⌈(h * a j : ℚ) / n⌉}`. Proved unconditionally under standard Lean
   axioms via `Finset.exists_partition_powersetCard_of_sum_eq_floor_ceil`
   (`PaperLib.Combinatorics.Hypergraph.BaranyaiPartition`).
4. **Regular factorizations and extremal witnesses**: `baranyai_factorization_fin` (for `Fin n`),
   `baranyai_factorization_finset` (for an arbitrary finite vertex subset `K : Finset V`),
   `Hypergraph.baranyai_factorization_complete` (for `TauCeti.UniformHypergraph.complete`),
   and concrete witnesses `baranyai_k4_two_factorization`, `baranyai_k5_two_factorization`, and
   `not_exists_two_regular_factorization_k4_two`.

## Main declarations

- `Hypergraph.IsRegularOn`, `Hypergraph.isRegularOn_def`, `Hypergraph.isRegularOn_iff`,
  `Hypergraph.IsRegularOn.biUnion_eq`, `Hypergraph.IsRegularOn.card_mul_eq_mul_card`,
  `Hypergraph.IsRegularOn.map`
- `Hypergraph.dvd_choose_div_gcd`, `Hypergraph.dvd_choose_sub_one_div_gcd`,
  `Hypergraph.choose_div_eq_choose_sub_one_div`
- `Hypergraph.baranyai_partition`
- `Hypergraph.baranyai_factorization_fin`, `Hypergraph.baranyai_factorization_finset`,
  `Hypergraph.baranyai_factorization_complete`
- `Hypergraph.baranyai_k4_two_factorization`, `Hypergraph.baranyai_k5_two_factorization`,
  `Hypergraph.not_exists_two_regular_factorization_k4_two`

## References

* Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli, *Cache-Aided MIMO Communications:
  DoF Analysis and Transmitter Optimization*, arXiv:2407.15743 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Finset Function

namespace Hypergraph

/-! ### 1. Vertex-Subset Regularity -/

section RegularOn

variable {U V : Type*}

/-- A hyperedge family `E` is **`r`-regular on `K`** if every vertex `v ∈ K` belongs to
exactly `r` hyperedges of `E`. -/
@[expose]
def IsRegularOn [DecidableEq V] (E : Finset (Finset V)) (K : Finset V) (r : ℕ) : Prop :=
  ∀ v ∈ K, #(E.filter (v ∈ ·)) = r

/-- Definitional unfolding of `Hypergraph.IsRegularOn`. -/
lemma isRegularOn_def [DecidableEq V] (E : Finset (Finset V)) (K : Finset V) (r : ℕ) :
    IsRegularOn E K r ↔ ∀ v ∈ K, #(E.filter (v ∈ ·)) = r := Iff.rfl

/-- Characterization of `Hypergraph.IsRegularOn`. -/
theorem isRegularOn_iff [DecidableEq V] {E : Finset (Finset V)} {K : Finset V} {r : ℕ} :
    IsRegularOn E K r ↔ ∀ v ∈ K, #(E.filter (v ∈ ·)) = r := Iff.rfl

/-- Every positive-regular `h`-uniform family inside `K` spans `K`. -/
theorem IsRegularOn.biUnion_eq [DecidableEq V] {E : Finset (Finset V)} {K : Finset V}
    {h r : ℕ} (hE : E ⊆ K.powersetCard h) (hreg : IsRegularOn E K r) (hr : 1 ≤ r) :
    E.biUnion id = K := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  refine ⟨fun ⟨e, he, hv⟩ ↦ (Finset.mem_powersetCard.mp (hE he)).1 hv, fun hv ↦ ?_⟩
  have hpos : 0 < #(E.filter (v ∈ ·)) := by
    rw [isRegularOn_iff.mp hreg v hv]
    exact hr
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

/-- Handshaking identity on `K` for an `r`-regular `h`-uniform family inside `K`:
`#K * r = h * #E`. -/
theorem IsRegularOn.card_mul_eq_mul_card [DecidableEq V] {E : Finset (Finset V)}
    {K : Finset V} {h r : ℕ} (hE : E ⊆ K.powersetCard h) (hreg : IsRegularOn E K r) :
    #K * r = h * #E := by
  calc #K * r
      = ∑ _v ∈ K, r := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ K, #(E.filter (v ∈ ·)) :=
        Finset.sum_congr rfl fun v hv ↦ (isRegularOn_iff.mp hreg v hv).symm
    _ = ∑ v ∈ K, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ e ∈ E, ∑ v ∈ K, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, #e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heK : e ⊆ K := (Finset.mem_powersetCard.mp (hE he)).1
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heK]
    _ = ∑ _e ∈ E, h :=
        Finset.sum_congr rfl fun e he ↦ (Finset.mem_powersetCard.mp (hE he)).2
    _ = h * #E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Pushing forward a hyperedge family and vertex set along an embedding preserves `IsRegularOn`. -/
theorem IsRegularOn.map [DecidableEq U] [DecidableEq V] {E : Finset (Finset U)}
    {K : Finset U} {r : ℕ} (hreg : IsRegularOn E K r) (f : U ↪ V) :
    IsRegularOn (E.map (Finset.mapEmbedding f).toEmbedding) (K.map f) r := by
  rw [isRegularOn_iff]
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
  have hfilt : (E.map (Finset.mapEmbedding f).toEmbedding).filter (f u ∈ ·) =
      (E.filter (u ∈ ·)).map (Finset.mapEmbedding f).toEmbedding := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hfu⟩
      exact ⟨e, ⟨he, (Finset.mem_map' f).mp hfu⟩, rfl⟩
    · rintro ⟨e, ⟨he, hu_e⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (Finset.mem_map' f).mpr hu_e⟩
  rw [hfilt, Finset.card_map]
  exact isRegularOn_iff.mp hreg u hu

end RegularOn

/-! ### 2. Binomial Divisibility Identities -/

section Divisibility

private lemma mul_choose_sub_one_div_gcd_eq {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    (n / Nat.gcd n h) * Nat.choose (n - 1) (h - 1) = Nat.choose n h * (h / Nat.gcd n h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hh.trans hn)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hh
  set g := Nat.gcd (m + 1) (r + 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (r + 1) (Nat.succ_pos m)
  have habs : (m + 1) * Nat.choose m r = Nat.choose (m + 1) (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq m r
  have hmul : g * ((m + 1) / g * Nat.choose m r) =
      g * (Nat.choose (m + 1) (r + 1) * ((r + 1) / g)) := by
    calc g * ((m + 1) / g * Nat.choose m r)
        = (g * ((m + 1) / g)) * Nat.choose m r := by ring
      _ = (m + 1) * Nat.choose m r := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      _ = Nat.choose (m + 1) (r + 1) * (r + 1) := habs
      _ = Nat.choose (m + 1) (r + 1) * (g * ((r + 1) / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      _ = g * (Nat.choose (m + 1) (r + 1) * ((r + 1) / g)) := by ring
  simpa using Nat.eq_of_mul_eq_mul_left hg_pos hmul

/-- For `1 ≤ h ≤ n`, `n / Nat.gcd n h` divides `Nat.choose n h`. -/
theorem dvd_choose_div_gcd {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    n / Nat.gcd n h ∣ Nat.choose n h := by
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hcop : Nat.Coprime (n / Nat.gcd n h) (h / Nat.gcd n h) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  exact hcop.dvd_of_dvd_mul_right
    ⟨Nat.choose (n - 1) (h - 1), (mul_choose_sub_one_div_gcd_eq hh hn).symm⟩

/-- For `1 ≤ h ≤ n`, `h / Nat.gcd n h` divides `Nat.choose (n - 1) (h - 1)`. -/
theorem dvd_choose_sub_one_div_gcd {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    h / Nat.gcd n h ∣ Nat.choose (n - 1) (h - 1) := by
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hcop : Nat.Coprime (n / Nat.gcd n h) (h / Nat.gcd n h) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul : h / Nat.gcd n h ∣ (n / Nat.gcd n h) * Nat.choose (n - 1) (h - 1) :=
    ⟨Nat.choose n h, by rw [mul_choose_sub_one_div_gcd_eq hh hn, mul_comm]⟩
  exact hcop.symm.dvd_of_dvd_mul_left hmul

/-- For `1 ≤ h ≤ n`, `Nat.choose n h / (n / Nat.gcd n h)` equals
`Nat.choose (n - 1) (h - 1) / (h / Nat.gcd n h)`. -/
theorem choose_div_eq_choose_sub_one_div {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    Nat.choose n h / (n / Nat.gcd n h) = Nat.choose (n - 1) (h - 1) / (h / Nat.gcd n h) := by
  set B₀ := n / Nat.gcd n h
  set β₀ := h / Nat.gcd n h
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hB₀_pos : 0 < B₀ := Nat.div_pos (Nat.gcd_le_left h (by omega)) hg_pos
  have hβ₀_pos : 0 < β₀ := Nat.div_pos (Nat.gcd_le_right n (by omega)) hg_pos
  obtain ⟨q, hq⟩ := dvd_choose_div_gcd hh hn
  have hmul : B₀ * Nat.choose (n - 1) (h - 1) = B₀ * (q * β₀) := by
    calc B₀ * Nat.choose (n - 1) (h - 1)
        = Nat.choose n h * β₀ := mul_choose_sub_one_div_gcd_eq hh hn
      _ = (B₀ * q) * β₀ := by rw [hq]
      _ = B₀ * (q * β₀) := by ring
  have hsub : Nat.choose (n - 1) (h - 1) = q * β₀ := Nat.eq_of_mul_eq_mul_left hB₀_pos hmul
  rw [hq, hsub, Nat.mul_div_cancel_left q hB₀_pos, Nat.mul_div_cancel q hβ₀_pos]

end Divisibility

/-! ### 3. Baranyai's Partition Theorem -/

section Partition

/-- **Baranyai's partition theorem**: for any `n h s : ℕ` and any `a : Fin s → ℕ` summing to
`Nat.choose n h`, the family `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into `s`
pairwise disjoint parts `E j` of cardinalities `#(E j) = a j` whose vertex degrees in each `E j`
lie between `⌊(h * a j : ℚ) / n⌋` and `⌈(h * a j : ℚ) / n⌉`. -/
theorem baranyai_partition (n h s : ℕ) (a : Fin s → ℕ) (ha : ∑ j, a j = Nat.choose n h) :
    ∃ E : Fin s → Finset (Finset (Fin n)),
      (Finset.univ : Finset (Fin n)).powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = a j) ∧
        ∀ j (v : Fin n),
          ⌊(h * a j : ℚ) / n⌋ ≤ (#((E j).filter (v ∈ ·)) : ℤ) ∧
            (#((E j).filter (v ∈ ·)) : ℤ) ≤ ⌈(h * a j : ℚ) / n⌉ := by
  by_cases hn : h ≤ n
  · obtain ⟨E, hcard, hpart, huniq, hdeg⟩ :=
      Finset.exists_partition_powersetCard_of_sum_eq_floor_ceil ℚ
        (V := Fin n) (by simpa using hn) a (by simpa using ha)
    refine ⟨E, ?_, ?_, hpart, ?_⟩
    · ext e
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
        Finset.mem_univ]
      exact ⟨fun he ↦ let ⟨j, hj, _⟩ := huniq e he; ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ hcard j e hj⟩
    · intro j₁ j₂ hne
      rw [onFun, Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((huniq e (hcard j₁ e he₁)).unique he₁ he₂)
    · intro j v
      have hv := hdeg j v
      have hq : (((a j * h : ℕ) : ℚ) / (Fintype.card (Fin n) : ℚ)) = (h * a j : ℚ) / n := by
        rw [Fintype.card_fin]
        push_cast
        ring
      rw [hq] at hv
      have hle : ⌊(h * a j : ℚ) / n⌋ ≤ ⌈(h * a j : ℚ) / n⌉ := Int.floor_le_ceil _
      rcases hv with hfl | hcl
      · exact ⟨hfl.ge, hfl ▸ hle⟩
      · exact ⟨hcl ▸ hle, hcl.le⟩
  · rw [not_le] at hn
    rw [Nat.choose_eq_zero_of_lt hn] at ha
    have ha0 : ∀ j : Fin s, a j = 0 := fun j ↦
      Finset.sum_eq_zero_iff.mp ha j (Finset.mem_univ j)
    refine ⟨fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
    · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hn)]
      ext
      simp
    · intro _ _ _
      exact Finset.disjoint_empty_left _
    · intro j
      simp [ha0 j]
    · intro j v
      simp [ha0 j]

end Partition

/-! ### 4. Regular Factorization Corollaries and Witnesses -/

section Factorization

/-- **Baranyai's factorization theorem on `Fin n`**: for `1 ≤ h ≤ n`, the complete `h`-uniform
hypergraph `(Finset.univ : Finset (Fin n)).powersetCard h` partitions into
`S₀ = Nat.choose n h / (n / Nat.gcd n h)` pairwise disjoint parts of size `B₀ = n / Nat.gcd n h`,
each `(h / Nat.gcd n h)`-regular on `Finset.univ` and covering `Finset.univ`. -/
theorem baranyai_factorization_fin {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n) :
    let B₀ := n / Nat.gcd n h
    let β₀ := h / Nat.gcd n h
    let S₀ := Nat.choose n h / B₀
    ∃ E : Fin S₀ → Finset (Finset (Fin n)),
      (Finset.univ : Finset (Fin n)).powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = B₀) ∧
        (∀ j, IsRegularOn (E j) Finset.univ β₀) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  intro B₀ β₀ S₀
  have hg_pos : 0 < Nat.gcd n h := Nat.gcd_pos_of_pos_right n (by omega)
  have hdvd : B₀ ∣ Nat.choose n h := dvd_choose_div_gcd hh hn
  have ha : ∑ _j : Fin S₀, B₀ = Nat.choose n h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.div_mul_cancel hdvd]
  obtain ⟨E, hunion, hdisj, hcard, hdeg⟩ := baranyai_partition n h S₀ (fun _ ↦ B₀) ha
  have hrat : (h * B₀ : ℚ) / n = (β₀ : ℚ) := by
    have hmul : h * B₀ = β₀ * n := by
      calc h * B₀
          = (Nat.gcd n h * β₀) * B₀ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = β₀ * (Nat.gcd n h * B₀) := by ring
        _ = β₀ * n := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_iff hn_pos.ne']
    exact_mod_cast hmul
  have hreg : ∀ j, IsRegularOn (E j) Finset.univ β₀ := by
    intro j v _
    have hv := hdeg j v
    rw [hrat, Int.floor_natCast, Int.ceil_natCast] at hv
    exact_mod_cast le_antisymm hv.2 hv.1
  have hspan : ∀ j, (E j).biUnion id = Finset.univ := by
    intro j
    have hsub : E j ⊆ (Finset.univ : Finset (Fin n)).powersetCard h := by
      rw [hunion]
      exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
    have hβ₀_pos : 1 ≤ β₀ := Nat.div_pos (Nat.gcd_le_right n (by omega)) hg_pos
    exact (hreg j).biUnion_eq hsub hβ₀_pos
  exact ⟨E, hunion, hdisj, hcard, hreg, hspan⟩

/-- **Baranyai's factorization theorem on a finite vertex subset**: for any type `V` with
decidable equality, any `K : Finset V`, and `1 ≤ h ≤ #K`, `K.powersetCard h` partitions into
`S₀ = Nat.choose (#K) h / (#K / Nat.gcd (#K) h)` pairwise disjoint parts of size
`B₀ = #K / Nat.gcd (#K) h`, each `(h / Nat.gcd (#K) h)`-regular on `K` and spanning `K`. -/
theorem baranyai_factorization_finset {V : Type*} [DecidableEq V]
    (K : Finset V) {h : ℕ} (hh : 1 ≤ h) (hK : h ≤ #K) :
    let B₀ := #K / Nat.gcd (#K) h
    let β₀ := h / Nat.gcd (#K) h
    let S₀ := Nat.choose (#K) h / B₀
    ∃ E : Fin S₀ → Finset (Finset V),
      K.powersetCard h = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = B₀) ∧
        (∀ j, IsRegularOn (E j) K β₀) ∧
        (∀ j, (E j).biUnion id = K) := by
  intro B₀ β₀ S₀
  obtain ⟨E, hunion, hdisj, hcard, hreg, hspan⟩ := baranyai_factorization_fin hh hK
  let e : K ≃ Fin (#K) := K.equivFin
  let φ : Fin (#K) ↪ V := ⟨fun i ↦ (e.symm i).val, Subtype.val_injective.comp e.symm.injective⟩
  have hmap_univ : (Finset.univ : Finset (Fin (#K))).map φ = K := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, φ]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  let Φ : Finset (Fin (#K)) ↪ Finset V := (Finset.mapEmbedding φ).toEmbedding
  let E' : Fin S₀ → Finset (Finset V) := fun j ↦ (E j).map Φ
  refine ⟨E', ?_, ?_, ?_, ?_, ?_⟩
  · calc K.powersetCard h
        = ((Finset.univ : Finset (Fin (#K))).map φ).powersetCard h := by rw [hmap_univ]
      _ = ((Finset.univ : Finset (Fin (#K))).powersetCard h).map Φ :=
          Finset.powersetCard_map φ h Finset.univ
      _ = (Finset.univ.biUnion E).map Φ := by rw [hunion]
      _ = Finset.univ.biUnion E' := by
          ext e'
          simp only [E', Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ⟨j, ha⟩, hEq⟩ ↦ ⟨j, a, ha, hEq⟩,
            fun ⟨j, a, ha, hEq⟩ ↦ ⟨a, ⟨j, ha⟩, hEq⟩⟩
  · intro j₁ j₂ hne
    rw [onFun, Finset.disjoint_left]
    intro e' he1 he2
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨A₂, hA₂, hEq⟩ := Finset.mem_map.mp he2
    obtain rfl := Φ.injective hEq
    exact Finset.disjoint_left.mp (hdisj hne) hA₁ hA₂
  · intro j
    simpa [E'] using hcard j
  · intro j
    rw [← hmap_univ]
    exact (hreg j).map φ
  · intro j
    ext x
    simp only [E', Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨A', hA', hxA'⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxA'
      have hy_u : y ∈ (E j).biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hy⟩
      rw [hspan j] at hy_u
      exact (e.symm y).property
    · intro hx
      have hy_u : e ⟨x, hx⟩ ∈ (E j).biUnion id := by
        rw [hspan j]
        exact Finset.mem_univ _
      obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.mp hy_u
      have hx_mem : x ∈ Φ A := Finset.mem_map.mpr ⟨e ⟨x, hx⟩, hyA, by simp [φ]⟩
      exact ⟨Φ A, Finset.mem_map.mpr ⟨A, hA, rfl⟩, hx_mem⟩

/-- Concrete non-vacuity witness (`n = 4, h = 2`): `K_4^2` decomposes into `3` pairwise disjoint
`1`-regular factors (perfect matchings), each of size `2` spanning `Fin 4`. -/
theorem baranyai_k4_two_factorization :
    ∃ E : Fin 3 → Finset (Finset (Fin 4)),
      (Finset.univ : Finset (Fin 4)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = 2) ∧
        (∀ j, IsRegularOn (E j) Finset.univ 1) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  have h := baranyai_factorization_fin (n := 4) (h := 2) (by omega) (by omega)
  dsimp only at h
  rw [show Nat.choose 4 2 / (4 / Nat.gcd 4 2) = 3 from by decide,
    show 4 / Nat.gcd 4 2 = 2 from by decide,
    show 2 / Nat.gcd 4 2 = 1 from by decide] at h
  exact h

/-- Concrete non-vacuity witness (`n = 5, h = 2`): `K_5^2` decomposes into `2` pairwise disjoint
`2`-regular factors (Hamiltonian cycles), each of size `5` spanning `Fin 5`. -/
theorem baranyai_k5_two_factorization :
    ∃ E : Fin 2 → Finset (Finset (Fin 5)),
      (Finset.univ : Finset (Fin 5)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ j, #(E j) = 5) ∧
        (∀ j, IsRegularOn (E j) Finset.univ 2) ∧
        (∀ j, (E j).biUnion id = Finset.univ) := by
  have h := baranyai_factorization_fin (n := 5) (h := 2) (by omega) (by omega)
  dsimp only at h
  rw [show Nat.choose 5 2 / (5 / Nat.gcd 5 2) = 2 from by decide,
    show 5 / Nat.gcd 5 2 = 5 from by decide,
    show 2 / Nat.gcd 5 2 = 2 from by decide] at h
  exact h

/-- Sharpness witness (`n = 4, h = 2`): even though `2` divides `Nat.choose 4 2 = 6` and
`h / gcd 4 2 = 1 ∣ 2`, `K_4^2` admits no partition into `2`-regular factors on `Fin 4` (every
`2`-regular factor of `K_4^2` has `4` edges, whereas `4 ∤ 6`). -/
theorem not_exists_two_regular_factorization_k4_two :
    ¬ ∃ (s : ℕ) (E : Fin s → Finset (Finset (Fin 4))),
      (Finset.univ : Finset (Fin 4)).powersetCard 2 = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        ∀ j, IsRegularOn (E j) Finset.univ 2 := by
  rintro ⟨s, E, hunion, hdisj, hreg⟩
  have hsub : ∀ j, E j ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2 := fun j ↦ by
    rw [hunion]
    exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)
  have hcard_j : ∀ j, #(E j) = 4 := by
    intro j
    have hhs := (hreg j).card_mul_eq_mul_card (hsub j)
    simp only [Finset.card_univ, Fintype.card_fin] at hhs
    omega
  have htotal : 6 = s * 4 := by
    calc 6
        = #((Finset.univ : Finset (Fin 4)).powersetCard 2) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            decide
      _ = #(Finset.univ.biUnion E) := by rw [hunion]
      _ = ∑ j : Fin s, #(E j) :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj hne
      _ = ∑ _j : Fin s, 4 := Finset.sum_congr rfl fun j _ ↦ hcard_j j
      _ = s * 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **Baranyai's factorization theorem for `TauCeti.UniformHypergraph.complete`**: for
`1 ≤ h ≤ |V|`, the complete `h`-uniform hypergraph on `V` decomposes into
`S₀ = choose |V| h / B₀` pairwise edge-disjoint spanning `β₀`-regular `h`-uniform subhypergraphs,
each with `B₀ = |V| / gcd |V| h` edges and vertex degree `β₀ = h / gcd |V| h`. -/
theorem baranyai_factorization_complete {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (hh : 1 ≤ h) (hV : h ≤ Fintype.card V) :
    let B₀ := Fintype.card V / Nat.gcd (Fintype.card V) h
    let β₀ := h / Nat.gcd (Fintype.card V) h
    let S₀ := Nat.choose (Fintype.card V) h / B₀
    ∃ H : Fin S₀ → TauCeti.UniformHypergraph h V,
      (TauCeti.UniformHypergraph.complete h V).edges =
        Finset.univ.biUnion (fun j ↦ (H j).edges) ∧
        Pairwise (Disjoint on fun j ↦ (H j).edges) ∧
        (∀ j, #(H j).edges = B₀) ∧
        (∀ j, IsRegularOn (H j).edges Finset.univ β₀) ∧
        (∀ j, (H j).edges.biUnion id = Finset.univ) := by
  intro B₀ β₀ S₀
  obtain ⟨E, hunion, hdisj, hcard, hreg, hspan⟩ :=
    baranyai_factorization_finset (Finset.univ : Finset V) hh (by simpa using hV)
  have hedge : ∀ j (e : Finset V), e ∈ E j → e.card = h := by
    intro j e he
    have he_mem : e ∈ (Finset.univ : Finset V).powersetCard h := by
      rw [hunion]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    exact (Finset.mem_powersetCard.mp he_mem).2
  have hcomp : (TauCeti.UniformHypergraph.complete h V).edges =
      (Finset.univ : Finset V).powersetCard h := by
    ext e
    simp [TauCeti.UniformHypergraph.mem_edges_complete, Finset.mem_powersetCard]
  refine ⟨fun j ↦ ⟨E j, hedge j⟩, ?_, hdisj, hcard, hreg, hspan⟩
  rw [hcomp]
  exact hunion

end Factorization

end Hypergraph
