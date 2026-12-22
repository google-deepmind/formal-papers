module

public import PaperLib.Combinatorics.Ramsey.FiniteIP
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.SuccPred.PNat

import PaperLib.Combinatorics.IPSet.Basic

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic

/-!
# Ordered Finite Unions, Finset `IP_r*` Families, and Partition Regularity

This module develops ordered finite unions of strictly increasing blocks in a linear order, the
families of $\mathrm{IP}$, $\mathrm{IP}_r$, $\mathrm{IP}^*$, and $\mathrm{IP}_r^*$ subsets of
finite sets, block-union composition and order transport, and strong partition regularity of ordered
finite unions via binary-support idempotent ultrafilters:

1. **Ordered finite unions, block-union composition, and order transport (`Finset`)**: Infinite and
   $r$-bounded ordered finite-unions families `Finset.orderedFiniteUnions` and
   `Finset.orderedFiniteUnionsFin`, `biUnion` characterizations, block-order lemmas
   (`Finset.max'_lt_min'_iff`, `Finset.disjoint_of_forall_lt`), block-union composition
   (`Finset.forall_lt_biUnion_of_max'_lt_min'`, `Finset.orderedFiniteUnions_biUnion_eq`,
   `Finset.orderedFiniteUnions_biUnion_subset`, `Finset.orderedFiniteUnionsFin_biUnion_eq`,
   `Finset.orderedFiniteUnionsFin_biUnion_subset`), and order transport along `OrderEmbedding`
   and `OrderIso` (including `Finset.pnatOrderIsoNat` and `Finset.natOrderIsoPNat`).
2. **Finset $\mathrm{IP}$, $\mathrm{IP}_r$, $\mathrm{IP}^*$, and $\mathrm{IP}_r^*$ families**:
   `Set.IsFinsetIPSet`, `Set.IsFinsetIPrSet`, `Set.IsFinsetIPStar`, and `Set.IsFinsetIPrStar`
   defined via inclusion $\mathrm{FU}(H) \subseteq B$ and $\mathrm{FU}_r(H) \subseteq B$, upward
   closedness, properness, hierarchy inclusions (`Set.IsFinsetIPrSet.anti_r`,
   `Set.IsFinsetIPSet.isFinsetIPrSet`, `Set.IsFinsetIPrStar.mono_r`,
   `Set.IsFinsetIPrStar.isFinsetIPStar`), block-sequence characterizations, and order-isomorphism
   invariance.
3. **Binary-support isomorphism, partition regularity, and the finset $\mathrm{IP}^*$ filter**:
   The binary-support map `Finset.binarySupport` sending $S \mapsto \sum_{k \in S} 2^k$, $2$-adic
   tail membership in idempotent ultrafilters on $\mathbb{N}_+$, strong partition regularity
   `Finset.exists_orderedFiniteUnions_mono_of_finite`,
   `Finset.exists_orderedFiniteUnions_mono_of_finite_of_linearOrder`, and
   `Finset.exists_orderedFiniteUnions_mono_of_finite_pnat`, the Ramsey property
   `Set.hasRamseyProperty_setOf_isFinsetIPSet`, finite intersection closure
   (`Set.IsFinsetIPStar.inter_nat`, `Set.IsFinsetIPStar.inter`,
   `Set.IsFinsetIPStar.biInter_finset`), and the proper filter `Set.finsetIPStarFilter`.

## Main declarations

- `Finset.orderedFiniteUnions`, `Finset.orderedFiniteUnions_eq_biUnion`,
  `Finset.nonempty_of_mem_orderedFiniteUnions`, `Finset.mem_orderedFiniteUnions_self`,
  `Finset.orderedFiniteUnionsFin`, `Finset.orderedFiniteUnionsFin_eq_biUnion`,
  `Finset.nonempty_of_mem_orderedFiniteUnionsFin`, `Finset.mem_orderedFiniteUnionsFin_self`,
  `Finset.max'_lt_min'_iff`, `Finset.disjoint_of_forall_lt`.
- `Finset.forall_lt_biUnion_of_max'_lt_min'`, `Finset.orderedFiniteUnions_biUnion_eq`,
  `Finset.orderedFiniteUnions_biUnion_subset`, `Finset.orderedFiniteUnionsFin_biUnion_eq`,
  `Finset.orderedFiniteUnionsFin_biUnion_subset`, `Finset.min'_map_orderEmbedding`,
  `Finset.max'_map_orderEmbedding`, `Finset.orderedFiniteUnions_map_orderEmbedding`,
  `Finset.orderedFiniteUnionsFin_map_orderEmbedding`, `Finset.pnatOrderIsoNat`,
  `Finset.natOrderIsoPNat`.
- `Set.IsFinsetIPSet`, `Set.IsFinsetIPSet.mono`, `Set.IsFinsetIPSet.nonempty`,
  `Set.not_isFinsetIPSet_empty`, `Set.isFinsetIPSet_univ`, `Set.isUpward_setOf_isFinsetIPSet`,
  `Set.isProper_setOf_isFinsetIPSet`, `Set.IsFinsetIPrSet`, `Set.IsFinsetIPrSet.mono`,
  `Set.IsFinsetIPrSet.anti_r`, `Set.IsFinsetIPSet.isFinsetIPrSet`, `Set.isFinsetIPrSet_zero_empty`,
  `Set.isFinsetIPrSet_zero`.
- `Set.IsFinsetIPStar`, `Set.IsFinsetIPStar.mono`, `Set.isFinsetIPStar_univ`,
  `Set.not_isFinsetIPStar_empty`, `Set.IsFinsetIPStar.nonempty`,
  `Set.isFinsetIPStar_iff_forall_orderedFiniteUnions`, `Set.IsFinsetIPrStar`,
  `Set.IsFinsetIPrStar.mono`, `Set.IsFinsetIPrStar.mono_r`, `Set.IsFinsetIPrStar.isFinsetIPStar`,
  `Set.not_isFinsetIPrStar_zero`, `Set.isFinsetIPrStar_univ`,
  `Set.isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin`, `Set.IsFinsetIPSet.map_orderEmbedding`,
  `Set.IsFinsetIPrSet.map_orderEmbedding`, `Set.isFinsetIPSet_image_orderIso`,
  `Set.isFinsetIPrSet_image_orderIso`, `Set.isFinsetIPStar_image_orderIso`,
  `Set.isFinsetIPrStar_image_orderIso`.
- `Finset.binarySupport`, `Finset.binarySupport_pos`, `Finset.binarySupport_injective`,
  `Finset.exists_finset_binarySupport`, `Finset.binarySupport_union_of_disjoint`,
  `Finset.pow_two_dvd_binarySupport_iff`, `Finset.pow_two_le_binarySupport`,
  `Finset.binarySupport_lt_pow_two_succ`, `Finset.max'_lt_min'_iff_binarySupport`.
- `Finset.exists_orderedFiniteUnions_mono_of_finite`,
  `Finset.exists_orderedFiniteUnions_mono_of_finite_of_linearOrder`,
  `Finset.exists_orderedFiniteUnions_mono_of_finite_pnat`,
  `Set.hasRamseyProperty_setOf_isFinsetIPSet`, `Set.IsFinsetIPStar.inter_nat`,
  `Set.IsFinsetIPStar.inter`, `Set.IsFinsetIPStar.biInter_finset`, `Set.finsetIPStarFilter`,
  `Set.mem_finsetIPStarFilter_iff`, `Set.finsetIPStarFilter_neBot`.

## References

* Sayan Goswami, *Cartesian products of two $CR$ sets*, arXiv:2402.09053 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Ordered finite unions, block-union composition, and order transport -/

namespace Finset

/-- The collection of nonempty finite unions `⋃ n ∈ K, H n` (`K` nonempty) of an infinite
sequence of finsets `H : ℕ → Finset α`. -/
def orderedFiniteUnions {α : Type*} (H : ℕ → Finset α) : Set (Finset α) :=
  {L : Finset α | ∃ K : Finset ℕ, K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ n ∈ K, x ∈ H n}

/-- Definitional equality for `Finset.orderedFiniteUnions`. -/
theorem orderedFiniteUnions_def {α : Type*} (H : ℕ → Finset α) :
    orderedFiniteUnions H =
      {L : Finset α | ∃ K : Finset ℕ, K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ n ∈ K, x ∈ H n} := rfl

/-- Membership characterization for `Finset.orderedFiniteUnions`. -/
@[simp, grind =] theorem mem_orderedFiniteUnions_iff {α : Type*} {H : ℕ → Finset α}
    {L : Finset α} :
    L ∈ orderedFiniteUnions H ↔
      ∃ K : Finset ℕ, K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ n ∈ K, x ∈ H n := Iff.rfl

/-- Characterization of `Finset.orderedFiniteUnions` via `Finset.biUnion` when `[DecidableEq α]`
is available. -/
theorem orderedFiniteUnions_eq_biUnion {α : Type*} [DecidableEq α] (H : ℕ → Finset α) :
    orderedFiniteUnions H =
      {L : Finset α | ∃ K : Finset ℕ, K.Nonempty ∧ L = K.biUnion H} := by
  ext L
  simp only [mem_orderedFiniteUnions_iff, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_biUnion]

/-- Every member of `Finset.orderedFiniteUnions H` is nonempty when each block `H n` is nonempty. -/
theorem nonempty_of_mem_orderedFiniteUnions {α : Type*} {H : ℕ → Finset α}
    (hH : ∀ n, (H n).Nonempty) {L : Finset α} (hL : L ∈ orderedFiniteUnions H) :
    L.Nonempty := by
  obtain ⟨K, ⟨n, hn⟩, hLK⟩ := hL
  obtain ⟨x, hx⟩ := hH n
  exact ⟨x, (hLK x).mpr ⟨n, hn, hx⟩⟩

/-- Each individual block `H n` belongs to `Finset.orderedFiniteUnions H`. -/
theorem mem_orderedFiniteUnions_self {α : Type*} (H : ℕ → Finset α) (n : ℕ) :
    H n ∈ orderedFiniteUnions H :=
  ⟨{n}, Finset.singleton_nonempty n, fun x ↦ by simp⟩

/-- The collection of nonempty finite unions `⋃ i ∈ K, H i` (`K` nonempty) of an `r`-tuple of
finsets `H : Fin r → Finset α`. -/
def orderedFiniteUnionsFin {α : Type*} {r : ℕ} (H : Fin r → Finset α) : Set (Finset α) :=
  {L : Finset α | ∃ K : Finset (Fin r), K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ i ∈ K, x ∈ H i}

/-- Definitional equality for `Finset.orderedFiniteUnionsFin`. -/
theorem orderedFiniteUnionsFin_def {α : Type*} {r : ℕ} (H : Fin r → Finset α) :
    orderedFiniteUnionsFin H =
      {L : Finset α | ∃ K : Finset (Fin r), K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ i ∈ K, x ∈ H i} := rfl

/-- Membership characterization for `Finset.orderedFiniteUnionsFin`. -/
@[simp, grind =] theorem mem_orderedFiniteUnionsFin_iff {α : Type*} {r : ℕ}
    {H : Fin r → Finset α} {L : Finset α} :
    L ∈ orderedFiniteUnionsFin H ↔
      ∃ K : Finset (Fin r), K.Nonempty ∧ ∀ x : α, x ∈ L ↔ ∃ i ∈ K, x ∈ H i := Iff.rfl

/-- Characterization of `Finset.orderedFiniteUnionsFin` via `Finset.biUnion` when `[DecidableEq α]`
is available. -/
theorem orderedFiniteUnionsFin_eq_biUnion {α : Type*} [DecidableEq α] {r : ℕ}
    (H : Fin r → Finset α) :
    orderedFiniteUnionsFin H =
      {L : Finset α | ∃ K : Finset (Fin r), K.Nonempty ∧ L = K.biUnion H} := by
  ext L
  simp only [mem_orderedFiniteUnionsFin_iff, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_biUnion]

/-- Every member of `Finset.orderedFiniteUnionsFin H` is nonempty when each block `H i` is
nonempty. -/
theorem nonempty_of_mem_orderedFiniteUnionsFin {α : Type*} {r : ℕ} {H : Fin r → Finset α}
    (hH : ∀ i, (H i).Nonempty) {L : Finset α} (hL : L ∈ orderedFiniteUnionsFin H) :
    L.Nonempty := by
  obtain ⟨K, ⟨i, hi⟩, hLK⟩ := hL
  obtain ⟨x, hx⟩ := hH i
  exact ⟨x, (hLK x).mpr ⟨i, hi, hx⟩⟩

/-- Each individual block `H i` belongs to `Finset.orderedFiniteUnionsFin H`. -/
theorem mem_orderedFiniteUnionsFin_self {α : Type*} {r : ℕ} (H : Fin r → Finset α) (i : Fin r) :
    H i ∈ orderedFiniteUnionsFin H :=
  ⟨{i}, Finset.singleton_nonempty i, fun x ↦ by simp⟩

/-- The `0`-tuple ordered finite-unions family is empty. -/
@[simp] theorem orderedFiniteUnionsFin_zero {α : Type*} (H : Fin 0 → Finset α) :
    orderedFiniteUnionsFin H = ∅ := by
  ext L
  simp only [mem_orderedFiniteUnionsFin_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro K ⟨i, _⟩ _
  exact Fin.elim0 i

/-- In a linear order, `s.max' hs < t.min' ht` if and only if every element of `s` is strictly
less than every element of `t`. -/
theorem max'_lt_min'_iff {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    s.max' hs < t.min' ht ↔ ∀ x ∈ s, ∀ y ∈ t, x < y := by
  simp only [max'_lt_iff, lt_min'_iff]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h y hy x hx ↦ h x hx y hy⟩

/-- Two finsets in a preorder are disjoint whenever every element of the first is strictly less
than every element of the second. -/
theorem disjoint_of_forall_lt {α : Type*} [Preorder α] {s t : Finset α}
    (h : ∀ x ∈ s, ∀ y ∈ t, x < y) : Disjoint s t :=
  Finset.disjoint_left.mpr fun x hxs hxt ↦ lt_irrefl x (h x hxs x hxt)

/-- Transitivity of strict block ordering along an infinite sequence of nonempty finsets. -/
theorem forall_lt_of_forall_succ_lt {α : Type*} [LinearOrder α] {H : ℕ → Finset α}
    (hH : ∀ n, (H n).Nonempty) (hstep : ∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y)
    {m n : ℕ} (hmn : m < n) : ∀ x ∈ H m, ∀ y ∈ H n, x < y := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + 1 + d := ⟨n - m - 1, by omega⟩
  clear hmn
  induction d with
  | zero => exact hstep m
  | succ d ih =>
    intro x hx y hy
    obtain ⟨z, hz⟩ := hH (m + 1 + d)
    exact lt_trans (ih x hx z hz) (hstep (m + 1 + d) z hz y hy)

/-- If `K₁.max' hK₁ < K₂.min' hK₂` and `H` is strictly increasing across indices, then every
element of `K₁.biUnion H` is strictly less than every element of `K₂.biUnion H`. -/
theorem forall_lt_biUnion_of_max'_lt_min' {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    [DecidableEq α] {H : ι → Finset α}
    (hord : ∀ i j : ι, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y)
    {K₁ K₂ : Finset ι} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hlt : K₁.max' hK₁ < K₂.min' hK₂) :
    ∀ x ∈ K₁.biUnion H, ∀ y ∈ K₂.biUnion H, x < y := by
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
  exact hord i j ((max'_lt_min'_iff hK₁ hK₂).mp hlt i hi j hj) x hxi y hyj

/-- Block-union composition identity for infinite ordered finite unions: `FU(G_m.biUnion H)`
equals the image of `FU(G)` under `K ↦ K.biUnion H`. -/
theorem orderedFiniteUnions_biUnion_eq {α : Type*} [DecidableEq α]
    (H : ℕ → Finset α) (G : ℕ → Finset ℕ) :
    orderedFiniteUnions (fun m ↦ (G m).biUnion H) =
      (fun K : Finset ℕ ↦ K.biUnion H) '' orderedFiniteUnions G := by
  rw [orderedFiniteUnions_eq_biUnion, orderedFiniteUnions_eq_biUnion]
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.biUnion G, ⟨J, hJ, rfl⟩, by rw [Finset.biUnion_biUnion]⟩
  · rintro ⟨_, ⟨J, hJ, rfl⟩, rfl⟩
    exact ⟨J, hJ, by rw [Finset.biUnion_biUnion]⟩

/-- Block-union inclusion for infinite ordered finite unions when each block `G m` is nonempty:
`FU(G_m.biUnion H) ⊆ FU(H)`. -/
theorem orderedFiniteUnions_biUnion_subset {α : Type*} [DecidableEq α]
    (H : ℕ → Finset α) {G : ℕ → Finset ℕ} (hG : ∀ m, (G m).Nonempty) :
    orderedFiniteUnions (fun m ↦ (G m).biUnion H) ⊆ orderedFiniteUnions H := by
  rw [orderedFiniteUnions_biUnion_eq]
  rintro _ ⟨K, hK, rfl⟩
  exact (orderedFiniteUnions_eq_biUnion H).symm ▸
    ⟨K, nonempty_of_mem_orderedFiniteUnions hG hK, rfl⟩

/-- Block-union composition identity for `r`-bounded ordered finite unions:
`FU_r(G_j.biUnion H)` equals the image of `FU_r(G)` under `K ↦ K.biUnion H`. -/
theorem orderedFiniteUnionsFin_biUnion_eq {α : Type*} [DecidableEq α] {l r : ℕ}
    (H : Fin l → Finset α) (G : Fin r → Finset (Fin l)) :
    orderedFiniteUnionsFin (fun j ↦ (G j).biUnion H) =
      (fun K : Finset (Fin l) ↦ K.biUnion H) '' orderedFiniteUnionsFin G := by
  rw [orderedFiniteUnionsFin_eq_biUnion, orderedFiniteUnionsFin_eq_biUnion]
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.biUnion G, ⟨J, hJ, rfl⟩, by rw [Finset.biUnion_biUnion]⟩
  · rintro ⟨_, ⟨J, hJ, rfl⟩, rfl⟩
    exact ⟨J, hJ, by rw [Finset.biUnion_biUnion]⟩

/-- Block-union inclusion for `r`-bounded ordered finite unions when each block `G j` is nonempty:
`FU_r(G_j.biUnion H) ⊆ FU_l(H)`. -/
theorem orderedFiniteUnionsFin_biUnion_subset {α : Type*} [DecidableEq α] {l r : ℕ}
    (H : Fin l → Finset α) {G : Fin r → Finset (Fin l)} (hG : ∀ j, (G j).Nonempty) :
    orderedFiniteUnionsFin (fun j ↦ (G j).biUnion H) ⊆ orderedFiniteUnionsFin H := by
  rw [orderedFiniteUnionsFin_biUnion_eq]
  rintro _ ⟨K, hK, rfl⟩
  exact (orderedFiniteUnionsFin_eq_biUnion H).symm ▸
    ⟨K, nonempty_of_mem_orderedFiniteUnionsFin hG hK, rfl⟩

/-- Order embeddings commute with `Finset.min'`. -/
theorem min'_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (φ : α ↪o β) {s : Finset α} (hs : s.Nonempty) :
    (s.map φ.toEmbedding).min' (Finset.map_nonempty.mpr hs) = φ (s.min' hs) := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (Finset.mem_map_of_mem φ.toEmbedding (Finset.min'_mem s hs))
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact φ.monotone (Finset.min'_le s x hx)

/-- Order embeddings commute with `Finset.max'`. -/
theorem max'_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (φ : α ↪o β) {s : Finset α} (hs : s.Nonempty) :
    (s.map φ.toEmbedding).max' (Finset.map_nonempty.mpr hs) = φ (s.max' hs) := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact φ.monotone (Finset.le_max' s x hx)
  · exact Finset.le_max' _ _ (Finset.mem_map_of_mem φ.toEmbedding (Finset.max'_mem s hs))

/-- Mapping blocks along an order embedding `φ : α ↪o β` commutes with `Finset.orderedFiniteUnions`.
-/
theorem orderedFiniteUnions_map_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    (φ : α ↪o β) (H : ℕ → Finset α) :
    orderedFiniteUnions (fun n ↦ (H n).map φ.toEmbedding) =
      (fun L : Finset α ↦ L.map φ.toEmbedding) '' orderedFiniteUnions H := by
  classical
  ext M
  simp only [mem_orderedFiniteUnions_iff, Set.mem_image]
  constructor
  · rintro ⟨K, hK, hMK⟩
    refine ⟨K.biUnion H, ⟨K, hK, fun x ↦ Finset.mem_biUnion⟩, ?_⟩
    ext y
    rw [Finset.mem_map, hMK y]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn, hxn⟩ := Finset.mem_biUnion.mp hx
      exact ⟨n, hn, Finset.mem_map_of_mem _ hxn⟩
    · rintro ⟨n, hn, hy⟩
      obtain ⟨x, hxn, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, Finset.mem_biUnion.mpr ⟨n, hn, hxn⟩, rfl⟩
  · rintro ⟨L, ⟨K, hK, hLK⟩, rfl⟩
    refine ⟨K, hK, fun y ↦ ?_⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn, hxn⟩ := (hLK x).mp hx
      exact ⟨n, hn, Finset.mem_map_of_mem _ hxn⟩
    · rintro ⟨n, hn, hy⟩
      obtain ⟨x, hxn, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, (hLK x).mpr ⟨n, hn, hxn⟩, rfl⟩

/-- Mapping blocks along an order embedding `φ : α ↪o β` commutes with
`Finset.orderedFiniteUnionsFin`. -/
theorem orderedFiniteUnionsFin_map_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    (φ : α ↪o β) {r : ℕ} (H : Fin r → Finset α) :
    orderedFiniteUnionsFin (fun i ↦ (H i).map φ.toEmbedding) =
      (fun L : Finset α ↦ L.map φ.toEmbedding) '' orderedFiniteUnionsFin H := by
  classical
  ext M
  simp only [mem_orderedFiniteUnionsFin_iff, Set.mem_image]
  constructor
  · rintro ⟨K, hK, hMK⟩
    refine ⟨K.biUnion H, ⟨K, hK, fun x ↦ Finset.mem_biUnion⟩, ?_⟩
    ext y
    rw [Finset.mem_map, hMK y]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i, hi, Finset.mem_map_of_mem _ hxi⟩
    · rintro ⟨i, hi, hy⟩
      obtain ⟨x, hxi, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩, rfl⟩
  · rintro ⟨L, ⟨K, hK, hLK⟩, rfl⟩
    refine ⟨K, hK, fun y ↦ ?_⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := (hLK x).mp hx
      exact ⟨i, hi, Finset.mem_map_of_mem _ hxi⟩
    · rintro ⟨i, hi, hy⟩
      obtain ⟨x, hxi, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x, (hLK x).mpr ⟨i, hi, hxi⟩, rfl⟩

/-- Canonical order isomorphism `ℕ+ ≃o ℕ` sending `p ↦ p - 1`. -/
def pnatOrderIsoNat : ℕ+ ≃o ℕ where
  toFun p := (p : ℕ) - 1
  invFun n := ⟨n + 1, Nat.succ_pos n⟩
  left_inv p := Subtype.ext (by rcases p with ⟨p, hp⟩; change p - 1 + 1 = p; omega)
  right_inv n := by dsimp
  map_rel_iff' {p q} := by
    rcases p with ⟨p, hp⟩
    rcases q with ⟨q, hq⟩
    change p - 1 ≤ q - 1 ↔ p ≤ q
    omega

/-- Evaluation of `Finset.pnatOrderIsoNat`. -/
@[simp] theorem pnatOrderIsoNat_apply (p : ℕ+) : pnatOrderIsoNat p = (p : ℕ) - 1 := rfl

/-- Canonical order isomorphism `ℕ ≃o ℕ+` sending `n ↦ n + 1`. -/
def natOrderIsoPNat : ℕ ≃o ℕ+ :=
  pnatOrderIsoNat.symm

/-- Evaluation of `Finset.natOrderIsoPNat`. -/
@[simp] theorem natOrderIsoPNat_apply (n : ℕ) :
    natOrderIsoPNat n = ⟨n + 1, Nat.succ_pos n⟩ := rfl

end Finset

private lemma pairwiseDisjoint_of_forall_succ_lt {α : Type*} [LinearOrder α] {H : ℕ → Finset α}
    (hH : ∀ n, (H n).Nonempty) (hstep : ∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y)
    (S : Set ℕ) : S.PairwiseDisjoint H := by
  intro m _ n _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Finset.disjoint_of_forall_lt (Finset.forall_lt_of_forall_succ_lt hH hstep hlt)
  · exact (Finset.disjoint_of_forall_lt (Finset.forall_lt_of_forall_succ_lt hH hstep hlt)).symm

/-! ### 2. Finset `IP`, `IP_r`, `IP*`, and `IP_r*` families and order transport -/

namespace Set

section FinsetFamilies

variable {α : Type*} [LinearOrder α]

/-- A family `B : Set (Finset α)` is a *finset $\mathrm{IP}$-set* if
`Finset.orderedFiniteUnions H ⊆ B` for some strictly ordered infinite sequence `H : ℕ → Finset α`
of nonempty finsets. -/
def IsFinsetIPSet (B : Set (Finset α)) : Prop :=
  ∃ H : ℕ → Finset α, (∀ n, (H n).Nonempty) ∧
    (∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y) ∧ Finset.orderedFiniteUnions H ⊆ B

/-- Definitional equality for `Set.IsFinsetIPSet`. -/
theorem isFinsetIPSet_def (B : Set (Finset α)) :
    B.IsFinsetIPSet =
      (∃ H : ℕ → Finset α, (∀ n, (H n).Nonempty) ∧
        (∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y) ∧ Finset.orderedFiniteUnions H ⊆ B) := rfl

/-- Unfolding equivalence for `Set.IsFinsetIPSet`. -/
@[simp, grind =] theorem isFinsetIPSet_iff {B : Set (Finset α)} :
    B.IsFinsetIPSet ↔
      ∃ H : ℕ → Finset α, (∀ n, (H n).Nonempty) ∧
        (∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y) ∧
        Finset.orderedFiniteUnions H ⊆ B := Iff.rfl

/-- Supersets of finset $\mathrm{IP}$-sets are finset $\mathrm{IP}$-sets. -/
theorem IsFinsetIPSet.mono {A B : Set (Finset α)} (hA : A.IsFinsetIPSet) (hAB : A ⊆ B) :
    B.IsFinsetIPSet := by
  obtain ⟨H, hH, hord, hsub⟩ := hA
  exact ⟨H, hH, hord, hsub.trans hAB⟩

/-- Every finset $\mathrm{IP}$-set is nonempty. -/
theorem IsFinsetIPSet.nonempty {B : Set (Finset α)} (hB : B.IsFinsetIPSet) : B.Nonempty := by
  obtain ⟨H, _, _, hsub⟩ := hB
  exact ⟨H 0, hsub (Finset.mem_orderedFiniteUnions_self H 0)⟩

/-- The empty collection is never a finset $\mathrm{IP}$-set. -/
theorem not_isFinsetIPSet_empty : ¬ (∅ : Set (Finset α)).IsFinsetIPSet :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- On a nonempty linear order without maximum element, `Set.univ` is a finset $\mathrm{IP}$-set. -/
theorem isFinsetIPSet_univ [Nonempty α] [NoMaxOrder α] :
    (Set.univ : Set (Finset α)).IsFinsetIPSet := by
  obtain ⟨f, hf⟩ := Nat.exists_strictMono α
  refine ⟨fun n ↦ {f n}, fun n ↦ Finset.singleton_nonempty (f n), fun n x hx y hy ↦ ?_,
    Set.subset_univ _⟩
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact hf (Nat.lt_succ_self n)

/-- The family of finset $\mathrm{IP}$-sets is upward closed. -/
theorem isUpward_setOf_isFinsetIPSet :
    SetFamily.IsUpward {B : Set (Finset α) | B.IsFinsetIPSet} :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- On a nonempty linear order without maximum element, the family of finset $\mathrm{IP}$-sets is
proper (`Set.univ` belongs to it and `∅` does not). -/
theorem isProper_setOf_isFinsetIPSet [Nonempty α] [NoMaxOrder α] :
    SetFamily.IsProper {B : Set (Finset α) | B.IsFinsetIPSet} :=
  ⟨isFinsetIPSet_univ, not_isFinsetIPSet_empty⟩

/-- A family `B : Set (Finset α)` is a *finset $\mathrm{IP}_r$-set* if
`Finset.orderedFiniteUnionsFin H ⊆ B` for some strictly ordered `r`-tuple `H : Fin r → Finset α`
of nonempty finsets. -/
def IsFinsetIPrSet (r : ℕ) (B : Set (Finset α)) : Prop :=
  ∃ H : Fin r → Finset α, (∀ i, (H i).Nonempty) ∧
    (∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) ∧
    Finset.orderedFiniteUnionsFin H ⊆ B

/-- Definitional equality for `Set.IsFinsetIPrSet`. -/
theorem isFinsetIPrSet_def (r : ℕ) (B : Set (Finset α)) :
    B.IsFinsetIPrSet r =
      (∃ H : Fin r → Finset α, (∀ i, (H i).Nonempty) ∧
        (∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) ∧
        Finset.orderedFiniteUnionsFin H ⊆ B) := rfl

/-- Unfolding equivalence for `Set.IsFinsetIPrSet`. -/
@[simp, grind =] theorem isFinsetIPrSet_iff {r : ℕ} {B : Set (Finset α)} :
    B.IsFinsetIPrSet r ↔
      ∃ H : Fin r → Finset α, (∀ i, (H i).Nonempty) ∧
        (∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) ∧
        Finset.orderedFiniteUnionsFin H ⊆ B := Iff.rfl

/-- Supersets of finset $\mathrm{IP}_r$-sets are finset $\mathrm{IP}_r$-sets. -/
theorem IsFinsetIPrSet.mono {r : ℕ} {A B : Set (Finset α)}
    (hA : A.IsFinsetIPrSet r) (hAB : A ⊆ B) : B.IsFinsetIPrSet r := by
  obtain ⟨H, hH, hord, hsub⟩ := hA
  exact ⟨H, hH, hord, hsub.trans hAB⟩

/-- Antitonicity in `r`: if `r₁ ≤ r₂`, every finset $\mathrm{IP}_{r₂}$-set is a finset
$\mathrm{IP}_{r₁}$-set. -/
theorem IsFinsetIPrSet.anti_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {B : Set (Finset α)}
    (hB : B.IsFinsetIPrSet r₂) : B.IsFinsetIPrSet r₁ := by
  obtain ⟨H, hH, hord, hsub⟩ := hB
  let H' : Fin r₁ → Finset α := fun i ↦ H (Fin.castLE hle i)
  refine ⟨H', fun i ↦ hH _, fun i j hij ↦ hord _ _ hij, fun L hL ↦ hsub ?_⟩
  obtain ⟨K, hK, hLK⟩ := hL
  exact ⟨K.map (Fin.castLEEmb hle), hK.map, fun x ↦ by simp [hLK, H']⟩

/-- Every finset $\mathrm{IP}$-set is a finset $\mathrm{IP}_r$-set for every `r : ℕ`. -/
theorem IsFinsetIPSet.isFinsetIPrSet {B : Set (Finset α)} (hB : B.IsFinsetIPSet) (r : ℕ) :
    B.IsFinsetIPrSet r := by
  obtain ⟨H, hH, hstep, hsub⟩ := hB
  let H' : Fin r → Finset α := fun i ↦ H i.val
  refine ⟨H', fun i ↦ hH i.val, fun i j hij ↦ Finset.forall_lt_of_forall_succ_lt hH hstep hij,
    fun L hL ↦ hsub ?_⟩
  obtain ⟨K, hK, hLK⟩ := hL
  exact ⟨K.map Fin.valEmbedding, hK.map, fun x ↦ by simp [hLK, H']⟩

/-- Every family `B : Set (Finset α)` is vacuously a finset $\mathrm{IP}_0$-set. -/
theorem isFinsetIPrSet_zero (B : Set (Finset α)) : B.IsFinsetIPrSet 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun L hL ↦ by
    obtain ⟨K, ⟨i, _⟩, _⟩ := hL
    exact Fin.elim0 i⟩

/-- The empty collection is a finset $\mathrm{IP}_0$-set. -/
theorem isFinsetIPrSet_zero_empty : (∅ : Set (Finset α)).IsFinsetIPrSet 0 :=
  isFinsetIPrSet_zero ∅

/-- A family `A : Set (Finset α)` is a *finset $\mathrm{IP}^*$-set* if it intersects every finset
$\mathrm{IP}$-set in `Finset α`. -/
def IsFinsetIPStar (A : Set (Finset α)) : Prop :=
  ∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPSet → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsFinsetIPStar`. -/
theorem isFinsetIPStar_def (A : Set (Finset α)) :
    A.IsFinsetIPStar = (∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPSet → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsFinsetIPStar`. -/
@[simp, grind =] theorem isFinsetIPStar_iff {A : Set (Finset α)} :
    A.IsFinsetIPStar ↔ ∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPSet → (A ∩ B).Nonempty := Iff.rfl

/-- `A.IsFinsetIPStar` coincides with membership in
`SetFamily.dual {B : Set (Finset α) | B.IsFinsetIPSet}`. -/
theorem isFinsetIPStar_eq_mem_dual {A : Set (Finset α)} :
    A.IsFinsetIPStar ↔ A ∈ SetFamily.dual {B : Set (Finset α) | B.IsFinsetIPSet} := Iff.rfl

/-- Supersets of finset $\mathrm{IP}^*$-sets are finset $\mathrm{IP}^*$-sets. -/
theorem IsFinsetIPStar.mono {A B : Set (Finset α)} (hA : A.IsFinsetIPStar) (hAB : A ⊆ B) :
    B.IsFinsetIPStar :=
  fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)

/-- `Set.univ` is a finset $\mathrm{IP}^*$-set in every linear order. -/
theorem isFinsetIPStar_univ : (Set.univ : Set (Finset α)).IsFinsetIPStar := by
  intro B hB
  obtain ⟨L, hL⟩ := hB.nonempty
  exact ⟨L, Set.mem_univ L, hL⟩

/-- On a nonempty linear order without maximum element, `∅` is not a finset $\mathrm{IP}^*$-set. -/
theorem not_isFinsetIPStar_empty [Nonempty α] [NoMaxOrder α] :
    ¬ (∅ : Set (Finset α)).IsFinsetIPStar := by
  intro h
  obtain ⟨L, hL, _⟩ := h isFinsetIPSet_univ
  exact Set.notMem_empty L hL

/-- On a nonempty linear order without maximum element, every finset $\mathrm{IP}^*$-set is
nonempty. -/
theorem IsFinsetIPStar.nonempty [Nonempty α] [NoMaxOrder α] {A : Set (Finset α)}
    (hA : A.IsFinsetIPStar) : A.Nonempty := by
  obtain ⟨L, hLA, _⟩ := hA isFinsetIPSet_univ
  exact ⟨L, hLA⟩

/-- Block-sequence characterization of `Set.IsFinsetIPStar`. -/
theorem isFinsetIPStar_iff_forall_orderedFiniteUnions {A : Set (Finset α)} :
    A.IsFinsetIPStar ↔
      ∀ H : ℕ → Finset α, (∀ n, (H n).Nonempty) →
        (∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y) →
        (A ∩ Finset.orderedFiniteUnions H).Nonempty := by
  rw [isFinsetIPStar_iff]
  refine ⟨fun h H hH hord ↦ h ⟨H, hH, hord, Subset.rfl⟩, fun h ↦ ?_⟩
  rintro B ⟨H, hH, hord, hsub⟩
  exact (h H hH hord).mono (Set.inter_subset_inter_right A hsub)

/-- A family `A : Set (Finset α)` is a *finset $\mathrm{IP}_r^*$-set* if it intersects every
finset $\mathrm{IP}_r$-set in `Finset α`. -/
def IsFinsetIPrStar (r : ℕ) (A : Set (Finset α)) : Prop :=
  ∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPrSet r → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsFinsetIPrStar`. -/
theorem isFinsetIPrStar_def (r : ℕ) (A : Set (Finset α)) :
    A.IsFinsetIPrStar r =
      (∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPrSet r → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsFinsetIPrStar`. -/
@[simp, grind =] theorem isFinsetIPrStar_iff {r : ℕ} {A : Set (Finset α)} :
    A.IsFinsetIPrStar r ↔
      ∀ ⦃B : Set (Finset α)⦄, B.IsFinsetIPrSet r → (A ∩ B).Nonempty := Iff.rfl

/-- Supersets of finset $\mathrm{IP}_r^*$-sets are finset $\mathrm{IP}_r^*$-sets. -/
theorem IsFinsetIPrStar.mono {r : ℕ} {A B : Set (Finset α)} (hA : A.IsFinsetIPrStar r)
    (hAB : A ⊆ B) : B.IsFinsetIPrStar r :=
  fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)

/-- Monotonicity in `r`: if `r₁ ≤ r₂`, every finset $\mathrm{IP}_{r₁}^*$-set is a finset
$\mathrm{IP}_{r₂}^*$-set. -/
theorem IsFinsetIPrStar.mono_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set (Finset α)}
    (hA : A.IsFinsetIPrStar r₁) : A.IsFinsetIPrStar r₂ :=
  fun _ hB ↦ hA (hB.anti_r hle)

/-- Every finset $\mathrm{IP}_r^*$-set is a finset $\mathrm{IP}^*$-set. -/
theorem IsFinsetIPrStar.isFinsetIPStar {r : ℕ} {A : Set (Finset α)} (hA : A.IsFinsetIPrStar r) :
    A.IsFinsetIPStar :=
  fun _ hB ↦ hA (hB.isFinsetIPrSet r)

/-- No collection is a finset $\mathrm{IP}_0^*$-set. -/
theorem not_isFinsetIPrStar_zero (A : Set (Finset α)) : ¬ A.IsFinsetIPrStar 0 := by
  intro h
  obtain ⟨L, _, hL⟩ := h isFinsetIPrSet_zero_empty
  exact Set.notMem_empty L hL

/-- For `1 ≤ r`, `Set.univ` is a finset $\mathrm{IP}_r^*$-set. -/
theorem isFinsetIPrStar_univ {r : ℕ} (hr : 1 ≤ r) :
    (Set.univ : Set (Finset α)).IsFinsetIPrStar r := by
  rintro B ⟨H, _, _, hsub⟩
  exact ⟨H ⟨0, hr⟩, Set.mem_univ _, hsub (Finset.mem_orderedFiniteUnionsFin_self H ⟨0, hr⟩)⟩

/-- Block-tuple characterization of `Set.IsFinsetIPrStar`. -/
theorem isFinsetIPrStar_iff_forall_orderedFiniteUnionsFin {r : ℕ} {A : Set (Finset α)} :
    A.IsFinsetIPrStar r ↔
      ∀ H : Fin r → Finset α, (∀ i, (H i).Nonempty) →
        (∀ i j : Fin r, i < j → ∀ x ∈ H i, ∀ y ∈ H j, x < y) →
        (A ∩ Finset.orderedFiniteUnionsFin H).Nonempty := by
  rw [isFinsetIPrStar_iff]
  refine ⟨fun h H hH hord ↦ h ⟨H, hH, hord, Subset.rfl⟩, fun h ↦ ?_⟩
  rintro B ⟨H, hH, hord, hsub⟩
  exact (h H hH hord).mono (Set.inter_subset_inter_right A hsub)

end FinsetFamilies

section OrderTransport

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Order embeddings preserve finset $\mathrm{IP}$-sets under elementwise image `L ↦ L.map φ`. -/
theorem IsFinsetIPSet.map_orderEmbedding (φ : α ↪o β) {B : Set (Finset α)}
    (hB : B.IsFinsetIPSet) :
    ((fun L : Finset α ↦ L.map φ.toEmbedding) '' B).IsFinsetIPSet := by
  obtain ⟨H, hH, hord, hsub⟩ := hB
  refine ⟨fun n ↦ (H n).map φ.toEmbedding, fun n ↦ (hH n).map, fun n x hx y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact φ.lt_iff_lt.mpr (hord n a ha b hb)
  · rw [Finset.orderedFiniteUnions_map_orderEmbedding]
    exact Set.image_mono hsub

/-- Order embeddings preserve finset $\mathrm{IP}_r$-sets under elementwise image
`L ↦ L.map φ`. -/
theorem IsFinsetIPrSet.map_orderEmbedding (φ : α ↪o β) {r : ℕ} {B : Set (Finset α)}
    (hB : B.IsFinsetIPrSet r) :
    ((fun L : Finset α ↦ L.map φ.toEmbedding) '' B).IsFinsetIPrSet r := by
  obtain ⟨H, hH, hord, hsub⟩ := hB
  refine ⟨fun i ↦ (H i).map φ.toEmbedding, fun i ↦ (hH i).map, fun i j hij x hx y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact φ.lt_iff_lt.mpr (hord i j hij a ha b hb)
  · rw [Finset.orderedFiniteUnionsFin_map_orderEmbedding]
    exact Set.image_mono hsub

private lemma map_orderIso_symm_image {γ δ : Type*} [LinearOrder γ] [LinearOrder δ]
    (e : γ ≃o δ) (S : Set (Finset γ)) :
    (fun M : Finset δ ↦ M.map e.symm.toOrderEmbedding.toEmbedding) ''
      ((fun L : Finset γ ↦ L.map e.toEquiv.toEmbedding) '' S) = S := by
  ext L
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨L', hL', rfl⟩, rfl⟩
    convert hL' using 1
    ext x
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, OrderIso.coe_toOrderEmbedding,
      Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  · intro hL
    refine ⟨L.map e.toEquiv.toEmbedding, ⟨L, hL, rfl⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, OrderIso.coe_toOrderEmbedding,
      Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma map_orderEmbedding_orderIso_eq {γ δ : Type*} [LinearOrder γ] [LinearOrder δ]
    (e : γ ≃o δ) (S : Set (Finset γ)) :
    (fun L : Finset γ ↦ L.map e.toOrderEmbedding.toEmbedding) '' S =
      (fun L : Finset γ ↦ L.map e.toEquiv.toEmbedding) '' S := by
  ext M
  simp only [Set.mem_image]
  constructor <;> rintro ⟨L, hL, rfl⟩ <;>
    exact ⟨L, hL, Finset.ext fun y ↦ by simp only [Finset.mem_map]; rfl⟩

/-- Order isomorphisms preserve finset $\mathrm{IP}$-sets in both directions. -/
theorem isFinsetIPSet_image_orderIso (e : α ≃o β) (B : Set (Finset α)) :
    ((fun L : Finset α ↦ L.map e.toEquiv.toEmbedding) '' B).IsFinsetIPSet ↔
      B.IsFinsetIPSet := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map_orderEmbedding e.symm.toOrderEmbedding
    rwa [map_orderIso_symm_image e B] at h'
  · rw [← map_orderEmbedding_orderIso_eq e B]
    exact h.map_orderEmbedding e.toOrderEmbedding

/-- Order isomorphisms preserve finset $\mathrm{IP}_r$-sets in both directions. -/
theorem isFinsetIPrSet_image_orderIso (e : α ≃o β) (r : ℕ) (B : Set (Finset α)) :
    ((fun L : Finset α ↦ L.map e.toEquiv.toEmbedding) '' B).IsFinsetIPrSet r ↔
      B.IsFinsetIPrSet r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map_orderEmbedding e.symm.toOrderEmbedding
    rwa [map_orderIso_symm_image e B] at h'
  · rw [← map_orderEmbedding_orderIso_eq e B]
    exact h.map_orderEmbedding e.toOrderEmbedding

/-- Order isomorphisms preserve finset $\mathrm{IP}^*$-sets in both directions. -/
theorem isFinsetIPStar_image_orderIso (e : α ≃o β) (A : Set (Finset α)) :
    ((fun L : Finset α ↦ L.map e.toEquiv.toEmbedding) '' A).IsFinsetIPStar ↔
      A.IsFinsetIPStar := by
  let f : Finset α → Finset β := fun L ↦ L.map e.toEquiv.toEmbedding
  let g : Finset β → Finset α := fun M ↦ M.map e.symm.toEquiv.toEmbedding
  have hfg : ∀ M : Finset β, f (g M) = M := fun M ↦ by
    ext y; simp [f, g]
  constructor
  · intro hA B hB
    have hBf : (f '' B).IsFinsetIPSet := (isFinsetIPSet_image_orderIso e B).mpr hB
    obtain ⟨M, ⟨L₁, hL₁, rfl⟩, ⟨L₂, hL₂, hEq⟩⟩ := hA hBf
    have hL : L₁ = L₂ := Finset.map_injective e.toEquiv.toEmbedding hEq.symm
    exact ⟨L₁, hL₁, hL ▸ hL₂⟩
  · intro hA C hC
    have hCg : (g '' C).IsFinsetIPSet := (isFinsetIPSet_image_orderIso e.symm C).mpr hC
    obtain ⟨L, hLA, M, hMC, rfl⟩ := hA hCg
    exact ⟨f (g M), ⟨g M, hLA, rfl⟩, (hfg M).symm ▸ hMC⟩

/-- Order isomorphisms preserve finset $\mathrm{IP}_r^*$-sets in both directions. -/
theorem isFinsetIPrStar_image_orderIso (e : α ≃o β) (r : ℕ) (A : Set (Finset α)) :
    ((fun L : Finset α ↦ L.map e.toEquiv.toEmbedding) '' A).IsFinsetIPrStar r ↔
      A.IsFinsetIPrStar r := by
  let f : Finset α → Finset β := fun L ↦ L.map e.toEquiv.toEmbedding
  let g : Finset β → Finset α := fun M ↦ M.map e.symm.toEquiv.toEmbedding
  have hfg : ∀ M : Finset β, f (g M) = M := fun M ↦ by
    ext y; simp [f, g]
  constructor
  · intro hA B hB
    have hBf : (f '' B).IsFinsetIPrSet r := (isFinsetIPrSet_image_orderIso e r B).mpr hB
    obtain ⟨M, ⟨L₁, hL₁, rfl⟩, ⟨L₂, hL₂, hEq⟩⟩ := hA hBf
    have hL : L₁ = L₂ := Finset.map_injective e.toEquiv.toEmbedding hEq.symm
    exact ⟨L₁, hL₁, hL ▸ hL₂⟩
  · intro hA C hC
    have hCg : (g '' C).IsFinsetIPrSet r := (isFinsetIPrSet_image_orderIso e.symm r C).mpr hC
    obtain ⟨L, hLA, M, hMC, rfl⟩ := hA hCg
    exact ⟨f (g M), ⟨g M, hLA, rfl⟩, (hfg M).symm ▸ hMC⟩

end OrderTransport

end Set

/-! ### 3. Binary-support isomorphism, partition regularity, and the finset `IP*` filter -/

private lemma sum_pow_two_range_lt' (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℕ) ^ j < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_pow_two_lt_of_max_mem {S₁ S₂ : Finset ℕ} {M : ℕ}
    (hmax : ∀ k ∈ symmDiff S₁ S₂, k ≤ M) (hM : M ∈ S₁ \ S₂) :
    ∑ k ∈ S₂, (2 : ℕ) ^ k < ∑ k ∈ S₁, (2 : ℕ) ^ k := by
  have hM₁ : M ∈ S₁ := (Finset.mem_sdiff.mp hM).1
  have hM₂ : M ∉ S₂ := (Finset.mem_sdiff.mp hM).2
  have hgt : ∀ k : ℕ, M < k → (k ∈ S₁ ↔ k ∈ S₂) := by
    intro k hk
    have hknot : k ∉ symmDiff S₁ S₂ := fun hm ↦ not_lt_of_ge (hmax k hm) hk
    by_contra hiff
    rw [not_iff] at hiff
    exact hknot (Finset.mem_symmDiff.mpr (by tauto))
  let Hi₁ := S₁.filter (M < ·)
  let Hi₂ := S₂.filter (M < ·)
  have hHi : Hi₁ = Hi₂ := by
    ext k; simp only [Hi₁, Hi₂, Finset.mem_filter]; exact and_congr_left (hgt k)
  have hS₁_ge : 2 ^ M + ∑ k ∈ Hi₁, (2 : ℕ) ^ k ≤ ∑ k ∈ S₁, (2 : ℕ) ^ k := by
    have hsub : insert M Hi₁ ⊆ S₁ := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkHi
      · exact hM₁
      · exact (Finset.mem_filter.mp hkHi).1
    have hnot : M ∉ Hi₁ := fun hm ↦ lt_irrefl M (Finset.mem_filter.mp hm).2
    calc 2 ^ M + ∑ k ∈ Hi₁, (2 : ℕ) ^ k
        = ∑ k ∈ insert M Hi₁, (2 : ℕ) ^ k := (Finset.sum_insert hnot).symm
      _ ≤ ∑ k ∈ S₁, (2 : ℕ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  let Lo₂ := S₂.filter (· < M)
  have hS₂_eq :
      ∑ k ∈ S₂, (2 : ℕ) ^ k = (∑ k ∈ Lo₂, (2 : ℕ) ^ k) + ∑ k ∈ Hi₁, (2 : ℕ) ^ k := by
    have hunion : Lo₂ ∪ Hi₂ = S₂ := by
      ext k
      simp only [Lo₂, Hi₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      · intro hk
        rcases lt_trichotomy k M with hlt | rfl | hgt'
        · exact Or.inl ⟨hk, hlt⟩
        · exact absurd hk hM₂
        · exact Or.inr ⟨hk, hgt'⟩
    have hdisj : Disjoint Lo₂ Hi₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Lo₂, Hi₂, Finset.mem_filter] at hk1 hk2
      omega
    rw [hHi, ← Finset.sum_union hdisj, hunion]
  have hLo₂_lt : ∑ k ∈ Lo₂, (2 : ℕ) ^ k < 2 ^ M := by
    have hsub : Lo₂ ⊆ Finset.range M := fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    exact lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
      (sum_pow_two_range_lt' M)
  omega

namespace Finset

/-- The binary-support map sending `S : Finset ℕ` to `∑ k ∈ S, 2 ^ k`. -/
def binarySupport (S : Finset ℕ) : ℕ :=
  ∑ k ∈ S, (2 : ℕ) ^ k

/-- Definitional equality for `Finset.binarySupport`. -/
theorem binarySupport_def (S : Finset ℕ) :
    S.binarySupport = ∑ k ∈ S, (2 : ℕ) ^ k := rfl

/-- The binary support of `∅` is `0`. -/
@[simp] theorem binarySupport_empty : (∅ : Finset ℕ).binarySupport = 0 := rfl

/-- The binary support of `{k}` is `2 ^ k`. -/
@[simp] theorem binarySupport_singleton (k : ℕ) : ({k} : Finset ℕ).binarySupport = 2 ^ k :=
  Finset.sum_singleton _ _

/-- Every nonempty finite set of natural numbers has strictly positive binary support. -/
theorem binarySupport_pos {S : Finset ℕ} (hS : S.Nonempty) : 0 < S.binarySupport := by
  obtain ⟨k, hk⟩ := hS
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))
    (Finset.single_le_sum (f := fun j ↦ (2 : ℕ) ^ j) (fun _ _ ↦ Nat.zero_le _) hk)

/-- Injectivity of `Finset.binarySupport` on `Finset ℕ`. -/
theorem binarySupport_injective : Function.Injective binarySupport := by
  intro S₁ S₂ h
  change ∑ k ∈ S₁, (2 : ℕ) ^ k = ∑ k ∈ S₂, (2 : ℕ) ^ k at h
  by_contra hne
  have hD : (symmDiff S₁ S₂).Nonempty := Finset.symmDiff_nonempty.mpr hne
  let M : ℕ := (symmDiff S₁ S₂).max' hD
  have hM : M ∈ symmDiff S₁ S₂ := Finset.max'_mem _ hD
  have hmax : ∀ k ∈ symmDiff S₁ S₂, k ≤ M := Finset.le_max' (symmDiff S₁ S₂)
  rcases Finset.mem_symmDiff.mp hM with h1 | h2
  · exact absurd h (ne_of_gt (sum_pow_two_lt_of_max_mem hmax (Finset.mem_sdiff.mpr h1)))
  · have hmax' : ∀ k ∈ symmDiff S₂ S₁, k ≤ M := fun k hk ↦ hmax k (symmDiff_comm S₁ S₂ ▸ hk)
    exact absurd h.symm (ne_of_gt (sum_pow_two_lt_of_max_mem hmax' (Finset.mem_sdiff.mpr h2)))

/-- Surjectivity of `Finset.binarySupport` onto `ℕ`. -/
theorem exists_finset_binarySupport (n : ℕ) : ∃ S : Finset ℕ, S.binarySupport = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨∅, binarySupport_empty⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨S₀, hS₀⟩ := ih (n / 2) (Nat.div_lt_self hn_pos (by omega))
      let S₁ : Finset ℕ := S₀.image (· + 1)
      have hS₁ : S₁.binarySupport = 2 * (n / 2) := by
        rw [binarySupport_def, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        calc ∑ k ∈ S₀, (2 : ℕ) ^ (k + 1)
            = ∑ k ∈ S₀, 2 * (2 : ℕ) ^ k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ, mul_comm]
          _ = 2 * S₀.binarySupport := (Finset.mul_sum S₀ _ 2).symm
          _ = 2 * (n / 2) := by rw [hS₀]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · exact ⟨S₁, by omega⟩
      · have h0 : 0 ∉ S₁ := by simp [S₁]
        refine ⟨insert 0 S₁, ?_⟩
        rw [binarySupport_def, Finset.sum_insert h0, pow_zero, ← binarySupport_def, hS₁]
        omega

/-- Additivity of `Finset.binarySupport` over disjoint unions. -/
theorem binarySupport_union_of_disjoint {S₁ S₂ : Finset ℕ} (h : Disjoint S₁ S₂) :
    (S₁ ∪ S₂).binarySupport = S₁.binarySupport + S₂.binarySupport :=
  Finset.sum_union h

/-- Divisibility by `2 ^ M` of `S.binarySupport` holds if and only if every element of `S` is at
least `M`. -/
theorem pow_two_dvd_binarySupport_iff {M : ℕ} {S : Finset ℕ} :
    2 ^ M ∣ S.binarySupport ↔ ∀ k ∈ S, M ≤ k := by
  constructor
  · intro hdvd k₀ hk₀S
    by_contra! hk₀
    let Slo := S.filter (· < M)
    let Shi := S.filter (fun k ↦ ¬ k < M)
    have hdisj : Disjoint Slo Shi := Finset.disjoint_filter_filter_not S S (· < M)
    have hunion : Slo ∪ Shi = S := Finset.filter_union_filter_not_eq (· < M) S
    have hsum_split :
        ∑ k ∈ Slo, (2 : ℕ) ^ k + ∑ k ∈ Shi, (2 : ℕ) ^ k = S.binarySupport := by
      rw [← Finset.sum_union hdisj, hunion, binarySupport_def]
    have hk₀_mem : k₀ ∈ Slo := Finset.mem_filter.mpr ⟨hk₀S, hk₀⟩
    have hSlo_pos : 0 < ∑ k ∈ Slo, (2 : ℕ) ^ k :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (pow_ne_zero k₀ (by omega)))
        (Finset.single_le_sum (f := fun k ↦ (2 : ℕ) ^ k) (fun _ _ ↦ Nat.zero_le _) hk₀_mem)
    have hSlo_lt : ∑ k ∈ Slo, (2 : ℕ) ^ k < 2 ^ M := by
      have hsub : Slo ⊆ Finset.range M := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      exact lt_of_le_of_lt
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
        (sum_pow_two_range_lt' M)
    have hdvd_Shi : 2 ^ M ∣ ∑ k ∈ Shi, (2 : ℕ) ^ k := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hkM : M ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
      exact Nat.pow_dvd_pow 2 hkM
    have hdvd_Slo : 2 ^ M ∣ ∑ k ∈ Slo, (2 : ℕ) ^ k :=
      (Nat.dvd_add_left hdvd_Shi).mp (hsum_split ▸ hdvd)
    have hle : 2 ^ M ≤ ∑ k ∈ Slo, (2 : ℕ) ^ k := Nat.le_of_dvd hSlo_pos hdvd_Slo
    omega
  · intro hk
    exact Finset.dvd_sum fun k hkS ↦ Nat.pow_dvd_pow 2 (hk k hkS)

/-- For nonempty `S : Finset ℕ`, `2 ^ (S.max' hS) ≤ S.binarySupport`. -/
theorem pow_two_le_binarySupport {S : Finset ℕ} (hS : S.Nonempty) :
    2 ^ S.max' hS ≤ S.binarySupport :=
  Finset.single_le_sum (f := fun k ↦ (2 : ℕ) ^ k) (fun _ _ ↦ Nat.zero_le _) (Finset.max'_mem S hS)

/-- For nonempty `S : Finset ℕ`, `S.binarySupport < 2 ^ (S.max' hS + 1)`. -/
theorem binarySupport_lt_pow_two_succ {S : Finset ℕ} (hS : S.Nonempty) :
    S.binarySupport < 2 ^ (S.max' hS + 1) := by
  have hsub : S ⊆ Finset.range (S.max' hS + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
  exact lt_of_le_of_lt
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    (sum_pow_two_range_lt' (S.max' hS + 1))

/-- Strict block ordering `S₁.max' hS₁ < S₂.min' hS₂` in `Finset ℕ` is equivalent to $2$-adic
separation `S₁.binarySupport < 2 ^ M` and `2 ^ M ∣ S₂.binarySupport` for some `M : ℕ`. -/
theorem max'_lt_min'_iff_binarySupport {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    S₁.max' hS₁ < S₂.min' hS₂ ↔
      ∃ M : ℕ, S₁.binarySupport < 2 ^ M ∧ 2 ^ M ∣ S₂.binarySupport := by
  constructor
  · intro hlt
    refine ⟨S₁.max' hS₁ + 1, binarySupport_lt_pow_two_succ hS₁, ?_⟩
    rw [pow_two_dvd_binarySupport_iff]
    intro k hk
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hlt (Finset.min'_le S₂ k hk))
  · rintro ⟨M, hlt1, hdvd2⟩
    have h1 : 2 ^ S₁.max' hS₁ < 2 ^ M :=
      lt_of_le_of_lt (pow_two_le_binarySupport hS₁) hlt1
    have hmax : S₁.max' hS₁ < M := (Nat.pow_lt_pow_iff_right (by omega)).mp h1
    have hmin : M ≤ S₂.min' hS₂ :=
      Finset.le_min' S₂ hS₂ M (pow_two_dvd_binarySupport_iff.mp hdvd2)
    exact lt_of_lt_of_le hmax hmin

end Finset

section UltrafilterBridge

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

private structure IdemStepState (U : Ultrafilter ℕ+) where
  set : Set ℕ+
  bound : ℕ
  memU : set ∈ U

private def twoPowPNat (k : ℕ) : ℕ+ :=
  ⟨2 ^ k, Nat.pos_of_ne_zero (pow_ne_zero k (by omega))⟩

private lemma pnat_smul_univ_mem_of_idempotent (U : Ultrafilter ℕ+) (hU : U + U = U) (m : ℕ+) :
    (m • (Set.univ : Set ℕ+)) ∈ U := by
  by_contra hnot
  have hcompl : (m • (Set.univ : Set ℕ+))ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  obtain ⟨a, ha⟩ := Hindman.exists_FS_of_large U hU _ hcompl
  let x : Fin (m : ℕ) → ℕ+ := fun i ↦ a.get i.val
  have hx_ip : ({s : ℕ+ | Hindman.FSFin x s}).IsIPrSet (m : ℕ) := ⟨x, fun _ hs ↦ hs⟩
  obtain ⟨s, hs_smul, hs_fs⟩ := Set.isIPrStar_pnat_smul_univ m hx_ip
  exact ha s (hs_fs.toFS a) hs_smul

private lemma corec_drop_eq {α β : Type*} (f : β → α) (g : β → β) (b : β) (n : ℕ) :
    (Stream'.corec f g b).drop n = Stream'.corec f g (g^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop, ih, Stream'.corec_eq, Stream'.tail_cons,
      Function.iterate_succ_apply']

private lemma exists_idempotent_block_stream (U : Ultrafilter ℕ+) (hU : U + U = U)
    (decode : ℕ+ → Finset ℕ) (hdecode_ne : ∀ m : ℕ+, (decode m).Nonempty)
    (hdecode_dvd : ∀ {M : ℕ} {m : ℕ+}, 2 ^ M ∣ (m : ℕ) → ∀ k ∈ decode m, M ≤ k)
    (A₀ : Set ℕ+) (hA₀ : A₀ ∈ U) :
    ∃ mStream : Stream' ℕ+,
      (∀ s : ℕ+, Hindman.FS mStream s → s ∈ A₀) ∧
      (∀ n : ℕ, ∀ k₁ ∈ decode (mStream.get n),
        ∀ k₂ ∈ decode (mStream.get (n + 1)), k₁ < k₂) := by
  have good_ne : ∀ p : IdemStepState U,
      (p.set ∩ {m : ℕ+ | ∀ᶠ m' in U, m + m' ∈ p.set} ∩
        (twoPowPNat p.bound • (Set.univ : Set ℕ+))).Nonempty := by
    intro p
    have hshift : {m : ℕ+ | ∀ᶠ m' in U, m + m' ∈ p.set} ∈ U := by
      change p.set ∈ (U + U : Ultrafilter ℕ+)
      rw [hU]
      exact p.memU
    exact Ultrafilter.nonempty_of_mem
      (Filter.inter_mem (Filter.inter_mem p.memU hshift)
        (pnat_smul_univ_mem_of_idempotent U hU (twoPowPNat p.bound)))
  let nextElem : IdemStepState U → ℕ+ := fun p ↦ (good_ne p).some
  have hnext_mem : ∀ p, nextElem p ∈ p.set :=
    fun p ↦ ((good_ne p).some_mem).1.1
  have hnext_shift : ∀ p, ∀ᶠ m' in U, nextElem p + m' ∈ p.set :=
    fun p ↦ ((good_ne p).some_mem).1.2
  have hnext_bound : ∀ p, ∀ k ∈ decode (nextElem p), p.bound ≤ k := by
    intro p k hk
    obtain ⟨u, _, hu⟩ := ((good_ne p).some_mem).2
    have hu' : twoPowPNat p.bound * u = nextElem p := hu
    have hval : (nextElem p : ℕ) = 2 ^ p.bound * (u : ℕ) := by
      rw [← hu', PNat.mul_coe]
      rfl
    exact hdecode_dvd ⟨(u : ℕ), hval⟩ k hk
  let nextState : IdemStepState U → IdemStepState U := fun p ↦
    ⟨p.set ∩ {m' : ℕ+ | nextElem p + m' ∈ p.set},
      (decode (nextElem p)).max' (hdecode_ne (nextElem p)) + 1,
      Filter.inter_mem p.memU (hnext_shift p)⟩
  let p₀ : IdemStepState U := ⟨A₀, 0, hA₀⟩
  let mStream : Stream' ℕ+ := Stream'.corec nextElem nextState p₀
  refine ⟨mStream, ?_, ?_⟩
  · suffices ∀ (a : Stream' ℕ+) (s : ℕ+), Hindman.FS a s →
        ∀ p : IdemStepState U, a = Stream'.corec nextElem nextState p → s ∈ p.set from
      fun s hs ↦ this mStream s hs p₀ rfl
    intro a s hs
    induction hs with
    | head b =>
      rintro p rfl
      rw [Stream'.corec_eq, Stream'.head_cons]
      exact hnext_mem p
    | of_tail b s' _ ih =>
      rintro p rfl
      refine Set.inter_subset_left (ih (nextState p) ?_)
      rw [Stream'.corec_eq, Stream'.tail_cons]
    | cons b s' _ ih =>
      rintro p rfl
      have hmem := Set.inter_subset_right (ih (nextState p) ?_)
      · rw [Stream'.corec_eq, Stream'.head_cons]
        exact hmem
      · rw [Stream'.corec_eq, Stream'.tail_cons]
  · intro n k₁ hk₁ k₂ hk₂
    let pn : IdemStepState U := nextState^[n] p₀
    have hm_n : mStream.get n = nextElem pn := by
      rw [← Stream'.head_drop]
      change ((Stream'.corec nextElem nextState p₀).drop n).head = nextElem pn
      rw [corec_drop_eq, Stream'.corec_eq, Stream'.head_cons]
    have hm_succ : mStream.get (n + 1) = nextElem (nextState pn) := by
      rw [← Stream'.head_drop]
      change ((Stream'.corec nextElem nextState p₀).drop (n + 1)).head = nextElem (nextState pn)
      rw [corec_drop_eq, Function.iterate_succ_apply', Stream'.corec_eq, Stream'.head_cons]
    rw [hm_n] at hk₁
    rw [hm_succ] at hk₂
    have hlt1 : k₁ < (nextState pn).bound :=
      Nat.lt_succ_of_le (Finset.le_max' (decode (nextElem pn)) k₁ hk₁)
    have hle2 : (nextState pn).bound ≤ k₂ := hnext_bound (nextState pn) k₂ hk₂
    exact lt_of_lt_of_le hlt1 hle2

end UltrafilterBridge

namespace Finset

/-- **Partition regularity of ordered finite unions on `ℕ`**: if `H : ℕ → Finset ℕ` is a strictly
ordered sequence of nonempty finsets and `𝒞` is a finite cover of `orderedFiniteUnions H`, then
some `C ∈ 𝒞` contains `orderedFiniteUnions H'` for a strictly ordered sequence `H' : ℕ → Finset ℕ`
of nonempty finsets. -/
theorem exists_orderedFiniteUnions_mono_of_finite (H : ℕ → Finset ℕ)
    (hH : ∀ n, (H n).Nonempty) (hord : ∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y)
    (𝒞 : Set (Set (Finset ℕ))) (hfin : 𝒞.Finite)
    (hcov : orderedFiniteUnions H ⊆ ⋃₀ 𝒞) :
    ∃ C ∈ 𝒞, ∃ H' : ℕ → Finset ℕ,
      (∀ n, (H' n).Nonempty) ∧
      (∀ n, ∀ x ∈ H' n, ∀ y ∈ H' (n + 1), x < y) ∧
      orderedFiniteUnions H' ⊆ C := by
  classical
  have hdec : ∀ m : ℕ+, ∃ K : Finset ℕ, K.Nonempty ∧ K.binarySupport = (m : ℕ) := by
    intro m
    obtain ⟨K, hKsum⟩ := exists_finset_binarySupport (m : ℕ)
    have hKne : K.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [binarySupport_empty] at hKsum
      exact m.property.ne hKsum
    exact ⟨K, hKne, hKsum⟩
  choose decode hdecode_ne hdecode_sum using hdec
  have hdecode_dvd : ∀ {M : ℕ} {m : ℕ+}, 2 ^ M ∣ (m : ℕ) → ∀ k ∈ decode m, M ≤ k := by
    intro M m hdvd
    rw [← hdecode_sum m] at hdvd
    exact pow_two_dvd_binarySupport_iff.mp hdvd
  let Φ : ℕ+ → Finset ℕ := fun m ↦ (decode m).biUnion H
  have hΦ_mem : ∀ m : ℕ+, Φ m ∈ orderedFiniteUnions H := fun m ↦
    (orderedFiniteUnions_eq_biUnion H).symm ▸ ⟨decode m, hdecode_ne m, rfl⟩
  obtain ⟨U, hU, _⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (Stream'.const (1 : ℕ+))
  let 𝒮 : Set (Set ℕ+) := (fun C : Set (Finset ℕ) ↦ Φ ⁻¹' C) '' 𝒞
  have h𝒮_cov : ⋃₀ 𝒮 ∈ U := by
    have huniv : ⋃₀ 𝒮 = Set.univ := by
      ext m
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      obtain ⟨C, hC𝒞, hmC⟩ := Set.mem_sUnion.mp (hcov (hΦ_mem m))
      exact ⟨Φ ⁻¹' C, ⟨C, hC𝒞, rfl⟩, hmC⟩
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨S, ⟨C, hC𝒞, rfl⟩, hSU⟩ := (Ultrafilter.finite_sUnion_mem_iff (hfin.image _)).mp h𝒮_cov
  obtain ⟨mStream, hm_fs, hm_ord⟩ :=
    exists_idempotent_block_stream U hU decode hdecode_ne hdecode_dvd (Φ ⁻¹' C) hSU
  let H' : ℕ → Finset ℕ := fun n ↦ (decode (mStream.get n)).biUnion H
  have hH'_ne : ∀ n, (H' n).Nonempty := fun n ↦ by
    obtain ⟨k, hk⟩ := hdecode_ne (mStream.get n)
    obtain ⟨x, hx⟩ := hH k
    exact ⟨x, Finset.mem_biUnion.mpr ⟨k, hk, hx⟩⟩
  have hH'_ord : ∀ n, ∀ x ∈ H' n, ∀ y ∈ H' (n + 1), x < y := by
    intro n x hx y hy
    obtain ⟨k₁, hk₁, hx₁⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k₂, hk₂, hy₂⟩ := Finset.mem_biUnion.mp hy
    exact forall_lt_of_forall_succ_lt hH hord (hm_ord n k₁ hk₁ k₂ hk₂) x hx₁ y hy₂
  refine ⟨C, hC𝒞, H', hH'_ne, hH'_ord, ?_⟩
  rw [orderedFiniteUnions_eq_biUnion]
  rintro L ⟨K, hKne, rfl⟩
  let sNat : ℕ := ∑ n ∈ K, (mStream.get n : ℕ)
  have hsNat_pos : 0 < sNat := by
    obtain ⟨n₀, hn₀⟩ := hKne
    exact lt_of_lt_of_le (mStream.get n₀).property
      (Finset.single_le_sum (f := fun n ↦ (mStream.get n : ℕ)) (fun _ _ ↦ Nat.zero_le _) hn₀)
  let s : ℕ+ := ⟨sNat, hsNat_pos⟩
  have hs_fs : Hindman.FS mStream s :=
    Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨K, hKne, rfl⟩
  have hs_mem : Φ s ∈ C := hm_fs s hs_fs
  have hdisj : (K : Set ℕ).PairwiseDisjoint (fun n ↦ decode (mStream.get n)) :=
    pairwiseDisjoint_of_forall_succ_lt (fun n ↦ hdecode_ne (mStream.get n)) hm_ord (K : Set ℕ)
  have hdecode_s : decode s = K.biUnion (fun n ↦ decode (mStream.get n)) := by
    apply binarySupport_injective
    rw [binarySupport_def (decode s), binarySupport_def, Finset.sum_biUnion hdisj]
    have hterm : ∀ n ∈ K, ∑ k ∈ decode (mStream.get n), (2 : ℕ) ^ k = (mStream.get n : ℕ) :=
      fun n _ ↦ hdecode_sum (mStream.get n)
    rw [Finset.sum_congr rfl hterm]
    exact hdecode_sum s
  have hL_eq : K.biUnion H' = Φ s := by
    dsimp only [Φ, H']
    rw [hdecode_s, Finset.biUnion_biUnion]
  rw [hL_eq]
  exact hs_mem

/-- **Strong partition regularity of ordered finite unions on an arbitrary linear order**: if `α`
is a linear order, `H : ℕ → Finset α` is a strictly ordered sequence of nonempty finsets, and `𝒞`
is a finite cover of `orderedFiniteUnions H`, then some `C ∈ 𝒞` contains `orderedFiniteUnions H'`
for a strictly ordered sequence `H' : ℕ → Finset α` of nonempty finsets. -/
theorem exists_orderedFiniteUnions_mono_of_finite_of_linearOrder {α : Type*} [LinearOrder α]
    (H : ℕ → Finset α) (hH : ∀ n, (H n).Nonempty)
    (hord : ∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y)
    (𝒞 : Set (Set (Finset α))) (hfin : 𝒞.Finite)
    (hcov : orderedFiniteUnions H ⊆ ⋃₀ 𝒞) :
    ∃ C ∈ 𝒞, ∃ H' : ℕ → Finset α,
      (∀ n, (H' n).Nonempty) ∧
      (∀ n, ∀ x ∈ H' n, ∀ y ∈ H' (n + 1), x < y) ∧
      orderedFiniteUnions H' ⊆ C := by
  classical
  let Ψ : Finset ℕ → Finset α := fun K ↦ K.biUnion H
  let Gstd : ℕ → Finset ℕ := fun n ↦ {n}
  have hGstd_ne : ∀ n, (Gstd n).Nonempty := fun n ↦ Finset.singleton_nonempty n
  have hGstd_ord : ∀ n, ∀ a ∈ Gstd n, ∀ b ∈ Gstd (n + 1), a < b := by
    intro n a ha b hb
    simp only [Gstd, Finset.mem_singleton] at ha hb
    subst ha hb
    omega
  let 𝒞₀ : Set (Set (Finset ℕ)) := (fun C : Set (Finset α) ↦ Ψ ⁻¹' C) '' 𝒞
  have h𝒞₀_cov : orderedFiniteUnions Gstd ⊆ ⋃₀ 𝒞₀ := by
    intro K hK
    have hKne : K.Nonempty := nonempty_of_mem_orderedFiniteUnions hGstd_ne hK
    have hΨK : Ψ K ∈ orderedFiniteUnions H :=
      (orderedFiniteUnions_eq_biUnion H).symm ▸ ⟨K, hKne, rfl⟩
    obtain ⟨C, hC𝒞, hmemC⟩ := Set.mem_sUnion.mp (hcov hΨK)
    exact Set.mem_sUnion.mpr ⟨Ψ ⁻¹' C, ⟨C, hC𝒞, rfl⟩, hmemC⟩
  obtain ⟨_, ⟨C, hC𝒞, rfl⟩, G, hG_ne, hG_ord, hG_sub⟩ :=
    exists_orderedFiniteUnions_mono_of_finite Gstd hGstd_ne hGstd_ord 𝒞₀ (hfin.image _) h𝒞₀_cov
  let H' : ℕ → Finset α := fun m ↦ (G m).biUnion H
  have hH'_ne : ∀ m, (H' m).Nonempty := fun m ↦ by
    obtain ⟨n, hn⟩ := hG_ne m
    obtain ⟨x, hx⟩ := hH n
    exact ⟨x, Finset.mem_biUnion.mpr ⟨n, hn, hx⟩⟩
  have hH'_ord : ∀ m, ∀ x ∈ H' m, ∀ y ∈ H' (m + 1), x < y := fun m ↦
    forall_lt_biUnion_of_max'_lt_min' (fun i j hij ↦ forall_lt_of_forall_succ_lt hH hord hij)
      (hG_ne m) (hG_ne (m + 1)) ((max'_lt_min'_iff (hG_ne m) (hG_ne (m + 1))).mpr (hG_ord m))
  refine ⟨C, hC𝒞, H', hH'_ne, hH'_ord, ?_⟩
  rw [orderedFiniteUnions_biUnion_eq]
  rintro _ ⟨K, hKG, rfl⟩
  exact hG_sub hKG

/-- **Partition regularity of ordered finite unions on `ℕ+`**: if `H : ℕ → Finset ℕ+` is a
strictly ordered sequence of nonempty finsets and `𝒞` is a finite cover of
`orderedFiniteUnions H`, then some `C ∈ 𝒞` contains `orderedFiniteUnions H'` for a strictly
ordered sequence `H' : ℕ → Finset ℕ+` of nonempty finsets. -/
theorem exists_orderedFiniteUnions_mono_of_finite_pnat (H : ℕ → Finset ℕ+)
    (hH : ∀ n, (H n).Nonempty) (hord : ∀ n, ∀ x ∈ H n, ∀ y ∈ H (n + 1), x < y)
    (𝒞 : Set (Set (Finset ℕ+))) (hfin : 𝒞.Finite)
    (hcov : orderedFiniteUnions H ⊆ ⋃₀ 𝒞) :
    ∃ C ∈ 𝒞, ∃ H' : ℕ → Finset ℕ+,
      (∀ n, (H' n).Nonempty) ∧
      (∀ n, ∀ x ∈ H' n, ∀ y ∈ H' (n + 1), x < y) ∧
      orderedFiniteUnions H' ⊆ C :=
  exists_orderedFiniteUnions_mono_of_finite_of_linearOrder H hH hord 𝒞 hfin hcov

end Finset

namespace Set

/-- **Ramsey property of finset $\mathrm{IP}$-sets**: on any linear order `α`, the family
`{B : Set (Finset α) | B.IsFinsetIPSet}` has the Ramsey property. -/
theorem hasRamseyProperty_setOf_isFinsetIPSet {α : Type*} [LinearOrder α] :
    SetFamily.HasRamseyProperty {B : Set (Finset α) | B.IsFinsetIPSet} := by
  rintro A B ⟨H, hH, hord, hsub⟩
  have hcov : Finset.orderedFiniteUnions H ⊆ ⋃₀ ({A, B} : Set (Set (Finset α))) := by
    intro L hL
    simpa only [Set.sUnion_insert, Set.sUnion_singleton] using hsub hL
  have hfin : ({A, B} : Set (Set (Finset α))).Finite := (Set.finite_singleton B).insert A
  obtain ⟨C, hC, H', hH'_ne, hH'_ord, hH'_sub⟩ :=
    Finset.exists_orderedFiniteUnions_mono_of_finite_of_linearOrder H hH hord {A, B} hfin hcov
  rcases Set.mem_insert_iff.mp hC with rfl | hCB
  · exact Or.inl ⟨H', hH'_ne, hH'_ord, hH'_sub⟩
  · rw [Set.mem_singleton_iff] at hCB
    subst hCB
    exact Or.inr ⟨H', hH'_ne, hH'_ord, hH'_sub⟩

/-- Binary intersection closure of finset $\mathrm{IP}^*$-sets on any linear order. -/
theorem IsFinsetIPStar.inter {α : Type*} [LinearOrder α] {A B : Set (Finset α)}
    (hA : A.IsFinsetIPStar) (hB : B.IsFinsetIPStar) : (A ∩ B).IsFinsetIPStar :=
  (SetFamily.isFilter_dual_iff_hasRamseyProperty isUpward_setOf_isFinsetIPSet).mpr
    hasRamseyProperty_setOf_isFinsetIPSet hA hB

/-- Binary intersection closure of finset $\mathrm{IP}^*$-sets on `ℕ`. -/
theorem IsFinsetIPStar.inter_nat {A B : Set (Finset ℕ)}
    (hA : A.IsFinsetIPStar) (hB : B.IsFinsetIPStar) : (A ∩ B).IsFinsetIPStar :=
  hA.inter hB

/-- Finite indexed intersection closure of finset $\mathrm{IP}^*$-sets anchored at `A₀`. -/
theorem IsFinsetIPStar.biInter_finset {α ι : Type*} [LinearOrder α] {I : Finset ι}
    {F : ι → Set (Finset α)} {A₀ : Set (Finset α)}
    (hA₀ : A₀.IsFinsetIPStar) (hF : ∀ i ∈ I, (F i).IsFinsetIPStar) :
    (A₀ ∩ ⋂ i ∈ I, F i).IsFinsetIPStar := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using hA₀
  | @insert a s ha ih =>
    have hrec : (A₀ ∩ ⋂ i ∈ s, F i).IsFinsetIPStar :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa : (F a).IsFinsetIPStar := hF a (Finset.mem_insert_self a s)
    have heq : A₀ ∩ ⋂ i ∈ insert a s, F i = F a ∩ (A₀ ∩ ⋂ i ∈ s, F i) := by
      rw [Finset.set_biInter_insert]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [heq]
    exact hfa.inter hrec

/-- Finite indexed intersection closure of finset $\mathrm{IP}^*$-sets. -/
theorem isFinsetIPStar_biInter_finset {α ι : Type*} [LinearOrder α] {I : Finset ι}
    {F : ι → Set (Finset α)} (hF : ∀ i ∈ I, (F i).IsFinsetIPStar) :
    (⋂ i ∈ I, F i).IsFinsetIPStar := by
  simpa using (isFinsetIPStar_univ (α := α)).biInter_finset hF

/-- The canonical proper filter on `Finset α` (for a nonempty linear order `α` without maximum
element) whose members are the finset $\mathrm{IP}^*$-sets. -/
def finsetIPStarFilter (α : Type*) [LinearOrder α] [Nonempty α] [NoMaxOrder α] :
    Filter (Finset α) :=
  SetFamily.dualFilter {B : Set (Finset α) | B.IsFinsetIPSet}
    isUpward_setOf_isFinsetIPSet isProper_setOf_isFinsetIPSet
    hasRamseyProperty_setOf_isFinsetIPSet

/-- Membership characterization for `Set.finsetIPStarFilter`. -/
@[simp, grind =] theorem mem_finsetIPStarFilter_iff {α : Type*} [LinearOrder α]
    [Nonempty α] [NoMaxOrder α] {A : Set (Finset α)} :
    A ∈ finsetIPStarFilter α ↔ A.IsFinsetIPStar := Iff.rfl

/-- `Set.finsetIPStarFilter α` is a proper (`NeBot`) filter on `Finset α` for every nonempty
linear order `α` without maximum element. -/
theorem finsetIPStarFilter_neBot (α : Type*) [LinearOrder α] [Nonempty α] [NoMaxOrder α] :
    (finsetIPStarFilter α).NeBot :=
  SetFamily.neBot_dualFilter isUpward_setOf_isFinsetIPSet isProper_setOf_isFinsetIPSet
    hasRamseyProperty_setOf_isFinsetIPSet

end Set
