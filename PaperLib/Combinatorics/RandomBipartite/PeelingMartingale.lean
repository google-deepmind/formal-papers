module

public import PaperLib.Combinatorics.RandomBipartite.TwoCoreStructure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact Permutation Peeling Coupling for Random $k$-Uniform Multigraphs

This module develops the finite-permutation peeling coupling for uniform `k`-uniform multigraphs
`g : Fin m → Fin k → Fin n` (`k ≥ 3`, `N = k * m` half-edges), using purely finite averages over
`Equiv.Perm (Fin (k * m))` and `Fin (k * m) → Fin n` under standard Lean axioms.

## Main Definitions and Results

* `SimpleGraph.aliveDeg`, `SimpleGraph.lightHalfEdges`, `SimpleGraph.suffixSet`,
  `SimpleGraph.scanPos`, `SimpleGraph.scanTake`: suffix scanning primitives on permutations.
* `SimpleGraph.peelAlive`, `SimpleGraph.peelPtr`, `SimpleGraph.peelBlock`,
  `SimpleGraph.peelStopTime`: deterministic peeling run on `(x, π)`.
* `SimpleGraph.heavyDeg_iff_suffixDeg`, `SimpleGraph.heavyDeg_eq_suffixDeg`,
  `SimpleGraph.suffixHeavyHalfEdges_peelPtr_le`, `SimpleGraph.suffixHeavyHalfEdges_peelPtr_stop`:
  exact equality of heavy-vertex degrees between the alive half-edge set and the permutation suffix.
* `SimpleGraph.peel_core_prob_eq_tuple_core_prob`: exact law equivalence between the peeled
  2-core sizes and the multigraph 2-core sizes `(tupleTwoCoreLeft g).card`,
  `(tupleTwoCoreRight g).card` from `TwoCoreStructure`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open scoped BigOperators
open PaperLib.Combinatorics.RandomBipartite

/-! ### Part 1: Deterministic Peeling Map and Heavy-Vertex Identity -/

/-- Degree of right vertex `v` among the half-edges in `A` under endpoint assignment `x`. -/
def aliveDeg {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) (v : Fin n) : ℕ :=
  (A.filter fun i ↦ x i = v).card

theorem aliveDeg_def {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) (v : Fin n) :
    aliveDeg x A v = (A.filter fun i ↦ x i = v).card := by rfl

/-- Half-edges in `A` whose right endpoint has degree exactly `1` in `A`. -/
def lightHalfEdges {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) : Finset (Fin N) :=
  A.filter fun i ↦ aliveDeg x A (x i) = 1

theorem lightHalfEdges_def {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) :
    lightHalfEdges x A = A.filter fun i ↦ aliveDeg x A (x i) = 1 := by rfl

/-- Suffix of half-edges appearing at positions `≥ t` in the permutation `π`. -/
def suffixSet {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ t ≤ (π.symm i).val

theorem suffixSet_def {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) :
    suffixSet π t = Finset.univ.filter fun i ↦ t ≤ (π.symm i).val := by rfl

@[simp]
theorem mem_suffixSet {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) (i : Fin N) :
    i ∈ suffixSet π t ↔ t ≤ (π.symm i).val := by simp [suffixSet_def]

@[simp]
theorem suffixSet_zero {N : ℕ} (π : Equiv.Perm (Fin N)) : suffixSet π 0 = Finset.univ := by
  ext i; simp

theorem suffixSet_anti {N : ℕ} (π : Equiv.Perm (Fin N)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    suffixSet π t₂ ⊆ suffixSet π t₁ := fun i hi ↦ by rw [mem_suffixSet] at hi ⊢; omega

/-- Pointer position right after the `r`-th element of `S` in `π`-order (or `0` if invalid). -/
def scanPos {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (r : ℕ) : ℕ :=
  if h : 1 ≤ r ∧ r ≤ S.card then
    let P := S.image π.symm
    have hP : P.card = S.card := Finset.card_image_of_injective S π.symm.injective
    ((P.orderEmbOfFin rfl) ⟨r - 1, by omega⟩).val + 1
  else 0

/-- The first `r` elements of `S` in `π`-order. -/
def scanTake {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (r : ℕ) : Finset (Fin N) :=
  S.filter fun i ↦ (π.symm i).val < scanPos π S r

theorem scanTake_def {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (r : ℕ) :
    scanTake π S r = S.filter fun i ↦ (π.symm i).val < scanPos π S r := by rfl

theorem scanTake_subset {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (r : ℕ) :
    scanTake π S r ⊆ S := Finset.filter_subset _ _

theorem scanPos_le {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (r : ℕ) :
    scanPos π S r ≤ N := by
  unfold scanPos
  split_ifs with h
  · exact ((S.image π.symm).orderEmbOfFin rfl ⟨r - 1, by
      rw [Finset.card_image_of_injective S π.symm.injective]; omega⟩).isLt
  · exact Nat.zero_le N

theorem scanPos_spec {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrS : r ≤ S.card) :
    (scanTake π S r).card = r ∧ ∃ h ∈ S, (π.symm h).val + 1 = scanPos π S r := by
  set P := S.image π.symm
  have hPcard : P.card = S.card := Finset.card_image_of_injective S π.symm.injective
  let e : Fin P.card ↪o Fin N := P.orderEmbOfFin rfl
  let idx : Fin P.card := ⟨r - 1, by omega⟩
  have hpos : scanPos π S r = (e idx).val + 1 := by
    unfold scanPos
    split_ifs with h
    · rfl
    · exact absurd ⟨hr1, hrS⟩ h
  obtain ⟨h, hhS, hheq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem P rfl idx)
  refine ⟨?_, ⟨h, hhS, by rw [hpos, hheq]⟩⟩
  have himg : (scanTake π S r).image π.symm =
      (Finset.univ.filter fun q : Fin P.card ↦ q.val < r).image e := by
    ext p
    simp only [Finset.mem_image, scanTake_def, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hiS, hilt⟩, rfl⟩
      obtain ⟨q, hq⟩ : π.symm i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem π.symm hiS
      have hqle : q ≤ idx := e.le_iff_le.mp (by rw [hq]; exact Fin.le_def.mpr (by omega))
      exact ⟨q, by have : q.val ≤ r - 1 := hqle; omega, hq⟩
    · rintro ⟨q, hqlt, rfl⟩
      obtain ⟨i, hiS, hieq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem P rfl q)
      have hele : (e q).val ≤ (e idx).val := e.monotone (Fin.le_def.mpr (by dsimp [idx]; omega))
      refine ⟨i, ⟨hiS, ?_⟩, hieq⟩
      rw [hpos, hieq]
      change (e q).val < (e idx).val + 1
      omega
  rw [← Finset.card_image_of_injective _ π.symm.injective, himg,
    Finset.card_image_of_injective _ e.injective]
  have hfin : (Finset.univ.filter fun q : Fin P.card ↦ q.val < r) =
      (Finset.range r).attach.image fun x ↦
        ⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hq ↦ ⟨q.val, hq, Fin.ext rfl⟩, fun ⟨_, ha, hq⟩ ↦ hq ▸ ha⟩
  rw [hfin, Finset.card_image_of_injective _ (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab))]
  simp

theorem card_scanTake {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrS : r ≤ S.card) : (scanTake π S r).card = r :=
  (scanPos_spec π S hr1 hrS).1

theorem scanPos_eq_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N)) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrS : r ≤ S.card) :
    scanPos π S r = t ↔
      (S.filter fun i ↦ (π.symm i).val < t).card = r ∧ ∃ h ∈ S, (π.symm h).val + 1 = t := by
  refine ⟨fun h ↦ h ▸ scanPos_spec π S hr1 hrS, fun ⟨hcard, h, hhS, hht⟩ ↦ ?_⟩
  obtain ⟨hcard0, h0, hh0S, hh0t⟩ := scanPos_spec π S hr1 hrS
  rw [scanTake_def] at hcard0
  by_contra hne
  have hstrict : ∀ {a b : ℕ} {w : Fin N}, a < b → w ∈ S → (π.symm w).val + 1 = b →
      (S.filter fun i ↦ (π.symm i).val < a).card < (S.filter fun i ↦ (π.symm i).val < b).card := by
    intro a b w hab hw hwb
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun i hi ↦ by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, lt_trans hi.2 hab⟩,
       fun heq ↦ by
        have : w ∈ S.filter fun i ↦ (π.symm i).val < b := Finset.mem_filter.mpr ⟨hw, by omega⟩
        rw [← heq, Finset.mem_filter] at this; omega⟩)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hstrict hlt hhS hht; omega
  · have := hstrict hgt hh0S hh0t; omega

theorem sdiff_scanTake_subset_suffixSet {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    (r : ℕ) : S \ scanTake π S r ⊆ suffixSet π (scanPos π S r) := by
  intro i hi
  simp only [Finset.mem_sdiff, scanTake_def, Finset.mem_filter, not_and, not_lt] at hi
  exact (mem_suffixSet π _ i).mpr (hi.2 hi.1)

theorem lt_scanPos_of_subset_suffixSet {N : ℕ} (π : Equiv.Perm (Fin N)) (S : Finset (Fin N))
    {r t : ℕ} (hr1 : 1 ≤ r) (hrS : r ≤ S.card) (hsub : S ⊆ suffixSet π t) :
    t < scanPos π S r := by
  obtain ⟨_, h, hhS, hht⟩ := scanPos_spec π S hr1 hrS
  have := (mem_suffixSet π t h).mp (hsub hhS); omega

theorem scanTake_eq_iff_lt {N : ℕ} (π : Equiv.Perm (Fin N)) (S K : Finset (Fin N)) {r : ℕ}
    (hr1 : 1 ≤ r) (hKS : K ⊆ S) (hKcard : K.card = r) :
    scanTake π S r = K ↔ ∀ a ∈ K, ∀ b ∈ S \ K, (π.symm a).val < (π.symm b).val := by
  have hrS : r ≤ S.card := by rw [← hKcard]; exact Finset.card_le_card hKS
  constructor
  · rintro rfl a ha b hb
    simp only [scanTake_def, Finset.mem_filter] at ha
    have := (mem_suffixSet π _ b).mp (sdiff_scanTake_subset_suffixSet π S r hb); omega
  · intro hlt
    obtain ⟨hmax, hhmax, hmax_ge⟩ :=
      Finset.exists_max_image K (fun i ↦ (π.symm i).val) (Finset.card_pos.mp (by omega))
    set t := (π.symm hmax).val + 1
    have hfilt : S.filter (fun i ↦ (π.symm i).val < t) = K := by
      ext i; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hiS, hilt⟩ ↦ by_contra fun hiK ↦ ?_,
        fun hiK ↦ ⟨hKS hiK, Nat.lt_succ_of_le (hmax_ge i hiK)⟩⟩
      have := hlt hmax hhmax i (Finset.mem_sdiff.mpr ⟨hiS, hiK⟩); omega
    have ht : scanPos π S r = t :=
      (scanPos_eq_iff π S hr1 hrS).mpr ⟨by rw [hfilt, hKcard], ⟨hmax, hKS hhmax, rfl⟩⟩
    rw [scanTake_def, ht, hfilt]

/-- If `π₁` and `π₂` agree on all positions strictly below `scanPos π₁ S r`, then they have the
same scan position and scanned subset for `(S, r)`. -/
theorem scanPos_congr_prefix {N : ℕ} {π₁ π₂ : Equiv.Perm (Fin N)} (S : Finset (Fin N))
    {r : ℕ} (hr1 : 1 ≤ r) (hrS : r ≤ S.card)
    (hpre : ∀ a : Fin N, a.val < scanPos π₁ S r → π₁ a = π₂ a) :
    scanPos π₂ S r = scanPos π₁ S r ∧ scanTake π₂ S r = scanTake π₁ S r := by
  obtain ⟨hcard1, h0, hh0S, hh0⟩ := scanPos_spec π₁ S hr1 hrS
  set t := scanPos π₁ S r
  have hsymm : ∀ i : Fin N, (π₁.symm i).val < t → π₂.symm i = π₁.symm i := fun i hi ↦
    (Equiv.symm_apply_eq π₂).mpr (by have h1 := hpre (π₁.symm i) hi; simpa using h1)
  have hsymm_iff : ∀ i : Fin N, (π₂.symm i).val < t ↔ (π₁.symm i).val < t := fun i ↦
    ⟨fun hi ↦ by
      have h1 := hpre (π₂.symm i) hi
      rw [Equiv.apply_symm_apply] at h1
      rwa [(Equiv.symm_apply_eq π₁).mpr h1.symm],
     fun hi ↦ by rwa [hsymm i hi]⟩
  have hfilt : S.filter (fun i ↦ (π₂.symm i).val < t) = S.filter (fun i ↦ (π₁.symm i).val < t) := by
    ext i; simp only [Finset.mem_filter, hsymm_iff]
  have hpos2 : scanPos π₂ S r = t :=
    (scanPos_eq_iff π₂ S hr1 hrS).mpr
      ⟨by rw [hfilt]; simpa [scanTake_def] using hcard1,
       ⟨h0, hh0S, by rw [hsymm h0 (by omega)]; exact hh0⟩⟩
  exact ⟨hpos2, by rw [scanTake_def, scanTake_def, hpos2, hfilt]⟩

/-- Canonical anchor half-edge selected from a nonempty alive set `A`: the minimum light half-edge
if one exists, and otherwise the minimum element of `A`. -/
def peelAnchor {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) (hne : A.Nonempty) :
    Fin N :=
  if hl : (lightHalfEdges x A).Nonempty then (lightHalfEdges x A).min' hl else A.min' hne

/-- The canonical anchor `peelAnchor x A hne` belongs to `A`. -/
theorem peelAnchor_mem {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N))
    (hne : A.Nonempty) : peelAnchor x A hne ∈ A := by
  unfold peelAnchor; split_ifs with hl
  · exact Finset.filter_subset _ _ (Finset.min'_mem _ hl)
  · exact Finset.min'_mem _ hne

private theorem peelAnchor_mem_light {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N))
    (hne : A.Nonempty) (hl : (lightHalfEdges x A).Nonempty) :
    peelAnchor x A hne ∈ lightHalfEdges x A := by
  unfold peelAnchor; split_ifs; exact Finset.min'_mem _ hl

private def peelState {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) : ℕ → Finset (Fin (k * m)) × ℕ
  | 0 => (Finset.univ, 0)
  | j + 1 =>
    let st := peelState x π j
    if h : 2 ≤ k ∧ k ≤ st.1.card then
      have hne : st.1.Nonempty := Finset.card_pos.mp (by omega)
      let h₀ := peelAnchor x st.1 hne
      let K := scanTake π (st.1.erase h₀) (k - 1)
      (st.1 \ insert h₀ K, scanPos π (st.1.erase h₀) (k - 1))
    else st

/-- Remaining alive half-edges after `j` peeling steps. -/
def peelAlive {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) : Finset (Fin (k * m)) :=
  (peelState x π j).1

/-- Pointer into `π` after `j` peeling steps. -/
def peelPtr {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) : ℕ :=
  (peelState x π j).2

/-- The `k`-element block removed at peeling step `j`. -/
def peelBlock {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) : Finset (Fin (k * m)) :=
  let A := peelAlive x π j
  if h : 2 ≤ k ∧ k ≤ A.card then
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let h₀ := peelAnchor x A hne
    insert h₀ (scanTake π (A.erase h₀) (k - 1))
  else ∅

@[simp]
theorem peelAlive_zero {m n k : ℕ} (x : Fin (k * m) → Fin n) (π : Equiv.Perm (Fin (k * m))) :
    peelAlive x π 0 = Finset.univ := by rfl

@[simp]
theorem peelPtr_zero {m n k : ℕ} (x : Fin (k * m) → Fin n) (π : Equiv.Perm (Fin (k * m))) :
    peelPtr x π 0 = 0 := by rfl

private theorem peelState_succ_of_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) (hge : k ≤ (peelAlive x π j).card) :
    peelState x π (j + 1) =
      let h₀ := peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega))
      (peelAlive x π j \ insert h₀ (scanTake π ((peelAlive x π j).erase h₀) (k - 1)),
        scanPos π ((peelAlive x π j).erase h₀) (k - 1)) := by
  change (if h : 2 ≤ k ∧ k ≤ (peelAlive x π j).card then _ else peelState x π j) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hge⟩ h

/-- One-step recursion for `peelAlive` whenever at least `k` half-edges remain. -/
theorem peelAlive_succ_of_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) (hge : k ≤ (peelAlive x π j).card) :
    peelAlive x π (j + 1) =
      peelAlive x π j \ insert (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))
        (scanTake π ((peelAlive x π j).erase
          (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))) (k - 1)) :=
  congrArg Prod.fst (peelState_succ_of_le hk x π j hge)

/-- One-step recursion for `peelPtr` whenever at least `k` half-edges remain. -/
theorem peelPtr_succ_of_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) (hge : k ≤ (peelAlive x π j).card) :
    peelPtr x π (j + 1) =
      scanPos π ((peelAlive x π j).erase
        (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))) (k - 1) :=
  congrArg Prod.snd (peelState_succ_of_le hk x π j hge)

/-- Explicit formula for `peelBlock` whenever at least `k` half-edges remain. -/
theorem peelBlock_of_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) (hge : k ≤ (peelAlive x π j).card) :
    peelBlock x π j =
      insert (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))
        (scanTake π ((peelAlive x π j).erase
          (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))) (k - 1)) := by
  unfold peelBlock; dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hge⟩ h

theorem peelAlive_card {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ m) :
    (peelAlive x π j).card = k * m - k * j := by
  induction j with
  | zero => simp [peelAlive_zero]
  | succ j ih =>
    set A := peelAlive x π j
    have hcard : A.card = k * m - k * j := ih (Nat.le_of_succ_le hj)
    have hmul : k * j + k ≤ k * m := by
      calc k * j + k = k * (j + 1) := by ring
      _ ≤ k * m := Nat.mul_le_mul_left k hj
    have hge : k ≤ A.card := by omega
    rw [peelAlive_succ_of_le hk x π j hge]
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set h₀ := peelAnchor x A hne; have hh₀ : h₀ ∈ A := peelAnchor_mem x A hne
    have hKsub : scanTake π (A.erase h₀) (k - 1) ⊆ A.erase h₀ := scanTake_subset _ _ _
    have hBsub : insert h₀ (scanTake π (A.erase h₀) (k - 1)) ⊆ A := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hiK
      · exact hh₀
      · exact Finset.mem_of_mem_erase (hKsub hiK)
    have hh₀K : h₀ ∉ scanTake π (A.erase h₀) (k - 1) := fun hm ↦
      (Finset.mem_erase.mp (hKsub hm)).1 rfl
    have hKcard := card_scanTake π (A.erase h₀) (r := k - 1) (by omega)
      (by rw [Finset.card_erase_of_mem hh₀]; omega)
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_insert_of_notMem hh₀K, hKcard, hcard]
    have : k * (j + 1) = k * j + k := by ring
    omega

private theorem k_le_peelAlive_card {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j < m) : k ≤ (peelAlive x π j).card := by
  rw [peelAlive_card hk x π (Nat.le_of_lt hj)]
  have : k * j + k ≤ k * m := by
    calc k * j + k = k * (j + 1) := by ring
    _ ≤ k * m := Nat.mul_le_mul_left k hj
  omega

theorem peelAlive_succ {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j < m) :
    peelAlive x π (j + 1) = peelAlive x π j \ peelBlock x π j := by
  have hge := k_le_peelAlive_card hk x π hj
  rw [peelAlive_succ_of_le hk x π j hge, peelBlock_of_le hk x π j hge]

theorem peelBlock_subset_peelAlive {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j < m) :
    peelBlock x π j ⊆ peelAlive x π j := by
  rw [peelBlock_of_le hk x π j (k_le_peelAlive_card hk x π hj)]
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hiK
  · exact peelAnchor_mem x _ _
  · exact Finset.mem_of_mem_erase (scanTake_subset _ _ _ hiK)

theorem peelBlock_card {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j < m) : (peelBlock x π j).card = k := by
  have hge := k_le_peelAlive_card hk x π hj; rw [peelBlock_of_le hk x π j hge]
  set A := peelAlive x π j
  have hh₀ := peelAnchor_mem x A (Finset.card_pos.mp (by omega))
  have hh₀K : peelAnchor x A (Finset.card_pos.mp (by omega)) ∉ scanTake π (A.erase _) (k - 1) :=
    fun hm ↦ (Finset.mem_erase.mp (scanTake_subset _ _ _ hm)).1 rfl
  rw [Finset.card_insert_of_notMem hh₀K,
    card_scanTake π _ (r := k - 1) (by omega) (by rw [Finset.card_erase_of_mem hh₀]; omega)]
  omega

theorem peelAlive_subset_suffixSet {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ m) :
    peelAlive x π j ⊆ suffixSet π (peelPtr x π j) := by
  cases j with
  | zero => simp [peelAlive_zero, peelPtr_zero]
  | succ j =>
    have hge := k_le_peelAlive_card hk x π hj
    have hstepA : peelAlive x π (j + 1) =
        (peelAlive x π j).erase (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega))) \
        scanTake π ((peelAlive x π j).erase
          (peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega)))) (k - 1) := by
      rw [peelAlive_succ_of_le hk x π j hge]
      ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    rw [hstepA, peelPtr_succ_of_le hk x π j hge]; exact sdiff_scanTake_subset_suffixSet _ _ _

theorem peelPtr_le {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) : peelPtr x π j ≤ k * m := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    by_cases h : 2 ≤ k ∧ k ≤ (peelAlive x π j).card
    · rw [peelPtr_succ_of_le h.1 x π j h.2]; exact scanPos_le _ _ _
    · change (if h' : 2 ≤ k ∧ k ≤ (peelAlive x π j).card then _ else peelState x π j).2 ≤ k * m
      rw [dite_eq_right_of_eq_false (eq_false h)]; exact ih

theorem peelPtr_mono {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ m) :
    peelPtr x π j₁ ≤ peelPtr x π j₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step j _ ih =>
    have hge := k_le_peelAlive_card hk x π hj₂
    set h₀ := peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega))
    have hh₀ : h₀ ∈ peelAlive x π j := peelAnchor_mem x _ _
    have hsub : (peelAlive x π j).erase h₀ ⊆ suffixSet π (peelPtr x π j) :=
      (Finset.erase_subset h₀ _).trans (peelAlive_subset_suffixSet hk x π (Nat.le_of_lt hj₂))
    have hlt : peelPtr x π j < peelPtr x π (j + 1) := by
      rw [peelPtr_succ_of_le hk x π j hge]
      exact lt_scanPos_of_subset_suffixSet π _ (by omega)
        (by rw [Finset.card_erase_of_mem hh₀]; omega) hsub
    exact le_trans (ih (Nat.le_of_lt hj₂)) (le_of_lt hlt)

/-- First peeling step `j ≤ m` at which no light half-edges remain. -/
def peelStopTime {m n k : ℕ} (x : Fin (k * m) → Fin n) (π : Equiv.Perm (Fin (k * m))) : ℕ :=
  if h : ((Finset.range (m + 1)).filter fun j ↦
      lightHalfEdges x (peelAlive x π j) = ∅).Nonempty
  then ((Finset.range (m + 1)).filter fun j ↦
      lightHalfEdges x (peelAlive x π j) = ∅).min' h
  else m

theorem peelStopTime_le {m n k : ℕ} (x : Fin (k * m) → Fin n) (π : Equiv.Perm (Fin (k * m))) :
    peelStopTime x π ≤ m := by
  unfold peelStopTime; split_ifs with h
  · have := Finset.min'_mem _ h; simp only [Finset.mem_filter, Finset.mem_range] at this; omega
  · exact le_rfl

theorem lightHalfEdges_peelAlive_stop {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) :
    lightHalfEdges x (peelAlive x π (peelStopTime x π)) = ∅ := by
  have hm_empty : peelAlive x π m = ∅ := by
    rw [← Finset.card_eq_zero, peelAlive_card hk x π le_rfl]; simp
  have hne : ((Finset.range (m + 1)).filter fun j ↦
      lightHalfEdges x (peelAlive x π j) = ∅).Nonempty :=
    ⟨m, by simp [hm_empty, lightHalfEdges_def]⟩
  unfold peelStopTime; split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

theorem lightHalfEdges_nonempty_of_lt_stop {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j < peelStopTime x π) :
    (lightHalfEdges x (peelAlive x π j)).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have hjm : j < m + 1 :=
    Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hj) (peelStopTime_le x π))
  have hmem : j ∈ (Finset.range (m + 1)).filter fun i ↦
      lightHalfEdges x (peelAlive x π i) = ∅ := by simp [Finset.mem_range.mpr hjm, h]
  have hne : ((Finset.range (m + 1)).filter fun i ↦
      lightHalfEdges x (peelAlive x π i) = ∅).Nonempty := ⟨j, hmem⟩
  have hle : peelStopTime x π ≤ j := by
    unfold peelStopTime; split_ifs; exact Finset.min'_le _ j hmem
  omega

/-- Deterministic heavy-vertex identity: before stopping, any right vertex with degree `≥ 2` in
the suffix `suffixSet π (peelPtr x π j)` retains all of those half-edges in `peelAlive x π j`. -/
theorem heavyDeg_eq_suffixDeg {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ peelStopTime x π) (v : Fin n)
    (hv : 2 ≤ aliveDeg x (suffixSet π (peelPtr x π j)) v) :
    aliveDeg x (peelAlive x π j) v = aliveDeg x (suffixSet π (peelPtr x π j)) v := by
  set T := (suffixSet π (peelPtr x π j)).filter fun i ↦ x i = v
  have hTsub : ∀ l ≤ j, T ⊆ peelAlive x π l := by
    intro l; induction l with
    | zero => intro _; simp [peelAlive_zero]
    | succ l ih =>
      intro hlj
      have hsub_l := ih (Nat.le_of_lt hlj)
      have hlt_stop : l < peelStopTime x π := lt_of_lt_of_le hlj hj
      have hge := k_le_peelAlive_card hk x π (lt_of_lt_of_le hlt_stop (peelStopTime_le x π))
      have hstepT := peelPtr_succ_of_le hk x π l hge
      rw [peelAlive_succ_of_le hk x π l hge]
      intro i hiT
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
      refine ⟨hsub_l hiT, fun heq ↦ ?_, fun hiK ↦ ?_⟩
      · have hmem_l := peelAnchor_mem_light x (peelAlive x π l)
          (Finset.card_pos.mp (by omega)) (lightHalfEdges_nonempty_of_lt_stop x π hlt_stop)
        rw [lightHalfEdges_def, Finset.mem_filter, ← heq, (Finset.mem_filter.mp hiT).2] at hmem_l
        have hle : T.card ≤ aliveDeg x (peelAlive x π l) v :=
          Finset.card_le_card fun a ha ↦
            Finset.mem_filter.mpr ⟨hsub_l ha, (Finset.mem_filter.mp ha).2⟩
        have hTcard : 2 ≤ T.card := hv; omega
      · rw [scanTake_def, Finset.mem_filter, ← hstepT] at hiK
        have := (mem_suffixSet π _ i).mp (Finset.mem_filter.mp hiT).1
        have := peelPtr_mono hk x π hlj (le_trans hj (peelStopTime_le x π)); omega
  have heq_filt : (peelAlive x π j).filter (fun i ↦ x i = v) = T :=
    Finset.Subset.antisymm
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨peelAlive_subset_suffixSet hk x π (le_trans hj (peelStopTime_le x π)) hi.1, hi.2⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨hTsub j le_rfl hi, (Finset.mem_filter.mp hi).2⟩)
  rw [aliveDeg_def, aliveDeg_def, heq_filt]

theorem heavyDeg_iff_suffixDeg {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ peelStopTime x π) (v : Fin n) :
    2 ≤ aliveDeg x (peelAlive x π j) v ↔
      2 ≤ aliveDeg x (suffixSet π (peelPtr x π j)) v :=
  ⟨fun h ↦ le_trans h (Finset.card_le_card (Finset.filter_subset_filter _
      (peelAlive_subset_suffixSet hk x π (le_trans hj (peelStopTime_le x π))))),
   fun h ↦ by rwa [heavyDeg_eq_suffixDeg hk x π hj v h]⟩

/-- Number of half-edges in `suffixSet π t` incident to vertices of suffix degree `≥ 2`. -/
def suffixHeavyHalfEdges {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N)) (t : ℕ) : ℕ :=
  ∑ v : Fin n, if 2 ≤ aliveDeg x (suffixSet π t) v then aliveDeg x (suffixSet π t) v else 0

theorem suffixHeavyHalfEdges_def {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N)) (t : ℕ) :
    suffixHeavyHalfEdges x π t =
      ∑ v : Fin n, if 2 ≤ aliveDeg x (suffixSet π t) v then aliveDeg x (suffixSet π t) v else 0 :=
  by rfl

/-- Number of right vertices having degree `≥ 2` in `suffixSet π t`. -/
def suffixHeavyVerts {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N)) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ 2 ≤ aliveDeg x (suffixSet π t) v).card

theorem suffixHeavyVerts_def {N n : ℕ} (x : Fin N → Fin n) (π : Equiv.Perm (Fin N)) (t : ℕ) :
    suffixHeavyVerts x π t =
      (Finset.univ.filter fun v : Fin n ↦ 2 ≤ aliveDeg x (suffixSet π t) v).card := by rfl

/-- Number of heavy right vertices remaining at the stopping time `peelStopTime x π`. -/
def peelStopHeavyVerts {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) : ℕ :=
  suffixHeavyVerts x π (peelPtr x π (peelStopTime x π))

theorem peelStopHeavyVerts_def {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) :
    peelStopHeavyVerts x π = suffixHeavyVerts x π (peelPtr x π (peelStopTime x π)) := by rfl

private theorem sum_aliveDeg_eq_card {N n : ℕ} (x : Fin N → Fin n) (A : Finset (Fin N)) :
    ∑ v : Fin n, aliveDeg x A v = A.card := by
  simp only [aliveDeg_def]
  rw [← Finset.card_biUnion (fun u _ v _ huv ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2))]
  congr 1; ext i; simp

theorem suffixHeavyHalfEdges_peelPtr_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ peelStopTime x π) :
    suffixHeavyHalfEdges x π (peelPtr x π j) ≤ k * m - k * j := by
  rw [← peelAlive_card hk x π (le_trans hj (peelStopTime_le x π)),
    ← sum_aliveDeg_eq_card x (peelAlive x π j)]
  unfold suffixHeavyHalfEdges
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hv
  · rw [heavyDeg_eq_suffixDeg hk x π hj v hv]
  · exact Nat.zero_le _

theorem suffixHeavyHalfEdges_peelPtr_stop {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) :
    suffixHeavyHalfEdges x π (peelPtr x π (peelStopTime x π)) =
      k * m - k * peelStopTime x π := by
  rw [← peelAlive_card hk x π (peelStopTime_le x π),
    ← sum_aliveDeg_eq_card x (peelAlive x π (peelStopTime x π))]
  unfold suffixHeavyHalfEdges
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · exact (heavyDeg_eq_suffixDeg hk x π le_rfl v hv).symm
  · have hlt : aliveDeg x (peelAlive x π (peelStopTime x π)) v < 2 := by
      by_contra hge; exact hv ((heavyDeg_iff_suffixDeg hk x π le_rfl v).mp (by omega))
    have hne1 : aliveDeg x (peelAlive x π (peelStopTime x π)) v ≠ 1 := fun h1 ↦ by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [← aliveDeg_def, h1]; omega)
      rw [Finset.mem_filter] at hi
      have hlight : i ∈ lightHalfEdges x (peelAlive x π (peelStopTime x π)) :=
        Finset.mem_filter.mpr ⟨hi.1, by rw [hi.2]; exact h1⟩
      rw [lightHalfEdges_peelAlive_stop hk x π] at hlight
      exact Finset.notMem_empty i hlight
    omega

/-! ### Part 2: Exact Law Equivalence with Uniform `k`-Tuple Multigraphs -/

private def IsKPart {N : ℕ} (k r : ℕ) (A : Finset (Fin N))
    (P : Finset (Finset (Fin N))) : Prop :=
  P.card = r ∧ (∀ B ∈ P, B.card = k) ∧
    Set.PairwiseDisjoint (P : Set (Finset (Fin N))) id ∧ P.biUnion id = A

private def IsPartTwoCore {N n : ℕ} (x : Fin N → Fin n) (P : Finset (Finset (Fin N)))
    (E : Finset (Finset (Fin N))) (V : Finset (Fin n)) : Prop :=
  E ⊆ P ∧ (∀ B ∈ E, ∀ i ∈ B, x i ∈ V) ∧ (∀ v ∈ V, 2 ≤ E.sum fun B ↦ aliveDeg x B v)

private noncomputable def partCoreLeft {N n : ℕ} (x : Fin N → Fin n)
    (P : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin N)) × Finset (Fin n))).filter
    fun p ↦ IsPartTwoCore x P p.1 p.2).biUnion Prod.fst

private noncomputable def partCoreRight {N n : ℕ} (x : Fin N → Fin n)
    (P : Finset (Finset (Fin N))) : Finset (Fin n) := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin N)) × Finset (Fin n))).filter
    fun p ↦ IsPartTwoCore x P p.1 p.2).biUnion Prod.snd

private theorem subset_partCore_of_isPartTwoCore {N n : ℕ} {x : Fin N → Fin n}
    {P E : Finset (Finset (Fin N))} {V : Finset (Fin n)} (h : IsPartTwoCore x P E V) :
    E ⊆ partCoreLeft x P ∧ V ⊆ partCoreRight x P := by
  classical
  exact ⟨fun B hB ↦ by unfold partCoreLeft; exact Finset.mem_biUnion.mpr ⟨(E, V), by simp [h], hB⟩,
    fun v hv ↦ by unfold partCoreRight; exact Finset.mem_biUnion.mpr ⟨(E, V), by simp [h], hv⟩⟩

private theorem isPartTwoCore_partCore {N n : ℕ} (x : Fin N → Fin n)
    (P : Finset (Finset (Fin N))) :
    IsPartTwoCore x P (partCoreLeft x P) (partCoreRight x P) := by
  classical
  refine ⟨fun B hB ↦ ?_, fun B hB i hi ↦ ?_, fun v hv ↦ ?_⟩
  · unfold partCoreLeft at hB
    obtain ⟨p, hp, hBp⟩ := Finset.mem_biUnion.mp hB; exact (Finset.mem_filter.mp hp).2.1 hBp
  · unfold partCoreLeft at hB
    obtain ⟨p, hp, hBp⟩ := Finset.mem_biUnion.mp hB
    have hp' := (Finset.mem_filter.mp hp).2
    exact (subset_partCore_of_isPartTwoCore hp').2 (hp'.2.1 B hBp i hi)
  · unfold partCoreRight at hv
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
    have hp' := (Finset.mem_filter.mp hp).2
    exact le_trans (hp'.2.2 v hvp)
      (Finset.sum_le_sum_of_subset (subset_partCore_of_isPartTwoCore hp').1)

private def prodEquiv (m k : ℕ) : Fin m × Fin k ≃ Fin (k * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m k))

private def tupleOfPerm {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (τ : Equiv.Perm (Fin (k * m))) : Fin m → Fin k → Fin n :=
  fun u r ↦ x (τ (prodEquiv m k (u, r)))

private def stdBlock {m k : ℕ} (τ : Equiv.Perm (Fin (k * m))) (u : Fin m) :
    Finset (Fin (k * m)) :=
  Finset.univ.image fun r : Fin k ↦ τ (prodEquiv m k (u, r))

private def stdPart {m k : ℕ} (τ : Equiv.Perm (Fin (k * m))) :
    Finset (Finset (Fin (k * m))) :=
  Finset.univ.image (stdBlock τ)

private theorem stdBlock_inj {m k : ℕ} (hk : 1 ≤ k) (τ : Equiv.Perm (Fin (k * m))) :
    Function.Injective (stdBlock τ) := fun u₁ u₂ heq ↦ by
  have hmem : τ (prodEquiv m k (u₁, ⟨0, hk⟩)) ∈ stdBlock τ u₂ := by
    rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hmem
  exact (Prod.mk.inj ((prodEquiv m k).injective (τ.injective hr₂))).1.symm

private theorem isKPart_stdPart {m k : ℕ} (hk : 1 ≤ k) (τ : Equiv.Perm (Fin (k * m))) :
    IsKPart k m Finset.univ (stdPart τ) := by
  refine ⟨by rw [stdPart, Finset.card_image_of_injective _ (stdBlock_inj hk τ)]; simp, ?_, ?_, ?_⟩
  · intro B hB; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
    rw [stdBlock, Finset.card_image_of_injective _ fun r₁ r₂ h ↦
      (Prod.mk.inj ((prodEquiv m k).injective (τ.injective h))).2]; simp
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨r₂, _, h2⟩ := Finset.mem_image.mp hi₂
    have := (Prod.mk.inj ((prodEquiv m k).injective (τ.injective h2))).1
    exact hne (congrArg (stdBlock τ) this.symm)
  · ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨⟨u, r⟩, hur⟩ := (prodEquiv m k).surjective (τ.symm i)
    exact ⟨stdBlock τ u, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [hur, Equiv.apply_symm_apply]⟩⟩

private theorem tupleCore_card_eq_partCore_stdPart {m n k : ℕ} (hk : 1 ≤ k)
    (x : Fin (k * m) → Fin n) (τ : Equiv.Perm (Fin (k * m))) :
    (tupleTwoCoreLeft (tupleOfPerm x τ)).card = (partCoreLeft x (stdPart τ)).card ∧
      (tupleTwoCoreRight (tupleOfPerm x τ)).card = (partCoreRight x (stdPart τ)).card := by
  have hdeg : ∀ (u : Fin m) (v : Fin n),
      (Finset.univ.filter fun r : Fin k ↦ tupleOfPerm x τ u r = v).card =
        aliveDeg x (stdBlock τ u) v := fun u v ↦ by
    rw [aliveDeg_def, stdBlock, Finset.filter_image]
    exact (Finset.card_image_of_injective _ fun r₁ r₂ h ↦
      (Prod.mk.inj ((prodEquiv m k).injective (τ.injective h))).2).symm
  have hcore1 : IsPartTwoCore x (stdPart τ)
      ((tupleTwoCoreLeft (tupleOfPerm x τ)).image (stdBlock τ))
      (tupleTwoCoreRight (tupleOfPerm x τ)) := by
    have htc := isTupleTwoCorePair_twoCore (tupleOfPerm x τ)
    rw [isTupleTwoCorePair_iff] at htc
    refine ⟨Finset.image_subset_image (Finset.subset_univ _), fun B hB i hi ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi; exact htc.1 u hu r
    · rw [Finset.sum_image fun _ _ _ _ h ↦ stdBlock_inj hk τ h]
      have h2 := htc.2 v hv
      rw [tupleDeg_def] at h2
      simpa only [← hdeg] using h2
  have hcore2 : IsTupleTwoCorePair (tupleOfPerm x τ)
      (Finset.univ.filter fun u : Fin m ↦ stdBlock τ u ∈ partCoreLeft x (stdPart τ))
      (partCoreRight x (stdPart τ)) := by
    have hpc := isPartTwoCore_partCore x (stdPart τ); rw [isTupleTwoCorePair_iff]
    refine ⟨fun u hu r ↦ hpc.2.1 _ (Finset.mem_filter.mp hu).2 _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r)), fun v hv ↦ ?_⟩
    rw [tupleDeg_def]
    have himg : (Finset.univ.filter fun u : Fin m ↦ stdBlock τ u ∈ partCoreLeft x (stdPart τ)).image
        (stdBlock τ) = partCoreLeft x (stdPart τ) := by
      ext B; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hB ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hpc.1 hB); exact ⟨u, hB, rfl⟩⟩
    have hle := hpc.2.2 v hv
    rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ stdBlock_inj hk τ h] at hle
    simpa only [hdeg] using hle
  have h1 := subset_partCore_of_isPartTwoCore hcore1
  have h2L := subset_tupleTwoCoreLeft hcore2
  have h2R := subset_tupleTwoCoreRight hcore2
  have hL : (tupleTwoCoreLeft (tupleOfPerm x τ)).image (stdBlock τ) = partCoreLeft x (stdPart τ) :=
    Finset.Subset.antisymm h1.1 fun B hB ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((isPartTwoCore_partCore x (stdPart τ)).1 hB)
      exact Finset.mem_image_of_mem _ (h2L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))
  rw [← hL, Finset.card_image_of_injective _ (stdBlock_inj hk τ), Finset.Subset.antisymm h1.2 h2R]
  exact ⟨rfl, rfl⟩

private def peelPart {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) : Finset (Finset (Fin (k * m))) :=
  (Finset.range m).image (peelBlock x π)

private theorem peelAlive_subset_of_le {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ m) :
    peelAlive x π j₂ ⊆ peelAlive x π j₁ := by
  induction h12 with
  | refl => exact Finset.Subset.refl _
  | @step j _ ih =>
    rw [peelAlive_succ hk x π hj₂]; exact Finset.sdiff_subset.trans (ih (Nat.le_of_lt hj₂))

private theorem peelBlock_disjoint {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j₁ j₂ : ℕ} (hj₁ : j₁ < m) (hj₂ : j₂ < m) (hne : j₁ ≠ j₂) :
    Disjoint (peelBlock x π j₁) (peelBlock x π j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ hne.symm (by omega)).symm
  have hsub2 := (peelBlock_subset_peelAlive hk x π hj₂).trans
    (peelAlive_subset_of_le hk x π hlt (Nat.le_of_lt hj₂))
  rw [peelAlive_succ hk x π hj₁] at hsub2
  exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ (Finset.mem_sdiff.mp (hsub2 hi₂)).2 hi₁

private theorem peelBlock_injOn {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) : Set.InjOn (peelBlock x π) (Finset.range m : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  by_contra hne
  have hdisj := peelBlock_disjoint hk x π ha hb hne
  rw [hab, disjoint_self, Finset.bot_eq_empty, ← Finset.card_eq_zero,
    peelBlock_card hk x π hb] at hdisj
  omega

private theorem peelAlive_eq_biUnion_Ico {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ m) :
    peelAlive x π j = (Finset.Ico j m).biUnion (peelBlock x π) := by
  have hdisj : Set.PairwiseDisjoint (Finset.Ico j m : Set ℕ) (peelBlock x π) := fun a ha b hb h ↦
    peelBlock_disjoint hk x π (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 h
  have hsub : (Finset.Ico j m).biUnion (peelBlock x π) ⊆ peelAlive x π j := fun i hi ↦ by
    obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp hi; rw [Finset.mem_Ico] at hl
    exact peelAlive_subset_of_le hk x π hl.1 (Nat.le_of_lt hl.2)
      (peelBlock_subset_peelAlive hk x π hl.2 hil)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_biUnion hdisj, peelAlive_card hk x π hj,
    Finset.sum_congr rfl fun l hl ↦ peelBlock_card hk x π (Finset.mem_Ico.mp hl).2]
  simp [Nat.mul_comm, Nat.mul_sub_left_distrib]

private theorem sum_aliveDeg_Ico {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {j : ℕ} (hj : j ≤ m) (v : Fin n) :
    ((Finset.Ico j m).image (peelBlock x π)).sum (fun B ↦ aliveDeg x B v) =
      aliveDeg x (peelAlive x π j) v := by
  have hsub : (Finset.Ico j m : Set ℕ) ⊆ (Finset.range m : Set ℕ) := fun l hl ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  rw [Finset.sum_image ((peelBlock_injOn hk x π).mono hsub)]
  simp only [aliveDeg_def]
  rw [← Finset.card_biUnion fun a ha b hb h ↦ (peelBlock_disjoint hk x π
    (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 h).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  congr 1; rw [peelAlive_eq_biUnion_Ico hk x π hj, Finset.filter_biUnion]

private theorem isKPart_peelPart {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) : IsKPart k m Finset.univ (peelPart x π) :=
  ⟨by rw [peelPart, Finset.card_image_of_injOn (peelBlock_injOn hk x π), Finset.card_range],
   fun _ hB ↦ by
     obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
     exact peelBlock_card hk x π (Finset.mem_range.mp hj),
   fun _ hB₁ _ hB₂ hne ↦ by
     obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hB₁
     obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hB₂
     exact peelBlock_disjoint hk x π (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
       (fun h ↦ hne (congrArg _ h)),
   by have h0 := peelAlive_eq_biUnion_Ico hk x π (Nat.zero_le m)
      rw [peelAlive_zero, Nat.Ico_zero_eq_range] at h0
      rw [h0]
      ext i; simp only [peelPart, Finset.mem_biUnion, Finset.mem_image, id_eq]
      exact ⟨fun ⟨B, ⟨j, hj, hBj⟩, hi⟩ ↦ ⟨j, hj, hBj ▸ hi⟩,
        fun ⟨j, hj, hi⟩ ↦ ⟨peelBlock x π j, ⟨j, hj, rfl⟩, hi⟩⟩⟩

private theorem peel_core_eq_partCore_peelPart {m n k : ℕ} (hk : 2 ≤ k)
    (x : Fin (k * m) → Fin n) (π : Equiv.Perm (Fin (k * m))) :
    m - peelStopTime x π = (partCoreLeft x (peelPart x π)).card ∧
      peelStopHeavyVerts x π = (partCoreRight x (peelPart x π)).card := by
  set s := peelStopTime x π; have hs := peelStopTime_le x π
  set E₀ := (Finset.Ico s m).image (peelBlock x π)
  set V₀ := Finset.univ.filter fun v : Fin n ↦ 2 ≤ aliveDeg x (peelAlive x π s) v
  have hcore0 : IsPartTwoCore x (peelPart x π) E₀ V₀ :=
    ⟨Finset.image_subset_image fun l hl ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2,
     fun B hB i hi ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hB
      have hiA : i ∈ peelAlive x π s := by
        rw [peelAlive_eq_biUnion_Ico hk x π hs]; exact Finset.mem_biUnion.mpr ⟨l, hl, hi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hlt ↦ ?_⟩
      have hpos : 0 < aliveDeg x (peelAlive x π s) (x i) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, rfl⟩⟩
      have hmem : i ∈ lightHalfEdges x (peelAlive x π s) := Finset.mem_filter.mpr ⟨hiA, by omega⟩
      rw [lightHalfEdges_peelAlive_stop hk x π] at hmem; exact Finset.notMem_empty i hmem,
     fun v hv ↦ by rw [sum_aliveDeg_Ico hk x π hs]; exact (Finset.mem_filter.mp hv).2⟩
  have hmax : ∀ j < s, peelBlock x π j ∉ partCoreLeft x (peelPart x π) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjs hmem
      have hjm : j < m := lt_of_lt_of_le hjs hs
      have hge := k_le_peelAlive_card hk x π hjm
      set h₀ := peelAnchor x (peelAlive x π j) (Finset.card_pos.mp (by omega))
      have hh₀_light := peelAnchor_mem_light x _ (Finset.card_pos.mp (by omega))
        (lightHalfEdges_nonempty_of_lt_stop x π hjs)
      have hh₀_block : h₀ ∈ peelBlock x π j := by
        rw [peelBlock_of_le hk x π j hge]; exact Finset.mem_insert_self _ _
      have hpc := isPartTwoCore_partCore x (peelPart x π)
      have hdeg2 := hpc.2.2 _ (hpc.2.1 _ hmem _ hh₀_block)
      have hsub_core : partCoreLeft x (peelPart x π) ⊆ (Finset.Ico j m).image (peelBlock x π) := by
        intro B hB
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (hpc.1 hB)
        rw [Finset.mem_range] at hl
        have hjle : j ≤ l := by_contra fun hlt ↦ ih l (by omega) (by omega) hB
        exact Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hjle, hl⟩)
      have hle2 := Finset.sum_le_sum_of_subset (f := fun B ↦ aliveDeg x B (x h₀)) hsub_core
      rw [sum_aliveDeg_Ico hk x π (Nat.le_of_lt hjm)] at hle2
      have h1 : aliveDeg x (peelAlive x π j) (x h₀) = 1 := (Finset.mem_filter.mp hh₀_light).2
      omega
  have hE_eq : partCoreLeft x (peelPart x π) = E₀ :=
    Finset.Subset.antisymm (fun B hB ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ((isPartTwoCore_partCore x (peelPart x π)).1 hB)
      rw [Finset.mem_range] at hl
      exact Finset.mem_image_of_mem _
        (Finset.mem_Ico.mpr ⟨by_contra fun hlt ↦ hmax l (by omega) hB, hl⟩))
      (subset_partCore_of_isPartTwoCore hcore0).1
  have hV_eq : partCoreRight x (peelPart x π) = V₀ :=
    Finset.Subset.antisymm (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (isPartTwoCore_partCore x (peelPart x π)).2.2 v hv
      rwa [hE_eq, sum_aliveDeg_Ico hk x π hs] at this⟩)
      (subset_partCore_of_isPartTwoCore hcore0).2
  have hV0_eq : peelStopHeavyVerts x π = V₀.card := by
    unfold peelStopHeavyVerts suffixHeavyVerts; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₀]
    exact (heavyDeg_iff_suffixDeg hk x π le_rfl v).symm
  have hsub : (Finset.Ico s m : Set ℕ) ⊆ (Finset.range m : Set ℕ) := fun l hl ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  rw [hE_eq, hV_eq, hV0_eq, Finset.card_image_of_injOn ((peelBlock_injOn hk x π).mono hsub),
    Nat.card_Ico]
  exact ⟨rfl, rfl⟩

private theorem card_equiv_fin_of_card {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (h : Fintype.card α = m) : Fintype.card (Fin m ≃ α) = m.factorial := by
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq h).symm, Fintype.card_fin]

private theorem card_stdPart_fiber {m k : ℕ} (hk : 1 ≤ k)
    {P : Finset (Finset (Fin (k * m)))} (hP : IsKPart k m Finset.univ P) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (k * m)) ↦ stdPart τ = P).card =
      m.factorial * (k.factorial) ^ m := by
  classical
  have hPcard : P.card = m := hP.1
  have hBcard : ∀ B : {B // B ∈ P}, B.val.card = k := fun B ↦ hP.2.1 B.val B.property
  let mkTau : (Fin m ≃ {B // B ∈ P}) × (∀ B : {B // B ∈ P}, Fin k ≃ {i // i ∈ B.val}) →
      {τ : Equiv.Perm (Fin (k * m)) // stdPart τ = P} := fun ⟨f, g⟩ ↦
    have hbij : Function.Bijective (fun p : Fin m × Fin k ↦ (g (f p.1) p.2).val) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ heq ↦ by
        dsimp at heq
        have hu : u₁ = u₂ := by_contra fun hne ↦ by
          have hdisj := hP.2.2.1 (f u₁).property (f u₂).property (fun h ↦ hne (f.injective
              (Subtype.ext h)))
          have h1 : (g (f u₁) r₁).val ∈ (f u₁).val := (g (f u₁) r₁).property
          rw [heq] at h1
          exact Finset.disjoint_left.mp hdisj h1 (g (f u₂) r₂).property
        subst hu; exact Prod.ext rfl ((g (f u₁)).injective (Subtype.ext heq)),
        by simp [Nat.mul_comm]⟩
    let τ : Equiv.Perm (Fin (k * m)) := (prodEquiv m k).symm.trans (Equiv.ofBijective _ hbij)
    have hblk : ∀ u : Fin m, stdBlock τ u = (f u).val := fun u ↦ by
      ext i; simp only [stdBlock, Finset.mem_image, Finset.mem_univ, true_and, τ,
        Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (g (f u) r).property,
        fun hi ↦ ⟨(g (f u)).symm ⟨i, hi⟩, congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩⟩
    ⟨τ, by
      ext B; simp only [stdPart, Finset.mem_image, Finset.mem_univ, true_and, hblk]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (f u).property,
        fun hB ↦ ⟨f.symm ⟨B, hB⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩⟩⟩
  have hbij : Function.Bijective mkTau := by
    refine ⟨fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
    · have hτ : ∀ u r, (g₁ (f₁ u) r).val = (g₂ (f₂ u) r).val := fun u r ↦ by
        have := congrArg (fun x ↦ x.val (prodEquiv m k (u, r))) heq
        simpa [mkTau] using this
      have hf : f₁ = f₂ := by
        refine Equiv.ext fun u ↦ Subtype.ext (by_contra fun hne ↦ ?_)
        have hdisj := hP.2.2.1 (f₁ u).property (f₂ u).property hne
        have h1 : (g₁ (f₁ u) ⟨0, hk⟩).val ∈ (f₁ u).val := (g₁ (f₁ u) ⟨0, hk⟩).property
        rw [hτ u ⟨0, hk⟩] at h1
        exact Finset.disjoint_left.mp hdisj h1 (g₂ (f₂ u) ⟨0, hk⟩).property
      subst hf
      refine Prod.ext rfl (funext fun B ↦ Equiv.ext fun r ↦ Subtype.ext ?_)
      obtain ⟨u, rfl⟩ := f₁.surjective B
      exact hτ u r
    · have hmem : ∀ u : Fin m, stdBlock τ u ∈ P := fun u ↦ by
        rw [← hτ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      let f : Fin m ≃ {B // B ∈ P} := Equiv.ofBijective (fun u ↦ ⟨stdBlock τ u, hmem u⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ stdBlock_inj hk τ (congrArg Subtype.val h), by simp [Fintype.card_coe,
            hPcard]⟩)
      let g : ∀ B : {B // B ∈ P}, Fin k ≃ {i // i ∈ B.val} := fun B ↦
        Equiv.ofBijective (fun r ↦ ⟨τ (prodEquiv m k (f.symm B, r)), by
          have : stdBlock τ (f.symm B) = B.val := congrArg Subtype.val (f.apply_symm_apply B)
          rw [← this]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ (Prod.mk.inj ((prodEquiv m k).injective
                (τ.injective (congrArg Subtype.val h)))).2,
             by simp [Fintype.card_coe, hBcard B]⟩)
      refine ⟨(f, g), Subtype.ext (Equiv.ext fun a ↦ ?_)⟩
      obtain ⟨⟨u, r⟩, rfl⟩ := (prodEquiv m k).surjective a
      simp [mkTau, g]
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective mkTau hbij),
    Fintype.card_prod, Fintype.card_pi,
    card_equiv_fin_of_card (by simp [Fintype.card_coe, hPcard])]
  have h2 : ∀ B : {B // B ∈ P}, Fintype.card (Fin k ≃ {i // i ∈ B.val}) = k.factorial := fun B ↦
    card_equiv_fin_of_card (by simp [Fintype.card_coe, hBcard B])
  simp [h2, hPcard]

private def peelMatch {N : ℕ} (anchor : (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ord : Fin N → ℕ) : ℕ → Finset (Fin N) → Finset (Finset (Fin N)) → Prop
  | 0, _, _ => True
  | r + 1, A, P =>
    if hne : A.Nonempty then
      let h₀ := anchor A hne
      ∃ B ∈ P, h₀ ∈ B ∧
        (∀ a ∈ B.erase h₀, ∀ b ∈ A \ B, ord a < ord b) ∧
        peelMatch anchor ord r (A \ B) (P.erase B)
    else False

private theorem isKPart_erase {N k r : ℕ} {A B : Finset (Fin N)}
    {P : Finset (Finset (Fin N))} (hP : IsKPart k (r + 1) A P) (hBP : B ∈ P) :
    IsKPart k r (A \ B) (P.erase B) := by
  refine ⟨by rw [Finset.card_erase_of_mem hBP, hP.1]; omega,
    fun B' hB' ↦ hP.2.1 B' (Finset.mem_of_mem_erase hB'),
    hP.2.2.1.subset (Finset.coe_subset.mpr (Finset.erase_subset B P)), ?_⟩
  ext i; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff, ← hP.2.2.2]
  exact ⟨fun ⟨B', ⟨hne, hB'P⟩, hiB'⟩ ↦ ⟨⟨B', hB'P, hiB'⟩,
      fun hiB ↦ Finset.disjoint_left.mp (hP.2.2.1 hB'P hBP hne) hiB' hiB⟩,
    fun ⟨⟨B', hB'P, hiB'⟩, hiB⟩ ↦ ⟨B', ⟨fun h ↦ hiB (h ▸ hiB'), hB'P⟩, hiB'⟩⟩

private theorem isKPart_card_eq {N k r : ℕ} {A : Finset (Fin N)}
    {P : Finset (Finset (Fin N))} (hP : IsKPart k r A P) : A.card = k * r := by
  rw [← hP.2.2.2, Finset.card_biUnion hP.2.2.1]
  simp only [id_eq]
  rw [Finset.sum_congr rfl fun B hB ↦ hP.2.1 B hB]
  simp [hP.1, Nat.mul_comm]

private theorem peelMatch_congr_ord {N k : ℕ}
    (anchor : (S : Finset (Fin N)) → S.Nonempty → Fin N)
    {ord₁ ord₂ : Fin N → ℕ} {r : ℕ} {A : Finset (Fin N)} {P : Finset (Finset (Fin N))}
    (hP : IsKPart k r A P)
    (hord : ∀ a ∈ A, ∀ b ∈ A, ord₁ a < ord₁ b ↔ ord₂ a < ord₂ b) :
    peelMatch anchor ord₁ r A P ↔ peelMatch anchor ord₂ r A P := by
  induction r generalizing A P with
  | zero => simp [peelMatch]
  | succ r ih =>
    unfold peelMatch; split_ifs with hne
    · refine exists_congr fun B ↦ and_congr_right fun hBP ↦ and_congr_right fun _ ↦ ?_
      have hBA : B ⊆ A := by rw [← hP.2.2.2]; exact Finset.subset_biUnion_of_mem id hBP
      exact and_congr (forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦
        hord a (hBA (Finset.mem_of_mem_erase ha)) b (Finset.mem_sdiff.mp hb).1)
        (ih (isKPart_erase hP hBP) fun a ha b hb ↦
          hord a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1)
    · exact Iff.rfl

private theorem fin_split_of_lt {M a b : ℕ} (hM : M = a + b)
    {S T : Finset (Fin M)} (hS : S.card = a) (hT : T.card = b)
    (hlt : ∀ x ∈ S, ∀ y ∈ T, x.val < y.val) :
    (∀ x ∈ S, x.val < a) ∧ (∀ y ∈ T, a ≤ y.val) := by
  refine ⟨fun x hx ↦ by_contra fun hge ↦ ?_, fun y hy ↦ by_contra fun hlt' ↦ ?_⟩
  · have hsub : T.image Fin.val ⊆ Finset.Ico (x.val + 1) M := fun n hn ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Ico.mpr ⟨hlt x hx y hy, y.isLt⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at this; omega
  · have hsub : S.image Fin.val ⊆ Finset.range y.val := fun n hn ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (hlt x hx y hy)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this; omega

private instance instDecidablePeelMatch {N : ℕ}
    (anchor : (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ord : Fin N → ℕ) : ∀ (r : ℕ) (A : Finset (Fin N)) (P : Finset (Finset (Fin N))),
    Decidable (peelMatch anchor ord r A P)
  | 0, _, _ => isTrue trivial
  | r + 1, A, P => by
    unfold peelMatch
    split_ifs
    · let _ := fun B ↦ instDecidablePeelMatch anchor ord r (A \ B) (P.erase B)
      infer_instance
    · exact isFalse id

private theorem card_peelMatch_equiv {N k : ℕ} (hk : 2 ≤ k)
    (anchor : (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (hanchor : ∀ S h, anchor S h ∈ S) :
    ∀ (r : ℕ) (A : Finset (Fin N)) (P : Finset (Finset (Fin N))), IsKPart k r A P →
      (Finset.univ.filter fun f : {i // i ∈ A} ≃ Fin A.card ↦
        peelMatch anchor (fun i ↦ if hi : i ∈ A then (f ⟨i, hi⟩).val else 0) r A P).card =
        r.factorial * (k.factorial) ^ r
  | 0, A, P, hP => by
    have hA0 : A.card = 0 := by rw [isKPart_card_eq hP]; simp
    have : (Finset.univ.filter fun f : {i // i ∈ A} ≃ Fin A.card ↦
        peelMatch anchor (fun i ↦ if hi : i ∈ A then (f ⟨i, hi⟩).val else 0) 0 A P) =
          Finset.univ := by
      ext f; rw [Finset.mem_filter]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
    rw [this, Finset.card_univ, Nat.factorial_zero, pow_zero, mul_one,
      Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])),
      Fintype.card_coe, hA0, Nat.factorial_zero]
  | r + 1, A, P, hP => by
    have hAcard : A.card = k * (r + 1) := isKPart_card_eq hP
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hAcard]; positivity)
    set h₀ := anchor A hAne; have hh₀A := hanchor A hAne
    have hh₀_mem : h₀ ∈ P.biUnion id := by rwa [hP.2.2.2]
    obtain ⟨B₀, hB₀P, hh₀B₀⟩ := Finset.mem_biUnion.mp hh₀_mem
    simp only [id_eq] at hh₀B₀
    have hB₀sub : B₀ ⊆ A := by rw [← hP.2.2.2]; exact Finset.subset_biUnion_of_mem id hB₀P
    set K₀ := B₀.erase h₀; set A' := A \ B₀
    have hK₀card : K₀.card = k - 1 := by rw [Finset.card_erase_of_mem hh₀B₀, hP.2.1 B₀ hB₀P]
    have hP' := isKPart_erase hP hB₀P
    have hA'card : A'.card = k * r := isKPart_card_eq hP'
    have hAcard_split : A.card - 1 = (k - 1) + A'.card := by
      have : k * (r + 1) = k + k * r := by ring
      omega
    have hKmem : ∀ {a}, a ∈ K₀ → a ∈ A ∧ a ≠ h₀ := fun ha ↦
      ⟨hB₀sub (Finset.mem_of_mem_erase ha), (Finset.mem_erase.mp ha).1⟩
    have hA'mem : ∀ {b}, b ∈ A' → b ∈ A ∧ b ≠ h₀ ∧ b ∉ K₀ := fun hb ↦
      ⟨(Finset.mem_sdiff.mp hb).1, fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ hh₀B₀),
       fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)⟩
    have hB₀_uniq : ∀ B ∈ P, h₀ ∈ B → B = B₀ := fun B hBP hh₀B ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp (hP.2.2.1 hBP hB₀P hne) hh₀B hh₀B₀
    have hmatch_iff : ∀ f : {i // i ∈ A} ≃ Fin A.card,
        peelMatch anchor (fun i ↦ if hi : i ∈ A then (f ⟨i, hi⟩).val else 0) (r + 1) A P ↔
          (∀ a (ha : a ∈ K₀) b (hb : b ∈ A'),
            (f ⟨a, (hKmem ha).1⟩).val < (f ⟨b, (hA'mem hb).1⟩).val) ∧
          peelMatch anchor (fun i ↦ if hi : i ∈ A then (f ⟨i, hi⟩).val else 0) r A'
              (P.erase B₀) := by
      intro f; rw [peelMatch]; split_ifs
      refine ⟨fun ⟨B, hBP, hh₀B, hlt, hrec⟩ ↦ ?_,
        fun ⟨hlt, hrec⟩ ↦ ⟨B₀, hB₀P, hh₀B₀, fun a ha b hb ↦ ?_, hrec⟩⟩
      · obtain rfl := hB₀_uniq B hBP hh₀B
        refine ⟨fun a ha b hb ↦ ?_, hrec⟩
        have h1 := hlt a ha b hb
        simp only [dite_eq_left_of_eq_true (eq_true (hKmem ha).1),
          dite_eq_left_of_eq_true (eq_true (hA'mem hb).1)] at h1
        exact h1
      · simp only [dite_eq_left_of_eq_true (eq_true (hKmem ha).1),
          dite_eq_left_of_eq_true (eq_true (hA'mem hb).1)]
        exact hlt a ha b hb
    let remEmb (p₀ : Fin A.card) : Fin (A.card - 1) ↪o Fin A.card :=
      (Finset.univ.erase p₀).orderEmbOfFin (by simp)
    have hrem_ne : ∀ (p₀ : Fin A.card) (q : Fin (A.card - 1)), remEmb p₀ q ≠ p₀ := fun p₀ q ↦
      (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem (Finset.univ.erase p₀) _ q)).1
    let fromTriple :
        Fin A.card × ({a // a ∈ K₀} ≃ Fin (k - 1)) ×
          {f' : {b // b ∈ A'} ≃ Fin A'.card //
            peelMatch anchor (fun i ↦ if hi : i ∈ A' then (f' ⟨i, hi⟩).val else 0)
              r A' (P.erase B₀)} →
        {f : {i // i ∈ A} ≃ Fin A.card //
          peelMatch anchor (fun i ↦ if hi : i ∈ A then (f ⟨i, hi⟩).val else 0) (r + 1) A P} :=
      fun ⟨p₀, g, ⟨f', hf'⟩⟩ ↦
        let raw : {i // i ∈ A} → Fin A.card := fun i ↦
          if h1 : i.val = h₀ then p₀
          else if h2 : i.val ∈ K₀ then remEmb p₀ ⟨(g ⟨i.val, h2⟩).val, by omega⟩
          else remEmb p₀ ⟨(k - 1) + (f' ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, fun hiB ↦
              h2 (Finset.mem_erase.mpr ⟨h1, hiB⟩)⟩⟩).val, by omega⟩
        have hraw_inj : Function.Injective raw := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq ↦ by
          dsimp [raw] at heq
          by_cases h1 : i₁ = h₀ <;> by_cases h2 : i₂ = h₀
          · exact Subtype.ext (h1.trans h2.symm)
          · rw [dite_eq_left_of_eq_true (eq_true h1),
              dite_eq_right_of_eq_false (eq_false h2)] at heq
            split_ifs at heq <;> exact absurd heq.symm (hrem_ne p₀ _)
          · rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_left_of_eq_true (eq_true h2)] at heq
            split_ifs at heq <;> exact absurd heq (hrem_ne p₀ _)
          · rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2)] at heq
            split_ifs at heq with hk1 hk2 hk2
            · have hv := congrArg Fin.val ((remEmb p₀).injective heq); dsimp at hv
              exact Subtype.ext (Subtype.mk.inj (g.injective (Fin.ext hv)))
            · have hv := congrArg Fin.val ((remEmb p₀).injective heq); dsimp at hv
              have := (g ⟨i₁, hk1⟩).isLt; omega
            · have hv := congrArg Fin.val ((remEmb p₀).injective heq); dsimp at hv
              have := (g ⟨i₂, hk2⟩).isLt; omega
            · have hv := congrArg Fin.val ((remEmb p₀).injective heq); dsimp at hv
              have hm1 : i₁ ∈ A' :=
                Finset.mem_sdiff.mpr ⟨hi₁, fun hB ↦ hk1 (Finset.mem_erase.mpr ⟨h1, hB⟩)⟩
              have hm2 : i₂ ∈ A' :=
                Finset.mem_sdiff.mpr ⟨hi₂, fun hB ↦ hk2 (Finset.mem_erase.mpr ⟨h2, hB⟩)⟩
              have hfv : (f' ⟨i₁, hm1⟩).val = (f' ⟨i₂, hm2⟩).val := by omega
              exact Subtype.ext (Subtype.mk.inj (f'.injective (Fin.ext hfv)))
        let f : {i // i ∈ A} ≃ Fin A.card := Equiv.ofBijective raw
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hraw_inj, by simp [Fintype.card_coe]⟩)
        have hf_K : ∀ a (ha : a ∈ K₀),
            f ⟨a, (hKmem ha).1⟩ = remEmb p₀ ⟨(g ⟨a, ha⟩).val, by omega⟩ := fun a ha ↦ by
          change raw _ = _; dsimp [raw]
          rw [dite_eq_right_of_eq_false (eq_false (hKmem ha).2),
            dite_eq_left_of_eq_true (eq_true ha)]
        have hf_A' : ∀ b (hb : b ∈ A'),
            f ⟨b, (hA'mem hb).1⟩ = remEmb p₀ ⟨(k - 1) + (f' ⟨b, hb⟩).val, by omega⟩ := fun b hb ↦ by
          change raw _ = _; dsimp [raw]
          rw [dite_eq_right_of_eq_false (eq_false (hA'mem hb).2.1),
            dite_eq_right_of_eq_false (eq_false (hA'mem hb).2.2)]
        ⟨f, (hmatch_iff f).mpr ⟨fun a ha b hb ↦ by
          rw [hf_K a ha, hf_A' b hb]
          exact (remEmb p₀).strictMono (Fin.lt_def.mpr (by dsimp; have := (g ⟨a, ha⟩).isLt; omega)),
          (peelMatch_congr_ord anchor hP' fun b₁ hb₁ b₂ hb₂ ↦ by
            simp only [dite_eq_left_of_eq_true (eq_true (hA'mem hb₁).1),
              dite_eq_left_of_eq_true (eq_true (hA'mem hb₂).1), hf_A' b₁ hb₁, hf_A' b₂ hb₂]
            rw [dite_eq_left_of_eq_true (eq_true hb₁), dite_eq_left_of_eq_true (eq_true hb₂)]
            have hlt : (remEmb p₀ ⟨(k - 1) + (f' ⟨b₁, hb₁⟩).val, by omega⟩).val <
                (remEmb p₀ ⟨(k - 1) + (f' ⟨b₂, hb₂⟩).val, by omega⟩).val ↔
                (⟨(k - 1) + (f' ⟨b₁, hb₁⟩).val, by omega⟩ : Fin (A.card - 1)) <
                ⟨(k - 1) + (f' ⟨b₂, hb₂⟩).val, by omega⟩ := (remEmb p₀).lt_iff_lt
            rw [hlt, Fin.lt_def]; dsimp; omega).mp hf'⟩⟩
    have hbij : Function.Bijective fromTriple := by
      refine ⟨fun ⟨p₁, g₁, ⟨f₁, hf₁⟩⟩ ⟨p₂, g₂, ⟨f₂, hf₂⟩⟩ heq ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · have hp : p₁ = p₂ := by
          have := congrArg (fun x ↦ x.val ⟨h₀, hh₀A⟩) heq; simpa [fromTriple] using this
        subst hp
        have hg : g₁ = g₂ := Equiv.ext fun ⟨a, ha⟩ ↦ Fin.ext (by
          have h := congrArg (fun x ↦ x.val ⟨a, (hKmem ha).1⟩) heq; dsimp [fromTriple] at h
          simp only [dite_eq_right_of_eq_false (eq_false (hKmem ha).2),
            dite_eq_left_of_eq_true (eq_true ha)] at h
          have hv := congrArg Fin.val ((remEmb p₁).injective h); exact hv)
        have hf' : f₁ = f₂ := Equiv.ext fun ⟨b, hb⟩ ↦ Fin.ext (by
          have h := congrArg (fun x ↦ x.val ⟨b, (hA'mem hb).1⟩) heq; dsimp [fromTriple] at h
          simp only [dite_eq_right_of_eq_false (eq_false (hA'mem hb).2.1),
            dite_eq_right_of_eq_false (eq_false (hA'mem hb).2.2)] at h
          have hv := congrArg Fin.val ((remEmb p₁).injective h); dsimp at hv; omega)
        exact Prod.ext rfl (Prod.ext hg (Subtype.ext hf'))
      · have hsplit := (hmatch_iff f).mp hf; let p₀ := f ⟨h₀, hh₀A⟩
        let eRem : Fin (A.card - 1) ≃ {p : Fin A.card // p ≠ p₀} :=
          Equiv.ofBijective (fun q ↦ ⟨remEmb p₀ q, hrem_ne p₀ q⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h ↦ (remEmb p₀).injective (by simpa using congrArg Subtype.val h), by
                have : Fintype.card {p : Fin A.card // p ≠ p₀} = (Finset.univ.erase p₀).card := by
                  rw [Fintype.card_subtype]; congr 1; ext p; simp
                simp [this]⟩)
        let idxOf (i : Fin N) (hi : i ∈ A) (hne : i ≠ h₀) : Fin (A.card - 1) :=
          eRem.symm ⟨f ⟨i, hi⟩, fun heq ↦ hne (Subtype.mk.inj (f.injective heq))⟩
        have hidx_spec : ∀ i hi hne, remEmb p₀ (idxOf i hi hne) = f ⟨i, hi⟩ := fun _ _ _ ↦
          congrArg Subtype.val (eRem.apply_symm_apply _)
        have hidx_inj : ∀ {i₁ i₂} {hi₁ hi₂ hne₁ hne₂},
            idxOf i₁ hi₁ hne₁ = idxOf i₂ hi₂ hne₂ → i₁ = i₂ := fun {i₁ i₂ hi₁ hi₂ hne₁ hne₂} hq ↦ by
          have h1 := hidx_spec i₁ hi₁ hne₁; rw [hq, hidx_spec i₂ hi₂ hne₂] at h1
          exact Subtype.mk.inj (f.injective h1.symm)
        let idxK : {a // a ∈ K₀} → Fin (A.card - 1) := fun a ↦
          idxOf a.val (hKmem a.property).1 (hKmem a.property).2
        let idxA : {b // b ∈ A'} → Fin (A.card - 1) := fun b ↦
          idxOf b.val (hA'mem b.property).1 (hA'mem b.property).2.1
        have hidxK_inj : Function.Injective idxK := fun _ _ h ↦ Subtype.ext (hidx_inj h)
        have hidxA_inj : Function.Injective idxA := fun _ _ h ↦ Subtype.ext (hidx_inj h)
        have hS_lt : ∀ x ∈ K₀.attach.image idxK, ∀ y ∈ A'.attach.image idxA, x.val < y.val := by
          intro x hx y hy
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
          have hlt : remEmb p₀ (idxK a) < remEmb p₀ (idxA b) := by
            rw [hidx_spec, hidx_spec]; exact Fin.lt_def.mpr
                (hsplit.1 a.val a.property b.val b.property)
          exact (remEmb p₀).lt_iff_lt.mp hlt
        obtain ⟨hSK_lt, hSA_ge⟩ := fin_split_of_lt hAcard_split
          (by rw [Finset.card_image_of_injective _ hidxK_inj, Finset.card_attach, hK₀card])
          (by rw [Finset.card_image_of_injective _ hidxA_inj, Finset.card_attach]) hS_lt
        have hK_lt : ∀ a : {a // a ∈ K₀}, (idxK a).val < k - 1 := fun a ↦
          hSK_lt _ (Finset.mem_image_of_mem idxK (Finset.mem_attach K₀ a))
        have hA'_ge : ∀ b : {b // b ∈ A'}, k - 1 ≤ (idxA b).val := fun b ↦
          hSA_ge _ (Finset.mem_image_of_mem idxA (Finset.mem_attach A' b))
        let g : {a // a ∈ K₀} ≃ Fin (k - 1) := Equiv.ofBijective (fun a ↦ ⟨(idxK a).val, hK_lt a⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ heq ↦
            hidxK_inj (Fin.ext (by simpa using congrArg Fin.val heq)),
            by simp [Fintype.card_coe, hK₀card]⟩)
        let f' : {b // b ∈ A'} ≃ Fin A'.card := Equiv.ofBijective
          (fun b ↦ ⟨(idxA b).val - (k - 1), by have := (idxA b).isLt; have := hA'_ge b; omega⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b₁ b₂ heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv
            have := hA'_ge b₁; have := hA'_ge b₂
            exact hidxA_inj (Fin.ext (by omega)), by simp [Fintype.card_coe]⟩)
        have hf' : peelMatch anchor (fun i ↦ if hi : i ∈ A' then (f' ⟨i, hi⟩).val else 0)
            r A' (P.erase B₀) :=
          (peelMatch_congr_ord anchor hP' fun b₁ hb₁ b₂ hb₂ ↦ by
            simp only [dite_eq_left_of_eq_true (eq_true (hA'mem hb₁).1),
              dite_eq_left_of_eq_true (eq_true (hA'mem hb₂).1)]
            change (f ⟨b₁, (hA'mem hb₁).1⟩).val < (f ⟨b₂, (hA'mem hb₂).1⟩).val ↔
              (if hi : b₁ ∈ A' then (f' ⟨b₁, hi⟩).val else 0) <
              (if hi : b₂ ∈ A' then (f' ⟨b₂, hi⟩).val else 0)
            rw [dite_eq_left_of_eq_true (eq_true hb₁), dite_eq_left_of_eq_true (eq_true hb₂)]
            have hlt : (f ⟨b₁, (hA'mem hb₁).1⟩).val < (f ⟨b₂, (hA'mem hb₂).1⟩).val ↔
                (idxA ⟨b₁, hb₁⟩).val < (idxA ⟨b₂, hb₂⟩).val := by
              rw [← hidx_spec b₁ (hA'mem hb₁).1 (hA'mem hb₁).2.1,
                ← hidx_spec b₂ (hA'mem hb₂).1 (hA'mem hb₂).2.1]
              exact (remEmb p₀).lt_iff_lt
            rw [hlt]; change _ ↔ (idxA ⟨b₁, hb₁⟩).val - (k - 1) < (idxA ⟨b₂, hb₂⟩).val - (k - 1)
            have := hA'_ge ⟨b₁, hb₁⟩; have := hA'_ge ⟨b₂, hb₂⟩; omega).mp hsplit.2
        refine ⟨(p₀, g, ⟨f', hf'⟩), Subtype.ext (Equiv.ext fun ⟨i, hi⟩ ↦ ?_)⟩
        change (fromTriple (p₀, g, ⟨f', hf'⟩)).val ⟨i, hi⟩ = f ⟨i, hi⟩
        dsimp [fromTriple]; split_ifs with h1 h2
        · subst h1; rfl
        · exact hidx_spec i hi h1
        · have hi' : i ∈ A' :=
          Finset.mem_sdiff.mpr ⟨hi, fun hiB ↦ h2 (Finset.mem_erase.mpr ⟨h1, hiB⟩)⟩
          have hge := hA'_ge ⟨i, hi'⟩
          have hq : (⟨(k - 1) + ((idxA ⟨i, hi'⟩).val - (k - 1)), by omega⟩ : Fin (A.card - 1)) =
              idxA ⟨i, hi'⟩ := Fin.ext (by dsimp; omega)
          change remEmb p₀ ⟨(k - 1) + ((idxA ⟨i, hi'⟩).val - (k - 1)), _⟩ = _
          rw [hq]; exact hidx_spec i hi h1
    rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective fromTriple hbij),
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hAcard]
    have hg_card : Fintype.card ({a // a ∈ K₀} ≃ Fin (k - 1)) = (k - 1).factorial := by
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hK₀card])),
        Fintype.card_coe, hK₀card]
    have hih := card_peelMatch_equiv hk anchor hanchor r A' (P.erase B₀) hP'
    rw [← Fintype.card_subtype] at hih
    rw [hg_card, hih]
    have hk_fac : k * (k - 1).factorial = k.factorial := by
      cases k with | zero => omega | succ k' => simp [Nat.factorial_succ]
    calc k * (r + 1) * ((k - 1).factorial * (r.factorial * k.factorial ^ r))
        = (r + 1) * r.factorial * (k * (k - 1).factorial * k.factorial ^ r) := by ring
      _ = (r + 1).factorial * (k.factorial ^ (r + 1)) := by
          rw [← Nat.factorial_succ, hk_fac, pow_succ']

private theorem peelPart_eq_iff_peelMatch {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) {P : Finset (Finset (Fin (k * m)))}
    (hP : IsKPart k m Finset.univ P) :
    peelPart x π = P ↔ peelMatch (peelAnchor x) (fun i ↦ (π.symm i).val) m Finset.univ P := by
  have hgen : ∀ (r j : ℕ) (Q : Finset (Finset (Fin (k * m)))),
      j + r = m → IsKPart k r (peelAlive x π j) Q →
      ((Finset.Ico j m).image (peelBlock x π) = Q ↔
        peelMatch (peelAnchor x) (fun i ↦ (π.symm i).val) r (peelAlive x π j) Q) := by
    intro r; induction r with
    | zero =>
      intro j Q hjm hQ; obtain rfl : j = m := by omega
      simp [peelMatch, Finset.card_eq_zero.mp hQ.1]
    | succ r ih =>
      intro j Q hjm hQ
      have hjlt : j < m := by omega
      have hge := k_le_peelAlive_card hk x π hjlt
      have hAne : (peelAlive x π j).Nonempty := Finset.card_pos.mp (by omega)
      set h₀ := peelAnchor x (peelAlive x π j) hAne
      rw [peelMatch, dite_eq_left_of_eq_true (eq_true hAne)]
      constructor
      · intro heq
        have hBjQ : peelBlock x π j ∈ Q :=
          heq ▸ Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hjlt⟩)
        have hh₀B : h₀ ∈ peelBlock x π j := by
          rw [peelBlock_of_le hk x π j hge]; exact Finset.mem_insert_self _ _
        refine ⟨peelBlock x π j, hBjQ, hh₀B, ?_, ?_⟩
        · have hK : (peelBlock x π j).erase h₀ =
              scanTake π ((peelAlive x π j).erase h₀) (k - 1) := by
            rw [peelBlock_of_le hk x π j hge]
            exact Finset.erase_insert fun hm ↦
              (Finset.mem_erase.mp (scanTake_subset _ _ _ hm)).1 rfl
          have hiff := (scanTake_eq_iff_lt π ((peelAlive x π j).erase h₀)
            ((peelBlock x π j).erase h₀) (by omega) (hK ▸ scanTake_subset _ _ _)
            (by rw [Finset.card_erase_of_mem hh₀B, peelBlock_card hk x π hjlt])).mp hK.symm
          intro a ha b hb; rw [Finset.mem_sdiff] at hb
          exact hiff a ha b (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h ↦ hb.2 (h ▸ hh₀B), hb.1⟩,
             fun h ↦ hb.2 (Finset.mem_of_mem_erase h)⟩)
        · rw [← peelAlive_succ hk x π hjlt]
          refine (ih (j + 1) (Q.erase (peelBlock x π j)) (by omega)
            (by rw [peelAlive_succ hk x π hjlt]; exact isKPart_erase hQ hBjQ)).mp ?_
          rw [← heq]; ext B; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_erase]
          constructor
          · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
            refine ⟨fun heqB ↦ ?_, ⟨l, ⟨by omega, hl2⟩, rfl⟩⟩
            have hdisj := peelBlock_disjoint hk x π hl2 hjlt (by omega)
            rw [heqB, disjoint_self, Finset.bot_eq_empty, ← Finset.card_eq_zero,
              peelBlock_card hk x π hjlt] at hdisj
            omega
          · rintro ⟨hneB, ⟨l, ⟨hl1, hl2⟩, rfl⟩⟩
            have : l ≠ j := fun h ↦ hneB (congrArg _ h)
            exact ⟨l, ⟨by omega, hl2⟩, rfl⟩
      · rintro ⟨B, hBQ, hh₀B, hlt, hrec⟩
        have hBA : B ⊆ peelAlive x π j := by
          rw [← hQ.2.2.2]; exact Finset.subset_biUnion_of_mem id hBQ
        have hscan : scanTake π ((peelAlive x π j).erase h₀) (k - 1) = B.erase h₀ :=
          (scanTake_eq_iff_lt π _ (B.erase h₀) (by omega) (Finset.erase_subset_erase h₀ hBA)
            (by rw [Finset.card_erase_of_mem hh₀B, hQ.2.1 B hBQ])).mpr fun a ha b hb ↦ by
              rw [Finset.mem_sdiff, Finset.mem_erase] at hb
              exact hlt a ha b (Finset.mem_sdiff.mpr
                ⟨hb.1.2, fun hbB ↦ hb.2 (Finset.mem_erase.mpr ⟨hb.1.1, hbB⟩)⟩)
        have hBeq : peelBlock x π j = B := by
          rw [peelBlock_of_le hk x π j hge, hscan, Finset.insert_erase hh₀B]
        rw [← hBeq, ← peelAlive_succ hk x π hjlt] at hrec
        have htail := (ih (j + 1) (Q.erase (peelBlock x π j)) (by omega)
          (by rw [peelAlive_succ hk x π hjlt, hBeq]; exact isKPart_erase hQ hBQ)).mpr hrec
        rw [← hBeq] at hBQ
        ext C; simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
          rcases eq_or_lt_of_le hl1 with rfl | hlt1
          · exact hBQ
          · exact Finset.mem_of_mem_erase
              (htail ▸ Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hlt1, hl2⟩))
        · intro hCQ
          by_cases hC : C = peelBlock x π j
          · exact ⟨j, ⟨le_rfl, hjlt⟩, hC.symm⟩
          · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (htail ▸ Finset.mem_erase.mpr ⟨hC, hCQ⟩)
            rw [Finset.mem_Ico] at hl; exact ⟨l, ⟨by omega, hl.2⟩, rfl⟩
  simpa only [peelPart, Nat.Ico_zero_eq_range, peelAlive_zero] using
    hgen m 0 P (Nat.zero_add m) (by simpa [peelAlive_zero] using hP)

private theorem card_peelPart_fiber {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    {P : Finset (Finset (Fin (k * m)))} (hP : IsKPart k m Finset.univ P) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦ peelPart x π = P).card =
      m.factorial * (k.factorial) ^ m := by
  classical
  have hcardU : (Finset.univ : Finset (Fin (k * m))).card = k * m := Finset.card_fin (k * m)
  let ePerm : Equiv.Perm (Fin (k * m)) ≃ ({i // i ∈ (Finset.univ : Finset (Fin (k * m)))} ≃
      Fin (Finset.univ : Finset (Fin (k * m))).card) :=
    { toFun := fun π ↦
        (Equiv.subtypeUnivEquiv Finset.mem_univ).trans (π.symm.trans (finCongr hcardU.symm))
      invFun := fun f ↦
        ((Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans
          (f.trans (finCongr hcardU.symm).symm)).symm
      left_inv := fun π ↦ by
        ext i; simp only [Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply, Equiv.symm_apply_apply]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩; simp only [Equiv.trans_apply, Equiv.symm_symm,
          Equiv.subtypeUnivEquiv_apply, Equiv.subtypeUnivEquiv_symm_apply, Equiv.apply_symm_apply] }
  have hiff : ∀ π : Equiv.Perm (Fin (k * m)), peelPart x π = P ↔
      peelMatch (peelAnchor x) (fun i ↦ if hi : i ∈ (Finset.univ : Finset (Fin (k * m))) then
        (ePerm π ⟨i, hi⟩).val else 0) m Finset.univ P := fun π ↦ by
    rw [peelPart_eq_iff_peelMatch hk x π hP]
    refine peelMatch_congr_ord (peelAnchor x) hP fun a _ b _ ↦ ?_
    simp only [dite_eq_left_of_eq_true (eq_true (Finset.mem_univ _)), ePerm, Equiv.coe_fn_mk,
      Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, finCongr_apply, Fin.val_cast]
  rw [Finset.card_bij (fun π _ ↦ ePerm π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff π).mp (Finset.mem_filter.mp hπ).2⟩)
      (fun _ _ _ _ heq ↦ ePerm.injective heq)
      (fun f hf ↦ ⟨ePerm.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hiff, ePerm.apply_symm_apply]; exact (Finset.mem_filter.mp hf).2⟩,
        ePerm.apply_symm_apply f⟩)]
  exact card_peelMatch_equiv hk (peelAnchor x) (peelAnchor_mem x) m Finset.univ P hP

/-- Exact law equivalence between the peeled 2-core sizes `(m - peelStopTime x π,
peelStopHeavyVerts x π)` under uniform `(x, π)` and the multigraph 2-core sizes
`((tupleTwoCoreLeft g).card, (tupleTwoCoreRight g).card)` under uniform
`g : Fin m → Fin k → Fin n`. -/
theorem peel_core_prob_eq_tuple_core_prob
    {m n k : ℕ} (hk : 3 ≤ k) (hn : 0 < n) (Q : ℕ → ℕ → Prop) [DecidableRel Q] :
    ((Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      Q (m - peelStopTime p.1 p.2) (peelStopHeavyVerts p.1 p.2)).card : ℝ) /
      (((n : ℝ) ^ (k * m)) * ((k * m).factorial : ℝ)) =
    ((Finset.univ.filter fun g : Fin m → Fin k → Fin n ↦
      Q (tupleTwoCoreLeft g).card (tupleTwoCoreRight g).card).card : ℝ) /
      ((n : ℝ) ^ (m * k)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hfiber_sum : ∀ {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (S : Finset β)
      (P : α → Prop) [DecidablePred P], (∀ a, P a ↔ f a ∈ S) →
      (Finset.univ.filter P).card = ∑ b ∈ S, (Finset.univ.filter fun a ↦ f a = b).card := by
    intro α β _ _ f S P _ hiff
    rw [← Finset.card_biUnion fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
    congr 1; ext a; simp [hiff]
  have hfixed_x : ∀ x : Fin (k * m) → Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦
        Q (m - peelStopTime x π) (peelStopHeavyVerts x π)).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (k * m)) ↦
        Q (tupleTwoCoreLeft (tupleOfPerm x τ)).card
          (tupleTwoCoreRight (tupleOfPerm x τ)).card).card := by
    intro x
    set KParts := (Finset.univ : Finset (Finset (Finset (Fin (k * m))))).filter
      fun P ↦ IsKPart k m Finset.univ P ∧ Q (partCoreLeft x P).card (partCoreRight x P).card
    rw [hfiber_sum (peelPart x) KParts _ fun π ↦ by
          obtain ⟨h1, h2⟩ := peel_core_eq_partCore_peelPart hk2 x π
          simp [KParts, isKPart_peelPart hk2 x π, h1, h2],
        hfiber_sum stdPart KParts _ fun τ ↦ by
          obtain ⟨h1, h2⟩ := tupleCore_card_eq_partCore_stdPart hk1 x τ
          simp [KParts, isKPart_stdPart hk1 τ, h1, h2]]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPk := (Finset.mem_filter.mp hP).2.1
    rw [card_peelPart_fiber hk2 x hPk, card_stdPart_fiber hk1 hPk]
  have hnum : (Finset.univ.filter fun p : (Fin (k * m) → Fin n) × Equiv.Perm (Fin (k * m)) ↦
      Q (m - peelStopTime p.1 p.2) (peelStopHeavyVerts p.1 p.2)).card =
      (k * m).factorial * (Finset.univ.filter fun g : Fin m → Fin k → Fin n ↦
        Q (tupleTwoCoreLeft g).card (tupleTwoCoreRight g).card).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h1 : ∀ x : Fin (k * m) → Fin n,
        (∑ π : Equiv.Perm (Fin (k * m)),
          if Q (m - peelStopTime x π) (peelStopHeavyVerts x π) then 1 else 0) =
        ∑ τ : Equiv.Perm (Fin (k * m)),
          if Q (tupleTwoCoreLeft (tupleOfPerm x τ)).card
            (tupleTwoCoreRight (tupleOfPerm x τ)).card
          then 1 else 0 := fun x ↦ by simpa only [← Finset.card_filter] using hfixed_x x
    simp_rw [h1]; rw [Finset.sum_comm]
    have hconst : ∀ τ : Equiv.Perm (Fin (k * m)),
        (∑ x : Fin (k * m) → Fin n,
          if Q (tupleTwoCoreLeft (tupleOfPerm x τ)).card
            (tupleTwoCoreRight (tupleOfPerm x τ)).card
          then 1 else 0) =
        (Finset.univ.filter fun g : Fin m → Fin k → Fin n ↦
          Q (tupleTwoCoreLeft g).card (tupleTwoCoreRight g).card).card := fun τ ↦ by
      rw [Finset.card_filter]
      exact Fintype.sum_equiv
        { toFun := fun x ↦ tupleOfPerm x τ
          invFun := fun g i ↦
            g ((prodEquiv m k).symm (τ.symm i)).1 ((prodEquiv m k).symm (τ.symm i)).2
          left_inv := fun x ↦ by ext i; simp [tupleOfPerm]
          right_inv := fun g ↦ by ext u r; simp [tupleOfPerm] } _ _ fun _ ↦ rfl
    simp [hconst, Fintype.card_perm]
  rw [hnum, Nat.cast_mul, Nat.mul_comm k m]
  have hfac_ne : (((m * k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ^ (m * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  field_simp

end SimpleGraph
