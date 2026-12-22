module

public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Pairing
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Row-Template and Slot-Pinching Gadget for Longest Common Subsequence

Bodlaender, Downey, Fellows, and Wareham (1995) construct reductions into `LongestCommonSubsequence`
parameterized by the number of input strings by combining forward/reverse row-template strings with
forward/reverse slot-pinching strings. Under standard Lean axioms, we formalize a self-contained,
reusable `2 * M + 2`-string `LCS` gadget `pinchedLCS` over `2 * M + R` rows:

* `2` global template strings (`aFwd`, `aRev`) force any common subsequence of length `2 * M + R` to
  select exactly one symbol `Nat.pair row (ch row)` from each row `0 ≤ row < 2 * M + R`.
* `2 * M` slot strings (`m < M`, forward and reverse over candidate choices `u < slotCount m`) pinch
  header row `m` and footer row `M + R + m` to the same choice `u_m` and enforce compatibility
  `compat m u_m row (ch row) = true` on every intermediate row `m < row < M + R` (covering both
  later slots `m < m' < M` and all `R` body rows `M ≤ row < M + R`).

## Main definitions

* `PaperLib.Complexity.pinchedRowCount`: option count in row `row < 2 * M + R`.
* `PaperLib.Complexity.pinchedAllowed`: Boolean filter of values permitted in row `row` inside
  candidate block `(m, u)`.
* `PaperLib.Complexity.pinchedBlock`: candidate block `D(m, u)` across all `2 * M + R` rows.
* `PaperLib.Complexity.pinchedLCS`: `LCSInstance` with `2 * M + 2` strings and target length
  `2 * M + R`.

## Main results

* `PaperLib.Complexity.pinchedLCS_strings_length`: `(pinchedLCS ...).strings.length = 2 * M + 2`.
* `PaperLib.Complexity.pinchedLCS_mem_iff`: exact equivalence between common subsequences of length
  at least `2 * M + R` and slot/body choice functions satisfying all pairwise slot and slot-to-body
  compatibility constraints.
* `PaperLib.Complexity.computableInPolyTime_pinchedLCS`: polynomial-time computability of
  `pinchedLCS` from unary row/option bounds and a polynomial-time compatibility predicate.

## References

* H. L. Bodlaender, R. G. Downey, M. R. Fellows, and H. T. Wareham, *The parameterized complexity
  of sequence alignment and consensus*, Theoretical Computer Science 147(1–2):31–54, 1995,
  `doi:10.1016/0304-3975(94)00251-D`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open scoped List

private theorem nat_pair_strictMono_right (r : ℕ) {v₁ v₂ : ℕ} (h : v₁ < v₂) :
    Nat.pair r v₁ < Nat.pair r v₂ := by
  simp only [Nat.pair]
  split_ifs with h1 h2 h2
  · have : v₁ * v₁ < v₂ * v₂ := Nat.mul_lt_mul_of_lt_of_le (by omega) h.le (by omega)
    omega
  · omega
  · have hrv₂ : r + 1 ≤ v₂ := h2
    have hsq : (r + 1) * (r + 1) ≤ v₂ * v₂ := Nat.mul_le_mul hrv₂ hrv₂
    have : r * r + r + v₁ < (r + 1) * (r + 1) + r := by
      calc r * r + r + v₁ ≤ r * r + r + r := by omega
        _ < (r + 1) * (r + 1) + r := by ring_nf; omega
    omega
  · omega

/-- Number of options in row `row < 2 * M + R` of a pinched `LCS` gadget. -/
def pinchedRowCount (M R : ℕ) (slotCount bodyCount : ℕ → ℕ) (row : ℕ) : ℕ :=
  if row < M then slotCount row
  else if row < M + R then bodyCount (row - M)
  else slotCount (row - (M + R))

/-- Allowed values in row `row` inside block `(m, u)` of a pinched `LCS` gadget. -/
def pinchedAllowed (M R : ℕ) (compat : ℕ → ℕ → ℕ → ℕ → Bool) (m u row val : ℕ) : Bool :=
  if row == m || row == M + R + m then val == u
  else if decide (row < m) || decide (M + R ≤ row) then true
  else compat m u row val

/-- One candidate block `D(m, u)` across all `2 * M + R` rows. -/
def pinchedBlock (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) (m u : ℕ) : List ℕ :=
  (List.range (M + R + M)).flatMap fun row ↦
    ((List.range (pinchedRowCount M R slotCount bodyCount row)).filter
      (pinchedAllowed M R compat m u row)).map (Nat.pair row)

/-- **Pinched `LCS` gadget**: `2` template strings forcing one choice per row plus `2 * M`
forward/reverse slot strings pinching header `m` and footer `m` to the same choice `u_m` and
enforcing `compat m u_m` on all intermediate rows `m < row < M + R`. -/
def pinchedLCS (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) : LCSInstance :=
  let L := M + R + M
  let rc := pinchedRowCount M R slotCount bodyCount
  let aFwd := (List.range L).flatMap fun row ↦ (List.range (rc row)).map (Nat.pair row)
  let aRev := (List.range L).flatMap fun row ↦ (List.range (rc row)).reverse.map (Nat.pair row)
  let slotPairs := (List.range M).flatMap fun m ↦
    [(List.range (slotCount m)).flatMap (pinchedBlock M R slotCount bodyCount compat m),
     (List.range (slotCount m)).reverse.flatMap (pinchedBlock M R slotCount bodyCount compat m)]
  ⟨aFwd :: aRev :: slotPairs, L⟩

/-- Number of strings in `pinchedLCS` is `2 * M + 2`. -/
@[simp]
theorem pinchedLCS_strings_length (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) :
    (pinchedLCS M R slotCount bodyCount compat).strings.length = 2 * M + 2 := by
  have hflat : ∀ l : List ℕ, ∀ f g : ℕ → List ℕ,
      (l.flatMap fun m ↦ [f m, g m]).length = 2 * l.length := by
    intro l f g
    induction l with
    | nil => simp
    | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
  simp only [pinchedLCS, List.length_cons, hflat, List.length_range]

private theorem sublist_of_singleton_mem {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    [x] <+ l :=
  List.singleton_sublist.2 hx

private theorem map_sublist_flatMap {α β : Type*} {l : List α} {f : α → β} {g : α → List β}
    (h : ∀ a ∈ l, f a ∈ g a) : l.map f <+ l.flatMap g := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons, List.flatMap_cons, ← List.singleton_append]
    exact (sublist_of_singleton_mem (h a List.mem_cons_self)).append
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem length_le_one_of_inc_dec {s : List ℕ}
    (hinc : s.Pairwise (· < ·)) (hdec : s.Pairwise (· > ·)) : s.length ≤ 1 := by
  rcases s with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp
  · simp
  · simp only [List.pairwise_cons] at hinc hdec
    have h1 : x < y := hinc.1 y List.mem_cons_self
    have h2 : x > y := hdec.1 y List.mem_cons_self
    omega

private theorem append_eq_of_unpair_split {s₁ s₂ t₁ t₂ : List ℕ} {L : ℕ}
    (hs₁ : ∀ x ∈ s₁, (Nat.unpair x).1 < L) (hs₂ : ∀ x ∈ s₂, (Nat.unpair x).1 = L)
    (ht₁ : ∀ x ∈ t₁, (Nat.unpair x).1 < L) (ht₂ : ∀ x ∈ t₂, (Nat.unpair x).1 = L)
    (heq : s₁ ++ s₂ = t₁ ++ t₂) : s₁ = t₁ ∧ s₂ = t₂ := by
  have hlen : s₁.length = t₁.length := by
    rcases lt_trichotomy s₁.length t₁.length with hlt | heql | hgt
    · exfalso
      have hidx : s₁.length < (s₁ ++ s₂).length := by
        rw [heq, List.length_append]; omega
      have hs₂_pos : 0 < s₂.length := by rw [List.length_append] at hidx; omega
      have hx_lhs : (s₁ ++ s₂)[s₁.length]'hidx = s₂[0]'hs₂_pos := by
        simp [List.getElem_append_right le_rfl]
      have hx_rhs : (t₁ ++ t₂)[s₁.length]'(heq ▸ hidx) = t₁[s₁.length]'hlt := by
        simp [List.getElem_append_left hlt]
      have hv_eq : s₂[0]'hs₂_pos = t₁[s₁.length]'hlt := by
        rw [← hx_lhs, ← hx_rhs]; congr 1
      have hL1 := hs₂ _ (List.getElem_mem hs₂_pos)
      have hL2 := ht₁ _ (List.getElem_mem hlt)
      rw [hv_eq] at hL1
      omega
    · exact heql
    · exfalso
      have hidx : t₁.length < (t₁ ++ t₂).length := by
        rw [← heq, List.length_append]; omega
      have ht₂_pos : 0 < t₂.length := by rw [List.length_append] at hidx; omega
      have hx_rhs : (t₁ ++ t₂)[t₁.length]'hidx = t₂[0]'ht₂_pos := by
        simp [List.getElem_append_right le_rfl]
      have hx_lhs : (s₁ ++ s₂)[t₁.length]'(heq.symm ▸ hidx) = s₁[t₁.length]'hgt := by
        simp [List.getElem_append_left hgt]
      have hv_eq : t₂[0]'ht₂_pos = s₁[t₁.length]'hgt := by
        rw [← hx_rhs, ← hx_lhs]; congr 1; exact heq.symm
      have hL1 := ht₂ _ (List.getElem_mem ht₂_pos)
      have hL2 := hs₁ _ (List.getElem_mem hgt)
      rw [hv_eq] at hL1
      omega
  exact List.append_inj heq hlen

private theorem template_fwd_rev_spec (rc : ℕ → ℕ) :
    ∀ (L : ℕ) {s : List ℕ},
      s <+ (List.range L).flatMap (fun i ↦ (List.range (rc i)).map (Nat.pair i)) →
      s <+ (List.range L).flatMap (fun i ↦ (List.range (rc i)).reverse.map (Nat.pair i)) →
      s.length ≤ L ∧
        (L ≤ s.length → ∃ ch : ℕ → ℕ, (∀ i < L, ch i < rc i) ∧
          s = (List.range L).map fun i ↦ Nat.pair i (ch i)) := by
  intro L
  induction L with
  | zero =>
    intro s hfwd _
    simp only [List.range_zero, List.flatMap_nil, List.sublist_nil] at hfwd
    subst hfwd
    exact ⟨le_rfl, fun _ ↦ ⟨fun _ ↦ 0, fun _ h ↦ by simp at h, rfl⟩⟩
  | succ L ih =>
    intro s hfwd hrev
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hfwd hrev
    obtain ⟨s₁, s₂, hs, hs₁_f, hs₂_f⟩ := List.sublist_append_iff.1 hfwd
    obtain ⟨t₁, t₂, ht, ht₁_r, ht₂_r⟩ := List.sublist_append_iff.1 hrev
    have hunp_pre_f : ∀ x ∈ s₁, (Nat.unpair x).1 < L := by
      intro x hx
      have hmem := hs₁_f.subset hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      obtain ⟨i, hi, v, -, rfl⟩ := hmem
      simpa using hi
    have hunp_last_f : ∀ x ∈ s₂, (Nat.unpair x).1 = L := by
      intro x hx
      have hmem := hs₂_f.subset hx
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨v, -, rfl⟩ := hmem
      simp
    have hunp_pre_r : ∀ x ∈ t₁, (Nat.unpair x).1 < L := by
      intro x hx
      have hmem := ht₁_r.subset hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse] at hmem
      obtain ⟨i, hi, v, -, rfl⟩ := hmem
      simpa using hi
    have hunp_last_r : ∀ x ∈ t₂, (Nat.unpair x).1 = L := by
      intro x hx
      have hmem := ht₂_r.subset hx
      simp only [List.mem_map, List.mem_reverse, List.mem_range] at hmem
      obtain ⟨v, -, rfl⟩ := hmem
      simp
    obtain ⟨rfl, rfl⟩ := append_eq_of_unpair_split hunp_pre_f hunp_last_f hunp_pre_r hunp_last_r
      (hs.symm.trans ht)
    obtain ⟨hlen₁, hch₁⟩ := ih hs₁_f ht₁_r
    have hinc₂ : s₂.Pairwise (· < ·) := by
      have hp : ((List.range (rc L)).map (Nat.pair L)).Pairwise (· < ·) :=
        List.pairwise_map.2 (List.pairwise_lt_range.imp fun h ↦ nat_pair_strictMono_right L h)
      exact hp.sublist hs₂_f
    have hdec₂ : s₂.Pairwise (· > ·) := by
      have hp_rev : (List.range (rc L)).reverse.Pairwise (· > ·) :=
        List.pairwise_reverse.2 (List.pairwise_lt_range.imp fun h ↦ h)
      have hp : ((List.range (rc L)).reverse.map (Nat.pair L)).Pairwise (· > ·) :=
        List.pairwise_map.2 (hp_rev.imp fun h ↦ nat_pair_strictMono_right L h)
      exact hp.sublist ht₂_r
    have hlen₂ : s₂.length ≤ 1 := length_le_one_of_inc_dec hinc₂ hdec₂
    have htot : s.length ≤ L + 1 := by
      subst hs; rw [List.length_append]; omega
    refine ⟨htot, fun hge ↦ ?_⟩
    subst hs
    rw [List.length_append] at hge
    have hs₁_eq : s₁.length = L := by omega
    have hs₂_eq : s₂.length = 1 := by omega
    obtain ⟨ch₀, hch₀_lt, hs₁_map⟩ := hch₁ hs₁_eq.ge
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hs₂_eq
    have hx_mem : x ∈ (List.range (rc L)).map (Nat.pair L) := hs₂_f.subset List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx_mem
    have hv_lt : v < rc L := List.mem_range.1 hv
    let ch (i : ℕ) : ℕ := if i = L then v else ch₀ i
    refine ⟨ch, fun i hi ↦ ?_, ?_⟩
    · dsimp only [ch]
      split_ifs with hiL
      · subst hiL; exact hv_lt
      · exact hch₀_lt i (by omega)
    · rw [List.range_succ, List.map_append, List.map_singleton]
      have hmap_eq : (List.range L).map (fun i ↦ Nat.pair i (ch i)) =
          (List.range L).map (fun i ↦ Nat.pair i (ch₀ i)) := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hne : i ≠ L := Nat.ne_of_lt (List.mem_range.1 hi)
        simp [ch, hne]
      rw [hmap_eq, ← hs₁_map]
      simp [ch]

private theorem mem_pinchedBlock_iff {M R : ℕ} {slotCount bodyCount : ℕ → ℕ}
    {compat : ℕ → ℕ → ℕ → ℕ → Bool} {m u row val : ℕ} :
    Nat.pair row val ∈ pinchedBlock M R slotCount bodyCount compat m u ↔
      row < M + R + M ∧ val < pinchedRowCount M R slotCount bodyCount row ∧
        pinchedAllowed M R compat m u row val = true := by
  simp only [pinchedBlock, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Nat.pair_eq_pair]
  constructor
  · rintro ⟨r', hr', v', ⟨hv', hall⟩, rfl, rfl⟩
    exact ⟨hr', hv', hall⟩
  · rintro ⟨hr, hv, hall⟩
    exact ⟨row, hr, val, ⟨hv, hall⟩, rfl, rfl⟩

private theorem mem_mid_of_three_sublist {α : Type*} {a b c : α} {pre mid post : List α}
    (ha : a ∉ pre) (hc : c ∉ post) (hsub : [a, b, c] <+ pre ++ mid ++ post) :
    b ∈ mid := by
  rw [List.append_assoc] at hsub
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := List.sublist_append_iff.1 hsub
  rcases w₁ with _ | ⟨x, w₁'⟩
  · simp only [List.nil_append] at hw
    subst hw
    obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ := List.sublist_append_iff.1 hw₂
    rcases z₁ with _ | ⟨y₁, _ | ⟨y₂, z₁'⟩⟩
    · simp only [List.nil_append] at hz
      subst hz
      exact absurd (hz₂.subset (by simp)) hc
    · simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact absurd (hz₂.subset (by simp)) hc
    · simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, rfl, _⟩ := hz
      exact hz₁.subset (by simp)
  · simp only [List.cons_append, List.cons.injEq] at hw
    obtain ⟨rfl, _⟩ := hw
    exact absurd (hw₁.subset (by simp)) ha

private theorem two_sublist_flatMap_order {α : Type*} {a c : α} {F : ℕ → List α} {l : List ℕ}
    (hsub : [a, c] <+ l.flatMap F) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i ≤ j ∧ a ∈ F l[i] ∧ c ∈ F l[j] := by
  induction l with
  | nil => simp at hsub
  | cons u us ih =>
    rw [List.flatMap_cons] at hsub
    obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := List.sublist_append_iff.1 hsub
    rcases w₁ with _ | ⟨x, _ | ⟨y, w₁'⟩⟩
    · simp only [List.nil_append] at hw
      subst hw
      obtain ⟨i, j, hi, hj, hij, ha, hc⟩ := ih hw₂
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
        Nat.succ_le_succ hij, by simpa using ha, by simpa using hc⟩
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have ha_mem : a ∈ F u := hw₁.subset List.mem_cons_self
      have hc_mem : c ∈ us.flatMap F := hw₂.subset List.mem_cons_self
      obtain ⟨v, hv, hc_v⟩ := List.mem_flatMap.1 hc_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_le _,
        by simpa using ha_mem, by simpa using hc_v⟩
    · simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl, -⟩ := hw
      have ha_mem : a ∈ F u := hw₁.subset List.mem_cons_self
      have hc_mem : c ∈ F u := hw₁.subset (List.mem_cons_of_mem a List.mem_cons_self)
      exact ⟨0, 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, le_rfl,
        by simpa using ha_mem, by simpa using hc_mem⟩

private theorem mem_drop_range_iff {k L x : ℕ} :
    x ∈ (List.range L).drop k ↔ k ≤ x ∧ x < L := by
  constructor
  · intro hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop, List.length_range] at hidx
    rw [List.getElem_drop, List.getElem_range]
    omega
  · rintro ⟨hkx, hxL⟩
    have hidx : x - k < ((List.range L).drop k).length := by
      simp only [List.length_drop, List.length_range]; omega
    have heq : ((List.range L).drop k)[x - k]'hidx = x := by
      rw [List.getElem_drop, List.getElem_range]; omega
    exact heq ▸ List.getElem_mem hidx

private theorem sublist_map_two {L i j : ℕ} (hij : i < j) (hj : j < L) (f : ℕ → ℕ) :
    [f i, f j] <+ (List.range L).map f := by
  have hsub : [i, j] <+ List.range L := by
    have hsplit : List.take (i + 1) (List.range L) ++ List.drop (i + 1) (List.range L) =
        List.range L := List.take_append_drop _ _
    have h1 : [i] <+ List.take (i + 1) (List.range L) := by
      have hi : i < (List.range L).length := by simp only [List.length_range]; omega
      rw [List.take_succ_eq_append_getElem hi, List.getElem_range]
      exact List.sublist_append_right _ _
    have h2 : [j] <+ List.drop (i + 1) (List.range L) :=
      sublist_of_singleton_mem (mem_drop_range_iff.2 ⟨by omega, hj⟩)
    have hcomb := h1.append h2
    rwa [hsplit] at hcomb
  simpa using hsub.map f

private theorem sublist_map_three {L i q j : ℕ} (hiq : i < q) (hqj : q < j) (hj : j < L)
    (f : ℕ → ℕ) : [f i, f q, f j] <+ (List.range L).map f := by
  have hsub : [i, q, j] <+ List.range L := by
    have hsplit : List.take (q + 1) (List.range L) ++ List.drop (q + 1) (List.range L) =
        List.range L := List.take_append_drop _ _
    have h12 : [i, q] <+ List.take (q + 1) (List.range L) := by
      rw [List.take_range, min_eq_left (by omega)]
      simpa using sublist_map_two hiq (Nat.lt_succ_self q) id
    have h3 : [j] <+ List.drop (q + 1) (List.range L) :=
      sublist_of_singleton_mem (mem_drop_range_iff.2 ⟨by omega, hj⟩)
    have hcomb : ([i, q] ++ [j]) <+ List.take (q + 1) (List.range L) ++
        List.drop (q + 1) (List.range L) := h12.append h3
    rwa [hsplit] at hcomb
  simpa using hsub.map f

/-- **Exact characterization of `pinchedLCS`**. -/
theorem pinchedLCS_mem_iff (M R : ℕ) (slotCount bodyCount : ℕ → ℕ)
    (compat : ℕ → ℕ → ℕ → ℕ → Bool) :
    pinchedLCS M R slotCount bodyCount compat ∈ LongestCommonSubsequence ↔
      ∃ (uChoice bChoice : ℕ → ℕ),
        (∀ m < M, uChoice m < slotCount m) ∧
        (∀ r < R, bChoice r < bodyCount r) ∧
        (∀ m₁ < M, ∀ m₂ < M, m₁ < m₂ → compat m₁ (uChoice m₁) m₂ (uChoice m₂) = true) ∧
        (∀ m < M, ∀ r < R, compat m (uChoice m) (M + r) (bChoice r) = true) := by
  set L := M + R + M
  have hL_eq : L = M + R + M := rfl
  set rc := pinchedRowCount M R slotCount bodyCount
  rw [mem_LongestCommonSubsequence_iff]
  constructor
  · rintro ⟨s, hslen, hall⟩
    have haFwd : s <+ (List.range L).flatMap fun row ↦ (List.range (rc row)).map (Nat.pair row) :=
      hall _ (by simp [pinchedLCS, L, rc])
    have haRev : s <+ (List.range L).flatMap fun row ↦
        (List.range (rc row)).reverse.map (Nat.pair row) :=
      hall _ (by simp [pinchedLCS, L, rc])
    have hslen' : L ≤ s.length := by simpa [pinchedLCS, L] using hslen
    obtain ⟨-, hch_ex⟩ := template_fwd_rev_spec rc L haFwd haRev
    obtain ⟨ch, hch_lt, rfl⟩ := hch_ex hslen'
    have hu_lt : ∀ m < M, ch m < slotCount m := by
      intro m hm
      simpa [rc, pinchedRowCount, hm] using hch_lt m (by omega)
    have hb_lt : ∀ r < R, ch (M + r) < bodyCount r := by
      intro r hr
      have h1 : ¬M + r < M := by omega
      have h2 : M + r < M + R := by omega
      simpa [rc, pinchedRowCount, h1, h2] using hch_lt (M + r) (by omega)
    have hpinch : ∀ m < M, ∀ q, m < q → q < M + R → compat m (ch m) q (ch q) = true := by
      intro m hm q hmq hq_mr
      let blk := pinchedBlock M R slotCount bodyCount compat m
      have hCfwd : ((List.range L).map fun i ↦ Nat.pair i (ch i)) <+
          (List.range (slotCount m)).flatMap blk := by
        refine hall _ ?_
        simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr (Or.inr ⟨m, hm, Or.inl rfl⟩)
      have hCrev : ((List.range L).map fun i ↦ Nat.pair i (ch i)) <+
          (List.range (slotCount m)).reverse.flatMap blk := by
        refine hall _ ?_
        simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range]
        exact Or.inr (Or.inr ⟨m, hm, Or.inr (Or.inl rfl)⟩)
      have h2_sub : [Nat.pair m (ch m), Nat.pair (M + R + m) (ch (M + R + m))] <+
          (List.range L).map fun i ↦ Nat.pair i (ch i) :=
        sublist_map_two (L := L) (by omega) (by omega) (fun i ↦ Nat.pair i (ch i))
      have hle_fwd : ch m ≤ ch (M + R + m) := by
        obtain ⟨i, j, hi, hj, hij, hmi, hmj⟩ := two_sublist_flatMap_order (h2_sub.trans hCfwd)
        simp only [List.length_range] at hi hj
        simp only [List.getElem_range] at hmi hmj
        have hi_eq : ch m = i := by
          have := (mem_pinchedBlock_iff.1 hmi).2.2
          simpa [pinchedAllowed] using this
        have hj_eq : ch (M + R + m) = j := by
          have := (mem_pinchedBlock_iff.1 hmj).2.2
          simpa [pinchedAllowed] using this
        omega
      have hle_rev : ch (M + R + m) ≤ ch m := by
        obtain ⟨i, j, hi, hj, hij, hmi, hmj⟩ := two_sublist_flatMap_order (h2_sub.trans hCrev)
        simp only [List.length_reverse, List.length_range] at hi hj
        simp only [List.getElem_reverse, List.length_range, List.getElem_range] at hmi hmj
        have hi_eq : ch m = slotCount m - 1 - i := by
          have := (mem_pinchedBlock_iff.1 hmi).2.2
          simpa [pinchedAllowed] using this
        have hj_eq : ch (M + R + m) = slotCount m - 1 - j := by
          have := (mem_pinchedBlock_iff.1 hmj).2.2
          simpa [pinchedAllowed] using this
        omega
      have heq_ftr : ch (M + R + m) = ch m := le_antisymm hle_rev hle_fwd
      set u := ch m
      have hu_m : u < slotCount m := hu_lt m hm
      have hrange_split : List.range (slotCount m) =
          List.range u ++ [u] ++ (List.range (slotCount m)).drop (u + 1) := by
        have h1 := (List.take_append_drop (u + 1) (List.range (slotCount m))).symm
        have hu_len : u < (List.range (slotCount m)).length := by simp [hu_m]
        rw [List.take_succ_eq_append_getElem hu_len, List.getElem_range,
          List.take_range, min_eq_left (by omega)] at h1
        exact h1
      have h3_sub : [Nat.pair m u, Nat.pair q (ch q), Nat.pair (M + R + m) u] <+
          (List.range (slotCount m)).flatMap blk := by
        have h3 := sublist_map_three (L := L) (j := M + R + m) hmq (by omega) (by omega)
          (fun i ↦ Nat.pair i (ch i))
        rw [heq_ftr] at h3
        exact h3.trans hCfwd
      rw [hrange_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at h3_sub
      have hnot_pre : Nat.pair m u ∉ (List.range u).flatMap blk := by
        intro hmem
        obtain ⟨u', hu', hblk⟩ := List.mem_flatMap.1 hmem
        have hu'_lt : u' < u := List.mem_range.1 hu'
        have hall_u' := (mem_pinchedBlock_iff.1 hblk).2.2
        have : u = u' := by simpa [pinchedAllowed] using hall_u'
        omega
      have hnot_post : Nat.pair (M + R + m) u ∉
          ((List.range (slotCount m)).drop (u + 1)).flatMap blk := by
        intro hmem
        obtain ⟨u', hu', hblk⟩ := List.mem_flatMap.1 hmem
        have hu'_ge := (mem_drop_range_iff.1 hu').1
        have hall_u' := (mem_pinchedBlock_iff.1 hblk).2.2
        have : u = u' := by simpa [pinchedAllowed] using hall_u'
        omega
      have hmid := mem_mid_of_three_sublist hnot_pre hnot_post h3_sub
      have hall_q := (mem_pinchedBlock_iff.1 hmid).2.2
      have hne1 : ¬(q = m) := by omega
      have hne2 : ¬(q = M + R + m) := by omega
      have hnot1 : ¬(q < m) := by omega
      have hnot2 : ¬(M + R ≤ q) := by omega
      simpa [pinchedAllowed, hne1, hne2, hnot1, hnot2] using hall_q
    refine ⟨ch, fun r ↦ ch (M + r), hu_lt, hb_lt, ?_, ?_⟩
    · intro m₁ hm₁ m₂ hm₂ hm₁₂
      exact hpinch m₁ hm₁ m₂ hm₁₂ (by omega)
    · intro m hm r hr
      exact hpinch m hm (M + r) (by omega) (by omega)
  · rintro ⟨uChoice, bChoice, hu, hb, hcompat_slots, hcompat_body⟩
    let ch (row : ℕ) : ℕ :=
      if row < M then uChoice row
      else if row < M + R then bChoice (row - M)
      else uChoice (row - (M + R))
    have hch_rc : ∀ row < L, ch row < rc row := by
      intro row hrow
      dsimp only [ch, rc, pinchedRowCount]
      split_ifs with h1 h2
      · exact hu row h1
      · exact hb (row - M) (by omega)
      · exact hu (row - (M + R)) (by omega)
    let s := (List.range L).map fun row ↦ Nat.pair row (ch row)
    refine ⟨s, by simp [s, pinchedLCS, L], fun t ht ↦ ?_⟩
    simp only [pinchedLCS, List.mem_cons, List.mem_flatMap, List.mem_range] at ht
    rcases ht with rfl | rfl | ⟨m, hm, hm_str⟩
    · refine map_sublist_flatMap fun row hrow ↦ ?_
      exact List.mem_map_of_mem (List.mem_range.2 (hch_rc row (List.mem_range.1 hrow)))
    · refine map_sublist_flatMap fun row hrow ↦ ?_
      exact List.mem_map_of_mem
        (List.mem_reverse.2 (List.mem_range.2 (hch_rc row (List.mem_range.1 hrow))))
    · have hs_blk : s <+ pinchedBlock M R slotCount bodyCount compat m (uChoice m) := by
        refine map_sublist_flatMap fun row hrow ↦ ?_
        have hrow_lt : row < L := List.mem_range.1 hrow
        refine List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (hch_rc row hrow_lt), ?_⟩)
        unfold pinchedAllowed
        by_cases heq1 : row = m
        · subst heq1
          simp [ch, hm]
        · by_cases heq2 : row = M + R + m
          · subst heq2
            have h1 : ¬M + R + m < M := by omega
            have h2 : ¬M + R + m < M + R := by omega
            have h3 : M + R + m - (M + R) = m := by omega
            simp [ch, h1, h2, h3]
          · have hhdr_f : (row == m || row == M + R + m) = false := by
              simp [beq_eq_false_iff_ne, heq1, heq2]
            simp only [hhdr_f, Bool.false_eq_true, ↓reduceIte]
            by_cases hout : row < m ∨ M + R ≤ row
            · have hout_t : (decide (row < m) || decide (M + R ≤ row)) = true := by
                rcases hout with h | h <;> simp [h]
              simp [hout_t]
            · have hout_f : (decide (row < m) || decide (M + R ≤ row)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h ↦ hout (Or.inl h), fun h ↦ hout (Or.inr h)⟩
              simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
              have hgt : m < row := by omega
              have hlt : row < M + R := by omega
              by_cases hrowM : row < M
              · simp only [ch, hrowM, ↓reduceIte]
                exact hcompat_slots m hm row hrowM hgt
              · have heq_body : row = M + (row - M) := by omega
                have hr_lt : row - M < R := by omega
                have hbody_ch : ch row = bChoice (row - M) := by
                  simp [ch, hrowM, hlt]
                rw [hbody_ch]
                nth_rw 1 [heq_body]
                exact hcompat_body m hm (row - M) hr_lt
      have hu_mem : uChoice m ∈ List.range (slotCount m) := List.mem_range.2 (hu m hm)
      have hblk_sub_flat : ∀ l : List ℕ, uChoice m ∈ l →
          pinchedBlock M R slotCount bodyCount compat m (uChoice m) <+
            l.flatMap (pinchedBlock M R slotCount bodyCount compat m) := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons x xs ih =>
          rw [List.flatMap_cons]
          rcases List.mem_cons.1 hl with rfl | hxs
          · exact List.sublist_append_left _ _
          · exact (ih hxs).trans (List.sublist_append_right _ _)
      simp only [List.not_mem_nil, or_false] at hm_str
      rcases hm_str with rfl | rfl
      · exact hs_blk.trans (hblk_sub_flat _ hu_mem)
      · exact hs_blk.trans (hblk_sub_flat _ (List.mem_reverse.2 hu_mem))

private theorem computableInPolyTime_unary_to_binNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.snd + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n

private theorem flatMap_range_getD_loc (w : List Bool) (f : Bool → List Bool) :
    (List.range w.length).flatMap (fun i ↦ f (w.getD i false)) = w.flatMap f := by
  induction w with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simpa using congrArg (f a ++ ·) ih

private theorem computableInPolyTime_frameBits_loc :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  let hf : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ [true, p.fst.getD p.snd false]) :=
    polyTime_list_cons (pconst true)
      (polyTime_list_cons (polyTime_list_getD pfst psnd) (pconst []))
  have hbody := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hf
  exact (polyTime_list_append hbody (pconst [false])).of_eq fun w ↦ by
    simp only [frameBits, id_eq]
    rw [flatMap_range_getD_loc w (fun b ↦ [true, b])]

private theorem range_reverse_eq_map (n : ℕ) :
    (List.range n).reverse = (List.range n).map fun i ↦ n - 1 - i := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_reverse, List.length_range] at hi₁
  rw [List.getElem_reverse, List.getElem_range, List.getElem_map, List.getElem_range]
  simp only [List.length_range]

private theorem encList_append_loc {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    encList enc (l₁ ++ l₂) = encList enc l₁ ++ encList enc l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]

private theorem encList_flatMap_loc {α β : Type} (enc : β ↪ List Bool) (l : List α)
    (f : α → List β) :
    encList enc (l.flatMap f) = l.flatMap fun x ↦ encList enc (f x) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, encList_append_loc, ih, List.flatMap_cons]

private theorem encodeBinaryNatList_append_loc (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  induction l₁ with
  | nil => simp [encodeBinaryNatList_def]
  | cons a l₁ ih =>
    rw [List.cons_append, encodeBinaryNatList_cons, encodeBinaryNatList_cons, ih]
    simp [List.append_assoc]

private theorem encodeBinaryNatList_flatMap_loc {α : Type*} (l : List α) (f : α → List ℕ) :
    encodeBinaryNatList (l.flatMap f) = l.flatMap fun x ↦ encodeBinaryNatList (f x) := by
  induction l with
  | nil => simp [encodeBinaryNatList_def]
  | cons a l ih =>
    rw [List.flatMap_cons, encodeBinaryNatList_append_loc, ih, List.flatMap_cons]

private theorem encodeBinaryNatList_filter_map_loc (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    encodeBinaryNatList ((l.filter p).map f) =
      l.flatMap fun v ↦ if p v then encodeBinaryNatList [f v] else [] := by
  induction l with
  | nil => simp [encodeBinaryNatList_def]
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases hp : p a
    · simp [ih]
    · simp only [↓reduceIte, List.map_cons]
      rw [show f a :: (l.filter p).map f = [f a] ++ (l.filter p).map f from rfl,
        encodeBinaryNatList_append_loc, ih]

private theorem computableInPolyTime_natPair_pt {γ αΓ : Type} [Finite αΓ] {ea : γ → List αΓ}
    {r v : γ → ℕ} (hr : ComputableInPolyTime ea unaryUnit r)
    (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBinaryNat (fun a ↦ Nat.pair (r a) (v a)) := by
  have hu : ComputableInPolyTime ea unaryUnit
      (fun a ↦ if decide (r a < v a) then v a * v a + r a else r a * r a + r a + v a) :=
    ComputableInPolyTime.ite (plt hr hv) (padd (pmul hv hv) hr)
      (padd (padd (pmul hr hr) hr) hv)
  exact (hu.comp computableInPolyTime_unary_to_binNat).of_eq fun a ↦ by
    simp [Function.comp_apply, Nat.pair]

/-- **`pinchedLCS` is computable in polynomial time** when `M`, `R`, `slotCount`, and `bodyCount`
are polynomial-time computable in unary and `compat` is polynomial-time computable. -/
theorem computableInPolyTime_pinchedLCS {γ : Type} {encIn : γ ↪ List Bool}
    {M R : γ → ℕ} {slotCount bodyCount : γ → ℕ → ℕ}
    {compat : γ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hM : ComputableInPolyTime encIn encUnary M)
    (hR : ComputableInPolyTime encIn encUnary R)
    (hslot : ComputableInPolyTime (encPair encIn encUnary) encUnary
      (fun p : γ × ℕ ↦ slotCount p.fst p.snd))
    (hbody : ComputableInPolyTime (encPair encIn encUnary) encUnary
      (fun p : γ × ℕ ↦ bodyCount p.fst p.snd))
    (hcompat : ComputableInPolyTime
      (encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encUnary) encBool
      (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦
        compat p.fst.fst.fst.fst p.fst.fst.fst.snd p.fst.fst.snd p.fst.snd p.snd)) :
    ComputableInPolyTime encIn encLCSInstance
      (fun a ↦ pinchedLCS (M a) (R a) (slotCount a) (bodyCount a) (compat a)) := by
  let eIn : γ → List Bool := encIn
  have hM' : ComputableInPolyTime eIn unaryUnit M :=
    hM.comp instHasCslibEncodingUnary.of_cslib
  have hR' : ComputableInPolyTime eIn unaryUnit R :=
    hR.comp instHasCslibEncodingUnary.of_cslib
  have hslot' : ComputableInPolyTime (encodeProdList eIn unaryUnit) unaryUnit
      (fun p : γ × ℕ ↦ slotCount p.fst p.snd) :=
    ((inferInstance : HasCslibEncoding (encodeProdList eIn unaryUnit)
      (encPair encIn encUnary)).to_cslib.comp hslot).comp instHasCslibEncodingUnary.of_cslib
  have hbody' : ComputableInPolyTime (encodeProdList eIn unaryUnit) unaryUnit
      (fun p : γ × ℕ ↦ bodyCount p.fst p.snd) :=
    ((inferInstance : HasCslibEncoding (encodeProdList eIn unaryUnit)
      (encPair encIn encUnary)).to_cslib.comp hbody).comp instHasCslibEncodingUnary.of_cslib
  let eP1 := encodeProdList eIn unaryUnit
  let eP2 := encodeProdList eP1 unaryUnit
  let eP3 := encodeProdList eP2 unaryUnit
  let eP4 := encodeProdList eP3 unaryUnit
  have hcompat' : ComputableInPolyTime eP4 encodeBool
      (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦
        compat p.fst.fst.fst.fst p.fst.fst.fst.snd p.fst.fst.snd p.fst.snd p.snd) :=
    ((inferInstance : HasCslibEncoding eP4
      (encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary)
        encUnary)).to_cslib.comp hcompat).comp instHasCslibEncodingBool.of_cslib
  have hL : ComputableInPolyTime eIn unaryUnit (fun a ↦ M a + R a + M a) :=
    padd (padd hM' hR') hM'
  have hrc : ComputableInPolyTime eP1 unaryUnit
      (fun p : γ × ℕ ↦ pinchedRowCount (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
        p.snd) := by
    let hp1 := computableInPolyTime_fst eIn unaryUnit
    let hp2 := computableInPolyTime_snd eIn unaryUnit
    have hM1 := hp1.comp hM'
    have hR1 := hp1.comp hR'
    have hb_sub := (hp1.prodMk (psub hp2 hM1)).comp hbody'
    have hs_sub := (hp1.prodMk (psub hp2 (padd hM1 hR1))).comp hslot'
    exact (ComputableInPolyTime.ite (plt hp2 hM1) hslot'
      (ComputableInPolyTime.ite (plt hp2 (padd hM1 hR1)) hb_sub hs_sub)).of_eq fun p ↦ by
        simp [pinchedRowCount]
  have haFwd : ComputableInPolyTime eIn encodeBinaryNatList
      (fun a ↦ (List.range (M a + R a + M a)).flatMap fun row ↦
        (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).map
          (Nat.pair row)) := by
    let hrow_map : ComputableInPolyTime eP1 encodeBinaryNatList
        (fun p : γ × ℕ ↦
          (List.range (pinchedRowCount (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
            p.snd)).map (Nat.pair p.snd)) :=
      computableInPolyTime_build_binNatList hrc
        (computableInPolyTime_natPair_pt
          ((computableInPolyTime_fst eP1 unaryUnit).comp (computableInPolyTime_snd eIn unaryUnit))
          (computableInPolyTime_snd eP1 unaryUnit))
    exact computableInPolyTime_build_flatMap_binNatList hL hrow_map
  have haRev : ComputableInPolyTime eIn encodeBinaryNatList
      (fun a ↦ (List.range (M a + R a + M a)).flatMap fun row ↦
        (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).reverse.map
          (Nat.pair row)) := by
    let h1 := computableInPolyTime_fst eP1 unaryUnit
    let hi := computableInPolyTime_snd eP1 unaryUnit
    let hrow_rev : ComputableInPolyTime eP1 encodeBinaryNatList
        (fun p : γ × ℕ ↦
          (List.range (pinchedRowCount (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
            p.snd)).reverse.map (Nat.pair p.snd)) :=
      (computableInPolyTime_build_binNatList hrc
        (computableInPolyTime_natPair_pt
          (h1.comp (computableInPolyTime_snd eIn unaryUnit))
          (psub (psub (h1.comp hrc) (pconst 1)) hi))).of_eq fun p ↦ by
        rw [range_reverse_eq_map, List.map_map]; rfl
    exact computableInPolyTime_build_flatMap_binNatList hL hrow_rev
  have hblk : ComputableInPolyTime eP2 encodeBinaryNatList
      (fun q : (γ × ℕ) × ℕ ↦
        pinchedBlock (M q.fst.fst) (R q.fst.fst) (slotCount q.fst.fst) (bodyCount q.fst.fst)
          (compat q.fst.fst) q.fst.snd q.snd) := by
    let hq1 := computableInPolyTime_fst eP1 unaryUnit
    let hqa := hq1.comp (computableInPolyTime_fst eIn unaryUnit)
    let hq3_q := computableInPolyTime_fst eP2 unaryUnit
    let hq3_a := hq3_q.comp hqa
    let hq3_row := computableInPolyTime_snd eP2 unaryUnit
    have hrc3 := (hq3_a.prodMk hq3_row).comp hrc
    have hrow_blk : ComputableInPolyTime eP3 encodeBinaryNatList
        (fun z : ((γ × ℕ) × ℕ) × ℕ ↦
          ((List.range (pinchedRowCount (M z.fst.fst.fst) (R z.fst.fst.fst)
            (slotCount z.fst.fst.fst) (bodyCount z.fst.fst.fst) z.snd)).filter
            (pinchedAllowed (M z.fst.fst.fst) (R z.fst.fst.fst) (compat z.fst.fst.fst)
              z.fst.fst.snd z.fst.snd z.snd)).map (Nat.pair z.snd)) := by
      let hw_z := computableInPolyTime_fst eP3 unaryUnit
      let hw_val := computableInPolyTime_snd eP3 unaryUnit
      let hw_a := hw_z.comp hq3_a
      let hw_m := (hw_z.comp hq3_q).comp (hq1.comp (computableInPolyTime_snd eIn unaryUnit))
      let hw_u := (hw_z.comp hq3_q).comp (computableInPolyTime_snd eP1 unaryUnit)
      let hw_row := hw_z.comp hq3_row
      let hw_M := hw_a.comp hM'
      let hw_R := hw_a.comp hR'
      have hallow : ComputableInPolyTime eP4 encodeBool
          (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦
            pinchedAllowed (M w.fst.fst.fst.fst) (R w.fst.fst.fst.fst)
              (compat w.fst.fst.fst.fst) w.fst.fst.fst.snd w.fst.fst.snd w.fst.snd w.snd) :=
        (ComputableInPolyTime.ite ((peq hw_row hw_m).or (peq hw_row (padd (padd hw_M hw_R) hw_m)))
          (peq hw_val hw_u)
          (ComputableInPolyTime.ite ((plt hw_row hw_m).or (ple (padd hw_M hw_R) hw_row))
            (pconst true) hcompat')).of_eq fun w ↦ by
          have hbeq : ∀ a b : ℕ, decide (a = b) = (a == b) := fun a b ↦ by
            cases h : (a == b) <;> simp_all
          simp only [Function.comp_apply, pinchedAllowed, hbeq]
      have hsingle : ComputableInPolyTime eP4 (id : List Bool → List Bool)
          (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ encodeBinaryNatList [Nat.pair w.fst.snd w.snd]) :=
        ((computableInPolyTime_natPair_pt hw_row hw_val).comp
          computableInPolyTime_singleton_binNatList).comp
          computableInPolyTime_encodeBinaryNatList_raw
      have hchunk : ComputableInPolyTime eP4 (id : List Bool → List Bool)
          (fun w : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦
            if pinchedAllowed (M w.fst.fst.fst.fst) (R w.fst.fst.fst.fst)
                (compat w.fst.fst.fst.fst) w.fst.fst.fst.snd w.fst.fst.snd w.fst.snd w.snd then
              encodeBinaryNatList [Nat.pair w.fst.snd w.snd]
            else []) :=
        ComputableInPolyTime.ite hallow hsingle (pconst [])
      exact computableInPolyTime_of_raw (hrc3.build_flatMap_bool hchunk) fun z ↦
        (encodeBinaryNatList_filter_map_loc _ _ _).symm
    exact computableInPolyTime_build_flatMap_binNatList (hqa.comp hL) hrow_blk
  have hslotPairs : ComputableInPolyTime eIn encStringList
      (fun a ↦ (List.range (M a)).flatMap fun m ↦
        [(List.range (slotCount a m)).flatMap
            (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m),
         (List.range (slotCount a m)).reverse.flatMap
            (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m)]) := by
    have hCf : ComputableInPolyTime eP1 encodeBinaryNatList
        (fun p : γ × ℕ ↦ (List.range (slotCount p.fst p.snd)).flatMap
          (pinchedBlock (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
            (compat p.fst) p.snd)) :=
      computableInPolyTime_build_flatMap_binNatList hslot' hblk
    have hCr : ComputableInPolyTime eP1 encodeBinaryNatList
        (fun p : γ × ℕ ↦ (List.range (slotCount p.fst p.snd)).reverse.flatMap
          (pinchedBlock (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
            (compat p.fst) p.snd)) := by
      let hp := computableInPolyTime_fst eP1 unaryUnit
      let hi := computableInPolyTime_snd eP1 unaryUnit
      have hblkRev := (hp.prodMk (psub (psub (hp.comp hslot') (pconst 1)) hi)).comp hblk
      exact (computableInPolyTime_build_flatMap_binNatList hslot' hblkRev).of_eq fun p ↦ by
        rw [range_reverse_eq_map, List.flatMap_map]; rfl
    have hpairRaw : ComputableInPolyTime eP1 (id : List Bool → List Bool)
        (fun p : γ × ℕ ↦
          frameBits (encodeBinaryNatList ((List.range (slotCount p.fst p.snd)).flatMap
            (pinchedBlock (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
              (compat p.fst) p.snd))) ++
          frameBits (encodeBinaryNatList ((List.range (slotCount p.fst p.snd)).reverse.flatMap
            (pinchedBlock (M p.fst) (R p.fst) (slotCount p.fst) (bodyCount p.fst)
              (compat p.fst) p.snd)))) :=
      papp
        ((hCf.comp computableInPolyTime_encodeBinaryNatList_raw).comp
          computableInPolyTime_frameBits_loc)
        ((hCr.comp computableInPolyTime_encodeBinaryNatList_raw).comp
          computableInPolyTime_frameBits_loc)
    exact computableInPolyTime_of_raw (hM'.build_flatMap_bool hpairRaw) fun a ↦ by
      simp only [encStringList, encList_flatMap_loc, encList_cons, encList_nil, List.append_nil,
        encNatList, Function.Embedding.coeFn_mk]
  have hstrs : ComputableInPolyTime eIn encStringList
      (fun a ↦ (pinchedLCS (M a) (R a) (slotCount a) (bodyCount a) (compat a)).strings) := by
    have hraw : ComputableInPolyTime eIn (id : List Bool → List Bool)
        (fun a ↦
          frameBits (encodeBinaryNatList ((List.range (M a + R a + M a)).flatMap fun row ↦
            (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).map
              (Nat.pair row))) ++
          (frameBits (encodeBinaryNatList ((List.range (M a + R a + M a)).flatMap fun row ↦
            (List.range (pinchedRowCount (M a) (R a) (slotCount a) (bodyCount a) row)).reverse.map
              (Nat.pair row))) ++
          encStringList ((List.range (M a)).flatMap fun m ↦
            [(List.range (slotCount a m)).flatMap
                (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m),
             (List.range (slotCount a m)).reverse.flatMap
                (pinchedBlock (M a) (R a) (slotCount a) (bodyCount a) (compat a) m)]))) :=
      papp
        ((haFwd.comp computableInPolyTime_encodeBinaryNatList_raw).comp
          computableInPolyTime_frameBits_loc)
        (papp
          ((haRev.comp computableInPolyTime_encodeBinaryNatList_raw).comp
            computableInPolyTime_frameBits_loc)
          (hslotPairs.comp (computableInPolyTime_encode_raw encStringList)))
    exact computableInPolyTime_of_raw hraw fun a ↦ by
      simp only [pinchedLCS, encStringList, encList_cons, encNatList, Function.Embedding.coeFn_mk]
  exact computableInPolyTime_lcs_mk hstrs (hL.comp computableInPolyTime_unary_to_binNat)

-- Non-vacuity benchmark: `pinchedLCS` with 1 slot (`M = 1`) and 1 body row (`R = 1`).
example : pinchedLCS 1 1 (fun _ ↦ 2) (fun _ ↦ 2) (fun _ u _ v ↦ u == v) ∈
    LongestCommonSubsequence :=
  (pinchedLCS_mem_iff 1 1 _ _ _).2
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ Nat.one_lt_two, fun _ _ ↦ Nat.one_lt_two,
      fun _ hm₁ _ hm₂ hlt ↦ by omega, fun _ _ _ _ ↦ rfl⟩

end Complexity

end PaperLib
