module

public import PaperLib.Combinatorics.Ramsey.ShiftGraph
public import PaperLib.Combinatorics.Ramsey.TransitiveColoring

import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Exact Small-Arity Formulas and Tower Sharpness for Transitive Ramsey Numbers

This module establishes the exact small-arity formulas for two-color transitive hypergraph Ramsey
numbers `Finset.transitiveRamsey₂` at arities `r = 2` and `r = 3` (Fox, Pach, Sudakov, and Suk),
together with boundary and tower-height sharpness witnesses built on `Finset.tower` from
`PaperLib.Combinatorics.Ramsey.ShiftGraph`:

1. **Target lower bounds**: unconditional lower bounds `s ≤ transitiveRamsey₂ r s t` (`r ≤ t`),
   `t ≤ transitiveRamsey₂ r s t` (`r ≤ s`), and `n ≤ transitiveRamsey₂ r n n`.
2. **Exact arity-`2` Erdős–Szekeres formula**: `Finset.transitiveRamsey₂_two` proves
   `transitiveRamsey₂ 2 s t = (s - 1) * (t - 1) + 1` for `1 ≤ s` and `1 ≤ t`, combining a
   longest-monochromatic-chain pigeonhole upper bound with the `erdosSzekeresExtremalSeq` lower
   bound.
3. **Exact arity-`3` cups-and-caps formula**: `Finset.transitiveRamsey₂_three` proves
   `transitiveRamsey₂ 3 s t = Nat.choose (s + t - 4) (s - 2) + 1` for `2 ≤ s` and `2 ≤ t`,
   yielding `Finset.transitiveRamsey₂_three_self` (`transitiveRamsey₂ 3 n n ≤ 4 ^ n`).
4. **Boundary and height-`1` tower sharpness**: `Finset.not_transitiveRamsey₂_two_zero`,
   `Finset.not_transitiveRamsey₂_three_one`, and
   `Finset.not_exists_const_transitiveRamsey₂_two_le_tower_one`.

## Main declarations

- `Finset.le_transitiveRamsey₂_left`, `Finset.le_transitiveRamsey₂_right`,
  `Finset.le_transitiveRamsey₂_self`: target-cardinality lower bounds.
- `Finset.transitiveRamsey₂_two`, `Finset.transitiveRamsey₂_two_self`: exact arity-`2` formula.
- `Finset.transitiveRamsey₂_three`, `Finset.transitiveRamsey₂_three_self`: exact arity-`3` formula
  and exponential diagonal bound `4 ^ n`.
- `Finset.not_transitiveRamsey₂_two_zero`, `Finset.not_transitiveRamsey₂_three_one`,
  `Finset.not_exists_const_transitiveRamsey₂_two_le_tower_one`: boundary and height-`1` tower
  sharpness witnesses.

## References

* Marek Eliáš, Jiří Matoušek, *Higher-order Erdős–Szekeres theorems*, arXiv:1111.3824 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace Finset

/-! ### 1. Target-Cardinality Lower Bounds -/

section TargetBounds

/-- If `r ≤ t`, then `s ≤ transitiveRamsey₂ r s t` (witnessed by the constant `0`-coloring). -/
theorem le_transitiveRamsey₂_left {r s t : ℕ} (hrt : r ≤ t) :
    s ≤ transitiveRamsey₂ r s t := by
  by_contra! hlt
  have hR := isTransitiveRamsey₂_transitiveRamsey₂ r s t
  rcases isTransitiveRamsey₂_iff.mp hR (fun _ ↦ 0) (isTransitiveColoring_const r 0) with
    ⟨S, hScard, _⟩ | ⟨T, hTcard, hTmono⟩
  · have hle : S.card ≤ transitiveRamsey₂ r s t := by simpa using card_le_univ S
    omega
  · obtain ⟨e, heT, he⟩ := exists_subset_card_eq (hrt.trans_eq hTcard.symm)
    exact absurd (isUniformMono_iff.mp hTmono e he heT) (by decide)

/-- If `r ≤ s`, then `t ≤ transitiveRamsey₂ r s t`. -/
theorem le_transitiveRamsey₂_right {r s t : ℕ} (hrs : r ≤ s) :
    t ≤ transitiveRamsey₂ r s t := by
  rw [transitiveRamsey₂_comm]
  exact le_transitiveRamsey₂_left hrs

/-- Diagonal target lower bound `n ≤ transitiveRamsey₂ r n n` for all `r, n : ℕ`. -/
theorem le_transitiveRamsey₂_self (r n : ℕ) : n ≤ transitiveRamsey₂ r n n := by
  by_cases h : r ≤ n
  · exact le_transitiveRamsey₂_left h
  · rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (not_le.mp h)), min_self]

end TargetBounds

/-! ### 2. Exact Arity-2 Formula via Monochromatic Tails -/

section ArityTwo

private noncomputable def maxMonoTailLen (N : ℕ)
    (c : {e : Finset (Fin N) // e.card = 2} → Fin 2) (b : Fin 2) (v : Fin N) : ℕ :=
  sSup {k : ℕ | ∃ g : Fin (k + 1) ↪o Fin N,
    g (Fin.last k) = v ∧ IsUniformMono 2 c b (Finset.univ.map g.toEmbedding)}

private lemma bddAbove_monoTailSet (N : ℕ)
    (c : {e : Finset (Fin N) // e.card = 2} → Fin 2) (b : Fin 2) (v : Fin N) :
    BddAbove {k : ℕ | ∃ g : Fin (k + 1) ↪o Fin N,
      g (Fin.last k) = v ∧ IsUniformMono 2 c b (Finset.univ.map g.toEmbedding)} := by
  refine ⟨N, ?_⟩
  rintro k ⟨g, -, -⟩
  have hle := Fintype.card_le_of_injective g g.injective
  simp only [Fintype.card_fin] at hle
  omega

private lemma zero_mem_monoTailSet {N : ℕ}
    (c : {e : Finset (Fin N) // e.card = 2} → Fin 2) (b : Fin 2) (v : Fin N) :
    0 ∈ {k : ℕ | ∃ g : Fin (k + 1) ↪o Fin N,
      g (Fin.last k) = v ∧ IsUniformMono 2 c b (Finset.univ.map g.toEmbedding)} := by
  let g : Fin 1 ↪o Fin N :=
    ⟨⟨fun _ ↦ v, fun i j _ ↦ Fin.ext (by omega)⟩, fun {i j} ↦ by
      simp [Fin.eq_zero i, Fin.eq_zero j]⟩
  exact ⟨g, rfl, isUniformMono_of_card_lt (by simp)⟩

private lemma maxMonoTailLen_spec {N : ℕ}
    (c : {e : Finset (Fin N) // e.card = 2} → Fin 2) (b : Fin 2) (v : Fin N) :
    ∃ g : Fin (maxMonoTailLen N c b v + 1) ↪o Fin N,
      g (Fin.last (maxMonoTailLen N c b v)) = v ∧
        IsUniformMono 2 c b (Finset.univ.map g.toEmbedding) :=
  Nat.sSup_mem (⟨0, zero_mem_monoTailSet c b v⟩ :
    {k : ℕ | ∃ g : Fin (k + 1) ↪o Fin N,
      g (Fin.last k) = v ∧ IsUniformMono 2 c b (Finset.univ.map g.toEmbedding)}.Nonempty)
    (bddAbove_monoTailSet N c b v)

private lemma fin2_map_eq_pair {α : Type*} [DecidableEq α] (f : Fin 2 ↪ α) :
    Finset.univ.map f = {f 0, f 1} := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma maxMonoTailLen_lt_of_lt {N : ℕ}
    {c : {e : Finset (Fin N) // e.card = 2} → Fin 2} (hc : IsTransitiveColoring 2 c)
    {b : Fin 2} {u v : Fin N} (huv : u < v)
    (hcuv : c ⟨{u, v}, card_pair huv.ne⟩ = b) :
    maxMonoTailLen N c b u < maxMonoTailLen N c b v := by
  set k := maxMonoTailLen N c b u
  obtain ⟨g, hglast, hgmono⟩ := maxMonoTailLen_spec c b u
  have hg_lt : ∀ i : Fin (k + 1), g i < v := fun i ↦
    (g.monotone (Fin.le_last i)).trans_lt (by rw [hglast]; exact huv)
  let g'fun : Fin (k + 2) → Fin N := fun i ↦ if hi : i.val < k + 1 then g ⟨i.val, hi⟩ else v
  have hg'strict : StrictMono g'fun := by
    intro i j hij
    dsimp [g'fun]
    split_ifs with hi hj hj
    · exact g.strictMono (Fin.mk_lt_mk.mpr hij)
    · exact hg_lt ⟨i.val, hi⟩
    · exfalso; have := j.isLt; exact absurd (Fin.lt_def.mp hij) (by omega)
    · exfalso; have := i.isLt; have := j.isLt; exact absurd (Fin.lt_def.mp hij) (by omega)
  let g' : Fin (k + 2) ↪o Fin N := OrderEmbedding.ofStrictMono g'fun hg'strict
  have hg'mono : IsUniformMono 2 c b (Finset.univ.map g'.toEmbedding) := by
    refine hc.isUniformMono_of_consecutive g' b fun a ha ↦ ?_
    let f2 : Fin 2 ↪ Fin N :=
      ⟨fun t ↦ g' ⟨a + t.val, by omega⟩,
        fun i j hij ↦ Fin.ext (by have := Fin.mk.inj (g'.injective hij); omega)⟩
    change c ⟨Finset.univ.map f2, by simp⟩ = b
    by_cases ha_lt : a + 1 < k + 1
    · have hS2sub : Finset.univ.map f2 ⊆ Finset.univ.map g.toEmbedding := by
        intro x hx
        rcases mem_map.mp hx with ⟨t, -, rfl⟩
        have hlt : a + t.val < k + 1 := by omega
        refine mem_map.mpr ⟨⟨a + t.val, hlt⟩, mem_univ _, ?_⟩
        change g ⟨a + t.val, hlt⟩ = g'fun ⟨a + t.val, _⟩
        dsimp only [g'fun]; rw [dite_eq_left hlt]
      exact isUniformMono_iff.mp hgmono _ (by simp) hS2sub
    · have hak : a = k := by omega
      have hS2eq : Finset.univ.map f2 = {u, v} := by
        rw [fin2_map_eq_pair f2]
        have hf0 : f2 0 = u := by
          have hlt : a + (0 : Fin 2).val < k + 1 := by simp [hak]
          change g'fun ⟨a + (0 : Fin 2).val, _⟩ = u
          dsimp only [g'fun]; rw [dite_eq_left hlt]
          exact (congrArg g (Fin.ext (by simp [hak, Fin.last, k]))).trans hglast
        have hf1 : f2 1 = v := by
          have hnlt : ¬ a + (1 : Fin 2).val < k + 1 := by simp [hak]
          change g'fun ⟨a + (1 : Fin 2).val, _⟩ = v
          dsimp only [g'fun]; rw [dite_eq_right hnlt]
        rw [hf0, hf1]
      exact (congrArg c (Subtype.ext hS2eq)).trans hcuv
  have hlast : g' (Fin.last (k + 1)) = v := by
    change g'fun (Fin.last (k + 1)) = v
    dsimp only [g'fun]; rw [dite_eq_right (by simp)]
  have hmem : k + 1 ∈ {m : ℕ | ∃ g : Fin (m + 1) ↪o Fin N,
      g (Fin.last m) = v ∧ IsUniformMono 2 c b (Finset.univ.map g.toEmbedding)} :=
    ⟨g', hlast, hg'mono⟩
  have hle : k + 1 ≤ maxMonoTailLen N c b v := le_csSup (bddAbove_monoTailSet N c b v) hmem
  omega

private lemma transitiveRamsey₂_two_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    transitiveRamsey₂ 2 s t ≤ (s - 1) * (t - 1) + 1 := by
  set N := (s - 1) * (t - 1) + 1
  rw [transitiveRamsey₂_le_iff, isTransitiveRamsey₂_iff]
  intro c hc
  by_cases h0 : ∃ v : Fin N, s - 1 ≤ maxMonoTailLen N c 0 v
  · obtain ⟨v, hv⟩ := h0
    obtain ⟨g, -, hgmono⟩ := maxMonoTailLen_spec c 0 v
    have hcard_le : s ≤ (Finset.univ.map g.toEmbedding).card := by
      simp only [card_map, card_univ, Fintype.card_fin]; omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard_le
    exact Or.inl ⟨S, hScard, hgmono.subset hSsub⟩
  · by_cases h1 : ∃ v : Fin N, t - 1 ≤ maxMonoTailLen N c 1 v
    · obtain ⟨v, hv⟩ := h1
      obtain ⟨g, -, hgmono⟩ := maxMonoTailLen_spec c 1 v
      have hcard_le : t ≤ (Finset.univ.map g.toEmbedding).card := by
        simp only [card_map, card_univ, Fintype.card_fin]; omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard_le
      exact Or.inr ⟨T, hTcard, hgmono.subset hTsub⟩
    · push Not at h0 h1
      let φ : Fin N → Fin (s - 1) × Fin (t - 1) :=
        fun v ↦ (⟨maxMonoTailLen N c 0 v, h0 v⟩, ⟨maxMonoTailLen N c 1 v, h1 v⟩)
      have hcard_lt : Fintype.card (Fin (s - 1) × Fin (t - 1)) < Fintype.card (Fin N) := by
        simp [N]
      obtain ⟨u, v, huv_ne, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
      have heq0 : maxMonoTailLen N c 0 u = maxMonoTailLen N c 0 v := by
        simpa [φ] using congrArg (Fin.val ∘ Prod.fst) hφ
      have heq1 : maxMonoTailLen N c 1 u = maxMonoTailLen N c 1 v := by
        simpa [φ] using congrArg (Fin.val ∘ Prod.snd) hφ
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · rcases eq_or_ne (c ⟨{u, v}, card_pair huv.ne⟩) 0 with hc0 | hne0
        · exact absurd (maxMonoTailLen_lt_of_lt hc huv hc0) (by omega)
        · exact absurd (maxMonoTailLen_lt_of_lt hc huv (Fin.eq_one_of_ne_zero _ hne0)) (by omega)
      · rcases eq_or_ne (c ⟨{v, u}, card_pair hvu.ne⟩) 0 with hc0 | hne0
        · exact absurd (maxMonoTailLen_lt_of_lt hc hvu hc0) (by omega)
        · exact absurd (maxMonoTailLen_lt_of_lt hc hvu (Fin.eq_one_of_ne_zero _ hne0)) (by omega)

private lemma le_transitiveRamsey₂_two {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (s - 1) * (t - 1) + 1 ≤ transitiveRamsey₂ 2 s t := by
  classical
  set a := s - 1
  set b := t - 1
  set M := a * b
  by_contra! hlt
  have hR : IsTransitiveRamsey₂ 2 (Fin M) s t := transitiveRamsey₂_le_iff.mp (by omega)
  let f := erdosSzekeresExtremalSeq a b
  let c : {e : Finset (Fin M) // e.card = 2} → Fin 2 := fun e ↦
    let hne : e.val.Nonempty := card_pos.mp (by omega)
    if f (e.val.min' hne) ≤ f (e.val.max' hne) then 0 else 1
  have hc_eval : ∀ {u v : Fin M} (huv : u < v),
      c ⟨{u, v}, card_pair huv.ne⟩ = if f u ≤ f v then 0 else 1 := by
    intro u v huv
    have hmin : ({u, v} : Finset (Fin M)).min' (by simp) = u :=
      le_antisymm (min'_le _ _ (by simp)) (by simp [huv.le])
    have hmax : ({u, v} : Finset (Fin M)).max' (by simp) = v :=
      le_antisymm (by simp [huv.le]) (le_max' _ _ (by simp))
    simp only [c, hmin, hmax]
  have hc_trans : IsTransitiveColoring 2 c := by
    rw [isTransitiveColoring_iff]
    intro g heq j
    have hg01 : g 0 < g 1 := g.strictMono (by decide)
    have hg12 : g 1 < g 2 := g.strictMono (by decide)
    have hg02 : g 0 < g 2 := hg01.trans hg12
    have hset0 : Finset.univ.map ⟨g ∘ Fin.castSucc,
        g.injective.comp (Fin.castSucc_injective 2)⟩ = {g 0, g 1} :=
      fin2_map_eq_pair ⟨g ∘ Fin.castSucc, g.injective.comp (Fin.castSucc_injective 2)⟩
    have hset1 : Finset.univ.map ⟨g ∘ Fin.succ,
        g.injective.comp (Fin.succ_injective 2)⟩ = {g 1, g 2} :=
      fin2_map_eq_pair ⟨g ∘ Fin.succ, g.injective.comp (Fin.succ_injective 2)⟩
    have hset2 : Finset.univ.map ⟨g ∘ (1 : Fin 3).succAbove,
        g.injective.comp Fin.succAbove_right_injective⟩ = {g 0, g 2} :=
      fin2_map_eq_pair ⟨g ∘ (1 : Fin 3).succAbove, g.injective.comp Fin.succAbove_right_injective⟩
    fin_cases j
    · have h01 : Finset.univ.map ⟨g ∘ (0 : Fin 3).succAbove,
          g.injective.comp Fin.succAbove_right_injective⟩ =
          Finset.univ.map ⟨g ∘ Fin.succ, g.injective.comp (Fin.succ_injective 2)⟩ :=
        (fin2_map_eq_pair _).trans hset1.symm
      exact (congrArg c (Subtype.ext h01)).trans heq.symm
    · have hce0 : c ⟨Finset.univ.map ⟨g ∘ Fin.castSucc,
          g.injective.comp (Fin.castSucc_injective 2)⟩, by simp⟩ =
          if f (g 0) ≤ f (g 1) then 0 else 1 :=
        (congrArg c (Subtype.ext hset0)).trans (hc_eval hg01)
      have hce1 : c ⟨Finset.univ.map ⟨g ∘ Fin.succ,
          g.injective.comp (Fin.succ_injective 2)⟩, by simp⟩ =
          if f (g 1) ≤ f (g 2) then 0 else 1 :=
        (congrArg c (Subtype.ext hset1)).trans (hc_eval hg12)
      have hce2 : c ⟨Finset.univ.map ⟨g ∘ (1 : Fin 3).succAbove,
          g.injective.comp Fin.succAbove_right_injective⟩, by simp⟩ =
          if f (g 0) ≤ f (g 2) then 0 else 1 :=
        (congrArg c (Subtype.ext hset2)).trans (hc_eval hg02)
      rw [hce0, hce1] at heq
      dsimp only
      change c ⟨Finset.univ.map ⟨g ∘ (1 : Fin 3).succAbove,
          g.injective.comp Fin.succAbove_right_injective⟩, _⟩ = _
      rw [hce2, hce0]
      by_cases h01 : f (g 0) ≤ f (g 1) <;> by_cases h12 : f (g 1) ≤ f (g 2)
      · simp [h01, h01.trans h12]
      · simp [h01, h12] at heq
      · simp [h01, h12] at heq
      · have h02 : ¬ f (g 0) ≤ f (g 2) :=
          not_le.mpr ((not_le.mp h12).trans (not_le.mp h01))
        simp [h01, h02]
    · have h20 : Finset.univ.map ⟨g ∘ (2 : Fin 3).succAbove,
          g.injective.comp Fin.succAbove_right_injective⟩ =
          Finset.univ.map ⟨g ∘ Fin.castSucc, g.injective.comp (Fin.castSucc_injective 2)⟩ :=
        (fin2_map_eq_pair _).trans hset0.symm
      exact congrArg c (Subtype.ext h20)
  rcases isTransitiveRamsey₂_iff.mp hR c hc_trans with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · have hScard' : S.card = a + 1 := by omega
    let g := S.orderEmbOfFin hScard'
    refine not_exists_monotone_erdosSzekeresExtremalSeq a b ⟨g, fun i j hij ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hg_lt : g i < g j := g.strictMono hlt
      have hsub : ({g i, g j} : Finset (Fin M)) ⊆ S := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact orderEmbOfFin_mem S hScard' i
        · rw [mem_singleton.mp hx]; exact orderEmbOfFin_mem S hScard' j
      have hc0 := isUniformMono_iff.mp hSmono {g i, g j} (card_pair hg_lt.ne) hsub
      rw [hc_eval hg_lt] at hc0
      split_ifs at hc0 with hle
      · exact hle
      · exact absurd hc0 (by decide)
  · have hTcard' : T.card = b + 1 := by omega
    let h := T.orderEmbOfFin hTcard'
    refine not_exists_antitone_erdosSzekeresExtremalSeq a b ⟨h, fun i j hij ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hh_lt : h i < h j := h.strictMono hlt
      have hsub : ({h i, h j} : Finset (Fin M)) ⊆ T := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact orderEmbOfFin_mem T hTcard' i
        · rw [mem_singleton.mp hx]; exact orderEmbOfFin_mem T hTcard' j
      have hc1 := isUniformMono_iff.mp hTmono {h i, h j} (card_pair hh_lt.ne) hsub
      rw [hc_eval hh_lt] at hc1
      split_ifs at hc1 with hle
      · exact absurd hc1 (by decide)
      · exact (not_le.mp hle).le

/-- **Exact arity-`2` transitive Ramsey formula**: for all `1 ≤ s` and `1 ≤ t`,
`transitiveRamsey₂ 2 s t = (s - 1) * (t - 1) + 1`. -/
theorem transitiveRamsey₂_two {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    transitiveRamsey₂ 2 s t = (s - 1) * (t - 1) + 1 :=
  le_antisymm (transitiveRamsey₂_two_le hs ht) (le_transitiveRamsey₂_two hs ht)

/-- **Symmetric arity-`2` transitive Ramsey formula**: for `1 ≤ n`,
`transitiveRamsey₂ 2 n n = (n - 1) ^ 2 + 1`. -/
theorem transitiveRamsey₂_two_self {n : ℕ} (hn : 1 ≤ n) :
    transitiveRamsey₂ 2 n n = (n - 1) ^ 2 + 1 := by
  rw [transitiveRamsey₂_two hn hn, sq]

end ArityTwo

/-! ### 3. Exact Arity-3 Formula and Diagonal Bound -/

section ArityThree

private lemma orderEmbedding_fin_of_finset {N m : ℕ} {U : Finset (Fin N)} (hm : m ≤ U.card) :
    ∃ φ : Fin m ↪o Fin N, ∀ i, φ i ∈ U := by
  obtain ⟨W, hWU, hWcard⟩ := exists_subset_card_eq hm
  exact ⟨W.orderEmbOfFin hWcard, fun i ↦ hWU (orderEmbOfFin_mem W hWcard i)⟩

private lemma fin3_map_eq_triple {α : Type*} [DecidableEq α] (f : Fin 3 ↪ α) :
    Finset.univ.map f = {f 0, f 1, f 2} := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma isUniformMono_insert_max_three {N s : ℕ} (hs : 3 ≤ s)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2} (hc : IsTransitiveColoring 3 c)
    {E : Finset (Fin N)} (hEcard : E.card = s - 1) (hEne : E.Nonempty)
    (hEmono : IsUniformMono 3 c 0 E) {v2 : Fin N} (hmax_lt : E.max' hEne < v2)
    (hc0 : ∀ (hne : (E.erase (E.max' hEne)).Nonempty),
      ∀ h3 : ({(E.erase (E.max' hEne)).max' hne, E.max' hEne, v2} : Finset (Fin N)).card = 3,
      c ⟨{(E.erase (E.max' hEne)).max' hne, E.max' hEne, v2}, h3⟩ = 0) :
    (insert v2 E).card = s ∧ IsUniformMono 3 c 0 (insert v2 E) := by
  have hv2E : v2 ∉ E := fun hmem ↦ (not_lt_of_ge (le_max' E v2 hmem)) hmax_lt
  have hScard : (insert v2 E).card = s := by rw [card_insert_of_notMem hv2E, hEcard]; omega
  refine ⟨hScard, ?_⟩
  let embE := E.orderEmbOfFin hEcard
  have hemb_lt : ∀ i : Fin (s - 1), embE i < v2 := fun i ↦
    (le_max' E _ (orderEmbOfFin_mem E hEcard i)).trans_lt hmax_lt
  have hlast1 : embE ⟨s - 2, by omega⟩ = E.max' hEne := by
    apply le_antisymm
    · exact le_max' E _ (orderEmbOfFin_mem E hEcard _)
    · obtain ⟨j, hj⟩ := (E.range_orderEmbOfFin hEcard).symm.subset (max'_mem E hEne)
      change embE j = E.max' hEne at hj
      exact hj ▸ embE.monotone (Fin.mk_le_mk.mpr (by omega))
  have hEer_ne : (E.erase (E.max' hEne)).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (max'_mem E hEne), hEcard]; omega)
  let u := (E.erase (E.max' hEne)).max' hEer_ne
  have hlast2 : embE ⟨s - 3, by omega⟩ = u := by
    apply le_antisymm
    · refine le_max' (E.erase (E.max' hEne)) _ (mem_erase.mpr ⟨?_,
        orderEmbOfFin_mem E hEcard _⟩)
      rw [← hlast1]; exact (embE.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
    · obtain ⟨j, hj⟩ := (E.range_orderEmbOfFin hEcard).symm.subset
        (erase_subset _ _ (max'_mem _ hEer_ne))
      change embE j = u at hj
      have hj_ne : j ≠ ⟨s - 2, by omega⟩ := fun hjeq ↦ by
        rw [hjeq, hlast1] at hj
        exact (mem_erase.mp (max'_mem _ hEer_ne)).1 hj.symm
      rw [← hj]
      refine embE.monotone (Fin.mk_le_mk.mpr ?_)
      have hj_lt : j.val < s - 1 := j.isLt
      have hj_ne' : j.val ≠ s - 2 := fun h ↦ hj_ne (Fin.ext h)
      omega
  let gfun : Fin s → Fin N := fun i ↦ if hi : i.val < s - 1 then embE ⟨i.val, hi⟩ else v2
  have hgstrict : StrictMono gfun := by
    intro i j hij
    dsimp [gfun]
    split_ifs with hi hj hj
    · exact embE.strictMono (Fin.mk_lt_mk.mpr hij)
    · exact hemb_lt ⟨i.val, hi⟩
    · exfalso; have := j.isLt; exact absurd (Fin.lt_def.mp hij) (by omega)
    · exfalso; have := i.isLt; have := j.isLt; exact absurd (Fin.lt_def.mp hij) (by omega)
  let g : Fin s ↪o Fin N := OrderEmbedding.ofStrictMono gfun hgstrict
  have hmap : Finset.univ.map g.toEmbedding = insert v2 E := by
    ext x
    simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      change gfun i = v2 ∨ gfun i ∈ E
      dsimp only [gfun]
      split_ifs with hi
      · exact Or.inr (orderEmbOfFin_mem E hEcard _)
      · exact Or.inl rfl
    · rintro (rfl | hxE)
      · refine ⟨⟨s - 1, by omega⟩, ?_⟩
        change gfun ⟨s - 1, _⟩ = x
        dsimp only [gfun]; rw [dite_eq_right (by omega)]
      · obtain ⟨j, hj⟩ := (E.range_orderEmbOfFin hEcard).symm.subset hxE
        change embE j = x at hj
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        change gfun ⟨j.val, _⟩ = x
        dsimp only [gfun]; rw [dite_eq_left j.isLt]; exact hj
  rw [← hmap]
  refine hc.isUniformMono_of_consecutive g 0 fun a ha ↦ ?_
  let f3 : Fin 3 ↪ Fin N :=
    ⟨fun i ↦ g ⟨a + i.val, by omega⟩,
      fun i j hij ↦ Fin.ext (by have := Fin.mk.inj (g.injective hij); omega)⟩
  change c ⟨Finset.univ.map f3, by simp⟩ = 0
  by_cases ha_lt : a + 3 < s
  · have hsub : Finset.univ.map f3 ⊆ E := by
      intro x hx
      rcases mem_map.mp hx with ⟨i, -, rfl⟩
      have hlt : a + i.val < s - 1 := by omega
      have hx_eq : f3 i = embE ⟨a + i.val, hlt⟩ := by
        change gfun ⟨a + i.val, _⟩ = _
        dsimp only [gfun]; rw [dite_eq_left hlt]
      rw [hx_eq]
      exact orderEmbOfFin_mem E hEcard _
    exact isUniformMono_iff.mp hEmono _ (by simp) hsub
  · have has : a = s - 3 := by omega
    have hu_lt1 : u < E.max' hEne :=
      lt_of_le_of_ne (le_max' E u (erase_subset _ _ (max'_mem _ hEer_ne)))
        (mem_erase.mp (max'_mem _ hEer_ne)).1
    have hu_lt2 : u < v2 := hu_lt1.trans hmax_lt
    have he3card : ({u, E.max' hEne, v2} : Finset (Fin N)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hmax_lt.ne]
      simp [hu_lt1.ne, hu_lt2.ne]
    have htriple : Finset.univ.map f3 = {u, E.max' hEne, v2} := by
      rw [fin3_map_eq_triple f3]
      have hf0 : f3 0 = u := by
        have hlt : a + (0 : Fin 3).val < s - 1 := by simp [has]; omega
        change gfun ⟨a + (0 : Fin 3).val, _⟩ = u
        dsimp only [gfun]; rw [dite_eq_left hlt]
        exact (congrArg embE (Fin.ext (by simp [has]))).trans hlast2
      have hf1 : f3 1 = E.max' hEne := by
        have hlt : a + (1 : Fin 3).val < s - 1 := by simp [has]; omega
        change gfun ⟨a + (1 : Fin 3).val, _⟩ = E.max' hEne
        dsimp only [gfun]; rw [dite_eq_left hlt]
        exact (congrArg embE (Fin.ext (by simp [has]; omega))).trans hlast1
      have hf2 : f3 2 = v2 := by
        have hnlt : ¬ a + (2 : Fin 3).val < s - 1 := by simp [has]; omega
        change gfun ⟨a + (2 : Fin 3).val, _⟩ = v2
        dsimp only [gfun]; rw [dite_eq_right hnlt]
      rw [hf0, hf1, hf2]
    exact (congrArg c (Subtype.ext htriple)).trans (hc0 hEer_ne he3card)

private lemma isUniformMono_insert_min_three {N t : ℕ} (ht : 3 ≤ t)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2} (hc : IsTransitiveColoring 3 c)
    {B : Finset (Fin N)} (hBcard : B.card = t - 1) (hBne : B.Nonempty)
    (hBmono : IsUniformMono 3 c 1 B) {u : Fin N} (hu_lt : u < B.min' hBne)
    (hc1 : ∀ (hne : (B.erase (B.min' hBne)).Nonempty),
      ∀ h3 : ({u, B.min' hBne, (B.erase (B.min' hBne)).min' hne} : Finset (Fin N)).card = 3,
      c ⟨{u, B.min' hBne, (B.erase (B.min' hBne)).min' hne}, h3⟩ = 1) :
    (insert u B).card = t ∧ IsUniformMono 3 c 1 (insert u B) := by
  have huB : u ∉ B := fun hmem ↦ (not_lt_of_ge (min'_le B u hmem)) hu_lt
  have hTcard : (insert u B).card = t := by rw [card_insert_of_notMem huB, hBcard]; omega
  refine ⟨hTcard, ?_⟩
  let embB := B.orderEmbOfFin hBcard
  have hemb_gt : ∀ i : Fin (t - 1), u < embB i := fun i ↦
    hu_lt.trans_le (min'_le B _ (orderEmbOfFin_mem B hBcard i))
  have h0 : embB ⟨0, by omega⟩ = B.min' hBne := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := (B.range_orderEmbOfFin hBcard).symm.subset (min'_mem B hBne)
      change embB j = B.min' hBne at hj
      exact hj ▸ embB.monotone (Fin.mk_le_mk.mpr (by omega))
    · exact min'_le B _ (orderEmbOfFin_mem B hBcard _)
  have hBer_ne : (B.erase (B.min' hBne)).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (min'_mem B hBne), hBcard]; omega)
  let v2 := (B.erase (B.min' hBne)).min' hBer_ne
  have h1 : embB ⟨1, by omega⟩ = v2 := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := (B.range_orderEmbOfFin hBcard).symm.subset
        (erase_subset _ _ (min'_mem _ hBer_ne))
      change embB j = v2 at hj
      have hj0 : j ≠ ⟨0, by omega⟩ := fun hjeq ↦ by
        rw [hjeq, h0] at hj
        exact (mem_erase.mp (min'_mem _ hBer_ne)).1 hj.symm
      rw [← hj]
      refine embB.monotone (Fin.mk_le_mk.mpr ?_)
      have hj_ne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      omega
    · refine min'_le (B.erase (B.min' hBne)) _ (mem_erase.mpr ⟨?_,
        orderEmbOfFin_mem B hBcard _⟩)
      rw [← h0]; exact (embB.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
  let gfun : Fin t → Fin N := fun i ↦ if hi : i.val = 0 then u else embB ⟨i.val - 1, by omega⟩
  have hgstrict : StrictMono gfun := by
    intro i j hij
    dsimp [gfun]
    split_ifs with hi hj hj
    · exfalso; exact absurd (Fin.lt_def.mp hij) (by omega)
    · exact hemb_gt _
    · exfalso; exact absurd (Fin.lt_def.mp hij) (by omega)
    · exact embB.strictMono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij; omega))
  let g : Fin t ↪o Fin N := OrderEmbedding.ofStrictMono gfun hgstrict
  have hmap : Finset.univ.map g.toEmbedding = insert u B := by
    ext x
    simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      change gfun i = u ∨ gfun i ∈ B
      dsimp only [gfun]
      split_ifs with hi
      · exact Or.inl rfl
      · exact Or.inr (orderEmbOfFin_mem B hBcard _)
    · rintro (rfl | hxB)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change gfun ⟨0, by omega⟩ = x
        dsimp only [gfun]; rw [dite_eq_left rfl]
      · obtain ⟨j, hj⟩ := (B.range_orderEmbOfFin hBcard).symm.subset hxB
        change embB j = x at hj
        refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        change gfun ⟨j.val + 1, _⟩ = x
        dsimp only [gfun]; rw [dite_eq_right (by omega)]
        exact (congrArg embB (Fin.ext (by simp))).trans hj
  rw [← hmap]
  refine hc.isUniformMono_of_consecutive g 1 fun a ha ↦ ?_
  let f3 : Fin 3 ↪ Fin N :=
    ⟨fun i ↦ g ⟨a + i.val, by omega⟩,
      fun i j hij ↦ Fin.ext (by have := Fin.mk.inj (g.injective hij); omega)⟩
  change c ⟨Finset.univ.map f3, by simp⟩ = 1
  by_cases ha0 : 0 < a
  · have hsub : Finset.univ.map f3 ⊆ B := by
      intro x hx
      rcases mem_map.mp hx with ⟨i, -, rfl⟩
      have hne0 : a + i.val ≠ 0 := by omega
      have hx_eq : f3 i = embB ⟨a + i.val - 1, by omega⟩ := by
        change gfun ⟨a + i.val, _⟩ = _
        dsimp only [gfun]; rw [dite_eq_right hne0]
      rw [hx_eq]
      exact orderEmbOfFin_mem B hBcard _
    exact isUniformMono_iff.mp hBmono _ (by simp) hsub
  · have ha_eq : a = 0 := by omega
    have hv12 : B.min' hBne < v2 := lt_of_le_of_ne
      (min'_le B v2 (erase_subset _ _ (min'_mem _ hBer_ne)))
      (mem_erase.mp (min'_mem _ hBer_ne)).1.symm
    have huv2 : u < v2 := hu_lt.trans hv12
    have he3card : ({u, B.min' hBne, v2} : Finset (Fin N)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hv12.ne]
      simp [hu_lt.ne, huv2.ne]
    have htriple : Finset.univ.map f3 = {u, B.min' hBne, v2} := by
      rw [fin3_map_eq_triple f3]
      have hf0 : f3 0 = u := by
        change gfun ⟨a + (0 : Fin 3).val, _⟩ = u
        dsimp only [gfun]; rw [dite_eq_left (by simp [ha_eq])]
      have hf1 : f3 1 = B.min' hBne := by
        change gfun ⟨a + (1 : Fin 3).val, _⟩ = B.min' hBne
        dsimp only [gfun]; rw [dite_eq_right (by simp [ha_eq])]
        exact (congrArg embB (Fin.ext (by simp [ha_eq]))).trans h0
      have hf2 : f3 2 = v2 := by
        change gfun ⟨a + (2 : Fin 3).val, _⟩ = v2
        dsimp only [gfun]; rw [dite_eq_right (by simp [ha_eq])]
        exact (congrArg embB (Fin.ext (by simp [ha_eq]))).trans h1
      rw [hf0, hf1, hf2]
    exact (congrArg c (Subtype.ext htriple)).trans (hc1 hBer_ne he3card)

private lemma transitiveRamsey₂_three_pascal {s t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t) :
    transitiveRamsey₂ 3 s t ≤
      transitiveRamsey₂ 3 (s - 1) t + transitiveRamsey₂ 3 s (t - 1) - 1 := by
  classical
  set A := transitiveRamsey₂ 3 (s - 1) t
  set B := transitiveRamsey₂ 3 s (t - 1)
  have hA1 : 1 ≤ A := by
    rcases Nat.lt_or_ge (s - 1) 3 with hs3 | hs3
    · rw [show A = transitiveRamsey₂ 3 (s - 1) t from rfl,
        transitiveRamsey₂_eq_min_of_lt (Or.inl hs3)]; omega
    · exact (by omega : 1 ≤ s - 1).trans (le_transitiveRamsey₂_left (by omega))
  have hB1 : 1 ≤ B := by
    rcases Nat.lt_or_ge (t - 1) 3 with ht3 | ht3
    · rw [show B = transitiveRamsey₂ 3 s (t - 1) from rfl,
        transitiveRamsey₂_eq_min_of_lt (Or.inr ht3)]; omega
    · exact (by omega : 1 ≤ s).trans (le_transitiveRamsey₂_left ht3)
  set N := A + B - 1
  rw [transitiveRamsey₂_le_iff, isTransitiveRamsey₂_iff]
  intro c hc
  let U : Finset (Fin N) := Finset.univ.filter fun v ↦
    ∃ E : Finset (Fin N), E.card = s - 1 ∧ IsUniformMono 3 c 0 E ∧ ∃ hne, E.max' hne = v
  by_cases hU_small : U.card < B
  · have hcompl_ge : A ≤ (Finset.univ \ U).card := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]; omega
    obtain ⟨φ, hφ⟩ := orderEmbedding_fin_of_finset hcompl_ge
    have hRA : IsTransitiveRamsey₂ 3 (Fin A) (s - 1) t :=
      isTransitiveRamsey₂_transitiveRamsey₂ 3 (s - 1) t
    rcases isTransitiveRamsey₂_iff.mp hRA
        (fun e ↦ c ⟨e.val.map φ.toEmbedding, (card_map _).trans e.property⟩)
        (hc.comp_orderEmb φ) with
      ⟨E0, hE0card, hE0mono⟩ | ⟨T0, hT0card, hT0mono⟩
    · let E := E0.map φ.toEmbedding
      have hEcard : E.card = s - 1 := (card_map _).trans hE0card
      have hEmono : IsUniformMono 3 c 0 E := hE0mono.of_map φ.toEmbedding
      have hEne : E.Nonempty := card_pos.mp (by omega)
      have hv_U : E.max' hEne ∈ U := mem_filter.mpr ⟨mem_univ _, E, hEcard, hEmono, hEne, rfl⟩
      have hv_notU : E.max' hEne ∉ U := by
        obtain ⟨u, -, hu⟩ := mem_map.mp (max'_mem E hEne)
        exact (mem_sdiff.mp (hu ▸ hφ u)).2
      exact absurd hv_U hv_notU
    · exact Or.inr ⟨T0.map φ.toEmbedding, (card_map _).trans hT0card, hT0mono.of_map φ.toEmbedding⟩
  · push Not at hU_small
    obtain ⟨φ, hφ⟩ := orderEmbedding_fin_of_finset hU_small
    have hRB : IsTransitiveRamsey₂ 3 (Fin B) s (t - 1) :=
      isTransitiveRamsey₂_transitiveRamsey₂ 3 s (t - 1)
    rcases isTransitiveRamsey₂_iff.mp hRB
        (fun e ↦ c ⟨e.val.map φ.toEmbedding, (card_map _).trans e.property⟩)
        (hc.comp_orderEmb φ) with
      ⟨S0, hS0card, hS0mono⟩ | ⟨B0, hB0card, hB0mono⟩
    · exact Or.inl ⟨S0.map φ.toEmbedding, (card_map _).trans hS0card, hS0mono.of_map φ.toEmbedding⟩
    · let Bset := B0.map φ.toEmbedding
      have hBcard : Bset.card = t - 1 := (card_map _).trans hB0card
      have hBmono : IsUniformMono 3 c 1 Bset := hB0mono.of_map φ.toEmbedding
      have hBsub : Bset ⊆ U := fun x hx ↦ by
        obtain ⟨u, -, rfl⟩ := mem_map.mp hx; exact hφ u
      have hBne : Bset.Nonempty := card_pos.mp (by omega)
      let v1 := Bset.min' hBne
      have hv1B : v1 ∈ Bset := min'_mem Bset hBne
      have hBer_ne : (Bset.erase v1).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem hv1B, hBcard]; omega)
      let v2 := (Bset.erase v1).min' hBer_ne
      have hv2_mem := min'_mem (Bset.erase v1) hBer_ne
      have hv12 : v1 < v2 := lt_of_le_of_ne (min'_le Bset v2 (erase_subset _ _ hv2_mem))
        (mem_erase.mp hv2_mem).1.symm
      obtain ⟨E, hEcard, hEmono, hEne, hEmax⟩ := (mem_filter.mp (hBsub hv1B)).2
      have hEer_ne : (E.erase v1).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem (hEmax ▸ max'_mem E hEne), hEcard]; omega)
      let u := (E.erase v1).max' hEer_ne
      have hu_mem := max'_mem (E.erase v1) hEer_ne
      have huv1 : u < v1 := lt_of_le_of_ne
        (hEmax ▸ le_max' E u (erase_subset _ _ hu_mem)) (mem_erase.mp hu_mem).1
      have huv2 : u < v2 := huv1.trans hv12
      let e3 : Finset (Fin N) := {u, v1, v2}
      have he3card : e3.card = 3 := by
        rw [card_insert_of_notMem, card_pair hv12.ne]; simp [huv1.ne, huv2.ne]
      rcases eq_or_ne (c ⟨e3, he3card⟩) 0 with hc0 | hne0
      · refine Or.inl ⟨insert v2 E,
          isUniformMono_insert_max_three hs hc hEcard hEne hEmono (hEmax ▸ hv12) fun hne h3 ↦ ?_⟩
        have h2 : (E.erase (E.max' hEne)).max' hne = u := by
          have hseq : E.erase (E.max' hEne) = E.erase v1 := by rw [hEmax]
          apply le_antisymm
          · refine le_max' (E.erase v1) _ ?_; rw [← hseq]; exact max'_mem _ hne
          · refine le_max' (E.erase (E.max' hEne)) _ ?_; rw [hseq]; exact max'_mem _ hEer_ne
        have htriple : ({(E.erase (E.max' hEne)).max' hne, E.max' hEne, v2} :
            Finset (Fin N)) = e3 := by rw [h2, hEmax]
        exact (congrArg c (Subtype.ext htriple)).trans hc0
      · exact Or.inr ⟨insert u Bset,
          isUniformMono_insert_min_three ht hc hBcard hBne hBmono huv1
            fun _ _ ↦ Fin.eq_one_of_ne_zero _ hne0⟩

private lemma transitiveRamsey₂_three_le (a b : ℕ) :
    transitiveRamsey₂ 3 (a + 2) (b + 2) ≤ Nat.choose (a + b) a + 1 := by
  suffices h : ∀ m a b : ℕ, a + b = m →
      transitiveRamsey₂ 3 (a + 2) (b + 2) ≤ Nat.choose (a + b) a + 1 from
    h (a + b) a b rfl
  intro m
  induction m with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega))]; simp
  | succ m ih =>
    intro a b hab
    rcases a with _ | a'
    · rw [zero_add, transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega))]; simp
    · rcases b with _ | b'
      · rw [add_zero, transitiveRamsey₂_eq_min_of_lt (Or.inr (by omega))]; simp
      · have ih1 := ih a' (b' + 1) (by omega)
        have ih2 := ih (a' + 1) b' (by omega)
        have hpas :=
          transitiveRamsey₂_three_pascal (s := a' + 3) (t := b' + 3) (by omega) (by omega)
        have hch : Nat.choose (a' + 1 + (b' + 1)) (a' + 1) =
            Nat.choose (a' + (b' + 1)) a' + Nat.choose (a' + 1 + b') (a' + 1) := by
          rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, Nat.choose_succ_succ',
            show a' + (b' + 1) = a' + b' + 1 by omega, show a' + 1 + b' = a' + b' + 1 by omega]
        rw [show a' + 3 - 1 = a' + 2 by omega, show b' + 3 - 1 = b' + 2 by omega] at hpas
        rw [show b' + 1 + 2 = b' + 3 by omega] at ih1 ⊢
        rw [show a' + 1 + 2 = a' + 3 by omega] at ih2 ⊢
        omega

private lemma preimage_map_eq_self {M N : ℕ} (ι : Fin M ↪o Fin N) {s : Finset (Fin N)}
    (hs : ∀ x ∈ s, x ∈ Set.range ι) :
    (s.preimage ι ι.injective.injOn).map ι.toEmbedding = s := by
  ext x
  simp only [mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ let ⟨u, hu⟩ := hs x hx; ⟨u, hu ▸ hx, hu⟩⟩

private lemma trans_erase_pullback {M N : ℕ} {ι : Fin M ↪o Fin N}
    {c0 : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    {cM : {e : Finset (Fin M) // e.card = 3} → Fin 2}
    (hcM : IsTransitiveColoring 3 cM)
    (hpull : ∀ e : {e : Finset (Fin M) // e.card = 3},
      c0 ⟨e.val.map ι.toEmbedding, (card_map _).trans e.property⟩ = cM e)
    {s : Finset (Fin N)} (hs : s.card = 4) (hne : s.Nonempty)
    (hs_range : ∀ x ∈ s, x ∈ Set.range ι)
    (heq : c0 ⟨s.erase (s.max' hne),
        by have := card_erase_add_one (max'_mem s hne); omega⟩ =
      c0 ⟨s.erase (s.min' hne),
        by have := card_erase_add_one (min'_mem s hne); omega⟩)
    {v : Fin N} (hv : v ∈ s) :
    c0 ⟨s.erase v, by have := card_erase_add_one hv; omega⟩ =
      c0 ⟨s.erase (s.max' hne),
        by have := card_erase_add_one (max'_mem s hne); omega⟩ := by
  classical
  let sM : Finset (Fin M) := s.preimage ι ι.injective.injOn
  have hsM_map : sM.map ι.toEmbedding = s := preimage_map_eq_self ι hs_range
  have hsM_card : sM.card = 4 := by rw [← card_map ι.toEmbedding, hsM_map, hs]
  have hsMne : sM.Nonempty := card_pos.mp (by omega)
  have hmax_mem : s.max' hne ∈ sM.map ι.toEmbedding := by rw [hsM_map]; exact max'_mem s hne
  have hmin_mem : s.min' hne ∈ sM.map ι.toEmbedding := by rw [hsM_map]; exact min'_mem s hne
  have hv_mem : v ∈ sM.map ι.toEmbedding := by rw [hsM_map]; exact hv
  have hmax_map : ι (sM.max' hsMne) = s.max' hne := by
    apply le_antisymm
    · exact le_max' s _ (hsM_map ▸ mem_map_of_mem _ (max'_mem sM hsMne))
    · obtain ⟨u, hu, hux⟩ := mem_map.mp hmax_mem
      change ι u = s.max' hne at hux
      rw [← hux]; exact ι.monotone (le_max' sM u hu)
  have hmin_map : ι (sM.min' hsMne) = s.min' hne := by
    apply le_antisymm
    · obtain ⟨u, hu, hux⟩ := mem_map.mp hmin_mem
      change ι u = s.min' hne at hux
      rw [← hux]; exact ι.monotone (min'_le sM u hu)
    · exact min'_le s _ (hsM_map ▸ mem_map_of_mem _ (min'_mem sM hsMne))
  obtain ⟨vM, hvM, hvM_eq⟩ := mem_map.mp hv_mem
  change ι vM = v at hvM_eq
  have her_eq : ∀ w : Fin M, (sM.erase w).map ι.toEmbedding = s.erase (ι w) := fun w ↦ by
    rw [map_erase, hsM_map]; rfl
  have hmax_c : cM ⟨sM.erase (sM.max' hsMne),
      by have := card_erase_add_one (max'_mem sM hsMne); omega⟩ =
      c0 ⟨s.erase (s.max' hne), by have := card_erase_add_one (max'_mem s hne); omega⟩ :=
    (hpull _).symm.trans (congrArg c0 (Subtype.ext ((her_eq (sM.max' hsMne)).trans
      (by rw [hmax_map]))))
  have hmin_c : cM ⟨sM.erase (sM.min' hsMne),
      by have := card_erase_add_one (min'_mem sM hsMne); omega⟩ =
      c0 ⟨s.erase (s.min' hne), by have := card_erase_add_one (min'_mem s hne); omega⟩ :=
    (hpull _).symm.trans (congrArg c0 (Subtype.ext ((her_eq (sM.min' hsMne)).trans
      (by rw [hmin_map]))))
  have hv_c : c0 ⟨s.erase v, by have := card_erase_add_one hv; omega⟩ =
      cM ⟨sM.erase vM, by have := card_erase_add_one hvM; omega⟩ := by
    have hset : s.erase v = (sM.erase vM).map ι.toEmbedding :=
      (congrArg s.erase hvM_eq.symm).trans (her_eq vM).symm
    exact (congrArg c0 (Subtype.ext hset)).trans (hpull _)
  have hres := (isTransitiveColoring_iff_erase.mp hcM) sM hsM_card hsMne
    (hmax_c.trans (heq.trans hmin_c.symm)) vM hvM
  exact hv_c.trans (hres.trans hmax_c)

private lemma uniformMono_preimage {M N : ℕ} {ι : Fin M ↪o Fin N}
    {c0 : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    {cM : {e : Finset (Fin M) // e.card = 3} → Fin 2}
    (hpull : ∀ e : {e : Finset (Fin M) // e.card = 3},
      c0 ⟨e.val.map ι.toEmbedding, (card_map _).trans e.property⟩ = cM e)
    {b : Fin 2} {S : Finset (Fin N)} (hS : IsUniformMono 3 c0 b S)
    (hS_range : ∀ x ∈ S, x ∈ Set.range ι) :
    (S.preimage ι ι.injective.injOn).card = S.card ∧
      IsUniformMono 3 cM b (S.preimage ι ι.injective.injOn) := by
  have hmap := preimage_map_eq_self ι hS_range
  refine ⟨by rw [← card_map ι.toEmbedding, hmap], isUniformMono_iff.mpr fun e he hepre ↦ ?_⟩
  rw [← hpull]
  exact isUniformMono_iff.mp hS _ ((card_map _).trans he)
    ((map_subset_map.mpr hepre).trans hmap.subset)

private lemma exists_avoiding_coloring_three (a b : ℕ) :
    ∃ c : {e : Finset (Fin (Nat.choose (a + b) a)) // e.card = 3} → Fin 2,
      IsTransitiveColoring 3 c ∧
      (¬ ∃ S : Finset (Fin (Nat.choose (a + b) a)), S.card = a + 2 ∧ IsUniformMono 3 c 0 S) ∧
      (¬ ∃ T : Finset (Fin (Nat.choose (a + b) a)), T.card = b + 2 ∧ IsUniformMono 3 c 1 T) := by
  classical
  suffices h : ∀ m a b : ℕ, a + b = m →
      ∃ c : {e : Finset (Fin (Nat.choose (a + b) a)) // e.card = 3} → Fin 2,
        IsTransitiveColoring 3 c ∧
        (¬ ∃ S : Finset (Fin (Nat.choose (a + b) a)), S.card = a + 2 ∧ IsUniformMono 3 c 0 S) ∧
        (¬ ∃ T : Finset (Fin (Nat.choose (a + b) a)), T.card = b + 2 ∧ IsUniformMono 3 c 1 T) from
    h (a + b) a b rfl
  intro m
  induction m with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    refine ⟨fun _ ↦ 0, isTransitiveColoring_const 3 0, ?_, ?_⟩
    · rintro ⟨S, hS, -⟩; have hle := card_le_univ S; simp at hle; omega
    · rintro ⟨T, hT, -⟩; have hle := card_le_univ T; simp at hle; omega
  | succ m ih =>
    intro a b hab
    rcases a with _ | a'
    · refine ⟨fun _ ↦ 0, isTransitiveColoring_const 3 0, ?_, ?_⟩
      · rintro ⟨S, hS, -⟩; have hle := card_le_univ S; simp at hle; omega
      · rintro ⟨T, hT, -⟩; have hle := card_le_univ T; simp at hle; omega
    · rcases b with _ | b'
      · refine ⟨fun _ ↦ 0, isTransitiveColoring_const 3 0, ?_, ?_⟩
        · rintro ⟨S, hS, -⟩; have hle := card_le_univ S; simp at hle; omega
        · rintro ⟨T, hT, -⟩; have hle := card_le_univ T; simp at hle; omega
      · let A := Nat.choose (a' + (b' + 1)) a'
        let B := Nat.choose (a' + 1 + b') (a' + 1)
        obtain ⟨cA, hcA_trans, hcA0, hcA1⟩ := ih a' (b' + 1) (by omega)
        obtain ⟨cB, hcB_trans, hcB0, hcB1⟩ := ih (a' + 1) b' (by omega)
        have hAB : Nat.choose (a' + 1 + (b' + 1)) (a' + 1) = A + B := by
          rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, Nat.choose_succ_succ']
          simp [A, B, add_comm, add_left_comm, add_assoc]
        let ιA : Fin A ↪o Fin (A + B) :=
          ⟨⟨fun x ↦ ⟨x.val, by omega⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩,
            fun {i j} ↦ Fin.le_iff_val_le_val⟩
        let ιB : Fin B ↪o Fin (A + B) :=
          ⟨⟨fun x ↦ ⟨A + x.val, by omega⟩,
              fun i j hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega)⟩,
            fun {i j} ↦ by change A + i.val ≤ A + j.val ↔ i.val ≤ j.val; omega⟩
        let liftA : {e : Finset (Fin (A + B)) // e.card = 3} → Fin 2 := fun e ↦
          if hsub : ∀ x ∈ e.val, x.val < A then
            cA ⟨e.val.preimage ιA ιA.injective.injOn, by
              rw [← card_map ιA.toEmbedding, preimage_map_eq_self ιA (fun x hx ↦
                ⟨⟨x.val, hsub x hx⟩, rfl⟩), e.property]⟩
          else 0
        let liftB : {e : Finset (Fin (A + B)) // e.card = 3} → Fin 2 := fun e ↦
          if hsub : ∀ x ∈ e.val, A ≤ x.val then
            cB ⟨e.val.preimage ιB ιB.injective.injOn, by
              rw [← card_map ιB.toEmbedding, preimage_map_eq_self ιB (fun x hx ↦
                ⟨⟨x.val - A, by have := x.isLt; have := hsub x hx; omega⟩,
                  Fin.ext (by change A + (x.val - A) = x.val; have := hsub x hx; omega)⟩),
                e.property]⟩
          else 0
        let c0 : {e : Finset (Fin (A + B)) // e.card = 3} → Fin 2 := fun e ↦
          let nL := (e.val.filter fun x ↦ x.val < A).card
          if nL = 3 then liftA e else if nL = 0 then liftB e else if nL = 2 then 0 else 1
        have hc0_pullA : ∀ e : {e : Finset (Fin A) // e.card = 3},
            c0 ⟨e.val.map ιA.toEmbedding, (card_map _).trans e.property⟩ = cA e := by
          intro ⟨e, he⟩
          have hsub : ∀ x ∈ e.map ιA.toEmbedding, x.val < A := by
            intro x hx; rcases mem_map.mp hx with ⟨u, -, rfl⟩; exact u.isLt
          have hnL : ((e.map ιA.toEmbedding).filter fun x ↦ x.val < A).card = 3 := by
            rw [filter_true_of_mem hsub, card_map, he]
          have hlift : liftA ⟨e.map ιA.toEmbedding, (card_map _).trans he⟩ = cA ⟨e, he⟩ := by
            simp only [liftA, dite_eq_left hsub]
            exact congrArg cA (Subtype.ext (preimage_map ιA.toEmbedding e))
          simp only [c0, hnL, ↓reduceIte, hlift]
        have hc0_pullB : ∀ e : {e : Finset (Fin B) // e.card = 3},
            c0 ⟨e.val.map ιB.toEmbedding, (card_map _).trans e.property⟩ = cB e := by
          intro ⟨e, he⟩
          have hsub : ∀ x ∈ e.map ιB.toEmbedding, A ≤ x.val := by
            intro x hx; rcases mem_map.mp hx with ⟨u, -, rfl⟩; change A ≤ A + u.val; omega
          have hnL : ((e.map ιB.toEmbedding).filter fun x ↦ x.val < A).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            exact fun x hx ↦ not_lt_of_ge (hsub x hx)
          have hlift : liftB ⟨e.map ιB.toEmbedding, (card_map _).trans he⟩ = cB ⟨e, he⟩ := by
            simp only [liftB, dite_eq_left hsub]
            exact congrArg cB (Subtype.ext (preimage_map ιB.toEmbedding e))
          dsimp only [c0]
          rw [hnL, ite_eq_right (by decide), ite_eq_left rfl, hlift]
        have hc0_trans : IsTransitiveColoring 3 c0 := by
          rw [isTransitiveColoring_iff_erase]
          intro s hs hne heq v hv
          let L := s.filter fun x : Fin (A + B) ↦ x.val < A
          let R := s.filter fun x : Fin (A + B) ↦ A ≤ x.val
          have hdisj : Disjoint L R :=
            disjoint_filter.mpr fun x _ h1 h2 ↦ (not_le_of_gt h1) h2
          have hunion : L ∪ R = s := by
            ext x; simp only [L, R, mem_union, mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left,
              fun hxs ↦ (lt_or_ge x.val A).imp (fun h ↦ ⟨hxs, h⟩) (fun h ↦ ⟨hxs, h⟩)⟩
          have hLR_card : L.card + R.card = 4 := by
            rw [← card_union_of_disjoint hdisj, hunion, hs]
          by_cases hL4 : L.card = 4
          · have hLeq : L = s := eq_of_subset_of_card_le (filter_subset _ s) (by omega)
            exact trans_erase_pullback hcA_trans hc0_pullA hs hne
              (fun x hx ↦
                have hxL : x ∈ L := by rwa [hLeq]
                ⟨⟨x.val, (mem_filter.mp hxL).2⟩, rfl⟩) heq hv
          · by_cases hL0 : L.card = 0
            · have hReq : R = s := eq_of_subset_of_card_le (filter_subset _ s) (by omega)
              exact trans_erase_pullback hcB_trans hc0_pullB hs hne (fun x hx ↦
                have hxR : x ∈ R := by rwa [hReq]
                ⟨⟨x.val - A, by have := x.isLt; have := (mem_filter.mp hxR).2; omega⟩,
                  Fin.ext (by
                    have := (mem_filter.mp hxR).2
                    change A + (x.val - A) = x.val; omega)⟩) heq hv
            · have her_L_card : ∀ w ∈ s, ((s.erase w).filter fun x ↦ x.val < A).card =
                  if w.val < A then L.card - 1 else L.card := fun w hw ↦ by
                rw [filter_erase]; split_ifs with hwA
                · exact card_erase_of_mem (mem_filter.mpr ⟨hw, hwA⟩)
                · rw [erase_eq_of_notMem]; simp [hwA]
              have hmaxR : ¬ (s.max' hne).val < A := by
                obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < R.card)
                exact not_lt_of_ge ((mem_filter.mp hr).2.trans
                  (Fin.le_def.mp (le_max' s r (filter_subset _ s hr))))
              have hminL : (s.min' hne).val < A := by
                obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < L.card)
                exact lt_of_le_of_lt
                  (Fin.le_def.mp (min'_le s l (filter_subset _ s hl))) (mem_filter.mp hl).2
              by_cases hL3 : L.card = 3
              · have hc_min : c0 ⟨s.erase (s.min' hne),
                    by have := card_erase_add_one (min'_mem s hne); omega⟩ = 0 := by
                  simp only [c0, her_L_card _ (min'_mem s hne), hminL, ↓reduceIte, hL3]; norm_num
                have hc_max0 : c0 ⟨s.erase (s.max' hne),
                    by have := card_erase_add_one (max'_mem s hne); omega⟩ = 0 := heq.trans hc_min
                by_cases hvA : v.val < A
                · rw [hc_max0]
                  simp only [c0, her_L_card v hv, hvA, ↓reduceIte, hL3]; norm_num
                · have hveq : v = s.max' hne := by
                    obtain ⟨r0, hr0⟩ := card_eq_one.mp (by omega : R.card = 1)
                    have hmR : s.max' hne ∈ R := mem_filter.mpr ⟨max'_mem s hne, not_lt.mp hmaxR⟩
                    have hvR : v ∈ R := mem_filter.mpr ⟨hv, not_lt.mp hvA⟩
                    rw [hr0, mem_singleton] at hmR hvR; exact hvR.trans hmR.symm
                  subst hveq; rfl
              · by_cases hL1 : L.card = 1
                · have hc_max : c0 ⟨s.erase (s.max' hne),
                      by have := card_erase_add_one (max'_mem s hne); omega⟩ = 1 := by
                    simp only [c0, her_L_card _ (max'_mem s hne), hmaxR, ↓reduceIte, hL1]; norm_num
                  by_cases hvA : v.val < A
                  · have hveq : v = s.min' hne := by
                      obtain ⟨l0, hl0⟩ := card_eq_one.mp hL1
                      have hmL : s.min' hne ∈ L := mem_filter.mpr ⟨min'_mem s hne, hminL⟩
                      have hvL : v ∈ L := mem_filter.mpr ⟨hv, hvA⟩
                      rw [hl0, mem_singleton] at hmL hvL; exact hvL.trans hmL.symm
                    subst hveq; exact heq.symm
                  · rw [hc_max]
                    simp only [c0, her_L_card v hv, hvA, ↓reduceIte, hL1]; norm_num
                · have hL2 : L.card = 2 := by omega
                  have hc_max : c0 ⟨s.erase (s.max' hne),
                      by have := card_erase_add_one (max'_mem s hne); omega⟩ = 0 := by
                    simp only [c0, her_L_card _ (max'_mem s hne), hmaxR, ↓reduceIte, hL2]; norm_num
                  have hc_min : c0 ⟨s.erase (s.min' hne),
                      by have := card_erase_add_one (min'_mem s hne); omega⟩ = 1 := by
                    simp only [c0, her_L_card _ (min'_mem s hne), hminL, ↓reduceIte, hL2]; norm_num
                  exact absurd (hc_max.symm.trans (heq.trans hc_min)) (by decide)
        let hcast_iso := Fin.castOrderIso hAB
        let c : {e : Finset (Fin (Nat.choose (a' + 1 + (b' + 1)) (a' + 1))) // e.card = 3} →
            Fin 2 :=
          fun e ↦ c0 ⟨e.val.map hcast_iso.toEmbedding, (card_map _).trans e.property⟩
        refine ⟨c, hc0_trans.comp_orderEmb hcast_iso.toOrderEmbedding, ?_, ?_⟩
        · rintro ⟨S, hScard, hSmono⟩
          let S' := S.map hcast_iso.toEmbedding
          have hS'card : S'.card = a' + 3 := (card_map _).trans hScard
          have hS'mono : IsUniformMono 3 c0 0 S' := hSmono.of_map hcast_iso.toEmbedding
          let SL := S'.filter fun x ↦ x.val < A
          let SR := S'.filter fun x ↦ A ≤ x.val
          have hdisj : Disjoint SL SR :=
            disjoint_filter.mpr fun x _ h1 h2 ↦ (not_le_of_gt h1) h2
          have hunion : SL ∪ SR = S' := by
            ext x; simp only [SL, SR, mem_union, mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left,
              fun hx ↦ (lt_or_ge x.val A).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
          have hSLR : SL.card + SR.card = a' + 3 := by
            rw [← card_union_of_disjoint hdisj, hunion, hS'card]
          by_cases hSR2 : 2 ≤ SR.card
          · by_cases hSL1 : 1 ≤ SL.card
            · obtain ⟨x, hxSL⟩ := card_pos.mp hSL1
              obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq hSR2
              have hx_not : x ∉ S2 := fun hx2 ↦ (not_le_of_gt (mem_filter.mp hxSL).2)
                (mem_filter.mp (hS2sub hx2)).2
              have he3card : (insert x S2).card = 3 := by
                rw [card_insert_of_notMem hx_not, hS2card]
              have he3sub : insert x S2 ⊆ S' := insert_subset_iff.mpr
                ⟨filter_subset _ S' hxSL, hS2sub.trans (filter_subset _ S')⟩
              have hnL : ((insert x S2).filter fun z ↦ z.val < A).card = 1 := by
                have hfeq : (insert x S2).filter (fun z ↦ z.val < A) = {x} := by
                  ext z; simp only [mem_filter, mem_insert, mem_singleton]
                  exact ⟨fun ⟨hz, hzA⟩ ↦ hz.elim id fun hz2 ↦
                    absurd hzA (not_lt_of_ge (mem_filter.mp (hS2sub hz2)).2),
                    fun hzx ↦ ⟨Or.inl hzx, hzx ▸ (mem_filter.mp hxSL).2⟩⟩
                rw [hfeq, card_singleton]
              have hc1 : c0 ⟨insert x S2, he3card⟩ = 1 := by simp only [c0, hnL]; norm_num
              have hc0 := isUniformMono_iff.mp hS'mono (insert x S2) he3card he3sub
              exact absurd (hc0.symm.trans hc1) (by decide)
            · have hSReq : SR = S' := eq_of_subset_of_card_le (filter_subset _ S') (by omega)
              have hS_ran : ∀ x ∈ S', x ∈ Set.range ιB := fun x hx ↦ by
                have hxSR : x ∈ SR := by rwa [hSReq]
                have hxR : A ≤ x.val := (mem_filter.mp hxSR).2
                exact ⟨⟨x.val - A, by have := x.isLt; omega⟩,
                  Fin.ext (by change A + (x.val - A) = x.val; omega)⟩
              obtain ⟨hcard, hmono⟩ := uniformMono_preimage hc0_pullB hS'mono hS_ran
              exact hcB0 ⟨_, hcard.trans hS'card, hmono⟩
          · have hSLge : a' + 2 ≤ SL.card := by omega
            obtain ⟨SL0, hSL0sub, hSL0card⟩ := exists_subset_card_eq hSLge
            obtain ⟨hcard, hmono⟩ := uniformMono_preimage hc0_pullA
              (hS'mono.subset (hSL0sub.trans (filter_subset _ S')))
              (fun x hx ↦ ⟨⟨x.val, (mem_filter.mp (hSL0sub hx)).2⟩, rfl⟩)
            exact hcA0 ⟨_, hcard.trans hSL0card, hmono⟩
        · rintro ⟨T, hTcard, hTmono⟩
          let T' := T.map hcast_iso.toEmbedding
          have hT'card : T'.card = b' + 3 := (card_map _).trans hTcard
          have hT'mono : IsUniformMono 3 c0 1 T' := hTmono.of_map hcast_iso.toEmbedding
          let TL := T'.filter fun x ↦ x.val < A
          let TR := T'.filter fun x ↦ A ≤ x.val
          have hdisj : Disjoint TL TR :=
            disjoint_filter.mpr fun x _ h1 h2 ↦ (not_le_of_gt h1) h2
          have hunion : TL ∪ TR = T' := by
            ext x; simp only [TL, TR, mem_union, mem_filter]
            exact ⟨fun h ↦ h.elim And.left And.left,
              fun hx ↦ (lt_or_ge x.val A).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
          have hTLR : TL.card + TR.card = b' + 3 := by
            rw [← card_union_of_disjoint hdisj, hunion, hT'card]
          by_cases hTL2 : 2 ≤ TL.card
          · by_cases hTR1 : 1 ≤ TR.card
            · obtain ⟨z, hzTR⟩ := card_pos.mp hTR1
              obtain ⟨T2, hT2sub, hT2card⟩ := exists_subset_card_eq hTL2
              have hz_not : z ∉ T2 := fun hz2 ↦
                (not_le_of_gt (mem_filter.mp (hT2sub hz2)).2) (mem_filter.mp hzTR).2
              have he3card : (insert z T2).card = 3 := by
                rw [card_insert_of_notMem hz_not, hT2card]
              have he3sub : insert z T2 ⊆ T' := insert_subset_iff.mpr
                ⟨filter_subset _ T' hzTR, hT2sub.trans (filter_subset _ T')⟩
              have hnL : ((insert z T2).filter fun x ↦ x.val < A).card = 2 := by
                have hfeq : (insert z T2).filter (fun x ↦ x.val < A) = T2 := by
                  ext x; simp only [mem_filter, mem_insert]
                  exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim (fun hxz ↦
                    absurd (hxz ▸ hxA) (not_lt_of_ge (mem_filter.mp hzTR).2)) id,
                    fun hx2 ↦ ⟨Or.inr hx2, (mem_filter.mp (hT2sub hx2)).2⟩⟩
                rw [hfeq, hT2card]
              have hc0 : c0 ⟨insert z T2, he3card⟩ = 0 := by simp only [c0, hnL]; norm_num
              have hc1 := isUniformMono_iff.mp hT'mono (insert z T2) he3card he3sub
              exact absurd (hc1.symm.trans hc0) (by decide)
            · have hTLeq : TL = T' := eq_of_subset_of_card_le (filter_subset _ T') (by omega)
              have hT_ran : ∀ x ∈ T', x ∈ Set.range ιA := fun x hx ↦ by
                have hxTL : x ∈ TL := by rwa [hTLeq]
                have hxL : x.val < A := (mem_filter.mp hxTL).2
                exact ⟨⟨x.val, hxL⟩, rfl⟩
              obtain ⟨hcard, hmono⟩ := uniformMono_preimage hc0_pullA hT'mono hT_ran
              exact hcA1 ⟨_, hcard.trans hT'card, hmono⟩
          · have hTRge : b' + 2 ≤ TR.card := by omega
            obtain ⟨TR0, hTR0sub, hTR0card⟩ := exists_subset_card_eq hTRge
            have hTR0_ran : ∀ x ∈ TR0, x ∈ Set.range ιB := fun x hx ↦ by
              have hxR : A ≤ x.val := (mem_filter.mp (hTR0sub hx)).2
              exact ⟨⟨x.val - A, by have := x.isLt; omega⟩,
                Fin.ext (by change A + (x.val - A) = x.val; omega)⟩
            obtain ⟨hcard, hmono⟩ := uniformMono_preimage hc0_pullB
              (hT'mono.subset (hTR0sub.trans (filter_subset _ T'))) hTR0_ran
            exact hcB1 ⟨_, hcard.trans hTR0card, hmono⟩

/-- **Exact arity-`3` transitive Ramsey formula**: for all `2 ≤ s` and `2 ≤ t`,
`transitiveRamsey₂ 3 s t = Nat.choose (s + t - 4) (s - 2) + 1`. -/
theorem transitiveRamsey₂_three {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    transitiveRamsey₂ 3 s t = Nat.choose (s + t - 4) (s - 2) + 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have heq1 : a + 2 + (b + 2) - 4 = a + b := by omega
  have heq2 : a + 2 - 2 = a := by omega
  rw [heq1, heq2]
  apply le_antisymm
  · exact transitiveRamsey₂_three_le a b
  · by_contra! hlt
    have hR : IsTransitiveRamsey₂ 3 (Fin (Nat.choose (a + b) a)) (a + 2) (b + 2) :=
      transitiveRamsey₂_le_iff.mp (by omega)
    obtain ⟨c, hctrans, hc0, hc1⟩ := exists_avoiding_coloring_three a b
    rcases isTransitiveRamsey₂_iff.mp hR c hctrans with h0 | h1
    exacts [hc0 h0, hc1 h1]

/-- **Exponential diagonal bound for arity `3`**: `transitiveRamsey₂ 3 n n ≤ 4 ^ n` for all
`n : ℕ`. -/
theorem transitiveRamsey₂_three_self (n : ℕ) : transitiveRamsey₂ 3 n n ≤ 4 ^ n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]
    exact Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
  · rw [transitiveRamsey₂_three hn hn, show n + n - 4 = 2 * (n - 2) by omega]
    have hch : Nat.choose (2 * (n - 2)) (n - 2) ≤ 4 ^ (n - 2) := by
      have hle : Nat.choose (2 * (n - 2)) (n - 2) ≤
          ∑ i ∈ Finset.range (2 * (n - 2) + 1), Nat.choose (2 * (n - 2)) i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose, show 2 ^ (2 * (n - 2)) = (2 ^ 2) ^ (n - 2) by rw [pow_mul]] at hle
      simpa using hle
    calc Nat.choose (2 * (n - 2)) (n - 2) + 1
        ≤ 4 ^ (n - 2) + 1 := Nat.add_le_add_right hch 1
      _ ≤ 4 ^ (n - 2) * 4 ^ 2 := by
          have hpos : 1 ≤ 4 ^ (n - 2) := Nat.one_le_pow _ _ (by norm_num)
          omega
      _ = 4 ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]

end ArityThree

/-! ### 4. Boundary and Height-1 Tower Sharpness -/

section Sharpness

/-- Sharpness witness for `Finset.transitiveRamsey₂_two`: the formula `(s - 1) * (t - 1) + 1`
fails at `s = 0`. -/
theorem not_transitiveRamsey₂_two_zero :
    transitiveRamsey₂ 2 0 1 ≠ (0 - 1) * (1 - 1) + 1 := by
  rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega))]; decide

/-- Sharpness witness for `Finset.transitiveRamsey₂_three`: the formula
`Nat.choose (s + t - 4) (s - 2) + 1` fails at `s = 1`. -/
theorem not_transitiveRamsey₂_three_one :
    transitiveRamsey₂ 3 1 2 ≠ Nat.choose (1 + 2 - 4) (1 - 2) + 1 := by
  rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega))]; decide

/-- Sharpness witness for exponential tower bounds: for `k = 1`, no linear bound
`C * n = tower 1 (C * n)` can dominate the quadratic `transitiveRamsey₂ 2 n n`. -/
theorem not_exists_const_transitiveRamsey₂_two_le_tower_one :
    ¬ ∃ C : ℕ, ∀ n : ℕ, transitiveRamsey₂ (1 + 1) n n ≤ tower 1 (C * n) := by
  rintro ⟨C, hC⟩
  have hspec := hC (C + 3)
  rw [transitiveRamsey₂_two_self (by omega), tower_one, show C + 3 - 1 = C + 2 by omega]
    at hspec
  nlinarith

end Sharpness

end Finset
