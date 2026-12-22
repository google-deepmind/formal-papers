module

public import PaperLib.Combinatorics.GraphImmersion.Conjectures
public import PaperLib.Combinatorics.GraphMinor.OddMinor

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.IntervalCases

/-!
# Gerards–Seymour Odd Hadwiger Conjecture and Low-Order Characterizations

This module defines the canonical `Prop` statement for the **Gerards–Seymour Odd Hadwiger
Conjecture** (`SimpleGraph.OddHadwigerConjecture`), establishes its universe-polymorphic
equivalences and conditional implication to Hadwiger's conjecture, characterizes odd $K_3$-minors
via non-bipartiteness for arbitrary simple graphs, and proves the conjecture unconditionally for
chromatic numbers up to `3`:

1. **Odd Hadwiger's conjecture (`SimpleGraph.OddHadwigerConjecture`)**: every finite simple graph
   $G$ contains $K_{\chi(G)}$ as an odd minor, with `_def`, `@[simp, grind =] _iff_fin`,
   universe-polymorphic `oddHadwigerConjecture_iff.{u}`, `oddHadwigerConjecture_iff_ge_one.{u}`,
   elimination lemmas, and `OddHadwigerConjecture.hadwigerConjecture`.
2. **Odd $K_3$-minor characterization (`SimpleGraph.hasOddCliqueMinor_three_iff_not_isBipartite`)**:
   an arbitrary simple graph $G$ contains $K_3$ as an odd minor if and only if $G$ is not bipartite,
   proved via König's odd-cycle theorem (`SimpleGraph.isBipartite_iff_not_exists_odd_isCycle`).
3. **Unconditional low-order Odd Hadwiger bound (`SimpleGraph.oddHadwiger_of_le_three`)**: every
   simple graph $G$ with $(t : \mathbb{N}\cup\{\infty\}) \le \chi(G)$ and $t \le 3$ contains $K_t$
   as an odd minor.
4. **Witnesses (`SimpleGraph.hasOddCliqueMinor_three_cycleGraph_five`,
   `SimpleGraph.hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four`)**: $C_5$ has
   an odd $K_3$-minor, while $C_4$ has a $K_3$-minor yet no odd $K_3$-minor.

## Main declarations

* `SimpleGraph.OddHadwigerConjecture`, `SimpleGraph.oddHadwigerConjecture_def`,
  `SimpleGraph.oddHadwigerConjecture_iff_fin`, `SimpleGraph.oddHadwigerConjecture_iff`,
  `SimpleGraph.OddHadwigerConjecture.hasOddCliqueMinor`,
  `SimpleGraph.oddHadwigerConjecture_iff_ge_one`,
  `SimpleGraph.OddHadwigerConjecture.hasOddCliqueMinor_of_le`,
  `SimpleGraph.OddHadwigerConjecture.hadwigerConjecture`.
* `SimpleGraph.hasOddCliqueMinor_three_iff_not_isBipartite`,
  `SimpleGraph.oddHadwiger_of_le_three`.
* `SimpleGraph.hasOddCliqueMinor_three_cycleGraph_five`,
  `SimpleGraph.hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four`.

## References

* Raphael Steiner, *Hadwiger's conjecture and topological bounds*, arXiv:2312.17130 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ConjectureDef

/-- **Odd Hadwiger's Conjecture (Gerards–Seymour, 1995)**: every finite simple graph $G$ contains
$K_{\chi(G)}$ as an odd minor. Defined canonically on `Fin n` with universe-polymorphic
equivalences `SimpleGraph.oddHadwigerConjecture_iff` and
`SimpleGraph.oddHadwigerConjecture_iff_ge_one`. -/
@[expose] def OddHadwigerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasOddCliqueMinor G.chromaticNumber.toNat

/-- Definitional expansion of `SimpleGraph.OddHadwigerConjecture`. -/
lemma oddHadwigerConjecture_def :
    OddHadwigerConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasOddCliqueMinor G.chromaticNumber.toNat := rfl

/-- Unfolding characterization of `SimpleGraph.OddHadwigerConjecture` on `Fin n`. -/
@[simp, grind =]
lemma oddHadwigerConjecture_iff_fin :
    OddHadwigerConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasOddCliqueMinor G.chromaticNumber.toNat := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.OddHadwigerConjecture` over arbitrary
`Fintype` vertex types `V : Type u`. -/
theorem oddHadwigerConjecture_iff.{u} :
    OddHadwigerConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.HasOddCliqueMinor G.chromaticNumber.toNat := by
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm)
    rw [chromaticNumber_congr iso] at hfin
    exact (iso.isOddMinor_congr_right).mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u})
    rw [chromaticNumber_congr iso] at hu
    exact (iso.isOddMinor_congr_right).mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.OddHadwigerConjecture`. -/
theorem OddHadwigerConjecture.hasOddCliqueMinor.{u} (h : OddHadwigerConjecture)
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.HasOddCliqueMinor G.chromaticNumber.toNat := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact oddHadwigerConjecture_iff.{u}.mp h V G

/-- Equivalence between `SimpleGraph.OddHadwigerConjecture` and the positive-integer formulation:
for every `t ≥ 1` and every finite simple graph `G` on `V : Type u` with
`(t : ℕ∞) ≤ G.chromaticNumber`, `G` contains $K_t$ as an odd minor. -/
theorem oddHadwigerConjecture_iff_ge_one.{u} :
    OddHadwigerConjecture ↔
      ∀ (t : ℕ), 1 ≤ t → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        (t : ℕ∞) ≤ G.chromaticNumber → G.HasOddCliqueMinor t := by
  constructor
  · intro h t _ V _ G hchi
    obtain ⟨hfin⟩ := nonempty_fintype V
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    have hle : t ≤ G.chromaticNumber.toNat := by
      rwa [← ENat.natCast_toNat hne_top, Nat.cast_le] at hchi
    exact (h.hasOddCliqueMinor G).mono hle
  · intro h
    refine oddHadwigerConjecture_iff.{u}.mpr fun V _ G ↦ ?_
    rcases Nat.eq_zero_or_pos G.chromaticNumber.toNat with h0 | hpos
    · rw [h0]
      exact G.hasOddCliqueMinor_zero
    · exact h G.chromaticNumber.toNat hpos V G (ENat.natCast_toNat_le_self _)

/-- Lower-bound elimination of `SimpleGraph.OddHadwigerConjecture` for any `t : ℕ` with
`(t : ℕ∞) ≤ G.chromaticNumber`. -/
theorem OddHadwigerConjecture.hasOddCliqueMinor_of_le.{u} (h : OddHadwigerConjecture)
    {V : Type u} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : (t : ℕ∞) ≤ G.chromaticNumber) : G.HasOddCliqueMinor t := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · exact G.hasOddCliqueMinor_zero
  · exact oddHadwigerConjecture_iff_ge_one.{u}.mp h t hpos V G ht

/-- Gerards–Seymour's Odd Hadwiger Conjecture implies Hadwiger's Conjecture. -/
theorem OddHadwigerConjecture.hadwigerConjecture (h : OddHadwigerConjecture) :
    HadwigerConjecture :=
  fun n G ↦ (h n G).hasCliqueMinor

end ConjectureDef

section UnconditionalLowOrder

private lemma isOddCliqueMinor_three_of_odd_isCycle {V : Type*} {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (hw : w.IsCycle) (hodd : Odd w.length) :
    G.HasOddCliqueMinor 3 := by
  classical
  obtain ⟨m, hm⟩ := hodd
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hm1 : 1 ≤ m := by omega
  let v : Fin (2 * m + 1) → V := fun i ↦ w.getVert (i.val + 1)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hlen : w.support.tail.length = 2 * m + 1 := by
      rw [List.length_tail, Walk.length_support, hm, Nat.add_sub_cancel]
    have hget : ∀ k : Fin (2 * m + 1),
        v k = w.support.tail[k.val]'(by rw [hlen]; exact k.isLt) := by
      intro k
      have hk1 : k.val + 1 ≤ w.length := by have := k.isLt; omega
      have hsup : w.getVert (k.val + 1) =
          w.support[k.val + 1]'(by rw [Walk.length_support]; omega) :=
        w.getVert_eq_support_getElem hk1
      rw [List.getElem_tail]
      exact hsup
    have hget_eq : w.support.tail[i.val]'(by rw [hlen]; exact i.isLt) =
        w.support.tail[j.val]'(by rw [hlen]; exact j.isLt) :=
      (hget i).symm.trans (hij.trans (hget j))
    exact Fin.ext (hw.support_nodup.getElem_inj_iff.mp hget_eq)
  let B : Fin 3 → Set V := fun
    | 0 => Set.range fun k : Fin (2 * m - 1) ↦ v ⟨k.val, by have := k.isLt; omega⟩
    | 1 => {v ⟨2 * m - 1, by omega⟩}
    | 2 => {v ⟨2 * m, by omega⟩}
  let c : V → Bool := fun x ↦
    if hx : ∃ k : Fin (2 * m - 1), v ⟨k.val, by have := k.isLt; omega⟩ = x then
      decide (hx.choose.val % 2 = 1)
    else false
  have hc_range : ∀ k : Fin (2 * m - 1),
      c (v ⟨k.val, by have := k.isLt; omega⟩) = decide (k.val % 2 = 1) := by
    intro k
    have hex : ∃ k' : Fin (2 * m - 1),
        v ⟨k'.val, by have := k'.isLt; omega⟩ = v ⟨k.val, by have := k.isLt; omega⟩ := ⟨k, rfl⟩
    simp only [c, hex, ↓reduceDIte, decide_eq_decide]
    have hkeq : hex.choose.val = k.val := Fin.mk.inj (hv_inj hex.choose_spec)
    rw [hkeq]
  have hc_top1 : c (v ⟨2 * m - 1, by omega⟩) = false := by
    by_cases hex : ∃ k : Fin (2 * m - 1),
        v ⟨k.val, by have := k.isLt; omega⟩ = v ⟨2 * m - 1, by omega⟩
    · obtain ⟨k, hk⟩ := hex
      have hkval := Fin.mk.inj (hv_inj hk)
      have := k.isLt
      exact absurd hkval (by omega)
    · simp [c, hex]
  have hc_top2 : c (v ⟨2 * m, by omega⟩) = false := by
    by_cases hex : ∃ k : Fin (2 * m - 1),
        v ⟨k.val, by have := k.isLt; omega⟩ = v ⟨2 * m, by omega⟩
    · obtain ⟨k, hk⟩ := hex
      have hkval := Fin.mk.inj (hv_inj hk)
      have := k.isLt
      exact absurd hkval (by omega)
    · simp [c, hex]
  have hadj_step : ∀ (k : ℕ) (hk : k + 1 < 2 * m + 1),
      G.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := by
    intro k hk
    exact w.adj_getVert_succ (by omega : k + 1 < w.length)
  have hadj_wrap : G.Adj (v ⟨2 * m, by omega⟩) (v ⟨0, by omega⟩) := by
    have hlast : v ⟨2 * m, by omega⟩ = u := by
      dsimp only [v]
      rw [show (2 * m + 1 : ℕ) = w.length by omega, w.getVert_length]
    have hfirst : v ⟨0, by omega⟩ = w.getVert 1 := rfl
    have hu1 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega : 0 < w.length)
    rw [w.getVert_zero] at hu1
    rwa [hlast, hfirst]
  refine ⟨B, c, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨v ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
    · exact ⟨v ⟨2 * m - 1, by omega⟩, rfl⟩
    · exact ⟨v ⟨2 * m, by omega⟩, rfl⟩
  · intro i
    fin_cases i
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩⟩⟩
      have hreach0 : ∀ (k : ℕ) (hk : k < 2 * m - 1),
          ((G.cutSubgraph c).induce (B 0)).Reachable
            ⟨v ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
            ⟨v ⟨k, by omega⟩, ⟨⟨k, hk⟩, rfl⟩⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          exact Reachable.refl _
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hstep_adj : ((G.cutSubgraph c).induce (B 0)).Adj
              ⟨v ⟨k, by omega⟩, ⟨⟨k, by omega⟩, rfl⟩⟩
              ⟨v ⟨k + 1, by omega⟩, ⟨⟨k + 1, hk⟩, rfl⟩⟩ := by
            change G.Adj (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩) ∧
              c (v ⟨k, by omega⟩) ≠ c (v ⟨k + 1, by omega⟩)
            refine ⟨hadj_step k (by omega), ?_⟩
            have hc1 := hc_range ⟨k, by omega⟩
            have hc2 := hc_range ⟨k + 1, hk⟩
            dsimp only at hc1 hc2
            rw [hc1, hc2]
            simp only [ne_eq, decide_eq_decide]
            omega
          exact hprev.trans hstep_adj.reachable
      rcases ha with ⟨ka, rfl⟩
      rcases hb with ⟨kb, rfl⟩
      exact (hreach0 ka.val ka.isLt).symm.trans (hreach0 kb.val kb.isLt)
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v ⟨2 * m - 1, by omega⟩, rfl⟩⟩⟩
      simp only [B, Set.mem_singleton_iff] at ha hb
      subst ha hb
      rfl
    · rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v ⟨2 * m, by omega⟩, rfl⟩⟩⟩
      simp only [B, Set.mem_singleton_iff] at ha hb
      subst ha hb
      rfl
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp only [B, Set.mem_range, Set.mem_singleton_iff] at hxi hxj
    · exact hij rfl
    · obtain ⟨k, rfl⟩ := hxi
      have hk := Fin.mk.inj (hv_inj hxj)
      have := k.isLt
      omega
    · obtain ⟨k, rfl⟩ := hxi
      have hk := Fin.mk.inj (hv_inj hxj)
      have := k.isLt
      omega
    · obtain ⟨k, rfl⟩ := hxj
      have hk := Fin.mk.inj (hv_inj hxi)
      have := k.isLt
      omega
    · exact hij rfl
    · have hk := Fin.mk.inj (hv_inj (hxi.symm.trans hxj))
      omega
    · obtain ⟨k, rfl⟩ := hxj
      have hk := Fin.mk.inj (hv_inj hxi)
      have := k.isLt
      omega
    · have hk := Fin.mk.inj (hv_inj (hxi.symm.trans hxj))
      omega
    · exact hij rfl
  · intro i j hij
    have hstep_penult : G.Adj (v ⟨2 * m - 2, by omega⟩) (v ⟨2 * m - 1, by omega⟩) := by
      have h := hadj_step (2 * m - 2) (by omega)
      rwa [show (⟨2 * m - 2 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m - 1, by omega⟩
        from Fin.ext (by dsimp; omega)] at h
    have hstep_last : G.Adj (v ⟨2 * m - 1, by omega⟩) (v ⟨2 * m, by omega⟩) := by
      have h := hadj_step (2 * m - 1) (by omega)
      rwa [show (⟨2 * m - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩
        from Fin.ext (by dsimp; omega)] at h
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨v ⟨2 * m - 2, by omega⟩, ⟨⟨2 * m - 2, by omega⟩, rfl⟩,
        v ⟨2 * m - 1, by omega⟩, rfl, hstep_penult, ?_⟩
      have hc1 := hc_range ⟨2 * m - 2, by omega⟩
      dsimp only at hc1
      rw [hc1, hc_top1]
      simp only [decide_eq_false_iff_not]
      omega
    · refine ⟨v ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩,
        v ⟨2 * m, by omega⟩, rfl, hadj_wrap.symm, ?_⟩
      have hc0 := hc_range ⟨0, by omega⟩
      dsimp only at hc0
      rw [hc0, hc_top2]
      simp
    · refine ⟨v ⟨2 * m - 1, by omega⟩, rfl,
        v ⟨2 * m - 2, by omega⟩, ⟨⟨2 * m - 2, by omega⟩, rfl⟩, hstep_penult.symm, ?_⟩
      have hc1 := hc_range ⟨2 * m - 2, by omega⟩
      dsimp only at hc1
      rw [hc_top1, hc1]
      simp only [false_eq_decide_iff]
      omega
    · exact absurd rfl hij
    · exact ⟨v ⟨2 * m - 1, by omega⟩, rfl, v ⟨2 * m, by omega⟩, rfl,
        hstep_last, hc_top1.trans hc_top2.symm⟩
    · refine ⟨v ⟨2 * m, by omega⟩, rfl,
        v ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, hadj_wrap, ?_⟩
      have hc0 := hc_range ⟨0, by omega⟩
      dsimp only at hc0
      rw [hc_top2, hc0]
      simp
    · exact ⟨v ⟨2 * m, by omega⟩, rfl, v ⟨2 * m - 1, by omega⟩, rfl,
        hstep_last.symm, hc_top2.trans hc_top1.symm⟩
    · exact absurd rfl hij

/-- **Odd-$K_3$ minor characterization**: an arbitrary simple graph $G$ contains $K_3$ as an odd
minor if and only if $G$ is not bipartite. -/
theorem hasOddCliqueMinor_three_iff_not_isBipartite {V : Type*} {G : SimpleGraph V} :
    G.HasOddCliqueMinor 3 ↔ ¬ G.IsBipartite := by
  refine ⟨fun h hbip ↦ hbip.not_hasOddCliqueMinor_three h, fun hnb ↦ ?_⟩
  rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
  push Not at hnb
  obtain ⟨u, w, hw, hodd⟩ := hnb
  exact isOddCliqueMinor_three_of_odd_isCycle hw hodd

/-- **Unconditional low-order Odd Hadwiger theorem (`t ≤ 3`)**: for every simple graph $G$ on an
arbitrary vertex type $V$ and every $t \le 3$, if $(t : \mathbb{N}\cup\{\infty\}) \le \chi(G)$,
then $G$ contains $K_t$ as an odd minor. -/
theorem oddHadwiger_of_le_three {V : Type*} {G : SimpleGraph V} {t : ℕ} (ht : t ≤ 3)
    (hchi : (t : ℕ∞) ≤ G.chromaticNumber) : G.HasOddCliqueMinor t := by
  interval_cases t
  · exact G.hasOddCliqueMinor_zero
  · refine G.hasOddCliqueMinor_one_iff.mpr ?_
    by_contra hemp
    have hnot : IsEmpty V := not_nonempty_iff.mp hemp
    have h0 : G.chromaticNumber = 0 := G.chromaticNumber_eq_zero_of_isEmpty
    rw [h0] at hchi
    norm_cast at hchi
  · refine G.hasOddCliqueMinor_two_iff_ne_bot.mpr ?_
    rintro rfl
    by_cases hne : Nonempty V
    · rw [chromaticNumber_bot] at hchi
      norm_cast at hchi
    · have hnot : IsEmpty V := not_nonempty_iff.mp hne
      rw [chromaticNumber_eq_zero_of_isEmpty] at hchi
      norm_cast at hchi
  · refine hasOddCliqueMinor_three_iff_not_isBipartite.mpr fun hbip ↦ ?_
    have hle : G.chromaticNumber ≤ 2 := chromaticNumber_le_two_iff_isBipartite.mpr hbip
    have h32 : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hchi.trans hle
    norm_cast at h32

end UnconditionalLowOrder

section Witnesses

/-- Positive witness: the $5$-cycle $C_5$ is non-bipartite and contains an odd $K_3$-minor. -/
theorem hasOddCliqueMinor_three_cycleGraph_five : (cycleGraph 5).HasOddCliqueMinor 3 :=
  hasOddCliqueMinor_three_iff_not_isBipartite.mpr fun hbip ↦ by
    obtain ⟨f⟩ := hbip
    have h01 : f 0 ≠ f 1 := f.valid (by rw [cycleGraph_adj]; decide)
    have h12 : f 1 ≠ f 2 := f.valid (by rw [cycleGraph_adj]; decide)
    have h23 : f 2 ≠ f 3 := f.valid (by rw [cycleGraph_adj]; decide)
    have h34 : f 3 ≠ f 4 := f.valid (by rw [cycleGraph_adj]; decide)
    have h40 : f 4 ≠ f 0 := f.valid (by rw [cycleGraph_adj]; decide)
    omega

/-- Separation witness: the $4$-cycle $C_4$ contains $K_3$ as an ordinary minor (via contracting
one edge) yet contains no odd $K_3$-minor (since $C_4$ is bipartite). -/
theorem hasCliqueMinor_three_and_not_hasOddCliqueMinor_three_cycleGraph_four :
    (cycleGraph 4).HasCliqueMinor 3 ∧ ¬ (cycleGraph 4).HasOddCliqueMinor 3 := by
  refine ⟨?_, ?_⟩
  · exact (isStepMinor_completeGraph_fin3_cycleGraph_four).isMinor
  · intro h
    exact (IsBipartite.cycleGraph_of_even (by decide)).not_hasOddCliqueMinor_three h

end Witnesses

end SimpleGraph
