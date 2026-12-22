module

public import PaperLib.Combinatorics.SetFamily.Shifting
public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import PaperLib.Combinatorics.SetFamily.HiltonMilner
import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kneser Reduction Homomorphisms, Fractional Tightness, and Stahl's Conjecture

This module develops Stahl's reduction homomorphism between Kneser graphs, states Stahl's
conjecture (`SimpleGraph.StahlConjecture`) on the multi-chromatic numbers of Kneser graphs
`kneserGraph (Fin n) k`, establishes general upper, fractional, and ceiling lower bounds, proves
the Hilton–Milner characterization of equality in the fractional lower bound, and proves the
principal unconditionally settled parameter regimes of Stahl's conjecture:

1. **Stahl's Kneser reduction homomorphism**: `SimpleGraph.kneserGraphHomSubTwo` constructing a
   graph homomorphism `kneserGraph (Fin n) k →g kneserGraph (Fin (n - 2)) (k - 1)` for `2 ≤ k` and
   `n ≠ k`, sharpness at `n = k` (`SimpleGraph.isEmpty_hom_kneserGraph_self_sub_two`), the
   multi-colorability reduction `SimpleGraph.MultiColorable.sub_two_pred`, and the step inequality
   `G.multiChromaticNumber (k - 1) + 2 ≤ G.multiChromaticNumber k` on graphs with an edge
   (`SimpleGraph.multiChromaticNumber_pred_add_two_le`).
2. **Stahl's conjecture and general bounds**: `SimpleGraph.StahlConjecture`, Stahl's upper bound
   `SimpleGraph.multiChromaticNumber_kneserGraph_le`, reduction to the maximal remainder
   `r = k - 1` (`SimpleGraph.multiChromaticNumber_kneserGraph_eq_of_r_eq_pred`), and the
   Erdős–Ko–Rado multiplicative, rational, real, natural-division, and integer-ceiling lower bounds.
3. **Star color-class infrastructure and fractional equality**: `SimpleGraph.kneserColorClassFamily`
   with Erdős–Ko–Rado and Hilton–Milner cardinality bounds, the reusable star-deletion reduction
   `SimpleGraph.multiColorable_kneserGraph_pred_of_lt_card_isStarFamily`, and the characterization
   `((kneserGraph (Fin n) k).multiChromaticNumber k' : ℚ) = (k' * n : ℚ) / k ↔ k ∣ k'` for
   `1 ≤ k`, `2 * k + 1 ≤ n`, and `1 ≤ k'`
   (`SimpleGraph.multiChromaticNumber_kneserGraph_eq_div_iff_dvd`).
4. **Unconditionally proved cases of Stahl's conjecture**: singleton Kneser graphs (`k = 1`),
   bipartite Kneser graphs (`n = 2 * k`), odd graphs (`n = 2 * k + 1`), multiples `k' = q * k`,
   sub-uniform parameters `k' = k - r` via Lovász's Kneser theorem, and uniformities `k = 2` and
   `k = 3` for all `q ≥ 1` and remainders `r` via Hilton–Milner incidence deficits and star
   deletion.

## Main declarations

- **Kneser reduction**: `SimpleGraph.kneserGraphHomSubTwo`,
  `SimpleGraph.isEmpty_hom_kneserGraph_self_sub_two`, `SimpleGraph.MultiColorable.sub_two_pred`,
  `SimpleGraph.multiChromaticNumber_pred_add_two_le`.
- **Stahl's conjecture & bounds**: `SimpleGraph.StahlConjecture`, `SimpleGraph.stahlConjecture_def`,
  `SimpleGraph.stahlConjecture_iff`, `SimpleGraph.multiColorable_kneserGraph_sub_two_mul`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_le`, `SimpleGraph.kneserGraph_exists_adj`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_eq_of_r_eq_pred`,
  `SimpleGraph.mul_le_multiChromaticNumber_kneserGraph_mul`,
  `SimpleGraph.div_le_multiChromaticNumber_kneserGraph_rat`,
  `SimpleGraph.div_le_multiChromaticNumber_kneserGraph_real`,
  `SimpleGraph.sub_div_le_multiChromaticNumber_kneserGraph`,
  `SimpleGraph.ceil_div_le_multiChromaticNumber_kneserGraph_int`.
- **Star color classes & fractional tightness**: `Set.instDecidableIsStarFamilyCoeFinset`,
  `SimpleGraph.kneserColorClassFamily`, `SimpleGraph.card_kneserColorClassFamily`,
  `SimpleGraph.mem_kneserColorClassFamily`, `SimpleGraph.sized_kneserColorClassFamily`,
  `SimpleGraph.intersecting_kneserColorClassFamily`, `SimpleGraph.card_kneserColorClassFamily_le`,
  `SimpleGraph.card_kneserColorClassFamily_le_hiltonMilner_of_not_isStarFamily`,
  `SimpleGraph.sum_card_kneserColorClassFamily`,
  `SimpleGraph.choose_mul_le_add_hiltonMilner_of_multiColoring`,
  `SimpleGraph.multiColorable_kneserGraph_pred_of_lt_card_isStarFamily`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_mul_eq_iff_dvd`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_eq_div_iff_dvd`.
- **Proved special cases**: `SimpleGraph.multiChromaticNumber_kneserGraph_one`,
  `SimpleGraph.colorable_two_kneserGraph_two_mul`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_two_mul`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_two_mul_add_one`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_mul`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_sub`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_two`,
  `SimpleGraph.multiChromaticNumber_kneserGraph_three`.

## References

* Jan van den Heuvel, Xinyi Xu, *Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture*,
  arXiv:2407.05730 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Set

/-- Decidability of `Set.IsStarFamily` on a finite family `ℱ : Finset (Finset α)` over a finite
ground type `α` with decidable equality. -/
instance instDecidableIsStarFamilyCoeFinset {α : Type*} [Fintype α] [DecidableEq α]
    (ℱ : Finset (Finset α)) : Decidable (Set.IsStarFamily (ℱ : Set (Finset α))) :=
  decidable_of_iff (∃ x₀ : α, ∀ A ∈ ℱ, x₀ ∈ A) (by simp [Set.isStarFamily_iff])

end Set

namespace SimpleGraph

/-! ### 1. Stahl's Kneser Reduction Homomorphism and Step Bound -/

section KneserReduction

private def stahlRawImg {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (S : {s : Finset (Fin n) // s.card = k}) : Finset (Fin n) :=
  let top1 : Fin n := ⟨n - 2, by omega⟩
  let top2 : Fin n := ⟨n - 1, by omega⟩
  if top1 ∈ S.val ∧ top2 ∈ S.val then
    have hne : (Finset.univ \ S.val).Nonempty := Finset.card_pos.mp <| by
      rw [Finset.card_sdiff_of_subset
          (Finset.subset_univ S.val), Finset.card_univ, Fintype.card_fin,
        S.property]
      omega
    insert ((Finset.univ \ S.val).max' hne) ((S.val.erase top1).erase top2)
  else
    S.val.erase (S.val.max' (Finset.card_pos.mp (by have := S.property; omega)))

private lemma stahlRawImg_spec {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (S : {s : Finset (Fin n) // s.card = k}) :
    (stahlRawImg hk hn S).card = k - 1 ∧ ∀ y ∈ stahlRawImg hk hn S, y.val < n - 2 := by
  dsimp only [stahlRawImg]
  split_ifs with htop
  · set top1 : Fin n := ⟨n - 2, by omega⟩
    set top2 : Fin n := ⟨n - 1, by omega⟩
    have hne : (Finset.univ \ S.val).Nonempty := Finset.card_pos.mp <| by
      rw [Finset.card_sdiff_of_subset
          (Finset.subset_univ S.val), Finset.card_univ, Fintype.card_fin,
        S.property]
      omega
    set x := (Finset.univ \ S.val).max' hne
    have hx_not : x ∉ S.val := (Finset.mem_sdiff.mp (Finset.max'_mem _ hne)).2
    have h12 : top2 ≠ top1 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [top1, top2] at hv; omega
    have htop2_er : top2 ∈ S.val.erase top1 := Finset.mem_erase.mpr ⟨h12, htop.2⟩
    have hx_er : x ∉ (S.val.erase top1).erase top2 := fun hx ↦
      hx_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hx_er, Finset.card_erase_of_mem htop2_er,
        Finset.card_erase_of_mem htop.1, S.property]
      omega
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · have hx1 : x.val ≠ n - 2 := fun h ↦ hx_not ((Fin.ext h : x = top1) ▸ htop.1)
        have hx2 : x.val ≠ n - 1 := fun h ↦ hx_not ((Fin.ext h : x = top2) ▸ htop.2)
        have hlt := x.isLt; omega
      · obtain ⟨hy2, hy'⟩ := Finset.mem_erase.mp hy
        obtain ⟨hy1, _⟩ := Finset.mem_erase.mp hy'
        have hv1 : y.val ≠ n - 2 := fun h ↦ hy1 (Fin.ext h)
        have hv2 : y.val ≠ n - 1 := fun h ↦ hy2 (Fin.ext h)
        have hlt := y.isLt; omega
  · have hSne : S.val.Nonempty := Finset.card_pos.mp (by have := S.property; omega)
    set m := S.val.max' hSne
    have hm : m ∈ S.val := Finset.max'_mem S.val hSne
    refine ⟨by rw [Finset.card_erase_of_mem hm, S.property], fun y hy ↦ ?_⟩
    rw [Finset.mem_erase] at hy
    have hlt_ym : y < m := lt_of_le_of_ne (Finset.le_max' S.val y hy.2) hy.1
    have hv_lt : y.val < m.val := hlt_ym
    have hm_lt : m.val < n := m.isLt
    by_contra! hge
    exact htop ⟨(Fin.ext (by dsimp only; omega) : y = ⟨n - 2, by omega⟩) ▸ hy.2,
      (Fin.ext (by dsimp only; omega) : m = ⟨n - 1, by omega⟩) ▸ hm⟩

private lemma stahlRawImg_disjoint_mixed {n k : ℕ} (hk : 2 ≤ k)
    {S₁ S₂ : {s : Finset (Fin n) // s.card = k}} (hdisj : Disjoint S₁.val S₂.val)
    (hne : (Finset.univ \ S₁.val).Nonempty) (top1 top2 : Fin n) :
    Disjoint (insert ((Finset.univ \ S₁.val).max' hne) ((S₁.val.erase top1).erase top2))
      (S₂.val.erase (S₂.val.max' (Finset.card_pos.mp (by have := S₂.property; omega)))) := by
  set x := (Finset.univ \ S₁.val).max' hne
  have hS₂ne : S₂.val.Nonempty := Finset.card_pos.mp (by have := S₂.property; omega)
  set m₂ := S₂.val.max' hS₂ne
  have hm₂_mem : m₂ ∈ Finset.univ \ S₁.val := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ m₂, Finset.disjoint_right.mp hdisj (Finset.max'_mem S₂.val hS₂ne)⟩
  have hm₂_le_x : m₂ ≤ x := Finset.le_max' (Finset.univ \ S₁.val) m₂ hm₂_mem
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  obtain ⟨hzm₂, hzS₂⟩ := Finset.mem_erase.mp hz₂
  have hz_lt_x : z < x := (lt_of_le_of_ne (Finset.le_max' S₂.val z hzS₂) hzm₂).trans_le hm₂_le_x
  rcases Finset.mem_insert.mp hz₁ with rfl | hz₁'
  · exact lt_irrefl _ hz_lt_x
  · exact Finset.disjoint_left.mp hdisj
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz₁')) hzS₂

private noncomputable def stahlVertex {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (S : {s : Finset (Fin n) // s.card = k}) : {t : Finset (Fin (n - 2)) // t.card = k - 1} :=
  let ι : Fin (n - 2) ↪ Fin n :=
    ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  ⟨(stahlRawImg hk hn S).preimage ι ι.injective.injOn, by
    obtain ⟨hcard, hmem⟩ := stahlRawImg_spec hk hn S
    have hmap : ((stahlRawImg hk hn S).preimage ι ι.injective.injOn).map ι =
        stahlRawImg hk hn S := by
      ext y; simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨j, hj, hjy⟩ ↦ hjy ▸ hj, fun hy ↦ ⟨⟨y.val, hmem y hy⟩, hy, rfl⟩⟩
    rw [← Finset.card_map ι, hmap, hcard]⟩

/-- **Stahl's Kneser reduction homomorphism** (Stahl, 1976): for `2 ≤ k` and `n ≠ k`, there is a
graph homomorphism from `kneserGraph (Fin n) k` to `kneserGraph (Fin (n - 2)) (k - 1)`. -/
noncomputable def kneserGraphHomSubTwo {n k : ℕ} (hk : 2 ≤ k) (hnk : n ≠ k) :
    kneserGraph (Fin n) k →g kneserGraph (Fin (n - 2)) (k - 1) :=
  if hlt : n < k then
    { toFun := fun S ↦ False.elim <| by
        have hle : S.val.card ≤ n := by simpa using S.val.card_le_univ
        have hcard := S.property; omega
      map_rel' := fun {S _} _ ↦ False.elim <| by
        have hle : S.val.card ≤ n := by simpa using S.val.card_le_univ
        have hcard := S.property; omega }
  else
    let hn : k + 1 ≤ n := by omega
    { toFun := stahlVertex hk hn
      map_rel' := fun {S₁ S₂} hadj ↦ by
        have hdisj : Disjoint S₁.val S₂.val := hadj.2
        refine (kneserGraph_adj_iff_disjoint (by omega : 1 ≤ k - 1)
          (stahlVertex hk hn S₁) (stahlVertex hk hn S₂)).mpr ?_
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
        dsimp only [stahlVertex] at hj₁ hj₂
        rw [Finset.mem_preimage] at hj₁ hj₂
        have hraw : Disjoint (stahlRawImg hk hn S₁) (stahlRawImg hk hn S₂) := by
          dsimp only [stahlRawImg]
          split_ifs with h₁ h₂
          · exact False.elim (Finset.disjoint_left.mp hdisj h₁.1 h₂.1)
          · exact stahlRawImg_disjoint_mixed hk hdisj _ _ _
          · exact (stahlRawImg_disjoint_mixed hk hdisj.symm _ _ _).symm
          · exact hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        exact Finset.disjoint_left.mp hraw hj₁ hj₂ }

/-- Sharpness of `n ≠ k` in `SimpleGraph.kneserGraphHomSubTwo`: for `2 ≤ k`, no graph homomorphism
exists from `kneserGraph (Fin k) k` to `kneserGraph (Fin (k - 2)) (k - 1)`. -/
theorem isEmpty_hom_kneserGraph_self_sub_two {k : ℕ} (hk : 2 ≤ k) :
    IsEmpty (kneserGraph (Fin k) k →g kneserGraph (Fin (k - 2)) (k - 1)) := by
  refine ⟨fun f ↦ ?_⟩
  let u : {s : Finset (Fin k) // s.card = k} := ⟨Finset.univ, by simp⟩
  have hle : (f u).val.card ≤ k - 2 := by simpa using (f u).val.card_le_univ
  have hcard : (f u).val.card = k - 1 := (f u).property
  omega

/-- If `G` is `(n, k)`-colorable with `2 ≤ k` and `n ≠ k`, then `G` is
`(n - 2, k - 1)`-colorable. -/
theorem MultiColorable.sub_two_pred {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    (hk : 2 ≤ k) (hnk : n ≠ k) (h : G.MultiColorable n k) :
    G.MultiColorable (n - 2) (k - 1) := by
  obtain ⟨f⟩ := (multiColorable_iff_nonempty_hom_kneserGraph (by omega : 1 ≤ k)).mp h
  exact (multiColorable_iff_nonempty_hom_kneserGraph (by omega : 1 ≤ k - 1)).mpr
    ⟨(kneserGraphHomSubTwo hk hnk).comp f⟩

/-- **Stahl's multi-chromatic step inequality**: for any finite simple graph `G` containing at
least one edge and any `2 ≤ k`, `G.multiChromaticNumber (k - 1) + 2 ≤ G.multiChromaticNumber k`. -/
theorem multiChromaticNumber_pred_add_two_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) {k : ℕ} (hk : 2 ≤ k) :
    G.multiChromaticNumber (k - 1) + 2 ≤ G.multiChromaticNumber k := by
  have hspec := G.multiChromaticNumber_spec k
  have h2k : 2 * k ≤ G.multiChromaticNumber k :=
    two_mul_le_of_adj_of_multiColorable hadj hspec
  have hle : G.multiChromaticNumber (k - 1) ≤ G.multiChromaticNumber k - 2 :=
    multiChromaticNumber_le (hspec.sub_two_pred hk (by omega))
  omega

end KneserReduction

/-! ### 2. Stahl's Conjecture and General Bounds -/

section StahlBounds

/-- **Stahl's conjecture** (S. Stahl, "$n$-Tuple colorings and associated graphs",
*J. Combin. Theory Ser. B* 20(2), 185–203, 1976): for all natural numbers `n`, `k`, `q`, `r` with
`1 ≤ k`, `2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`, the `(q * k - r)`-th multi-chromatic number of
`kneserGraph (Fin n) k` equals `q * n - 2 * r`. -/
@[expose]
def StahlConjecture : Prop :=
  ∀ ⦃n k q r : ℕ⦄, 1 ≤ k → 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r

/-- Definitional unfolding of `SimpleGraph.StahlConjecture`. -/
theorem stahlConjecture_def :
    StahlConjecture =
      (∀ ⦃n k q r : ℕ⦄, 1 ≤ k → 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r) := rfl

@[grind =]
theorem stahlConjecture_iff :
    StahlConjecture ↔
      ∀ ⦃n k q r : ℕ⦄, 1 ≤ k → 2 * k ≤ n → 1 ≤ q → r ≤ k - 1 →
        (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := Iff.rfl

/-- **Stahl's `(q * n - 2 * r, q * k - r)`-coloring of `kneserGraph (Fin n) k`**: for `1 ≤ k`,
`2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`, `kneserGraph (Fin n) k` is
`(q * n - 2 * r, q * k - r)`-colorable. -/
theorem multiColorable_kneserGraph_sub_two_mul {n k q r : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    (kneserGraph (Fin n) k).MultiColorable (q * n - 2 * r) (q * k - r) := by
  have hqk : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
  have hqn : 2 * (q * k) ≤ q * n := by
    calc 2 * (q * k) = q * (2 * k) := by ring
      _ ≤ q * n := Nat.mul_le_mul_left q hn
  induction r with
  | zero => simpa using (kneserGraph_multiColorable_self n k).nsmul q
  | succ r ih =>
    have hstep := (ih (by omega)).sub_two_pred (by omega : 2 ≤ q * k - r)
      (by omega : q * n - 2 * r ≠ q * k - r)
    rwa [show q * n - 2 * r - 2 = q * n - 2 * (r + 1) by omega,
      show q * k - r - 1 = q * k - (r + 1) by omega] at hstep

/-- **Stahl's general upper bound**: for `1 ≤ k`, `2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`,
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤ q * n - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_le {n k q r : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) ≤ q * n - 2 * r :=
  multiChromaticNumber_le (multiColorable_kneserGraph_sub_two_mul hk hn hq hr)

/-- Whenever `1 ≤ k` and `2 * k ≤ n`, the Kneser graph `kneserGraph (Fin n) k` contains at least
one edge. -/
theorem kneserGraph_exists_adj {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∃ u v, (kneserGraph (Fin n) k).Adj u v := by
  let emb₁ : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb₂ : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨k + i.val, by omega⟩, fun a b h ↦ by
      have hv : k + a.val = k + b.val := congrArg Fin.val h; exact Fin.ext (by omega)⟩
  refine ⟨⟨Finset.univ.map emb₁, by simp⟩, ⟨Finset.univ.map emb₂, by simp⟩, ?_⟩
  refine (kneserGraph_adj_iff_disjoint hk _ _).mpr (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp hx₂
  have hv : k + i₂.val = i₁.val := congrArg Fin.val heq
  omega

/-- **Reduction of Stahl's conjecture to the maximal remainder `r = k - 1`**: if
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1)` holds for
fixed `(n, k, q)` with `1 ≤ k`, `2 * k ≤ n`, and `1 ≤ q`, then equality holds for every remainder
`r ≤ k - 1`. -/
theorem multiChromaticNumber_kneserGraph_eq_of_r_eq_pred {n k q : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q)
    (hpred : (kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1)) = q * n - 2 * (k - 1))
    {r : ℕ} (hr : r ≤ k - 1) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) = q * n - 2 * r := by
  refine le_antisymm (multiChromaticNumber_kneserGraph_le hk hn hq hr) ?_
  obtain ⟨u, v, hadj⟩ := kneserGraph_exists_adj hk hn
  have hqk : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
  have hqn : 2 * (q * k) ≤ q * n := by
    calc 2 * (q * k) = q * (2 * k) := by ring
      _ ≤ q * n := Nat.mul_le_mul_left q hn
  suffices haux : ∀ d ≤ k - 1, q * n - 2 * (k - 1 - d) ≤
      (kneserGraph (Fin n) k).multiChromaticNumber (q * k - (k - 1 - d)) by
    have hd := haux (k - 1 - r) (by omega)
    rwa [show k - 1 - (k - 1 - r) = r by omega] at hd
  intro d hd
  induction d with
  | zero => simp [hpred]
  | succ d ih =>
    have ih' := ih (by omega)
    set r' := k - 1 - (d + 1)
    have hstep := multiChromaticNumber_pred_add_two_le hadj (k := q * k - r') (by omega)
    rw [show q * k - r' - 1 = q * k - (k - 1 - d) by omega] at hstep
    omega

/-- **Multiplicative Erdős–Ko–Rado lower bound** on Kneser multi-chromatic numbers: for `1 ≤ k`,
`2 * k ≤ n`, and any `k' : ℕ`, `k' * n ≤ (kneserGraph (Fin n) k).multiChromaticNumber k' * k`. -/
theorem mul_le_multiChromaticNumber_kneserGraph_mul {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (k' : ℕ) :
    k' * n ≤ (kneserGraph (Fin n) k).multiChromaticNumber k' * k := by
  have hcard := card_mul_le_multiChromaticNumber_mul_indepNum (kneserGraph (Fin n) k) k'
  rw [card_finset_card_eq, indepNum_kneserGraph hk (by simpa using hn), Fintype.card_fin] at hcard
  have habs := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at habs
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (n := n - 1) (k := k - 1) (by omega))
  calc
    k' * n * (n - 1).choose (k - 1) = k' * (n * (n - 1).choose (k - 1)) := by ring
    _ = k' * (n.choose k * k) := by rw [habs]
    _ = (k' * n.choose k) * k := by ring
    _ ≤ ((kneserGraph (Fin n) k).multiChromaticNumber k' * (n - 1).choose (k - 1)) * k :=
          Nat.mul_le_mul_right k hcard
    _ = ((kneserGraph (Fin n) k).multiChromaticNumber k' * k) * (n - 1).choose (k - 1) := by ring

/-- **Rational Erdős–Ko–Rado fractional lower bound** on Kneser multi-chromatic numbers: for
`1 ≤ k`, `2 * k ≤ n`, and `k' : ℕ`,
`(k' * n : ℚ) / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber k'`. -/
theorem div_le_multiChromaticNumber_kneserGraph_rat {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (k' : ℕ) :
    (k' * n : ℚ) / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber k' := by
  rw [div_le_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)]
  exact_mod_cast mul_le_multiChromaticNumber_kneserGraph_mul hk hn k'

/-- **Real Erdős–Ko–Rado fractional lower bound** on Kneser multi-chromatic numbers: for `1 ≤ k`,
`2 * k ≤ n`, and `k' : ℕ`,
`(k' * n : ℝ) / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber k'`. -/
theorem div_le_multiChromaticNumber_kneserGraph_real {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (k' : ℕ) :
    (k' * n : ℝ) / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber k' := by
  rw [div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  exact_mod_cast mul_le_multiChromaticNumber_kneserGraph_mul hk hn k'

/-- **Natural-division Erdős–Ko–Rado lower bound** in Stahl's parametrization: for `1 ≤ k`,
`2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`,
`q * n - r * n / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)`. -/
theorem sub_div_le_multiChromaticNumber_kneserGraph {n k q r : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    q * n - r * n / k ≤ (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) := by
  set m := (kneserGraph (Fin n) k).multiChromaticNumber (q * k - r)
  have hmul := mul_le_multiChromaticNumber_kneserGraph_mul hk hn (q * k - r)
  have hrqk : r ≤ q * k := by
    have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
    omega
  have hrn : r * n ≤ q * k * n := Nat.mul_le_mul_right n hrqk
  rw [Nat.sub_mul] at hmul
  have hadd : q * n * k ≤ m * k + r * n := by
    calc q * n * k = q * k * n - r * n + r * n := by rw [Nat.sub_add_cancel hrn]; ring
      _ ≤ m * k + r * n := Nat.add_le_add_right hmul _
  have hdiv := Nat.div_add_mod (r * n) k
  have hmod : r * n % k < k := Nat.mod_lt (r * n) hk
  have hlt : q * n < m + r * n / k + 1 := Nat.lt_of_mul_lt_mul_right (a := k) <| by
    calc q * n * k ≤ m * k + (k * (r * n / k) + r * n % k) := by rwa [hdiv]
      _ < m * k + (k * (r * n / k) + k) := by omega
      _ = (m + r * n / k + 1) * k := by ring
  omega

/-- **Integer ceiling lower bound and floor-deficit identities** in Stahl's parametrization: for
`1 ≤ k`, `2 * k ≤ n`, `1 ≤ q`, and `r ≤ k - 1`,
`⌈(((q * k - r : ℕ) * n : ℚ) / k)⌉ ≤ ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ)`
with `⌈(((q * k - r : ℕ) * n : ℚ) / k)⌉ = q * n - ⌊(r * n : ℚ) / k⌋ =
q * n - 2 * r - ⌊(r * (n - 2 * k) : ℚ) / k⌋`. -/
theorem ceil_div_le_multiChromaticNumber_kneserGraph_int {n k q r : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) (hq : 1 ≤ q) (hr : r ≤ k - 1) :
    ⌈(((q * k - r : ℕ) * n : ℚ) / k)⌉ ≤
        ((kneserGraph (Fin n) k).multiChromaticNumber (q * k - r) : ℤ) ∧
      ⌈(((q * k - r : ℕ) * n : ℚ) / k)⌉ = (q * n : ℤ) - ⌊((r * n : ℚ) / k)⌋ ∧
      (q * n : ℤ) - ⌊((r * n : ℚ) / k)⌋ =
        (q * n : ℤ) - 2 * r - ⌊((r * (n - 2 * k) : ℚ) / k)⌋ := by
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hrqk : r ≤ q * k := by
    have : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.ceil_le]
    exact_mod_cast div_le_multiChromaticNumber_kneserGraph_rat hk hn (q * k - r)
  · have hq_sub : (((q * k - r : ℕ) * n : ℚ) / k) =
        ((q * n : ℤ) : ℚ) + (-((r * n : ℚ) / k)) := by
      rw [Nat.cast_sub hrqk]; push_cast; field_simp; ring
    rw [hq_sub, Int.ceil_intCast_add, Int.ceil_neg, sub_eq_add_neg]
  · have hfloor_eq : ((r * n : ℚ) / k) =
        ((2 * (r : ℤ) : ℤ) : ℚ) + ((r * (n - 2 * k) : ℚ) / k) := by
      push_cast; field_simp; ring
    rw [hfloor_eq, Int.floor_intCast_add]; ring

end StahlBounds

/-! ### 3. Star Color-Class Infrastructure and Fractional Equality Characterization -/

section FractionalEquality

/-- Underlying set family `Finset (Finset (Fin n))` of the color class of `a : α` under a proper
`k'`-multi-coloring `C` of `kneserGraph (Fin n) k`. -/
@[expose]
def kneserColorClassFamily {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) : Finset (Finset (Fin n)) :=
  (C.colorClassFinset a).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `SimpleGraph.kneserColorClassFamily`. -/
theorem kneserColorClassFamily_def {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) :
    kneserColorClassFamily C a =
      (C.colorClassFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

@[simp]
theorem card_kneserColorClassFamily {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) :
    (kneserColorClassFamily C a).card = (C.colorClassFinset a).card :=
  Finset.card_map _

@[simp, grind =]
theorem mem_kneserColorClassFamily {n k k' : ℕ} {α : Type*} [DecidableEq α]
    {C : (kneserGraph (Fin n) k).MultiColoring α k'} {a : α} {F : Finset (Fin n)} :
    F ∈ kneserColorClassFamily C a ↔ ∃ hF : F.card = k, a ∈ C ⟨F, hF⟩ := by
  simp only [kneserColorClassFamily_def, Finset.mem_map, MultiColoring.mem_colorClassFinset_iff,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨S, hS, ha, hSF⟩ ↦ ⟨hSF ▸ hS, by subst hSF; exact ha⟩,
    fun ⟨hF, ha⟩ ↦ ⟨F, hF, ha, rfl⟩⟩

/-- Every Kneser color-class family `kneserColorClassFamily C a` is `k`-uniform (`Set.Sized k`). -/
theorem sized_kneserColorClassFamily {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) :
    (kneserColorClassFamily C a : Set (Finset (Fin n))).Sized k :=
  fun _F hF ↦ (mem_kneserColorClassFamily.mp hF).1

/-- For `1 ≤ k`, every Kneser color-class family `kneserColorClassFamily C a` is intersecting. -/
theorem intersecting_kneserColorClassFamily {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) :
    (kneserColorClassFamily C a : Set (Finset (Fin n))).Intersecting := by
  intro F₁ hF₁ F₂ hF₂ hdisj
  obtain ⟨hcard₁, ha₁⟩ := mem_kneserColorClassFamily.mp hF₁
  obtain ⟨hcard₂, ha₂⟩ := mem_kneserColorClassFamily.mp hF₂
  exact Finset.disjoint_left.mp
    (C.disjoint ((kneserGraph_adj_iff_disjoint hk ⟨F₁, hcard₁⟩ ⟨F₂, hcard₂⟩).mpr hdisj)) ha₁ ha₂

/-- **Erdős–Ko–Rado bound on Kneser color classes**: for `1 ≤ k` and `2 * k ≤ n`, each color class
`kneserColorClassFamily C a` has cardinality at most `(n - 1).choose (k - 1)`. -/
theorem card_kneserColorClassFamily_le {n k k' : ℕ} {α : Type*} [DecidableEq α]
    (hk : 1 ≤ k) (hn : 2 * k ≤ n) (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α) :
    (kneserColorClassFamily C a).card ≤ (n - 1).choose (k - 1) := by
  rw [card_kneserColorClassFamily]
  exact (C.card_colorClassFinset_le_indepNum a).trans_eq <| by
    rw [indepNum_kneserGraph hk (by simpa using hn), Fintype.card_fin]

/-- **Hilton–Milner bound on non-star Kneser color classes**: for `1 ≤ k` and `2 * k < n`, any
non-star color class `kneserColorClassFamily C a` has cardinality at most
`(n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1`. -/
theorem card_kneserColorClassFamily_le_hiltonMilner_of_not_isStarFamily {n k k' : ℕ}
    {α : Type*} [DecidableEq α] (hk : 1 ≤ k) (hn : 2 * k < n)
    (C : (kneserGraph (Fin n) k).MultiColoring α k') (a : α)
    (hnot : ¬ Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n)))) :
    (kneserColorClassFamily C a).card ≤
      (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 :=
  Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin hk hn
    (sized_kneserColorClassFamily C a) (intersecting_kneserColorClassFamily hk C a) hnot

/-- Incidence double-counting identity for `kneserColorClassFamily`: summing color-class
cardinalities over `a : α` gives `n.choose k * k'`. -/
theorem sum_card_kneserColorClassFamily {n k k' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : (kneserGraph (Fin n) k).MultiColoring α k') :
    ∑ a : α, (kneserColorClassFamily C a).card = n.choose k * k' := by
  rw [Finset.sum_congr rfl fun a _ ↦ card_kneserColorClassFamily C a, C.sum_card_colorClassFinset,
    card_finset_card_eq, Fintype.card_fin]

/-- **Hilton–Milner incidence inequality** for a proper `b`-multi-coloring of
`kneserGraph (Fin n) k` with palette `Fin x` (`1 ≤ k`, `2 * k < n`), bounding `n.choose k * b` in
terms of the count of star color classes. -/
theorem choose_mul_le_add_hiltonMilner_of_multiColoring {n k x b : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) b) :
    n.choose k * b ≤
      (Finset.univ.filter (fun a : Fin x ↦
        Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card *
          (n - 1).choose (k - 1) +
      (x - (Finset.univ.filter (fun a : Fin x ↦
        Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card) *
          ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) := by
  let P : Fin x → Prop := fun a ↦
    Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n)))
  set S := Finset.univ.filter P
  set T := Finset.univ.filter (fun a ↦ ¬ P a)
  have hcard_tot : S.card + T.card = x := by
    simpa [S, T] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin x))) P
  have hsum_split : n.choose k * b =
      (∑ a ∈ S, (kneserColorClassFamily C a).card) +
        (∑ a ∈ T, (kneserColorClassFamily C a).card) := by
    rw [← sum_card_kneserColorClassFamily C, ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hS : ∑ a ∈ S, (kneserColorClassFamily C a).card ≤ S.card * (n - 1).choose (k - 1) := by
    calc ∑ a ∈ S, (kneserColorClassFamily C a).card
        ≤ ∑ _a ∈ S, (n - 1).choose (k - 1) :=
          Finset.sum_le_sum fun a _ ↦ card_kneserColorClassFamily_le hk (by omega) C a
      _ = S.card * (n - 1).choose (k - 1) := by simp
  have hT : ∑ a ∈ T, (kneserColorClassFamily C a).card ≤
      (x - S.card) * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) := by
    calc ∑ a ∈ T, (kneserColorClassFamily C a).card
        ≤ ∑ _a ∈ T, ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) :=
          Finset.sum_le_sum fun a ha ↦
            card_kneserColorClassFamily_le_hiltonMilner_of_not_isStarFamily hk hn C a
              (Finset.mem_filter.mp ha).2
      _ = (x - S.card) * ((n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1) := by
            simp [show T.card = x - S.card by omega]
  rw [hsum_split]
  exact Nat.add_le_add hS hT

/-- **Star-deletion reduction for Kneser multi-colorings**: if a proper `b`-multi-coloring `C` of
`kneserGraph (Fin n) k` with palette `Fin x` (`1 ≤ k`, `1 ≤ n`) has strictly more than
`(q - 1) * n` star color classes, then `kneserGraph (Fin (n - 1)) k` is `(x - q, b)`-colorable. -/
theorem multiColorable_kneserGraph_pred_of_lt_card_isStarFamily {n k x b q : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (C : (kneserGraph (Fin n) k).MultiColoring (Fin x) b)
    (hstar : (q - 1) * n <
      (Finset.univ.filter (fun a : Fin x ↦
        Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card) :
    (kneserGraph (Fin (n - 1)) k).MultiColorable (x - q) b := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · let emb : Fin (n - 1) ↪ Fin n := Fin.castLEEmb (by omega)
    let f : kneserGraph (Fin (n - 1)) k →g kneserGraph (Fin n) k :=
      { toFun := fun s ↦ ⟨s.val.map emb, by simp [s.property]⟩
        map_rel' := fun {s₁ s₂} hadj ↦ (kneserGraph_adj_iff_disjoint hk _ _).mpr <|
          (Finset.disjoint_map emb).mpr ((kneserGraph_adj_iff_disjoint hk s₁ s₂).mp hadj) }
    exact ⟨C.comap f⟩
  · set S := Finset.univ.filter (fun a : Fin x ↦
      Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))
    let center (a : Fin x) : Fin n :=
      if ha : a ∈ S then (Set.isStarFamily_iff.mp (Finset.mem_filter.mp ha).2).choose else ⟨0, hn⟩
    have hcenter_mem : ∀ {a : Fin x} (ha : a ∈ S) {F : Finset (Fin n)},
        F ∈ kneserColorClassFamily C a → center a ∈ F := by
      intro a ha F hF
      simp only [center, ha, ↓reduceDIte]
      exact (Set.isStarFamily_iff.mp (Finset.mem_filter.mp ha).2).choose_spec hF
    have hex : ∃ i₀ : Fin n, q ≤ (S.filter (fun a ↦ center a = i₀)).card := by
      by_contra! hlt
      have hle : S.card ≤ n * (q - 1) := by
        calc S.card = ∑ i : Fin n, (S.filter (fun a ↦ center a = i)).card :=
              Finset.card_eq_sum_card_fiberwise fun a _ ↦ Finset.mem_univ (center a)
          _ ≤ ∑ _i : Fin n, (q - 1) := Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hlt i)
          _ = n * (q - 1) := by simp
      rw [Nat.mul_comm] at hle; omega
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hi₀
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun j ↦ ⟨if j.val < i₀.val then j.val else j.val + 1, by split_ifs <;> omega⟩,
        fun j₁ j₂ h ↦ by
          have hv : (if j₁.val < i₀.val then j₁.val else j₁.val + 1) =
              if j₂.val < i₀.val then j₂.val else j₂.val + 1 := congrArg Fin.val h
          split_ifs at hv <;> exact Fin.ext (by omega)⟩
    have hemb_ne : ∀ j : Fin (n - 1), emb j ≠ i₀ := by
      intro j h
      have hv : (if j.val < i₀.val then j.val else j.val + 1) = i₀.val := congrArg Fin.val h
      split_ifs at hv <;> omega
    let f := (kneserGraphMap emb k).toHom
    let C' := C.comap f
    let U : Finset (Fin x) := Finset.univ \ R
    have hU_sub : ∀ s : {s : Finset (Fin (n - 1)) // s.card = k}, C' s ⊆ U := fun s a ha ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haR ↦ by
        have ha_fib := Finset.mem_filter.mp (hR_sub haR)
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp <|
          ha_fib.2 ▸ hcenter_mem ha_fib.1 (mem_kneserColorClassFamily.mpr ⟨(f s).property, ha⟩)
        exact hemb_ne j hj⟩
    let S_U (s : {s : Finset (Fin (n - 1)) // s.card = k}) : Finset U :=
      U.attach.filter (fun u ↦ u.val ∈ C' s)
    have hmap_U (s : {s : Finset (Fin (n - 1)) // s.card = k}) :
        (S_U s).map (Function.Embedding.subtype _) = C' s := by
      ext a; simp only [S_U, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, ha, heq⟩ ↦ heq ▸ ha, fun ha ↦ ⟨a, hU_sub s ha, ha, rfl⟩⟩
    let CU : (kneserGraph (Fin (n - 1)) k).MultiColoring U b :=
      { colorSet := S_U
        card_colorSet := fun s ↦ by
          rw [← Finset.card_map (Function.Embedding.subtype _), hmap_U, C'.card_apply]
        disjoint_of_adj := fun hadj ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
          simp only [S_U, Finset.mem_filter, Finset.mem_attach, true_and] at hu₁ hu₂
          exact Finset.disjoint_left.mp (C'.disjoint hadj) hu₁ hu₂ }
    have hU_card : Fintype.card U = x - q := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
        Fintype.card_fin, hR_card]
    exact ⟨hU_card ▸ MultiColoring.recolorOfEquiv (Fintype.equivFin U) CU⟩

/-- **Multiplicative equality characterization for the Erdős–Ko–Rado Kneser lower bound**: for
`1 ≤ k`, `2 * k + 1 ≤ n`, and `1 ≤ k'`,
`(kneserGraph (Fin n) k).multiChromaticNumber k' * k = k' * n ↔ k ∣ k'`. -/
theorem multiChromaticNumber_kneserGraph_mul_eq_iff_dvd {n k k' : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hk' : 1 ≤ k') :
    (kneserGraph (Fin n) k).multiChromaticNumber k' * k = k' * n ↔ k ∣ k' := by
  constructor
  · intro hmul
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact one_dvd k'
    · set m := (kneserGraph (Fin n) k).multiChromaticNumber k'
      obtain ⟨C⟩ := (kneserGraph (Fin n) k).multiChromaticNumber_spec k'
      have habs := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at habs
      have htot_eq : n.choose k * k' = m * (n - 1).choose (k - 1) := by
        refine Nat.eq_of_mul_eq_mul_right hk ?_
        calc (n.choose k * k') * k = k' * (n.choose k * k) := by ring
          _ = k' * (n * (n - 1).choose (k - 1)) := by rw [← habs]
          _ = (k' * n) * (n - 1).choose (k - 1) := by ring
          _ = (m * k) * (n - 1).choose (k - 1) := by rw [← hmul]
          _ = (m * (n - 1).choose (k - 1)) * k := by ring
      have hsum_eq : ∑ a : Fin m, (kneserColorClassFamily C a).card =
          ∑ _a : Fin m, (n - 1).choose (k - 1) := by
        rw [sum_card_kneserColorClassFamily C, htot_eq]; simp
      have hcard_eq : ∀ a : Fin m,
          (kneserColorClassFamily C a).card = (n - 1).choose (k - 1) := fun a ↦
        (Finset.sum_eq_sum_iff_of_le
          (fun b _ ↦ card_kneserColorClassFamily_le hk (by omega) C b)).mp hsum_eq a
            (Finset.mem_univ a)
      have hchoose_ge : 2 ≤ (n - k - 1).choose (k - 1) := by
        have hmono : k.choose (k - 1) ≤ (n - k - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        have hkch : k.choose (k - 1) = k := by
          have h := Nat.choose_succ_self_right (k - 1); rwa [Nat.sub_add_cancel hk] at h
        omega
      have hchoose_le : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      have hstar_all : ∀ a : Fin m,
          ∃ i : Fin n, kneserColorClassFamily C a = PaperLib.Finset.starFamily i k := by
        intro a
        have hgt : (Fintype.card (Fin n) - 1).choose (k - 1) -
            (Fintype.card (Fin n) - k - 1).choose (k - 1) + 1 <
            (kneserColorClassFamily C a).card := by rw [Fintype.card_fin, hcard_eq a]; omega
        obtain ⟨i, hi⟩ := Set.isStarFamily_iff.mp <| Finset.isStarFamily_of_hiltonMilner_lt_card hk
          (by rw [Fintype.card_fin]; omega) (sized_kneserColorClassFamily C a)
          (intersecting_kneserColorClassFamily hk C a) hgt
        refine ⟨i, Finset.eq_of_subset_of_card_le
          (fun F hF ↦ PaperLib.Finset.mem_starFamily.mpr
            ⟨sized_kneserColorClassFamily C a hF, hi hF⟩) ?_⟩
        rw [PaperLib.Finset.card_starFamily i hk, Fintype.card_fin, hcard_eq a]
      choose center hcenter using hstar_all
      let w (i : Fin n) : ℕ := (Finset.univ.filter (fun a : Fin m ↦ center a = i)).card
      have hsum_F : ∀ {F : Finset (Fin n)}, F.card = k → ∑ i ∈ F, w i = k' := by
        intro F hF
        have hC_eq : C ⟨F, hF⟩ = F.biUnion (fun i ↦
            Finset.univ.filter (fun a : Fin m ↦ center a = i)) := by
          ext a
          have hmem : F ∈ kneserColorClassFamily C a ↔ a ∈ C ⟨F, hF⟩ := by
            rw [mem_kneserColorClassFamily]; exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hF, ha⟩⟩
          rw [← hmem, hcenter a, PaperLib.Finset.mem_starFamily, Finset.mem_biUnion]
          simp only [hF, true_and, Finset.mem_filter, Finset.mem_univ]
          exact ⟨fun hi ↦ ⟨center a, hi, rfl⟩, fun ⟨i, hi, hai⟩ ↦ hai ▸ hi⟩
        have hpw : Set.PairwiseDisjoint (F : Set (Fin n))
            (fun i ↦ Finset.univ.filter (fun a : Fin m ↦ center a = i)) := fun i _ j _ hij ↦
          Finset.disjoint_left.mpr fun a hai haj ↦ hij <|
            (Finset.mem_filter.mp hai).2.symm.trans (Finset.mem_filter.mp haj).2
        have hcardC := C.card_apply ⟨F, hF⟩
        rwa [hC_eq, Finset.card_biUnion hpw] at hcardC
      have hw_const : ∀ i j : Fin n, w i = w j := by
        intro i j
        by_cases hij : i = j
        · subst hij; rfl
        · have hij' : j ≠ i := Ne.symm hij
          have her_card : k - 1 ≤ (((Finset.univ : Finset (Fin n)).erase i).erase j).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij', Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq her_card
          have hiT : i ∉ T := fun h ↦
            (Finset.mem_erase.mp (Finset.erase_subset _ _ (hT_sub h))).1 rfl
          have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
          have h1 := hsum_F (F := insert i T)
            (by rw [Finset.card_insert_of_notMem hiT, hT_card]; omega)
          have h2 := hsum_F (F := insert j T)
            (by rw [Finset.card_insert_of_notMem hjT, hT_card]; omega)
          rw [Finset.sum_insert hiT] at h1; rw [Finset.sum_insert hjT] at h2; omega
      have hk_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
      obtain ⟨F₀, _, hF₀⟩ := Finset.exists_subset_card_eq hk_univ
      let i₀ : Fin n := ⟨0, by omega⟩
      refine ⟨w i₀, ?_⟩
      have h0 := hsum_F hF₀
      rw [Finset.sum_congr rfl fun i _ ↦ hw_const i i₀, Finset.sum_const, hF₀,
        Nat.nsmul_eq_mul] at h0
      exact h0.symm
  · rintro ⟨q, rfl⟩
    have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk'
    have hle₁ : (kneserGraph (Fin n) k).multiChromaticNumber (k * q) ≤ q * n := by
      rw [Nat.mul_comm k q]
      simpa using multiChromaticNumber_kneserGraph_le hk (by omega) hq (r := 0) (by omega)
    exact le_antisymm ((Nat.mul_le_mul_right k hle₁).trans_eq (by ring))
      (mul_le_multiChromaticNumber_kneserGraph_mul (n := n) hk (by omega) (k * q))

/-- **Rational equality characterization for the fractional Kneser lower bound**: for `1 ≤ k`,
`2 * k + 1 ≤ n`, and `1 ≤ k'`,
`((kneserGraph (Fin n) k).multiChromaticNumber k' : ℚ) = (k' * n : ℚ) / k ↔ k ∣ k'`. -/
theorem multiChromaticNumber_kneserGraph_eq_div_iff_dvd {n k k' : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hk' : 1 ≤ k') :
    ((kneserGraph (Fin n) k).multiChromaticNumber k' : ℚ) = (k' * n : ℚ) / k ↔ k ∣ k' := by
  rw [eq_div_iff (by exact_mod_cast (by omega : k ≠ 0) : (k : ℚ) ≠ 0)]
  norm_cast
  exact multiChromaticNumber_kneserGraph_mul_eq_iff_dvd hk hn hk'

end FractionalEquality

/-! ### 4. Unconditionally Proved Special Cases of Stahl's Conjecture -/

section SpecialCases

/-- **Stahl's conjecture at `k = 1`**: for all `n, q : ℕ`,
`(kneserGraph (Fin n) 1).multiChromaticNumber q = q * n`. -/
theorem multiChromaticNumber_kneserGraph_one (n q : ℕ) :
    (kneserGraph (Fin n) 1).multiChromaticNumber q = q * n := by
  rw [(kneserGraphOneIsoTop (Fin n)).multiChromaticNumber_eq, multiChromaticNumber_top,
    Fintype.card_fin]

/-- For `1 ≤ k`, the middle-slice Kneser graph `kneserGraph (Fin (2 * k)) k` is bipartite
(`2`-colorable). -/
theorem colorable_two_kneserGraph_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin (2 * k)) k).Colorable 2 := by
  let z₀ : Fin (2 * k) := ⟨0, by omega⟩
  refine ⟨Coloring.mk (fun s ↦ if z₀ ∈ s.val then 0 else 1) fun {s t} hadj heq ↦ ?_⟩
  have hdisj : Disjoint s.val t.val := hadj.2
  by_cases hs : z₀ ∈ s.val <;> by_cases ht : z₀ ∈ t.val <;> simp only [hs, ht, ↓reduceIte] at heq
  · exact Finset.disjoint_left.mp hdisj hs ht
  · exact absurd heq (by decide)
  · exact absurd heq (by decide)
  · have hsub : s.val ∪ t.val ⊆ (Finset.univ : Finset (Fin (2 * k))).erase z₀ :=
      Finset.union_subset
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hs (h ▸ hx), Finset.mem_univ x⟩)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ ht (h ▸ hx), Finset.mem_univ x⟩)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, s.property, t.property,
      Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin] at hcard_le
    omega

/-- **Stahl's conjecture on bipartite Kneser graphs (`n = 2 * k`)**: for `1 ≤ k`, `1 ≤ q`, and
`r ≤ k - 1`,
`(kneserGraph (Fin (2 * k)) k).multiChromaticNumber (q * k - r) = q * (2 * k) - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_two_mul {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) :
    (kneserGraph (Fin (2 * k)) k).multiChromaticNumber (q * k - r) = q * (2 * k) - 2 * r := by
  refine le_antisymm (multiChromaticNumber_kneserGraph_le hk (le_refl (2 * k)) hq hr) ?_
  obtain ⟨u, v, hadj⟩ := kneserGraph_exists_adj hk (le_refl (2 * k))
  rw [multiChromaticNumber_eq_two_mul_of_bipartite (colorable_two_kneserGraph_two_mul hk) hadj,
    Nat.mul_sub_left_distrib, show 2 * (q * k) = q * (2 * k) by ring]

/-- **Stahl's conjecture on odd graphs (`n = 2 * k + 1`)**: for `1 ≤ k`, `1 ≤ q`, and `r ≤ k - 1`,
`(kneserGraph (Fin (2 * k + 1)) k).multiChromaticNumber (q * k - r) = q * (2 * k + 1) - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_two_mul_add_one {k q r : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hr : r ≤ k - 1) :
    (kneserGraph (Fin (2 * k + 1)) k).multiChromaticNumber (q * k - r) =
      q * (2 * k + 1) - 2 * r := by
  refine le_antisymm (multiChromaticNumber_kneserGraph_le hk (by omega) hq hr) ?_
  have hlow := sub_div_le_multiChromaticNumber_kneserGraph hk (n := 2 * k + 1) (by omega) hq hr
  have hdiv : r * (2 * k + 1) / k = 2 * r := by
    rw [show r * (2 * k + 1) = r + 2 * r * k by ring, Nat.add_mul_div_right _ _ hk,
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
  rwa [hdiv] at hlow

/-- **Stahl's conjecture at multiples of `k` (`r = 0`)**: for `1 ≤ k`, `2 * k ≤ n`, and `1 ≤ q`,
`(kneserGraph (Fin n) k).multiChromaticNumber (q * k) = q * n`. -/
theorem multiChromaticNumber_kneserGraph_mul {n k q : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hq : 1 ≤ q) :
    (kneserGraph (Fin n) k).multiChromaticNumber (q * k) = q * n := by
  refine le_antisymm
    (by simpa using multiChromaticNumber_kneserGraph_le hk hn hq (r := 0) (by omega)) ?_
  have hmul := mul_le_multiChromaticNumber_kneserGraph_mul hk hn (q * k)
  rw [show q * k * n = q * n * k by ring] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hk

/-- **Stahl's conjecture for sub-uniform parameters (`q = 1`, `k' = k - r`)**: for `1 ≤ k`,
`2 * k ≤ n`, and `r ≤ k - 1`,
`(kneserGraph (Fin n) k).multiChromaticNumber (k - r) = n - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_sub {n k r : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hr : r ≤ k - 1) :
    (kneserGraph (Fin n) k).multiChromaticNumber (k - r) = n - 2 * r := by
  have hpred : (kneserGraph (Fin n) k).multiChromaticNumber (1 * k - (k - 1)) =
      1 * n - 2 * (k - 1) := by
    rw [show 1 * k - (k - 1) = 1 by omega, show 1 * n - 2 * (k - 1) = n - 2 * k + 2 by omega]
    have hcoe := coe_multiChromaticNumber_one (kneserGraph (Fin n) k)
    rw [chromaticNumber_kneserGraph_fin hk hn] at hcoe
    exact_mod_cast hcoe
  simpa using multiChromaticNumber_kneserGraph_eq_of_r_eq_pred hk hn le_rfl hpred hr

private lemma star_step_contradiction {n m k q b c : ℕ} (hnm : n = m + 1) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hc1 : 1 ≤ c) (hc : c + 1 ≤ m)
    (ih : (kneserGraph (Fin m) k).multiChromaticNumber b = q * m - (c - 1))
    (C : (kneserGraph (Fin n) k).MultiColoring (Fin (q * n - c)) b)
    (hy : q * n - c - (Finset.univ.filter (fun a : Fin (q * n - c) ↦
      Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card ≤
        n - (c + 1)) : False := by
  set s := (Finset.univ.filter (fun a : Fin (q * n - c) ↦
    Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card
  have hqn : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq
  have hqm : m ≤ q * m := by simpa using Nat.mul_le_mul_right m hq
  have hs_le : s ≤ q * n - c := by
    simpa [s] using (Finset.univ.filter (fun a : Fin (q * n - c) ↦
      Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card_le_univ
  have hstar : (q - 1) * n < s := by
    have : (q - 1) * n + n = q * n := by rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hqn]
    omega
  have hle_m := multiChromaticNumber_le <|
    multiColorable_kneserGraph_pred_of_lt_card_isStarFamily hk (by omega : 1 ≤ n) C hstar
  have hsub_x : q * n - c - q = q * m - c := by
    have : q * n = q * m + q := by rw [hnm]; ring
    omega
  rw [show n - 1 = m by omega, hsub_x, ih] at hle_m
  omega

private lemma multiChromaticNumber_kneserGraph_two_pred {n q : ℕ} (hn : 4 ≤ n) (hq : 1 ≤ q) :
    (kneserGraph (Fin n) 2).multiChromaticNumber (2 * q - 1) = q * n - 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 3
    · subst hm3; simpa [Nat.mul_comm] using
        multiChromaticNumber_kneserGraph_two_mul (k := 2) (q := q) (r := 1) (by omega) hq (by omega)
    · by_cases hm4 : m = 4
      · subst hm4; simpa [Nat.mul_comm] using multiChromaticNumber_kneserGraph_two_mul_add_one
          (k := 2) (q := q) (r := 1) (by omega) hq (by omega)
      · set n := m + 1
        have hn6 : 6 ≤ n := by omega
        have hqn : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq
        refine le_antisymm (by
          rw [Nat.mul_comm 2 q]
          exact multiChromaticNumber_kneserGraph_le (n := n) (k := 2) (by omega) (by omega) hq
            (r := 1) (by omega)) ?_
        by_contra! hlt
        obtain ⟨C⟩ := multiChromaticNumber_le_iff.mp
          (by omega : (kneserGraph (Fin n) 2).multiChromaticNumber (2 * q - 1) ≤ q * n - 3)
        set s := (Finset.univ.filter (fun a : Fin (q * n - 3) ↦
          Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card
        set y := q * n - 3 - s
        have hhm := choose_mul_le_add_hiltonMilner_of_multiColoring (by omega : 1 ≤ 2)
          (by omega : 2 * 2 < n) C
        have hs_le : s ≤ q * n - 3 := by simpa [s] using (Finset.univ.filter
          (fun a : Fin (q * n - 3) ↦
            Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card_le_univ
        have hchoose2 : n.choose 2 * 2 = n * (n - 1) := by
          have h := Nat.add_one_mul_choose_eq (n - 1) 1
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_one_right] at h; exact h.symm
        rw [show 2 - 1 = 1 from rfl, show (n - 1).choose 1 - (n - 2 - 1).choose 1 + 1 = 3 by
          rw [Nat.choose_one_right, Nat.choose_one_right]; omega, Nat.choose_one_right] at hhm
        have hmul2 : n * (n - 1) * (2 * q - 1) ≤ 2 * (s * (n - 1) + y * 3) := by
          calc n * (n - 1) * (2 * q - 1) = (n.choose 2 * (2 * q - 1)) * 2 := by
                rw [← hchoose2]; ring
            _ ≤ 2 * (s * (n - 1) + y * 3) := by
                rw [Nat.mul_comm 2 (s * (n - 1) + y * 3)]; exact Nat.mul_le_mul_right 2 hhm
        have hz : ((n : ℤ) * ((n : ℤ) - 1) * (2 * (q : ℤ) - 1)) ≤
            2 * (((q : ℤ) * n - 3 - y) * ((n : ℤ) - 1) + (y : ℤ) * 3) := by
          have hcast := Int.ofNat_le.mpr hmul2; rw [show s = q * n - 3 - y by omega] at hcast
          simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * q),
            Nat.cast_sub (by omega : 3 ≤ q * n), Nat.cast_sub (by omega : y ≤ q * n - 3)]
            using hcast
        have hy_lt : (y : ℤ) < (n : ℤ) - 3 := by
          have hdiff : 2 * (y : ℤ) * ((n : ℤ) - 4) ≤ ((n : ℤ) - 6) * ((n : ℤ) - 1) := by
            linarith [show 2 * (((q : ℤ) * n - 3 - y) * ((n : ℤ) - 1) + (y : ℤ) * 3) -
              (n : ℤ) * ((n : ℤ) - 1) * (2 * (q : ℤ) - 1) =
              ((n : ℤ) - 6) * ((n : ℤ) - 1) - 2 * (y : ℤ) * ((n : ℤ) - 4) by ring]
          have hgap : ((n : ℤ) - 6) * ((n : ℤ) - 1) < 2 * ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
            have : (0 : ℤ) ≤ ((n : ℤ) - 3) * ((n : ℤ) - 4) := mul_nonneg (by omega) (by omega)
            linarith [show 2 * ((n : ℤ) - 3) * ((n : ℤ) - 4) - ((n : ℤ) - 6) * ((n : ℤ) - 1) =
              ((n : ℤ) - 3) * ((n : ℤ) - 4) + 6 by ring]
          exact lt_of_mul_lt_mul_right (by linarith [lt_of_le_of_lt hdiff hgap] :
            (y : ℤ) * (2 * ((n : ℤ) - 4)) < ((n : ℤ) - 3) * (2 * ((n : ℤ) - 4)))
            (by omega : (0 : ℤ) ≤ 2 * ((n : ℤ) - 4))
        exact star_step_contradiction (n := n) (c := 3) rfl (by omega) hq (by omega) (by omega)
          (ih (by omega)) C (by change y ≤ n - 4; omega)

/-- **Stahl's conjecture at uniformity `k = 2` (Stahl, 1998)**: for all `4 ≤ n`, `1 ≤ q`, and
`r ≤ 1`, `(kneserGraph (Fin n) 2).multiChromaticNumber (2 * q - r) = q * n - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_two {n q r : ℕ} (hn : 4 ≤ n) (hq : 1 ≤ q) (hr : r ≤ 1) :
    (kneserGraph (Fin n) 2).multiChromaticNumber (2 * q - r) = q * n - 2 * r := by
  rw [Nat.mul_comm 2 q]
  exact multiChromaticNumber_kneserGraph_eq_of_r_eq_pred (by omega) hn hq
    (by simpa [Nat.mul_comm q 2] using multiChromaticNumber_kneserGraph_two_pred hn hq) hr

private lemma multiChromaticNumber_kneserGraph_three_sub_two {n q : ℕ} (hn : 6 ≤ n) (hq : 1 ≤ q) :
    (kneserGraph (Fin n) 3).multiChromaticNumber (3 * q - 2) = q * n - 4 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm5 : m = 5
    · subst hm5; simpa [Nat.mul_comm] using
        multiChromaticNumber_kneserGraph_two_mul (k := 3) (q := q) (r := 2) (by omega) hq (by omega)
    · by_cases hm6 : m = 6
      · subst hm6; simpa [Nat.mul_comm] using multiChromaticNumber_kneserGraph_two_mul_add_one
          (k := 3) (q := q) (r := 2) (by omega) hq (by omega)
      · set n := m + 1
        have hn8 : 8 ≤ n := by omega
        have hqn : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq
        refine le_antisymm (by
          rw [Nat.mul_comm 3 q]
          exact multiChromaticNumber_kneserGraph_le (n := n) (k := 3) (by omega) (by omega) hq
            (r := 2) (by omega)) ?_
        by_contra! hlt
        obtain ⟨C⟩ := multiChromaticNumber_le_iff.mp
          (by omega : (kneserGraph (Fin n) 3).multiChromaticNumber (3 * q - 2) ≤ q * n - 5)
        set s := (Finset.univ.filter (fun a : Fin (q * n - 5) ↦
          Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card
        set y := q * n - 5 - s
        have hhm := choose_mul_le_add_hiltonMilner_of_multiColoring (by omega : 1 ≤ 3)
          (by omega : 2 * 3 < n) C
        have hs_le : s ≤ q * n - 5 := by simpa [s] using (Finset.univ.filter
          (fun a : Fin (q * n - 5) ↦
            Set.IsStarFamily (kneserColorClassFamily C a : Set (Finset (Fin n))))).card_le_univ
        have hch1 : (n - 1).choose 2 * 2 = (n - 1) * (n - 2) := by
          have h := Nat.add_one_mul_choose_eq (n - 2) 1
          rw [show n - 2 + 1 = n - 1 by omega, Nat.choose_one_right] at h; exact h.symm
        have hch4 : (n - 4).choose 2 * 2 = (n - 4) * (n - 5) := by
          have h := Nat.add_one_mul_choose_eq (n - 5) 1
          rw [show n - 5 + 1 = n - 4 by omega, Nat.choose_one_right] at h; exact h.symm
        have hch3 : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
          have h := Nat.add_one_mul_choose_eq (n - 1) 2
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
          calc n.choose 3 * 6 = (n.choose 3 * 3) * 2 := by ring
            _ = n * ((n - 1).choose 2 * 2) := by rw [← h]; ring
            _ = n * (n - 1) * (n - 2) := by rw [hch1]; ring
        have hch_le : (n - 4).choose 2 ≤ (n - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        have hprod_le : (n - 4) * (n - 5) ≤ (n - 1) * (n - 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [show 3 - 1 = 2 from rfl, show n - 3 - 1 = n - 4 by omega] at hhm
        have hmul6 : n * (n - 1) * (n - 2) * (3 * q - 2) ≤
            3 * s * ((n - 1) * (n - 2)) + 3 * y * ((n - 1) * (n - 2) - (n - 4) * (n - 5) + 2) := by
          calc n * (n - 1) * (n - 2) * (3 * q - 2) = (n.choose 3 * (3 * q - 2)) * 6 := by
                rw [← hch3]; ring
            _ ≤ (s * (n - 1).choose 2 + y * ((n - 1).choose 2 - (n - 4).choose 2 + 1)) * 6 :=
                Nat.mul_le_mul_right 6 hhm
            _ = 3 * s * ((n - 1).choose 2 * 2) +
                3 * y * (((n - 1).choose 2 - (n - 4).choose 2) * 2 + 2) := by ring
            _ = 3 * s * ((n - 1) * (n - 2)) +
                3 * y * ((n - 1) * (n - 2) - (n - 4) * (n - 5) + 2) := by
                rw [Nat.sub_mul, hch1, hch4]
        have hz : (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (3 * (q : ℤ) - 2) ≤
            3 * ((q : ℤ) * n - 5 - y) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) + 3 * (y : ℤ) *
              (((n : ℤ) - 1) * ((n : ℤ) - 2) - ((n : ℤ) - 4) * ((n : ℤ) - 5) + 2) := by
          have hcast := Int.ofNat_le.mpr hmul6; rw [show s = q * n - 5 - y by omega] at hcast
          simpa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
            Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_sub (by omega : 5 ≤ n),
            Nat.cast_sub (by omega : 2 ≤ 3 * q), Nat.cast_sub (by omega : 5 ≤ q * n),
            Nat.cast_sub (by omega : y ≤ q * n - 5), Nat.cast_sub hprod_le] using hcast
        have hy_lt : (y : ℤ) < (n : ℤ) - 5 := by
          set D : ℤ := ((n : ℤ) - 3) * ((n : ℤ) - 6)
          have hD_pos : (0 : ℤ) < 3 * D := by
            have : (0 : ℤ) < ((n : ℤ) - 3) * ((n : ℤ) - 6) := mul_pos (by omega) (by omega)
            linarith
          have hdiff : (y : ℤ) * (3 * D) ≤
              (2 * (n : ℤ) - 15) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
            linarith [show 3 * ((q : ℤ) * n - 5 - y) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) +
              3 * (y : ℤ) * (((n : ℤ) - 1) * ((n : ℤ) - 2) - ((n : ℤ) - 4) * ((n : ℤ) - 5) + 2) -
              (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (3 * (q : ℤ) - 2) =
              (2 * (n : ℤ) - 15) * ((n : ℤ) - 1) * ((n : ℤ) - 2) - (y : ℤ) * (3 * D) by
              dsimp only [D]; ring]
          have h89_nonneg : (0 : ℤ) ≤ ((n : ℤ) - 8) * ((n : ℤ) - 9) := by
            by_cases h8 : n = 8
            · rw [h8]; norm_num
            · exact mul_nonneg (by omega) (by omega)
          have hcubic_nonneg : (0 : ℤ) ≤ ((n : ℤ) - 4) * (((n : ℤ) - 8) * ((n : ℤ) - 9)) :=
            mul_nonneg (by omega) h89_nonneg
          have hgap : (2 * (n : ℤ) - 15) * ((n : ℤ) - 1) * ((n : ℤ) - 2) <
              ((n : ℤ) - 5) * (3 * D) := by
            linarith [show ((n : ℤ) - 5) * (3 * D) -
              (2 * (n : ℤ) - 15) * ((n : ℤ) - 1) * ((n : ℤ) - 2) =
              ((n : ℤ) - 4) * (((n : ℤ) - 8) * ((n : ℤ) - 9)) + 48 by dsimp only [D]; ring]
          exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hdiff hgap) (le_of_lt hD_pos)
        exact star_step_contradiction (n := n) (c := 5) rfl (by omega) hq (by omega) (by omega)
          (ih (by omega)) C (by change y ≤ n - 6; omega)

/-- **Stahl's conjecture at uniformity `k = 3` (Stahl, 1998)**: for all `6 ≤ n`, `1 ≤ q`, and
`r ≤ 2`, `(kneserGraph (Fin n) 3).multiChromaticNumber (3 * q - r) = q * n - 2 * r`. -/
theorem multiChromaticNumber_kneserGraph_three {n q r : ℕ} (hn : 6 ≤ n) (hq : 1 ≤ q)
    (hr : r ≤ 2) :
    (kneserGraph (Fin n) 3).multiChromaticNumber (3 * q - r) = q * n - 2 * r := by
  rw [Nat.mul_comm 3 q]
  exact multiChromaticNumber_kneserGraph_eq_of_r_eq_pred (by omega) hn hq
    (by simpa [Nat.mul_comm q 3] using multiChromaticNumber_kneserGraph_three_sub_two hn hq) hr

end SpecialCases

end SimpleGraph
