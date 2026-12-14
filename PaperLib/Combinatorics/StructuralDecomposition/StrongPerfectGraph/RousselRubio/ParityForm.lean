/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.BaseCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.NonstableSet
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The parity form of the Roussel–Rubio lemma

Let `G` be Berge, let `T` be an anticonnected set, and let `P` be a path disjoint from `T` whose two
ends are `T`-complete. The parity form of the Roussel–Rubio lemma says that the number of
`T`-complete edges of `P` has the same parity as the length of `P`, unless `P` has odd length at
least three and a leap in `T`, or `P` has length three and its two interior vertices are joined by
an odd antipath with interior in `T`. A leap is a pair of nonadjacent vertices `a, b` of `T` such
that `a` sees exactly the first two and the last vertex of `P`, and `b` sees exactly the first and
the last two. This file proves the parity form by induction on `T`, using the base cases, the case
of a `T`-complete interior vertex, and the case where `T` is not stable. When `T` is stable and
nonempty the counting is done directly.

## Main results

* `completeEdge_parity_or_leap_or_antipath`: the parity form

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### The marked-index gap parity -/

/-- If every odd gap between consecutive marked indices has length one, then the number of
length-one gaps inside `[a,b)` has the parity of `b - a`. -/
private theorem marked_parity (Mk : ℕ → Prop) [DecidablePred Mk]
    (good : ∀ a c : ℕ, a < c → Mk a → Mk c → (∀ i, a < i → i < c → ¬ Mk i) →
      (c - a) % 2 = 1 → c = a + 1) :
    ∀ (d a b : ℕ), b - a ≤ d → a ≤ b → Mk a → Mk b →
      (b - a) % 2 =
        ((Finset.Ico a b).filter (fun i => Mk i ∧ Mk (i + 1))).card % 2 := by
  intro d
  induction d with
  | zero =>
      intro a b hd hab ha hb
      have : a = b := by omega
      subst this
      simp
  | succ n ih =>
      intro a b hd hab ha hb
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      -- the least marked index strictly above `a`
      have hne : ((Finset.Ioc a b).filter Mk).Nonempty := by
        refine ⟨b, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hlt, le_rfl⟩, hb⟩
      obtain ⟨c, hcmem, hcmin⟩ : ∃ c, c ∈ (Finset.Ioc a b).filter Mk ∧
          ∀ x ∈ (Finset.Ioc a b).filter Mk, c ≤ x :=
        ⟨_, Finset.min'_mem _ hne, fun x hx => Finset.min'_le _ _ hx⟩
      rw [Finset.mem_filter, Finset.mem_Ioc] at hcmem
      obtain ⟨⟨hac, hcb⟩, hMc⟩ := hcmem
      have hbetween : ∀ i, a < i → i < c → ¬ Mk i := by
        intro i hi hic hMi
        have : c ≤ i := by
          refine hcmin i ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hi, by omega⟩, hMi⟩
        omega
      -- the filter over `[a,c)` is `{a}` when `c = a+1`, and empty otherwise
      have hsplit : (Finset.Ico a b).filter (fun i => Mk i ∧ Mk (i + 1)) =
          ((Finset.Ico a c).filter (fun i => Mk i ∧ Mk (i + 1))) ∪
            ((Finset.Ico c b).filter (fun i => Mk i ∧ Mk (i + 1))) := by
        rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      have hdisj : Disjoint ((Finset.Ico a c).filter (fun i => Mk i ∧ Mk (i + 1)))
          ((Finset.Ico c b).filter (fun i => Mk i ∧ Mk (i + 1))) := by
        exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a c b)
      have hIco : ((Finset.Ico a c).filter (fun i => Mk i ∧ Mk (i + 1))).card % 2 =
          (c - a) % 2 := by
        by_cases hc1 : c = a + 1
        · have hMa1 : Mk (a + 1) := by rw [← hc1]; exact hMc
          have : (Finset.Ico a c).filter (fun i => Mk i ∧ Mk (i + 1)) = {a} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨h1, h2⟩, -⟩; omega
            · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, ha, hMa1⟩
          rw [this]
          simp [hc1]
        · have hempty : (Finset.Ico a c).filter (fun i => Mk i ∧ Mk (i + 1)) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
            rintro ⟨⟨h1, h2⟩, hMi, hMi1⟩
            by_cases hia : i = a
            · exact hbetween (i + 1) (by omega) (by omega) hMi1
            · exact hbetween i (by omega) h2 hMi
          have heven : (c - a) % 2 = 0 := by
            by_contra hodd
            exact hc1 (good a c hac ha hMc hbetween (by omega))
          rw [hempty, heven]
          simp
      have hrec := ih c b (by omega) (by omega) hMc hb
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      omega

/-! ### Inclusion–exclusion modulo two -/

/-- Inclusion-exclusion modulo two for nonempty subsets of `Tf`. -/
private theorem ie_mod_two {ι : Type*} [DecidableEq ι] (Tf : Finset ι) (R : Finset ℕ)
    (N : ℕ → Finset ι) (hN : ∀ i, N i ⊆ Tf) :
    (∑ S ∈ Tf.powerset.filter (fun S => S.Nonempty),
        (R.filter (fun i => S ⊆ N i)).card) % 2
      = (R.filter (fun i => (N i).Nonempty)).card % 2 := by
  classical
  have hswap : (∑ S ∈ Tf.powerset.filter (fun S => S.Nonempty),
      (R.filter (fun i => S ⊆ N i)).card) =
      ∑ i ∈ R, ((Tf.powerset.filter (fun S => S.Nonempty)).filter
        (fun S => S ⊆ N i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hinner : ∀ i : ℕ, ((Tf.powerset.filter (fun S => S.Nonempty)).filter
      (fun S => S ⊆ N i)).card = 2 ^ (N i).card - 1 := by
    intro i
    have hset : (Tf.powerset.filter (fun S => S.Nonempty)).filter (fun S => S ⊆ N i) =
        (N i).powerset.erase ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
        Finset.nonempty_iff_ne_empty]
      constructor
      · rintro ⟨⟨-, hne⟩, hsub⟩; exact ⟨hne, hsub⟩
      · rintro ⟨hne, hsub⟩; exact ⟨⟨hsub.trans (hN i), hne⟩, hsub⟩
    rw [hset, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset]
  rw [hswap]
  simp only [hinner]
  rw [Finset.sum_nat_mod]
  have hterm : ∀ i ∈ R, (2 ^ (N i).card - 1) % 2 =
      (if (N i).Nonempty then 1 else 0) := by
    intro i _
    by_cases h : (N i).Nonempty
    · have hpos : 0 < (N i).card := Finset.card_pos.mpr h
      have : 2 ^ (N i).card % 2 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, (N i).card = k + 1 := ⟨(N i).card - 1, by omega⟩
        rw [hk, pow_succ]
        omega
      have h2 : 2 ≤ 2 ^ (N i).card := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (N i).card := Nat.pow_le_pow_right (by norm_num) hpos
      simp only [h, ite_true]
      omega
    · have : (N i).card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      simp [this, h]
  have hcard : (∑ i ∈ R, (if (N i).Nonempty then (1 : ℕ) else 0)) =
      (R.filter (fun i => (N i).Nonempty)).card := by
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, hcard]

/-! ### The positional complete-edge index set -/

variable {V : Type*}

/-- Indices of consecutive edges of `P` that are `S`-complete. -/
private def edgeCompleteIndices (G : SimpleGraph V) (S : Set V) (P : List V) : Set ℕ :=
  {i | i + 1 < P.length ∧ ∃ a b : V, P[i]? = some a ∧ P[i + 1]? = some b ∧
    EdgeComplete G S a b}

/-- An index in `edgeCompleteIndices G S P` satisfies `i + 1 < P.length`. -/
private theorem edgeCompleteIndices_lt {G : SimpleGraph V} {S : Set V} {P : List V} {i : ℕ}
    (h : i ∈ edgeCompleteIndices G S P) : i + 1 < P.length := h.1

/-- On an induced path, `i ∈ edgeCompleteIndices G S P` iff both `P[i]` and `P[i + 1]` are
`S`-complete. -/
private theorem mem_edgeCompleteIndices_iff {G : SimpleGraph V} {S : Set V} {P : List V} {i : ℕ}
    (hP : IsPathList G P) (hi : i + 1 < P.length) :
    i ∈ edgeCompleteIndices G S P ↔
      (VertexComplete G (P[i]'(by omega)) S ∧ VertexComplete G (P[i + 1]'hi) S) := by
  constructor
  · rintro ⟨-, a, b, ha, hb, hab⟩
    rw [List.getElem?_eq_getElem (by omega)] at ha
    rw [List.getElem?_eq_getElem hi] at hb
    cases Option.some.inj ha
    cases Option.some.inj hb
    exact ⟨hab.2.1, hab.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hi, _, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi,
      path_adj_succ hP hi, h1, h2⟩

/-! ### An odd marked interval has a common neighbour -/

/-- Equal indices into a list give equal elements. -/
private theorem gidx (P : List V) {n n' : ℕ} (hn : n < P.length) (hn' : n' < P.length)
    (h : n = n') : (P[n]'hn) = (P[n']'hn') := by subst h; rfl

/-- If `u` and `v` are nonadjacent vertices of `T` seeing only the ends `P[a]` and `P[c]` of an
odd-length slice `sl`, then `a = 1` and `c = P.length - 2` by the Berge condition. -/
private theorem interval_ends_eq_one_and_penultimate {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V} {P : List V} {r s u v : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T) (huT : u ∈ T) (hvT : v ∈ T)
    (huv : u ≠ v) (huvnadj : ¬ G.Adj u v)
    {a c : ℕ} (hac : a < c) (hc : c < P.length) (hodd : (c - a) % 2 = 1)
    (ha0 : a ≠ 0) (hcm1 : c ≠ P.length - 1)
    (hua : G.Adj (P[a]'(by omega)) u) (hvc : G.Adj (P[c]'hc) v)
    (huc : ¬ G.Adj (P[c]'hc) u) (hva : ¬ G.Adj (P[a]'(by omega)) v)
    (hbetween : ∀ (i : ℕ) (hi : i < P.length), a < i → i < c → ∀ t ∈ T, ¬ G.Adj (P[i]'hi) t) :
    a = 1 ∧ c = P.length - 2 := by
  have hba : a < P.length := by omega
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hslast : (P[P.length - 1]'(by omega)) = s :=
    getElem_last_of_getLast? hP.getLast?_eq (by omega)
  set sl : List V := (P.drop a).take (c - a + 1)
  have hsl : IsPathFrom G sl (P[a]'hba) (P[c]'hc) := isPathFrom_slice hP.isPathList hac hc
  have hsllen : sl.length = c - a + 1 := length_slice P (le_of_lt hac) hc
  have hslmem : ∀ x ∈ sl, ∃ (k : ℕ) (hk : k < P.length), a ≤ k ∧ k ≤ c ∧ (P[k]'hk) = x :=
    fun x hx => (mem_slice_iff P (le_of_lt hac) hc).mp hx
  have hslnotT : ∀ x ∈ sl, x ∉ T := fun x hx => by
    obtain ⟨k, hk, -, -, rfl⟩ := hslmem x hx; exact hPT _ (List.getElem_mem hk)
  have huother : ∀ x ∈ sl, x ≠ (P[a]'hba) → ¬ G.Adj u x := fun x hx hxa hadj => by
    obtain ⟨k, hk, h1, h2, rfl⟩ := hslmem x hx
    rcases eq_or_lt_of_le h2 with rfl | hkc
    · exact huc hadj.symm
    · have hka : a < k := (eq_or_lt_of_le h1).resolve_left fun h => hxa (gidx P hba hk h).symm
      exact hbetween k hk hka hkc u huT hadj.symm
  have hvother : ∀ x ∈ sl, x ≠ (P[c]'hc) → ¬ G.Adj v x := fun x hx hxc hadj => by
    obtain ⟨k, hk, h1, h2, rfl⟩ := hslmem x hx
    rcases eq_or_lt_of_le h1 with rfl | hak
    · exact hva hadj.symm
    · have hkc : k < c := (eq_or_lt_of_le h2).resolve_left fun h => hxc (gidx P hk hc h)
      exact hbetween k hk hak hkc v hvT hadj.symm
  have hpath1 : IsPathFrom G (u :: (sl ++ [v])) u v :=
    isPathFrom_cons_concat hsl hua.symm hvc.symm huvnadj huv
      (fun h => hslnotT u h huT) (fun h => hslnotT v h hvT) huother hvother
  have hlen1 : (u :: (sl ++ [v])).length = c - a + 3 := by simp [hsllen]
  have hpath2 : IsPathFrom G (v :: (sl.reverse ++ [u])) v u :=
    isPathFrom_cons_concat (isPathFrom_reverse hsl) hvc.symm hua.symm
      (fun h => huvnadj h.symm) huv.symm
      (fun h => hslnotT v (List.mem_reverse.mp h) hvT)
      (fun h => hslnotT u (List.mem_reverse.mp h) huT)
      (fun x hx hxc => hvother x (List.mem_reverse.mp hx) hxc)
      (fun x hx hxa => huother x (List.mem_reverse.mp hx) hxa)
  have hlen2 : (v :: (sl.reverse ++ [u])).length = c - a + 3 := by simp [hsllen]
  refine ⟨?_, ?_⟩
  · by_contra ha1
    have hhole : IsHoleList G ((P[0]'(by omega)) :: (u :: (sl ++ [v]))) := by
      refine isHoleList_of_path_add_vertex hpath1 (by simp only [pathLength, hlen1]; omega)
        (by rw [hr0]; exact hr u huT) (by rw [hr0]; exact hr v hvT) ?_ ?_
      · intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hPT _ (List.getElem_mem (by omega)) (h ▸ huT)
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨k, hk, h1, h2, he⟩ := hslmem _ h'
            have : k = 0 := hP.nodup.getElem_inj_iff.mp he; omega
          · exact hPT _ (List.getElem_mem (by omega)) ((List.mem_singleton.mp h') ▸ hvT)
      · intro x hx
        have hx' : x ∈ sl := by simpa [interior] using hx
        obtain ⟨k, hk, h1, h2, rfl⟩ := hslmem x hx'
        exact path_not_adj_of_gap hP.isPathList (by omega) hk (by omega) (by omega)
    have heven := hG.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons, hlen1] at heven
    obtain ⟨t, ht⟩ := heven; omega
  · by_contra hcm
    have hhole : IsHoleList G ((P[P.length - 1]'(by omega)) :: (v :: (sl.reverse ++ [u]))) := by
      refine isHoleList_of_path_add_vertex hpath2 (by simp only [pathLength, hlen2]; omega)
        (by rw [hslast]; exact hs v hvT) (by rw [hslast]; exact hs u huT) ?_ ?_
      · intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hPT _ (List.getElem_mem (by omega)) (h ▸ hvT)
        · rcases List.mem_append.mp h with h' | h'
          · obtain ⟨k, hk, h1, h2, he⟩ := hslmem _ (List.mem_reverse.mp h')
            have : k = P.length - 1 := hP.nodup.getElem_inj_iff.mp he; omega
          · exact hPT _ (List.getElem_mem (by omega)) ((List.mem_singleton.mp h') ▸ huT)
      · intro x hx
        have hx' : x ∈ sl.reverse := by simpa [interior] using hx
        obtain ⟨k, hk, h1, h2, rfl⟩ := hslmem x (List.mem_reverse.mp hx')
        exact path_not_adj_of_gap hP.isPathList (by omega) hk (by omega) (by omega)
    have heven := hG.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons, hlen2] at heven
    obtain ⟨t, ht⟩ := heven; omega

/-- When `a = 1` and `c = P.length - 2` with no `T`-neighbours strictly between them, `u, v` form
a leap for `P`. -/
private theorem isLeapForPath_of_interval_ends {G : SimpleGraph V} {T : Set V}
    {P : List V} {r s u v : V} (hP : IsPathFrom G P r s)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T) (huT : u ∈ T) (hvT : v ∈ T)
    (huv : u ≠ v) (huvnadj : ¬ G.Adj u v)
    {a c : ℕ} (hac : a < c) (hc : c < P.length) (ha1 : a = 1) (hcm : c = P.length - 2)
    (hua : G.Adj (P[a]'(by omega)) u) (hvc : G.Adj (P[c]'hc) v)
    (huc : ¬ G.Adj (P[c]'hc) u) (hva : ¬ G.Adj (P[a]'(by omega)) v)
    (hbetween : ∀ (i : ℕ) (hi : i < P.length), a < i → i < c → ∀ t ∈ T, ¬ G.Adj (P[i]'hi) t) :
    IsLeapForPath G P u v := by
  have hba : a < P.length := by omega
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hslast : (P[P.length - 1]'(by omega)) = s :=
    getElem_last_of_getLast? hP.getLast?_eq (by omega)
  refine ⟨hP.isPathList, by omega, huv, huvnadj, ?_, ?_⟩
  · intro i hi
    refine ⟨fun hadj => by_contra fun hcon => ?_, ?_⟩
    · rcases eq_or_lt_of_le (by omega : i ≤ c) with rfl | hic
      · exact huc hadj.symm
      · exact hbetween i hi (by omega) hic u huT hadj.symm
    · rintro (rfl | rfl | h)
      · rw [gidx P hi (by omega) rfl, hr0]; exact (hr u huT).symm
      · exact (gidx P hba hi (by omega) ▸ hua).symm
      · rw [gidx P hi (by omega) h, hslast]; exact (hs u huT).symm
  · intro i hi
    refine ⟨fun hadj => by_contra fun hcon => ?_, ?_⟩
    · rcases eq_or_lt_of_le (by omega : 1 ≤ i) with h | hai
      · exact hva (by rw [gidx P hba hi (by omega)]; exact hadj.symm)
      · exact hbetween i hi (by omega) (by omega) v hvT hadj.symm
    · rintro (rfl | rfl | h)
      · rw [gidx P hi (by omega) rfl, hr0]; exact (hr v hvT).symm
      · exact (gidx P hc hi (by omega) ▸ hvc).symm
      · rw [gidx P hi (by omega) h, hslast]; exact (hs v hvT).symm

/-- Two endpoints of an odd-length interval with no `T`-neighbours strictly between them must share
a common neighbour in the stable set `T`, assuming no leap exists. -/
private theorem interval_core {G : SimpleGraph V} (hG : IsBerge G) {T : Set V}
    (hstable : Set.Pairwise T (fun x y => ¬ G.Adj x y))
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoLeap : ¬ (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b))
    {a c : ℕ} (hac : a < c) (hc : c < P.length)
    (hbetween : ∀ (i : ℕ) (hi : i < P.length), a < i → i < c → ∀ t ∈ T, ¬ G.Adj (P[i]'hi) t)
    (hodd : (c - a) % 2 = 1)
    (hu : ∃ t ∈ T, G.Adj (P[a]'(by omega)) t)
    (hv : ∃ t ∈ T, G.Adj (P[c]'hc) t) :
    ∃ t ∈ T, G.Adj (P[a]'(by omega)) t ∧ G.Adj (P[c]'hc) t := by
  by_contra hnc
  have hba : a < P.length := by omega
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  obtain ⟨u, huT, hua⟩ := hu
  obtain ⟨v, hvT, hvc⟩ := hv
  have huc : ¬ G.Adj (P[c]'hc) u := fun h => hnc ⟨u, huT, hua, h⟩
  have hva : ¬ G.Adj (P[a]'hba) v := fun h => hnc ⟨v, hvT, h, hvc⟩
  have huv : u ≠ v := fun h => huc (h ▸ hvc)
  have huvnadj : ¬ G.Adj u v := hstable huT hvT huv
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hslast : (P[P.length - 1]'(by omega)) = s :=
    getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have ha0 : a ≠ 0 := fun h => hva (by rw [gidx P hba (by omega) h, hr0]; exact hr v hvT)
  have hcm1 : c ≠ P.length - 1 := fun h =>
    huc (by rw [gidx P hc (by omega) h, hslast]; exact hs u huT)
  obtain ⟨ha1, hcm⟩ := interval_ends_eq_one_and_penultimate hG hP hPT hr hs huT hvT huv huvnadj
    hac hc hodd ha0 hcm1 hua hvc huc hva hbetween
  exact hnoLeap ⟨Nat.odd_iff.mpr (by omega), by omega, u, huT, v, hvT,
    isLeapForPath_of_interval_ends hP hr hs huT hvT huv huvnadj hac hc ha1 hcm
      hua hvc huc hva hbetween⟩

/-! ### The stable-set case -/

/-- For a nonempty stable set `T` with no leap, the count of consecutive marked pairs along `P` has
the same parity as `pathLength P`, and every consecutive marked pair has a common neighbour in `T`.
-/
private theorem marked_consecutive_parity_and_common {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V} (hTne : T.Nonempty) (hstable : Set.Pairwise T (fun x y => ¬ G.Adj x y))
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoLeap : ¬ (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b)) :
    let Mk : ℕ → Prop := fun i => ∃ x, P[i]? = some x ∧ ∃ t ∈ T, G.Adj x t
    haveI : DecidablePred Mk := Classical.decPred _
    (pathLength P) % 2 =
        ((Finset.Ico 0 (pathLength P)).filter (fun i => Mk i ∧ Mk (i + 1))).card % 2 ∧
      ∀ (i : ℕ) (hi : i + 1 < P.length), Mk i → Mk (i + 1) →
        ∃ t ∈ T, G.Adj (P[i]'(by omega)) t ∧ G.Adj (P[i + 1]'hi) t := by
  classical
  intro Mk
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hr0 : (P[0]'(by omega)) = r := getElem_zero_of_head? hP.head?_eq (by omega)
  have hslast : (P[P.length - 1]'(by omega)) = s :=
    getElem_last_of_getLast? hP.getLast?_eq (by omega)
  obtain ⟨t₀, ht₀⟩ := hTne
  have hMk_iff : ∀ (i : ℕ) (hi : i < P.length), (Mk i ↔ ∃ t ∈ T, G.Adj (P[i]'hi) t) := by
    intro i hi
    refine ⟨fun ⟨x, hx, t, ht, hadj⟩ => ?_,
      fun ⟨t, ht, hadj⟩ => ⟨_, List.getElem?_eq_getElem hi, t, ht, hadj⟩⟩
    rw [List.getElem?_eq_getElem hi] at hx; cases Option.some.inj hx; exact ⟨t, ht, hadj⟩
  have hMk_lt : ∀ i, Mk i → i < P.length := fun i ⟨x, hx, _⟩ => by_contra fun h => by
    rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
  have hMk0 : Mk 0 := (hMk_iff 0 (by omega)).mpr ⟨t₀, ht₀, by rw [hr0]; exact hr t₀ ht₀⟩
  have hMkm : Mk (pathLength P) := (hMk_iff (pathLength P) (by omega)).mpr ⟨t₀, ht₀, by
    rw [gidx P (n' := P.length - 1) (by omega) (by omega) (by omega), hslast]; exact hs t₀ ht₀⟩
  have good : ∀ a c : ℕ, a < c → Mk a → Mk c → (∀ i, a < i → i < c → ¬ Mk i) →
      (c - a) % 2 = 1 → c = a + 1 := by
    intro a c hac hMa hMc hbet hoddac
    have hcP : c < P.length := hMk_lt c hMc
    have haP : a < P.length := by omega
    have hbetween : ∀ (i : ℕ) (hi : i < P.length), a < i → i < c → ∀ t ∈ T, ¬ G.Adj (P[i]'hi) t :=
      fun i hi h1 h2 t ht hadj => hbet i h1 h2 ((hMk_iff i hi).mpr ⟨t, ht, hadj⟩)
    obtain ⟨t, htT, hta, htc⟩ := interval_core hG hstable hP hPT hr hs hnoLeap hac hcP hbetween
      hoddac ((hMk_iff a haP).mp hMa) ((hMk_iff c hcP).mp hMc)
    by_contra hne
    have hsl := isPathFrom_slice hP.isPathList hac hcP
    have hsllen : ((P.drop a).take (c - a + 1)).length = c - a + 1 :=
      length_slice P (le_of_lt hac) hcP
    have hhole : IsHoleList G (t :: (P.drop a).take (c - a + 1)) := by
      refine isHoleList_of_path_add_vertex hsl (by simp only [pathLength, hsllen]; omega)
        hta.symm htc.symm ?_ ?_
      · intro hmem
        obtain ⟨k, hk, -, -, he⟩ := (mem_slice_iff P (le_of_lt hac) hcP).mp hmem
        exact hPT _ (List.getElem_mem hk) (he ▸ htT)
      · intro x hx hadj
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_interior_slice_iff hP.isPathList hac hcP).mp hx
        exact hbetween k hk h1 h2 t htT hadj.symm
    have heven := hG.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons, hsllen] at heven
    obtain ⟨q, hq⟩ := heven; omega
  have hparity := marked_parity Mk good (pathLength P) 0 (pathLength P)
    (by omega) (by omega) hMk0 hMkm
  refine ⟨by convert hparity using 3; ext; simp only [Finset.mem_filter],
    fun i hi hMi hMi1 => ?_⟩
  exact interval_core hG hstable hP hPT hr hs hnoLeap (by omega : i < i + 1) hi
    (fun k _ h1 h2 => by omega) (by omega) ((hMk_iff i (by omega)).mp hMi)
    ((hMk_iff (i + 1) hi).mp hMi1)

/-- If every nonempty proper subset of `Tf` has count congruent to `p` modulo two, then the top
subset `Tf` has count congruent to the number of indices `i ∈ I` with `(N i).Nonempty`. -/
private theorem ie_mod_two_top {α : Type*} [DecidableEq α]
    (Tf : Finset α) (hTf : Tf.Nonempty) (I : Finset ℕ) (N : ℕ → Finset α)
    (hsub : ∀ i, N i ⊆ Tf) (p : ℕ)
    (hproper : ∀ S ∈ (Tf.powerset.filter (fun S => S.Nonempty)).erase Tf,
      (I.filter (fun i => S ⊆ N i)).card % 2 = p % 2) :
    (I.filter (fun i => Tf ⊆ N i)).card % 2 = (I.filter (fun i => (N i).Nonempty)).card % 2 := by
  have hie := ie_mod_two Tf I N hsub
  have hTfA : Tf ∈ Tf.powerset.filter (fun S => S.Nonempty) := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, hTf⟩
  have hsplit := Finset.add_sum_erase (Tf.powerset.filter (fun S => S.Nonempty))
    (fun S => (I.filter (fun i => S ⊆ N i)).card) hTfA
  have heven : ((Tf.powerset.filter (fun S => S.Nonempty)).erase Tf).card % 2 = 0 := by
    have hEq : Tf.powerset.filter (fun S => S.Nonempty) = Tf.powerset.erase ∅ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
        Finset.nonempty_iff_ne_empty]; tauto
    rw [Finset.card_erase_of_mem hTfA, hEq, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset]
    have hTfpos : 0 < Tf.card := Finset.card_pos.mpr hTf
    have h2 : 2 ^ Tf.card % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, Tf.card = k + 1 := ⟨Tf.card - 1, by omega⟩
      rw [hk, pow_succ]; omega
    have h2le : 2 ≤ 2 ^ Tf.card :=
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Tf.card := Nat.pow_le_pow_right (by norm_num) hTfpos
    omega
  have hsum0 : (∑ S ∈ (Tf.powerset.filter (fun S => S.Nonempty)).erase Tf,
      (I.filter (fun i => S ⊆ N i)).card) % 2 = 0 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hproper, Finset.sum_const, smul_eq_mul,
      Nat.mul_mod, heven]; simp
  rw [← hsplit] at hie
  omega

/-- In the stable-set case with no leap, inclusion-exclusion modulo two combined with the induction
hypothesis gives `(edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2`. -/
private theorem stableParity [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V} (hTne : T.Nonempty) (hstable : Set.Pairwise T (fun x y => ¬ G.Adj x y))
    {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ x ∈ P, x ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    (hnoLeap : ¬ (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
        ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b))
    (hIH : ∀ S : Set V, S.Nonempty → S ⊂ T →
      (edgeCompleteIndices G S P).ncard % 2 = pathLength P % 2) :
    (edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2 := by
  classical
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  obtain ⟨t₀, ht₀⟩ := hTne
  set Mk : ℕ → Prop := fun i => ∃ x, P[i]? = some x ∧ ∃ t ∈ T, G.Adj x t with hMkdef
  obtain ⟨hparity, common⟩ :=
    marked_consecutive_parity_and_common hG ⟨t₀, ht₀⟩ hstable hP hPT hr hs hnoLeap
  replace hparity : pathLength P % 2 =
      ((Finset.Ico 0 (pathLength P)).filter (fun i => Mk i ∧ Mk (i + 1))).card % 2 := by
    convert hparity using 3; ext; simp only [Finset.mem_filter]; exact Iff.rfl
  have hMk_iff : ∀ (i : ℕ) (hi : i < P.length),
      (Mk i ↔ ∃ t ∈ T, G.Adj (P[i]'hi) t) := fun i hi => by
    refine ⟨fun ⟨x, hx, t, ht, hadj⟩ => ?_,
      fun ⟨t, ht, hadj⟩ => ⟨_, List.getElem?_eq_getElem hi, t, ht, hadj⟩⟩
    rw [List.getElem?_eq_getElem hi] at hx; cases Option.some.inj hx; exact ⟨t, ht, hadj⟩
  have hTfin : T.Finite := Set.toFinite T
  set Tf : Finset V := hTfin.toFinset
  have hTfmem : ∀ x, x ∈ Tf ↔ x ∈ T := fun x => hTfin.mem_toFinset
  have hTfcoe : (↑Tf : Set V) = T := hTfin.coe_toFinset
  set N : ℕ → Finset V := fun i => Tf.filter
    (fun t => ∃ x y : V, P[i]? = some x ∧ P[i + 1]? = some y ∧ G.Adj x t ∧ G.Adj y t) with hNdef
  have hNmem : ∀ (i : ℕ) (hi : i + 1 < P.length) (t : V),
      (t ∈ N i ↔ (t ∈ T ∧ G.Adj (P[i]'(by omega)) t ∧ G.Adj (P[i + 1]'hi) t)) := by
    intro i hi t
    rw [hNdef]; simp only [Finset.mem_filter, hTfmem]
    refine ⟨fun ⟨ht, x, y, hx, hy, h1, h2⟩ => ?_, fun ⟨ht, h1, h2⟩ =>
      ⟨ht, _, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, h1, h2⟩⟩
    rw [List.getElem?_eq_getElem (by omega)] at hx; rw [List.getElem?_eq_getElem hi] at hy
    cases Option.some.inj hx; cases Option.some.inj hy; exact ⟨ht, h1, h2⟩
  have hDeq : (Finset.range (pathLength P)).filter (fun i => (N i).Nonempty) =
      (Finset.Ico 0 (pathLength P)).filter (fun i => Mk i ∧ Mk (i + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨him, t, htN⟩
      have hi : i + 1 < P.length := by omega
      obtain ⟨htT, h1, h2⟩ := (hNmem i hi t).mp htN
      exact ⟨⟨Nat.zero_le _, him⟩, (hMk_iff i (by omega)).mpr ⟨t, htT, h1⟩,
        (hMk_iff (i + 1) hi).mpr ⟨t, htT, h2⟩⟩
    · rintro ⟨⟨-, him⟩, hMi, hMi1⟩
      have hi : i + 1 < P.length := by omega
      obtain ⟨t, htT, h1, h2⟩ := common i hi hMi hMi1
      exact ⟨him, t, (hNmem i hi t).mpr ⟨htT, h1, h2⟩⟩
  have hfS : ∀ S : Finset V, S ⊆ Tf →
      ((Finset.range (pathLength P)).filter (fun i => S ⊆ N i)).card =
        (edgeCompleteIndices G (↑S : Set V) P).ncard := by
    intro S hSsub
    have hset : edgeCompleteIndices G (↑S : Set V) P =
        ↑((Finset.range (pathLength P)).filter (fun i => S ⊆ N i)) := by
      ext i
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
      constructor
      · intro hmem
        have hi := edgeCompleteIndices_lt hmem
        obtain ⟨h1, h2⟩ := (mem_edgeCompleteIndices_iff hP.isPathList hi).mp hmem
        exact ⟨by omega, fun t htS => (hNmem i hi t).mpr
          ⟨(hTfmem t).mp (hSsub htS), h1 t htS, h2 t htS⟩⟩
      · rintro ⟨him, hsub⟩
        have hi : i + 1 < P.length := by omega
        exact (mem_edgeCompleteIndices_iff hP.isPathList hi).mpr
          ⟨fun t htS => ((hNmem i hi t).mp (hsub htS)).2.1,
           fun t htS => ((hNmem i hi t).mp (hsub htS)).2.2⟩
    rw [hset, Set.ncard_coe_finset]
  have htop := ie_mod_two_top Tf ⟨t₀, (hTfmem t₀).mpr ht₀⟩ (Finset.range (pathLength P)) N
    (fun i => Finset.filter_subset _ _) (pathLength P) fun S hS => by
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨hSne, hSsub, ⟨x, hx⟩⟩ := hS
      rw [hfS S hSsub]
      have hcoesub : (↑S : Set V) ⊆ T := by rw [← hTfcoe]; exact Finset.coe_subset.mpr hSsub
      refine hIH (↑S) ⟨x, hx⟩ ⟨hcoesub, fun hcon => hSne (Finset.coe_injective ?_)⟩
      rw [hTfcoe]; exact Set.Subset.antisymm hcoesub hcon
  rw [hfS Tf (Finset.Subset.refl _), hTfcoe, hDeq] at htop
  omega

/-! ### The strengthened trichotomy, by strong induction -/

/-- The three-way conclusion of the parity form of the Roussel-Rubio lemma. -/
private def RR (G : SimpleGraph V) (T : Set V) (P : List V) : Prop :=
  ((edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2) ∨
  (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
    ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b) ∨
  (pathLength P = 3 ∧
    ∃ c d : V, interior P = [c, d] ∧
      ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
        ∀ w ∈ interior Q, w ∈ T)

/-- Splits `P` at a `T`-complete interior vertex `z` and applies the induction hypothesis to both
halves to obtain the parity conclusion. -/
private theorem parity_of_complete_interior {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V} {P : List V} {r s : V} (hP : IsPathFrom G P r s) (hPT : ∀ w ∈ P, w ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T)
    {z : V} (hzint : z ∈ interior P) (hzc : VertexComplete G z T)
    (hsub : ∀ (Q : List V) (a b : V), Q.length < P.length → IsPathFrom G Q a b →
      (∀ w ∈ Q, w ∉ T) → VertexComplete G a T → VertexComplete G b T → RR G T Q) :
    (edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2 := by
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathList
  have hr0 : (P[0]'(path_length_pos hP.isPathList)) = r :=
    getElem_zero_of_head? hP.head?_eq (path_length_pos hP.isPathList)
  have hslast : (P[P.length - 1]'(by have := path_length_pos hP.isPathList; omega)) = s :=
    getElem_last_of_getLast? hP.getLast?_eq (path_length_pos hP.isPathList)
  obtain ⟨k, hk, hk1, hk2, he⟩ := exists_getElem_of_mem_interior hP.isPathList hzint
  have hzsome : P[k]? = some z := by rw [List.getElem?_eq_getElem hk, he]
  have htake : IsPathFrom G (P.take (k + 1)) r z := by
    have hsl := isPathFrom_slice hP.isPathList (by omega : 0 < k) hk
    rw [List.drop_zero, Nat.sub_zero, hr0, he] at hsl; exact hsl
  have hdroplen : (P.drop k).length = P.length - k := List.length_drop
  have hdrop : IsPathFrom G (P.drop k) z s := by
    have hsl := isPathFrom_slice hP.isPathList (by omega : k < P.length - 1) (by omega)
    have hred : (P.drop k).take (P.length - 1 - k + 1) = P.drop k :=
      List.take_of_length_le (by rw [hdroplen]; omega)
    rw [hred, he, hslast] at hsl; exact hsl
  have htakelen : (P.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hLeft := hsub (P.take (k + 1)) r z (by rw [htakelen]; omega) htake
    (fun w hw => hPT w (List.take_subset _ _ hw)) hr hzc
  have hRight := hsub (P.drop k) z s (by rw [hdroplen]; omega) hdrop
    (fun w hw => hPT w (List.drop_subset _ _ hw)) hzc hs
  exact completeEdge_parity_of_split_at_complete G hG T P r s hP hPT hr hs
    k (by omega) (by omega) z hzsome hLeft hRight

/-- Proves the strengthened trichotomy by strong induction on `P.length + T.ncard`. -/
private theorem parityFormAux [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) :
    ∀ (n : ℕ) (T : Set V) (P : List V) (r s : V), P.length + T.ncard ≤ n →
      AnticonnectedSet G T → IsPathFrom G P r s → (∀ w ∈ P, w ∉ T) →
      VertexComplete G r T → VertexComplete G s T → RR G T P := by
  classical
  intro n
  induction n with
  | zero =>
      intro T P r s hmeas _ hP _ _ _
      exact absurd hmeas (by have := path_length_pos hP.isPathList; omega)
  | succ n ih =>
      intro T P r s hmeas hT hP hPT hr hs
      have hTfin : T.Finite := Set.toFinite T
      by_cases hbase : T = ∅ ∨ pathLength P ≤ 2
      · exact Or.inl (completeEdge_parity_base G T P r s hP hr hs hbase)
      have hTne : T.Nonempty := (Set.eq_empty_or_nonempty T).resolve_left fun h => hbase (Or.inl h)
      by_cases hleap : Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
          ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b
      · exact Or.inr (Or.inl hleap)
      by_cases hanti : pathLength P = 3 ∧
          ∃ c d : V, interior P = [c, d] ∧
            ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
              ∀ w ∈ interior Q, w ∈ T
      · exact Or.inr (Or.inr hanti)
      by_cases hcase : ∃ z ∈ interior P, VertexComplete G z T
      · obtain ⟨z, hzint, hzc⟩ := hcase
        exact Or.inl (parity_of_complete_interior hG hP hPT hr hs hzint hzc
          fun Q a b hQlen hQ hQT ha hb => ih T Q a b (by omega) hT hQ hQT ha hb)
      · have hnoInt : ∀ z ∈ interior P, ¬ VertexComplete G z T := fun z hz hc => hcase ⟨z, hz, hc⟩
        by_cases hstable : Set.Pairwise T (fun x y => ¬ G.Adj x y)
        · have hsubAnti : ∀ S : Set V, S ⊆ T → AnticonnectedSet G S := by
            intro S hsub x y
            by_cases hxy : (x : V) = y
            · rw [Subtype.ext hxy]
            · exact SimpleGraph.Adj.reachable
                ((SimpleGraph.compl_adj ..).mpr ⟨hxy, hstable (hsub x.2) (hsub y.2) hxy⟩)
          have hIH : ∀ S : Set V, S.Nonempty → S ⊂ T →
              (edgeCompleteIndices G S P).ncard % 2 = pathLength P % 2 := by
            intro S _ hSss
            have hcard : S.ncard < T.ncard := Set.ncard_lt_ncard hSss hTfin
            rcases ih S P r s (by omega) (hsubAnti S hSss.1) hP
              (fun w hw hc => hPT w hw (hSss.1 hc))
              (fun x hx => hr x (hSss.1 hx)) (fun x hx => hs x (hSss.1 hx)) with h | h | h
            · exact h
            · obtain ⟨h1, h2, a, ha, b, hb, hlp⟩ := h
              exact absurd ⟨h1, h2, a, hSss.1 ha, b, hSss.1 hb, hlp⟩ hleap
            · obtain ⟨h1, c, d, hcd, Q, hQ, hQodd, hQint⟩ := h
              exact absurd ⟨h1, c, d, hcd, Q, hQ, hQodd, fun w hw => hSss.1 (hQint w hw)⟩ hanti
          exact Or.inl (stableParity hG hTne hstable hP hPT hr hs hleap hIH)
        · have hproper : ∀ S : Set V, S ⊂ T → AnticonnectedSet G S → RR G S P := by
            intro S hSss hSanti
            have hcard : S.ncard < T.ncard := Set.ncard_lt_ncard hSss hTfin
            exact ih S P r s (by omega) hSanti hP (fun w hw hc => hPT w hw (hSss.1 hc))
              (fun x hx => hr x (hSss.1 hx)) (fun x hx => hs x (hSss.1 hx))
          rcases completeEdge_parity_or_antipath_of_not_stable G hG T hTne hT hstable P r s hP hPT
            hr hs hnoInt hleap hproper with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-- Let `G` be Berge, `T` anticonnected, and `P` a path from `r` to `s` disjoint from `T` with `r,
s` both `T`-complete. Then the number of `T`-complete edges of `P` has the same parity as the length
of `P`, or `P` has odd length at least three and a leap in `T`, or `P` has length three and its two
interior vertices are joined by an odd antipath with interior in `T`. -/
theorem completeEdge_parity_or_leap_or_antipath
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (T : Set V)
    (hT : AnticonnectedSet G T) (P : List V) (r s : V)
    (hP : IsPathFrom G P r s) (hPT : ∀ w ∈ P, w ∉ T)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T) :
    let completeEdgeIndices : Set ℕ :=
      {i | i + 1 < P.length ∧
        ∃ u v : V, P[i]? = some u ∧ P[i + 1]? = some v ∧
          EdgeComplete G T u v}
    completeEdgeIndices.ncard % 2 = pathLength P % 2 ∨
    (Odd (pathLength P) ∧ 3 ≤ pathLength P ∧
      ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b) ∨
    (pathLength P = 3 ∧
      ∃ c d : V, interior P = [c, d] ∧
        ∃ Q : List V, IsAntipathFrom G Q c d ∧ Odd (pathLength Q) ∧
          ∀ w ∈ interior Q, w ∈ T) := by
  classical
  exact parityFormAux G hG (P.length + T.ncard) T P r s le_rfl hT hP hPT hr hs

end PaperLib.PerfectGraph
