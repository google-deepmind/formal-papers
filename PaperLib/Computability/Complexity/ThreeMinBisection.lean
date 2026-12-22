module

public import PaperLib.Computability.Complexity.ThreeMinBisection.Gadget
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# NP-Completeness of Cubic Minimum Bisection (`ThreeMinBisection`)

Completes the reduction `toThreeMinBisection` from `MinBisection` to `ThreeMinBisection` by
proving backward soundness (any bisection of the cubic torus-gadget graph of width `≤ 2k` induces
a bisection of the original graph of width `≤ k`) and concluding `ThreeMinBisection_npComplete`.

## Main results

* `PaperLib.Complexity.MinBisection.torusReductionGraph_backward`: backward soundness.
* `PaperLib.Complexity.MinBisection.toThreeMinBisection_mem_iff`: reduction correctness.
* `PaperLib.Complexity.ThreeMinBisection_npComplete`: `IsNPComplete encodeMinBisection
  ThreeMinBisection`.

## References

* T. N. Bui, S. Chaudhuri, F. T. Leighton, and M. Sipser, *Graph bisection algorithms with good
  average case behavior*, Combinatorica **7** (1987), 171–191.
* P. Berman and M. Karpinski, *Approximation hardness of bounded degree MIN-CSP and
  MIN-BISECTION*, Proc. 29th ICALP, LNCS **2380** (2002), 623–632.
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability

namespace MinBisection

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (hf a ▸ hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma getD_encodeFinGraph (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.1) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma length_filter_lt_of_pairwise :
    ∀ {L : List ℕ} (_ : L.Pairwise (· < ·)) {i : ℕ} (hi : i < L.length),
      (L.filter fun w ↦ decide (w < L[i]'hi)).length = i
  | [], _, _, hi => nomatch hi
  | a :: t, hp, 0, _ => by
    rw [List.pairwise_cons] at hp
    simp only [List.getElem_cons_zero, List.filter_cons, lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    exact List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx ↦ by
      simp only [decide_eq_true_eq, not_lt]; exact le_of_lt (hp.1 x hx))
  | a :: t, hp, i + 1, hi => by
    rw [List.pairwise_cons] at hp
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    have hlt : a < t[i]'hi' := hp.1 _ (List.getElem_mem hi')
    simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true_eq, hlt, ↓reduceIte,
      List.length_cons]
    exact congrArg Nat.succ (length_filter_lt_of_pairwise hp.2 hi')

private lemma torusVid_coords {K : ℕ} (u : ℕ) {r c t : ℕ} (hK : 0 < K) (hr : r < K) (hc : c < K)
    (ht : t < 4) :
    torusVid K u r c t % 4 = t ∧
    (torusVid K u r c t / 4) % K = c ∧
    (torusVid K u r c t / 4 / K) % K = r ∧
    torusVid K u r c t / 4 / K / K = u := by
  have h1 : torusVid K u r c t / 4 = (u * K + r) * K + c := by
    rw [torusVid_eq]; omega
  have h2 : torusVid K u r c t / 4 / K = u * K + r := by
    rw [h1, Nat.mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hc, add_zero]
  refine ⟨by rw [torusVid_eq]; omega, ?_, ?_, ?_⟩
  · rw [h1, Nat.mul_comm _ K, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · rw [h2, Nat.mul_comm _ K, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [h2, Nat.mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hr, add_zero]

private theorem ne_succ_mod {a K : ℕ} (hK : 2 ≤ K) (ha : a < K)
    (h : a = (a + 1) % K) : False := by
  by_cases ha1 : a + 1 < K
  · rw [Nat.mod_eq_of_lt ha1] at h; omega
  · have : a + 1 = K := by omega
    rw [this, Nat.mod_self] at h; omega

private theorem torusVid_div (K u r c t : ℕ)
    (hr : r < K) (hc : c < K) (ht : t < 4) :
    torusVid K u r c t / (4 * K * K) = u := by
  have hm : (r * K + c) * 4 + t < 4 * K * K := by
    have : r * K + c < K * K := by
      have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hr); nlinarith
    nlinarith
  have heq : torusVid K u r c t = (4 * K * K) * u + ((r * K + c) * 4 + t) := by
    simp only [torusVid_eq]; ring
  rw [heq, Nat.mul_add_div (by nlinarith), Nat.div_eq_of_lt hm, add_zero]

private def torusIntList (K : ℕ) (isInA : ℕ → ℕ → Bool) (u : ℕ) : List (ℕ × ℕ) :=
  ((List.range K).flatMap fun r =>
    ((List.range K).filter fun c =>
      isInA u (torusVid K u r c 0) != isInA u (torusVid K u r c 2)).map
      (fun c => (torusVid K u r c 0, torusVid K u r c 2)) ++
    ((List.range K).filter fun c =>
      isInA u (torusVid K u r c 2) != isInA u (torusVid K u r ((c + 1) % K) 0)).map
      (fun c => (torusVid K u r c 2, torusVid K u r ((c + 1) % K) 0))) ++
  ((List.range K).flatMap fun c =>
    ((List.range K).filter fun r =>
      isInA u (torusVid K u r c 1) != isInA u (torusVid K u r c 3)).map
      (fun r => (torusVid K u r c 1, torusVid K u r c 3)) ++
    ((List.range K).filter fun r =>
      isInA u (torusVid K u r c 3) != isInA u (torusVid K u ((r + 1) % K) c 1)).map
      (fun r => (torusVid K u r c 3, torusVid K u ((r + 1) % K) c 1))) ++
  (((List.range K).flatMap fun r => (List.range K).map fun c => (r, c)).filter fun p =>
    isInA u (torusVid K u p.1 p.2 2) != isInA u (torusVid K u p.1 p.2 3)).map
    (fun p => (torusVid K u p.1 p.2 2, torusVid K u p.1 p.2 3))

private theorem torusIntList_div_eq (K : ℕ) (hK_pos : 0 < K) (isInA : ℕ → ℕ → Bool)
    (u : ℕ) (p : ℕ × ℕ) (hp : p ∈ torusIntList K isInA u) :
    p.1 / (4 * K * K) = u ∧ p.2 / (4 * K * K) = u := by
  simp only [torusIntList, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range] at hp
  rcases hp with ((⟨r, hr, ⟨c, ⟨hc, _⟩, rfl⟩ | ⟨c, ⟨hc, _⟩, rfl⟩⟩) |
      ⟨c, hc, ⟨r, ⟨hr, _⟩, rfl⟩ | ⟨r, ⟨hr, _⟩, rfl⟩⟩) |
      ⟨⟨r, c⟩, ⟨⟨r', hr, c', hc, heq⟩, _⟩, rfl⟩
  · exact ⟨torusVid_div K u r c 0 hr hc (by omega),
      torusVid_div K u r c 2 hr hc (by omega)⟩
  · exact ⟨torusVid_div K u r c 2 hr hc (by omega),
      torusVid_div K u r ((c + 1) % K) 0 hr (Nat.mod_lt _ hK_pos) (by omega)⟩
  · exact ⟨torusVid_div K u r c 1 hr hc (by omega),
      torusVid_div K u r c 3 hr hc (by omega)⟩
  · exact ⟨torusVid_div K u r c 3 hr hc (by omega),
      torusVid_div K u ((r + 1) % K) c 1 (Nat.mod_lt _ hK_pos) hc (by omega)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨torusVid_div K u r' c' 2 hr hc (by omega),
      torusVid_div K u r' c' 3 hr hc (by omega)⟩

private theorem torusIntList_nodup (K : ℕ) (hK_pos : 0 < K) (n : ℕ) (isInA : ℕ → ℕ → Bool) :
    ((List.range n).flatMap (torusIntList K isInA)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · have hnd_row : ((List.range K).flatMap fun r =>
        ((List.range K).filter fun c =>
          isInA u (torusVid K u r c 0) != isInA u (torusVid K u r c 2)).map
          (fun c => (torusVid K u r c 0, torusVid K u r c 2)) ++
        ((List.range K).filter fun c =>
          isInA u (torusVid K u r c 2) != isInA u (torusVid K u r ((c + 1) % K) 0)).map
          (fun c => (torusVid K u r c 2, torusVid K u r ((c + 1) % K) 0))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [List.mem_range] at hr
        rw [List.nodup_append]
        refine ⟨(List.nodup_range.filter _).map_on fun c1 hc1 c2 hc2 h =>
            (torusVid_injective hK_pos hr (List.mem_range.mp (List.mem_filter.mp hc1).1)
              (by omega)
              hr (List.mem_range.mp (List.mem_filter.mp hc2).1) (by omega)
                (Prod.mk.inj h).1).2.2.1,
          (List.nodup_range.filter _).map_on fun c1 hc1 c2 hc2 h =>
            (torusVid_injective hK_pos hr (List.mem_range.mp (List.mem_filter.mp hc1).1)
              (by omega)
              hr (List.mem_range.mp (List.mem_filter.mp hc2).1) (by omega)
                (Prod.mk.inj h).1).2.2.1,
          fun p hp q hq heq => by
            subst heq
            obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hp
            obtain ⟨c2, hc2, h2⟩ := List.mem_map.mp hq
            have h1 := torusVid_injective hK_pos hr (List.mem_range.mp (List.mem_filter.mp
              hc2).1) (by omega)
              hr (List.mem_range.mp (List.mem_filter.mp hc1).1) (by omega)
                (Prod.mk.inj h2).1
            exact absurd h1.2.2.2 (by decide)⟩
      · refine List.nodup_range.pairwise_of_forall_ne fun r1 hr1 r2 hr2 hne => ?_
        intro p hp1 hp2
        rw [List.mem_range] at hr1 hr2
        simp only [List.mem_append, List.mem_map, List.mem_filter,
          List.mem_range] at hp1 hp2
        rcases hp1 with ⟨c1, ⟨hc1, _⟩, rfl⟩ | ⟨c1, ⟨hc1, _⟩, rfl⟩ <;>
          rcases hp2 with ⟨c2, ⟨hc2, _⟩, h2⟩ | ⟨c2, ⟨hc2, _⟩, h2⟩ <;>
          exact hne (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
            (Prod.mk.inj h2).1).2.1.symm
    have hnd_col : ((List.range K).flatMap fun c =>
        ((List.range K).filter fun r =>
          isInA u (torusVid K u r c 1) != isInA u (torusVid K u r c 3)).map
          (fun r => (torusVid K u r c 1, torusVid K u r c 3)) ++
        ((List.range K).filter fun r =>
          isInA u (torusVid K u r c 3) != isInA u (torusVid K u ((r + 1) % K) c 1)).map
          (fun r => (torusVid K u r c 3, torusVid K u ((r + 1) % K) c 1))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [List.mem_range] at hc
        rw [List.nodup_append]
        refine ⟨(List.nodup_range.filter _).map_on fun r1 hr1 r2 hr2 h =>
            (torusVid_injective hK_pos (List.mem_range.mp (List.mem_filter.mp hr1).1) hc
              (by omega)
              (List.mem_range.mp (List.mem_filter.mp hr2).1) hc (by omega)
                (Prod.mk.inj h).1).2.1,
          (List.nodup_range.filter _).map_on fun r1 hr1 r2 hr2 h =>
            (torusVid_injective hK_pos (List.mem_range.mp (List.mem_filter.mp hr1).1) hc
              (by omega)
              (List.mem_range.mp (List.mem_filter.mp hr2).1) hc (by omega)
                (Prod.mk.inj h).1).2.1,
          fun p hp q hq heq => by
            subst heq
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hp
            obtain ⟨r2, hr2, h2⟩ := List.mem_map.mp hq
            have h1 := torusVid_injective hK_pos (List.mem_range.mp (List.mem_filter.mp
              hr2).1) hc (by omega)
              (List.mem_range.mp (List.mem_filter.mp hr1).1) hc (by omega)
                (Prod.mk.inj h2).1
            exact absurd h1.2.2.2 (by decide)⟩
      · refine List.nodup_range.pairwise_of_forall_ne fun c1 hc1 c2 hc2 hne => ?_
        intro p hp1 hp2
        rw [List.mem_range] at hc1 hc2
        simp only [List.mem_append, List.mem_map, List.mem_filter,
          List.mem_range] at hp1 hp2
        rcases hp1 with ⟨r1, ⟨hr1, _⟩, rfl⟩ | ⟨r1, ⟨hr1, _⟩, rfl⟩ <;>
          rcases hp2 with ⟨r2, ⟨hr2, _⟩, h2⟩ | ⟨r2, ⟨hr2, _⟩, h2⟩ <;>
          exact hne (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
            (Prod.mk.inj h2).1).2.2.1.symm
    have hnd_cd : ((((List.range K).flatMap fun r => (List.range K).map fun c => (r, c)).filter
        fun p => isInA u (torusVid K u p.1 p.2 2) != isInA u (torusVid K u p.1 p.2 3)).map
        (fun p => (torusVid K u p.1 p.2 2, torusVid K u p.1 p.2 3))).Nodup := by
      refine (List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun r _ =>
        List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),
        List.nodup_range.pairwise_of_forall_ne fun r1 _ r2 _ hne p h1 h2 => by
          obtain ⟨_, _, h1⟩ := List.mem_map.mp h1
          obtain ⟨_, _, h2⟩ := List.mem_map.mp h2
          exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)⟩)).map_on ?_
      intro p1 hp1 p2 hp2 h
      simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hp1 hp2
      obtain ⟨⟨r1, hr1, c1, hc1, rfl⟩, _⟩ := hp1
      obtain ⟨⟨r2, hr2, c2, hc2, rfl⟩, _⟩ := hp2
      have hi := torusVid_injective hK_pos hr1 hc1 (by omega) hr2 hc2 (by omega) (Prod.mk.inj h).1
      exact Prod.ext hi.2.1 hi.2.2.1
    dsimp only [torusIntList]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_row, hnd_col, ?_⟩, hnd_cd, ?_⟩
    · intro p hp q hq heq; subst heq
      simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_range] at hp hq
      obtain ⟨r1, hr1, ⟨c1, ⟨hc1, _⟩, rfl⟩ | ⟨c1, ⟨hc1, _⟩, rfl⟩⟩ := hp <;>
        obtain ⟨c2, hc2, ⟨r2, ⟨hr2, _⟩, h2⟩ | ⟨r2, ⟨hr2, _⟩, h2⟩⟩ := hq <;>
        (have := (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
          (Prod.mk.inj h2).1).2.2.2; omega)
    · intro p hp q hq heq; subst heq
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range] at hp hq
      obtain ⟨⟨r2, c2⟩, ⟨⟨r2', hr2, c2', hc2, heq2⟩, _⟩, h2⟩ := hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
      rcases hp with ⟨r1, hr1, ⟨c1, ⟨hc1, _⟩, rfl⟩ | ⟨c1, ⟨hc1, _⟩, rfl⟩⟩ |
          ⟨c1, hc1, ⟨r1, ⟨hr1, _⟩, rfl⟩ | ⟨r1, ⟨hr1, _⟩, rfl⟩⟩
      · have := (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
          (Prod.mk.inj h2).1).2.2.2; omega
      · have := (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 (Nat.mod_lt _ hK_pos)
          (by omega) (Prod.mk.inj h2).2).2.2.2; omega
      · have := (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
          (Prod.mk.inj h2).1).2.2.2; omega
      · have := (torusVid_injective hK_pos hr2 hc2 (by omega) hr1 hc1 (by omega)
          (Prod.mk.inj h2).1).2.2.2; omega
  · refine List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_
    exact hne ((torusIntList_div_eq K hK_pos isInA u1 p hp1).1.symm.trans
      (torusIntList_div_eq K hK_pos isInA u2 p hp2).1)

private def torusPairDir (K n : ℕ) (e : ℕ × ℕ) : Prop :=
  (∃ u < n, ∃ r < K, ∃ c < K,
    (e = (torusVid K u r c 0, torusVid K u r c 2)) ∨
    (e = (torusVid K u r c 2, torusVid K u r ((c + 1) % K) 0)) ∨
    (e = (torusVid K u r c 1, torusVid K u r c 3)) ∨
    (e = (torusVid K u r c 3, torusVid K u ((r + 1) % K) c 1)) ∨
    (e = (torusVid K u r c 2, torusVid K u r c 3))) ∨
  (∃ u < n, ∃ v < n, u < v ∧ ∃ i < K, ∃ j < K,
    (e = (torusVid K u i i 0, torusVid K v j j 0)) ∨
    (e = (torusVid K u i i 1, torusVid K v j j 1)))

private theorem torus_pair_no_reverse {K n : ℕ} (hK_ge : 8 ≤ K) (hK_pos : 0 < K)
    {p q : ℕ × ℕ} (hp : torusPairDir K n p) (hq : torusPairDir K n q)
    (h1 : p.1 = q.2) (h2 : p.2 = q.1) : False := by
  rcases hp with ⟨u1, hu1, r1, hr1, c1, hc1, hp1⟩ | ⟨u1, hu1, v1, hv1, huv1,
    i1, hi1, j1, hj1, hp1⟩ <;>
    rcases hq with ⟨u2, hu2, r2, hr2, c2, hc2, hq1⟩ | ⟨u2, hu2, v2, hv2,
      huv2, i2, hi2, j2, hj2, hq1⟩
  · rcases hp1 with rfl | rfl | rfl | rfl | rfl <;> rcases hq1 with rfl | rfl | rfl | rfl
      | rfl
    all_goals
      dsimp only at h1 h2
      have ha :=
        torusVid_injective hK_pos hr1 hc1 (by omega)
        (by first | exact hr2 | exact Nat.mod_lt _ hK_pos)
        (by first | exact hc2 | exact Nat.mod_lt _ hK_pos) (by omega) h1
      have hb :=
        torusVid_injective hK_pos (by first | exact hr1 | exact Nat.mod_lt _ hK_pos)
        (by first | exact hc1 | exact Nat.mod_lt _ hK_pos) (by omega)
        hr2 hc2 (by omega) h2
      try omega
    · exact ne_succ_mod (by omega) hc2 (hb.2.2.1.symm.trans ha.2.2.1)
    · exact ne_succ_mod (by omega) hc1 (ha.2.2.1.trans hb.2.2.1.symm)
    · exact ne_succ_mod (by omega) hr2 (hb.2.1.symm.trans ha.2.1)
    · exact ne_succ_mod (by omega) hr1 (ha.2.1.trans hb.2.1.symm)
  · rcases hp1 with rfl | rfl | rfl | rfl | rfl <;> rcases hq1 with rfl | rfl <;>
      (dsimp only at h1 h2;
       have ha :=
         torusVid_injective hK_pos hr1 hc1
           (by omega) hj2 hj2 (by omega) h1;
       have hb :=
         torusVid_injective hK_pos (by first | exact hr1 | exact Nat.mod_lt _ hK_pos)
         (by first | exact hc1 | exact Nat.mod_lt _ hK_pos)
           (by omega) hi2 hi2 (by omega) h2;
       omega)
  · rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only at h1 h2;
       have ha := torusVid_injective hK_pos hi1 hi1 (by omega)
         (by first | exact hr2 | exact Nat.mod_lt _ hK_pos)
         (by first | exact hc2 | exact Nat.mod_lt _ hK_pos) (by omega) h1;
       have hb := torusVid_injective hK_pos hj1 hj1 (by omega)
         hr2 hc2 (by omega) h2;
       omega)
  · rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
      (dsimp only at h1 h2;
       have ha := torusVid_injective hK_pos hi1 hi1 (by omega) hj2 hj2 (by omega) h1;
       have hb := torusVid_injective hK_pos hj1 hj1 (by omega) hi2 hi2 (by omega) h2;
       omega)

/-- Backward soundness of `torusReductionGraph`: any bisection of width `≤ 2 * x.2` on
`torusReductionGraph x.1` induces a bisection of `x.1` of width `≤ x.2`. -/
theorem torusReductionGraph_backward (x : MinBisectionInstance)
    (hbig : ¬ (x.1.1 * x.1.1 ≤ x.2))
    (hmem : (torusReductionGraph x.1, 2 * x.2) ∈ ThreeMinBisection) :
    x ∈ MinBisection := by
  classical
  rcases x with ⟨G, B⟩
  dsimp only at hbig hmem ⊢
  set n := G.1
  set K := 4 * n * n + 8
  set bits := _root_.SimpleGraph.encodeFinGraph G
  have hK_ge : 8 ≤ K := by omega
  have hK_pos : 0 < K := by omega
  let nbrs (u : ℕ) : List ℕ :=
    (List.range n).filter fun v => bits.getD (u * n + v) false
  let crossEdges := (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && bits.getD (u * n + v) false).flatMap fun v =>
        let i := (nbrs u).idxOf v
        let j := (nbrs v).idxOf u
        [(torusVid K u i i 0, torusVid K v j j 0),
         (torusVid K u i i 1, torusVid K v j j 1)]
  have hadj_bit : ∀ {u v : ℕ} (hu : u < n) (hv : v < n),
      bits.getD (u * n + v) false = true ↔ G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun {u v} hu hv => by
    dsimp only [bits]
    rw [getD_encodeFinGraph G ⟨u, hu⟩ ⟨v, hv⟩]
    simp
  have hnbrs_len : ∀ u < n, (nbrs u).length < K := fun u _ => by
    have h1 : (nbrs u).length ≤ (List.range n).length := List.length_filter_le _ _
    rw [List.length_range] at h1; dsimp only [K]; nlinarith
  have hmem_nbrs : ∀ {u v : ℕ} (hu : u < n),
      v ∈ nbrs u ↔ ∃ hv : v < n, G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun {u v} hu => by
    simp only [nbrs, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hv, hb⟩ => ⟨hv, (hadj_bit hu hv).mp hb⟩,
      fun ⟨hv, ha⟩ => ⟨hv, (hadj_bit hu hv).mpr ha⟩⟩
  have hidx_lt : ∀ {u v : ℕ} (hu : u < n) (hv : v < n),
      G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ → (nbrs u).idxOf v < (nbrs u).length := fun {u v} hu hv hadj =>
    List.idxOf_lt_length_of_mem ((hmem_nbrs hu).mpr ⟨hv, hadj⟩)
  have hidx_inj : ∀ u v1 v2, v1 ∈ nbrs u → v2 ∈ nbrs u →
      (nbrs u).idxOf v1 = (nbrs u).idxOf v2 → v1 = v2 := fun u v1 v2 h1 _ heq =>
    (List.idxOf_inj h1).mp heq
  have hrank_eq_idxOf : ∀ {u v : ℕ} (hu : u < n) (hv : v < n),
      G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ →
      ((List.range n).filter fun w =>
        decide (w < v) && bits.getD (u * n + w) false).length = (nbrs u).idxOf v := by
    intro u v hu hv hadj
    have hmem_v : v ∈ nbrs u := (hmem_nbrs hu).mpr ⟨hv, hadj⟩
    have hi : (nbrs u).idxOf v < (nbrs u).length := List.idxOf_lt_length_of_mem hmem_v
    have hget : (nbrs u)[(nbrs u).idxOf v]'hi = v := List.getElem_idxOf hi
    have hpw : (nbrs u).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hfilt : ((List.range n).filter fun w =>
        decide (w < v) && bits.getD (u * n + w) false) =
        (nbrs u).filter fun w => decide (w < v) := by
      dsimp only [nbrs]; rw [List.filter_filter]
    rw [hfilt]
    conv_lhs => rw [← hget]
    exact length_filter_lt_of_pairwise hpw hi
  rcases hmem with ⟨_, hS'_mem⟩
  rw [MinBisection, mem_minBisectionLanguage_iff] at hS'_mem
  dsimp only at hS'_mem
  obtain ⟨_, S'_fin, hS'card_fin, hS'cut_fin⟩ := hS'_mem
  change 2 * S'_fin.card = 4 * K * K * n at hS'card_fin
  let _ := Classical.decRel (torusReductionGraph G).2.Adj
  let _ := Classical.decRel G.2.Adj
  rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite, ← Finset.sum_product',
    ← Finset.card_filter] at hS'cut_fin
  let cutSet := (S'_fin ×ˢ S'_finᶜ).filter fun p => (torusReductionGraph G).2.Adj p.1 p.2
  have hS'cut_le : cutSet.card ≤ 2 * B := hS'cut_fin
  let S' : Finset ℕ := S'_fin.image Fin.val
  have hS'card_eq : S'.card = 2 * K * K * n := by
    have h1 : S'.card = S'_fin.card := Finset.card_image_of_injective _ Fin.val_injective
    have h2 : 4 * K * K * n = 2 * (2 * K * K * n) := by ring
    omega
  have hS'lt : ∀ w ∈ S', w < 4 * K * K * n := fun w hw => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw; exact a.isLt
  have hmem_S' : ∀ a : Fin (torusReductionGraph G).1, a.val ∈ S' ↔ a ∈ S'_fin := fun a => by
    simp only [S', Finset.mem_image]
    exact ⟨fun ⟨b, hb, hba⟩ => Fin.ext hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  -- Define gadget vertex sets and minority sets
  let Hu (u : ℕ) : Finset ℕ :=
    (Finset.range (4 * K * K)).image fun m => u * (4 * K * K) + m
  have hHu_mem : ∀ u < n, ∀ r < K, ∀ c < K, ∀ t < 4, torusVid K u r c t ∈ Hu u := by
    intro u _ r hr c hc t ht
    simp only [Hu, Finset.mem_image, Finset.mem_range, torusVid_eq]
    refine ⟨(r * K + c) * 4 + t, ?_, ?_⟩
    · have h1 : r * K + c < K * K := by
        have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hr); nlinarith
      nlinarith
    · ring
  have hHu_card : ∀ u, (Hu u).card = 4 * K * K := fun u => by
    rw [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
  -- Gadget internal cut and minority size
  let Su (u : ℕ) : Finset ℕ := S' ∩ Hu u
  let Au (u : ℕ) : Finset ℕ := if (Su u).card ≤ 2 * K * K then Su u else Hu u \ Su u
  have hAu_le : ∀ u, (Au u).card ≤ 2 * K * K := fun u => by
    dsimp only [Au]; split_ifs with h
    · exact h
    · have h4 : 4 * K * K = 2 * (2 * K * K) := by ring
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hHu_card, h4]
      dsimp only [Su] at h; omega
  -- Internal cut of gadget u: count unordered pairs crossing Au u inside Hu u
  -- Specifically, count crossing row edges + crossing col edges + crossing (c,d) edges
  let isInA (u w : ℕ) : Bool := decide (w ∈ Au u)
  let rowCut (u r : ℕ) : ℕ :=
    ((List.range K).filter fun c =>
      isInA u (torusVid K u r c 0) != isInA u (torusVid K u r c 2)).length +
    ((List.range K).filter fun c =>
      isInA u (torusVid K u r c 2) != isInA u (torusVid K u r ((c + 1) % K) 0)).length
  let colCut (u c : ℕ) : ℕ :=
    ((List.range K).filter fun r =>
      isInA u (torusVid K u r c 1) != isInA u (torusVid K u r c 3)).length +
    ((List.range K).filter fun r =>
      isInA u (torusVid K u r c 3) != isInA u (torusVid K u ((r + 1) % K) c 1)).length
  let cdCut (u : ℕ) : ℕ :=
    (((List.range K).flatMap fun r => (List.range K).map fun c => (r, c)).filter fun p =>
      isInA u (torusVid K u p.1 p.2 2) != isInA u (torusVid K u p.1 p.2 3)).length
  let intCut (u : ℕ) : ℕ :=
    ((List.range K).map (rowCut u)).sum + ((List.range K).map (colCut u)).sum + cdCut u
  -- Every edge counted in `intCut u` is a distinct crossing edge of `G'` inside `Hu u`!
  -- And every cross-edge crossing `S'` is disjoint from all `intCut u`!
  -- First, check that `isInA u` agrees with `decide (· ∈ S')` up to complement on `Hu u`
  have hisInA_xor : ∀ u < n, ∀ w1 ∈ Hu u, ∀ w2 ∈ Hu u,
      (isInA u w1 != isInA u w2) = (decide (w1 ∈ S') != decide (w2 ∈ S')) := by
    intro u _ w1 hw1 w2 hw2
    simp only [isInA, Au]
    split_ifs with h
    · simp [Su, hw1, hw2]
    · have h1 : (w1 ∈ Hu u \ Su u) ↔ w1 ∉ S' := by simp [Su, hw1]
      have h2 : (w2 ∈ Hu u \ Su u) ↔ w2 ∉ S' := by simp [Su, hw2]
      by_cases hs1 : w1 ∈ S' <;> by_cases hs2 : w2 ∈ S' <;> simp [h1, h2, hs1, hs2]
  -- Sum of `intCut u` + crossing cross-edges ≤ cut of `S'` in `torusReductionGraph G` ≤ 2 * B
  have hcross_pairs_bound :
      let crossCut :=
        (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).length
      ((List.range n).map intCut).sum + crossCut ≤ cutSet.card := by
    intro crossCut
    -- Build a duplicate-free list of oriented crossing pairs `(w1, w2)` with `w1 ∈ S', w2 ∉ S'`
    let orient (e : ℕ × ℕ) : ℕ × ℕ := if e.1 ∈ S' then e else (e.2, e.1)
    let intListOf := torusIntList K isInA
    let crossList := (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S'))
    let allPairs := (((List.range n).flatMap intListOf) ++ crossList).map orient
    have hlen_int : ∀ u, (intListOf u).length = intCut u := fun u => by
      simp only [intListOf, torusIntList, intCut, rowCut, colCut, cdCut, List.length_append,
        List.length_flatMap, List.length_map]
    have hlen_all : allPairs.length = ((List.range n).map intCut).sum + crossCut := by
      simp only [allPairs, List.length_map, List.length_append, List.length_flatMap,
        hlen_int]; rfl
    rw [← hlen_all]
    -- Show allPairs maps into `(S'_fin ×ˢ S'_finᶜ).filter Adj`
    have hsub_inter : ∀ p ∈ allPairs,
        p.1 < 4 * K * K * n ∧ p.2 < 4 * K * K * n ∧ torusAdjBool G p.1 p.2 = true ∧
          p.1 ∈ S' ∧ p.2 ∉ S' := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have he_edge : e.1 < 4 * K * K * n ∧ e.2 < 4 * K * K * n ∧
          torusAdjBool G e.1 e.2 = true ∧
            (decide (e.1 ∈ S') != decide (e.2 ∈ S')) = true := by
        rw [List.mem_append] at he
        rcases he with hi | hc
        · obtain ⟨u, hu, heu⟩ := List.mem_flatMap.mp hi
          rw [List.mem_range] at hu
          have hsub_int : ∀ a b, (a, b) ∈ intListOf u →
              a < 4 * K * K * n ∧ b < 4 * K * K * n ∧ torusAdjBool G a b = true ∧
                a ∈ Hu u ∧ b ∈ Hu u ∧ (isInA u a != isInA u b) = true := by
            intro a b hab
            simp only [intListOf, torusIntList, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range, Prod.mk.injEq] at hab
            rcases hab with ((⟨r, hr, (⟨c, ⟨hc, htr⟩, rfl, rfl⟩ | ⟨c, ⟨hc, htr⟩, rfl,
              rfl⟩)⟩) |
                ⟨c, hc, (⟨r, ⟨hr, htr⟩, rfl, rfl⟩ | ⟨r, ⟨hr, htr⟩, rfl, rfl⟩)⟩) |
                ⟨⟨r, c⟩, ⟨⟨r', hr, c', hc, heq⟩, htr⟩, rfl, rfl⟩
            · have ha := torusVid_coords u hK_pos hr hc (by omega : 0 < 4)
              have hb := torusVid_coords u hK_pos hr hc (by omega : 2 < 4)
              refine ⟨torusVid_lt hu hr hc (by omega), torusVid_lt hu hr hc (by omega), ?_,
                hHu_mem u hu r hr c hc 0 (by omega), hHu_mem u hu r hr c hc 2 (by omega), htr⟩
              simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left
              exact ⟨by rw [ha.2.2.2, hb.2.2.2],
                Or.inl (by
                  dsimp only [torusCellDirAdj]
                  rw [ha.1, ha.2.1, ha.2.2.1, hb.1, hb.2.1, hb.2.2.1]; simp)⟩
            · have hc' : (c + 1) % K < K := Nat.mod_lt _ hK_pos
              have ha := torusVid_coords u hK_pos hr hc (by omega : 2 < 4)
              have hb := torusVid_coords u hK_pos hr hc' (by omega : 0 < 4)
              refine ⟨torusVid_lt hu hr hc (by omega), torusVid_lt hu hr hc' (by omega), ?_,
                hHu_mem u hu r hr c hc 2 (by omega), hHu_mem u hu r hr _ hc' 0 (by omega), htr⟩
              simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left
              exact ⟨by rw [ha.2.2.2, hb.2.2.2],
                Or.inl (by
                  dsimp only [torusCellDirAdj]
                  rw [ha.1, ha.2.1, ha.2.2.1, hb.1, hb.2.1, hb.2.2.1]; simp; rfl)⟩
            · have ha := torusVid_coords u hK_pos hr hc (by omega : 1 < 4)
              have hb := torusVid_coords u hK_pos hr hc (by omega : 3 < 4)
              refine ⟨torusVid_lt hu hr hc (by omega), torusVid_lt hu hr hc (by omega), ?_,
                hHu_mem u hu r hr c hc 1 (by omega), hHu_mem u hu r hr c hc 3 (by omega), htr⟩
              simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left
              exact ⟨by rw [ha.2.2.2, hb.2.2.2],
                Or.inl (by
                  dsimp only [torusCellDirAdj]
                  rw [ha.1, ha.2.1, ha.2.2.1, hb.1, hb.2.1, hb.2.2.1]; simp)⟩
            · have hr' : (r + 1) % K < K := Nat.mod_lt _ hK_pos
              have ha := torusVid_coords u hK_pos hr hc (by omega : 3 < 4)
              have hb := torusVid_coords u hK_pos hr' hc (by omega : 1 < 4)
              refine ⟨torusVid_lt hu hr hc (by omega), torusVid_lt hu hr' hc (by omega), ?_,
                hHu_mem u hu r hr c hc 3 (by omega), hHu_mem u hu _ hr' c hc 1 (by omega), htr⟩
              simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left
              exact ⟨by rw [ha.2.2.2, hb.2.2.2],
                Or.inl (by
                  dsimp only [torusCellDirAdj]
                  rw [ha.1, ha.2.1, ha.2.2.1, hb.1, hb.2.1, hb.2.2.1]; simp; rfl)⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have ha := torusVid_coords u hK_pos hr hc (by omega : 2 < 4)
              have hb := torusVid_coords u hK_pos hr hc (by omega : 3 < 4)
              refine ⟨torusVid_lt hu hr hc (by omega), torusVid_lt hu hr hc (by omega), ?_,
                hHu_mem u hu r' hr c' hc 2 (by omega), hHu_mem u hu r' hr c' hc 3 (by omega), htr⟩
              simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left
              exact ⟨by rw [ha.2.2.2, hb.2.2.2],
                Or.inl (by
                  dsimp only [torusCellDirAdj]
                  rw [ha.1, ha.2.1, ha.2.2.1, hb.1, hb.2.1, hb.2.2.1]; simp)⟩
          obtain ⟨hlt1, hlt2, hadj, haH, hbH, htr⟩ := hsub_int e.1 e.2 heu
          refine ⟨hlt1, hlt2, hadj, ?_⟩
          rwa [← hisInA_xor u hu e.1 haH e.2 hbH]
        · rw [List.mem_filter] at hc
          obtain ⟨u, hu, heu⟩ := List.mem_flatMap.mp hc.1
          rw [List.mem_range] at hu
          obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp heu
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hv
          have hadj_uv : G.2.Adj ⟨u, hu⟩ ⟨v, hv.1⟩ := (hadj_bit hu hv.1).mp hv.2.2
          have hi := (hidx_lt hu hv.1 hadj_uv).trans (hnbrs_len u hu)
          have hj := (hidx_lt hv.1 hu hadj_uv.symm).trans (hnbrs_len v hv.1)
          have hru := hrank_eq_idxOf hu hv.1 hadj_uv
          have hrv := hrank_eq_idxOf hv.1 hu hadj_uv.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with heq | heq
          · have h1 : e.1 = torusVid K u ((nbrs u).idxOf v) ((nbrs u).idxOf v) 0 :=
              congrArg Prod.fst heq
            have h2 : e.2 = torusVid K v ((nbrs v).idxOf u) ((nbrs v).idxOf u) 0 :=
              congrArg Prod.snd heq
            rw [h1, h2]
            have ha := torusVid_coords u hK_pos hi hi (by omega : 0 < 4)
            have hb := torusVid_coords v hK_pos hj hj (by omega : 0 < 4)
            refine ⟨torusVid_lt hu hi hi (by omega), torusVid_lt hv.1 hj hj (by omega), ?_,
              by rw [← h1, ← h2]; exact hc.2⟩
            simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not]
            right
            refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [ha.2.2.2, hb.2.2.2]; omega
            · rw [ha.2.2.2]; exact hu
            · rw [hb.2.2.2]; exact hv.1
            · rw [ha.2.2.2, hb.2.2.2]; exact hv.2.2
            · rw [ha.2.2.1, ha.2.2.2, hb.2.2.2]; exact hru.symm
            · rw [ha.2.1, ha.2.2.2, hb.2.2.2]; exact hru.symm
            · rw [hb.2.2.1, ha.2.2.2, hb.2.2.2]; exact hrv.symm
            · rw [hb.2.1, ha.2.2.2, hb.2.2.2]; exact hrv.symm
            · left; exact ⟨ha.1, hb.1⟩
          · have h1 : e.1 = torusVid K u ((nbrs u).idxOf v) ((nbrs u).idxOf v) 1 :=
              congrArg Prod.fst heq
            have h2 : e.2 = torusVid K v ((nbrs v).idxOf u) ((nbrs v).idxOf u) 1 :=
              congrArg Prod.snd heq
            rw [h1, h2]
            have ha := torusVid_coords u hK_pos hi hi (by omega : 1 < 4)
            have hb := torusVid_coords v hK_pos hj hj (by omega : 1 < 4)
            refine ⟨torusVid_lt hu hi hi (by omega), torusVid_lt hv.1 hj hj (by omega), ?_,
              by rw [← h1, ← h2]; exact hc.2⟩
            simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not]
            right
            refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [ha.2.2.2, hb.2.2.2]; omega
            · rw [ha.2.2.2]; exact hu
            · rw [hb.2.2.2]; exact hv.1
            · rw [ha.2.2.2, hb.2.2.2]; exact hv.2.2
            · rw [ha.2.2.1, ha.2.2.2, hb.2.2.2]; exact hru.symm
            · rw [ha.2.1, ha.2.2.2, hb.2.2.2]; exact hru.symm
            · rw [hb.2.2.1, ha.2.2.2, hb.2.2.2]; exact hrv.symm
            · rw [hb.2.1, ha.2.2.2, hb.2.2.2]; exact hrv.symm
            · right; exact ⟨ha.1, hb.1⟩
      dsimp only [orient]
      split_ifs with h1
      · refine ⟨he_edge.1, he_edge.2.1, he_edge.2.2.1, h1, ?_⟩
        intro h2; have := he_edge.2.2.2; simp [h1, h2] at this
      · have hsymm : torusAdjBool G e.2 e.1 = true :=
          (show (torusReductionGraph G).2.Adj ⟨e.1, he_edge.1⟩ ⟨e.2, he_edge.2.1⟩ from
            he_edge.2.2.1).symm
        refine ⟨he_edge.2.1, he_edge.1, hsymm, ?_, h1⟩
        have := he_edge.2.2.2; simp only [h1, decide_false, Bool.false_bne,
          decide_eq_true_eq] at this; exact this
    -- Check `allPairs.Nodup` (no two distinct entries produce the same unordered pair)
    have hnd_all : allPairs.Nodup := by
      have hkey_inj : ∀ (p q : ℕ × ℕ), p ∈ ((List.range n).flatMap intListOf) ++ crossList →
          q ∈ ((List.range n).flatMap intListOf) ++ crossList →
          (p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) → p = q := by
        intro p q hp hq hor
        rcases hor with rfl | ⟨h1, h2⟩
        · rfl
        · exfalso
          have hdir : ∀ e ∈ ((List.range n).flatMap intListOf) ++ crossList,
              torusPairDir K n e := by
            intro e he
            rw [List.mem_append] at he
            rcases he with hi | hc
            · left
              obtain ⟨u, hu, heu⟩ := List.mem_flatMap.mp hi
              rw [List.mem_range] at hu
              simp only [intListOf, torusIntList, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_filter, List.mem_range] at heu
              rcases heu with ((⟨r, hr, (⟨c, ⟨hc, _⟩, rfl⟩ | ⟨c, ⟨hc, _⟩, rfl⟩)⟩) |
                  ⟨c, hc, (⟨r, ⟨hr, _⟩, rfl⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)⟩) |
                  ⟨⟨r, c⟩, ⟨⟨r', hr, c', hc, heq⟩, _⟩, rfl⟩
              · exact ⟨u, hu, r, hr, c, hc, Or.inl rfl⟩
              · exact ⟨u, hu, r, hr, c, hc, Or.inr (Or.inl rfl)⟩
              · exact ⟨u, hu, r, hr, c, hc, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨u, hu, r, hr, c, hc, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨u, hu, r', hr, c', hc, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
            · right
              obtain ⟨u, hu, heu⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
              rw [List.mem_range] at hu
              obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp heu
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq] at hv
              have hadj := (hadj_bit hu hv.1).mp hv.2.2
              have hi := (hidx_lt hu hv.1 hadj).trans (hnbrs_len u hu)
              have hj := (hidx_lt hv.1 hu hadj.symm).trans (hnbrs_len v hv.1)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
              exact ⟨u, hu, v, hv.1, hv.2.1, _, hi, _, hj, hev⟩
          exact torus_pair_no_reverse hK_ge hK_pos (hdir p hp) (hdir q hq) h1 h2
      have hnd_raw : (((List.range n).flatMap intListOf) ++ crossList).Nodup := by
        rw [List.nodup_append]
        refine ⟨torusIntList_nodup K hK_pos n isInA, ?_, ?_⟩
        · refine List.Nodup.filter _ ?_
          rw [List.nodup_flatMap]
          refine ⟨fun u hu => ?_, ?_⟩
          · rw [List.mem_range] at hu
            rw [List.nodup_flatMap]
            refine ⟨fun v hv => ?_, ?_⟩
            · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq] at hv
              have hadj := (hadj_bit hu hv.1).mp hv.2.2
              have hi := (hidx_lt hu hv.1 hadj).trans (hnbrs_len u hu)
              simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                List.nodup_nil, Prod.mk.injEq, and_true]
              intro h; have :=
                (torusVid_injective hK_pos hi hi (by omega) hi hi (by omega) h.1).2.2.2; omega
            · refine (List.nodup_range.filter _).pairwise_of_forall_ne fun v1 hv1 v2 hv2 hne => ?_
              intro p hp1 hp2
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq] at hv1 hv2
              have hadj1 := (hadj_bit hu hv1.1).mp hv1.2.2
              have hadj2 := (hadj_bit hu hv2.1).mp hv2.2.2
              have hj1 := (hidx_lt hv1.1 hu hadj1.symm).trans (hnbrs_len v1 hv1.1)
              have hj2 := (hidx_lt hv2.1 hu hadj2.symm).trans (hnbrs_len v2 hv2.1)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
              rcases hp1 with rfl | rfl <;> rcases hp2 with h2 | h2
              · exact hne (torusVid_injective hK_pos hj1 hj1 (by omega) hj2 hj2 (by omega)
                  (Prod.mk.inj h2).2).1
              · have := (torusVid_injective hK_pos hj1 hj1 (by omega) hj2 hj2 (by omega)
                  (Prod.mk.inj h2).2).2.2.2; omega
              · have := (torusVid_injective hK_pos hj1 hj1 (by omega) hj2 hj2 (by omega)
                  (Prod.mk.inj h2).2).2.2.2; omega
              · exact hne (torusVid_injective hK_pos hj1 hj1 (by omega) hj2 hj2 (by omega)
                  (Prod.mk.inj h2).2).1
          · refine List.nodup_range.pairwise_of_forall_ne fun u1 hu1 u2 hu2 hne => ?_
            intro p hp1 hp2
            rw [List.mem_range] at hu1 hu2
            simp only [List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
            obtain ⟨v1, ⟨hv1, huv1, hb1⟩, rfl | rfl⟩ := hp1 <;>
              obtain ⟨v2, ⟨hv2, huv2, hb2⟩, h2 | h2⟩ := hp2 <;>
              (have hi1 := (hidx_lt hu1 hv1 ((hadj_bit hu1 hv1).mp hb1)).trans (hnbrs_len u1 hu1);
               have hi2 := (hidx_lt hu2 hv2 ((hadj_bit hu2 hv2).mp hb2)).trans (hnbrs_len u2 hu2);
               exact hne (torusVid_injective hK_pos hi1 hi1 (by omega) hi2 hi2 (by omega)
                 (Prod.mk.inj h2).1).1)
        · intro p hp q hq heq; subst heq
          obtain ⟨u1, hu1, hp1⟩ := List.mem_flatMap.mp hp
          have hdiv := torusIntList_div_eq K hK_pos isInA u1 p hp1
          obtain ⟨u2, hu2, hq1⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
          rw [List.mem_range] at hu2
          obtain ⟨v2, hv2, hq2⟩ := List.mem_flatMap.mp hq1
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hv2
          have hadj2 := (hadj_bit hu2 hv2.1).mp hv2.2.2
          have hi2 := (hidx_lt hu2 hv2.1 hadj2).trans (hnbrs_len u2 hu2)
          have hj2 := (hidx_lt hv2.1 hu2 hadj2.symm).trans (hnbrs_len v2 hv2.1)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with rfl | rfl
          · have h1 := torusVid_div K u2 _ _ 0 hi2 hi2 (by omega)
            have h2 := torusVid_div K v2 _ _ 0 hj2 hj2 (by omega)
            dsimp only at hdiv; omega
          · have h1 := torusVid_div K u2 _ _ 1 hi2 hi2 (by omega)
            have h2 := torusVid_div K v2 _ _ 1 hj2 hj2 (by omega)
            dsimp only at hdiv; omega
      refine hnd_raw.map_on fun p hp q hq hor => hkey_inj p q hp hq ?_
      dsimp only [orient] at hor
      split_ifs at hor with h1 h2
      · exact Or.inl hor
      · exact Or.inr (Prod.mk.inj hor)
      · exact Or.inr ⟨(Prod.mk.inj hor).2, (Prod.mk.inj hor).1⟩
      · exact Or.inl (Prod.ext (Prod.mk.inj hor).2 (Prod.mk.inj hor).1)
    rw [← List.toFinset_card_of_nodup hnd_all]
    refine (Finset.card_le_card (t := cutSet.image (fun q => (q.1.val, q.2.val)))
      fun p hp => ?_).trans Finset.card_image_le
    rcases p with ⟨w1, w2⟩
    have hmem_p := List.mem_toFinset.mp hp
    obtain ⟨hw1, hw2, hadj, hw1S, hw2S⟩ := hsub_inter (w1, w2) hmem_p
    refine Finset.mem_image.mpr ⟨(⟨w1, hw1⟩, ⟨w2, hw2⟩), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hadj⟩
    · exact (hmem_S' ⟨w1, hw1⟩).mp hw1S
    · rw [Finset.mem_compl]; intro h2; exact hw2S ((hmem_S' ⟨w2, hw2⟩).mpr h2)
  -- Now apply our clean row/col/cd analysis to EVERY gadget u < n!
  have hsum_int_lt : ((List.range n).map intCut).sum < K / 2 := by
    have h1 := hcross_pairs_bound
    have h2 := hS'cut_le
    dsimp only at h1 h2
    have h4nn : 4 * n * n = 4 * (n * n) := by ring
    have : ((List.range n).map intCut).sum ≤ 2 * B := by omega
    omega
  have hAu_analysis : ∀ u < n, (Au u).card ≤ K * intCut u ∧
      (((Finset.range (nbrs u).length).filter fun i => isInA u (torusVid K u i i 0) =
        true).card +
       ((Finset.range (nbrs u).length).filter fun i => isInA u (torusVid K u i i 1) =
         true).card ≤ intCut u) := fun u hu => by
    have hint_lt : intCut u < K / 2 := by
      have hle : intCut u ≤ ((List.range n).map intCut).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
      omega
    have hAu_sub : ∀ w ∈ Au u, w ∈ Hu u := fun w hw => by
      dsimp only [Au] at hw; split_ifs at hw
      · exact (Finset.mem_inter.mp hw).2
      · exact (Finset.mem_sdiff.mp hw).1
    have hcd_eq : cdCut u =
        ((List.range K).flatMap fun r => (List.range K).filter fun c =>
          isInA u (torusVid K u r c 2) != isInA u (torusVid K u r c 3)).length := by
      simp only [cdCut, List.filter_flatMap, List.filter_map, List.length_flatMap,
        List.length_map, Function.comp_def]
    have hres := torus_gadget_minority_bounds hK_ge (hnbrs_len u hu) (Au u) hAu_sub (hAu_le u)
      (by dsimp only; dsimp only [intCut] at hint_lt; rwa [← hcd_eq])
    dsimp only at hres
    dsimp only [intCut]
    rw [← hcd_eq] at hres
    exact hres
  -- Define majority side `T_idx` in `{0, ..., n-1}`
  let Tidx : Finset ℕ := (Finset.range n).filter fun u => 2 * K * K < (Su u).card
  -- Prove `2 * Tidx.card = n` using `∑_u |Au u| < K² / 2 < 4 K²`!
  have hT_card : 2 * Tidx.card = n := by
    have hS'_part : S'.card = ∑ u ∈ Finset.range n, (Su u).card := by
      have hU : S' = (Finset.range n).biUnion Su := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_range, Su, Finset.mem_inter, Hu,
          Finset.mem_image, Finset.mem_range]
        constructor
        · intro hw
          have hlt := hS'lt w hw
          refine ⟨w / (4 * K * K), ?_, hw, w % (4 * K * K), Nat.mod_lt _ (by nlinarith), ?_⟩
          · have : w < (4 * K * K) * n := by linarith
            exact Nat.div_lt_of_lt_mul this
          · have := Nat.div_add_mod w (4 * K * K); linarith
        · rintro ⟨_, _, hw, _⟩; exact hw
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range n)) Su := by
        intro u1 _ u2 _ hne
        change Disjoint (Su u1) (Su u2)
        rw [Finset.disjoint_left]; intro w hw1 hw2
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw1).2
        obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw2).2
        rw [Finset.mem_range] at hm1 hm2
        have hpos : 0 < 4 * K * K := by nlinarith
        have hq := congrArg (· / (4 * K * K)) heq
        rw [Nat.mul_comm u1 _, Nat.mul_comm u2 _, Nat.mul_add_div hpos,
          Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2] at hq
        exact hne (by omega)
      conv_lhs => rw [hU]
      rw [Finset.card_biUnion hdisj]
    have hsum_A : ∑ u ∈ Finset.range n, (Au u).card < K * K := by
      calc
        ∑ u ∈ Finset.range n, (Au u).card
            ≤ ∑ u ∈ Finset.range n, K * intCut u :=
          Finset.sum_le_sum fun u hu => (hAu_analysis u (Finset.mem_range.mp hu)).1
        _ = K * ∑ u ∈ Finset.range n, intCut u := by rw [Finset.mul_sum]
        _ = K * ((List.range n).map intCut).sum := by rw [sum_range_eq_list_sum]
        _ < K * K := by
          have : ((List.range n).map intCut).sum < K := by omega
          exact Nat.mul_lt_mul_of_pos_left this hK_pos
    -- Express `S'.card` via `Tidx`:
    have hsplit_S : ∑ u ∈ Finset.range n, (Su u).card + ∑ u ∈ Tidx, (Au u).card =
        4 * K * K * Tidx.card +
          ∑ u ∈ (Finset.range n).filter (fun u => ¬ 2 * K * K < (Su u).card),
            (Au u).card := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun u => 2 * K * K < (Su u).card)]
      have hT_eq : (Finset.range n).filter (fun u => 2 * K * K < (Su u).card) = Tidx := rfl
      rw [hT_eq]
      have h1 : ∀ u ∈ Tidx, (Su u).card + (Au u).card = 4 * K * K := by
        intro u hu
        have hgt : ¬ (Su u).card ≤ 2 * K * K := by
          have := (Finset.mem_filter.mp hu).2; omega
        simp only [Au, hgt, ↓reduceIte]
        have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ :=
          S') (s₂ := Hu u))
        rw [hHu_card, add_comm] at this
        exact this
      have h2 : ∀ u ∈ (Finset.range n).filter (fun u => ¬ 2 * K * K < (Su u).card),
          (Su u).card = (Au u).card := by
        intro u hu
        have hle : (Su u).card ≤ 2 * K * K := by
          have := (Finset.mem_filter.mp hu).2; omega
        simp [Au, hle]
      have hsum1 : ∑ u ∈ Tidx, (Su u).card + ∑ u ∈ Tidx, (Au u).card =
        4 * K * K * Tidx.card := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hsum2 := Finset.sum_congr rfl h2
      omega
    have hA_T_le : ∑ u ∈ Tidx, (Au u).card ≤ ∑ u ∈ Finset.range n, (Au u).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hA_Tc_le : ∑ u ∈ (Finset.range n).filter (fun u => ¬ 2 * K * K < (Su u).card),
      (Au u).card ≤
        ∑ u ∈ Finset.range n, (Au u).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [← hS'_part, hS'card_eq] at hsplit_S
    -- `|4 K² * |Tidx| - 2 K² * n| < K²`, so `2 * |Tidx| = n`!
    have hdiff1 : 4 * K * K * Tidx.card < 2 * K * K * n + K * K := by omega
    have hdiff2 : 2 * K * K * n < 4 * K * K * Tidx.card + K * K := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : 2 * Tidx.card + 1 ≤ n := hlt
      have hm1 := Nat.mul_le_mul_left (2 * K * K) hle1
      have heq1 : 2 * K * K * (2 * Tidx.card + 1) = 4 * K * K * Tidx.card + 2 * K * K := by ring
      have h2KK : 2 * K * K = 2 * (K * K) := by ring
      have hKK : 0 < K * K := Nat.mul_pos hK_pos hK_pos
      omega
    · have hle2 : n + 1 ≤ 2 * Tidx.card := hgt
      have hm2 := Nat.mul_le_mul_left (2 * K * K) hle2
      have heq2 : 2 * K * K * (n + 1) = 2 * K * K * n + 2 * K * K := by ring
      have heq3 : 2 * K * K * (2 * Tidx.card) = 4 * K * K * Tidx.card := by ring
      have h2KK : 2 * K * K = 2 * (K * K) := by ring
      have hKK : 0 < K * K := Nat.mul_pos hK_pos hK_pos
      omega
  -- Finally, prove `2 * |cut_G(T)| ≤ |crossCut| + ∑_u |A_u ∩ P_u| ≤ 2 * B`!
  let T : Finset (Fin n) := Finset.univ.filter fun u => u.val ∈ Tidx
  have hT_card_eq : T.card = Tidx.card := by
    refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u1 _ u2 _ h => Fin.ext h)
      (fun w hw => ⟨⟨w, Finset.mem_range.mp (Finset.mem_filter.mp hw).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
  -- Count crossing edges of G for T:
  let Gcross := ((List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && bits.getD (u * n + v) false).map fun v => (u,
        v)).filter fun e =>
    decide (e.1 ∈ Tidx) != decide (e.2 ∈ Tidx)
  have hGcross_eq : G.2.unitCutCapacity T = Gcross.length := by
    rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite, ← Finset.sum_product',
      ← Finset.card_filter]
    let mapE (e : ℕ × ℕ) : ℕ × ℕ :=
      if e.1 ∈ Tidx then e else (e.2, e.1)
    have hnd_Gc : (Gcross.map mapE).Nodup := by
      have hnd0 : Gcross.Nodup := by
        refine List.Nodup.filter _ ?_
        rw [List.nodup_flatMap]
        refine ⟨fun u _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
          List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
      refine hnd0.map_on fun e1 he1 e2 he2 h => ?_
      have hlt1 : e1.1 < e1.2 := by
        simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at he1
        obtain ⟨⟨u, _, v, ⟨_, huv, _⟩, rfl⟩, _⟩ := he1; exact huv
      have hlt2 : e2.1 < e2.2 := by
        simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at he2
        obtain ⟨⟨u, _, v, ⟨_, huv, _⟩, rfl⟩, _⟩ := he2; exact huv
      dsimp only [mapE] at h
      split_ifs at h with h1 h2
      · exact h
      · have := Prod.mk.inj h; omega
      · have := Prod.mk.inj h; omega
      · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    rw [← List.length_map mapE, ← List.toFinset_card_of_nodup hnd_Gc]
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val))
      (fun p hp => ?_)
      (fun p1 _ p2 _ h => Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
      (fun q hq => ?_)
    · obtain ⟨hp_prod, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨haT, hbTc⟩ := Finset.mem_product.mp hp_prod
      have haT' : p.1.val ∈ Tidx := (Finset.mem_filter.mp haT).2
      have hbT' : p.2.val ∉ Tidx := fun h =>
        Finset.mem_compl.mp hbTc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : p.1.val ≠ p.2.val := fun h => hbT' (h ▸ haT')
      rw [List.mem_toFinset, List.mem_map]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(p.1.val, p.2.val), ?_, by simp [mapE, haT']⟩
        simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨p.1.val, p.1.isLt, p.2.val, ⟨p.2.isLt, hlt,
          (hadj_bit p.1.isLt p.2.isLt).mpr hadj⟩, rfl⟩, by simp [haT', hbT']⟩
      · refine ⟨(p.2.val, p.1.val), ?_, by simp [mapE, hbT']⟩
        simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨p.2.val, p.2.isLt, p.1.val, ⟨p.1.isLt, hgt,
          (hadj_bit p.2.isLt p.1.isLt).mpr hadj.symm⟩, rfl⟩, by simp [haT', hbT']⟩
    · rw [List.mem_toFinset, List.mem_map] at hq
      obtain ⟨⟨u, v⟩, huv_mem, rfl⟩ := hq
      simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at huv_mem
      obtain ⟨⟨u', hu', v', ⟨hv', _, hbit⟩, heq⟩, htr⟩ := huv_mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hadj := (hadj_bit hu' hv').mp hbit
      dsimp only [mapE]
      split_ifs with huT
      · have hvT : v' ∉ Tidx := fun h => by simp [huT, h] at htr
        refine ⟨(⟨u', hu'⟩, ⟨v', hv'⟩), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hadj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩
        · rw [Finset.mem_compl]; intro h; exact hvT (Finset.mem_filter.mp h).2
      · have hvT : v' ∈ Tidx := by
          simp only [huT, decide_false, Bool.false_bne, decide_eq_true_eq] at htr; exact htr
        refine ⟨(⟨v', hv'⟩, ⟨u', hu'⟩), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hadj.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩
        · rw [Finset.mem_compl]; intro h; exact huT (Finset.mem_filter.mp h).2
  -- For every `e = (u, v) ∈ Gcross`, its 2 cross-edges are either in `crossCut` OR hit a
  -- port in `Au u` or `Au v`!
  have h2Gcross : 2 * Gcross.length ≤
      ((crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).length) +
      ((List.range n).map intCut).sum := by
    -- Map each `(e, t) ∈ Gcross × {0, 1}` either to `crossCut` (if crossing) or to `(u, i,
    -- t)` / `(v, j, t)` in `Au`!
    let portA : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range n).biUnion fun u =>
        (((Finset.range (nbrs u).length).filter fun i => isInA u (torusVid K u i i 0) =
          true).image (fun i => (u, i, 0))) ∪
        (((Finset.range (nbrs u).length).filter fun i => isInA u (torusVid K u i i 1) =
          true).image (fun i => (u, i, 1)))
    have hportA_card : portA.card ≤ ((List.range n).map intCut).sum := by
      rw [← sum_range_eq_list_sum]
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun u hu => ?_)
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)]
      exact (hAu_analysis u (Finset.mem_range.mp hu)).2
    let GcPair : Finset ((ℕ × ℕ) × ℕ) := Gcross.toFinset ×ˢ ({0, 1} : Finset ℕ)
    have hGc_nd : Gcross.Nodup := by
      refine List.Nodup.filter _ ?_
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
        List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
    have hGcPair_card : GcPair.card = 2 * Gcross.length := by
      rw [Finset.card_product, List.toFinset_card_of_nodup hGc_nd,
        Finset.card_pair (by decide), mul_comm]
    -- Split GcPair into those whose cross-edge IS in S'-cut vs those NOT in S'-cut!
    let ceOf (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
      (torusVid K p.1.1 ((nbrs p.1.1).idxOf p.1.2) ((nbrs p.1.1).idxOf p.1.2) p.2,
       torusVid K p.1.2 ((nbrs p.1.2).idxOf p.1.1) ((nbrs p.1.2).idxOf p.1.1) p.2)
    let good := GcPair.filter fun p => decide ((ceOf p).1 ∈ S') != decide ((ceOf p).2 ∈ S')
    let bad := GcPair.filter fun p => ¬ (decide ((ceOf p).1 ∈ S') != decide ((ceOf p).2 ∈ S')) =
      true
    have hsplit_Gc : good.card + bad.card = 2 * Gcross.length := by
      rw [← hGcPair_card]; exact Finset.card_filter_add_card_filter_not _
    have hGcPair_mem : ∀ p ∈ GcPair,
        ∃ (hu : p.1.1 < n) (hv : p.1.2 < n), p.1.1 < p.1.2 ∧
        G.2.Adj ⟨p.1.1, hu⟩ ⟨p.1.2, hv⟩ ∧
        (decide (p.1.1 ∈ Tidx) != decide (p.1.2 ∈ Tidx)) = true ∧
        (p.2 = 0 ∨ p.2 = 1) := by
      intro p hp
      obtain ⟨he, ht⟩ := Finset.mem_product.mp hp
      rw [List.mem_toFinset] at he
      simp only [Gcross, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨u, hu, v, ⟨hv, huv, hbit⟩, heq⟩, htr⟩ := he
      rcases p with ⟨⟨a, b⟩, t⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      exact ⟨hu, hv, huv, (hadj_bit hu hv).mp hbit, htr, ht⟩
    have hgood_le : good.card ≤
        (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).length := by
      have hce_inj : Set.InjOn ceOf ↑good := by
        intro p1 hp1 p2 hp2 hce
        obtain ⟨hu1, hv1, _, hadj1, _, ht1⟩ := hGcPair_mem p1 (Finset.mem_filter.mp hp1).1
        obtain ⟨hu2, hv2, _, hadj2, _, ht2⟩ := hGcPair_mem p2 (Finset.mem_filter.mp hp2).1
        have hi1 := (hidx_lt hu1 hv1 hadj1).trans (hnbrs_len _ hu1)
        have hj1 := (hidx_lt hv1 hu1 hadj1.symm).trans (hnbrs_len _ hv1)
        have hi2 := (hidx_lt hu2 hv2 hadj2).trans (hnbrs_len _ hu2)
        have hj2 := (hidx_lt hv2 hu2 hadj2.symm).trans (hnbrs_len _ hv2)
        have h1 := torusVid_injective hK_pos hi1 hi1 (by omega) hi2 hi2 (by omega)
          (Prod.mk.inj hce).1
        have h2 := torusVid_injective hK_pos hj1 hj1 (by omega) hj2 hj2 (by omega)
          (Prod.mk.inj hce).2
        rcases p1 with ⟨⟨u1, v1⟩, t1⟩; rcases p2 with ⟨⟨u2, v2⟩, t2⟩
        dsimp only at h1 h2; rw [h1.1, h2.1, h1.2.2.2]
      have hce_sub : good.image ceOf ⊆
          (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).toFinset := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hpG, hpcross⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv, huv, hadj, _, ht⟩ := hGcPair_mem p hpG
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨?_, hpcross⟩
        refine List.mem_flatMap.mpr ⟨p.1.1, List.mem_range.mpr hu,
          List.mem_flatMap.mpr ⟨p.1.2, ?_, ?_⟩⟩
        · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hv, huv, (hadj_bit hu hv).mpr hadj⟩
        · rcases ht with h0 | h1
          · simp [ceOf, h0]
          · simp [ceOf, h1]
      calc
        good.card = (good.image ceOf).card := (Finset.card_image_of_injOn hce_inj).symm
        _ ≤ (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).toFinset.card :=
          Finset.card_le_card hce_sub
        _ ≤ (crossEdges.filter fun e => decide (e.1 ∈ S') != decide (e.2 ∈ S')).length :=
          List.toFinset_card_le _
    have hbad_le : bad.card ≤ ((List.range n).map intCut).sum := by
      let f (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
        if isInA p.1.1 (ceOf p).1 then (p.1.1, (nbrs p.1.1).idxOf p.1.2, p.2)
        else (p.1.2, (nbrs p.1.2).idxOf p.1.1, p.2)
      have hf_sub : bad.image f ⊆ portA := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hpG, hpbad⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv, huv, hadj, htr, ht⟩ := hGcPair_mem p hpG
        have hi_lt : (nbrs p.1.1).idxOf p.1.2 < (nbrs p.1.1).length :=
          hidx_lt hu hv hadj
        have hj_lt : (nbrs p.1.2).idxOf p.1.1 < (nbrs p.1.2).length :=
          hidx_lt hv hu hadj.symm
        have hiK : (nbrs p.1.1).idxOf p.1.2 < K := hi_lt.trans (hnbrs_len _ hu)
        have hjK : (nbrs p.1.2).idxOf p.1.1 < K := hj_lt.trans (hnbrs_len _ hv)
        have hmem1 : (ceOf p).1 ∈ Hu p.1.1 := hHu_mem _ hu _ hiK _ hiK p.2 (by omega)
        have hmem2 : (ceOf p).2 ∈ Hu p.1.2 := hHu_mem _ hv _ hjK _ hjK p.2 (by omega)
        have hsame : (ceOf p).1 ∈ S' ↔ (ceOf p).2 ∈ S' := by
          by_cases h1 : (ceOf p).1 ∈ S' <;> by_cases h2 : (ceOf p).2 ∈ S' <;>
            simp [h1, h2] at hpbad ⊢
        have hor : isInA p.1.1 (ceOf p).1 = true ∨ isInA p.1.2 (ceOf p).2 = true := by
          have hiff1 : isInA p.1.1 (ceOf p).1 = true ↔
              (if p.1.1 ∈ Tidx then (ceOf p).1 ∉ S' else (ceOf p).1 ∈ S') := by
            simp only [isInA, Au, decide_eq_true_eq, Tidx, Finset.mem_filter,
              Finset.mem_range, hu, true_and]
            by_cases hgt : 2 * K * K < (Su p.1.1).card
            · have hle : ¬ (Su p.1.1).card ≤ 2 * K * K := by omega
              simp [hle, hgt, Su, hmem1]
            · have hle : (Su p.1.1).card ≤ 2 * K * K := by omega
              simp [hle, hgt, Su, hmem1]
          have hiff2 : isInA p.1.2 (ceOf p).2 = true ↔
              (if p.1.2 ∈ Tidx then (ceOf p).2 ∉ S' else (ceOf p).2 ∈ S') := by
            simp only [isInA, Au, decide_eq_true_eq, Tidx, Finset.mem_filter,
              Finset.mem_range, hv, true_and]
            by_cases hgt : 2 * K * K < (Su p.1.2).card
            · have hle : ¬ (Su p.1.2).card ≤ 2 * K * K := by omega
              simp [hle, hgt, Su, hmem2]
            · have hle : (Su p.1.2).card ≤ 2 * K * K := by omega
              simp [hle, hgt, Su, hmem2]
          by_cases h1 : p.1.1 ∈ Tidx <;> by_cases h2 : p.1.2 ∈ Tidx <;> simp [h1, h2] at htr
          · by_cases hs : (ceOf p).1 ∈ S'
            · right; exact hiff2.mpr (by simp [h2, hsame.mp hs])
            · left; exact hiff1.mpr (by simp [h1, hs])
          · by_cases hs : (ceOf p).1 ∈ S'
            · left; exact hiff1.mpr (by simp [h1, hs])
            · right; exact hiff2.mpr (by
                simp only [h2, ↓reduceIte]; exact fun hc => hs (hsame.mpr hc))
        dsimp only [f]
        split_ifs with hA1
        · simp only [portA, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
          Finset.mem_image,
            Finset.mem_filter]
          refine ⟨p.1.1, hu, ?_⟩
          rcases ht with h0 | h1
          · left; exact ⟨_, ⟨hi_lt, by simpa [ceOf, h0] using hA1⟩, by simp [h0]⟩
          · right; exact ⟨_, ⟨hi_lt, by simpa [ceOf, h1] using hA1⟩, by simp [h1]⟩
        · have hA2 : isInA p.1.2 (ceOf p).2 = true := hor.resolve_left hA1
          simp only [portA, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union,
            Finset.mem_image,
            Finset.mem_filter]
          refine ⟨p.1.2, hv, ?_⟩
          rcases ht with h0 | h1
          · left; exact ⟨_, ⟨hj_lt, by simpa [ceOf, h0] using hA2⟩, by simp [h0]⟩
          · right; exact ⟨_, ⟨hj_lt, by simpa [ceOf, h1] using hA2⟩, by simp [h1]⟩
      have hf_inj : Set.InjOn f ↑bad := by
        intro p1 hp1 p2 hp2 hfeq
        obtain ⟨hu1, hv1, huv1, hadj1, _, _⟩ := hGcPair_mem p1 (Finset.mem_filter.mp hp1).1
        obtain ⟨hu2, hv2, huv2, hadj2, _, _⟩ := hGcPair_mem p2 (Finset.mem_filter.mp hp2).1
        have hm1 : p1.1.2 ∈ nbrs p1.1.1 := (hmem_nbrs hu1).mpr ⟨hv1, hadj1⟩
        have hm1' : p1.1.1 ∈ nbrs p1.1.2 := (hmem_nbrs hv1).mpr ⟨hu1, hadj1.symm⟩
        have hm2 : p2.1.2 ∈ nbrs p2.1.1 := (hmem_nbrs hu2).mpr ⟨hv2, hadj2⟩
        have hm2' : p2.1.1 ∈ nbrs p2.1.2 := (hmem_nbrs hv2).mpr ⟨hu2, hadj2.symm⟩
        rcases p1 with ⟨⟨u1, v1⟩, t1⟩; rcases p2 with ⟨⟨u2, v2⟩, t2⟩
        dsimp only [f] at hfeq
        dsimp only at huv1 huv2 hm1 hm1' hm2 hm2'
        split_ifs at hfeq with h1 h2
        · simp only [Prod.mk.injEq] at hfeq
          obtain ⟨rfl, hi, rfl⟩ := hfeq
          exact Prod.ext (Prod.ext rfl (hidx_inj _ _ _ hm1 hm2 hi)) rfl
        · simp only [Prod.mk.injEq] at hfeq
          obtain ⟨huv, hi, _⟩ := hfeq; subst huv
          have := hidx_inj _ _ _ hm1 hm2' hi; omega
        · simp only [Prod.mk.injEq] at hfeq
          obtain ⟨huv, hi, _⟩ := hfeq; subst huv
          have := hidx_inj _ _ _ hm1' hm2 hi; omega
        · simp only [Prod.mk.injEq] at hfeq
          obtain ⟨rfl, hi, rfl⟩ := hfeq
          exact Prod.ext (Prod.ext (hidx_inj _ _ _ hm1' hm2' hi) rfl) rfl
      calc
        bad.card = (bad.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ portA.card := Finset.card_le_card hf_sub
        _ ≤ ((List.range n).map intCut).sum := hportA_card
    omega
  -- Conclude `(G, B) ∈ MinBisection`
  rw [MinBisection, mem_minBisectionLanguage_iff]
  dsimp only
  refine ⟨⟨Tidx.card, by change n = _; rw [← hT_card]; ring⟩, T, by rw [hT_card_eq, hT_card], ?_⟩
  rw [hGcross_eq]
  have h1 := hcross_pairs_bound
  have h2 := hS'cut_le
  dsimp only at h1 h2
  omega

/-- Correctness of `toThreeMinBisection` (both directions + 3-regularity). -/
theorem toThreeMinBisection_mem_iff (x : MinBisectionInstance) :
    toThreeMinBisection x ∈ ThreeMinBisection ↔ x ∈ MinBisection := by
  classical
  rcases x with ⟨G, B⟩
  unfold toThreeMinBisection
  dsimp only
  set n := G.1
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => threeYesInstance_mem⟩
    rw [MinBisection, mem_minBisectionLanguage_iff]
    dsimp only
    refine ⟨⟨0, by omega⟩, ∅, by simp [n] at hn0 ⊢; omega, ?_⟩
    rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite]
    simp
  · by_cases hodd : n % 2 ≠ 0
    · simp only [hn0, ↓reduceIte, ite_eq_left hodd]
      refine ⟨fun h => absurd h threeNoInstance_notMem, fun h => ?_⟩
      rw [MinBisection, mem_minBisectionLanguage_iff] at h
      dsimp only at h
      obtain ⟨⟨m, hm⟩, _⟩ := h
      omega
    · by_cases hbig : n * n ≤ B
      · simp only [hn0, ↓reduceIte, ite_eq_right hodd, ite_eq_left hbig]
        refine ⟨fun _ => ?_, fun _ => threeYesInstance_mem⟩
        rw [MinBisection, mem_minBisectionLanguage_iff]
        dsimp only
        let S : Finset (Fin n) := Finset.univ.filter fun i => i.val < n / 2
        have hScard : S.card = n / 2 := by
          rw [← Finset.card_range (n / 2)]
          refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        refine ⟨⟨n / 2, by omega⟩, S, by rw [hScard]; omega, ?_⟩
        rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite, ← Finset.sum_product',
          ← Finset.card_filter]
        refine (Finset.card_le_card (t := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)))
          fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩).trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact hbig
      · simp only [hn0, ↓reduceIte, ite_eq_right hodd, ite_eq_right hbig]
        exact ⟨torusReductionGraph_backward (G, B) hbig, torusReductionGraph_forward (G, B)⟩

theorem polyTimeReducible_MinBisection_ThreeMinBisection :
    PolyTimeManyOneReducible encodeMinBisection encodeMinBisection
      MinBisection ThreeMinBisection :=
  polyTimeManyOneReducible_iff.mpr
    ⟨toThreeMinBisection, computableInPolyTime_toThreeMinBisection,
      fun x => (toThreeMinBisection_mem_iff x).symm⟩

end MinBisection

/-- Cubic Minimum Bisection (`ThreeMinBisection`) is `NP`-complete. -/
theorem ThreeMinBisection_npComplete : IsNPComplete encodeMinBisection ThreeMinBisection :=
  MinBisection_npComplete.of_manyOneReducible MinBisection.threeMinBisection_mem_NP
    MinBisection.polyTimeReducible_MinBisection_ThreeMinBisection

end PaperLib.Complexity
