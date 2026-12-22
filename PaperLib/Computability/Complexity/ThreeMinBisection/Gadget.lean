module

public import PaperLib.Computability.Complexity.ThreeMinBisection.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.Tauto

/-!
# Regularity and Forward Soundness of Cubic Torus Gadget

Proves that `torusReductionGraph x.1` is a 3-regular finite simple graph and that every bisection
of `x` lifts to a bisection of `(torusReductionGraph x.1, 2 * x.2)`.

## Main results

* `PaperLib.Complexity.MinBisection.torusReductionGraph_wf_and_3reg`: 3-regularity of
  `torusReductionGraph x.1`.
* `PaperLib.Complexity.MinBisection.torusReductionGraph_forward`: forward bisection preservation.

## References

* T. N. Bui, S. Chaudhuri, F. T. Leighton, and M. Sipser, *Graph bisection algorithms with good
  average case behavior*, Combinatorica **7** (1987), 171–191.
* P. Berman and M. Karpinski, *Approximation hardness of bounded degree MIN-CSP and
  MIN-BISECTION*, Proc. 29th ICALP, LNCS **2380** (2002), 623–632.
-/

public section

namespace PaperLib.Complexity.MinBisection

open PaperLib.Computability

/-! ### Auxiliary arithmetic, encoding, and neighbor-rank helpers -/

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

private lemma torusVid_coords {K u r c t : ℕ} (hK : 0 < K) (hr : r < K) (hc : c < K)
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

private lemma torusVid_reconstruct {K x : ℕ} :
    torusVid K (x / 4 / K / K) ((x / 4 / K) % K) ((x / 4) % K) (x % 4) = x := by
  rw [torusVid_eq]
  have h1 : x / 4 / K / K * K + (x / 4 / K) % K = x / 4 / K := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (x / 4 / K) K
  have h2 : (x / 4 / K) * K + (x / 4) % K = x / 4 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (x / 4) K
  rw [h1, h2]; omega

private lemma div_lt_of_torusBound {K n x : ℕ} (hK : 0 < K) (hx : x < 4 * K * K * n) :
    x / 4 / K / K < n := by
  have h1 : x / 4 < K * K * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  have h2 : x / 4 / K < K * n := (Nat.div_lt_iff_lt_mul hK).mpr (by nlinarith)
  exact (Nat.div_lt_iff_lt_mul hK).mpr (by nlinarith)

private lemma mod_succ_iff {K a b : ℕ} (hK : 2 ≤ K) (ha : a < K) (hb : b < K) :
    a = (b + 1) % K ↔ b = (a + K - 1) % K := by
  by_cases ha0 : a = 0
  · subst ha0
    have hK1 : (0 + K - 1) % K = K - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hK1]
    constructor
    · intro h
      by_cases hb1 : b + 1 < K
      · rw [Nat.mod_eq_of_lt hb1] at h; omega
      · omega
    · intro h; subst h; rw [show K - 1 + 1 = K by omega, Nat.mod_self]
  · have hK1 : (a + K - 1) % K = a - 1 := by
      rw [show a + K - 1 = K + (a - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hK1]
    constructor
    · intro h
      by_cases hb1 : b + 1 < K
      · rw [Nat.mod_eq_of_lt hb1] at h; omega
      · have : b + 1 = K := by omega
        rw [this, Nat.mod_self] at h; omega
    · intro h; subst h; rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]

private lemma mod_ne_self_succ {K a : ℕ} (hK : 2 ≤ K) (ha : a < K) : (a + 1) % K ≠ a := by
  by_cases ha1 : a + 1 < K
  · rw [Nat.mod_eq_of_lt ha1]; omega
  · rw [show a + 1 = K by omega, Nat.mod_self]; omega

private lemma mod_ne_self_pred {K a : ℕ} (hK : 2 ≤ K) (ha : a < K) : (a + K - 1) % K ≠ a := by
  intro h
  have := (mod_succ_iff hK ha ha).mpr h.symm
  exact mod_ne_self_succ hK ha this.symm

private lemma torusCellSymm_t0_iff {K degU r c ry cy ty : ℕ} (hK : 2 ≤ K) (hc : c < K)
    (hcy : cy < K) :
    (torusCellDirAdj K degU r c 0 ry cy ty = true ∨
      torusCellDirAdj K degU ry cy ty r c 0 = true) ↔
    (ry = r ∧ cy = c ∧ ty = 2) ∨
    (ry = r ∧ cy = (c + K - 1) % K ∧ ty = 2) ∨
    (¬(r = c ∧ r < degU) ∧ ry = r ∧ cy = c ∧ ty = 1) := by
  simp only [torusCellDirAdj, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  have hmod := mod_succ_iff hK hc hcy
  constructor
  · rintro (h | h)
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl ⟨h.1.2.symm, h.2.symm, h.1.1.2⟩
      · omega
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨by tauto, h.1.1.2.symm, h.1.2.symm, h.1.1.1.2⟩)
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · omega
      · exact Or.inr (Or.inl ⟨h.1.2, hmod.mp h.2, h.1.1.1⟩)
      · omega
      · omega
      · omega
      · omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, hce, rfl⟩ | ⟨hnp, rfl, rfl, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inr (by left; left; left; left; right; exact ⟨⟨⟨rfl, trivial⟩, rfl⟩, hmod.mpr hce⟩)
    · exact Or.inl (by right; exact ⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, by tauto⟩)

private lemma torusCellSymm_t1_iff {K degU r c ry cy ty : ℕ} (hK : 2 ≤ K) (hr : r < K)
    (hry : ry < K) :
    (torusCellDirAdj K degU r c 1 ry cy ty = true ∨
      torusCellDirAdj K degU ry cy ty r c 1 = true) ↔
    (ry = r ∧ cy = c ∧ ty = 3) ∨
    (ry = (r + K - 1) % K ∧ cy = c ∧ ty = 3) ∨
    (¬(r = c ∧ r < degU) ∧ ry = r ∧ cy = c ∧ ty = 0) := by
  simp only [torusCellDirAdj, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  have hmod := mod_succ_iff hK hr hry
  constructor
  · rintro (h | h) <;> rcases h with (((((h | h) | h) | h) | h) | h)
    · omega
    · omega
    · exact Or.inl ⟨h.1.2.symm, h.2.symm, h.1.1.2⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inl ⟨hmod.mp h.2, h.1.2, h.1.1.1⟩)
    · omega
    · exact Or.inr (Or.inr ⟨by rw [← h.1.1.2, ← h.1.2]; tauto, h.1.1.2, h.1.2, h.1.1.1.1⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hre, rfl, rfl⟩ | ⟨hnp, rfl, rfl, rfl⟩)
    · exact Or.inl (by left; left; left; right; exact ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inr (by left; left; right; exact ⟨⟨⟨rfl, trivial⟩, rfl⟩, hmod.mpr hre⟩)
    · exact Or.inr (by right; exact ⟨⟨⟨⟨rfl, trivial⟩, rfl⟩, rfl⟩, by tauto⟩)

private lemma torusCellSymm_t2_iff {K degU r c ry cy ty : ℕ} :
    (torusCellDirAdj K degU r c 2 ry cy ty = true ∨
      torusCellDirAdj K degU ry cy ty r c 2 = true) ↔
    (ry = r ∧ cy = c ∧ ty = 0) ∨
    (ry = r ∧ cy = (c + 1) % K ∧ ty = 0) ∨
    (ry = r ∧ cy = c ∧ ty = 3) := by
  simp only [torusCellDirAdj, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · omega
      · exact Or.inr (Or.inl ⟨h.1.2.symm, h.2, h.1.1.2⟩)
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨h.1.2.symm, h.2.symm, h.1.1.2⟩)
      · omega
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl ⟨h.1.2, h.2, h.1.1.1⟩
      · omega
      · omega
      · omega
      · omega
      · omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (by left; left; left; left; left; exact ⟨⟨⟨rfl, trivial⟩, rfl⟩, rfl⟩)
    · exact Or.inl (by left; left; left; left; right; exact ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inl (by left; right; exact ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩)

private lemma torusCellSymm_t3_iff {K degU r c ry cy ty : ℕ} :
    (torusCellDirAdj K degU r c 3 ry cy ty = true ∨
      torusCellDirAdj K degU ry cy ty r c 3 = true) ↔
    (ry = r ∧ cy = c ∧ ty = 1) ∨
    (ry = (r + 1) % K ∧ cy = c ∧ ty = 1) ∨
    (ry = r ∧ cy = c ∧ ty = 2) := by
  simp only [torusCellDirAdj, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨h.2, h.1.2.symm, h.1.1.2⟩)
      · omega
      · omega
    · rcases h with (((((h | h) | h) | h) | h) | h)
      · omega
      · omega
      · exact Or.inl ⟨h.1.2, h.2, h.1.1.1⟩
      · omega
      · exact Or.inr (Or.inr ⟨h.1.2, h.2, h.1.1.1⟩)
      · omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (by left; left; left; right; exact ⟨⟨⟨rfl, trivial⟩, rfl⟩, rfl⟩)
    · exact Or.inl (by left; left; right; exact ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inr (by left; right; exact ⟨⟨⟨rfl, trivial⟩, rfl⟩, rfl⟩)

/-! ### 3-regularity of `torusReductionGraph` -/

/-- Every vertex of `torusReductionGraph x.1` has degree `3`. -/
theorem torusReductionGraph_wf_and_3reg (x : MinBisectionInstance) :
    ∀ v : Fin (torusReductionGraph x.1).1,
      let _ := Classical.decRel (torusReductionGraph x.1).2.Adj
      (torusReductionGraph x.1).2.degree v = 3 := by
  rcases x with ⟨G, B⟩
  intro v
  dsimp only at v ⊢
  let _ := Classical.decRel (torusReductionGraph G).2.Adj
  let _ := Classical.decRel G.2.Adj
  set n := G.1
  set K := 4 * n * n + 8
  set bits := _root_.SimpleGraph.encodeFinGraph G
  have hK_pos : 0 < K := by omega
  have hK_two : 2 ≤ K := by omega
  have hn_lt_K : n < K := by
    have hsq : n ≤ n * n := Nat.le_mul_self n
    have h4 : n * n ≤ 4 * n * n := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [K]; omega
  let nbrList : ℕ → List ℕ := fun u ↦
    (List.range n).filter fun w ↦ bits.getD (u * n + w) false
  let degOf : ℕ → ℕ := fun u ↦ (nbrList u).length
  let rankOf : ℕ → ℕ → ℕ := fun u w ↦
    ((List.range n).filter fun z ↦ decide (z < w) && bits.getD (u * n + z) false).length
  have hnbr_pw : ∀ u, (nbrList u).Pairwise (· < ·) := fun u ↦
    List.pairwise_lt_range.filter _
  have hrank_eq_filter : ∀ u w,
      rankOf u w = ((nbrList u).filter fun z ↦ decide (z < w)).length := fun u w ↦ by
    dsimp only [rankOf, nbrList]
    rw [List.filter_filter]
  have hdeg_lt_K : ∀ u, degOf u < K := fun u ↦ by
    have h1 : (nbrList u).length ≤ (List.range n).length := List.length_filter_le _ _
    rw [List.length_range] at h1; dsimp only [degOf]; omega
  have hmem_nbr : ∀ u w, w ∈ nbrList u ↔ w < n ∧ bits.getD (u * n + w) false = true :=
    fun u w ↦ by simp [nbrList]
  have hbit_adj : ∀ {u w : ℕ} (hu : u < n) (hw : w < n),
      bits.getD (u * n + w) false = true ↔ G.2.Adj ⟨u, hu⟩ ⟨w, hw⟩ := fun {u w} hu hw ↦ by
    dsimp only [bits]; rw [getD_encodeFinGraph G ⟨u, hu⟩ ⟨w, hw⟩]; simp
  have hbit_symm : ∀ {u w : ℕ} (hu : u < n) (hw : w < n),
      bits.getD (u * n + w) false = true → bits.getD (w * n + u) false = true :=
    fun {u w} hu hw h ↦ (hbit_adj hw hu).mpr ((hbit_adj hu hw).mp h).symm
  have hbit_ne : ∀ {u w : ℕ} (hu : u < n) (hw : w < n),
      bits.getD (u * n + w) false = true → u ≠ w := fun {u w} hu hw h heq ↦ by
    subst heq; exact G.2.loopless.irrefl ⟨u, hu⟩ ((hbit_adj hu hu).mp h)
  have hrank_lt_deg : ∀ {u w : ℕ}, w ∈ nbrList u → rankOf u w < degOf u := fun {u w} hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [hrank_eq_filter, length_filter_lt_of_pairwise (hnbr_pw u) hi]
    exact hi
  have hrank_getElem : ∀ {u r : ℕ} (hr : r < degOf u),
      rankOf u ((nbrList u)[r]'hr) = r := fun {u r} hr ↦ by
    rw [hrank_eq_filter, length_filter_lt_of_pairwise (hnbr_pw u) hr]
  have hrank_unique : ∀ {u r w : ℕ} (hr : r < degOf u),
      w ∈ nbrList u → rankOf u w = r → w = (nbrList u)[r]'hr := fun {u r w} hr hw hreq ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [hrank_eq_filter, length_filter_lt_of_pairwise (hnbr_pw u) hi] at hreq
    subst hreq; rfl
  let mkV : Fin n → Fin K → Fin K → Fin 4 → Fin (torusReductionGraph G).1 :=
    fun u r c t ↦ ⟨torusVid K u.val r.val c.val t.val, torusVid_lt u.isLt r.isLt c.isLt t.isLt⟩
  have hmkV_inj : ∀ {u1 u2 : Fin n} {r1 c1 r2 c2 : Fin K} {t1 t2 : Fin 4},
      mkV u1 r1 c1 t1 = mkV u2 r2 c2 t2 →
        u1.val = u2.val ∧ r1.val = r2.val ∧ c1.val = c2.val ∧ t1.val = t2.val :=
    fun {u1 u2 r1 c1 r2 c2 t1 t2} h ↦
      torusVid_injective hK_pos r1.isLt c1.isLt t1.isLt r2.isLt c2.isLt t2.isLt (congrArg Fin.val h)
  have hmkV_eq : ∀ {u1 u2 : Fin n} {r1 c1 r2 c2 : Fin K} {t1 t2 : Fin 4},
      mkV u1 r1 c1 t1 = mkV u2 r2 c2 t2 ↔
        u1.val = u2.val ∧ r1.val = r2.val ∧ c1.val = c2.val ∧ t1.val = t2.val :=
    ⟨hmkV_inj, fun ⟨h1, h2, h3, h4⟩ ↦ by
      cases Fin.ext h1; cases Fin.ext h2; cases Fin.ext h3; cases Fin.ext h4; rfl⟩
  set u := v.val / 4 / K / K
  set r := (v.val / 4 / K) % K
  set c := (v.val / 4) % K
  set t := v.val % 4
  have hu : u < n := div_lt_of_torusBound hK_pos v.isLt
  have hr : r < K := Nat.mod_lt _ hK_pos
  have hc : c < K := Nat.mod_lt _ hK_pos
  have hcard3 : ∀ (a b d : Fin (torusReductionGraph G).1),
      a ≠ b → a ≠ d → b ≠ d →
      (∀ y : Fin (torusReductionGraph G).1,
        (torusReductionGraph G).2.Adj v y ↔ y = a ∨ y = b ∨ y = d) →
      (torusReductionGraph G).2.degree v = 3 := by
    intro a b d hab had hbd hall
    change ((torusReductionGraph G).2.neighborFinset v).card = 3
    have hnf : (torusReductionGraph G).2.neighborFinset v = {a, b, d} := by
      ext y; simp [SimpleGraph.mem_neighborFinset, hall y]
    rw [hnf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbd]
    · simp [hab, had]
  have hadj_iff : ∀ y : Fin (torusReductionGraph G).1,
      (torusReductionGraph G).2.Adj v y ↔
        (u = y.val / 4 / K / K ∧
          (torusCellDirAdj K (degOf u) r c t ((y.val / 4 / K) % K) ((y.val / 4) % K) (y.val % 4) =
            true ∨
          torusCellDirAdj K (degOf u) ((y.val / 4 / K) % K) ((y.val / 4) % K) (y.val % 4) r c t =
            true)) ∨
        (u ≠ y.val / 4 / K / K ∧ bits.getD (u * n + y.val / 4 / K / K) false = true ∧
          r = rankOf u (y.val / 4 / K / K) ∧ c = rankOf u (y.val / 4 / K / K) ∧
          (y.val / 4 / K) % K = rankOf (y.val / 4 / K / K) u ∧
          (y.val / 4) % K = rankOf (y.val / 4 / K / K) u ∧
          ((t = 0 ∧ y.val % 4 = 0) ∨ (t = 1 ∧ y.val % 4 = 1))) := by
    intro y
    have huy : y.val / 4 / K / K < n := div_lt_of_torusBound hK_pos y.isLt
    change torusAdjBool G v.val y.val = true ↔ _
    simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    change (u = y.val / 4 / K / K ∧
        (torusCellDirAdj K (degOf u) r c t ((y.val / 4 / K) % K) ((y.val / 4) % K) (y.val % 4) =
          true ∨
        torusCellDirAdj K (degOf u) ((y.val / 4 / K) % K) ((y.val / 4) % K) (y.val % 4) r c t =
          true)) ∨
      ((((((((u ≠ y.val / 4 / K / K ∧ u < n) ∧ y.val / 4 / K / K < n) ∧
        bits.getD (u * n + y.val / 4 / K / K) false = true) ∧
        r = rankOf u (y.val / 4 / K / K)) ∧ c = rankOf u (y.val / 4 / K / K)) ∧
        (y.val / 4 / K) % K = rankOf (y.val / 4 / K / K) u) ∧
        (y.val / 4) % K = rankOf (y.val / 4 / K / K) u) ∧
        ((t = 0 ∧ y.val % 4 = 0) ∨ (t = 1 ∧ y.val % 4 = 1))) ↔ _
    tauto
  have hmk_iff : ∀ (y : Fin (torusReductionGraph G).1)
      (u' : Fin n) (r' c' : Fin K) (t' : Fin 4),
      y = mkV u' r' c' t' ↔
        y.val / 4 / K / K = u'.val ∧ (y.val / 4 / K) % K = r'.val ∧
        (y.val / 4) % K = c'.val ∧ y.val % 4 = t'.val := by
    intro y u' r' c' t'
    have hy_rec : y = mkV ⟨y.val / 4 / K / K, div_lt_of_torusBound hK_pos y.isLt⟩
        ⟨(y.val / 4 / K) % K, Nat.mod_lt _ hK_pos⟩ ⟨(y.val / 4) % K, Nat.mod_lt _ hK_pos⟩
        ⟨y.val % 4, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext torusVid_reconstruct.symm
    conv_lhs => rw [hy_rec]
    exact hmkV_eq
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht_cases with ht0 | ht1 | ht2 | ht3
  · -- Case `t = 0`
    by_cases hport : r = c ∧ r < degOf u
    · obtain ⟨hrc, hrdeg⟩ := hport
      set w := (nbrList u)[r]'hrdeg
      have hw_mem : w ∈ nbrList u := List.getElem_mem hrdeg
      obtain ⟨hw_lt, hbit_uw⟩ := (hmem_nbr u w).mp hw_mem
      have hbit_wu : bits.getD (w * n + u) false = true := hbit_symm hu hw_lt hbit_uw
      have huw_ne : u ≠ w := hbit_ne hu hw_lt hbit_uw
      have hrank_uw : rankOf u w = r := hrank_getElem hrdeg
      have hrank_wu_lt : rankOf w u < K :=
        (hrank_lt_deg ((hmem_nbr w u).mpr ⟨hu, hbit_wu⟩)).trans (hdeg_lt_K w)
      refine hcard3
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨2, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨(c + K - 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨2, by omega⟩)
        (mkV ⟨w, hw_lt⟩ ⟨rankOf w u, hrank_wu_lt⟩ ⟨rankOf w u, hrank_wu_lt⟩ ⟨0, by omega⟩)
        (fun h ↦ mod_ne_self_pred hK_two hc (hmkV_inj h).2.2.1.symm)
        (fun h ↦ huw_ne (hmkV_inj h).1)
        (fun h ↦ huw_ne (hmkV_inj h).1)
        (fun y ↦ ?_)
      rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht0]
      set uy := y.val / 4 / K / K; set ry := (y.val / 4 / K) % K
      set cy := (y.val / 4) % K; set ty := y.val % 4
      have huy : uy < n := div_lt_of_torusBound hK_pos y.isLt
      rw [torusCellSymm_t0_iff hK_two hc (Nat.mod_lt _ hK_pos)]
      constructor
      · rintro (⟨h1, h2 | h2 | ⟨hnp, _⟩⟩ | ⟨_, hbu, hru, _, hry_eq, hcy_eq, ⟨_, hty0⟩ | ⟨h01, _⟩⟩)
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
        · exact absurd ⟨hrc, hrdeg⟩ hnp
        · have huy_eq : uy = w := hrank_unique hrdeg ((hmem_nbr u uy).mpr ⟨huy, hbu⟩) hru.symm
          rw [huy_eq] at hry_eq hcy_eq
          exact Or.inr (Or.inr ⟨huy_eq, hry_eq, hcy_eq, hty0⟩)
        · omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
        · exact Or.inr (by
            have h1' : uy = w := h1
            rw [h1']
            exact ⟨huw_ne, hbit_uw, hrank_uw.symm, hrc.symm.trans hrank_uw.symm, h2, h3,
              Or.inl ⟨rfl, h4⟩⟩)
    · refine hcard3
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨2, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨(c + K - 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨2, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨1, by omega⟩)
        (fun h ↦ mod_ne_self_pred hK_two hc (hmkV_inj h).2.2.1.symm)
        (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
        (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
        (fun y ↦ ?_)
      rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht0]
      set uy := y.val / 4 / K / K; set ry := (y.val / 4 / K) % K
      set cy := (y.val / 4) % K; set ty := y.val % 4
      have huy : uy < n := div_lt_of_torusBound hK_pos y.isLt
      rw [torusCellSymm_t0_iff hK_two hc (Nat.mod_lt _ hK_pos)]
      constructor
      · rintro (⟨h1, h2 | h2 | ⟨_, h2⟩⟩ | ⟨_, hbu, hru, hcu, _, _, _⟩)
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
        · exact absurd ⟨hru.trans hcu.symm, hru ▸ hrank_lt_deg ((hmem_nbr u uy).mpr ⟨huy, hbu⟩)⟩
            hport
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inr ⟨hport, h2⟩)⟩
  · -- Case `t = 1`
    by_cases hport : r = c ∧ r < degOf u
    · obtain ⟨hrc, hrdeg⟩ := hport
      set w := (nbrList u)[r]'hrdeg
      have hw_mem : w ∈ nbrList u := List.getElem_mem hrdeg
      obtain ⟨hw_lt, hbit_uw⟩ := (hmem_nbr u w).mp hw_mem
      have hbit_wu : bits.getD (w * n + u) false = true := hbit_symm hu hw_lt hbit_uw
      have huw_ne : u ≠ w := hbit_ne hu hw_lt hbit_uw
      have hrank_uw : rankOf u w = r := hrank_getElem hrdeg
      have hrank_wu_lt : rankOf w u < K :=
        (hrank_lt_deg ((hmem_nbr w u).mpr ⟨hu, hbit_wu⟩)).trans (hdeg_lt_K w)
      refine hcard3
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨3, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨(r + K - 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨c, hc⟩ ⟨3, by omega⟩)
        (mkV ⟨w, hw_lt⟩ ⟨rankOf w u, hrank_wu_lt⟩ ⟨rankOf w u, hrank_wu_lt⟩ ⟨1, by omega⟩)
        (fun h ↦ mod_ne_self_pred hK_two hr (hmkV_inj h).2.1.symm)
        (fun h ↦ huw_ne (hmkV_inj h).1)
        (fun h ↦ huw_ne (hmkV_inj h).1)
        (fun y ↦ ?_)
      rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht1]
      set uy := y.val / 4 / K / K; set ry := (y.val / 4 / K) % K
      set cy := (y.val / 4) % K; set ty := y.val % 4
      have huy : uy < n := div_lt_of_torusBound hK_pos y.isLt
      rw [torusCellSymm_t1_iff hK_two hr (Nat.mod_lt _ hK_pos)]
      constructor
      · rintro (⟨h1, h2 | h2 | ⟨hnp, _⟩⟩ | ⟨_, hbu, hru, _, hry_eq, hcy_eq, ⟨h10, _⟩ | ⟨_, hty1⟩⟩)
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
        · exact absurd ⟨hrc, hrdeg⟩ hnp
        · omega
        · have huy_eq : uy = w := hrank_unique hrdeg ((hmem_nbr u uy).mpr ⟨huy, hbu⟩) hru.symm
          rw [huy_eq] at hry_eq hcy_eq
          exact Or.inr (Or.inr ⟨huy_eq, hry_eq, hcy_eq, hty1⟩)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
        · exact Or.inr (by
            have h1' : uy = w := h1
            rw [h1']
            exact ⟨huw_ne, hbit_uw, hrank_uw.symm, hrc.symm.trans hrank_uw.symm, h2, h3,
              Or.inr ⟨rfl, h4⟩⟩)
    · refine hcard3
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨3, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨(r + K - 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨c, hc⟩ ⟨3, by omega⟩)
        (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨0, by omega⟩)
        (fun h ↦ mod_ne_self_pred hK_two hr (hmkV_inj h).2.1.symm)
        (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
        (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
        (fun y ↦ ?_)
      rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht1]
      set uy := y.val / 4 / K / K; set ry := (y.val / 4 / K) % K
      set cy := (y.val / 4) % K; set ty := y.val % 4
      have huy : uy < n := div_lt_of_torusBound hK_pos y.isLt
      rw [torusCellSymm_t1_iff hK_two hr (Nat.mod_lt _ hK_pos)]
      constructor
      · rintro (⟨h1, h2 | h2 | ⟨_, h2⟩⟩ | ⟨_, hbu, hru, hcu, _, _, _⟩)
        · exact Or.inl ⟨h1.symm, h2⟩
        · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
        · exact absurd ⟨hru.trans hcu.symm, hru ▸ hrank_lt_deg ((hmem_nbr u uy).mpr ⟨huy, hbu⟩)⟩
            hport
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
        · exact Or.inl ⟨h1.symm, Or.inr (Or.inr ⟨hport, h2⟩)⟩
  · -- Case `t = 2`
    refine hcard3
      (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨0, by omega⟩)
      (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨(c + 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨0, by omega⟩)
      (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨3, by omega⟩)
      (fun h ↦ mod_ne_self_succ hK_two hc (hmkV_inj h).2.2.1.symm)
      (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
      (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
      (fun y ↦ ?_)
    rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht2, torusCellSymm_t2_iff]
    constructor
    · rintro (⟨h1, h2 | h2 | h2⟩ | ⟨_, _, _, _, _, _, ⟨h20, _⟩ | ⟨h21, _⟩⟩)
      · exact Or.inl ⟨h1.symm, h2⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · omega
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
      · exact Or.inl ⟨h1.symm, Or.inr (Or.inr h2)⟩
  · -- Case `t = 3`
    refine hcard3
      (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨1, by omega⟩)
      (mkV ⟨u, hu⟩ ⟨(r + 1) % K, Nat.mod_lt _ hK_pos⟩ ⟨c, hc⟩ ⟨1, by omega⟩)
      (mkV ⟨u, hu⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨2, by omega⟩)
      (fun h ↦ mod_ne_self_succ hK_two hr (hmkV_inj h).2.1.symm)
      (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
      (fun h ↦ by have h' := (hmkV_inj h).2.2.2; simp at h')
      (fun y ↦ ?_)
    rw [hadj_iff y, hmk_iff, hmk_iff, hmk_iff, ht3, torusCellSymm_t3_iff]
    constructor
    · rintro (⟨h1, h2 | h2 | h2⟩ | ⟨_, _, _, _, _, _, ⟨h30, _⟩ | ⟨h31, _⟩⟩)
      · exact Or.inl ⟨h1.symm, h2⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · omega
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inl ⟨h1.symm, Or.inr (Or.inl h2)⟩
      · exact Or.inl ⟨h1.symm, Or.inr (Or.inr h2)⟩

/-! ### Forward soundness of `torusReductionGraph` -/

/-- Forward soundness of `torusReductionGraph`: a bisection of `x` lifts to a bisection of
`(torusReductionGraph x.1, 2 * x.2)`. -/
theorem torusReductionGraph_forward (x : MinBisectionInstance) (hG_mem : x ∈ MinBisection) :
    (torusReductionGraph x.1, 2 * x.2) ∈ ThreeMinBisection := by
  rcases x with ⟨G, B⟩
  refine ⟨torusReductionGraph_wf_and_3reg (G, B), ?_⟩
  rw [MinBisection, mem_minBisectionLanguage_iff] at hG_mem ⊢
  dsimp only at hG_mem ⊢
  set n := G.1
  obtain ⟨_, S, hScard, hScut⟩ := hG_mem
  set K := 4 * n * n + 8
  set bits := _root_.SimpleGraph.encodeFinGraph G
  have hK_pos : 0 < K := by omega
  have h4K2_pos : 0 < 4 * K * K := by nlinarith
  have hn_lt_K : n < K := by
    have hsq : n ≤ n * n := Nat.le_mul_self n
    have h4 : n * n ≤ 4 * n * n := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [K]; omega
  let rankOf : ℕ → ℕ → ℕ := fun u w ↦
    ((List.range n).filter fun z ↦ decide (z < w) && bits.getD (u * n + z) false).length
  have hrank_lt_K : ∀ u w, rankOf u w < K := fun u w ↦ by
    have h1 : rankOf u w ≤ (List.range n).length := List.length_filter_le _ _
    rw [List.length_range] at h1; omega
  let S' : Finset (Fin (torusReductionGraph G).1) :=
    Finset.univ.filter fun v ↦ ⟨v.val / 4 / K / K, div_lt_of_torusBound hK_pos v.isLt⟩ ∈ S
  refine ⟨⟨2 * K * K * n, by change 4 * K * K * n = _; ring⟩, S', ?_, ?_⟩
  · have hdiv_eq : ∀ z : ℕ, z / 4 / K / K = z / (4 * K * K) := fun z ↦ by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.mul_assoc]
    have hS'_card : S'.card = S.card * (4 * K * K) := by
      rw [← Finset.card_range (4 * K * K), ← Finset.card_product]
      refine Finset.card_bij
        (fun v _ ↦ (⟨v.val / 4 / K / K, div_lt_of_torusBound hK_pos v.isLt⟩,
          v.val % (4 * K * K)))
        (fun v hv ↦ Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hv).2, Finset.mem_range.mpr (Nat.mod_lt _ h4K2_pos)⟩)
        (fun v1 _ v2 _ h ↦ by
          simp only [Prod.mk.injEq, Fin.ext_iff] at h
          have hd : v1.val / (4 * K * K) = v2.val / (4 * K * K) := by
            rw [← hdiv_eq, ← hdiv_eq]; exact h.1
          apply Fin.ext
          rw [← Nat.div_add_mod v1.val (4 * K * K), ← Nat.div_add_mod v2.val (4 * K * K), hd, h.2])
        (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have hlt : p.2 < 4 * K * K := Finset.mem_range.mp hp2
          have hval_lt : p.1.val * (4 * K * K) + p.2 < 4 * K * K * n := by
            have := Nat.mul_le_mul_right (4 * K * K) (Nat.succ_le_of_lt p.1.isLt)
            nlinarith
          have hdiv : (p.1.val * (4 * K * K) + p.2) / 4 / K / K = p.1.val := by
            rw [hdiv_eq, Nat.mul_comm p.1.val _, Nat.mul_add_div h4K2_pos,
              Nat.div_eq_of_lt hlt, add_zero]
          have hmod : (p.1.val * (4 * K * K) + p.2) % (4 * K * K) = p.2 := by
            rw [Nat.mul_comm p.1.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          refine ⟨⟨p.1.val * (4 * K * K) + p.2, hval_lt⟩, ?_, ?_⟩
          · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
            convert hp1 using 1; exact Fin.ext hdiv
          · exact Prod.ext (Fin.ext hdiv) hmod)
    change 2 * S'.card = 4 * K * K * n
    have hSc : 2 * S.card = n := hScard
    rw [hS'_card]; nlinarith [hSc]
  · let _ := Classical.decRel (torusReductionGraph G).2.Adj
    let _ := Classical.decRel G.2.Adj
    rw [PaperLib.SimpleGraph.unitCutCapacity_eq_sum_ite] at hScut ⊢
    rw [← Finset.sum_product', ← Finset.card_filter] at hScut ⊢
    let crossG := (S ×ˢ Sᶜ).filter fun p ↦ G.2.Adj p.1 p.2
    let crossG' := (S' ×ˢ S'ᶜ).filter fun p ↦ (torusReductionGraph G).2.Adj p.1 p.2
    have hcard_eq : crossG'.card = (crossG ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      refine Finset.card_bij
        (fun p _ ↦
          ((⟨p.1.val / 4 / K / K, div_lt_of_torusBound hK_pos p.1.isLt⟩,
            ⟨p.2.val / 4 / K / K, div_lt_of_torusBound hK_pos p.2.isLt⟩),
           ⟨p.1.val % 4 % 2, Nat.mod_lt _ (by omega)⟩))
        (fun p hp ↦ ?_) (fun p1 hp1 p2 hp2 h ↦ ?_) (fun q hq ↦ ?_)
      · obtain ⟨hp_mem, hadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
        have hu1 : ⟨p.1.val / 4 / K / K, div_lt_of_torusBound hK_pos p.1.isLt⟩ ∈ S :=
          (Finset.mem_filter.mp hp1).2
        have hu2 : ⟨p.2.val / 4 / K / K, div_lt_of_torusBound hK_pos p.2.isLt⟩ ∈ Sᶜ := by
          rw [Finset.mem_compl] at hp2 ⊢
          intro hmem; exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hne : p.1.val / 4 / K / K ≠ p.2.val / 4 / K / K := fun h ↦ by
          have : (⟨p.1.val / 4 / K / K, div_lt_of_torusBound hK_pos p.1.isLt⟩ : Fin n) =
              ⟨p.2.val / 4 / K / K, div_lt_of_torusBound hK_pos p.2.isLt⟩ := Fin.ext h
          exact Finset.mem_compl.mp hu2 (this ▸ hu1)
        change torusAdjBool G p.1.val p.2.val = true at hadj
        simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at hadj
        rcases hadj with ⟨heq, _⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hbit⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        · exact absurd heq hne
        · have hadjG : G.2.Adj ⟨p.1.val / 4 / K / K, div_lt_of_torusBound hK_pos p.1.isLt⟩
              ⟨p.2.val / 4 / K / K, div_lt_of_torusBound hK_pos p.2.isLt⟩ := by
            have := getD_encodeFinGraph G
              ⟨p.1.val / 4 / K / K, div_lt_of_torusBound hK_pos p.1.isLt⟩
              ⟨p.2.val / 4 / K / K, div_lt_of_torusBound hK_pos p.2.isLt⟩
            rw [this] at hbit; simpa using hbit
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hu2⟩, hadjG⟩, Finset.mem_univ _⟩
      · obtain ⟨hp1_mem, hadj1⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_mem, hadj2⟩ := Finset.mem_filter.mp hp2
        have hne1 : p1.1.val / 4 / K / K ≠ p1.2.val / 4 / K / K := fun heq ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1_mem).1).2
          have h2 := Finset.mem_compl.mp (Finset.mem_product.mp hp1_mem).2
          exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert h1 using 1; exact Fin.ext heq.symm⟩)
        have hne2 : p2.1.val / 4 / K / K ≠ p2.2.val / 4 / K / K := fun heq ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2_mem).1).2
          have h2 := Finset.mem_compl.mp (Finset.mem_product.mp hp2_mem).2
          exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by convert h1 using 1; exact Fin.ext heq.symm⟩)
        change torusAdjBool G p1.1.val p1.2.val = true at hadj1
        change torusAdjBool G p2.1.val p2.2.val = true at hadj2
        simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at hadj1 hadj2
        rcases hadj1 with ⟨heq, _⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hr1⟩, hc1⟩, hry1⟩, hcy1⟩, ht1⟩
        · exact absurd heq hne1
        rcases hadj2 with ⟨heq, _⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hr2⟩, hc2⟩, hry2⟩, hcy2⟩, ht2⟩
        · exact absurd heq hne2
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        obtain ⟨⟨hu1, hu2⟩, htm⟩ := h
        have ht1eq : p1.1.val % 4 = p2.1.val % 4 ∧ p1.2.val % 4 = p2.2.val % 4 := by
          rcases ht1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases ht2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
            omega
        apply Prod.ext <;> apply Fin.ext
        · rw [← torusVid_reconstruct (K := K) (x := p1.1.val),
            ← torusVid_reconstruct (K := K) (x := p2.1.val),
            hu1, hr1, hc1, hr2, hc2, hu1, hu2, ht1eq.1]
        · rw [← torusVid_reconstruct (K := K) (x := p1.2.val),
            ← torusVid_reconstruct (K := K) (x := p2.2.val),
            hu2, hry1, hcy1, hry2, hcy2, hu1, hu2, ht1eq.2]
      · obtain ⟨hq_mem, _⟩ := Finset.mem_product.mp hq
        obtain ⟨hq_prod, hadjG⟩ := Finset.mem_filter.mp hq_mem
        obtain ⟨huS, hwSc⟩ := Finset.mem_product.mp hq_prod
        set u := q.1.1; set w := q.1.2; set t := q.2
        have huw_ne : u.val ≠ w.val := fun heq ↦
          Finset.mem_compl.mp hwSc (Fin.ext heq ▸ huS)
        let a : Fin (torusReductionGraph G).1 :=
          ⟨torusVid K u.val (rankOf u.val w.val) (rankOf u.val w.val) t.val,
            torusVid_lt u.isLt (hrank_lt_K _ _) (hrank_lt_K _ _) (by omega)⟩
        let b : Fin (torusReductionGraph G).1 :=
          ⟨torusVid K w.val (rankOf w.val u.val) (rankOf w.val u.val) t.val,
            torusVid_lt w.isLt (hrank_lt_K _ _) (hrank_lt_K _ _) (by omega)⟩
        have ha_c := torusVid_coords (u := u.val) hK_pos (hrank_lt_K u.val w.val)
          (hrank_lt_K u.val w.val) (by omega : t.val < 4)
        have hb_c := torusVid_coords (u := w.val) hK_pos (hrank_lt_K w.val u.val)
          (hrank_lt_K w.val u.val) (by omega : t.val < 4)
        refine ⟨(a, b), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
            convert huS using 1; exact Fin.ext ha_c.2.2.2
          · rw [Finset.mem_compl]; intro hmem
            have hwS : w ∈ S := by
              have := (Finset.mem_filter.mp hmem).2
              convert this using 1; exact Fin.ext hb_c.2.2.2.symm
            exact Finset.mem_compl.mp hwSc hwS
          · change torusAdjBool G a.val b.val = true
            simp only [torusAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not]
            right
            have hbit : bits.getD (u.val * n + w.val) false = true := by
              dsimp only [bits]; rw [getD_encodeFinGraph G u w]; simp [hadjG]
            refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [ha_c.2.2.2, hb_c.2.2.2]; exact huw_ne
            · rw [ha_c.2.2.2]; exact u.isLt
            · rw [hb_c.2.2.2]; exact w.isLt
            · rw [ha_c.2.2.2, hb_c.2.2.2]; exact hbit
            · rw [ha_c.2.2.1, ha_c.2.2.2, hb_c.2.2.2]
            · rw [ha_c.2.1, ha_c.2.2.2, hb_c.2.2.2]
            · rw [hb_c.2.2.1, ha_c.2.2.2, hb_c.2.2.2]
            · rw [hb_c.2.1, ha_c.2.2.2, hb_c.2.2.2]
            · rw [ha_c.1, hb_c.1]; have := t.isLt; omega
        · apply Prod.ext
          · exact Prod.ext (Fin.ext ha_c.2.2.2) (Fin.ext hb_c.2.2.2)
          · apply Fin.ext; rw [ha_c.1]; exact Nat.mod_eq_of_lt t.isLt
    change crossG.card ≤ B at hScut
    change crossG'.card ≤ 2 * B
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    omega

end PaperLib.Complexity.MinBisection
