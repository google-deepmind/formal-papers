module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Connectivity, Common Neighbors, and Vertex Isoperimetry of Hypercubes

This module develops foundational vertex-connectivity, common-neighbor, and
vertex-isoperimetric properties of the $n$-dimensional hypercube graph
`SimpleGraph.hypercubeGraph n` ($Q_n$):

1. **Common neighbors in $Q_n$**: two distinct vertices sharing a neighbor have Hamming
   distance `2`, and their common neighbors form a pair of cardinality `2`
   (`SimpleGraph.hypercubeGraph_commonNeighbors_ncard_eq_two`).
2. **Vertex connectivity of $Q_n$**: `SimpleGraph.isVertexConnected_hypercubeGraph` and
   `SimpleGraph.vertexConnectivity_hypercubeGraph` prove `κ(Q_n) = n`.
3. **Hypercube vertex-isoperimetric bound**: `SimpleGraph.hypercubeIsoperimBound` and
   `SimpleGraph.hypercubeGraph_card_sdiff_add_le`.
4. **Non-vacuity and sharpness witnesses** for common neighbors, vertex connectivity, and
   vertex isoperimetry on `Q_2` and `Q_3`.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Common Neighbors in `Q_n` -/

section CommonNeighbors

private lemma adj_update_not_other {n : ℕ} {x y z : Fin n → Bool} {i j : Fin n} (hij : i ≠ j)
    (hz : z = Function.update x i (!x i))
    (hy : y = Function.update (Function.update x i (!x i)) j (!x j)) :
    (hypercubeGraph n).Adj z y := by
  rw [hypercubeGraph_adj_iff_exists_update_not]
  refine ⟨j, ?_⟩; subst hz
  simpa [Function.update_of_ne hij.symm] using hy

private lemma inter_neighborSet_eq_pair_of_double_update {n : ℕ} {x y : Fin n → Bool}
    {i j : Fin n} (hij : i ≠ j)
    (hy : y = Function.update (Function.update x i (!x i)) j (!x j)) :
    (hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y =
      {Function.update x i (!x i), Function.update x j (!x j)} := by
  ext w; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxw, hyw⟩
    obtain ⟨k, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxw
    by_contra hnot; push Not at hnot; obtain ⟨hki_w, hkj_w⟩ := hnot
    have hki : k ≠ i := fun h ↦ hki_w (by subst h; rfl)
    have hkj : k ≠ j := fun h ↦ hkj_w (by subst h; rfl)
    obtain ⟨_, -, hl_uniq⟩ := hypercubeGraph_adj_iff_existsUnique.mp hyw
    have hdk : y k ≠ Function.update x k (!x k) k := by
      simp [hy, Function.update_of_ne hkj, Function.update_of_ne hki]
    have hdi : y i ≠ Function.update x k (!x k) i := by
      simp [hy, Function.update_of_ne hij, Function.update_of_ne hki.symm]
    exact hki ((hl_uniq k hdk).trans (hl_uniq i hdi).symm)
  · rintro (rfl | rfl)
    · exact ⟨adj_hypercubeGraph_update x i (Bool.not_ne_self _),
        (adj_update_not_other hij rfl hy).symm⟩
    · refine ⟨adj_hypercubeGraph_update x j (Bool.not_ne_self _), ?_⟩
      exact (adj_update_not_other hij.symm rfl (by rw [hy, Function.update_comm hij])).symm

private lemma update_not_ne_update_not {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    Function.update x i (!x i) ≠ Function.update x j (!x j) := fun h ↦ by
  have hi := congrFun h i; simp [Function.update_of_ne hij] at hi

/-- If two distinct vertices of `Q_n` share a neighbor `z`, there exist distinct coordinates `i ≠ j`
such that `y = update (update x i (!x i)) j (!x j)` and the common-neighbor set of `x` and `y` is
precisely `{update x i (!x i), update x j (!x j)}`. -/
theorem inter_neighborSet_hypercubeGraph_eq_pair {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).Nonempty) :
    ∃ i j : Fin n, i ≠ j ∧
      y = Function.update (Function.update x i (!x i)) j (!x j) ∧
      (hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y =
        {Function.update x i (!x i), Function.update x j (!x j)} := by
  obtain ⟨z, hxz, hyz⟩ := hne
  rw [mem_neighborSet, hypercubeGraph_adj_iff_exists_update_not] at hxz hyz
  obtain ⟨i, rfl⟩ := hxz; obtain ⟨j, hzj⟩ := hyz
  have hij : i ≠ j := by
    rintro rfl; apply hxy; ext k
    have hk := congrFun hzj k
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self, Bool.not_inj_iff] at hk; exact hk
    · simp only [Function.update_of_ne hki] at hk; exact hk
  have hsym : (hypercubeGraph n).Adj (Function.update x i (!x i)) y :=
    (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, hzj⟩).symm
  obtain ⟨j', hy'⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hsym
  have hj' : j' = j := by
    by_contra hne'
    have h1 := congrFun hy' j'; have h2 := congrFun hzj j'
    simp only [Function.update_self, Function.update_of_ne hne'] at h1 h2
    rw [← h2] at h1; exact Bool.not_ne_self _ h1.symm
  rw [hj'] at hy'
  have hy : y = Function.update (Function.update x i (!x i)) j (!x j) := by
    simpa [Function.update_of_ne hij.symm] using hy'
  exact ⟨i, j, hij, hy, inter_neighborSet_eq_pair_of_double_update hij hy⟩

/-- Finite-set version of `SimpleGraph.inter_neighborSet_hypercubeGraph_eq_pair`. -/
theorem inter_neighborFinset_hypercubeGraph_eq_pair {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborFinset x ∩ (hypercubeGraph n).neighborFinset y).Nonempty) :
    ∃ i j : Fin n, i ≠ j ∧
      y = Function.update (Function.update x i (!x i)) j (!x j) ∧
      (hypercubeGraph n).neighborFinset x ∩ (hypercubeGraph n).neighborFinset y =
        {Function.update x i (!x i), Function.update x j (!x j)} := by
  have hne' : ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).Nonempty := by
    obtain ⟨z, hz⟩ := hne; exact ⟨z, by simpa using hz⟩
  obtain ⟨i, j, hij, hy, hset⟩ := inter_neighborSet_hypercubeGraph_eq_pair hxy hne'
  refine ⟨i, j, hij, hy, Finset.ext fun w ↦ ?_⟩
  simpa using Set.ext_iff.mp hset w

/-- Any two distinct vertices of `Q_n` sharing a neighbor have Hamming distance `2`. -/
theorem hammingDist_eq_two_of_inter_neighborSet_nonempty {n : ℕ} {x y : Fin n → Bool}
    (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).Nonempty) :
    hammingDist x y = 2 := by
  obtain ⟨i, j, hij, hy, -⟩ := inter_neighborSet_hypercubeGraph_eq_pair hxy hne
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k) = {i, j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hkj : k = j
    · subst hkj; simp [hy]
    · by_cases hki : k = i <;> [ (subst hki; simp [hy, Function.update_of_ne hkj]);
        simp [hy, hkj, hki] ]
  rw [hammingDist, hfilt, Finset.card_pair hij]

/-- Any two distinct vertices of `Q_n` sharing a neighbor have exactly `2` common neighbors
(`Finset` cardinality). -/
theorem card_inter_neighborFinset_hypercubeGraph_eq_two {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborFinset x ∩ (hypercubeGraph n).neighborFinset y).Nonempty) :
    ((hypercubeGraph n).neighborFinset x ∩ (hypercubeGraph n).neighborFinset y).card = 2 := by
  obtain ⟨i, j, hij, -, hfin⟩ := inter_neighborFinset_hypercubeGraph_eq_pair hxy hne
  rw [hfin, Finset.card_pair (update_not_ne_update_not x hij)]

/-- Any two distinct vertices of `Q_n` sharing a neighbor have exactly `2` common neighbors
(`Set.ncard`). -/
theorem hypercubeGraph_commonNeighbors_ncard_eq_two {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y)
    (hne : ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).Nonempty) :
    ((hypercubeGraph n).neighborSet x ∩ (hypercubeGraph n).neighborSet y).ncard = 2 := by
  obtain ⟨i, j, hij, -, hset⟩ := inter_neighborSet_hypercubeGraph_eq_pair hxy hne
  rw [hset, Set.ncard_pair (update_not_ne_update_not x hij)]

end CommonNeighbors

/-! ### 2. Vertex Connectivity of `Q_n` -/

section VertexConnectivity

private lemma preconnected_induce_slice_compl {n : ℕ} (ih : (hypercubeGraph n).IsVertexConnected n)
    (b : Bool) {s : Set (Fin (n + 1) → Bool)}
    (hsb : (s ∩ {x : Fin (n + 1) → Bool | x 0 = b}).encard < n) :
    (((hypercubeGraph (n + 1)).induce {x : Fin (n + 1) → Bool | x 0 = b}).induce
      ((Subtype.val : {x : Fin (n + 1) → Bool | x 0 = b} → _) ⁻¹' s)ᶜ).Preconnected := by
  let P : Set (Fin (n + 1) → Bool) := {x | x 0 = b}
  have hle : ((Subtype.val : P → _) ⁻¹' s).encard ≤ (s ∩ P).encard := by
    have himg : Subtype.val '' ((Subtype.val : P → _) ⁻¹' s) = s ∩ P := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
      exact ⟨by rintro ⟨a, haP, has, rfl⟩; exact ⟨has, haP⟩, fun ⟨has, haP⟩ ↦ ⟨x, haP, has, rfl⟩⟩
    rw [← himg, Subtype.val_injective.encard_image]
  have hiso : ((hypercubeGraph (n + 1)).induce P).IsVertexConnected n :=
    (PaperLib.Subcube.hypercubeSliceGraphIso (0 : Fin (n + 1)) b).isVertexConnected_iff.mp ih
  exact (isVertexConnected_iff.mp hiso).2 (hle.trans_lt hsb)

private lemma reachable_induce_of_slice_preconnected {n : ℕ} {s : Set (Fin (n + 1) → Bool)}
    {b : Bool} (hpre : (((hypercubeGraph (n + 1)).induce {x | x 0 = b}).induce
      ((Subtype.val : {x : Fin (n + 1) → Bool | x 0 = b} → _) ⁻¹' s)ᶜ).Preconnected)
    {u v : ↥sᶜ} (hu : u.val 0 = b) (hv : v.val 0 = b) :
    ((hypercubeGraph (n + 1)).induce sᶜ).Reachable u v :=
  (hpre ⟨⟨u.val, hu⟩, u.property⟩ ⟨⟨v.val, hv⟩, v.property⟩).map
    (⟨fun x ↦ ⟨x.val.val, x.property⟩, fun h ↦ h⟩ : _ →g (hypercubeGraph (n + 1)).induce sᶜ)

private lemma reachable_in_intact_slice {n : ℕ} {s : Set (Fin (n + 1) → Bool)} {b : Bool}
    (hb : s ∩ {x | x 0 = b} = ∅) {u v : ↥sᶜ} (hu : u.val 0 = b) (hv : v.val 0 = b) :
    ((hypercubeGraph (n + 1)).induce sᶜ).Reachable u v := by
  let P : Set (Fin (n + 1) → Bool) := {x | x 0 = b}
  have hreach : ((hypercubeGraph (n + 1)).induce P).Reachable ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
    (PaperLib.Subcube.hypercubeSliceGraphIso (0 : Fin (n + 1)) b).connected_iff.mpr
      (connected_hypercubeGraph n) ⟨u.val, hu⟩ ⟨v.val, hv⟩
  let incl : (hypercubeGraph (n + 1)).induce P →g (hypercubeGraph (n + 1)).induce sᶜ :=
    ⟨fun x ↦ ⟨x.val, fun hxs ↦ by
        have hx : x.val ∈ s ∩ P := ⟨hxs, x.property⟩; rw [hb] at hx; exact hx⟩,
      fun h ↦ h⟩
  exact hreach.map incl

private lemma encard_left_eq_zero_of_add_eq {α : Type*} {A B S : Set α} {n : ℕ}
    (hsum : A.encard + B.encard = S.encard) (hs : S.encard ≤ n) (hb : (n : ℕ∞) ≤ B.encard) :
    A.encard = 0 := by
  have hs_ne : S.encard ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hs
  have ha_ne : A.encard ≠ ⊤ := fun h ↦ hs_ne (by rw [h, top_add] at hsum; exact hsum.symm)
  have hb_ne : B.encard ≠ ⊤ := fun h ↦ hs_ne (by rw [h, add_top] at hsum; exact hsum.symm)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 ha_ne
  obtain ⟨b, hbq⟩ := ENat.ne_top_iff_exists.1 hb_ne
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hs_ne
  have h1 : a + b = c := by rw [← ha, ← hbq, ← hc] at hsum; exact_mod_cast hsum
  have h2 : c ≤ n := by rw [← hc] at hs; exact_mod_cast hs
  have h3 : n ≤ b := by rw [← hbq] at hb; exact_mod_cast hb
  rw [← ha]; exact_mod_cast (by omega : a = 0)

private lemma preconnected_of_intact_slice {n : ℕ} {s : Set (Fin (n + 1) → Bool)} (b : Bool)
    (hb : s ∩ {x | x 0 = b} = ∅) :
    ((hypercubeGraph (n + 1)).induce sᶜ).Preconnected := by
  have hstep (u : ↥sᶜ) : ∃ w : ↥sᶜ, w.val 0 = b ∧
      ((hypercubeGraph (n + 1)).induce sᶜ).Reachable u w := by
    by_cases hu0 : u.val 0 = b
    · exact ⟨u, hu0, .rfl⟩
    · let w := Function.update u.val 0 b
      have hw0 : w 0 = b := by simp [w]
      have hws : w ∉ s := fun h ↦ by
        have hx : w ∈ s ∩ {x | x 0 = b} := ⟨h, hw0⟩; rw [hb] at hx; exact hx
      exact ⟨⟨w, hws⟩, hw0, Adj.reachable
        (show ((hypercubeGraph (n + 1)).induce sᶜ).Adj u ⟨w, hws⟩ from
          adj_hypercubeGraph_update u.val 0 (Ne.symm hu0))⟩
  intro u v; obtain ⟨wu, hwu, hru⟩ := hstep u; obtain ⟨wv, hwv, hrv⟩ := hstep v
  exact hru.trans ((reachable_in_intact_slice hb hwu hwv).trans hrv.symm)

/-- Every $n$-dimensional hypercube graph `hypercubeGraph n` is $n$-vertex-connected. -/
theorem isVertexConnected_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsVertexConnected n := by
  induction n with
  | zero => exact isVertexConnected_zero.mpr ⟨fun _ ↦ false⟩
  | succ n ih =>
    rw [isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_pi]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n + 1))
    · classical
      let P0 : Set (Fin (n + 1) → Bool) := {x | x 0 = false}
      let P1 : Set (Fin (n + 1) → Bool) := {x | x 0 = true}
      have hunion : (s ∩ P0) ∪ (s ∩ P1) = s := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff, P0, P1, Set.mem_ofPred_eq]
        cases x 0 <;> simp
      have hdisj : Disjoint (s ∩ P0) (s ∩ P1) :=
        Set.disjoint_left.2 fun _ h0 h1 ↦ Bool.false_ne_true (h0.2.symm.trans h1.2)
      have hsum : (s ∩ P0).encard + (s ∩ P1).encard = s.encard := by
        rw [← Set.encard_union_eq hdisj, hunion]
      have hsle : s.encard ≤ n := Order.le_of_lt_add_one hs
      by_cases h0 : (s ∩ P0).encard < n
      · by_cases h1 : (s ∩ P1).encard < n
        · have hpre0 := preconnected_induce_slice_compl ih false h0
          have hpre1 := preconnected_induce_slice_compl ih true h1
          let sf : Finset (Fin (n + 1) → Bool) := (Set.toFinite s).toFinset
          have hsf_card : sf.card ≤ n := by
            have hsf_enc : (sf : Set (Fin (n + 1) → Bool)).encard = sf.card :=
              Set.encard_coe_eq_coe_finsetCard sf
            rw [Set.Finite.coe_toFinset] at hsf_enc
            exact Nat.cast_le.mp (hsf_enc ▸ hsle)
          have hbad_lt : (sf.image (fun (x : Fin (n + 1) → Bool) (j : Fin n) ↦ x j.succ)).card <
              (Finset.univ : Finset (Fin n → Bool)).card := by
            rw [Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
            exact (Finset.card_image_le.trans hsf_card).trans_lt Nat.lt_two_pow_self
          obtain ⟨y, -, hybad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
          let x0 : Fin (n + 1) → Bool := Fin.cons false y
          let x1 : Fin (n + 1) → Bool := Fin.cons true y
          have hx0s : x0 ∉ s := fun hx ↦ hybad (Finset.mem_image.mpr
            ⟨x0, (Set.Finite.mem_toFinset _).mpr hx, funext fun _ ↦ rfl⟩)
          have hx1s : x1 ∉ s := fun hx ↦ hybad (Finset.mem_image.mpr
            ⟨x1, (Set.Finite.mem_toFinset _).mpr hx, funext fun _ ↦ rfl⟩)
          have hadj : ((hypercubeGraph (n + 1)).induce sᶜ).Adj ⟨x0, hx0s⟩ ⟨x1, hx1s⟩ := by
            refine ⟨0, by simp [x0, x1], fun j hj ↦ ?_⟩
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> [exact absurd rfl hj; rfl]
          have hjoin (u : ↥sᶜ) : ((hypercubeGraph (n + 1)).induce sᶜ).Reachable u ⟨x0, hx0s⟩ := by
            cases hu0 : u.val 0
            · exact reachable_induce_of_slice_preconnected hpre0 hu0 rfl
            · exact (reachable_induce_of_slice_preconnected hpre1 hu0 rfl).trans hadj.reachable.symm
          exact fun u v ↦ (hjoin u).trans (hjoin v).symm
        · push Not at h1
          exact preconnected_of_intact_slice false
            (Set.encard_eq_zero.mp (encard_left_eq_zero_of_add_eq hsum hsle h1))
      · push Not at h0
        exact preconnected_of_intact_slice true
          (Set.encard_eq_zero.mp (encard_left_eq_zero_of_add_eq
            (add_comm (s ∩ P0).encard (s ∩ P1).encard ▸ hsum) hsle h0))

/-- The vertex connectivity of the $n$-dimensional hypercube graph $Q_n$ is `n`. -/
@[simp]
theorem vertexConnectivity_hypercubeGraph (n : ℕ) : (hypercubeGraph n).vertexConnectivity = n := by
  rcases n with _ | m
  · exact vertexConnectivity_of_subsingleton
  · let _ : Nontrivial (Fin (m + 1) → Bool) :=
      ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩⟩
    refine le_antisymm ?_
      ((isVertexConnected_iff_le_vertexConnectivity (m + 1)).mp
        (isVertexConnected_hypercubeGraph (m + 1)))
    exact vertexConnectivity_le_edgeConnectivity.trans
      ((edgeConnectivity_le_degree (fun _ ↦ false)).trans_eq
        (congrArg Nat.cast (degree_hypercubeGraph _)))

end VertexConnectivity

/-! ### 3. Hypercube Vertex-Isoperimetric Bound -/

section VertexIsoperimetry

/-- Hypercube vertex-isoperimetric lower-bound function
`r * (m + 1) - r * (r + 1) / 2 + 1`. -/
def hypercubeIsoperimBound (m r : ℕ) : ℕ :=
  r * (m + 1) - r * (r + 1) / 2 + 1

/-- Definitional expansion of `SimpleGraph.hypercubeIsoperimBound`. -/
lemma hypercubeIsoperimBound_def (m r : ℕ) :
    hypercubeIsoperimBound m r = r * (m + 1) - r * (r + 1) / 2 + 1 := rfl

@[simp, grind =]
lemma hypercubeIsoperimBound_zero (m : ℕ) : hypercubeIsoperimBound m 0 = 1 := by
  simp [hypercubeIsoperimBound_def]

@[simp, grind =]
lemma hypercubeIsoperimBound_one (m : ℕ) : hypercubeIsoperimBound m 1 = m + 1 := by
  simp [hypercubeIsoperimBound_def]

private lemma two_mul_hypercubeIsoperimBound_int {m r : ℕ} (hr : r ≤ m + 1) :
    2 * (hypercubeIsoperimBound m r : ℤ) =
      2 * (r : ℤ) * ((m : ℤ) + 1) - (r : ℤ) * ((r : ℤ) + 1) + 2 := by
  have heven : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have hle : q ≤ r * (m + 1) := by
    have h1 : r * (r + 1) ≤ r * (2 * (m + 1)) := Nat.mul_le_mul_left r (by omega)
    rw [hq] at h1; linarith
  have hnat : hypercubeIsoperimBound m r = r * (m + 1) - q + 1 := by
    rw [hypercubeIsoperimBound_def, hq, Nat.mul_div_cancel_left _ (by decide)]
  zify [hle] at hnat ⊢; linarith

private lemma hypercubeIsoperimBound_succ_self (m : ℕ) :
    hypercubeIsoperimBound (m + 1) (m + 1) = hypercubeIsoperimBound m m + (m + 1) := by
  zify
  have ha := two_mul_hypercubeIsoperimBound_int (m := m) (r := m) (by omega)
  have hb := two_mul_hypercubeIsoperimBound_int (m := m + 1) (r := m + 1) (by omega)
  push_cast at hb; linarith

private lemma hypercubeIsoperimBound_mono {m r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2m : r₂ ≤ m + 1) :
    hypercubeIsoperimBound m r₁ ≤ hypercubeIsoperimBound m r₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · zify
    have h1 := two_mul_hypercubeIsoperimBound_int (h12.trans h2m)
    have h2 := two_mul_hypercubeIsoperimBound_int h2m
    have hprod : (0 : ℤ) ≤ ((r₂ : ℤ) - (r₁ : ℤ)) * (2 * (m : ℤ) + 1 - (r₁ : ℤ) - (r₂ : ℤ)) :=
      mul_nonneg (by zify at hlt; linarith) (by zify at hlt h2m; linarith)
    linarith

private lemma hypercubeIsoperimBound_le_two_pow {m : ℕ} (hm : 1 ≤ m) :
    hypercubeIsoperimBound m m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h | h
    · cases h; decide
    · have hm1 : 1 ≤ m := by omega
      have him := ih hm1
      have hlt := Nat.lt_two_pow_self (n := m)
      rw [hypercubeIsoperimBound_succ_self, pow_succ']
      omega

private lemma hypercubeIsoperim_add_step {m a₀ a₁ : ℕ} (hm : 1 ≤ m) (ha₀ : 1 ≤ a₀) (ha₁ : 1 ≤ a₁) :
    hypercubeIsoperimBound (m + 1) (min (a₀ + a₁) (m + 1)) ≤
      hypercubeIsoperimBound m (min a₀ m) + hypercubeIsoperimBound m (min a₁ m) := by
  have hge_one (x : ℕ) (hx : 1 ≤ x) : m + 1 ≤ hypercubeIsoperimBound m (min x m) := by
    have := hypercubeIsoperimBound_mono (m := m) (r₁ := 1) (r₂ := min x m) (by omega) (by omega)
    simpa [hypercubeIsoperimBound_one] using this
  have hle_top : hypercubeIsoperimBound (m + 1) (min (a₀ + a₁) (m + 1)) ≤
      hypercubeIsoperimBound (m + 1) (m + 1) :=
    hypercubeIsoperimBound_mono (min_le_right _ _) (by omega)
  have hid := hypercubeIsoperimBound_succ_self m
  by_cases h0 : m ≤ a₀
  · rw [Nat.min_eq_right h0]; have := hge_one a₁ ha₁; omega
  · by_cases h1 : m ≤ a₁
    · rw [Nat.min_eq_right h1]; have := hge_one a₀ ha₀; omega
    · push Not at h0 h1
      rw [Nat.min_eq_left h0.le, Nat.min_eq_left h1.le]
      zify
      have ha := two_mul_hypercubeIsoperimBound_int (m := m) (r := a₀) (by omega)
      have hb := two_mul_hypercubeIsoperimBound_int (m := m) (r := a₁) (by omega)
      by_cases hsum : a₀ + a₁ ≤ m + 1
      · rw [Nat.min_eq_left hsum]
        have hc := two_mul_hypercubeIsoperimBound_int (m := m + 1) (r := a₀ + a₁) (by omega)
        have hq : (0 : ℤ) ≤ ((a₀ : ℤ) - 1) * ((a₁ : ℤ) - 1) :=
          mul_nonneg (by zify at ha₀; linarith) (by zify at ha₁; linarith)
        push_cast at hc; linarith
      · push Not at hsum
        rw [Nat.min_eq_right hsum.le]
        have hc := two_mul_hypercubeIsoperimBound_int (m := m + 1) (r := m + 1) (by omega)
        have hq1 : (0 : ℤ) ≤ ((a₀ : ℤ) + (a₁ : ℤ) - ((m : ℤ) + 1)) *
            (3 * (m : ℤ) - ((a₀ : ℤ) + (a₁ : ℤ))) :=
          mul_nonneg (by zify at hsum; linarith) (by zify at h0 h1; linarith)
        have hq2 : (0 : ℤ) ≤ ((m : ℤ) - (a₀ : ℤ)) * ((m : ℤ) - (a₁ : ℤ)) :=
          mul_nonneg (by zify at h0; linarith) (by zify at h1; linarith)
        push_cast at hc; linarith

private lemma hypercubeIsoperim_add_self {m a : ℕ} (_ha : 1 ≤ a) :
    hypercubeIsoperimBound (m + 1) (min a (m + 1)) ≤ hypercubeIsoperimBound m (min a m) + a := by
  by_cases h : m + 1 ≤ a
  · rw [Nat.min_eq_right (by omega : m ≤ a), Nat.min_eq_right h,
      hypercubeIsoperimBound_succ_self]; omega
  · push Not at h
    rw [Nat.min_eq_left (by omega : a ≤ m), Nat.min_eq_left h.le]
    zify
    have ha' := two_mul_hypercubeIsoperimBound_int (m := m) (r := a) (by omega)
    have hb' := two_mul_hypercubeIsoperimBound_int (m := m + 1) (r := a) (by omega)
    push_cast at hb'; linarith

private lemma hypercubeIsoperim_two_pow_add {m a : ℕ} (hm : 1 ≤ m) :
    hypercubeIsoperimBound (m + 1) (min a (m + 1)) ≤ 2 ^ m + a := by
  by_cases hle : a ≤ m
  · have h1 : hypercubeIsoperimBound (m + 1) (min a (m + 1)) ≤
        hypercubeIsoperimBound m a + a := by
      rw [Nat.min_eq_left (by omega : a ≤ m + 1)]
      zify
      have ha' := two_mul_hypercubeIsoperimBound_int (m := m) (r := a) (by omega)
      have hb' := two_mul_hypercubeIsoperimBound_int (m := m + 1) (r := a) (by omega)
      push_cast at hb'; linarith
    have h2 : hypercubeIsoperimBound m a ≤ 2 ^ m :=
      (hypercubeIsoperimBound_mono hle (by omega)).trans (hypercubeIsoperimBound_le_two_pow hm)
    omega
  · have hma : m + 1 ≤ a := by omega
    have h1 : hypercubeIsoperimBound (m + 1) (min a (m + 1)) =
        hypercubeIsoperimBound m m + (m + 1) := by
      rw [Nat.min_eq_right hma, hypercubeIsoperimBound_succ_self]
    have h2 := hypercubeIsoperimBound_le_two_pow hm
    omega

private lemma hypercubeIsoperim_empty_slice {m a a₀ : ℕ} (hm : 1 ≤ m) (h0 : 1 ≤ a₀) :
    hypercubeIsoperimBound (m + 1) (min a (m + 1)) ≤
      hypercubeIsoperimBound m (min a₀ m) + 2 ^ m := by
  have h1 := hypercubeIsoperimBound_mono (m := m + 1) (min_le_right a (m + 1)) (by omega)
  have h2 := hypercubeIsoperimBound_succ_self m
  have h3 := hypercubeIsoperimBound_le_two_pow hm
  have h4 : m + 1 ≤ hypercubeIsoperimBound m (min a₀ m) := by
    have := hypercubeIsoperimBound_mono (m := m) (r₁ := 1) (r₂ := min a₀ m) (by omega) (by omega)
    simpa [hypercubeIsoperimBound_one] using this
  omega

/-- **Hypercube vertex-isoperimetric bound**: for `1 ≤ m` and nonempty disjoint subsets
`A, B ⊆ Fin m → Bool` with no edge between `A` and `B`, writing `r = min A.card m`,
`r * (m + 1) - r * (r + 1) / 2 + 1 ≤ (Finset.univ \ (A ∪ B)).card + A.card`. -/
theorem hypercubeGraph_card_sdiff_add_le {m : ℕ} (hm : 1 ≤ m) {A B : Finset (Fin m → Bool)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ (hypercubeGraph m).Adj a b) :
    min A.card m * (m + 1) - min A.card m * (min A.card m + 1) / 2 + 1 ≤
      ((Finset.univ \ (A ∪ B)) : Finset (Fin m → Bool)).card + A.card := by
  change hypercubeIsoperimBound m (min A.card m) ≤
    ((Finset.univ \ (A ∪ B)) : Finset (Fin m → Bool)).card + A.card
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with hm1 | hmgt
    · cases hm1
      obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
      have hne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      have h0 : a 0 ≠ b 0 := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
      refine False.elim (hnoedge a ha b hb ⟨0, h0, fun j hj ↦ ?_⟩)
      fin_cases j; exact False.elim (hj rfl)
    · have hm' : 1 ≤ m := by omega
      let S : Finset (Fin (m + 1) → Bool) := Finset.univ \ (A ∪ B)
      let slice (b : Bool) (X : Finset (Fin (m + 1) → Bool)) : Finset (Fin m → Bool) :=
        Finset.univ.filter fun y ↦ Fin.cons (α := fun _ ↦ Bool) b y ∈ X
      have hcons_inj (b : Bool) : Function.Injective (@Fin.cons m (fun _ ↦ Bool) b) := by
        intro y₁ y₂ h; ext i; simpa using congrFun h i.succ
      have hcard_split (X : Finset (Fin (m + 1) → Bool)) :
          (slice false X).card + (slice true X).card = X.card := by
        have himg : X = (slice false X).image (Fin.cons (α := fun _ ↦ Bool) false) ∪
            (slice true X).image (Fin.cons (α := fun _ ↦ Bool) true) := by
          ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, slice]
          constructor
          · intro hx
            have hdecomp : x = Fin.cons (α := fun _ ↦ Bool) (x 0) (fun j ↦ x j.succ) := by
              ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
            cases h0 : x 0
            · refine Or.inl ⟨fun j ↦ x j.succ, ?_, by simpa [h0] using hdecomp.symm⟩
              rwa [← h0, ← hdecomp]
            · refine Or.inr ⟨fun j ↦ x j.succ, ?_, by simpa [h0] using hdecomp.symm⟩
              rwa [← h0, ← hdecomp]
          · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
        have hdj : Disjoint ((slice false X).image (Fin.cons (α := fun _ ↦ Bool) false))
            ((slice true X).image (Fin.cons (α := fun _ ↦ Bool) true)) := by
          rw [Finset.disjoint_left]; rintro _ h0 h1
          obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨y₁, -, heq⟩ := Finset.mem_image.mp h1
          exact Bool.false_ne_true (by simpa using congrFun heq 0)
        conv_rhs => rw [himg]
        rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ (hcons_inj _),
          Finset.card_image_of_injective _ (hcons_inj _)]
      have hslice_sdiff (b : Bool) : slice b S = Finset.univ \ (slice b A ∪ slice b B) := by
        ext y; simp [slice, S]
      have hslice_disj (b : Bool) : Disjoint (slice b A) (slice b B) := by
        rw [Finset.disjoint_left]; intro y ha hb
        exact Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp ha).2)
          ((Finset.mem_filter.mp hb).2)
      have hslice_noedge (b : Bool) :
          ∀ y ∈ slice b A, ∀ z ∈ slice b B, ¬ (hypercubeGraph m).Adj y z := by
        intro y hy z hz ⟨i, hi, huniq⟩
        refine hnoedge (Fin.cons b y) (Finset.mem_filter.mp hy).2
          (Fin.cons b z) (Finset.mem_filter.mp hz).2 ⟨i.succ, hi, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · rfl
        · exact huniq k (fun h ↦ hj (congrArg Fin.succ h))
      have hslice_sum_all (b : Bool) :
          (slice b S).card + (slice b A).card + (slice b B).card = 2 ^ m := by
        have h1 : (slice b A).card + (slice b B).card = (slice b A ∪ slice b B).card :=
          (Finset.card_union_of_disjoint (hslice_disj b)).symm
        have h2 : (slice b S).card + (slice b A ∪ slice b B).card =
            (Finset.univ : Finset (Fin m → Bool)).card := by
          rw [hslice_sdiff b]; exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        have hcardV : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
          simp [Fintype.card_pi]
        omega
      have hflip_adj (y : Fin m → Bool) :
          (hypercubeGraph (m + 1)).Adj (Fin.cons false y) (Fin.cons true y) := by
        refine ⟨0, by simp, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩ <;> [exact absurd rfl hj; rfl]
      have hsub_of_empty (b : Bool) (hemp : slice (!b) A = ∅) :
          (slice b A).card ≤ (slice (!b) S).card := by
        refine Finset.card_le_card fun y hy ↦ ?_
        rw [hslice_sdiff, Finset.mem_sdiff, Finset.mem_union, hemp]
        refine ⟨Finset.mem_univ y, ?_⟩; rintro (h | h)
        · exact Finset.notMem_empty y h
        · cases b
          · exact hnoedge _ (Finset.mem_filter.mp hy).2 _ (Finset.mem_filter.mp h).2 (hflip_adj y)
          · exact hnoedge _ (Finset.mem_filter.mp hy).2 _ (Finset.mem_filter.mp h).2
              (hflip_adj y).symm
      have hS_sum : S.card + A.card = ((slice false S).card + (slice false A).card) +
          ((slice true S).card + (slice true A).card) := by
        have hs := hcard_split S; have ha := hcard_split A; omega
      have hone_slice (b : Bool) (hAb : (slice b A).Nonempty) (hAnb : slice (!b) A = ∅) :
          hypercubeIsoperimBound (m + 1) (min A.card (m + 1)) ≤
            ((slice b S).card + (slice b A).card) +
              ((slice (!b) S).card + (slice (!b) A).card) := by
        have hAnbc : (slice (!b) A).card = 0 := by simp [hAnb]
        have hflip := hsub_of_empty b hAnb
        have ha : (slice b A).card = A.card := by
          have hsA := hcard_split A
          cases b
          · have h0 : (slice true A).card = 0 := hAnbc; omega
          · have h0 : (slice false A).card = 0 := hAnbc; omega
        by_cases hBb : (slice b B).Nonempty
        · have ihb := ih hm' hAb hBb (hslice_disj b) (hslice_noedge b)
          rw [← hslice_sdiff b, ha] at ihb
          have hstep := hypercubeIsoperim_add_self (m := m) (Finset.card_pos.mpr hA)
          omega
        · have hBbc : (slice b B).card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hBb]
          have htot := hslice_sum_all b
          have hstep := hypercubeIsoperim_two_pow_add (a := A.card) hm'
          omega
      rw [hS_sum]
      by_cases hA0 : (slice false A).Nonempty
      · by_cases hA1 : (slice true A).Nonempty
        · by_cases hB0 : (slice false B).Nonempty
          · by_cases hB1 : (slice true B).Nonempty
            · have ih0 := ih hm' hA0 hB0 (hslice_disj false) (hslice_noedge false)
              have ih1 := ih hm' hA1 hB1 (hslice_disj true) (hslice_noedge true)
              rw [← hslice_sdiff false] at ih0; rw [← hslice_sdiff true] at ih1
              have hstep := hypercubeIsoperim_add_step hm' (Finset.card_pos.mpr hA0)
                (Finset.card_pos.mpr hA1)
              have ha := hcard_split A
              rw [ha] at hstep; omega
            · have hB1c : (slice true B).card = 0 := by
                simp [Finset.not_nonempty_iff_eq_empty.mp hB1]
              have ih0 := ih hm' hA0 hB0 (hslice_disj false) (hslice_noedge false)
              rw [← hslice_sdiff false] at ih0
              have htot1 := hslice_sum_all true
              have hstep := hypercubeIsoperim_empty_slice (a := A.card) hm'
                (Finset.card_pos.mpr hA0)
              omega
          · have hB0e := Finset.not_nonempty_iff_eq_empty.mp hB0
            have hB0c : (slice false B).card = 0 := by simp [hB0e]
            have hB1 : (slice true B).Nonempty := by
              by_contra hB1n; have hB1e := Finset.not_nonempty_iff_eq_empty.mp hB1n
              have := hcard_split B
              simp only [hB0e, hB1e, Finset.card_empty, add_zero] at this
              exact absurd this.symm (Finset.card_pos.mpr hB).ne'
            have ih1 := ih hm' hA1 hB1 (hslice_disj true) (hslice_noedge true)
            rw [← hslice_sdiff true] at ih1
            have htot0 := hslice_sum_all false
            have hstep := hypercubeIsoperim_empty_slice (a := A.card) hm' (Finset.card_pos.mpr hA1)
            omega
        · exact hone_slice false hA0 (Finset.not_nonempty_iff_eq_empty.mp hA1)
      · have hA0e := Finset.not_nonempty_iff_eq_empty.mp hA0
        have hA1 : (slice true A).Nonempty := by
          by_contra hA1n; have hA1e := Finset.not_nonempty_iff_eq_empty.mp hA1n
          have ha := hcard_split A
          simp only [hA0e, hA1e, Finset.card_empty, add_zero] at ha
          exact absurd ha.symm (Finset.card_pos.mpr hA).ne'
        simpa [add_comm] using hone_slice true hA1 hA0e

end VertexIsoperimetry

/-! ### 4. Common-Neighbor, Isoperimetry, and Vertex-Connectivity Witnesses -/

section Witnesses

/-- In `Q_2`, the antipodal vertices `(false, false)` and `(true, true)` share `2` common
neighbors, whereas in `Q_3`, `(false, false, false)` and `(true, true, true)` have no common
neighbor (`hne` sharpness) and `(false, false, false)` shares `3 ≠ 2` neighbors with itself (`hxy`
sharpness). -/
theorem hypercubeGraph_commonNeighbors_witness_two :
    ((hypercubeGraph 2).neighborSet (fun _ ↦ false) ∩
      (hypercubeGraph 2).neighborSet (fun _ ↦ true)).ncard = 2 ∧
    (hypercubeGraph 3).neighborSet (fun _ ↦ false) ∩
      (hypercubeGraph 3).neighborSet (fun _ ↦ true) = ∅ ∧
    ((hypercubeGraph 3).neighborSet (fun _ ↦ false) ∩
      (hypercubeGraph 3).neighborSet (fun _ ↦ false)).ncard = 3 := by
  refine ⟨hypercubeGraph_commonNeighbors_ncard_eq_two
    (fun h ↦ Bool.false_ne_true (congrFun h 0))
    ⟨Function.update (fun _ ↦ false) 0 true, by decide, by decide⟩, ?_, ?_⟩
  · ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have h1' : hammingDist (fun _ : Fin 3 ↦ false) z = 1 :=
      hypercubeGraph_adj_iff_hammingDist_eq_one.mp h1
    have h2' : hammingDist (fun _ : Fin 3 ↦ true) z = 1 :=
      hypercubeGraph_adj_iff_hammingDist_eq_one.mp h2
    revert z h1' h2'; decide
  · rw [Set.inter_self, ← coe_neighborFinset, Set.ncard_coe_finset,
      card_neighborFinset_eq_degree, degree_hypercubeGraph]

/-- Tightness witness for `hypercubeGraph_card_sdiff_add_le` in `Q_3`:
`A = {000, 001, 010}` and `B = {111}` achieve `|S| + |A| = 7 = hypercubeIsoperimBound 3 3`. -/
theorem hypercubeGraph_isoperim_tight_three :
    let A : Finset (Fin 3 → Bool) :=
      {fun _ ↦ false, Function.update (fun _ ↦ false) 2 true,
        Function.update (fun _ ↦ false) 1 true}
    let B : Finset (Fin 3 → Bool) := {fun _ ↦ true}
    Disjoint A B ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ (hypercubeGraph 3).Adj a b) ∧
      ((Finset.univ \ (A ∪ B)) : Finset (Fin 3 → Bool)).card + A.card = 7 ∧
      hypercubeIsoperimBound 3 (min A.card 3) = 7 := by
  decide

/-- Sharpness witness for vertex connectivity of $Q_n$: `Q_n` is not `(n + 1)`-connected. -/
theorem not_isVertexConnected_hypercubeGraph_succ (n : ℕ) :
    ¬ (hypercubeGraph n).IsVertexConnected (n + 1) := by
  let _ : Nonempty (Fin n → Bool) := ⟨fun _ ↦ false⟩
  have hcast : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
  rw [← hcast, isVertexConnected_iff_le_vertexConnectivity (n + 1),
    vertexConnectivity_hypercubeGraph]
  exact_mod_cast Nat.not_succ_le_self n

end Witnesses

end SimpleGraph
