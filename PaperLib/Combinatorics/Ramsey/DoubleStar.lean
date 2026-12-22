module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Algebra.Order.Floor.Ring

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Tactic.Ring

/-!
# Multicolor Ramsey Numbers of Double Stars

Reusable Layer-3 theory for double-star containment and multicolor Ramsey numbers of double stars
`SimpleGraph.doubleStar n m` (`S(n, m)`), built on `PaperLib.Combinatorics.Caterpillar.Basic`,
`PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows`, and
`PaperLib.Combinatorics.EdgeColoring.Factorization`.

## Main declarations

- **Containment and avoidance criteria**:
  - `SimpleGraph.doubleStar_isContained_iff_exists_adj_degree_card_union`: exact degree-and-union
    characterization of `doubleStar n m ⊑ G`.
  - `SimpleGraph.card_union_neighborFinset_le_of_not_doubleStar`: neighborhood-union upper bound
    for `doubleStar n m`-free graphs.
  - `SimpleGraph.not_doubleStar_isContained_of_component_bound`: component-size and exterior-degree
    avoidance criterion for `doubleStar n m`.
  - `SimpleGraph.lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling`: lower-bound bridge from
    `doubleStar n m`-free `TopEdgeLabeling`s to `SimpleGraph.edgeRamseyNumber`.
- **Multipartite coloring lemma**:
  - `SimpleGraph.exists_multipartite_edgeLabeling_of_even`: for even `k ≥ 4` and even `s`, an
    explicit symmetric `k`-edge-coloring of the complete `k`-partite graph with parts of size `s`
    avoiding color `c` on part `c` with uniform color-`c` degree `s` outside part `c`.
- **Classical double-star multicolor Ramsey bounds**:
  - `SimpleGraph.ruotoloSong_lower_odd_le_edgeRamseyNumber_doubleStar`: odd-`k` lower bound
    `k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`.
  - `SimpleGraph.ruotoloSong_lower_even_le_edgeRamseyNumber_doubleStar`: even-`k` lower bound
    `max (k * n + 1) ((k - 1) * n + 2 * m + 2) ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`.
  - `SimpleGraph.edgeRamseyNumber_doubleStar_le_ruotoloSong`: Ruotolo–Song upper bound
    `edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) ≤ k * n + m + 2`.
  - `SimpleGraph.zhaoMaoZhou_lower_even_le_edgeRamseyNumber_doubleStar`: even-`k`, even-`n` lower
    bound `k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`.
  - `SimpleGraph.edgeRamseyNumber_doubleStar_eq_zhaoMaoZhou`: exact formula for even `k ≥ 4`,
    even `n`, and `1 ≤ m` under the Ruotolo–Song inequality.
- **Concrete `[Nontrivial]` witnesses**:
  - `SimpleGraph.doubleStar_one_one_isContained_pathGraph_four`,
    `SimpleGraph.not_doubleStar_one_one_isContained_top_fin_three`,
    `SimpleGraph.doubleStar_one_one_isContained_top_fin_four`,
    `SimpleGraph.not_doubleStar_two_one_isContained_top_fin_four`.

## References

* Deepak Bal, Louis DeBiasio, Ella Oren-Dahan, *On the multicolor Ramsey numbers of balanced
  double stars*, arXiv:2403.05677 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Double-Star Containment and Avoidance Criteria -/

section Containment

variable {V : Type*}

private lemma degree_le_of_copy {W : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : Copy H G) (w : W) : H.degree w ≤ G.degree (f w) := by
  classical
  have hsub : (H.neighborFinset w).image f ⊆ G.neighborFinset (f w) := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact (mem_neighborFinset G _ _).mpr (f.toHom.map_adj ((mem_neighborFinset H _ _).mp hx))
  calc
    H.degree w = (H.neighborFinset w).card := (card_neighborFinset_eq_degree H w).symm
    _ = ((H.neighborFinset w).image f).card := (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ (G.neighborFinset (f w)).card := Finset.card_le_card hsub
    _ = G.degree (f w) := card_neighborFinset_eq_degree G (f w)

/-- A finite simple graph `G` contains a copy of `doubleStar n m` if and only if it has an edge
`u ~ v` with `n + 1 ≤ G.degree u`, `m + 1 ≤ G.degree v`, and
`n + m + 2 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card`. -/
theorem doubleStar_isContained_iff_exists_adj_degree_card_union
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} :
    doubleStar n m ⊑ G ↔
      ∃ u v : V, G.Adj u v ∧ n + 1 ≤ G.degree u ∧ m + 1 ≤ G.degree v ∧
        n + m + 2 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl none), f (.inr none), f.toHom.map_adj (by simp),
      (degree_doubleStar_inl_none n m).symm ▸ degree_le_of_copy f (.inl none),
      (degree_doubleStar_inr_none n m).symm ▸ degree_le_of_copy f (.inr none), ?_⟩
    have hsub : Finset.univ.image (f : Option (Fin n) ⊕ Option (Fin m) → V) ⊆
        G.neighborFinset (f (.inl none)) ∪ G.neighborFinset (f (.inr none)) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, -, rfl⟩
      rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
      rcases x with (_ | i) | (_ | j)
      · exact Or.inr (f.toHom.map_adj (by simp))
      · exact Or.inl (f.toHom.map_adj (by simp))
      · exact Or.inl (f.toHom.map_adj (by simp))
      · exact Or.inr (f.toHom.map_adj (by simp))
    have hcard : n + m + 2 = (Finset.univ : Finset (Option (Fin n) ⊕ Option (Fin m))).card := by
      simp [Finset.card_univ, Fintype.card_sum, Fintype.card_option]; omega
    rw [hcard, ← Finset.card_image_of_injective _ f.injective]
    exact Finset.card_le_card hsub
  · rintro ⟨u, v, huv, hdu, hdv, hunion⟩
    set U : Finset V := (G.neighborFinset u).erase v
    set W : Finset V := (G.neighborFinset v).erase u
    have hU_card : n ≤ U.card := by
      have h : U.card = (G.neighborFinset u).card - 1 :=
        Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv)
      rw [card_neighborFinset_eq_degree G u] at h; omega
    have hW_card : m ≤ W.card := by
      have h : W.card = (G.neighborFinset v).card - 1 :=
        Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm)
      rw [card_neighborFinset_eq_degree G v] at h; omega
    have hu_not_U : u ∉ U := fun h ↦
      G.ne_of_adj ((mem_neighborFinset G u u).mp (Finset.mem_of_mem_erase h)) rfl
    have hv_not_U : v ∉ U := Finset.notMem_erase v _
    have hu_not_W : u ∉ W := Finset.notMem_erase u _
    have hv_not_W : v ∉ W := fun h ↦
      G.ne_of_adj ((mem_neighborFinset G v v).mp (Finset.mem_of_mem_erase h)) rfl
    have hUW_union : G.neighborFinset u ∪ G.neighborFinset v = insert u (insert v (U ∪ W)) := by
      ext x
      simp only [U, W, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro (hux | hvx)
        · by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · exact Or.inr (Or.inr (Or.inl ⟨hxv, hux⟩))
        · by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr (Or.inr (Or.inr ⟨hxu, hvx⟩))
      · rintro (rfl | rfl | ⟨-, hux⟩ | ⟨-, hvx⟩)
        exacts [Or.inr huv.symm, Or.inl huv, Or.inl hux, Or.inr hvx]
    have hUW_card : n + m ≤ (U ∪ W).card := by
      rw [hUW_union, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hunion
      · omega
      · simp [hv_not_U, hv_not_W]
      · simp [huv.ne, hu_not_U, hu_not_W]
    have hexB : ∃ B ⊆ W, B.card = m ∧ n ≤ (U \ B).card := by
      by_cases hWU : m ≤ (W \ U).card
      · obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hWU
        refine ⟨B, hBsub.trans Finset.sdiff_subset, hBcard, ?_⟩
        rw [Finset.sdiff_eq_self_of_disjoint (Disjoint.mono_right hBsub disjoint_sdiff_self_right)]
        exact hU_card
      · push Not at hWU
        have hrem : m - (W \ U).card ≤ (W ∩ U).card := by
          have := Finset.card_sdiff_add_card_inter W U; omega
        obtain ⟨B₂, hB₂sub, hB₂card⟩ := Finset.exists_subset_card_eq hrem
        refine ⟨(W \ U) ∪ B₂,
          Finset.union_subset Finset.sdiff_subset (hB₂sub.trans Finset.inter_subset_left), ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint (Disjoint.mono_right
            (hB₂sub.trans Finset.inter_subset_right) disjoint_sdiff_self_left)]; omega
        · have hUsub : U \ ((W \ U) ∪ B₂) = U \ B₂ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
          rw [hUsub, Finset.card_sdiff_of_subset (hB₂sub.trans Finset.inter_subset_right)]
          have hUW_eq : (U ∪ W).card = U.card + (W \ U).card := by
            rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
              Finset.union_sdiff_self_eq_union]
          omega
    obtain ⟨B, hBsub, hBcard, hUB_card⟩ := hexB
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hUB_card
    have hA_in_U : A ⊆ U := hAsub.trans Finset.sdiff_subset
    have hAB_disj : Disjoint A B := Disjoint.mono_left hAsub disjoint_sdiff_self_left
    let eA : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
    let φ : Option (Fin n) ⊕ Option (Fin m) → V
      | .inl none => u
      | .inl (some i) => (eA i).val
      | .inr none => v
      | .inr (some j) => (eB j).val
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
        simp only [φ] at hxy
      · rfl
      · exact absurd (hxy ▸ hA_in_U (eA i').property) hu_not_U
      · exact absurd hxy huv.ne
      · exact absurd (hxy ▸ hBsub (eB j').property) hu_not_W
      · exact absurd (hxy ▸ hA_in_U (eA i).property) hu_not_U
      · exact congrArg (Sum.inl ∘ some) (eA.injective (Subtype.ext hxy))
      · exact absurd (hxy ▸ hA_in_U (eA i).property) hv_not_U
      · exact absurd (hxy ▸ (eA i).property) (Finset.disjoint_left.mp hAB_disj.symm
          (eB j').property)
      · exact absurd hxy.symm huv.ne
      · exact absurd (hxy ▸ hA_in_U (eA i').property) hv_not_U
      · rfl
      · exact absurd (hxy ▸ hBsub (eB j').property) hv_not_W
      · exact absurd (hxy ▸ hBsub (eB j).property) hu_not_W
      · exact absurd (hxy ▸ (eB j).property) (Finset.disjoint_left.mp hAB_disj (eA i').property)
      · exact absurd (hxy ▸ hBsub (eB j).property) hv_not_W
      · exact congrArg (Sum.inr ∘ some) (eB.injective (Subtype.ext hxy))
    refine ⟨⟨⟨φ, fun {x y} hadj ↦ ?_⟩, hφ_inj⟩⟩
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j')
    · simp at hadj
    · exact (mem_neighborFinset G u _).mp (Finset.mem_of_mem_erase (hA_in_U (eA i').property))
    · exact huv
    · simp at hadj
    · exact ((mem_neighborFinset G u _).mp (Finset.mem_of_mem_erase (hA_in_U (eA i).property))).symm
    · simp at hadj
    · simp at hadj
    · simp at hadj
    · exact huv.symm
    · simp at hadj
    · simp at hadj
    · exact (mem_neighborFinset G v _).mp (Finset.mem_of_mem_erase (hBsub (eB j').property))
    · simp at hadj
    · simp at hadj
    · exact ((mem_neighborFinset G v _).mp (Finset.mem_of_mem_erase (hBsub (eB j).property))).symm
    · simp at hadj

/-- In a `doubleStar n m`-free finite graph `G`, every edge `u ~ v` with `n + 1 ≤ G.degree u` and
`m + 1 ≤ G.degree v` satisfies `(G.neighborFinset u ∪ G.neighborFinset v).card ≤ n + m + 1`. -/
theorem card_union_neighborFinset_le_of_not_doubleStar
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ}
    (hfree : ¬ (doubleStar n m ⊑ G)) {u v : V} (huv : G.Adj u v)
    (hdu : n + 1 ≤ G.degree u) (hdv : m + 1 ≤ G.degree v) :
    (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n + m + 1 := by
  by_contra hlt
  push Not at hlt
  exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
    ⟨u, v, huv, hdu, hdv, hlt⟩)

/-- Component-size and exterior-degree avoidance criterion for `doubleStar n m`: if `D` is a union
of connected components of `G` (no edges leave `D`) with `D.card ≤ n + m + 1`, and every vertex
outside `D` has degree at most `n`, then `G` contains no copy of `doubleStar n m`. -/
theorem not_doubleStar_isContained_of_component_bound
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ}
    (D : Finset V) (hclosed : ∀ u ∈ D, ∀ v ∉ D, ¬ G.Adj u v)
    (hD : D.card ≤ n + m + 1) (hout : ∀ v ∉ D, G.degree v ≤ n) :
    ¬ (doubleStar n m ⊑ G) := by
  classical
  intro hcopy
  obtain ⟨u, v, huv, hdu, -, hunion⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  by_cases hu : u ∈ D
  · have hv : v ∈ D := by
      by_contra hv'
      exact hclosed u hu v hv' huv
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ D := by
      intro w hw
      rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at hw
      by_contra hw'
      exact hw.elim (hclosed u hu w hw') (hclosed v hv w hw')
    have := Finset.card_le_card hsub
    omega
  · have := hout u hu
    omega

/-- Lower-bound bridge for multicolor double-star Ramsey numbers: any `doubleStar n m`-free
`k`-edge-labeling on a finite vertex type of cardinality `N` certifies
`N < edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`. -/
theorem lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling
    [Fintype V] {k n m N : ℕ} (hcard : Fintype.card V = N)
    (C : TopEdgeLabeling V (Fin k)) (hfree : ∀ c : Fin k, ¬ (doubleStar n m ⊑ C.labelGraph c)) :
    N < edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) := by
  by_contra hle
  push Not at hle
  have hram : (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin k ↦ doubleStar n m) :=
    edgeRamseyNumber_le_iff.mp hle
  let e : Fin N ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let C' : TopEdgeLabeling (Fin N) (Fin k) := C.pullback e.toEmbedding
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hram C'
  have hle_c : C'.labelGraph c ⊑ C.labelGraph c :=
    Copy.isContained_labelGraph_pullback
      ⟨⟨e, fun {x y} hxy ↦ by simpa [top_adj] using e.injective.ne hxy⟩, e.injective⟩ C c
  exact hfree c (hc.trans hle_c)

end Containment

/-! ### 2. Even-Order Multipartite Edge Coloring -/

section Multipartite

private lemma zmod_odd_two_mul_half {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (2 : ZMod (k - 1)) * ((k / 2 : ℕ) : ZMod (k - 1)) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv]
  have hnat : 2 * r = (r + r - 1) + 1 := by omega
  have hcast : ((2 * r : ℕ) : ZMod (r + r - 1)) = (((r + r - 1) + 1 : ℕ) : ZMod (r + r - 1)) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  rw [ZMod.natCast_self, zero_add] at hcast
  exact hcast

private lemma zmod_odd_cancel_two {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) {a b : ZMod (k - 1)}
    (h : (2 : ZMod (k - 1)) * a = 2 * b) : a = b := by
  have hhalf := zmod_odd_two_mul_half hk hk4
  calc
    a = 1 * a := (one_mul a).symm
    _ = ((k / 2 : ℕ) : ZMod (k - 1)) * (2 * a) := by
      rw [← mul_assoc, mul_comm _ (2 : ZMod (k - 1)), hhalf]
    _ = ((k / 2 : ℕ) : ZMod (k - 1)) * (2 * b) := by rw [h]
    _ = 1 * b := by rw [← mul_assoc, mul_comm _ (2 : ZMod (k - 1)), hhalf]
    _ = b := one_mul b

private lemma zmod_odd_one_ne_zero {k : ℕ} (hk4 : 4 ≤ k) : (1 : ZMod (k - 1)) ≠ 0 := by
  have : Fact (1 < k - 1) := ⟨by omega⟩
  exact one_ne_zero

private lemma zmod_odd_two_ne_zero {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (2 : ZMod (k - 1)) ≠ 0 := fun h ↦ by
  have := zmod_odd_two_mul_half hk hk4
  rw [h, zero_mul] at this
  exact zmod_odd_one_ne_zero hk4 this.symm

private lemma zmod_odd_four_ne_zero {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (4 : ZMod (k - 1)) ≠ 0 := fun h ↦
  zmod_odd_two_ne_zero hk hk4 (zmod_odd_cancel_two hk hk4 (by linear_combination h))

private def bulkCol {k s : ℕ} (p q : Option (ZMod (k - 1)) × Fin s) : Option (ZMod (k - 1)) :=
  let h : ZMod (k - 1) := ((k / 2 : ℕ) : ZMod (k - 1))
  let sameHalf : Bool := decide (p.2.val < s / 2 ↔ q.2.val < s / 2)
  match p.1, q.1 with
  | none, none => none
  | none, some b => if sameHalf then some (b + 1) else some (b - 1)
  | some a, none => if sameHalf then some (a + 1) else some (a - 1)
  | some a, some b =>
    if b - a = 2 ∨ a - b = 2 then
      if sameHalf then none else some (h * (a + b))
    else
      some (h * (a + b))

private lemma bulkCol_symm {k s : ℕ} (p q : Option (ZMod (k - 1)) × Fin s) :
    bulkCol (k := k) p q = bulkCol (k := k) q p := by
  rcases p with ⟨a, x⟩; rcases q with ⟨b, y⟩
  have hsh : decide (x.val < s / 2 ↔ y.val < s / 2) = decide (y.val < s / 2 ↔ x.val < s / 2) := by
    simp [iff_comm]
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [bulkCol, hsh]
  have hor : (b - a = 2 ∨ a - b = 2) ↔ (a - b = 2 ∨ b - a = 2) := or_comm
  simp only [hor, add_comm a b]

private lemma bulkCol_ne_parts {k s : ℕ} (hk : Even k) (hk4 : 4 ≤ k)
    {a b : Option (ZMod (k - 1))} (hab : a ≠ b) (x y : Fin s) :
    bulkCol (k := k) (a, x) (b, y) ≠ a ∧ bulkCol (k := k) (a, x) (b, y) ≠ b := by
  have hhalf := zmod_odd_two_mul_half hk hk4
  have h1ne := zmod_odd_one_ne_zero hk4
  rcases a with _ | a <;> rcases b with _ | b
  · exact absurd rfl hab
  · simp only [bulkCol]; split_ifs <;>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and]
    · intro h; exact h1ne (by linear_combination h)
    · intro h; exact h1ne (by linear_combination -h)
  · simp only [bulkCol]; split_ifs <;>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, and_true]
    · intro h; exact h1ne (by linear_combination h)
    · intro h; exact h1ne (by linear_combination -h)
  · have hab' : a ≠ b := fun h ↦ hab (congrArg some h)
    have hmid_ne_a : ((k / 2 : ℕ) : ZMod (k - 1)) * (a + b) ≠ a := fun h ↦ by
      have h2 := congrArg (2 * ·) h
      rw [← mul_assoc, hhalf, one_mul] at h2
      exact hab' (by linear_combination -h2)
    have hmid_ne_b : ((k / 2 : ℕ) : ZMod (k - 1)) * (a + b) ≠ b := fun h ↦ by
      have h2 := congrArg (2 * ·) h
      rw [← mul_assoc, hhalf, one_mul] at h2
      exact hab' (by linear_combination h2)
    simp only [bulkCol]; split_ifs <;> simp [hmid_ne_a, hmid_ne_b]

private lemma card_fin_half_iff {s : ℕ} (hs : Even s) (x : Fin s) :
    (Finset.univ.filter fun y : Fin s ↦ (x.val < s / 2 ↔ y.val < s / 2)).card = s / 2 ∧
    (Finset.univ.filter fun y : Fin s ↦ ¬ (x.val < s / 2 ↔ y.val < s / 2)).card = s / 2 := by
  obtain ⟨t, rfl⟩ := hs
  have ht : (t + t) / 2 = t := by omega
  have hlt : (Finset.univ.filter fun y : Fin (t + t) ↦ y.val < t).card = t := by
    have hbij : (Finset.univ.filter fun y : Fin (t + t) ↦ y.val < t) =
        Finset.univ.image (Fin.castAdd t) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hy ↦ ⟨⟨y.val, hy⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective t t), Finset.card_fin]
  have hge : (Finset.univ.filter fun y : Fin (t + t) ↦ t ≤ y.val).card = t := by
    have hbij : (Finset.univ.filter fun y : Fin (t + t) ↦ t ≤ y.val) =
        Finset.univ.image (Fin.natAdd t) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hy ↦ ⟨⟨y.val - t, by omega⟩, Fin.ext (by simp; omega)⟩,
        fun ⟨z, hz⟩ ↦ by rw [← hz]; simp⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.natAdd_injective t t), Finset.card_fin]
  rw [ht]
  by_cases hx : x.val < t <;> simp [hx, hlt, hge]

private lemma card_filter_two_parts {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {s : ℕ}
    (hs : Even s) {b₁ b₂ : Ω} (hb : b₁ ≠ b₂) (P₁ P₂ : Fin s → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    (h1 : (Finset.univ.filter P₁).card = s / 2)
    (h2 : (Finset.univ.filter P₂).card = s / 2) :
    (Finset.univ.filter fun p : Ω × Fin s ↦
      (p.1 = b₁ ∧ P₁ p.2) ∨ (p.1 = b₂ ∧ P₂ p.2)).card = s := by
  obtain ⟨t, ht⟩ := hs
  have hst : s / 2 + s / 2 = s := by omega
  have heq : (Finset.univ.filter fun p : Ω × Fin s ↦
        (p.1 = b₁ ∧ P₁ p.2) ∨ (p.1 = b₂ ∧ P₂ p.2)) =
      ((Finset.univ.filter P₁).image (fun y ↦ (b₁, y))) ∪
      ((Finset.univ.filter P₂).image (fun y ↦ (b₂, y))) := by
    ext ⟨b, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨y, h2, h1.symm, rfl⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨y, h2, h1.symm, rfl⟩),
      fun h ↦ h.elim (fun ⟨_, hz, h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2 ▸ hz⟩)
        (fun ⟨_, hz, h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2 ▸ hz⟩)⟩
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), h1, h2, hst]
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact hb (Prod.mk.inj h).1.symm

private lemma card_filter_one_part {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {s : ℕ} (b : Ω) :
    (Finset.univ.filter fun p : Ω × Fin s ↦ p.1 = b).card = s := by
  have heq : (Finset.univ.filter fun p : Ω × Fin s ↦ p.1 = b) =
      (Finset.univ : Finset (Fin s)).image (fun y ↦ (b, y)) := by ext ⟨b', y⟩; simp [eq_comm]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]

private lemma bulkCol_degree {k s : ℕ} [NeZero (k - 1)] (hk : Even k) (hk4 : 4 ≤ k) (hs : Even s)
    (c a : Option (ZMod (k - 1))) (x : Fin s) (hac : a ≠ c) :
    (Finset.univ.filter fun p : Option (ZMod (k - 1)) × Fin s ↦
      p.1 ≠ a ∧ bulkCol (k := k) (a, x) p = c).card = s := by
  have hhalf := zmod_odd_two_mul_half hk hk4
  have h2ne := zmod_odd_two_ne_zero hk hk4
  have h4ne := zmod_odd_four_ne_zero hk hk4
  have ⟨hT, hF⟩ := card_fin_half_iff hs x
  have htwo := fun (b₁ b₂ : Option (ZMod (k - 1))) (hb : b₁ ≠ b₂) (P₁ P₂ : Fin s → Prop)
      [DecidablePred P₁] [DecidablePred P₂] h1 h2 ↦
    card_filter_two_parts (Ω := Option (ZMod (k - 1))) hs hb P₁ P₂ h1 h2
  have hone := fun b ↦ card_filter_one_part (Ω := Option (ZMod (k - 1))) (s := s) b
  rcases a with _ | a <;> rcases c with _ | c
  · exact absurd rfl hac
  · have hbne : (some (c - 1) : Option (ZMod (k - 1))) ≠ some (c + 1) := fun h ↦
      h2ne (by linear_combination -(Option.some.inj h))
    convert htwo (some (c - 1)) (some (c + 1)) hbne
      (fun y ↦ x.val < s / 2 ↔ y.val < s / 2)
      (fun y ↦ ¬ (x.val < s / 2 ↔ y.val < s / 2)) hT hF using 2
    ext ⟨b, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases b with _ | b
    · simp [bulkCol]
    · simp only [bulkCol, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq]
      by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
      · simp only [hsh, decide_true, ↓reduceIte, Option.some.injEq, and_true, not_true_eq_false,
          and_false, or_false]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, and_false,
          not_false_eq_true, and_true, false_or]
        exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · have hbne : (some (a + 2) : Option (ZMod (k - 1))) ≠ some (a - 2) := fun h ↦
      h4ne (by linear_combination Option.some.inj h)
    convert htwo (some (a + 2)) (some (a - 2)) hbne
      (fun y ↦ x.val < s / 2 ↔ y.val < s / 2)
      (fun y ↦ x.val < s / 2 ↔ y.val < s / 2) hT hT using 2
    ext ⟨b, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases b with _ | b
    · simp only [bulkCol, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and, or_self,
        iff_false]; split_ifs <;> simp
    · simp only [bulkCol, ne_eq, Option.some.injEq]
      by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
      · simp only [hsh, decide_true, ↓reduceIte, and_true]
        split_ifs with hdiff
        · exact ⟨fun _ ↦ hdiff.elim (fun h1 ↦ Or.inl (by linear_combination h1))
              (fun h2 ↦ Or.inr (by linear_combination -h2)),
            fun h ↦ ⟨h.elim (fun h1 h' ↦ h2ne (by linear_combination h' - h1))
              (fun h2 h' ↦ h2ne (by linear_combination h2 - h')), rfl⟩⟩
        · simp only [and_false, false_iff, not_or]
          exact ⟨fun h ↦ hdiff (Or.inl (by linear_combination h)),
            fun h ↦ hdiff (Or.inr (by linear_combination -h))⟩
      · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, and_false, or_self, iff_false,
          not_and]; intro _; split_ifs <;> simp
  · have hac' : a ≠ c := fun h ↦ hac (congrArg some h)
    have hmid_eq : ∀ b : ZMod (k - 1),
        ((k / 2 : ℕ) : ZMod (k - 1)) * (a + b) = c ↔ b = 2 * c - a := fun b ↦
      ⟨fun h ↦ by
        have h2 := congrArg (2 * ·) h
        rw [← mul_assoc, hhalf, one_mul] at h2; linear_combination h2,
      fun h ↦ by
        rw [h]; have h2 : a + (2 * c - a) = 2 * c := by ring
        rw [h2, ← mul_assoc, mul_comm _ (2 : ZMod (k - 1)), hhalf, one_mul]⟩
    have hb_ne_a : 2 * c - a ≠ a := fun h ↦
      hac' (zmod_odd_cancel_two hk hk4 (by linear_combination h)).symm
    by_cases hca : c = a + 1
    · subst hca
      have h2ca : 2 * (a + 1) - a = a + 2 := by ring
      convert htwo none (some (a + 2)) (by simp)
        (fun y ↦ x.val < s / 2 ↔ y.val < s / 2)
        (fun y ↦ ¬ (x.val < s / 2 ↔ y.val < s / 2)) hT hF using 2
      ext ⟨b, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases b with _ | b
      · simp only [bulkCol, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and, or_false]
        by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
        · simp [hsh]
        · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            iff_false]
          intro h; exact h2ne (by linear_combination -h)
      · simp only [bulkCol, ne_eq, Option.some.injEq, reduceCtorEq, false_and, false_or]
        by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
        · simp only [hsh, decide_true, ↓reduceIte, not_true_eq_false, and_false, iff_false, not_and]
          intro _; split_ifs with hdiff
          · simp
          · rw [Option.some.injEq, hmid_eq, h2ca]
            intro h; exact hdiff (Or.inl (by linear_combination h))
        · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, and_true]
          have hif : (if b - a = 2 ∨ a - b = 2 then
              some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b))
            else some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b))) =
              some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b)) := by split_ifs <;> rfl
          rw [hif, Option.some.injEq, hmid_eq, h2ca]
          exact ⟨fun h ↦ h.2, fun h ↦
            ⟨by rw [h]; intro h'; exact h2ne (by linear_combination h'), h⟩⟩
    · by_cases hca' : c = a - 1
      · subst hca'
        have h2ca : 2 * (a - 1) - a = a - 2 := by ring
        convert htwo none (some (a - 2)) (by simp)
          (fun y ↦ ¬ (x.val < s / 2 ↔ y.val < s / 2))
          (fun y ↦ ¬ (x.val < s / 2 ↔ y.val < s / 2)) hF hF using 2
        ext ⟨b, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases b with _ | b
        · simp only [bulkCol, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and, or_false]
          by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
          · simp only [hsh, decide_true, ↓reduceIte, Option.some.injEq, not_true_eq_false,
              iff_false]
            intro h; exact h2ne (by linear_combination h)
          · simp [hsh]
        · simp only [bulkCol, ne_eq, Option.some.injEq, reduceCtorEq, false_and, false_or]
          by_cases hsh : x.val < s / 2 ↔ y.val < s / 2
          · simp only [hsh, decide_true, ↓reduceIte, not_true_eq_false, and_false, iff_false,
              not_and]
            intro _; split_ifs with hdiff
            · simp
            · rw [Option.some.injEq, hmid_eq, h2ca]
              intro h; exact hdiff (Or.inr (by linear_combination -h))
          · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
              and_true]
            have hif : (if b - a = 2 ∨ a - b = 2 then
                some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b))
              else some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b))) =
                some (((k / 2 : ℕ) : ZMod (k - 1)) * (a + b)) := by split_ifs <;> rfl
            rw [hif, Option.some.injEq, hmid_eq, h2ca]
            exact ⟨fun h ↦ h.2,
              fun h ↦ ⟨by rw [h]; intro h'; exact h2ne (by linear_combination -h'), h⟩⟩
      · have hnot2 : ¬ ((2 * c - a) - a = 2 ∨ a - (2 * c - a) = 2) := by
          rintro (h1 | h2)
          · exact hca (zmod_odd_cancel_two hk hk4 (by linear_combination h1))
          · exact hca' (zmod_odd_cancel_two hk hk4 (by linear_combination -h2))
        convert hone (some (2 * c - a)) using 2
        ext ⟨b, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases b with _ | b
        · simp only [bulkCol, ne_eq, reduceCtorEq, not_false_eq_true, true_and, iff_false]
          split_ifs <;> simp only [Option.some.injEq]
          · exact fun h ↦ hca h.symm
          · exact fun h ↦ hca' h.symm
        · simp only [bulkCol, ne_eq, Option.some.injEq]
          constructor
          · rintro ⟨-, hcol⟩
            by_cases hdiff : b - a = 2 ∨ a - b = 2
            · simp only [hdiff, ↓reduceIte] at hcol
              by_cases hsh : decide (x.val < s / 2 ↔ y.val < s / 2) = true
              · simp [hsh] at hcol
              · simp only [hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcol
                exact (hmid_eq b).mp hcol
            · simp only [hdiff, ↓reduceIte, Option.some.injEq] at hcol
              exact (hmid_eq b).mp hcol
          · rintro rfl
            refine ⟨hb_ne_a, ?_⟩
            simp only [hnot2, ↓reduceIte, Option.some.injEq, hmid_eq]

/-- **Zhao–Mao–Zhou multipartite coloring lemma**: for even `k ≥ 4`, even `s`, and any finite
color/part index type `Ω` of cardinality `k`, there exists a symmetric `Ω`-coloring of the edges
between distinct parts of `Ω × Fin s` such that no edge of color `c` meets part `c`, and every
vertex `(a, x)` with `a ≠ c` has exactly `s` neighbors of color `c` in other parts. -/
theorem exists_multipartite_edgeLabeling_of_even {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {k s : ℕ} (hΩ : Fintype.card Ω = k) (hk : Even k) (hk4 : 4 ≤ k) (hs : Even s) :
    ∃ col : (Ω × Fin s) → (Ω × Fin s) → Ω,
      (∀ p q, col p q = col q p) ∧
      (∀ a x b y, a ≠ b → col (a, x) (b, y) ≠ a ∧ col (a, x) (b, y) ≠ b) ∧
      (∀ c a x, a ≠ c →
        (Finset.univ.filter fun p : Ω × Fin s ↦ p.1 ≠ a ∧ col (a, x) p = c).card = s) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  have hcard₀ : Fintype.card (Option (ZMod (k - 1))) = Fintype.card Ω := by
    rw [hΩ, Fintype.card_option, ZMod.card]; omega
  let e : Ω ≃ Option (ZMod (k - 1)) := (Fintype.equivOfCardEq hcard₀).symm
  let col : (Ω × Fin s) → (Ω × Fin s) → Ω :=
    fun p q ↦ e.symm (bulkCol (k := k) (e p.1, p.2) (e q.1, q.2))
  refine ⟨col, fun p q ↦ congrArg e.symm (bulkCol_symm (e p.1, p.2) (e q.1, q.2)),
    fun a x b y hab ↦ ?_, fun c a x hac ↦ ?_⟩
  · have ⟨h1, h2⟩ := bulkCol_ne_parts hk hk4 (e.injective.ne hab) x y
    exact ⟨fun h ↦ h1 (by simpa [col] using congrArg e h),
      fun h ↦ h2 (by simpa [col] using congrArg e h)⟩
  · have hdeg := bulkCol_degree hk hk4 hs (e c) (e a) x (e.injective.ne hac)
    let eProd : (Ω × Fin s) ≃ (Option (ZMod (k - 1)) × Fin s) := Equiv.prodCongr e (Equiv.refl _)
    have hcard_eq :
        (Finset.univ.filter fun p : Ω × Fin s ↦ p.1 ≠ a ∧ col (a, x) p = c).card =
        (Finset.univ.filter fun q : Option (ZMod (k - 1)) × Fin s ↦
          q.1 ≠ e a ∧ bulkCol (k := k) (e a, x) q = e c).card := by
      refine Finset.card_bij (fun p _ ↦ eProd p) ?_ (fun _ _ _ _ h ↦ eProd.injective h) ?_
      · rintro ⟨b, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eProd, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply] at hp ⊢
        exact ⟨e.injective.ne hp.1, by simpa [col] using congrArg e hp.2⟩
      · rintro ⟨b, y⟩ hq
        refine ⟨eProd.symm (b, y), ?_, eProd.apply_symm_apply (b, y)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eProd, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, col] at hq ⊢
        exact ⟨fun h ↦ hq.1 (by simpa using congrArg e h), by simpa using congrArg e.symm hq.2⟩
    rw [hcard_eq, hdeg]

end Multipartite

/-! ### 3. Classical Multicolor Double-Star Ramsey Bounds -/

section ClassicalBounds

private lemma zmod_odd_two_mul_half' {k : ℕ} (hk : Odd k) :
    (2 : ZMod k) * (((k + 1) / 2 : ℕ) : ZMod k) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [hdiv]
  have h1 : (2 : ZMod (2 * r + 1)) * ((r + 1 : ℕ) : ZMod (2 * r + 1)) =
      (((2 * r + 1) + 1 : ℕ) : ZMod (2 * r + 1)) := by
    push_cast; ring
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private def oddRuotoloSongColoring (k n m : ℕ) :
    TopEdgeLabeling (Fin (m + 1) ⊕ (ZMod k × Fin n)) (ZMod k) :=
  let h : ZMod k := (((k + 1) / 2 : ℕ) : ZMod k)
  let f : (Fin (m + 1) ⊕ (ZMod k × Fin n)) → (Fin (m + 1) ⊕ (ZMod k × Fin n)) → ZMod k
    | .inl _, .inl _ => 0
    | .inl _, .inr (j, _) => j
    | .inr (i, _), .inl _ => i
    | .inr (i, _), .inr (j, _) => if i = j then i else h * (i + j)
  EdgeLabeling.mk (fun x y _ ↦ f x y) (by
    intro x y _
    rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩ <;> simp only [f]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij, add_comm])

private lemma oddRuotoloSongColoring_not_doubleStar {k n m : ℕ} (hk : Odd k) (c : ZMod k) :
    ¬ (doubleStar n m ⊑ (oddRuotoloSongColoring k n m).labelGraph c) := by
  classical
  have : NeZero k := ⟨by obtain ⟨r, rfl⟩ := hk; omega⟩
  have hhalf := zmod_odd_two_mul_half' hk
  let C := oddRuotoloSongColoring k n m
  let G := C.labelGraph c
  let D : Finset (Fin (m + 1) ⊕ (ZMod k × Fin n)) :=
    (Finset.univ.image Sum.inl) ∪ (Finset.univ.image fun x : Fin n ↦ Sum.inr (c, x))
  have hD_card : D.card ≤ n + m + 1 := by
    have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin (m + 1) → _))
        (Finset.univ.image fun x : Fin n ↦ (Sum.inr (c, x) : Fin (m + 1) ⊕ _)) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, h⟩; cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
      Finset.card_fin, Finset.card_fin]; omega
  have hmemD : ∀ v : Fin (m + 1) ⊕ (ZMod k × Fin n),
      v ∈ D ↔ (∃ a, v = .inl a) ∨ (∃ x, v = .inr (c, x)) := fun v ↦ by
    simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, ha.symm⟩) (fun ⟨x, hx⟩ ↦ Or.inr ⟨x, hx.symm⟩),
      fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, ha.symm⟩) (fun ⟨x, hx⟩ ↦ Or.inr ⟨x, hx.symm⟩)⟩
  refine not_doubleStar_isContained_of_component_bound D ?_ hD_card ?_
  · intro u hu v hv huv
    obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
    rcases v with b | ⟨j, y⟩
    · exact hv ((hmemD _).mpr (Or.inl ⟨b, rfl⟩))
    · have hjc : j ≠ c := fun h ↦ hv ((hmemD _).mpr (Or.inr ⟨y, h ▸ rfl⟩))
      rcases (hmemD u).mp hu with ⟨a, rfl⟩ | ⟨x, rfl⟩
      · exact hjc (by simpa [C, oddRuotoloSongColoring, EdgeLabeling.get_mk] using hcol)
      · have hcol' : (((k + 1) / 2 : ℕ) : ZMod k) * (c + j) = c := by
          simpa [C, oddRuotoloSongColoring, EdgeLabeling.get_mk, hjc.symm] using hcol
        have h2 := congrArg (2 * ·) hcol'
        rw [← mul_assoc, hhalf, one_mul] at h2
        exact hjc (by linear_combination h2)
  · intro v hv
    rcases v with b | ⟨i, x⟩
    · exact absurd ((hmemD _).mpr (Or.inl ⟨b, rfl⟩)) hv
    · have hic : i ≠ c := fun h ↦ hv ((hmemD _).mpr (Or.inr ⟨x, h ▸ rfl⟩))
      have hsub : G.neighborFinset (.inr (i, x)) ⊆
          Finset.univ.image (fun y : Fin n ↦ (Sum.inr (2 * c - i, y) : Fin (m + 1) ⊕ _)) := by
        intro w hw
        obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp
          ((mem_neighborFinset G _ _).mp hw)
        rcases w with a | ⟨j, y⟩
        · exact absurd (by simpa [C, oddRuotoloSongColoring, EdgeLabeling.get_mk] using hcol) hic
        · by_cases hij : i = j
          · subst hij
            exact absurd (by simpa [C, oddRuotoloSongColoring, EdgeLabeling.get_mk] using hcol) hic
          · have hcol' : (((k + 1) / 2 : ℕ) : ZMod k) * (i + j) = c := by
              simpa [C, oddRuotoloSongColoring, EdgeLabeling.get_mk, hij] using hcol
            have h2 := congrArg (2 * ·) hcol'
            rw [← mul_assoc, hhalf, one_mul] at h2
            have hj : j = 2 * c - i := by linear_combination h2
            subst hj
            exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      calc
        G.degree (.inr (i, x)) = (G.neighborFinset (.inr (i, x))).card :=
          (card_neighborFinset_eq_degree G _).symm
        _ ≤ (Finset.univ.image fun y : Fin n ↦
            (Sum.inr (2 * c - i, y) : Fin (m + 1) ⊕ _)).card := Finset.card_le_card hsub
        _ = n := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
            Finset.card_fin]

/-- **Ruotolo–Song lower bound for odd `k`**: for odd `k` and any `n m : ℕ`,
`k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`. -/
theorem ruotoloSong_lower_odd_le_edgeRamseyNumber_doubleStar {k n m : ℕ}
    (hk : Odd k) :
    k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) := by
  have : NeZero k := ⟨by obtain ⟨r, rfl⟩ := hk; omega⟩
  let eCol : ZMod k ≃ Fin k := (ZMod.finEquiv k).symm.toEquiv
  let C : TopEdgeLabeling (Fin (m + 1) ⊕ (ZMod k × Fin n)) (Fin k) :=
    (oddRuotoloSongColoring k n m).compRight eCol
  have hcard : Fintype.card (Fin (m + 1) ⊕ (ZMod k × Fin n)) = k * n + m + 1 := by
    simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]; ring
  have hlt := lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling hcard C fun c ↦ by
    have hlg : C.labelGraph c = (oddRuotoloSongColoring k n m).labelGraph (eCol.symm c) := by
      simpa [C] using (oddRuotoloSongColoring k n m).labelGraph_compRight_of_injective
        eCol.injective (eCol.symm c)
    rw [hlg]
    exact oddRuotoloSongColoring_not_doubleStar hk (eCol.symm c)
  omega

private lemma ruotoloSong_lower_even_part1 {k n m : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    k * n + 1 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) := by
  classical
  obtain ⟨r, rfl⟩ := hk
  set s : ℕ := r - 1
  have hfact := isKFactorization_top_option_zmod s
  have hex : ∀ {a b : Option (ZMod (2 * s + 1))}, a ≠ b →
      ∃ i : ZMod (2 * s + 1), (roundRobinFactor s i).Adj a b := fun hab ↦
    iSup_adj.mp (hfact.iSup_eq.symm ▸ hab :
      (⨆ i : ZMod (2 * s + 1), roundRobinFactor s i).Adj _ _)
  let colPart : Option (ZMod (2 * s + 1)) → Option (ZMod (2 * s + 1)) →
      Option (ZMod (2 * s + 1)) := fun a b ↦
    if h : a = b then none else some (Classical.choose (hex h))
  have hcolPart_spec : ∀ {a b : Option (ZMod (2 * s + 1))} (hab : a ≠ b) (i : ZMod (2 * s + 1)),
      colPart a b = some i ↔ roundRobinPartner s i a = b := by
    intro a b hab i
    have hspec : (roundRobinFactor s (Classical.choose (hex hab))).Adj a b :=
      Classical.choose_spec (hex hab)
    have hcol : colPart a b = some (Classical.choose (hex hab)) := by
      simp [colPart, hab]
    rw [hcol, Option.some.injEq]
    constructor
    · rintro rfl
      exact (roundRobinFactor_adj s _ a b).mp hspec
    · intro hi
      by_contra hne
      exact (disjoint_left.mp (hfact.2.1 hne)) a b hspec ((roundRobinFactor_adj s i a b).mpr hi)
  have hcolPart_symm : ∀ a b, colPart a b = colPart b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      cases h : colPart a b with
      | none => simp [colPart, hab] at h
      | some i =>
        symm; rw [hcolPart_spec hba i, ← (hcolPart_spec hab i).mp h]
        exact (isOneFactor_top_roundRobinPartner s i).apply_apply a
  let C₀ : TopEdgeLabeling (Option (ZMod (2 * s + 1)) × Fin n) (Option (ZMod (2 * s + 1))) :=
    EdgeLabeling.mk (fun p q _ ↦ colPart p.1 q.1) (fun p q _ ↦ hcolPart_symm q.1 p.1)
  have hcard_col : Fintype.card (Option (ZMod (2 * s + 1))) = r + r := by
    rw [Fintype.card_option, ZMod.card]; omega
  let eCol : Option (ZMod (2 * s + 1)) ≃ Fin (r + r) := Fintype.equivFinOfCardEq hcard_col
  let C : TopEdgeLabeling (Option (ZMod (2 * s + 1)) × Fin n) (Fin (r + r)) := C₀.compRight eCol
  have hcard_V : Fintype.card (Option (ZMod (2 * s + 1)) × Fin n) = (r + r) * n := by
    rw [Fintype.card_prod, hcard_col, Fintype.card_fin]
  have hlt := lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling (n := n) (m := m) hcard_V C
    fun c ↦ by
    have hlg : C.labelGraph c = C₀.labelGraph (eCol.symm c) := by
      simpa [C] using C₀.labelGraph_compRight_of_injective eCol.injective (eCol.symm c)
    rw [hlg]
    refine not_doubleStar_isContained_of_component_bound ∅ (by simp) (by simp) fun ⟨a, x⟩ _ ↦ ?_
    cases hc : eCol.symm c with
    | none =>
      have hsub : (C₀.labelGraph none).neighborFinset (a, x) ⊆
          Finset.univ.image (fun y : Fin n ↦ (a, y)) := by
        intro w hw
        obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp
          ((mem_neighborFinset (C₀.labelGraph none) _ _).mp hw)
        have hcol' : colPart a w.1 = none := by simpa [C₀, EdgeLabeling.get_mk] using hcol
        have haw : a = w.1 := by by_contra hne; simp [colPart, hne] at hcol'
        exact Finset.mem_image.mpr ⟨w.2, Finset.mem_univ _, Prod.ext haw rfl⟩
      calc
        (C₀.labelGraph none).degree (a, x) = ((C₀.labelGraph none).neighborFinset (a, x)).card :=
          (card_neighborFinset_eq_degree _ _).symm
        _ ≤ (Finset.univ.image fun y : Fin n ↦ (a, y)).card := Finset.card_le_card hsub
        _ = n := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
    | some i =>
      have hsub : (C₀.labelGraph (some i)).neighborFinset (a, x) ⊆
          Finset.univ.image (fun y : Fin n ↦ (roundRobinPartner s i a, y)) := by
        intro w hw
        obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp
          ((mem_neighborFinset (C₀.labelGraph (some i)) _ _).mp hw)
        have hcol' : colPart a w.1 = some i := by simpa [C₀, EdgeLabeling.get_mk] using hcol
        have haw : a ≠ w.1 := fun h ↦ by simp [colPart, h] at hcol'
        exact Finset.mem_image.mpr
          ⟨w.2, Finset.mem_univ _, Prod.ext ((hcolPart_spec haw i).mp hcol') rfl⟩
      calc
        (C₀.labelGraph (some i)).degree (a, x) =
            ((C₀.labelGraph (some i)).neighborFinset (a, x)).card :=
          (card_neighborFinset_eq_degree _ _).symm
        _ ≤ (Finset.univ.image fun y : Fin n ↦ (roundRobinPartner s i a, y)).card :=
          Finset.card_le_card hsub
        _ = n := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
  omega

private lemma ruotoloSong_lower_even_part2 {k n m : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hmn : m ≤ n) :
    (k - 1) * n + 2 * m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) := by
  classical
  have hk1_odd : Odd (k - 1) := by obtain ⟨r, rfl⟩ := hk; exact ⟨r - 1, by omega⟩
  have : NeZero (k - 1) := ⟨by omega⟩
  let A := Fin (m + 1) ⊕ (ZMod (k - 1) × Fin n)
  let C_odd : TopEdgeLabeling A (ZMod (k - 1)) := oddRuotoloSongColoring (k - 1) n m
  let C₀ : TopEdgeLabeling (Fin m ⊕ A) (Option (ZMod (k - 1))) :=
    EdgeLabeling.mk (fun x y hxy ↦
      match x, y with
      | .inl _, .inl _ => some 0
      | .inl _, .inr _ => none
      | .inr _, .inl _ => none
      | .inr a, .inr b => some (C_odd.get a b (fun h ↦ hxy (congrArg Sum.inr h))))
      (by
        intro x y hxy
        rcases x with a | a <;> rcases y with b | b <;> simp only []
        exact congrArg some (C_odd.get_comm a b _))
  have hcard_col : Fintype.card (Option (ZMod (k - 1))) = k := by
    rw [Fintype.card_option, ZMod.card]; omega
  let eCol : Option (ZMod (k - 1)) ≃ Fin k := Fintype.equivFinOfCardEq hcard_col
  let C : TopEdgeLabeling (Fin m ⊕ A) (Fin k) := C₀.compRight eCol
  have hcard_V : Fintype.card (Fin m ⊕ A) = (k - 1) * n + 2 * m + 1 := by
    simp only [A, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]; omega
  have hlt := lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling (n := n) (m := m) hcard_V C
    fun c ↦ by
    have hlg : C.labelGraph c = C₀.labelGraph (eCol.symm c) := by
      simpa [C] using C₀.labelGraph_compRight_of_injective eCol.injective (eCol.symm c)
    rw [hlg]
    cases hc : eCol.symm c with
    | none =>
      rintro ⟨f⟩
      have hcenter_adj : (C₀.labelGraph none).Adj (f (.inl none)) (f (.inr none)) :=
        f.toHom.map_adj (by simp)
      have hcard_nb : ∀ {t : ℕ} (φ : Fin t → Option (Fin n) ⊕ Option (Fin m))
          (hφ : Function.Injective φ) (a : A)
          (hadj : ∀ i, (C₀.labelGraph none).Adj (.inr a) (f (φ i))), t ≤ m := by
        intro t φ hφ a hadj
        have hsub : (Finset.univ.image fun i : Fin t ↦ f (φ i)) ⊆ Finset.univ.image Sum.inl := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
          have hadji := hadj i
          rcases hfi : f (φ i) with y | y
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
          · rw [hfi, TopEdgeLabeling.labelGraph_adj] at hadji
            obtain ⟨_, hcol⟩ := hadji; simp [C₀, EdgeLabeling.get_mk] at hcol
        have hle := Finset.card_le_card hsub
        have hfinj : Function.Injective (fun i : Fin t ↦ f (φ i)) := f.injective.comp hφ
        rw [Finset.card_image_of_injective _ hfinj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_fin, Finset.card_fin] at hle
        exact hle
      rcases hu : f (.inl none) with a | a <;> rcases hv : f (.inr none) with b | b
      · rw [hu, hv, TopEdgeLabeling.labelGraph_adj] at hcenter_adj
        obtain ⟨_, hcol⟩ := hcenter_adj; simp [C₀, EdgeLabeling.get_mk] at hcol
      · let φ : Fin (m + 1) → Option (Fin n) ⊕ Option (Fin m) :=
          Fin.cases (.inl none) (fun j ↦ .inr (some j))
        have hle := hcard_nb φ (fun i j h ↦ by
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [φ]) b fun i ↦ by
          rw [← hv]; apply f.toHom.map_adj; cases i using Fin.cases <;> simp [φ]
        omega
      · let φ : Fin (n + 1) → Option (Fin n) ⊕ Option (Fin m) :=
          Fin.cases (.inr none) (fun i ↦ .inl (some i))
        have hle := hcard_nb φ (fun i j h ↦ by
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [φ]) a fun i ↦ by
          rw [← hu]; apply f.toHom.map_adj; cases i using Fin.cases <;> simp [φ]
        omega
      · rw [hu, hv, TopEdgeLabeling.labelGraph_adj] at hcenter_adj
        obtain ⟨_, hcol⟩ := hcenter_adj; simp [C₀, EdgeLabeling.get_mk] at hcol
    | some j =>
      rintro ⟨f⟩
      have hcenter_adj : (C₀.labelGraph (some j)).Adj (f (.inl none)) (f (.inr none)) :=
        f.toHom.map_adj (by simp)
      have hadj_ctr : ∀ x : Option (Fin n) ⊕ Option (Fin m),
          (C₀.labelGraph (some j)).Adj (f x) (f (.inl none)) ∨
          (C₀.labelGraph (some j)).Adj (f x) (f (.inr none)) := fun x ↦ by
        rcases x with (_ | i) | (_ | l)
        exacts [Or.inr (f.toHom.map_adj (by simp)), Or.inl (f.toHom.map_adj (by simp)),
          Or.inl (f.toHom.map_adj (by simp)), Or.inr (f.toHom.map_adj (by simp))]
      rcases hu : f (.inl none) with a | a <;> rcases hv : f (.inr none) with b | b
      · have hsub : Finset.univ.image (fun x : Option (Fin n) ⊕ Option (Fin m) ↦ f x) ⊆
            Finset.univ.image Sum.inl := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨x, -, rfl⟩
          rcases hx : f x with y | y
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
          · rcases hadj_ctr x with h | h
            · rw [hx, hu, TopEdgeLabeling.labelGraph_adj] at h
              obtain ⟨_, hc'⟩ := h; simp [C₀, EdgeLabeling.get_mk] at hc'
            · rw [hx, hv, TopEdgeLabeling.labelGraph_adj] at h
              obtain ⟨_, hc'⟩ := h; simp [C₀, EdgeLabeling.get_mk] at hc'
        have hfinj : Function.Injective (fun x : Option (Fin n) ⊕ Option (Fin m) ↦ f x) :=
          fun _ _ h ↦ f.injective h
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hfinj,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Finset.card_fin,
          Fintype.card_sum, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
          Fintype.card_fin] at hle
        omega
      · rw [hu, hv, TopEdgeLabeling.labelGraph_adj] at hcenter_adj
        obtain ⟨_, hcc⟩ := hcenter_adj; simp [C₀, EdgeLabeling.get_mk] at hcc
      · rw [hu, hv, TopEdgeLabeling.labelGraph_adj] at hcenter_adj
        obtain ⟨_, hcc⟩ := hcenter_adj; simp [C₀, EdgeLabeling.get_mk] at hcc
      · have hinr : ∀ x : Option (Fin n) ⊕ Option (Fin m), ∃ y : A, f x = .inr y := fun x ↦ by
          rcases hx : f x with y | y
          · rcases hadj_ctr x with h | h
            · rw [hx, hu, TopEdgeLabeling.labelGraph_adj] at h
              obtain ⟨_, hc'⟩ := h; simp [C₀, EdgeLabeling.get_mk] at hc'
            · rw [hx, hv, TopEdgeLabeling.labelGraph_adj] at h
              obtain ⟨_, hc'⟩ := h; simp [C₀, EdgeLabeling.get_mk] at hc'
          · exact ⟨y, rfl⟩
        let g : Option (Fin n) ⊕ Option (Fin m) → A := fun x ↦ Classical.choose (hinr x)
        have hg : ∀ x, f x = .inr (g x) := fun x ↦ Classical.choose_spec (hinr x)
        refine oddRuotoloSongColoring_not_doubleStar hk1_odd j ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, ?_⟩⟩
        · have hfxy : (C₀.labelGraph (some j)).Adj (f x) (f y) := f.toHom.map_adj hxy
          rw [hg x, hg y, TopEdgeLabeling.labelGraph_adj] at hfxy
          obtain ⟨hne, hcol⟩ := hfxy
          exact (TopEdgeLabeling.labelGraph_adj _ _).mpr
            ⟨fun h ↦ hne (congrArg Sum.inr h),
              Option.some.inj (by simpa [C₀, EdgeLabeling.get_mk] using hcol)⟩
        · intro x y hxy
          have hxy' : g x = g y := hxy
          exact f.injective (show f x = f y by rw [hg x, hg y, hxy'])
  omega

/-- **Ruotolo–Song lower bound for even `k ≥ 2`**: for even `k ≥ 2` and `m ≤ n`,
`max (k * n + 1) ((k - 1) * n + 2 * m + 2) ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`. -/
theorem ruotoloSong_lower_even_le_edgeRamseyNumber_doubleStar {k n m : ℕ}
    (hk : Even k) (hk2 : 2 ≤ k) (hmn : m ≤ n) :
    max (k * n + 1) ((k - 1) * n + 2 * m + 2) ≤
      edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) :=
  max_le (ruotoloSong_lower_even_part1 hk hk2) (ruotoloSong_lower_even_part2 hk hk2 hmn)

/-- Double-counting edges of a simple graph `G` between two finsets `A` and `B`. -/
private lemma sum_card_inter_neighborFinset_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
  simp_rw [Finset.card_eq_sum_ones]
  have h1 : ∀ u ∈ A, ∑ _ ∈ G.neighborFinset u ∩ B, (1 : ℕ) =
      ∑ v ∈ B, if G.Adj u v then 1 else 0 := fun u _ ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext v; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ B, ∑ _ ∈ G.neighborFinset v ∩ A, (1 : ℕ) =
      ∑ u ∈ A, if G.Adj u v then 1 else 0 := fun v _ ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext u; simp [Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

private lemma topEdgeLabeling_sum_degree {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq V]
    [DecidableEq κ] (C : TopEdgeLabeling V κ) (v : V) :
    ∑ c : κ, (C.labelGraph c).degree v = Fintype.card V - 1 := by
  classical
  have hpart : (Finset.univ.biUnion fun c : κ ↦ (C.labelGraph c).neighborFinset v) =
      Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_neighborFinset,
      TopEdgeLabeling.labelGraph_adj, Finset.mem_erase, and_true]
    exact ⟨fun ⟨_, hne, _⟩ ↦ hne.symm, fun hne ↦ ⟨C.get v w hne.symm, hne.symm, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ))
      (fun c ↦ (C.labelGraph c).neighborFinset v) := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      obtain ⟨_, hc1⟩ := (TopEdgeLabeling.labelGraph_adj v w).mp
        ((mem_neighborFinset (C.labelGraph c₁) v w).mp hw1)
      obtain ⟨_, hc2⟩ := (TopEdgeLabeling.labelGraph_adj v w).mp
        ((mem_neighborFinset (C.labelGraph c₂) v w).mp hw2)
      exact hne (hc1.symm.trans hc2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hcard
  calc
    ∑ c : κ, (C.labelGraph c).degree v = ∑ c : κ, ((C.labelGraph c).neighborFinset v).card :=
      Finset.sum_congr rfl fun c _ ↦ (card_neighborFinset_eq_degree _ _).symm
    _ = Fintype.card V - 1 := hcard

/-- Step 1 of the Ruotolo–Song upper bound: in a `doubleStar n m`-free `k`-coloring of
`K_{kn + m + 2}` with `(k - 1) * m < n + 1`, every color degree lies in `[m + 1, n + m]`. -/
private lemma ruotoloSong_degree_bounds {k n m : ℕ} (hk : 2 ≤ k) (hkm_lt : (k - 1) * m < n + 1)
    (C : TopEdgeLabeling (Fin (k * n + m + 2)) (Fin k))
    (hnone : ∀ c : Fin k, ¬ (doubleStar n m ⊑ C.labelGraph c)) :
    ∀ (c : Fin k) (v : Fin (k * n + m + 2)),
      m + 1 ≤ (C.labelGraph c).degree v ∧ (C.labelGraph c).degree v ≤ n + m := by
  classical
  have hdeg_sum : ∀ v : Fin (k * n + m + 2),
      ∑ c : Fin k, (C.labelGraph c).degree v = k * n + m + 1 := fun v ↦ by
    have := topEdgeLabeling_sum_degree C v
    rw [Fintype.card_fin] at this; omega
  let F : Fin k → Finset (Fin (k * n + m + 2)) := fun c ↦
    Finset.univ.filter fun v ↦ n + m + 1 ≤ (C.labelGraph c).degree v
  let L : Fin k → Finset (Fin (k * n + m + 2)) := fun c ↦
    Finset.univ.filter fun v ↦ (C.labelGraph c).degree v ≤ m
  let Fall : Finset (Fin (k * n + m + 2)) := Finset.univ.biUnion F
  have hnb_in_L : ∀ c u, u ∈ F c → ∀ v ∈ (C.labelGraph c).neighborFinset u, v ∈ L c := by
    intro c u hu v hv
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgt; push Not at hgt
    have huv : (C.labelGraph c).Adj u v := (mem_neighborFinset (C.labelGraph c) u v).mp hv
    have hunion := card_union_neighborFinset_le_of_not_doubleStar (hnone c) huv (by omega) hgt
    have hsub : insert u ((C.labelGraph c).neighborFinset u) ⊆
        (C.labelGraph c).neighborFinset u ∪ (C.labelGraph c).neighborFinset v := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with hxu | hx
      · exact Finset.mem_union_right _
          (hxu ▸ (mem_neighborFinset (C.labelGraph c) v u).mpr huv.symm)
      · exact Finset.mem_union_left _ hx
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]),
      card_neighborFinset_eq_degree] at hle; omega
  have hkn : k * n = (k - 1) * n + n := by
    have : k = (k - 1) + 1 := by omega
    calc k * n = ((k - 1) + 1) * n := congrArg (· * n) this
      _ = (k - 1) * n + n := by ring
  have hL_to_F : ∀ c v, v ∈ L c → ∃ d : Fin k, d ≠ c ∧ v ∈ F d := by
    intro c v hv
    rw [Finset.mem_filter] at hv
    have htot := hdeg_sum v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at htot
    by_contra hno; push Not at hno
    have hsum_le : ∑ d ∈ Finset.univ.erase c, (C.labelGraph d).degree v ≤ (k - 1) * (n + m) := by
      calc
        ∑ d ∈ Finset.univ.erase c, (C.labelGraph d).degree v
            ≤ ∑ _ ∈ Finset.univ.erase c, (n + m) := Finset.sum_le_sum fun d hd ↦ by
              have hnotF := hno d (Finset.ne_of_mem_erase hd)
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotF; omega
        _ = (k - 1) * (n + m) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin,
            smul_eq_mul]
    have hmul : (k - 1) * (n + m) = (k - 1) * n + (k - 1) * m := Nat.mul_add _ _ _
    omega
  have hFall_empty : Fall = ∅ := by
    by_contra hne
    have hpos : 0 < Fall.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    have hlower : (n + m + 1) * Fall.card ≤ ∑ c : Fin k, ∑ u ∈ F c, (C.labelGraph c).degree u := by
      calc
        (n + m + 1) * Fall.card ≤ (n + m + 1) * ∑ c : Fin k, (F c).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ c : Fin k, (n + m + 1) * (F c).card := Finset.mul_sum _ _ _
        _ ≤ ∑ c : Fin k, ∑ u ∈ F c, (C.labelGraph c).degree u :=
          Finset.sum_le_sum fun c _ ↦ by
            rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hmid : ∀ c : Fin k, ∑ u ∈ F c, (C.labelGraph c).degree u ≤ m * (L c).card := fun c ↦ by
      have hpair : ∑ u ∈ F c, (C.labelGraph c).degree u =
          ∑ u ∈ F c, ((C.labelGraph c).neighborFinset u ∩ L c).card :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [← card_neighborFinset_eq_degree]; congr 1; ext v
          exact ⟨fun hv ↦ Finset.mem_inter.mpr ⟨hv, hnb_in_L c u hu v hv⟩,
            fun hv ↦ (Finset.mem_inter.mp hv).1⟩
      rw [hpair, sum_card_inter_neighborFinset_comm]
      calc
        ∑ v ∈ L c, ((C.labelGraph c).neighborFinset v ∩ F c).card
            ≤ ∑ _ ∈ L c, m := Finset.sum_le_sum fun v hv ↦
              ((Finset.card_le_card Finset.inter_subset_left).trans_eq
                (card_neighborFinset_eq_degree _ _)).trans (Finset.mem_filter.mp hv).2
        _ = m * (L c).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hL_sum : ∑ c : Fin k, (L c).card ≤ (k - 1) * Fall.card := by
      have hswap : ∑ c : Fin k, (L c).card =
          ∑ v ∈ Fall, (Finset.univ.filter fun c : Fin k ↦ v ∈ L c).card := by
        have hsub : ∀ c : Fin k, L c ⊆ Fall := fun c v hv ↦ by
          obtain ⟨d, -, hd⟩ := hL_to_F c v hv
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hd⟩
        simp_rw [Finset.card_eq_sum_ones]
        have h1 : ∀ c : Fin k, ∑ _ ∈ L c, (1 : ℕ) = ∑ v ∈ Fall, if v ∈ L c then 1 else 0 :=
          fun c ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext v; simp only [Finset.mem_filter, iff_and_self]; exact fun hv ↦ hsub c hv
        rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hswap]
      calc
        ∑ v ∈ Fall, (Finset.univ.filter fun c : Fin k ↦ v ∈ L c).card
            ≤ ∑ _ ∈ Fall, (k - 1) := Finset.sum_le_sum fun v hv ↦ by
              obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.mp hv
              have hd_not : d ∉ Finset.univ.filter fun c : Fin k ↦ v ∈ L c := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
                have := (Finset.mem_filter.mp hd).2; omega
              calc
                (Finset.univ.filter fun c : Fin k ↦ v ∈ L c).card
                    ≤ (Finset.univ.erase d : Finset (Fin k)).card :=
                      Finset.card_le_card fun c hc ↦
                        Finset.mem_erase.mpr ⟨fun h ↦ hd_not (h ▸ hc), Finset.mem_univ _⟩
                _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_fin]
        _ = (k - 1) * Fall.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hupper : ∑ c : Fin k, ∑ u ∈ F c, (C.labelGraph c).degree u ≤
        ((k - 1) * m) * Fall.card := by
      have h1 : ∑ c : Fin k, ∑ u ∈ F c, (C.labelGraph c).degree u ≤ m * ((k - 1) * Fall.card) :=
        (Finset.sum_le_sum fun c _ ↦ hmid c).trans
          ((Finset.mul_sum _ _ _).symm.trans_le (Nat.mul_le_mul_left m hL_sum))
      have : m * ((k - 1) * Fall.card) = ((k - 1) * m) * Fall.card := by ring
      omega
    have := Nat.le_of_mul_le_mul_right (hlower.trans hupper) hpos
    omega
  have hdeg_le : ∀ (c : Fin k) (v : Fin (k * n + m + 2)), (C.labelGraph c).degree v ≤ n + m :=
    fun c v ↦ by
      have hnot : v ∉ F c := fun hv ↦ by
        have : v ∈ Fall := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hv⟩
        rw [hFall_empty] at this; exact Finset.notMem_empty v this
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
  intro c v
  refine ⟨?_, hdeg_le c v⟩
  have htot := hdeg_sum v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at htot
  have hsum_le : ∑ d ∈ Finset.univ.erase c, (C.labelGraph d).degree v ≤ (k - 1) * (n + m) := by
    calc
      ∑ d ∈ Finset.univ.erase c, (C.labelGraph d).degree v
          ≤ ∑ _ ∈ Finset.univ.erase c, (n + m) := Finset.sum_le_sum fun d _ ↦ hdeg_le d v
      _ = (k - 1) * (n + m) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin,
          smul_eq_mul]
  have hmul : (k - 1) * (n + m) = (k - 1) * n + (k - 1) * m := Nat.mul_add _ _ _
  omega

/-- Step 2 of the Ruotolo–Song upper bound: given `D = N_{c₀}[u₀]` with
`n + 2 ≤ D.card ≤ n + m + 1`, some color `c₁ ≠ c₀` has at least `q` vertices `x ∈ D` with
`|N_{c₁}(x) \ D| ≥ n + 1`. -/
private lemma ruotoloSong_exists_dense_color {k n m q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hq_le_of_mul : ∀ a : ℕ, n + 1 ≤ (k - 1) * a → q ≤ a)
    (C : TopEdgeLabeling (Fin (k * n + m + 2)) (Fin k))
    (hfree : ∀ c : Fin k, ¬ (doubleStar n m ⊑ C.labelGraph c))
    (hdeg_bounds : ∀ (c : Fin k) (v : Fin (k * n + m + 2)),
      m + 1 ≤ (C.labelGraph c).degree v ∧ (C.labelGraph c).degree v ≤ n + m)
    (u₀ : Fin (k * n + m + 2)) (c₀ : Fin k) (hc₀ : n + 1 ≤ (C.labelGraph c₀).degree u₀) :
    let D : Finset (Fin (k * n + m + 2)) := insert u₀ ((C.labelGraph c₀).neighborFinset u₀)
    n + 2 ≤ D.card ∧ ∃ c₁ : Fin k,
      q ≤ (D.filter fun x ↦ n + 1 ≤ ((C.labelGraph c₁).neighborFinset x \ D).card).card := by
  classical
  have hkn : k * n = (k - 1) * n + n := by
    have : k = (k - 1) + 1 := by omega
    calc k * n = ((k - 1) + 1) * n := congrArg (· * n) this
      _ = (k - 1) * n + n := by ring
  let D : Finset (Fin (k * n + m + 2)) := insert u₀ ((C.labelGraph c₀).neighborFinset u₀)
  have hD_card_ge : n + 2 ≤ D.card := by
    rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree]
    omega
  have hD_card_le : D.card ≤ n + m + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree]
    have := (hdeg_bounds c₀ u₀).2; omega
  have hc₀_out : ∀ x ∈ D, ((C.labelGraph c₀).neighborFinset x \ D).card ≤ n + m + 1 - D.card := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hx_nb
    · subst hxu
      have hemp : (C.labelGraph c₀).neighborFinset x \ D = ∅ := by
        ext w; simp only [Finset.mem_sdiff, D, Finset.mem_insert, Finset.notMem_empty, iff_false,
          not_and, not_not]; exact fun hw ↦ Or.inr hw
      rw [hemp, Finset.card_empty]; omega
    · have hux : (C.labelGraph c₀).Adj u₀ x := (mem_neighborFinset (C.labelGraph c₀) u₀ x).mp hx_nb
      have hunion := card_union_neighborFinset_le_of_not_doubleStar (hfree c₀) hux hc₀
        (hdeg_bounds c₀ x).1
      have hD_sub : D ⊆ (C.labelGraph c₀).neighborFinset u₀ ∪ (C.labelGraph c₀).neighborFinset x :=
        fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with hwu₀ | hw'
          · exact Finset.mem_union_right _
              (hwu₀ ▸ (mem_neighborFinset (C.labelGraph c₀) x u₀).mpr hux.symm)
          · exact Finset.mem_union_left _ hw'
      have hU_sub : D ∪ ((C.labelGraph c₀).neighborFinset x \ D) ⊆
          (C.labelGraph c₀).neighborFinset u₀ ∪ (C.labelGraph c₀).neighborFinset x :=
        Finset.union_subset hD_sub (Finset.sdiff_subset.trans Finset.subset_union_right)
      have hle := Finset.card_le_card hU_sub
      rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right] at hle; omega
  have hex_out : ∀ x ∈ D, ∃ d : Fin k, d ≠ c₀ ∧
      n + 1 ≤ ((C.labelGraph d).neighborFinset x \ D).card := by
    intro x hx
    have hpart : (Finset.univ.biUnion fun d : Fin k ↦ (C.labelGraph d).neighborFinset x \ D) =
        Finset.univ \ D := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
        mem_neighborFinset, TopEdgeLabeling.labelGraph_adj]
      exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦
        have hne : x ≠ w := fun h ↦ hw (h ▸ hx)
        ⟨C.get x w hne, ⟨hne, rfl⟩, hw⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun d ↦ (C.labelGraph d).neighborFinset x \ D) := fun d₁ _ d₂ _ hne ↦
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        obtain ⟨_, hc1⟩ := (TopEdgeLabeling.labelGraph_adj x w).mp
          ((mem_neighborFinset (C.labelGraph d₁) x w).mp (Finset.mem_sdiff.mp hw1).1)
        obtain ⟨_, hc2⟩ := (TopEdgeLabeling.labelGraph_adj x w).mp
          ((mem_neighborFinset (C.labelGraph d₂) x w).mp (Finset.mem_sdiff.mp hw2).1)
        exact hne (hc1.symm.trans hc2)
    have hsum_all : ∑ d : Fin k, ((C.labelGraph d).neighborFinset x \ D).card =
        k * n + m + 2 - D.card := by
      have hc := congrArg Finset.card hpart
      rw [Finset.card_biUnion hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ D),
        Finset.card_fin] at hc; exact hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)] at hsum_all
    have hc0 := hc₀_out x hx
    by_contra hno; push Not at hno
    have hsum_le : ∑ d ∈ Finset.univ.erase c₀, ((C.labelGraph d).neighborFinset x \ D).card ≤
        (k - 1) * n :=
      (Finset.sum_le_sum fun d hd ↦ Nat.lt_succ_iff.mp (hno d (Finset.ne_of_mem_erase hd))).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin,
          smul_eq_mul])
    omega
  let Z : Fin k → Finset (Fin (k * n + m + 2)) := fun d ↦
    D.filter fun x ↦ n + 1 ≤ ((C.labelGraph d).neighborFinset x \ D).card
  have hsum_Z : D.card ≤ ∑ d ∈ Finset.univ.erase c₀, (Z d).card :=
    (Finset.card_le_card fun x hx ↦ by
      obtain ⟨d, hdc, hd⟩ := hex_out x hx
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hx, hd⟩⟩).trans Finset.card_biUnion_le
  refine ⟨hD_card_ge, ?_⟩
  by_contra hno; push Not at hno
  have hle : ∑ d ∈ Finset.univ.erase c₀, (Z d).card ≤ (k - 1) * (q - 1) := by
    calc
      ∑ d ∈ Finset.univ.erase c₀, (Z d).card
          ≤ ∑ _ ∈ Finset.univ.erase c₀, (q - 1) := Finset.sum_le_sum fun d _ ↦ by
            have hd : (Z d).card < q := hno d
            omega
      _ = (k - 1) * (q - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin,
          smul_eq_mul]
  have := hq_le_of_mul (q - 1) (by omega); omega

/-- **Ruotolo–Song upper bound**: for `2 ≤ k` and `1 ≤ m`, if
`m * ((k - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (k - 1 : ℚ))⌉₊` (which in particular implies
`m ≤ n`), then `edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) ≤ k * n + m + 2`. -/
theorem edgeRamseyNumber_doubleStar_le_ruotoloSong {k n m : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hcond : m * ((k - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (k - 1 : ℚ))⌉₊) :
    edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) ≤ k * n + m + 2 := by
  classical
  set q : ℕ := ⌈((n + 1 : ℚ) / (k - 1 : ℚ))⌉₊
  have hk1_pos : 0 < k - 1 := by omega
  have hq_le_of_mul : ∀ a : ℕ, n + 1 ≤ (k - 1) * a → q ≤ a := fun a ha ↦ by
    refine Nat.ceil_le.mpr ?_
    have hk1_q : (0 : ℚ) < (k : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    rw [div_le_iff₀ hk1_q]
    have haq : ((n + 1 : ℕ) : ℚ) ≤ (((k - 1) * a : ℕ) : ℚ) := by exact_mod_cast ha
    push_cast at haq
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at haq
    linarith
  have hq_gt_m : m < q := by
    by_contra hle; push Not at hle
    have h1 : (n + 1) * q ≤ (n + 1) * m := Nat.mul_le_mul_left _ hle
    have h2 : m * (n + 1) ≤ m * ((k - 1) * n + m) := Nat.mul_le_mul_left _
      (by have : n ≤ (k - 1) * n := Nat.le_mul_of_pos_left n hk1_pos; omega)
    linarith
  have hkm_lt : (k - 1) * m < n + 1 := by
    by_contra hge; push Not at hge; have := hq_le_of_mul m hge; omega
  have hkn : k * n = (k - 1) * n + n := by
    have : k = (k - 1) + 1 := by omega
    calc k * n = ((k - 1) + 1) * n := congrArg (· * n) this
      _ = (k - 1) * n + n := by ring
  rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
  intro C
  by_contra hnone
  have hfree : ∀ c : Fin k, ¬ (doubleStar n m ⊑ C.labelGraph c) := fun c hc ↦ hnone ⟨c, hc⟩
  have hdeg_bounds := ruotoloSong_degree_bounds hk hkm_lt C hfree
  let u₀ : Fin (k * n + m + 2) := ⟨0, by omega⟩
  have hex_c₀ : ∃ c₀ : Fin k, n + 1 ≤ (C.labelGraph c₀).degree u₀ := by
    by_contra hno; push Not at hno
    have hle : ∑ c : Fin k, (C.labelGraph c).degree u₀ ≤ k * n :=
      (Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hno c)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul])
    have hsum := topEdgeLabeling_sum_degree C u₀
    rw [Fintype.card_fin] at hsum; omega
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  let D : Finset (Fin (k * n + m + 2)) := insert u₀ ((C.labelGraph c₀).neighborFinset u₀)
  obtain ⟨hD_card_ge, c₁, hZc₁⟩ :=
    ruotoloSong_exists_dense_color hk (by omega : 1 ≤ q) hq_le_of_mul C hfree hdeg_bounds u₀ c₀ hc₀
  have hD_card_ge' : n + 2 ≤ D.card := hD_card_ge
  let Zc₁ : Finset (Fin (k * n + m + 2)) :=
    D.filter fun x ↦ n + 1 ≤ ((C.labelGraph c₁).neighborFinset x \ D).card
  have hy_bound : ∀ y ∈ Finset.univ \ D, ((C.labelGraph c₁).neighborFinset y ∩ Zc₁).card ≤ m := by
    intro y hy
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx⟩ := Finset.card_pos.mp
      (by omega : 0 < ((C.labelGraph c₁).neighborFinset y ∩ Zc₁).card)
    rw [Finset.mem_inter] at hx
    have hxy : (C.labelGraph c₁).Adj x y :=
      ((mem_neighborFinset (C.labelGraph c₁) y x).mp hx.1).symm
    have hxZ := Finset.mem_filter.mp hx.2
    have hdx : n + 1 ≤ (C.labelGraph c₁).degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact hxZ.2.trans (Finset.card_le_card Finset.sdiff_subset)
    have hunion := card_union_neighborFinset_le_of_not_doubleStar (hfree c₁) hxy hdx
      (hdeg_bounds c₁ y).1
    have hdisj : Disjoint ((C.labelGraph c₁).neighborFinset x \ D)
        ((C.labelGraph c₁).neighborFinset y ∩ Zc₁) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).1
    have hsub : ((C.labelGraph c₁).neighborFinset x \ D) ∪
        ((C.labelGraph c₁).neighborFinset y ∩ Zc₁) ⊆
        (C.labelGraph c₁).neighborFinset x ∪ (C.labelGraph c₁).neighborFinset y :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
        (Finset.inter_subset_left.trans Finset.subset_union_right)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  have hlower_e : (n + 1) * q ≤ ∑ x ∈ Zc₁, ((C.labelGraph c₁).neighborFinset x \ D).card :=
    (Nat.mul_le_mul_left _ hZc₁).trans <|
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
        (n + 1) * Zc₁.card = ∑ _ ∈ Zc₁, (n + 1)).trans_le
        (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hswap_e : ∑ x ∈ Zc₁, ((C.labelGraph c₁).neighborFinset x \ D).card =
      ∑ y ∈ Finset.univ \ D, ((C.labelGraph c₁).neighborFinset y ∩ Zc₁).card := by
    have hrew : ∀ x, (C.labelGraph c₁).neighborFinset x \ D =
        (C.labelGraph c₁).neighborFinset x ∩ (Finset.univ \ D) := fun x ↦ by
      ext w; simp [Finset.mem_sdiff, Finset.mem_inter]
    simp_rw [hrew]
    exact sum_card_inter_neighborFinset_comm (C.labelGraph c₁) Zc₁ (Finset.univ \ D)
  have hupper_e : ∑ y ∈ Finset.univ \ D, ((C.labelGraph c₁).neighborFinset y ∩ Zc₁).card ≤
      m * ((k - 1) * n + m) := by
    calc
      ∑ y ∈ Finset.univ \ D, ((C.labelGraph c₁).neighborFinset y ∩ Zc₁).card
          ≤ ∑ _ ∈ Finset.univ \ D, m := Finset.sum_le_sum hy_bound
      _ = m * (Finset.univ \ D).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ m * ((k - 1) * n + m) := Nat.mul_le_mul_left _ (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_fin]; omega)
  omega

/-- **Zhao–Mao–Zhou even-`k`, even-`n` lower bound**: for even `k ≥ 4`, even `n`, and any `m : ℕ`,
`k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m)`. -/
theorem zhaoMaoZhou_lower_even_le_edgeRamseyNumber_doubleStar {k n m : ℕ}
    (hk : Even k) (hk4 : 4 ≤ k) (hn : Even n) :
    k * n + m + 2 ≤ edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) := by
  classical
  obtain ⟨col, hsymm, hne_parts, hdeg⟩ :=
    exists_multipartite_edgeLabeling_of_even (Ω := Fin k) (k := k) (s := n)
      (Fintype.card_fin k) hk hk4 hn
  let c₀ : Fin k := ⟨0, by omega⟩
  let f : (Fin (m + 1) ⊕ (Fin k × Fin n)) → (Fin (m + 1) ⊕ (Fin k × Fin n)) → Fin k
    | .inl _, .inl _ => c₀
    | .inl _, .inr (a, _) => a
    | .inr (a, _), .inl _ => a
    | .inr (a, x), .inr (b, y) => if a = b then a else col (a, x) (b, y)
  let C : TopEdgeLabeling (Fin (m + 1) ⊕ (Fin k × Fin n)) (Fin k) :=
    EdgeLabeling.mk (fun u v _ ↦ f u v) (by
      intro u v _
      rcases u with a | ⟨a, x⟩ <;> rcases v with b | ⟨b, y⟩ <;> simp only [f]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab, hsymm])
  have hcard : Fintype.card (Fin (m + 1) ⊕ (Fin k × Fin n)) = k * n + m + 1 := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  have hlt := lt_edgeRamseyNumber_doubleStar_of_topEdgeLabeling (n := n) (m := m) hcard C
    fun c ↦ by
    let D : Finset (Fin (m + 1) ⊕ (Fin k × Fin n)) :=
      (Finset.univ.image Sum.inl) ∪ (Finset.univ.image fun x : Fin n ↦ Sum.inr (c, x))
    have hD_card : D.card ≤ n + m + 1 := by
      have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin (m + 1) → _))
          (Finset.univ.image fun x : Fin n ↦ (Sum.inr (c, x) : Fin (m + 1) ⊕ _)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨_, _, h⟩; cases h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
        Finset.card_fin, Finset.card_fin]; omega
    have hmemD : ∀ v : Fin (m + 1) ⊕ (Fin k × Fin n),
        v ∈ D ↔ (∃ a, v = .inl a) ∨ (∃ x, v = .inr (c, x)) := fun v ↦ by
      simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, ha.symm⟩) (fun ⟨x, hx⟩ ↦ Or.inr ⟨x, hx.symm⟩),
        fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ Or.inl ⟨a, ha.symm⟩) (fun ⟨x, hx⟩ ↦ Or.inr ⟨x, hx.symm⟩)⟩
    refine not_doubleStar_isContained_of_component_bound D ?_ hD_card ?_
    · intro u hu v hv huv
      obtain ⟨_, hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      rcases v with b | ⟨b, y⟩
      · exact hv ((hmemD _).mpr (Or.inl ⟨b, rfl⟩))
      · have hbc : b ≠ c := fun h ↦ hv ((hmemD _).mpr (Or.inr ⟨y, h ▸ rfl⟩))
        rcases (hmemD u).mp hu with ⟨a, rfl⟩ | ⟨x, rfl⟩
        · exact hbc (by simpa [C, f, EdgeLabeling.get_mk] using hcol)
        · exact (hne_parts c x b y hbc.symm).1
            (by simpa [C, f, EdgeLabeling.get_mk, hbc.symm] using hcol)
    · intro v hv
      rcases v with b | ⟨a, x⟩
      · exact absurd ((hmemD _).mpr (Or.inl ⟨b, rfl⟩)) hv
      · have hac : a ≠ c := fun h ↦ hv ((hmemD _).mpr (Or.inr ⟨x, h ▸ rfl⟩))
        have hnb : (C.labelGraph c).neighborFinset (.inr (a, x)) =
            (Finset.univ.filter fun p : Fin k × Fin n ↦ p.1 ≠ a ∧ col (a, x) p = c).image
              Sum.inr := by
          ext w
          simp only [mem_neighborFinset, TopEdgeLabeling.labelGraph_adj, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          rcases w with b | ⟨b, y⟩
          · simp only [C, f, EdgeLabeling.get_mk, ne_eq, reduceCtorEq, not_false_eq_true,
              exists_true_left, and_false, exists_false, iff_false]
            exact hac
          · simp only [C, f, EdgeLabeling.get_mk, ne_eq, Sum.inr.injEq, Prod.mk.injEq,
              exists_eq_right]
            constructor
            · rintro ⟨_, hcol⟩
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte] at hcol
                exact absurd hcol hac
              · simp only [hab, ↓reduceIte] at hcol
                exact ⟨Ne.symm hab, hcol⟩
            · rintro ⟨hba, hcol⟩
              exact ⟨fun h ↦ hba h.1.symm, by simp [Ne.symm hba, hcol]⟩
        rw [← card_neighborFinset_eq_degree, hnb,
          Finset.card_image_of_injective _ Sum.inr_injective, hdeg c a x hac]
  omega

/-- **Zhao–Mao–Zhou exact double-star Ramsey formula**: for even `k ≥ 4`, even `n`, and `1 ≤ m`
satisfying `m * ((k - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (k - 1 : ℚ))⌉₊`,
`edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) = k * n + m + 2`. -/
theorem edgeRamseyNumber_doubleStar_eq_zhaoMaoZhou {k n m : ℕ}
    (hk : Even k) (hk4 : 4 ≤ k) (hn : Even n) (hm : 1 ≤ m)
    (hcond : m * ((k - 1) * n + m) < (n + 1) * ⌈((n + 1 : ℚ) / (k - 1 : ℚ))⌉₊) :
    edgeRamseyNumber (fun _ : Fin k ↦ doubleStar n m) = k * n + m + 2 :=
  le_antisymm (edgeRamseyNumber_doubleStar_le_ruotoloSong (by omega) hm hcond)
    (zhaoMaoZhou_lower_even_le_edgeRamseyNumber_doubleStar hk hk4 hn)

end ClassicalBounds

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: `doubleStar 1 1` (`P₄`) is contained in `pathGraph 4`. -/
theorem doubleStar_one_one_isContained_pathGraph_four :
    doubleStar 1 1 ⊑ pathGraph 4 := by
  rw [doubleStar_isContained_iff_exists_adj_degree_card_union]
  refine ⟨1, 2, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Negative witness: `doubleStar 1 1` (4 vertices) is not contained in `K₃`. -/
theorem not_doubleStar_one_one_isContained_top_fin_three :
    ¬ (doubleStar 1 1 ⊑ (⊤ : SimpleGraph (Fin 3))) := by
  rw [doubleStar_isContained_iff_exists_adj_degree_card_union]
  decide

/-- Positive witness: `doubleStar 1 1` is contained in `K₄`. -/
theorem doubleStar_one_one_isContained_top_fin_four :
    doubleStar 1 1 ⊑ (⊤ : SimpleGraph (Fin 4)) := by
  rw [doubleStar_isContained_iff_exists_adj_degree_card_union]
  refine ⟨0, 1, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Negative witness: `doubleStar 2 1` (5 vertices) is not contained in `K₄`. -/
theorem not_doubleStar_two_one_isContained_top_fin_four :
    ¬ (doubleStar 2 1 ⊑ (⊤ : SimpleGraph (Fin 4))) := by
  rw [doubleStar_isContained_iff_exists_adj_degree_card_union]
  decide

end Witnesses

end SimpleGraph
