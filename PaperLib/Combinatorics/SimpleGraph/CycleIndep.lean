module

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Independent Sets of Path and Cycle Graphs

Reusable combinatorics enumerating and bounding independent sets of finite path graphs
`SimpleGraph.pathGraph n` and finite cycle graphs `SimpleGraph.cycleGraph n` in terms of the
Fibonacci numbers `Nat.fib` and companion Lucas numbers `Nat.lucas`.

## Main declarations

* **Path-graph independent sets**:
  `SimpleGraph.isIndepSet_pathGraph_iff`,
  `SimpleGraph.two_mul_card_le_add_one_of_isIndepSet_pathGraph`,
  `SimpleGraph.card_filter_isIndepSet_pathGraph`,
  `SimpleGraph.card_filter_isIndepSet_pathGraph_ge_two`.
* **Cycle-graph independent sets**:
  `SimpleGraph.isIndepSet_cycleGraph_iff`,
  `SimpleGraph.isIndepSet_cycleGraph_iff_val`,
  `SimpleGraph.two_mul_card_le_of_isIndepSet_cycleGraph`,
  `SimpleGraph.card_le_pred_of_isIndepSet_cycleGraph`,
  `SimpleGraph.card_filter_isIndepSet_cycleGraph`,
  `SimpleGraph.card_filter_isIndepSet_cycleGraph_ge_two`,
  `SimpleGraph.isIndepSet_cycleGraph_nonempty_of_four_le`,
  `SimpleGraph.isIndepSet_cycleGraph_pair_zero_two`.
* **Non-vacuity and sharpness witnesses**:
  `SimpleGraph.cycleGraph_indepSet_witness_fin_four`,
  `SimpleGraph.cycleGraph_indepSet_sharpness_fin_one`,
  `SimpleGraph.cycleGraph_indepSet_ge_two_sharpness_fin_three`.

## References

* Aurora Hiveley, *Experimenting with Permutation Wordle*, arXiv:2506.23452 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General Independent-Set Filter Helper -/

private lemma card_filter_isIndepSet_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ 2 ≤ I.card).card =
      (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)).card -
        Fintype.card V - 1 := by
  let A : Finset (Finset V) := Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun I : Finset V ↦ 2 ≤ I.card)
  have hge : A.filter (fun I : Finset V ↦ 2 ≤ I.card) =
      Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ 2 ≤ I.card := by
    ext I
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : A.filter (fun I : Finset V ↦ ¬ 2 ≤ I.card) =
      insert ∅ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨_, hcard⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : I.card ≤ 1) with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨v, rfl⟩
    · rintro (rfl | ⟨v, rfl⟩)
      · exact ⟨by simp [IsIndepSet], by simp⟩
      · exact ⟨by simp [IsIndepSet], by simp⟩
  have hlt_card : (A.filter fun I : Finset V ↦ ¬ 2 ≤ I.card).card = Fintype.card V + 1 := by
    rw [hlt, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, add_comm]
  rw [hge, hlt_card] at hsplit
  dsimp only [A] at hsplit
  omega

/-! ### 2. Path-Graph Independent Sets -/

section PathGraph

/-- A finset `I : Finset (Fin n)` is an independent set of `pathGraph n` if and only if it
contains no two consecutive vertices `u, v` with `u.val + 1 = v.val`. -/
theorem isIndepSet_pathGraph_iff (n : ℕ) (I : Finset (Fin n)) :
    (pathGraph n).IsIndepSet (I : Set (Fin n)) ↔ ∀ u ∈ I, ∀ v ∈ I, u.val + 1 ≠ v.val := by
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv _ hadj ↦ ?_⟩
  · have hne : u ≠ v := fun heq ↦ by subst heq; omega
    exact h hu hv hne (pathGraph_adj.mpr (Or.inl huv))
  · rcases pathGraph_adj.mp hadj with hlt | hgt
    · exact h u hu v hv hlt
    · exact h v hv u hu hgt

/-- Every independent set `I` of `pathGraph n` satisfies `2 * I.card ≤ n + 1`. -/
theorem two_mul_card_le_add_one_of_isIndepSet_pathGraph {n : ℕ} {I : Finset (Fin n)}
    (hI : (pathGraph n).IsIndepSet (I : Set (Fin n))) : 2 * I.card ≤ n + 1 := by
  have hiff := (isIndepSet_pathGraph_iff n I).mp hI
  let I₀ : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb
  let I₁ : Finset (Fin (n + 1)) := I.map (Fin.succEmb n)
  have hdisj : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨v, hv, hxv⟩ := Finset.mem_map.mp hx₀
    obtain ⟨u, hu, hxu⟩ := Finset.mem_map.mp hx₁
    have hval : u.val + 1 = v.val := by
      have := congrArg Fin.val (hxu.trans hxv.symm)
      simpa using this
    exact hiff u hu v hv hval
  have hle : (I₀ ∪ I₁).card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_fin, ← two_mul] at hle
  exact hle

private lemma card_filter_isIndepSet_pathGraph_succ_succ (n : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin (n + 2)) ↦
        (pathGraph (n + 2)).IsIndepSet (I : Set (Fin (n + 2)))).card =
      (Finset.univ.filter fun I : Finset (Fin n) ↦
          (pathGraph n).IsIndepSet (I : Set (Fin n))).card +
        (Finset.univ.filter fun I : Finset (Fin (n + 1)) ↦
            (pathGraph (n + 1)).IsIndepSet (I : Set (Fin (n + 1)))).card := by
  let S : Finset (Finset (Fin (n + 2))) :=
    Finset.univ.filter fun I : Finset (Fin (n + 2)) ↦
      (pathGraph (n + 2)).IsIndepSet (I : Set (Fin (n + 2)))
  let P₀ : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦ (pathGraph n).IsIndepSet (I : Set (Fin n))
  let P₁ : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun I : Finset (Fin (n + 1)) ↦
      (pathGraph (n + 1)).IsIndepSet (I : Set (Fin (n + 1)))
  let last : Fin (n + 2) := Fin.last (n + 1)
  let S₁ : Finset (Finset (Fin (n + 2))) := S.filter fun I ↦ last ∈ I
  let S₀ : Finset (Finset (Fin (n + 2))) := S.filter fun I ↦ last ∉ I
  have hsplit : S₁.card + S₀.card = S.card := Finset.card_filter_add_card_filter_not _
  let emb₀ : Finset (Fin (n + 1)) ↪ Finset (Fin (n + 2)) :=
    ⟨fun I ↦ I.map Fin.castSuccEmb, fun _ _ h ↦ Finset.map_injective _ h⟩
  have hemb₀ (I : Finset (Fin (n + 1))) : emb₀ I = I.map Fin.castSuccEmb := rfl
  have hS₀ : S₀ = P₁.map emb₀ := by
    ext J
    simp only [S₀, S, P₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb₀]
    constructor
    · rintro ⟨hJ, hlast⟩
      have hlt : ∀ x ∈ J, x.val < n + 1 := fun x hx ↦ by
        have hne : x ≠ last := fun heq ↦ hlast (heq ▸ hx)
        have hval : x.val ≠ n + 1 := fun hv ↦ hne (Fin.ext hv)
        have := x.isLt
        omega
      let I : Finset (Fin (n + 1)) :=
        J.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
      have hImap : I.map Fin.castSuccEmb = J := by
        ext x
        simp only [I, Finset.mem_map, Finset.mem_preimage, Fin.coe_castSuccEmb]
        refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x.val, hlt x hx⟩, ?_, rfl⟩⟩
        simpa using hx
      refine ⟨I, (isIndepSet_pathGraph_iff (n + 1) I).mpr fun u hu v hv huv ↦ ?_, hImap⟩
      have huJ : u.castSucc ∈ J := hImap ▸ Finset.mem_map_of_mem Fin.castSuccEmb hu
      have hvJ : v.castSucc ∈ J := hImap ▸ Finset.mem_map_of_mem Fin.castSuccEmb hv
      exact (isIndepSet_pathGraph_iff (n + 2) J).mp hJ u.castSucc huJ v.castSucc hvJ
        (by simpa using huv)
    · rintro ⟨I, hI, rfl⟩
      refine ⟨(isIndepSet_pathGraph_iff (n + 2) (I.map Fin.castSuccEmb)).mpr ?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact (isIndepSet_pathGraph_iff (n + 1) I).mp hI u hu v hv (by simpa using hxy)
      · intro hlast
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hlast
        have hval : u.val = n + 1 := by simpa [last] using congrArg Fin.val hu
        omega
  let ι : Fin n ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  have hι (u : Fin n) : (ι u).val = u.val := rfl
  have hlast_not_mem (I : Finset (Fin n)) : last ∉ I.map ι := by
    intro hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
    have hval : (ι u).val = n + 1 := by simpa [last] using congrArg Fin.val hu
    rw [hι] at hval
    omega
  let emb₁ : Finset (Fin n) ↪ Finset (Fin (n + 2)) :=
    ⟨fun I ↦ insert last (I.map ι), fun I₁ I₂ h ↦ by
      have h' := congrArg (fun s ↦ s.erase last) h
      rw [Finset.erase_insert (hlast_not_mem I₁), Finset.erase_insert (hlast_not_mem I₂)] at h'
      exact Finset.map_injective ι h'⟩
  have hemb₁ (I : Finset (Fin n)) : emb₁ I = insert last (I.map ι) := rfl
  have hS₁ : S₁ = P₀.map emb₁ := by
    ext J
    simp only [S₁, S, P₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb₁]
    constructor
    · rintro ⟨hJ, hlast⟩
      have hpen : (⟨n, by omega⟩ : Fin (n + 2)) ∉ J := fun hmem ↦
        (isIndepSet_pathGraph_iff (n + 2) J).mp hJ ⟨n, by omega⟩ hmem last hlast rfl
      have hlt : ∀ x ∈ J.erase last, x.val < n := fun x hx ↦ by
        rw [Finset.mem_erase] at hx
        have h1 : x.val ≠ n + 1 := fun hv ↦ hx.1 (Fin.ext hv)
        have h2 : x.val ≠ n := fun hv ↦ hpen ((Fin.ext hv : x = ⟨n, by omega⟩) ▸ hx.2)
        have := x.isLt
        omega
      let I : Finset (Fin n) := (J.erase last).preimage ι ι.injective.injOn
      have hImap : I.map ι = J.erase last := by
        ext x
        simp only [I, Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
        refine ⟨⟨x.val, hlt x hx⟩, ?_, Fin.ext rfl⟩
        have hix : ι ⟨x.val, hlt x hx⟩ = x := Fin.ext rfl
        rwa [hix]
      refine ⟨I, (isIndepSet_pathGraph_iff n I).mpr fun u hu v hv huv ↦ ?_,
        by rw [hImap, Finset.insert_erase hlast]⟩
      have huJ : ι u ∈ J := Finset.erase_subset _ _ (hImap ▸ Finset.mem_map_of_mem ι hu)
      have hvJ : ι v ∈ J := Finset.erase_subset _ _ (hImap ▸ Finset.mem_map_of_mem ι hv)
      exact (isIndepSet_pathGraph_iff (n + 2) J).mp hJ (ι u) huJ (ι v) hvJ (by simpa [hι] using huv)
    · rintro ⟨I, hI, rfl⟩
      refine ⟨(isIndepSet_pathGraph_iff (n + 2) (insert last (I.map ι))).mpr ?_,
        Finset.mem_insert_self _ _⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have := y.isLt
        change (n + 1) + 1 = y.val at hxy
        omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx'
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · have hult := u.isLt
          rw [hι] at hxy
          change u.val + 1 = n + 1 at hxy
          omega
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy'
          rw [hι, hι] at hxy
          exact (isIndepSet_pathGraph_iff n I).mp hI u hu v hv hxy
  rw [← hsplit, hS₀, hS₁, Finset.card_map, Finset.card_map, add_comm]

/-- **Fibonacci enumeration of path-graph independent sets:** the number of independent sets
of `pathGraph n` equals `Nat.fib (n + 2)`. -/
theorem card_filter_isIndepSet_pathGraph (n : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦
        (pathGraph n).IsIndepSet (I : Set (Fin n))).card =
      Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change (Finset.univ.filter fun I : Finset (Fin 0) ↦
        (pathGraph 0).IsIndepSet (I : Set (Fin 0))).card = Nat.fib 2
    rw [Nat.fib_two]
    decide
  | one =>
    change (Finset.univ.filter fun I : Finset (Fin 1) ↦
        (pathGraph 1).IsIndepSet (I : Set (Fin 1))).card = Nat.fib 3
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
    decide
  | more n ih0 ih1 =>
    rw [card_filter_isIndepSet_pathGraph_succ_succ, ih0, ih1,
      show n + 1 + 2 = n + 2 + 1 by omega, ← Nat.fib_add_two]

/-- The number of independent sets of `pathGraph n` of cardinality at least `2` equals
`Nat.fib (n + 2) - n - 1`. -/
theorem card_filter_isIndepSet_pathGraph_ge_two (n : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦
        (pathGraph n).IsIndepSet (I : Set (Fin n)) ∧ 2 ≤ I.card).card =
      Nat.fib (n + 2) - n - 1 := by
  rw [card_filter_isIndepSet_ge_two (pathGraph n), card_filter_isIndepSet_pathGraph,
    Fintype.card_fin]

end PathGraph

/-! ### 3. Cycle-Graph Independent Sets -/

section CycleGraph

/-- For `2 ≤ n` (with `[NeZero n]`), a finset `I : Finset (Fin n)` is an independent set of
`cycleGraph n` if and only if `u + 1 ∉ I` for every `u ∈ I`. -/
theorem isIndepSet_cycleGraph_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (cycleGraph n).IsIndepSet (I : Set (Fin n)) ↔ ∀ u ∈ I, u + 1 ∉ I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun h u hu hu1 ↦ ?_, fun h u hu v hv _ hadj ↦ ?_⟩
  · have hne : u ≠ u + 1 := by
      intro heq
      have h1 : (1 : Fin (m + 2)) = 0 := add_left_cancel (a := u) (by simpa using heq.symm)
      have hval := congrArg Fin.val h1
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    have hadj : (cycleGraph (m + 2)).Adj u (u + 1) :=
      cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left u 1))
    exact h hu hu1 hne hadj
  · have huI : u ∈ I := Finset.mem_coe.mp hu
    have hvI : v ∈ I := Finset.mem_coe.mp hv
    rcases cycleGraph_adj.mp hadj with hsub | hsub
    · have hueq : u = v + 1 := (sub_eq_iff_eq_add.mp hsub).trans (add_comm _ _)
      exact h v hvI (hueq ▸ huI)
    · have hveq : v = u + 1 := (sub_eq_iff_eq_add.mp hsub).trans (add_comm _ _)
      exact h u huI (hveq ▸ hvI)

/-- For `2 ≤ n` (without requiring `[NeZero n]`), a finset `I : Finset (Fin n)` is an independent
set of `cycleGraph n` if and only if `(u.val + 1) % n ≠ v.val` for all `u, v ∈ I`. -/
theorem isIndepSet_cycleGraph_iff_val {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (cycleGraph n).IsIndepSet (I : Set (Fin n)) ↔ ∀ u ∈ I, ∀ v ∈ I, (u.val + 1) % n ≠ v.val := by
  have : NeZero n := ⟨by omega⟩
  have h1val : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [isIndepSet_cycleGraph_iff hn I]
  refine ⟨fun h u hu v hv hmod ↦ h u hu ?_, fun h u hu hu1 ↦ ?_⟩
  · have heq : u + 1 = v := by
      ext
      rw [Fin.val_add, h1val, hmod]
    exact heq ▸ hv
  · refine h u hu (u + 1) hu1 ?_
    rw [Fin.val_add, h1val]

/-- For `2 ≤ n`, every independent set `I` of `cycleGraph n` satisfies `2 * I.card ≤ n`. -/
theorem two_mul_card_le_of_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) {I : Finset (Fin n)}
    (hI : (cycleGraph n).IsIndepSet (I : Set (Fin n))) : 2 * I.card ≤ n := by
  have : NeZero n := ⟨by omega⟩
  let f : Fin n → Fin n := fun u ↦ u + 1
  have hf : Function.Injective f := fun _ _ h ↦ add_right_cancel h
  have hdisj : Disjoint I (I.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    exact (isIndepSet_cycleGraph_iff hn I).mp hI u hu hx
  have hle : (I ∪ I.image f).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Fintype.card_fin, ← two_mul] at hle
  exact hle

/-- For `2 ≤ n`, every independent set of `cycleGraph n` has cardinality at most `n - 1`. -/
theorem card_le_pred_of_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) {I : Finset (Fin n)}
    (hI : (cycleGraph n).IsIndepSet (I : Set (Fin n))) : I.card ≤ n - 1 := by
  have h2 := two_mul_card_le_of_isIndepSet_cycleGraph hn hI
  omega

private lemma card_filter_isIndepSet_cycleGraph_add_three (m : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin (m + 3)) ↦
        (cycleGraph (m + 3)).IsIndepSet (I : Set (Fin (m + 3)))).card =
      Nat.lucas (m + 3) := by
  let S : Finset (Finset (Fin (m + 3))) :=
    Finset.univ.filter fun I : Finset (Fin (m + 3)) ↦
      (cycleGraph (m + 3)).IsIndepSet (I : Set (Fin (m + 3)))
  let P₀ : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun I : Finset (Fin m) ↦ (pathGraph m).IsIndepSet (I : Set (Fin m))
  let P₂ : Finset (Finset (Fin (m + 2))) :=
    Finset.univ.filter fun I : Finset (Fin (m + 2)) ↦
      (pathGraph (m + 2)).IsIndepSet (I : Set (Fin (m + 2)))
  let S₁ : Finset (Finset (Fin (m + 3))) := S.filter fun I ↦ (0 : Fin (m + 3)) ∈ I
  let S₀ : Finset (Finset (Fin (m + 3))) := S.filter fun I ↦ (0 : Fin (m + 3)) ∉ I
  have hsplit : S₁.card + S₀.card = S.card := Finset.card_filter_add_card_filter_not _
  let emb₀ : Finset (Fin (m + 2)) ↪ Finset (Fin (m + 3)) :=
    ⟨fun I ↦ I.map (Fin.succEmb (m + 2)), fun _ _ h ↦ Finset.map_injective _ h⟩
  have hemb₀ (I : Finset (Fin (m + 2))) : emb₀ I = I.map (Fin.succEmb (m + 2)) := rfl
  have hS₀ : S₀ = P₂.map emb₀ := by
    ext J
    simp only [S₀, S, P₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb₀]
    constructor
    · rintro ⟨hJ, h0⟩
      have hpos : ∀ x ∈ J, 0 < x.val := fun x hx ↦
        Nat.pos_of_ne_zero fun hv ↦ h0 ((Fin.ext hv : x = 0) ▸ hx)
      let I : Finset (Fin (m + 2)) :=
        J.preimage (Fin.succEmb (m + 2)) (Fin.succEmb (m + 2)).injective.injOn
      have hImap : I.map (Fin.succEmb (m + 2)) = J := by
        ext x
        simp only [I, Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
        have hxpos := hpos x hx
        have hlt : x.val - 1 < m + 2 := by have := x.isLt; omega
        have hsu : Fin.succEmb (m + 2) ⟨x.val - 1, hlt⟩ = x := Fin.ext (by simp; omega)
        exact ⟨⟨x.val - 1, hlt⟩, hsu.symm ▸ hx, hsu⟩
      refine ⟨I, (isIndepSet_pathGraph_iff (m + 2) I).mpr fun u hu v hv huv ↦ ?_, hImap⟩
      have huJ : u.succ ∈ J := hImap ▸ Finset.mem_map_of_mem (Fin.succEmb (m + 2)) hu
      have hvJ : v.succ ∈ J := hImap ▸ Finset.mem_map_of_mem (Fin.succEmb (m + 2)) hv
      have hlt : u.val + 1 < m + 2 := by rw [huv]; exact v.isLt
      have hsucc_eq : u.succ + 1 = v.succ := by
        ext
        rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
        simp [huv]
      exact (isIndepSet_cycleGraph_iff (by omega) J).mp hJ u.succ huJ (hsucc_eq ▸ hvJ)
    · rintro ⟨I, hI, rfl⟩
      refine ⟨(isIndepSet_cycleGraph_iff (by omega) (I.map (Fin.succEmb (m + 2)))).mpr ?_, ?_⟩
      · intro x hx hx1
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, hv_eq⟩ := Finset.mem_map.mp hx1
        have hsuccu : (Fin.succEmb (m + 2) u).val = u.val + 1 := rfl
        have hsuccv : (Fin.succEmb (m + 2) v).val = v.val + 1 := rfl
        by_cases hlast : u.val + 1 < m + 2
        · have hval := congrArg Fin.val hv_eq
          rw [Fin.val_add_one_of_lt (by simp only [Fin.lt_def, Fin.val_last]; omega),
            hsuccu, hsuccv] at hval
          exact (isIndepSet_pathGraph_iff (m + 2) I).mp hI u hu v hv (by omega)
        · have hu_last : Fin.succEmb (m + 2) u = Fin.last (m + 2) := Fin.ext (by
            rw [hsuccu, Fin.val_last]; have := u.isLt; omega)
          rw [hu_last, Fin.last_add_one] at hv_eq
          have h0 := congrArg Fin.val hv_eq
          rw [Fin.val_zero, hsuccv] at h0
          omega
      · intro h0
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h0
        exact Fin.succ_ne_zero u hu
  let ι : Fin m ↪ Fin (m + 3) :=
    ⟨fun u ↦ ⟨u.val + 2, by omega⟩, fun _ _ h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega)⟩
  have hι (u : Fin m) : (ι u).val = u.val + 2 := rfl
  have h0_not_mem (I : Finset (Fin m)) : (0 : Fin (m + 3)) ∉ I.map ι := by
    intro hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
    have hval := congrArg Fin.val hu
    rw [hι, Fin.val_zero] at hval
    omega
  let emb₁ : Finset (Fin m) ↪ Finset (Fin (m + 3)) :=
    ⟨fun I ↦ insert 0 (I.map ι), fun I₁ I₂ h ↦ by
      have h' := congrArg (fun s ↦ s.erase 0) h
      rw [Finset.erase_insert (h0_not_mem I₁), Finset.erase_insert (h0_not_mem I₂)] at h'
      exact Finset.map_injective ι h'⟩
  have hemb₁ (I : Finset (Fin m)) : emb₁ I = insert 0 (I.map ι) := rfl
  have hS₁ : S₁ = P₀.map emb₁ := by
    ext J
    simp only [S₁, S, P₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb₁]
    constructor
    · rintro ⟨hJ, h0⟩
      have hcyc := (isIndepSet_cycleGraph_iff (by omega) J).mp hJ
      have h1_not : (1 : Fin (m + 3)) ∉ J := by
        simpa using hcyc 0 h0
      have hlast_not : Fin.last (m + 2) ∉ J := fun hlast ↦
        hcyc (Fin.last (m + 2)) hlast (by rw [Fin.last_add_one]; exact h0)
      have h1val : ((1 : Fin (m + 3)) : ℕ) = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hbounds : ∀ x ∈ J.erase 0, 2 ≤ x.val ∧ x.val < m + 2 := fun x hx ↦ by
        rw [Finset.mem_erase] at hx
        have hx0 : x.val ≠ 0 := fun hv ↦ hx.1 (Fin.ext hv)
        have hx1 : x.val ≠ 1 := fun hv ↦
          h1_not ((Fin.ext (hv.trans h1val.symm) : x = 1) ▸ hx.2)
        have hxlast : x.val ≠ m + 2 := fun hv ↦ hlast_not ((Fin.ext hv : x = Fin.last _) ▸ hx.2)
        have := x.isLt
        omega
      let I : Finset (Fin m) := (J.erase 0).preimage ι ι.injective.injOn
      have hImap : I.map ι = J.erase 0 := by
        ext x
        simp only [I, Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
        obtain ⟨hx2, hxlt⟩ := hbounds x hx
        have hix : ι ⟨x.val - 2, by omega⟩ = x := Fin.ext (by rw [hι]; dsimp only; omega)
        exact ⟨⟨x.val - 2, by omega⟩, hix.symm ▸ hx, hix⟩
      refine ⟨I, (isIndepSet_pathGraph_iff m I).mpr fun u hu v hv huv ↦ ?_,
        by rw [hImap, Finset.insert_erase h0]⟩
      have huJ : ι u ∈ J := Finset.erase_subset _ _ (hImap ▸ Finset.mem_map_of_mem ι hu)
      have hvJ : ι v ∈ J := Finset.erase_subset _ _ (hImap ▸ Finset.mem_map_of_mem ι hv)
      have hlt : ι u < Fin.last (m + 2) := by
        simp only [Fin.lt_def, Fin.val_last]
        rw [hι]
        omega
      have hsucc_eq : ι u + 1 = ι v := by
        ext
        rw [Fin.val_add_one_of_lt hlt, hι, hι]
        omega
      exact hcyc (ι u) huJ (hsucc_eq ▸ hvJ)
    · rintro ⟨I, hI, rfl⟩
      refine ⟨(isIndepSet_cycleGraph_iff (by omega) (insert 0 (I.map ι))).mpr ?_,
        Finset.mem_insert_self _ _⟩
      have h1val : ((1 : Fin (m + 3)) : ℕ) = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      intro x hx hx1
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hx1 with h01 | hx1'
        · have hval := congrArg Fin.val h01
          rw [zero_add, h1val, Fin.val_zero] at hval
          omega
        · obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hx1'
          have hval := congrArg Fin.val hv
          rw [zero_add, h1val, hι] at hval
          omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx'
        have hlt : (ι u : Fin (m + 3)) < Fin.last (m + 2) := by
          simp only [Fin.lt_def, Fin.val_last]
          rw [hι]
          omega
        have hsucc_val : (ι u + 1).val = u.val + 3 := by
          rw [Fin.val_add_one_of_lt hlt, hι]
        rcases Finset.mem_insert.mp hx1 with h01 | hx1'
        · have hval := congrArg Fin.val h01
          rw [hsucc_val, Fin.val_zero] at hval
          omega
        · obtain ⟨v, hv, hv_eq⟩ := Finset.mem_map.mp hx1'
          have hval := congrArg Fin.val hv_eq
          rw [hsucc_val, hι] at hval
          exact (isIndepSet_pathGraph_iff m I).mp hI u hu v hv (by omega)
  rw [← hsplit, hS₀, hS₁, Finset.card_map, Finset.card_map]
  change P₀.card + P₂.card = Nat.lucas (m + 3)
  rw [card_filter_isIndepSet_pathGraph m, card_filter_isIndepSet_pathGraph (m + 2),
    show m + 2 + 2 = (m + 2) + 2 from rfl, Nat.lucas_succ_eq_fib_add_fib_add_two (m + 2)]

/-- **Lucas enumeration of cycle-graph independent sets:** for every `2 ≤ n`, the number of
independent sets of `cycleGraph n` equals `Nat.lucas n`. -/
theorem card_filter_isIndepSet_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦
        (cycleGraph n).IsIndepSet (I : Set (Fin n))).card =
      Nat.lucas n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Nat.lucas_two]
    decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    exact card_filter_isIndepSet_cycleGraph_add_three m

/-- For `2 ≤ n`, the number of independent sets of `cycleGraph n` of cardinality at least `2`
equals `Nat.lucas n - n - 1`. -/
theorem card_filter_isIndepSet_cycleGraph_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦
        (cycleGraph n).IsIndepSet (I : Set (Fin n)) ∧ 2 ≤ I.card).card =
      Nat.lucas n - n - 1 := by
  rw [card_filter_isIndepSet_ge_two (cycleGraph n), card_filter_isIndepSet_cycleGraph hn,
    Fintype.card_fin]

private lemma add_three_le_lucas_of_four_le {n : ℕ} (hn : 4 ≤ n) : n + 3 ≤ Nat.lucas n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have h3 : Nat.lucas 3 = 4 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    have h4 : Nat.lucas 4 = 7 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, h3]
    rw [Nat.zero_add]
    omega
  | succ k ih =>
    have h1 := Nat.one_le_lucas (k + 3)
    have hstep : Nat.lucas (k + 1 + 4) = Nat.lucas (k + 3) + Nat.lucas (k + 4) := by
      rw [show k + 1 + 4 = (k + 3) + 2 from rfl, Nat.lucas_add_two,
        show k + 3 + 1 = k + 4 from rfl]
    omega

/-- For every `4 ≤ n`, `cycleGraph n` admits at least two independent sets of cardinality at
least `2`. -/
theorem isIndepSet_cycleGraph_nonempty_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ (Finset.univ.filter fun I : Finset (Fin n) ↦
        (cycleGraph n).IsIndepSet (I : Set (Fin n)) ∧ 2 ≤ I.card).card := by
  rw [card_filter_isIndepSet_cycleGraph_ge_two (by omega)]
  have hle := add_three_le_lucas_of_four_le hn
  omega

/-- For every `4 ≤ n`, the pair `{0, 2}` is an explicit `2`-element independent set of
`cycleGraph n`. -/
theorem isIndepSet_cycleGraph_pair_zero_two {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).IsIndepSet (({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) : Set (Fin n)) ∧
      ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 2 := by
  refine ⟨(isIndepSet_cycleGraph_iff_val (by omega) _).mpr ?_, ?_⟩
  · intro u hu v hv hmod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      · dsimp only at hmod
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
  · exact Finset.card_pair (by simp [Fin.ext_iff])

end CycleGraph

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active `n = 4` non-vacuity and separation witness: `{0, 2}` is a `2`-element independent set
of both `cycleGraph 4` and `pathGraph 4`, whereas `{0, 1}` is independent in neither. -/
theorem cycleGraph_indepSet_witness_fin_four :
    let Ipos : Finset (Fin 4) := {0, 2}
    let Ineg : Finset (Fin 4) := {0, 1}
    (cycleGraph 4).IsIndepSet (Ipos : Set (Fin 4)) ∧ 2 ≤ Ipos.card ∧
      ¬ (cycleGraph 4).IsIndepSet (Ineg : Set (Fin 4)) ∧
      (pathGraph 4).IsIndepSet (Ipos : Set (Fin 4)) ∧
      ¬ (pathGraph 4).IsIndepSet (Ineg : Set (Fin 4)) := by
  decide

/-- Sharpness witness for `2 ≤ n` at `n = 1`: `cycleGraph 1 = ⊥` has `2` independent sets while
`Nat.lucas 1 = 1`, and `I = {0}` is independent in `cycleGraph 1` yet violates both
`∀ u ∈ I, u + 1 ∉ I` and `I.card ≤ 1 - 1`. -/
theorem cycleGraph_indepSet_sharpness_fin_one :
    (Finset.univ.filter fun I : Finset (Fin 1) ↦
        (cycleGraph 1).IsIndepSet (I : Set (Fin 1))).card = 2 ∧
      Nat.lucas 1 = 1 ∧
      (Finset.univ.filter fun I : Finset (Fin 1) ↦
          (cycleGraph 1).IsIndepSet (I : Set (Fin 1))).card ≠ Nat.lucas 1 ∧
      (cycleGraph 1).IsIndepSet (({0} : Finset (Fin 1)) : Set (Fin 1)) ∧
      ¬ (∀ u ∈ ({0} : Finset (Fin 1)), u + 1 ∉ ({0} : Finset (Fin 1))) ∧
      ¬ (({0} : Finset (Fin 1)).card ≤ 1 - 1) := by
  have hcard : (Finset.univ.filter fun I : Finset (Fin 1) ↦
      (cycleGraph 1).IsIndepSet (I : Set (Fin 1))).card = 2 := by decide
  have hl : Nat.lucas 1 = 1 := Nat.lucas_one
  refine ⟨hcard, hl, by omega, by decide, by decide, by decide⟩

/-- Sharpness witness for `4 ≤ n` at `n = 3`: `cycleGraph 3 = ⊤` has zero independent sets of
cardinality at least `2`. -/
theorem cycleGraph_indepSet_ge_two_sharpness_fin_three :
    (Finset.univ.filter fun I : Finset (Fin 3) ↦
        (cycleGraph 3).IsIndepSet (I : Set (Fin 3)) ∧ 2 ≤ I.card).card = 0 := by
  decide

end Witnesses

end SimpleGraph
