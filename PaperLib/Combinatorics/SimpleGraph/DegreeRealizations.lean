module

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.GaleRyser.Realization

/-!
# Bounded Erdős–Gallai, Bipartite Gale–Ryser, Forest, and Multigraph Degree Realizations

Degree-sequence realization characterizations and truncation corollaries extending
`PaperLib.Combinatorics.SimpleGraph.ErdosGallai` across four classical graph classes:
1. **Simple graphs**: truncation lemmas for `SimpleGraph.IsErdosGallaiPrefix`, bounded-degree
   (`1 ≤ k ≤ min Δ n`) and unsorted `Tuple.sortDesc` forms of the Erdős–Gallai theorem, and
   `Equiv` transfer to arbitrary finite vertex types.
2. **Forced-bipartite simple graphs**: `{0, 1}`-matrix equivalence, Gale–Ryser prefix-sum criteria,
   and column-degree truncation (`1 ≤ k ≤ Δ - 1`).
3. **Forests and forced-bipartite forests**: evenness and support-size characterizations of acyclic
   realizations on finite vertex types.
4. **Multigraphs and loopless multigraphs**: parity criterion, Hakimi's dominance theorem, and
   hierarchy separation witnesses.

## Main declarations

* `SimpleGraph.isErdosGallaiPrefix_zero`, `SimpleGraph.isErdosGallaiPrefix_of_max_lt`,
  `SimpleGraph.isErdosGallaiPrefix_of_antitone_of_lt`,
  `SimpleGraph.isGraphical_iff_erdosGallai_antitone`, `SimpleGraph.isGraphical_iff_erdosGallai`,
  `SimpleGraph.isGraphical_iff_erdosGallai_le`, `SimpleGraph.isGraphical_iff_erdosGallai_of_equiv`.
* `SimpleGraph.IsBipartiteGraphical`, `SimpleGraph.isBipartiteGraphical_iff_galeRyser`,
  `SimpleGraph.isBipartiteGraphical_iff_galeRyser_le`.
* `SimpleGraph.IsForestRealizable`, `SimpleGraph.isForestRealizable_iff_even_and_sum_le`,
  `SimpleGraph.IsBipartiteForestRealizable`, `SimpleGraph.isBipartiteForestRealizable_iff`.
* `Graph.IsDegreeRealizable`, `Graph.isDegreeRealizable_iff_even`,
  `Graph.IsLooplessDegreeRealizable`, `Graph.isLooplessDegreeRealizable_iff`.

## References

* Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, Varun Srikanth, *Constructing bounded
  degree graphs with prescribed degree and neighbor degree sequences*, arXiv:2109.12993 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Graph Sym2

universe u

private lemma sum_update_sub {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) {a : α} {k : ℕ} (hk : k ≤ f a) :
    ∑ x, Function.update f a (f a - k) x + k = ∑ x, f x := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ f (mem_univ a)]
  have hrest : ∑ x ∈ univ.erase a, Function.update f a (f a - k) x = ∑ x ∈ univ.erase a, f x :=
    sum_congr rfl fun x hx ↦ Function.update_of_ne (mem_erase.mp hx).1 _ _
  rw [Function.update_self, hrest]; omega

private lemma sum_update_two_sub {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) {a b : α} (hab : a ≠ b) (ha : 1 ≤ f a) (hb : 1 ≤ f b) :
    ∑ x, Function.update (Function.update f a (f a - 1)) b (f b - 1) x + 2 = ∑ x, f x := by
  have h1 := sum_update_sub (Function.update f a (f a - 1)) (a := b) (k := 1)
    (by rw [Function.update_of_ne hab.symm]; exact hb)
  rw [Function.update_of_ne hab.symm] at h1
  have h2 := sum_update_sub f (a := a) (k := 1) ha
  omega

private lemma sum_eq_card_pos_of_le_one {α : Type*} [Fintype α] {f : α → ℕ}
    (hf : ∀ a, f a ≤ 1) : ∑ a, f a = #(univ.filter fun a ↦ 0 < f a) := by
  have hs : ∑ a, f a = ∑ a ∈ univ.filter (fun a ↦ 0 < f a), f a :=
    (sum_subset (filter_subset _ _) fun a _ ha ↦ by
      simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at ha; exact ha).symm
  have hc : ∀ a ∈ univ.filter (fun a ↦ 0 < f a), f a = 1 := fun a ha ↦ by
    rw [mem_filter] at ha; have := hf a; omega
  rw [hs, sum_congr rfl hc, sum_const, smul_eq_mul, mul_one]

namespace SimpleGraph

private lemma ncard_neighborSet_comap {A B : Type*} (e : A ≃ B) (G : SimpleGraph B) (a : A) :
    ((G.comap e).neighborSet a).ncard = (G.neighborSet (e a)).ncard := by
  have hset : (G.comap e).neighborSet a = e.symm '' G.neighborSet (e a) := by
    ext x; simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective]

private lemma finite_neighborSet_comap {A B : Type*} (e : A ≃ B) (G : SimpleGraph B) (a : A)
    (h : (G.neighborSet (e a)).Finite) : ((G.comap e).neighborSet a).Finite := by
  have hset : (G.comap e).neighborSet a = e.symm '' G.neighborSet (e a) := by
    ext x; simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hset]
  exact h.image e.symm

private lemma ncard_neighborSet_sup_edge {V : Type*} [Finite V]
    (G : SimpleGraph V) {u w : V} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ((G ⊔ SimpleGraph.edge u w).neighborSet u).ncard = (G.neighborSet u).ncard + 1 ∧
      ((G ⊔ SimpleGraph.edge u w).neighborSet w).ncard = (G.neighborSet w).ncard + 1 ∧
      ∀ x, x ≠ u → x ≠ w →
        ((G ⊔ SimpleGraph.edge u w).neighborSet x).ncard = (G.neighborSet x).ncard := by
  classical
  cases nonempty_fintype V
  have hNu : (G ⊔ SimpleGraph.edge u w).neighborFinset u = insert w (G.neighborFinset u) := by
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, sup_adj, edge_adj]; grind
  have hNw : (G ⊔ SimpleGraph.edge u w).neighborFinset w = insert u (G.neighborFinset w) := by
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, sup_adj, edge_adj]; grind
  refine ⟨?_, ?_, fun x _ _ ↦ ?_⟩
  · rw [G.ncard_neighborSet u, (G ⊔ SimpleGraph.edge u w).ncard_neighborSet u,
      ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hNu,
      card_insert_of_notMem (by simpa [mem_neighborFinset] using hnadj)]
  · rw [G.ncard_neighborSet w, (G ⊔ SimpleGraph.edge u w).ncard_neighborSet w,
      ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hNw,
      card_insert_of_notMem (by simpa [mem_neighborFinset, G.adj_comm] using hnadj)]
  · have hNx : (G ⊔ SimpleGraph.edge u w).neighborFinset x = G.neighborFinset x := by
      ext z; simp only [mem_neighborFinset, sup_adj, edge_adj]; grind
    rw [G.ncard_neighborSet x, (G ⊔ SimpleGraph.edge u w).ncard_neighborSet x,
      ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hNx]

/-! ### 1. Bounded-degree and unsorted Erdős–Gallai extensions -/

/-- At `k = 0`, the prefix Erdős–Gallai inequality holds trivially for every sequence. -/
theorem isErdosGallaiPrefix_zero {n : ℕ} (d : Fin n → ℕ) : IsErdosGallaiPrefix d 0 := by
  simp [isErdosGallaiPrefix_iff]

private lemma card_filter_fin_lt (n k : ℕ) :
    #(univ.filter fun i : Fin n ↦ i.val < k) = min n k := by
  rw [show (univ.filter fun i : Fin n ↦ i.val < k) = univ.map (Fin.castLEEmb (min_le_left n k)) by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (Nat.lt_min.mp j.isLt).2⟩, card_map, card_fin]

/-- **Erdős–Gallai truncation lemma**: if `∀ i, d i < k`, then `IsErdosGallaiPrefix d k`. -/
theorem isErdosGallaiPrefix_of_max_lt {n : ℕ} {d : Fin n → ℕ} {k : ℕ} (hd : ∀ i, d i < k) :
    IsErdosGallaiPrefix d k := by
  rw [isErdosGallaiPrefix_def]
  calc (∑ i : Fin n with i.val < k, d i)
      ≤ ∑ _i : Fin n with _i.val < k, (k - 1) := sum_le_sum fun i _ ↦ by have := hd i; omega
    _ = #(univ.filter fun i : Fin n ↦ i.val < k) * (k - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ k * (k - 1) := by
          rw [card_filter_fin_lt]; exact Nat.mul_le_mul_right (k - 1) (min_le_right n k)
    _ ≤ k * (k - 1) + ∑ j : Fin n with k ≤ j.val, min k (d j) := Nat.le_add_right _ _

/-- Antitone form of the Erdős–Gallai truncation lemma: if `d : Fin n → ℕ` is antitone, `0 < n`,
and `d ⟨0, hn⟩ < k`, then `IsErdosGallaiPrefix d k` holds. -/
theorem isErdosGallaiPrefix_of_antitone_of_lt {n : ℕ} {d : Fin n → ℕ} {k : ℕ}
    (hd : Antitone d) (hn : 0 < n) (hd0 : d ⟨0, hn⟩ < k) : IsErdosGallaiPrefix d k :=
  isErdosGallaiPrefix_of_max_lt fun i ↦ lt_of_le_of_lt (hd (Fin.le_def.mpr (Nat.zero_le i.val))) hd0

/-- **Erdős–Gallai Theorem (antitone `1 ≤ k ≤ n` form)**: a nonincreasing sequence `d : Fin n → ℕ`
is graphical iff `∑ i, d i` is even and `IsErdosGallaiPrefix d k` holds for all `1 ≤ k ≤ n`. -/
theorem isGraphical_iff_erdosGallai_antitone {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d) :
    IsGraphical d ↔ Even (∑ i, d i) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix d k := by
  refine ⟨fun h ↦ ⟨h.even_sum, fun k _ _ ↦ h.isErdosGallaiPrefix k⟩, fun ⟨heven, hpref⟩ ↦ ?_⟩
  rw [← isErdosGallai_iff_isGraphical hd]
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨hd, heven, fun i ↦ i.elim0, fun k hk1 hk0 ↦ by omega⟩
  · by_cases hn1 : n = 1
    · subst hn1
      have h1 := (isErdosGallaiPrefix_iff d 1).mp (hpref 1 le_rfl le_rfl)
      have hfilt1 : (univ.filter fun i : Fin 1 ↦ i.val < 1) = {0} := by
        ext i; fin_cases i; simp
      have hfilt2 : (univ.filter fun i : Fin 1 ↦ 1 ≤ i.val) = ∅ := by
        ext i; fin_cases i; simp
      rw [hfilt1, hfilt2, sum_singleton, sum_empty] at h1
      refine ⟨hd, heven, Fin.forall_fin_one.mpr (by omega), fun k hk1 hk1' ↦ ?_⟩
      obtain rfl : k = 1 := by omega
      exact hpref 1 le_rfl le_rfl
    · exact (isErdosGallai_iff_of_two_le (by omega) hd).mpr
        ⟨heven, fun k hk1 hkn ↦ hpref k hk1 (by omega)⟩

/-- **Erdős–Gallai Theorem (general unsorted form)**: `d : Fin n → ℕ` is graphical if and only if
`∑ i, d i` is even and `d ∘ Tuple.sortDesc d` satisfies `IsErdosGallaiPrefix` for `1 ≤ k ≤ n`. -/
theorem isGraphical_iff_erdosGallai {n : ℕ} (d : Fin n → ℕ) :
    IsGraphical d ↔
      Even (∑ i, d i) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix (d ∘ Tuple.sortDesc d) k := by
  rw [← isGraphical_comp_equiv (Tuple.sortDesc d) d,
    isGraphical_iff_erdosGallai_antitone (Tuple.antitone_sortDesc d),
    show ∑ i, (d ∘ Tuple.sortDesc d) i = ∑ i, d i from Equiv.sum_comp (Tuple.sortDesc d) d]

/-- **Bounded-degree Erdős–Gallai corollary**: if `∀ i, d i ≤ Δ`, graphicality of `d : Fin n → ℕ`
only requires checking `IsErdosGallaiPrefix (d ∘ Tuple.sortDesc d) k` for `1 ≤ k ≤ min Δ n`. -/
theorem isGraphical_iff_erdosGallai_le {n Δ : ℕ} (d : Fin n → ℕ) (hΔ : ∀ i, d i ≤ Δ) :
    IsGraphical d ↔ Even (∑ i, d i) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ min Δ n → IsErdosGallaiPrefix (d ∘ Tuple.sortDesc d) k := by
  rw [isGraphical_iff_erdosGallai]
  refine and_congr_right fun _ ↦ ⟨fun h k hk1 hkm ↦ h k hk1 (hkm.trans (min_le_right Δ n)),
    fun h k hk1 hkn ↦ ?_⟩
  by_cases hkΔ : k ≤ Δ
  · exact h k hk1 (le_min hkΔ hkn)
  · exact isErdosGallaiPrefix_of_max_lt fun i ↦ lt_of_le_of_lt (hΔ _) (by omega)

/-- Universe-polymorphic Erdős–Gallai bridge along an equivalence `e : Fin n ≃ V`. -/
theorem isGraphical_iff_erdosGallai_of_equiv {V : Type*} {n : ℕ} (e : Fin n ≃ V) (d : V → ℕ) :
    IsGraphical d ↔ Even (∑ i, d (e i)) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix ((d ∘ e) ∘ Tuple.sortDesc (d ∘ e)) k := by
  rw [← isGraphical_comp_equiv e d, isGraphical_iff_erdosGallai]; rfl

/-! ### 2. Forced-bipartite simple graphs and Gale–Ryser truncation -/

/-- Two degree functions `r : U → ℕ` and `c : W → ℕ` are *bipartite-graphical* if there exists a
simple graph `G` on `U ⊕ W` with finite neighborhoods and no edges inside `U` or inside `W` whose
neighbor-set cardinalities on `U` and `W` equal `r` and `c`. -/
def IsBipartiteGraphical {U W : Type*} (r : U → ℕ) (c : W → ℕ) : Prop :=
  ∃ G : SimpleGraph (U ⊕ W), (∀ u₁ u₂, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧
    (∀ w₁ w₂, ¬ G.Adj (.inr w₁) (.inr w₂)) ∧ (∀ x, (G.neighborSet x).Finite) ∧
    (∀ u, (G.neighborSet (.inl u)).ncard = r u) ∧ (∀ w, (G.neighborSet (.inr w)).ncard = c w)

/-- Unfolding characterization of `SimpleGraph.IsBipartiteGraphical`. -/
theorem isBipartiteGraphical_def {U W : Type*} (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteGraphical r c ↔ ∃ G : SimpleGraph (U ⊕ W),
      (∀ u₁ u₂, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧ (∀ w₁ w₂, ¬ G.Adj (.inr w₁) (.inr w₂)) ∧
      (∀ x, (G.neighborSet x).Finite) ∧
      (∀ u, (G.neighborSet (.inl u)).ncard = r u) ∧ (∀ w, (G.neighborSet (.inr w)).ncard = c w) :=
  Iff.rfl

/-- Simp-normal unfolding of `SimpleGraph.IsBipartiteGraphical`. -/
@[simp, grind =]
theorem isBipartiteGraphical_iff {U W : Type*} (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteGraphical r c ↔ ∃ G : SimpleGraph (U ⊕ W),
      (∀ u₁ u₂, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧ (∀ w₁ w₂, ¬ G.Adj (.inr w₁) (.inr w₂)) ∧
      (∀ x, (G.neighborSet x).Finite) ∧
      (∀ u, (G.neighborSet (.inl u)).ncard = r u) ∧ (∀ w, (G.neighborSet (.inr w)).ncard = c w) :=
  Iff.rfl

/-- Every bipartite-graphical pair `(r, c)` yields a graphical combined sequence `Sum.elim r c`. -/
theorem IsBipartiteGraphical.isGraphical {U W : Type*} {r : U → ℕ} {c : W → ℕ}
    (h : IsBipartiteGraphical r c) : IsGraphical (Sum.elim r c) := by
  rcases h with ⟨G, _, _, _, hr, hc⟩
  exact ⟨G, fun x ↦ by cases x with | inl u => exact hr u | inr w => exact hc w⟩

private lemma isBipartiteGraphical_swap {U W : Type*} {r : U → ℕ} {c : W → ℕ}
    (h : IsBipartiteGraphical r c) : IsBipartiteGraphical c r := by
  rcases h with ⟨G, hU, hW, hfin, hr, hc⟩
  refine ⟨G.comap (Equiv.sumComm W U), fun w₁ w₂ hw ↦ hW w₁ w₂ hw, fun u₁ u₂ hu ↦ hU u₁ u₂ hu,
    fun x ↦ finite_neighborSet_comap (Equiv.sumComm W U) G x (hfin _),
    fun w ↦ ncard_neighborSet_comap (Equiv.sumComm W U) G (.inl w) |>.trans (hc w),
    fun u ↦ ncard_neighborSet_comap (Equiv.sumComm W U) G (.inr u) |>.trans (hr u)⟩

/-- Symmetry of `IsBipartiteGraphical` under swapping `U` and `W`. -/
theorem isBipartiteGraphical_comm {U W : Type*} (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteGraphical r c ↔ IsBipartiteGraphical c r :=
  ⟨isBipartiteGraphical_swap, isBipartiteGraphical_swap⟩

private lemma isBipartiteGraphical_pullback {U U' W W' : Type*}
    (eU : U ≃ U') (eW : W ≃ W') {r : U' → ℕ} {c : W' → ℕ}
    (h : IsBipartiteGraphical r c) : IsBipartiteGraphical (r ∘ eU) (c ∘ eW) := by
  rcases h with ⟨G, hU', hW', hfin, hr, hc⟩
  let e := Equiv.sumCongr eU eW
  refine ⟨G.comap e, fun u₁ u₂ hu ↦ hU' (eU u₁) (eU u₂) hu, fun w₁ w₂ hw ↦ hW' (eW w₁) (eW w₂) hw,
    fun x ↦ finite_neighborSet_comap e G x (hfin _),
    fun u ↦ ncard_neighborSet_comap e G (.inl u) |>.trans (hr (eU u)),
    fun w ↦ ncard_neighborSet_comap e G (.inr w) |>.trans (hc (eW w))⟩

/-- Invariance of `IsBipartiteGraphical` under relabeling both vertex parts by equivalences. -/
theorem isBipartiteGraphical_comp_equiv {U U' W W' : Type*}
    (eU : U ≃ U') (eW : W ≃ W') (r : U' → ℕ) (c : W' → ℕ) :
    IsBipartiteGraphical (r ∘ eU) (c ∘ eW) ↔ IsBipartiteGraphical r c := by
  refine ⟨fun h ↦ ?_, isBipartiteGraphical_pullback eU eW⟩
  have h' := isBipartiteGraphical_pullback eU.symm eW.symm h
  rwa [show (r ∘ eU) ∘ eU.symm = r from funext fun x ↦ congrArg r (eU.apply_symm_apply x),
    show (c ∘ eW) ∘ eW.symm = c from funext fun y ↦ congrArg c (eW.apply_symm_apply y)] at h'

/-- The all-zero pair of sequences is bipartite-graphical on any pair of vertex types. -/
theorem isBipartiteGraphical_zero {U W : Type*} :
    IsBipartiteGraphical (0 : U → ℕ) (0 : W → ℕ) :=
  ⟨⊥, fun _ _ ↦ id, fun _ _ ↦ id, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

private def bipartiteOfMatrix {U W : Type*} (A : Matrix U W ℕ) : SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w => A u w = 1 | .inr w, .inl u => A u w = 1 | _, _ => False
  symm := ⟨by rintro (u | w) (u' | w') <;> simp⟩
  loopless := ⟨by rintro (u | w) <;> simp⟩

/-- On finite vertex parts `U` and `W`, `IsBipartiteGraphical r c` is equivalent to the existence
of a `{0, 1}`-valued matrix `A : Matrix U W ℕ` with row sums `r` and column sums `c`. -/
theorem isBipartiteGraphical_iff_exists_isZeroOneValued {U W : Type*} [Fintype U] [Fintype W]
    (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteGraphical r c ↔
      ∃ A : Matrix U W ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  classical
  constructor
  · rintro ⟨G, hU, hW, _, hr, hc⟩
    let A : Matrix U W ℕ := Matrix.of fun u w ↦ if G.Adj (.inl u) (.inr w) then 1 else 0
    refine ⟨A, fun u w ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> simp, ?_, ?_⟩
    · ext u; rw [Matrix.rowSum_apply, ← hr u, G.ncard_neighborSet, ← card_neighborFinset_eq_degree]
      have hbij : G.neighborFinset (.inl u) =
          (univ.filter fun w : W ↦ G.Adj (.inl u) (.inr w)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x with
        | inl u' => simp [mem_neighborFinset, hU u u'] | inr w => simp [mem_neighborFinset]
      rw [hbij, card_map, card_filter]; rfl
    · ext w; rw [Matrix.colSum_apply, ← hc w, G.ncard_neighborSet, ← card_neighborFinset_eq_degree]
      have hbij : G.neighborFinset (.inr w) =
          (univ.filter fun u : U ↦ G.Adj (.inl u) (.inr w)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x with
        | inl u => simp [mem_neighborFinset, G.adj_comm]
        | inr w' => simp [mem_neighborFinset, hW w w']
      rw [hbij, card_map, card_filter]; rfl
  · rintro ⟨A, hA, rfl, rfl⟩
    refine ⟨bipartiteOfMatrix A, fun _ _ ↦ id, fun _ _ ↦ id, fun _ ↦ Set.toFinite _,
      fun u ↦ ?_, fun w ↦ ?_⟩
    · rw [Matrix.rowSum_apply, (bipartiteOfMatrix A).ncard_neighborSet,
        ← card_neighborFinset_eq_degree, show (bipartiteOfMatrix A).neighborFinset (.inl u) =
          (univ.filter fun w : W ↦ A u w = 1).map ⟨Sum.inr, Sum.inr_injective⟩ by
          ext x; rw [mem_neighborFinset]; cases x <;> simp [bipartiteOfMatrix], card_map,
        card_filter]
      exact sum_congr rfl fun w _ ↦ by rcases hA u w with h | h <;> simp [h]
    · rw [Matrix.colSum_apply, (bipartiteOfMatrix A).ncard_neighborSet,
        ← card_neighborFinset_eq_degree, show (bipartiteOfMatrix A).neighborFinset (.inr w) =
          (univ.filter fun u : U ↦ A u w = 1).map ⟨Sum.inl, Sum.inl_injective⟩ by
          ext x; rw [mem_neighborFinset]; cases x <;> simp [bipartiteOfMatrix], card_map,
        card_filter]
      exact sum_congr rfl fun u _ ↦ by rcases hA u w with h | h <;> simp [h]

/-- **Gale–Ryser truncation lemma**: if `∑ i, r i ≤ ∑ j, c j` and `∀ j, c j ≤ k`, then
`(∑ i : Fin m with i.1 < k, r i) ≤ ∑ j : Fin n, min k (c j)`. -/
theorem galeRyser_le_of_forall_le {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ} {k : ℕ}
    (hsum : ∑ i, r i ≤ ∑ j, c j) (hc : ∀ j, c j ≤ k) :
    (∑ i : Fin m with i.val < k, r i) ≤ ∑ j : Fin n, min k (c j) :=
  (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
    (hsum.trans_eq (sum_congr rfl fun j _ ↦ (min_eq_right (hc j)).symm))

/-- **Bipartite Gale–Ryser Theorem (antitone form)**: for `Antitone r`, `IsBipartiteGraphical r c`
holds iff `∑ i, r i = ∑ j, c j` and `(∑ i : Fin m with i.1 < k, r i) ≤ ∑ j : Fin n, min k (c j)`
for every `1 ≤ k ≤ m`. -/
theorem isBipartiteGraphical_iff_galeRyser_antitone {m n : ℕ} {r : Fin m → ℕ}
    (hr : Antitone r) (c : Fin n → ℕ) :
    IsBipartiteGraphical r c ↔ ∑ i, r i = ∑ j, c j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m → (∑ i : Fin m with i.val < k, r i) ≤ ∑ j : Fin n, min k (c j) := by
  rw [isBipartiteGraphical_iff_exists_isZeroOneValued,
    Matrix.exists_isZeroOneValued_antitone_iff hr]
  constructor
  · rintro ⟨_, hpref, hsum⟩
    refine ⟨hsum, fun k _ hkm ↦ ?_⟩
    have hk := hpref k hkm
    rwa [TauCeti.prefixSum_def, Matrix.prefixSum_conjugateTuple_eq_sum_min c hkm] at hk
  · rintro ⟨hsum, hineq⟩
    have hc_le : ∀ j, c j ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · intro j; have hsum0 : ∑ j' : Fin n, c j' = 0 := by simpa using hsum.symm
        exact Nat.le_zero.mpr (Finset.sum_eq_zero_iff.mp hsum0 j (mem_univ j))
      · intro j; by_contra hgt
        have hlt : ∑ j' : Fin n, min m (c j') < ∑ j' : Fin n, c j' :=
          sum_lt_sum (fun j' _ ↦ min_le_right m (c j')) ⟨j, mem_univ j, by omega⟩
        have hm_ineq := hineq m hm_pos le_rfl
        have hfull : (∑ i : Fin m with i.val < m, r i) = ∑ i : Fin m, r i :=
          sum_subset (filter_subset _ _) fun i _ hi ↦ by simp at hi
        omega
    refine ⟨hc_le, fun k hkm ↦ ?_, hsum⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [TauCeti.prefixSum_def]
    · rw [TauCeti.prefixSum_def, Matrix.prefixSum_conjugateTuple_eq_sum_min c hkm]
      exact hineq k hk_pos hkm

/-- **Bipartite Gale–Ryser Theorem (general unsorted form, `1 ≤ k ≤ m`)**: `IsBipartiteGraphical`
holds iff `∑ i, r i = ∑ j, c j` and every `1 ≤ k ≤ m` satisfies the prefix-sum bound on
`r ∘ Tuple.sortDesc r`. -/
theorem isBipartiteGraphical_iff_galeRyser {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    IsBipartiteGraphical r c ↔ ∑ i, r i = ∑ j, c j ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∑ i : Fin m with i.val < k, r (Tuple.sortDesc r i)) ≤ ∑ j : Fin n, min k (c j) := by
  rw [← isBipartiteGraphical_comp_equiv (Tuple.sortDesc r) (Equiv.refl (Fin n)) r c,
    show c ∘ Equiv.refl (Fin n) = c from rfl,
    isBipartiteGraphical_iff_galeRyser_antitone (Tuple.antitone_sortDesc r) c]
  dsimp only [Function.comp_apply]; rw [Equiv.sum_comp (Tuple.sortDesc r) r]

/-- **Bipartite Gale–Ryser Theorem (unbounded `1 ≤ k` form)**: `IsBipartiteGraphical r c` holds iff
`∑ i, r i = ∑ j, c j` and the Gale–Ryser inequality holds for all `k ≥ 1`. -/
theorem isBipartiteGraphical_iff_galeRyser_forall {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    IsBipartiteGraphical r c ↔ ∑ i, r i = ∑ j, c j ∧ ∀ k : ℕ, 1 ≤ k →
      (∑ i : Fin m with i.val < k, r (Tuple.sortDesc r i)) ≤ ∑ j : Fin n, min k (c j) := by
  refine ⟨fun h ↦ ?_, fun ⟨hsum, hall⟩ ↦
    (isBipartiteGraphical_iff_galeRyser r c).mpr ⟨hsum, fun k hk1 _ ↦ hall k hk1⟩⟩
  obtain ⟨A, hA, rfl, rfl⟩ := (isBipartiteGraphical_iff_exists_isZeroOneValued r c).mp h
  obtain ⟨hsum, hle⟩ := (isBipartiteGraphical_iff_galeRyser A.rowSum A.colSum).mp h
  refine ⟨hsum, fun k hk1 ↦ ?_⟩
  by_cases hkm : k ≤ m
  · exact hle k hk1 hkm
  · exact galeRyser_le_of_forall_le
      (by rw [Equiv.sum_comp (Tuple.sortDesc A.rowSum) A.rowSum, hsum])
      fun j ↦ (by simpa using hA.colSum_le_card j : A.colSum j ≤ m).trans (by omega)

/-- **Bounded-degree Bipartite Gale–Ryser corollary**: if `∀ j, c j ≤ Δ`, checking `1 ≤ k ≤ Δ - 1`
suffices for `IsBipartiteGraphical r c`. -/
theorem isBipartiteGraphical_iff_galeRyser_le {m n Δ : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hc : ∀ j, c j ≤ Δ) :
    IsBipartiteGraphical r c ↔ ∑ i, r i = ∑ j, c j ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Δ - 1 →
      (∑ i : Fin m with i.val < k, r (Tuple.sortDesc r i)) ≤ ∑ j : Fin n, min k (c j) := by
  rw [isBipartiteGraphical_iff_galeRyser_forall]
  refine and_congr_right fun hsum ↦ ⟨fun h k hk1 _ ↦ h k hk1, fun h k hk1 ↦ ?_⟩
  by_cases hkΔ : k ≤ Δ - 1
  · exact h k hk1 hkΔ
  · exact galeRyser_le_of_forall_le (by rw [Equiv.sum_comp (Tuple.sortDesc r) r, hsum])
      fun j ↦ (hc j).trans (by omega)

/-! ### 3. Forest and forced-bipartite forest degree sequences -/

/-- A function `d : V → ℕ` on a vertex type `V` is *forest-realizable* if there exists an acyclic
simple graph `G` on `V` with finite neighborhoods whose vertex neighbor-set cardinalities equal
`d`. -/
def IsForestRealizable {V : Type*} (d : V → ℕ) : Prop :=
  ∃ G : SimpleGraph V, G.IsAcyclic ∧ (∀ v, (G.neighborSet v).Finite) ∧
    ∀ v, (G.neighborSet v).ncard = d v

/-- Unfolding characterization of `SimpleGraph.IsForestRealizable`. -/
theorem isForestRealizable_def {V : Type*} (d : V → ℕ) :
    IsForestRealizable d ↔ ∃ G : SimpleGraph V, G.IsAcyclic ∧
      (∀ v, (G.neighborSet v).Finite) ∧ ∀ v, (G.neighborSet v).ncard = d v :=
  Iff.rfl

/-- Simp-normal unfolding of `SimpleGraph.IsForestRealizable`. -/
@[simp, grind =]
theorem isForestRealizable_iff {V : Type*} (d : V → ℕ) :
    IsForestRealizable d ↔ ∃ G : SimpleGraph V, G.IsAcyclic ∧
      (∀ v, (G.neighborSet v).Finite) ∧ ∀ v, (G.neighborSet v).ncard = d v :=
  Iff.rfl

/-- Every forest-realizable sequence is graphical. -/
theorem IsForestRealizable.isGraphical {V : Type*} {d : V → ℕ} (hd : IsForestRealizable d) :
    IsGraphical d := let ⟨G, _, _, hG⟩ := hd; ⟨G, hG⟩

private lemma isForestRealizable_pullback {V W : Type*} (e : V ≃ W) {d : W → ℕ}
    (hd : IsForestRealizable d) : IsForestRealizable (d ∘ e) :=
  let ⟨G, hacyc, hfin, hg⟩ := hd
  ⟨G.comap e, hacyc.of_comap e.toEmbedding,
    fun v ↦ finite_neighborSet_comap e G v (hfin (e v)),
    fun v ↦ ncard_neighborSet_comap e G v |>.trans (hg (e v))⟩

/-- Forest realizability is invariant under relabeling vertices by an equivalence. -/
theorem isForestRealizable_comp_equiv {V W : Type*} (e : V ≃ W) (d : W → ℕ) :
    IsForestRealizable (d ∘ e) ↔ IsForestRealizable d := by
  refine ⟨fun h ↦ ?_, isForestRealizable_pullback e⟩
  have h' := isForestRealizable_pullback e.symm h
  rwa [show (d ∘ e) ∘ e.symm = d from funext fun w ↦ congrArg d (e.apply_symm_apply w)] at h'

/-- The all-zero degree sequence on any vertex type is forest-realizable. -/
theorem isForestRealizable_zero {V : Type*} : IsForestRealizable (0 : V → ℕ) :=
  ⟨⊥, isAcyclic_bot, fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma not_reachable_of_ncard_neighborSet_eq_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} {u w : V} (huw : u ≠ w) (hu : (G.neighborSet u).ncard = 0) :
    ¬ G.Reachable u w := by
  have hemp : G.neighborSet u = ∅ :=
    (Set.ncard_eq_zero (s := G.neighborSet u) (Set.toFinite _)).mp hu
  rintro ⟨p⟩; cases p with
  | nil => exact huw rfl
  | @cons _ z _ hadj _ => have hz : z ∈ G.neighborSet u := hadj; rw [hemp] at hz; exact hz

/-- **Characterization of forest-realizable degree sequences (`Finset` form)**: on a finite vertex
type `V`, `d : V → ℕ` is realized by an acyclic simple graph iff `∑ v, d v` is even and either
`∑ v, d v = 0` or `∑ v, d v + 2 ≤ 2 * #(univ.filter fun v ↦ 0 < d v)`. -/
theorem isForestRealizable_iff_even_and_sum_le {V : Type*} [Fintype V] (d : V → ℕ) :
    IsForestRealizable d ↔ Even (∑ v, d v) ∧
      (∑ v, d v = 0 ∨ ∑ v, d v + 2 ≤ 2 * #(univ.filter fun v ↦ 0 < d v)) := by
  classical
  constructor
  · intro hd; refine ⟨hd.isGraphical.even_sum, ?_⟩
    rcases hd with ⟨G, hacyc, _, hdeg⟩
    by_cases hsum0 : ∑ v, d v = 0; · exact Or.inl hsum0
    right; set S := univ.filter fun v : V ↦ 0 < d v
    have hS_nonempty : Nonempty ↥(S : Set V) := by
      obtain ⟨v₀, _, hv₀⟩ := exists_ne_zero_of_sum_ne_zero hsum0
      exact ⟨⟨v₀, mem_coe.mpr (mem_filter.mpr ⟨mem_univ v₀, Nat.pos_of_ne_zero hv₀⟩)⟩⟩
    let H : SimpleGraph ↥(S : Set V) := G.induce (S : Set V)
    have hcard_S : Nat.card ↥(S : Set V) = #S := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hH_edges : H.edgeSet.ncard + 1 ≤ #S :=
      hcard_S ▸ (hacyc.induce (S : Set V)).ncard_edgeSet_add_one_le_card
    have hH_deg : ∀ x : ↥(S : Set V), H.degree x = d x.val := fun x ↦ by
      rw [← H.ncard_neighborSet x, ← hdeg x.val]
      have hsub : G.neighborSet x.val ⊆ (S : Set V) := fun y hy ↦ mem_coe.mpr (mem_filter.mpr
        ⟨mem_univ y, by rw [← hdeg y]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x.val, hy.symm⟩⟩)
      have himg : Subtype.val '' H.neighborSet x = G.neighborSet x.val := by
        ext y; simp only [Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨a, _, hay, ha⟩ ↦ ha ▸ hay, fun hy ↦ ⟨y, hsub hy, hy, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have h1 : ∑ v : V, d v = ∑ v ∈ S, d v := (sum_subset (filter_subset _ _) fun v _ hv ↦ by
      simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hv; exact hv).symm
    have h2 : ∑ v ∈ S, d v = ∑ x : ↥(S : Set V), H.degree x := by
      rw [← Finset.sum_coe_sort S d]; exact sum_congr rfl fun x _ ↦ (hH_deg x).symm
    have hsum_H : ∑ v : V, d v = 2 * H.edgeSet.ncard := by
      rw [h1, h2, H.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
    omega
  · suffices haux : ∀ M : ℕ, ∀ d : V → ℕ, ∑ v, d v = M → Even (∑ v, d v) →
        (∑ v, d v = 0 ∨ ∑ v, d v + 2 ≤ 2 * #(univ.filter fun v ↦ 0 < d v)) →
        IsForestRealizable d from fun ⟨heven, hbound⟩ ↦ haux (∑ v, d v) d rfl heven hbound
    intro M; induction M using Nat.strong_induction_on with
    | ind M ihM =>
      intro d hM heven hbound
      rcases Nat.eq_zero_or_pos M with rfl | hM_pos
      · exact ⟨⊥, isAcyclic_bot, fun _ ↦ by simp,
          fun v ↦ by simp [Finset.sum_eq_zero_iff.mp hM v (mem_univ v)]⟩
      · have hle := hbound.resolve_left (by omega)
        set S := univ.filter fun v : V ↦ 0 < d v
        have hsum_S : ∑ v, d v = ∑ v ∈ S, d v := (sum_subset (filter_subset _ _) fun v _ hv ↦ by
          simp only [mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hv; exact hv).symm
        obtain ⟨u, huS, hdu⟩ : ∃ u ∈ S, d u = 1 := by
          by_contra hno; push Not at hno
          have hsum_ge : 2 * #S ≤ ∑ v ∈ S, d v := by
            calc 2 * #S = ∑ _v ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ v ∈ S, d v := sum_le_sum fun v hv ↦ by
                have := (mem_filter.mp hv).2; have := hno v hv; omega
          omega
        obtain ⟨w₀, hw₀_er⟩ := Finset.card_pos.mp
          (show 0 < #(S.erase u) by rw [card_erase_of_mem huS]; omega)
        obtain ⟨w, hw_er, hw_max⟩ := (S.erase u).exists_max_image d ⟨w₀, hw₀_er⟩
        have huw : u ≠ w := (mem_erase.mp hw_er).1.symm
        have hdw_pos : 1 ≤ d w := (mem_filter.mp (mem_erase.mp hw_er).2).2
        set d' : V → ℕ := Function.update (Function.update d u (d u - 1)) w (d w - 1)
        have hsum_d' : ∑ v, d' v + 2 = ∑ v, d v := sum_update_two_sub d huw (by omega) hdw_pos
        have heven' : Even (∑ v, d' v) := by rcases heven with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
        have hbound' : ∑ v, d' v = 0 ∨
            ∑ v, d' v + 2 ≤ 2 * #(univ.filter fun v ↦ 0 < d' v) := by
          by_cases hdw2 : 2 ≤ d w
          · have hS' : (univ.filter fun v ↦ 0 < d' v) = S.erase u := by
              ext x; simp only [S, mem_filter, mem_univ, true_and, mem_erase, d']
              rcases eq_or_ne x w with rfl | hxw; · simp [huw.symm]; omega
              rcases eq_or_ne x u with rfl | hxu <;> simp [*]
            right; rw [hS', card_erase_of_mem huS]; omega
          · have hd'_le1 : ∀ v, d' v ≤ 1 := fun v ↦ by
              rcases eq_or_ne v w with rfl | hvw; · simp [d']; omega
              rcases eq_or_ne v u with rfl | hvu; · simp [d', hvw, hdu]
              simp only [d', Function.update_of_ne hvw, Function.update_of_ne hvu]
              by_cases hvS : v ∈ S
              · exact (hw_max v (mem_erase.mpr ⟨hvu, hvS⟩)).trans (by omega)
              · simp only [S, mem_filter, mem_univ, true_and, not_lt] at hvS; omega
            rw [← sum_eq_card_pos_of_le_one hd'_le1]; rcases heven' with ⟨q, hq⟩; omega
        obtain ⟨G', hG'_acyc, _, hG'_deg⟩ := ihM (∑ v, d' v) (by omega) d' rfl heven' hbound'
        have hu_zero : (G'.neighborSet u).ncard = 0 := by rw [hG'_deg u]; simp [d', huw, hdu]
        have hnreach := not_reachable_of_ncard_neighborSet_eq_zero huw hu_zero
        obtain ⟨hdeg_u, hdeg_w, hdeg_rest⟩ :=
          ncard_neighborSet_sup_edge G' huw fun hadj ↦ hnreach hadj.reachable
        refine ⟨G' ⊔ SimpleGraph.edge u w, hG'_acyc.sup_edge_of_not_reachable hnreach,
          fun _ ↦ Set.toFinite _, fun x ↦ ?_⟩
        rcases eq_or_ne x u with rfl | hxu; · rw [hdeg_u, hu_zero, hdu]
        rcases eq_or_ne x w with rfl | hxw
        · rw [hdeg_w, hG'_deg x]; simp [d']; omega
        · rw [hdeg_rest x hxu hxw, hG'_deg x]; simp [d', hxu, hxw]

/-- **Characterization of forest-realizable degree sequences (`Set.ncard` form)**. -/
theorem isForestRealizable_iff_ncard {V : Type*} [Fintype V] (d : V → ℕ) :
    IsForestRealizable d ↔
      Even (∑ v, d v) ∧ (∑ v, d v = 0 ∨ ∑ v, d v + 2 ≤ 2 * {v : V | 0 < d v}.ncard) := by
  rw [isForestRealizable_iff_even_and_sum_le,
    show {v : V | 0 < d v}.ncard = #(univ.filter fun v ↦ 0 < d v) by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp]

/-- Two degree functions `r : U → ℕ` and `c : W → ℕ` are *bipartite-forest-realizable* if there
exists an acyclic simple graph `G` on `U ⊕ W` with finite neighborhoods and no edges inside `U` or
inside `W` whose neighbor-set cardinalities on `U` and `W` equal `r` and `c`. -/
def IsBipartiteForestRealizable {U W : Type*} (r : U → ℕ) (c : W → ℕ) : Prop :=
  ∃ G : SimpleGraph (U ⊕ W), G.IsAcyclic ∧ (∀ u₁ u₂, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧
    (∀ w₁ w₂, ¬ G.Adj (.inr w₁) (.inr w₂)) ∧ (∀ x, (G.neighborSet x).Finite) ∧
    (∀ u, (G.neighborSet (.inl u)).ncard = r u) ∧ (∀ w, (G.neighborSet (.inr w)).ncard = c w)

/-- Unfolding characterization of `SimpleGraph.IsBipartiteForestRealizable`. -/
theorem isBipartiteForestRealizable_def {U W : Type*} (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteForestRealizable r c ↔ ∃ G : SimpleGraph (U ⊕ W), G.IsAcyclic ∧
      (∀ u₁ u₂, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧ (∀ w₁ w₂, ¬ G.Adj (.inr w₁) (.inr w₂)) ∧
      (∀ x, (G.neighborSet x).Finite) ∧
      (∀ u, (G.neighborSet (.inl u)).ncard = r u) ∧ (∀ w, (G.neighborSet (.inr w)).ncard = c w) :=
  Iff.rfl

/-- Every bipartite-forest-realizable pair is bipartite-graphical. -/
theorem IsBipartiteForestRealizable.isBipartiteGraphical {U W : Type*} {r : U → ℕ} {c : W → ℕ}
    (h : IsBipartiteForestRealizable r c) : IsBipartiteGraphical r c :=
  let ⟨G, _, hU, hW, hfin, hr, hc⟩ := h; ⟨G, hU, hW, hfin, hr, hc⟩

/-- Every bipartite-forest-realizable pair yields a forest-realizable `Sum.elim r c`. -/
theorem IsBipartiteForestRealizable.isForestRealizable {U W : Type*} {r : U → ℕ} {c : W → ℕ}
    (h : IsBipartiteForestRealizable r c) : IsForestRealizable (Sum.elim r c) := by
  rcases h with ⟨G, hacyc, _, _, hfin, hr, hc⟩
  exact ⟨G, hacyc, hfin, fun x ↦ by cases x with | inl u => exact hr u | inr w => exact hc w⟩

private lemma isBipartiteForestRealizable_swap {U W : Type*} {r : U → ℕ} {c : W → ℕ}
    (h : IsBipartiteForestRealizable r c) : IsBipartiteForestRealizable c r := by
  rcases h with ⟨G, hacyc, hU, hW, hfin, hr, hc⟩
  let e := Equiv.sumComm W U
  refine ⟨G.comap e, hacyc.of_comap e.toEmbedding, fun w₁ w₂ hw ↦ hW w₁ w₂ hw,
    fun u₁ u₂ hu ↦ hU u₁ u₂ hu,
    fun x ↦ finite_neighborSet_comap e G x (hfin _),
    fun w ↦ ncard_neighborSet_comap e G (.inl w) |>.trans (hc w),
    fun u ↦ ncard_neighborSet_comap e G (.inr u) |>.trans (hr u)⟩

/-- Symmetry of `IsBipartiteForestRealizable` under swapping `U` and `W`. -/
theorem isBipartiteForestRealizable_comm {U W : Type*} (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteForestRealizable r c ↔ IsBipartiteForestRealizable c r :=
  ⟨isBipartiteForestRealizable_swap, isBipartiteForestRealizable_swap⟩

private lemma isBipartiteForestRealizable_pullback {U U' W W' : Type*}
    (eU : U ≃ U') (eW : W ≃ W') {r : U' → ℕ} {c : W' → ℕ}
    (h : IsBipartiteForestRealizable r c) : IsBipartiteForestRealizable (r ∘ eU) (c ∘ eW) := by
  rcases h with ⟨G, hacyc, hU', hW', hfin, hr, hc⟩
  let e := Equiv.sumCongr eU eW
  refine ⟨G.comap e, hacyc.of_comap e.toEmbedding, fun u₁ u₂ hu ↦ hU' (eU u₁) (eU u₂) hu,
    fun w₁ w₂ hw ↦ hW' (eW w₁) (eW w₂) hw,
    fun x ↦ finite_neighborSet_comap e G x (hfin _),
    fun u ↦ ncard_neighborSet_comap e G (.inl u) |>.trans (hr (eU u)),
    fun w ↦ ncard_neighborSet_comap e G (.inr w) |>.trans (hc (eW w))⟩

/-- Invariance of `IsBipartiteForestRealizable` under relabeling both vertex parts. -/
theorem isBipartiteForestRealizable_comp_equiv {U U' W W' : Type*}
    (eU : U ≃ U') (eW : W ≃ W') (r : U' → ℕ) (c : W' → ℕ) :
    IsBipartiteForestRealizable (r ∘ eU) (c ∘ eW) ↔ IsBipartiteForestRealizable r c := by
  refine ⟨fun h ↦ ?_, isBipartiteForestRealizable_pullback eU eW⟩
  have h' := isBipartiteForestRealizable_pullback eU.symm eW.symm h
  rwa [show (r ∘ eU) ∘ eU.symm = r from funext fun x ↦ congrArg r (eU.apply_symm_apply x),
    show (c ∘ eW) ∘ eW.symm = c from funext fun y ↦ congrArg c (eW.apply_symm_apply y)] at h'

private lemma isBipartiteForestRealizable_peel {U W : Type*} [Finite U] [Finite W]
    [DecidableEq U] [DecidableEq W] {r : U → ℕ} {c : W → ℕ} {u₀ : U} {w₀ : W}
    (hr : r u₀ = 1) (hc : 1 ≤ c w₀)
    (hG' : IsBipartiteForestRealizable (Function.update r u₀ 0)
      (Function.update c w₀ (c w₀ - 1))) :
    IsBipartiteForestRealizable r c := by
  rcases hG' with ⟨G', hacyc, hU, hW, _, hr', hc'⟩
  have hne : (Sum.inl u₀ : U ⊕ W) ≠ Sum.inr w₀ := Sum.inl_ne_inr
  have hu0 : (G'.neighborSet (.inl u₀)).ncard = 0 := by rw [hr' u₀]; simp
  have hnreach := not_reachable_of_ncard_neighborSet_eq_zero hne hu0
  obtain ⟨h1, h2, h3⟩ := ncard_neighborSet_sup_edge G' hne fun hadj ↦ hnreach hadj.reachable
  refine ⟨G' ⊔ SimpleGraph.edge (.inl u₀) (.inr w₀), hacyc.sup_edge_of_not_reachable hnreach,
    ?_, ?_, fun _ ↦ Set.toFinite _, fun u ↦ ?_, fun w ↦ ?_⟩
  · intro u₁ u₂; simp only [sup_adj, edge_adj]
    rintro (hadj | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
    · exact hU u₁ u₂ hadj
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
  · intro w₁ w₂; simp only [sup_adj, edge_adj]
    rintro (hadj | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
    · exact hW w₁ w₂ hadj
    · exact Sum.inr_ne_inl h
    · exact Sum.inr_ne_inl h
  · rcases eq_or_ne u u₀ with rfl | hu; · rw [h1, hu0, zero_add, hr]
    rw [h3 (.inl u) (fun h ↦ hu (Sum.inl.inj h)) Sum.inl_ne_inr, hr' u, Function.update_of_ne hu]
  · rcases eq_or_ne w w₀ with rfl | hw; · rw [h2, hc' w, Function.update_self]; omega
    rw [h3 (.inr w) Sum.inr_ne_inl (fun h ↦ hw (Sum.inr.inj h)), hc' w, Function.update_of_ne hw]

private lemma bipartite_forest_peel_bound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {f : A → ℕ} {g : B → ℕ} {M : ℕ} {a₀ : A} {b₀ : B}
    (hfM : ∑ a, f a = M) (hgM : ∑ b, g b = M)
    (hle : M + 1 ≤ #(univ.filter fun a ↦ 0 < f a) + #(univ.filter fun b ↦ 0 < g b))
    (ha₀ : f a₀ = 1) (hb₀ : 2 ≤ g b₀) :
    ∑ a, Function.update f a₀ 0 a = M - 1 ∧
      ∑ b, Function.update g b₀ (g b₀ - 1) b = M - 1 ∧
      ∑ a, Function.update f a₀ 0 a + 1 ≤
        #(univ.filter fun a ↦ 0 < Function.update f a₀ 0 a) +
          #(univ.filter fun b ↦ 0 < Function.update g b₀ (g b₀ - 1) b) := by
  have hsf : ∑ a, Function.update f a₀ (f a₀ - 1) a + 1 = ∑ a, f a := sum_update_sub f (by omega)
  have hsg : ∑ b, Function.update g b₀ (g b₀ - 1) b + 1 = ∑ b, g b := sum_update_sub g (by omega)
  rw [ha₀, Nat.sub_self] at hsf
  have hFA' : (univ.filter fun a ↦ 0 < Function.update f a₀ 0 a) =
      (univ.filter fun a ↦ 0 < f a).erase a₀ := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_erase]
    rcases eq_or_ne a a₀ with rfl | ha <;> simp [*]
  have hGB' : (univ.filter fun b ↦ 0 < Function.update g b₀ (g b₀ - 1) b) =
      univ.filter fun b ↦ 0 < g b := by
    ext b; simp only [mem_filter, mem_univ, true_and]
    rcases eq_or_ne b b₀ with rfl | hb; · simp; omega
    · simp [hb]
  rw [hFA', card_erase_of_mem (mem_filter.mpr ⟨mem_univ a₀, by omega⟩), hGB']
  exact ⟨by omega, by omega, by omega⟩

private lemma card_filter_sum_elim_pos {U W : Type*} [Fintype U] [Fintype W]
    (r : U → ℕ) (c : W → ℕ) :
    #(univ.filter fun x : U ⊕ W ↦ 0 < Sum.elim r c x) =
      #(univ.filter fun u : U ↦ 0 < r u) + #(univ.filter fun w : W ↦ 0 < c w) := by
  classical
  have hbij : (univ.filter fun x : U ⊕ W ↦ 0 < Sum.elim r c x) =
      (univ.filter fun u : U ↦ 0 < r u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (univ.filter fun w : W ↦ 0 < c w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  have hdisj : Disjoint ((univ.filter fun u : U ↦ 0 < r u).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((univ.filter fun w : W ↦ 0 < c w).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
  rw [hbij, card_union_of_disjoint hdisj, card_map, card_map]

private lemma isBipartiteForestRealizable_of_sum_le {U W : Type*} [Fintype U] [Fintype W] :
    ∀ (M : ℕ) (r : U → ℕ) (c : W → ℕ), ∑ u, r u = M → ∑ u, r u = ∑ w, c w →
      (∑ u, r u = 0 ∨
        ∑ u, r u + 1 ≤ #(univ.filter fun u ↦ 0 < r u) + #(univ.filter fun w ↦ 0 < c w)) →
      IsBipartiteForestRealizable r c := by
  classical
  intro M; induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro r c hM hsum hbound
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have hc0 : ∑ w, c w = 0 := hsum.symm.trans hM
      exact ⟨⊥, isAcyclic_bot, fun _ _ ↦ id, fun _ _ ↦ id, fun _ ↦ by simp,
        fun u ↦ by simp [Finset.sum_eq_zero_iff.mp hM u (mem_univ u)],
        fun w ↦ by simp [Finset.sum_eq_zero_iff.mp hc0 w (mem_univ w)]⟩
    · set RU := univ.filter fun u : U ↦ 0 < r u
      set CW := univ.filter fun w : W ↦ 0 < c w
      have hle : M + 1 ≤ #RU + #CW := by have := hbound.resolve_left (by omega); omega
      by_cases hcase1 : (∃ u, r u = 1) ∧ (∃ w, 2 ≤ c w)
      · rcases hcase1 with ⟨⟨u₀, hru₀⟩, ⟨w₀, hcw₀⟩⟩
        obtain ⟨hs1, hs2, hb⟩ := bipartite_forest_peel_bound hM (hsum.symm.trans hM) hle hru₀ hcw₀
        exact isBipartiteForestRealizable_peel hru₀ (by omega)
          (ihM (M - 1) (by omega) _ _ hs1 (hs1.trans hs2.symm) (Or.inr hb))
      · by_cases hcase2 : (∃ w, c w = 1) ∧ (∃ u, 2 ≤ r u)
        · rcases hcase2 with ⟨⟨w₀, hcw₀⟩, ⟨u₀, hru₀⟩⟩
          obtain ⟨hs1, hs2, hb⟩ :=
            bipartite_forest_peel_bound (hsum.symm.trans hM) hM (add_comm #RU #CW ▸ hle) hcw₀ hru₀
          have hG' := (isBipartiteForestRealizable_comm _ _).mp
            (ihM (M - 1) (by omega) _ _ hs2 (hs2.trans hs1.symm) (Or.inr (by omega)))
          exact (isBipartiteForestRealizable_comm r c).mpr
            (isBipartiteForestRealizable_peel hcw₀ (by omega) hG')
        · have hex_leaf : (∃ u ∈ RU, r u = 1) ∨ (∃ w ∈ CW, c w = 1) := by
            by_contra hno; push Not at hno
            have hsum_RU : ∑ u ∈ RU, r u = M := hM ▸ sum_subset (filter_subset _ _) fun u _ hu ↦ by
              simp only [RU, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hu; exact hu
            have hsum_CW : ∑ w ∈ CW, c w = M :=
              (hsum.symm.trans hM) ▸ sum_subset (filter_subset _ _) fun w _ hw ↦ by
                simp only [CW, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hw; exact hw
            have hgeU : 2 * #RU ≤ ∑ u ∈ RU, r u := by
              rw [show 2 * #RU = ∑ _u ∈ RU, 2 by rw [sum_const, smul_eq_mul, mul_comm]]
              exact sum_le_sum fun u hu ↦ by have := (mem_filter.mp hu).2; have := hno.1 u hu; omega
            have hgeW : 2 * #CW ≤ ∑ w ∈ CW, c w := by
              rw [show 2 * #CW = ∑ _w ∈ CW, 2 by rw [sum_const, smul_eq_mul, mul_comm]]
              exact sum_le_sum fun w hw ↦ by have := (mem_filter.mp hw).2; have := hno.2 w hw; omega
            omega
          have hall_le1 : (∀ u, r u ≤ 1) ∧ (∀ w, c w ≤ 1) := by
            rcases hex_leaf with ⟨u₀, _, hru₀⟩ | ⟨w₀, _, hcw₀⟩
            · have hno_c2 : ∀ w, c w ≤ 1 := fun w ↦ by
                by_contra h2; exact hcase1 ⟨⟨u₀, hru₀⟩, ⟨w, by omega⟩⟩
              obtain ⟨w₁, _, hw₁⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, c w ≠ 0 by omega)
              refine ⟨fun u ↦ ?_, hno_c2⟩
              by_contra h2; exact hcase2 ⟨⟨w₁, by have := hno_c2 w₁; omega⟩, ⟨u, by omega⟩⟩
            · have hno_r2 : ∀ u, r u ≤ 1 := fun u ↦ by
                by_contra h2; exact hcase2 ⟨⟨w₀, hcw₀⟩, ⟨u, by omega⟩⟩
              obtain ⟨u₁, _, hu₁⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ u, r u ≠ 0 by omega)
              refine ⟨hno_r2, fun w ↦ ?_⟩
              by_contra h2; exact hcase1 ⟨⟨u₁, by have := hno_r2 u₁; omega⟩, ⟨w, by omega⟩⟩
          obtain ⟨u₀, _, hu₀_ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ u, r u ≠ 0 by omega)
          obtain ⟨w₀, _, hw₀_ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, c w ≠ 0 by omega)
          have hru₀ : r u₀ = 1 := by have := hall_le1.1 u₀; omega
          have hcw₀ : c w₀ = 1 := by have := hall_le1.2 w₀; omega
          set r' := Function.update r u₀ (r u₀ - 1)
          set c' := Function.update c w₀ (c w₀ - 1)
          have hsr' : ∑ u, r' u + 1 = ∑ u, r u := sum_update_sub r (by omega)
          have hsc' : ∑ w, c' w + 1 = ∑ w, c w := sum_update_sub c (by omega)
          have hr'_le1 : ∀ u, r' u ≤ 1 := fun u ↦ by
            rcases eq_or_ne u u₀ with rfl | hu <;> simp [r', *, hall_le1.1 u]
          have hc'_le1 : ∀ w, c' w ≤ 1 := fun w ↦ by
            rcases eq_or_ne w w₀ with rfl | hw <;> simp [c', *, hall_le1.2 w]
          have hG' := ihM (M - 1) (by omega) r' c' (by omega) (by omega) (by
            rw [← sum_eq_card_pos_of_le_one hr'_le1, ← sum_eq_card_pos_of_le_one hc'_le1]; omega)
          have hr'0 : Function.update r u₀ 0 = r' := by simp [r', hru₀]
          exact isBipartiteForestRealizable_peel hru₀ (by omega) (hr'0.symm ▸ hG')

/-- **Explicit support-size characterization of forced-bipartite forest degree sequences**. -/
theorem isBipartiteForestRealizable_iff_sum_eq_and_le {U W : Type*} [Fintype U] [Fintype W]
    (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteForestRealizable r c ↔ ∑ u, r u = ∑ w, c w ∧ (∑ u, r u = 0 ∨
      ∑ u, r u + 1 ≤ #(univ.filter fun u ↦ 0 < r u) + #(univ.filter fun w ↦ 0 < c w)) := by
  constructor
  · intro h
    obtain ⟨A, _, rfl, rfl⟩ :=
      (isBipartiteGraphical_iff_exists_isZeroOneValued r c).mp h.isBipartiteGraphical
    have hsum_eq := Matrix.sum_rowSum_eq_sum_colSum A
    obtain ⟨_, hfor⟩ :=
      (isForestRealizable_iff_even_and_sum_le (Sum.elim A.rowSum A.colSum)).mp h.isForestRealizable
    rw [Fintype.sum_sum_type, card_filter_sum_elim_pos] at hfor
    simp only [Sum.elim_inl, Sum.elim_inr] at hfor; exact ⟨hsum_eq, by omega⟩
  · exact fun ⟨hsum, hle⟩ ↦ isBipartiteForestRealizable_of_sum_le (∑ u, r u) r c rfl hsum hle

/-- **Forced-bipartite forest realizability theorem**: on finite vertex parts `U` and `W`,
`IsBipartiteForestRealizable r c` holds iff `∑ u, r u = ∑ w, c w` and `Sum.elim r c` is
forest-realizable on `U ⊕ W`. -/
theorem isBipartiteForestRealizable_iff {U W : Type*} [Fintype U] [Fintype W]
    (r : U → ℕ) (c : W → ℕ) :
    IsBipartiteForestRealizable r c ↔
      ∑ u, r u = ∑ w, c w ∧ IsForestRealizable (Sum.elim r c) := by
  rw [isBipartiteForestRealizable_iff_sum_eq_and_le, isForestRealizable_iff_even_and_sum_le,
    Fintype.sum_sum_type, card_filter_sum_elim_pos]
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right fun hsum ↦ ?_
  have heven : Even (∑ u, r u + ∑ w, c w) := ⟨∑ u, r u, by omega⟩
  simp only [heven, true_and]; omega

/-! ### 4. Separation witnesses in `SimpleGraph` -/

/-- Separation witness on `Fin 4`: `(2, 2, 2, 2)` is graphical yet not forest-realizable. -/
theorem isGraphical_not_isForestRealizable_fin4 :
    IsGraphical (![2, 2, 2, 2] : Fin 4 → ℕ) ∧ ¬ IsForestRealizable (![2, 2, 2, 2] : Fin 4 → ℕ) := by
  have hd : Antitone (![2, 2, 2, 2] : Fin 4 → ℕ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨(isGraphical_iff_erdosGallai_antitone hd).mpr ⟨⟨4, by decide⟩, fun k hk1 hk4 ↦ ?_⟩, ?_⟩
  · rw [isErdosGallaiPrefix_def]; interval_cases k <;> decide
  · rw [isForestRealizable_iff_even_and_sum_le]; decide

/-- Positive witness on `Fin 2 ⊕ Fin 2`: `(2, 1)` and `(2, 1)` are bipartite-forest-realizable. -/
theorem isBipartiteForestRealizable_fin2_witness :
    IsBipartiteForestRealizable (![2, 1] : Fin 2 → ℕ) (![2, 1] : Fin 2 → ℕ) := by
  rw [isBipartiteForestRealizable_iff_sum_eq_and_le]; decide

end SimpleGraph

/-! ### 5. Multigraph and loopless multigraph degree sequence characterizations -/

namespace Graph

/-- A function `d : V → ℕ` on `V : Type u` is *multigraph degree-realizable* if there exists a
finite-edge multigraph `G : Graph V β` with `V(G) = Set.univ` and `G.degree v = d v`. -/
def IsDegreeRealizable {V : Type u} (d : V → ℕ) : Prop :=
  ∃ (β : Type u) (G : Graph V β), V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v

/-- Unfolding characterization of `Graph.IsDegreeRealizable`. -/
theorem isDegreeRealizable_def {V : Type u} (d : V → ℕ) : IsDegreeRealizable d ↔
    ∃ (β : Type u) (G : Graph V β), V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v := Iff.rfl

/-- Simp-normal unfolding of `Graph.IsDegreeRealizable`. -/
@[simp, grind =]
theorem isDegreeRealizable_iff {V : Type u} (d : V → ℕ) : IsDegreeRealizable d ↔
    ∃ (β : Type u) (G : Graph V β), V(G) = Set.univ ∧ E(G).Finite ∧ ∀ v, G.degree v = d v := Iff.rfl

/-- A function `d : V → ℕ` on `V : Type u` is *loopless-multigraph degree-realizable* if there
exists a finite-edge loopless multigraph `G : Graph V β` with `V(G) = Set.univ` and degree `d`. -/
def IsLooplessDegreeRealizable {V : Type u} (d : V → ℕ) : Prop :=
  ∃ (β : Type u) (G : Graph V β),
    V(G) = Set.univ ∧ E(G).Finite ∧ G.Loopless ∧ ∀ v, G.degree v = d v

/-- Unfolding characterization of `Graph.IsLooplessDegreeRealizable`. -/
theorem isLooplessDegreeRealizable_def {V : Type u} (d : V → ℕ) :
    IsLooplessDegreeRealizable d ↔ ∃ (β : Type u) (G : Graph V β),
      V(G) = Set.univ ∧ E(G).Finite ∧ G.Loopless ∧ ∀ v, G.degree v = d v := Iff.rfl

/-- Simp-normal unfolding of `Graph.IsLooplessDegreeRealizable`. -/
@[simp, grind =]
theorem isLooplessDegreeRealizable_iff_exists {V : Type u} (d : V → ℕ) :
    IsLooplessDegreeRealizable d ↔ ∃ (β : Type u) (G : Graph V β),
      V(G) = Set.univ ∧ E(G).Finite ∧ G.Loopless ∧ ∀ v, G.degree v = d v := Iff.rfl

/-- Every loopless-multigraph degree-realizable sequence is multigraph degree-realizable. -/
theorem IsLooplessDegreeRealizable.isDegreeRealizable {V : Type u} {d : V → ℕ}
    (h : IsLooplessDegreeRealizable d) : IsDegreeRealizable d :=
  let ⟨β, G, hV, hE, _, hd⟩ := h; ⟨β, G, hV, hE, hd⟩

/-- Every graphical sequence on a finite vertex type `V` is loopless-multigraph realizable. -/
theorem isLooplessDegreeRealizable_of_isGraphical {V : Type u} [Finite V] {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) : IsLooplessDegreeRealizable d := by
  classical
  cases nonempty_fintype V
  rcases (SimpleGraph.isGraphical_iff_exists_degree d).mp hd with ⟨H, _, hH⟩
  exact ⟨Sym2 V, Graph.ofSimpleGraph H, rfl, Set.toFinite _, inferInstance,
    fun v ↦ (Graph.degree_ofSimpleGraph H v).trans (hH v)⟩

private def ofEdgeList {V : Type u} {m : ℕ} (ends : Fin m → V × V) :
    Graph V (ULift.{u} (Fin m)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = (ends e.down).1 ∧ y = (ends e.down).2) ∨ (x = (ends e.down).2 ∧ y = (ends e.down).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    exacts [Or.inl hv.symm, Or.inr hw.symm, Or.inr hw.symm, Or.inl hv.symm]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(ends e.down).1, (ends e.down).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma ofEdgeList_loopless {V : Type u} {m : ℕ} {ends : Fin m → V × V}
    (h : ∀ i, (ends i).1 ≠ (ends i).2) : (ofEdgeList ends).Loopless where
  not_isLoopAt e v hv := by
    rw [← isLink_self_iff] at hv
    rcases hv with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact h e.down (h1.symm.trans h2)

private lemma degree_ofEdgeList {V : Type u} [DecidableEq V] {m : ℕ} (ends : Fin m → V × V)
    (v : V) : (ofEdgeList ends).degree v =
      ∑ i : Fin m, ((if v = (ends i).1 then 1 else 0) + (if v = (ends i).2 then 1 else 0)) := by
  rw [(ofEdgeList ends).degree_eq_ncard_add_ncard (Set.toFinite _)]
  have hinc : (ofEdgeList ends).incidenceSet v =
      ULift.up '' ↑(univ.filter fun i : Fin m ↦ v = (ends i).1 ∨ v = (ends i).2) := by
    ext ⟨i⟩; simp only [mem_incidenceSet, Inc, ofEdgeList, Set.mem_image, mem_coe, mem_filter,
      mem_univ, true_and, ULift.up.injEq, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.left, fun h ↦ h.elim
      (fun h1 ↦ ⟨(ends i).2, Or.inl ⟨h1, rfl⟩⟩) (fun h2 ↦ ⟨(ends i).1, Or.inr ⟨h2, rfl⟩⟩)⟩
  have hloop : (ofEdgeList ends).loopSet v =
      ULift.up '' ↑(univ.filter fun i : Fin m ↦ v = (ends i).1 ∧ v = (ends i).2) := by
    ext ⟨i⟩; simp only [mem_loopSet, ← isLink_self_iff, ofEdgeList, Set.mem_image, mem_coe,
      mem_filter, mem_univ, true_and, ULift.up.injEq, exists_eq_right]
    exact ⟨fun h ↦ h.elim id And.symm, fun h ↦ Or.inl h⟩
  rw [hinc, hloop, Set.ncard_image_of_injective _ ULift.up_injective,
    Set.ncard_image_of_injective _ ULift.up_injective, Set.ncard_coe_finset,
    Set.ncard_coe_finset, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by grind

private lemma sum_degree_eq_two_mul_ncard_of_univ {V : Type u} {β : Type u} [Fintype V]
    {G : Graph V β} (hV : V(G) = Set.univ) (hE : E(G).Finite) :
    ∑ v : V, G.degree v = 2 * E(G).ncard := by
  classical
  have : Finite E(G) := hE
  let eV : V ≃ V(G) := ⟨fun v ↦ ⟨v, hV ▸ Set.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Fintype V(G) := Fintype.ofEquiv V eV
  rw [show ∑ v : V, G.degree v = ∑ x : V(G), G.degree x.val from
    (Equiv.sum_comp eV.symm (fun v ↦ G.degree v)).symm, G.sum_degree_eq_two_mul_ncard_edgeSet]

/-- **Multigraph degree realization theorem**: on a finite vertex type `V`, `d : V → ℕ` is
realized by a finite-edge multigraph iff `∑ v, d v` is even. -/
theorem isDegreeRealizable_iff_even {V : Type u} [Fintype V] (d : V → ℕ) :
    Graph.IsDegreeRealizable d ↔ Even (∑ v, d v) := by
  classical
  constructor
  · rintro ⟨β, G, hV, hE, hd⟩
    rw [sum_congr rfl fun v _ ↦ (hd v).symm, sum_degree_eq_two_mul_ncard_of_univ hV hE]
    exact ⟨E(G).ncard, two_mul _⟩
  · suffices haux : ∀ S : ℕ, ∀ d : V → ℕ, ∑ v, d v = S → Even (∑ v, d v) →
        ∃ (m : ℕ) (ends : Fin m → V × V), ∀ v, (ofEdgeList ends).degree v = d v by
      intro heven; obtain ⟨m, ends, hdeg⟩ := haux (∑ v, d v) d rfl heven
      exact ⟨ULift.{u} (Fin m), ofEdgeList ends, rfl, Set.finite_univ, hdeg⟩
    intro S; induction S using Nat.strong_induction_on with
    | ind S ihS =>
      intro d hS heven
      rcases Nat.eq_zero_or_pos S with rfl | hS_pos
      · exact ⟨0, Fin.elim0, fun v ↦ by
          simp [degree_ofEdgeList, Finset.sum_eq_zero_iff.mp hS v (mem_univ v)]⟩
      · by_cases hex2 : ∃ u : V, 2 ≤ d u
        · rcases hex2 with ⟨u, hdu⟩
          set d' : V → ℕ := Function.update d u (d u - 2)
          have hsum_d' : ∑ v, d' v + 2 = ∑ v, d v := sum_update_sub d hdu
          have heven' : Even (∑ v, d' v) := by rcases heven with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
          obtain ⟨m', ends', hdeg'⟩ := ihS (∑ v, d' v) (by omega) d' rfl heven'
          refine ⟨m' + 1, Fin.snoc ends' (u, u), fun v ↦ ?_⟩
          rw [degree_ofEdgeList, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, ← degree_ofEdgeList ends' v, hdeg' v]
          rcases eq_or_ne v u with rfl | hvu
          · simp [d']; omega
          · simp [d', hvu]
        · push Not at hex2
          have hS_ge2 : 2 ≤ S := by rcases heven with ⟨q, hq⟩; omega
          obtain ⟨u, _, hu_ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v, d v ≠ 0 by omega)
          have hdu : d u = 1 := by have := hex2 u; omega
          obtain ⟨w, hw_er, hw_ne⟩ := exists_ne_zero_of_sum_ne_zero
            (show ∑ v ∈ univ.erase u, d v ≠ 0 by have := add_sum_erase univ d (mem_univ u); omega)
          have hwu : w ≠ u := (mem_erase.mp hw_er).1
          have hdw : d w = 1 := by have := hex2 w; omega
          set d' : V → ℕ := Function.update (Function.update d u (d u - 1)) w (d w - 1)
          have hsum_d' : ∑ v, d' v + 2 = ∑ v, d v :=
            sum_update_two_sub d hwu.symm (by omega) (by omega)
          have heven' : Even (∑ v, d' v) := by rcases heven with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
          obtain ⟨m', ends', hdeg'⟩ := ihS (∑ v, d' v) (by omega) d' rfl heven'
          refine ⟨m' + 1, Fin.snoc ends' (u, w), fun v ↦ ?_⟩
          rw [degree_ofEdgeList, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, ← degree_ofEdgeList ends' v, hdeg' v]
          rcases eq_or_ne v u with rfl | hvu; · simp [d', hwu.symm, hdu]
          rcases eq_or_ne v w with rfl | hvw <;> simp [d', *]

/-- **Hakimi's Loopless Multigraph Theorem**: on a finite vertex type `V`, `d : V → ℕ` is realized
by a finite-edge loopless multigraph iff `Even (∑ v, d v)` and `∀ u, 2 * d u ≤ ∑ v, d v`. -/
theorem isLooplessDegreeRealizable_iff {V : Type u} [Fintype V] (d : V → ℕ) :
    Graph.IsLooplessDegreeRealizable d ↔ Even (∑ v, d v) ∧ ∀ u, 2 * d u ≤ ∑ v, d v := by
  classical
  constructor
  · rintro ⟨β, G, hV, hE, hL, hd⟩
    have : G.Loopless := hL
    have hsum : ∑ v, d v = 2 * E(G).ncard :=
      (sum_congr rfl fun v _ ↦ (hd v).symm).trans (sum_degree_eq_two_mul_ncard_of_univ hV hE)
    refine ⟨⟨E(G).ncard, by omega⟩, fun u ↦ ?_⟩
    have hdu : d u ≤ E(G).ncard := by
      rw [← hd u, G.degree_eq_incidenceCount, G.incidenceCount_def]
      exact Set.ncard_le_ncard (G.incidenceSet_subset_edgeSet u) hE
    omega
  · suffices haux : ∀ S : ℕ, ∀ d : V → ℕ, ∑ v, d v = S → Even (∑ v, d v) →
        (∀ u, 2 * d u ≤ ∑ v, d v) → ∃ (m : ℕ) (ends : Fin m → V × V),
          (∀ i, (ends i).1 ≠ (ends i).2) ∧ ∀ v, (ofEdgeList ends).degree v = d v by
      rintro ⟨heven, hdom⟩; obtain ⟨m, ends, hloop, hdeg⟩ := haux (∑ v, d v) d rfl heven hdom
      exact ⟨ULift.{u} (Fin m), ofEdgeList ends, rfl, Set.finite_univ,
        ofEdgeList_loopless hloop, hdeg⟩
    intro S; induction S using Nat.strong_induction_on with
    | ind S ihS =>
      intro d hS heven hdom
      rcases Nat.eq_zero_or_pos S with rfl | hS_pos
      · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun v ↦ by
          simp [degree_ofEdgeList, Finset.sum_eq_zero_iff.mp hS v (mem_univ v)]⟩
      · rcases heven with ⟨M, hM_eq⟩
        have hd_le_M : ∀ x, d x ≤ M := fun x ↦ by have := hdom x; omega
        obtain ⟨u₀, _, hu₀_ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v, d v ≠ 0 by omega)
        obtain ⟨u, _, hu_max⟩ := univ.exists_max_image d ⟨u₀, mem_univ u₀⟩
        have hdu_pos : 1 ≤ d u := by have := hu_max u₀ (mem_univ u₀); omega
        obtain ⟨w₀, hw₀_er, hw₀_ne⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt
          (show 0 < ∑ v ∈ univ.erase u, d v by
            have := add_sum_erase univ d (mem_univ u); have := hd_le_M u; omega))
        obtain ⟨w, hw_er, hw_max⟩ := (univ.erase u).exists_max_image d ⟨w₀, hw₀_er⟩
        have hwu : w ≠ u := (mem_erase.mp hw_er).1
        have hdw_pos : 1 ≤ d w := by have := hw_max w₀ hw₀_er; omega
        set d' : V → ℕ := Function.update (Function.update d u (d u - 1)) w (d w - 1)
        have hsum_d2 : ∑ v, d' v + 2 = ∑ v, d v := sum_update_two_sub d hwu.symm hdu_pos hdw_pos
        have hsum_d' : ∑ v, d' v = 2 * (M - 1) := by omega
        have hdom' : ∀ z, 2 * d' z ≤ ∑ v, d' v := fun z ↦ by
          rw [hsum_d']
          rcases eq_or_ne z w with rfl | hzw; · have := hd_le_M z; simp [d']; omega
          rcases eq_or_ne z u with rfl | hzu; · have := hd_le_M z; simp [d', hzw]; omega
          have hdz_lt_M : d z < M := by
            by_contra hge
            have hdw_M : M ≤ d w :=
              (show M ≤ d z by omega).trans (hw_max z (mem_erase.mpr ⟨hzu, mem_univ z⟩))
            have hdu_M : M ≤ d u := hdw_M.trans (hu_max w (mem_univ w))
            have h3 : ∑ x ∈ ({u, w, z} : Finset V), d x ≤ ∑ v, d v :=
              Finset.sum_le_sum_of_subset (subset_univ _)
            rw [sum_insert (by simp [hwu.symm, Ne.symm hzu]), sum_pair (Ne.symm hzw)] at h3; omega
          simp [d', hzw, hzu]; omega
        obtain ⟨m', ends', hloop', hdeg'⟩ :=
          ihS (∑ v, d' v) (by omega) d' rfl ⟨M - 1, by omega⟩ hdom'
        refine ⟨m' + 1, Fin.snoc ends' (u, w), Fin.lastCases (by simp [hwu.symm])
          (fun j ↦ by simpa using hloop' j), fun v ↦ ?_⟩
        rw [degree_ofEdgeList, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ← degree_ofEdgeList ends' v, hdeg' v]
        rcases eq_or_ne v u with rfl | hvu; · simp [d', hwu.symm]; omega
        rcases eq_or_ne v w with rfl | hvw; · simp [d', hvu]; omega
        simp [d', hvu, hvw]

/-! ### 6. Separation witnesses in `Graph` -/

/-- Separation witness on `Fin 4`: `(3, 3, 1, 1)` is loopless-multigraph realizable yet not
simple-graph graphical because the second Erdős–Gallai inequality fails (`6 > 2 + 1 + 1`). -/
theorem isLooplessDegreeRealizable_not_isGraphical_fin4 :
    IsLooplessDegreeRealizable (![3, 3, 1, 1] : Fin 4 → ℕ) ∧
      ¬ SimpleGraph.IsGraphical (![3, 3, 1, 1] : Fin 4 → ℕ) := by
  refine ⟨(isLooplessDegreeRealizable_iff _).mpr
    ⟨⟨4, by decide⟩, fun u ↦ by fin_cases u <;> decide⟩, fun hg ↦ ?_⟩
  have heg2 := (SimpleGraph.isErdosGallaiPrefix_def _ 2).mp (hg.isErdosGallaiPrefix 2)
  revert heg2; decide

/-- Separation witness on `Fin 3`: `(4, 1, 1)` is multigraph realizable yet not realizable by any
loopless multigraph because `2 * 4 > 4 + 1 + 1`. -/
theorem isDegreeRealizable_not_loopless_fin3 :
    IsDegreeRealizable (![4, 1, 1] : Fin 3 → ℕ) ∧
      ¬ IsLooplessDegreeRealizable (![4, 1, 1] : Fin 3 → ℕ) := by
  refine ⟨(isDegreeRealizable_iff_even _).mpr ⟨3, by decide⟩, ?_⟩
  rw [isLooplessDegreeRealizable_iff]; rintro ⟨_, hdom⟩; have h0 := hdom 0; revert h0; decide

end Graph
