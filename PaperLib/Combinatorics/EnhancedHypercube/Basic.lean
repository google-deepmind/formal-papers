module

public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph

/-!
# Enhanced Hypercubes $Q_{n, k}$

This module develops the $(n, k)$-enhanced hypercube $Q_{n, k}$ introduced by Tzeng and Wei (1991)
on Boolean bitstrings `Fin n → Bool`, where index `r : Fin n` corresponds to bit $x_{r + 1}$ (the
$2^r$ place, with `r = 0` as the least significant bit and `r = n - 1` as the most significant
bit):

1. **$k$-complementary flip and edges**: `SimpleGraph.kComplementaryFlip`, its involutivity,
   identification with `SimpleGraph.cubeAntipode` at `k = 1`, exact Hamming distance `n - k + 1`,
   non-adjacency in `SimpleGraph.hypercubeGraph n` for `1 ≤ k ≤ n - 1`, and the edge predicate
   `SimpleGraph.IsKComplementaryEdge`.
2. **Enhanced hypercube graph**: `SimpleGraph.enhancedHypercubeGraph` ($Q_{n, k}$), decidable
   adjacency, the spanning subgraph inclusion `hypercubeGraph n ≤ enhancedHypercubeGraph n k`, and
   unconditional connectedness `SimpleGraph.connected_enhancedHypercubeGraph`.
3. **Neighborhoods, degrees, regularity, and edge counts**: exact `neighborFinset` splitting,
   $(n + 1)$-regularity, and edge count `(n + 1) * 2 ^ (n - 1)` for `1 ≤ k ≤ n - 1`.
4. **Structural isomorphisms and folded-hypercube automorphisms**: identification of
   `enhancedHypercubeGraph n 1` with `foldedCubeGraph (n + 1)`, the Cartesian box-product
   recursion `enhancedHypercubeGraph (n + 1) (k + 1) ≃g enhancedHypercubeGraph n k □`
   `hypercubeGraph 1`, coordinate-permutation automorphisms
   `SimpleGraph.foldedHypercubeCoordPermIso`, and the involutive automorphism
   `SimpleGraph.foldedHypercubeFlipLastAut` swapping complementary edges with last-coordinate flips
   on $Q_{d, 1}$.
5. **Concrete witnesses**: regularity, edge-count, complementary-adjacency, and non-adjacency
   witnesses on $Q_{3, 2}$ and $Q_{4, 2}$.

## Main declarations

- **Complementary flip and edges**: `SimpleGraph.kComplementaryFlip`,
  `SimpleGraph.kComplementaryFlip_def`, `SimpleGraph.kComplementaryFlip_apply`,
  `SimpleGraph.kComplementaryFlip_involutive`,
  `SimpleGraph.kComplementaryFlip_kComplementaryFlip`,
  `SimpleGraph.kComplementaryFlip_one_eq_cubeAntipode`,
  `SimpleGraph.hammingDist_kComplementaryFlip`, `SimpleGraph.kComplementaryFlip_ne`,
  `SimpleGraph.not_adj_hypercubeGraph_kComplementaryFlip`, `SimpleGraph.IsKComplementaryEdge`,
  `SimpleGraph.isKComplementaryEdge_def`, `SimpleGraph.isKComplementaryEdge_iff`,
  `SimpleGraph.isKComplementaryEdge_symm`, `SimpleGraph.isKComplementaryEdge_irrefl`,
  `SimpleGraph.instDecidableRelIsKComplementaryEdge`,
  `SimpleGraph.not_adj_hypercubeGraph_and_isKComplementaryEdge`.
- **Graph, spanning inclusion, and connectedness**: `SimpleGraph.enhancedHypercubeGraph`,
  `SimpleGraph.enhancedHypercubeGraph_def`, `SimpleGraph.enhancedHypercubeGraph_adj`,
  `SimpleGraph.instDecidableRelEnhancedHypercubeGraphAdj`,
  `SimpleGraph.hypercubeGraph_le_enhancedHypercubeGraph`,
  `SimpleGraph.connected_enhancedHypercubeGraph`.
- **Degrees, regularity, and edge count**: `SimpleGraph.neighborFinset_enhancedHypercubeGraph`,
  `SimpleGraph.degree_enhancedHypercubeGraph`,
  `SimpleGraph.isRegularOfDegree_enhancedHypercubeGraph`,
  `SimpleGraph.card_edgeFinset_enhancedHypercubeGraph`.
- **Isomorphisms and folded-hypercube automorphisms**:
  `SimpleGraph.enhancedHypercubeGraphOneIsoFoldedCubeGraph`,
  `SimpleGraph.enhancedHypercubeGraphSuccIsoBoxProd`,
  `SimpleGraph.foldedHypercubeCoordPermIso`, `SimpleGraph.foldedHypercubeFlipLastAut`,
  `SimpleGraph.foldedHypercubeFlipLastAut_involutive`,
  `SimpleGraph.foldedHypercubeFlipLastAut_kComplementaryFlip`,
  `SimpleGraph.foldedHypercubeFlipLastAut_update_last`.
- **Concrete witnesses**: `SimpleGraph.isRegularOfDegree_enhancedHypercubeGraph_three_two`,
  `SimpleGraph.card_edgeFinset_enhancedHypercubeGraph_four_two`,
  `SimpleGraph.adj_enhancedHypercubeGraph_four_two_complementary_witness`,
  `SimpleGraph.not_adj_enhancedHypercubeGraph_four_two_witness`.

## References

* Yali Sun, Mingzu Zhang, Xing Feng, Xing Yang, *A concentration phenomenon for $h$-extra
  edge-connectivity reliability analysis of enhanced hypercubes $Q_{n,2}$ with exponentially
  many faulty links*, arXiv:2404.17150 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. $k$-Complementary Flip and Complementary Edges -/

section ComplementaryFlip

/-- The **$k$-complementary flip** on `n`-bit Boolean strings `Fin n → Bool`: complements all
lower bits `i` satisfying `i.1 + k ≤ n` (indices $1 \le i + 1 \le n - k + 1$) and preserves all
higher bits with `n < i.1 + k`. -/
def kComplementaryFlip (n k : ℕ) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i.val + k ≤ n then !x i else x i

/-- Definitional unfolding of `SimpleGraph.kComplementaryFlip`. -/
theorem kComplementaryFlip_def (n k : ℕ) (x : Fin n → Bool) :
    kComplementaryFlip n k x = fun i ↦ if i.val + k ≤ n then !x i else x i := rfl

@[simp, grind =] theorem kComplementaryFlip_apply (n k : ℕ) (x : Fin n → Bool) (i : Fin n) :
    kComplementaryFlip n k x i = if i.val + k ≤ n then !x i else x i := rfl

/-- `SimpleGraph.kComplementaryFlip n k` is an involution on `Fin n → Bool`. -/
theorem kComplementaryFlip_involutive (n k : ℕ) :
    Function.Involutive (kComplementaryFlip n k) := by
  intro x
  funext i
  simp only [kComplementaryFlip_apply]
  split_ifs with h
  · exact Bool.not_not (x i)
  · rfl

@[simp] theorem kComplementaryFlip_kComplementaryFlip (n k : ℕ) (x : Fin n → Bool) :
    kComplementaryFlip n k (kComplementaryFlip n k x) = x :=
  kComplementaryFlip_involutive n k x

/-- At `k = 1`, `kComplementaryFlip n 1` complements every bit and coincides with `cubeAntipode`. -/
@[simp] theorem kComplementaryFlip_one_eq_cubeAntipode (n : ℕ) (x : Fin n → Bool) :
    kComplementaryFlip n 1 x = cubeAntipode x := by
  funext i
  have hi : i.val + 1 ≤ n := i.isLt
  simp [kComplementaryFlip_apply, cubeAntipode_apply, hi]

/-- For `1 ≤ k ≤ n`, `kComplementaryFlip n k x` lies at exact Hamming distance `n - k + 1` from
`x`. -/
theorem hammingDist_kComplementaryFlip {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    hammingDist x (kComplementaryFlip n k x) = n - k + 1 := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i ≠ kComplementaryFlip n k x i) =
      Finset.univ.filter fun i : Fin n ↦ i.val < n - k + 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kComplementaryFlip_apply]
    by_cases h : i.val + k ≤ n
    · have hlt : i.val < n - k + 1 := by omega
      simp [h, hlt]
    · have hge : ¬ i.val < n - k + 1 := by omega
      simp [h, hge]
  have hcard : #(Finset.univ.filter fun i : Fin n ↦ i.val < n - k + 1) = n - k + 1 := by
    let e : Fin (n - k + 1) ↪ Fin n := Fin.castLEEmb (by omega)
    have hmap : (Finset.univ : Finset (Fin (n - k + 1))).map e =
        Finset.univ.filter fun i : Fin n ↦ i.val < n - k + 1 := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e,
        Fin.castLEEmb_apply]
      constructor
      · rintro ⟨j, rfl⟩; exact j.isLt
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hammingDist, hfilter, hcard]

/-- For `1 ≤ k ≤ n`, `kComplementaryFlip n k` has no fixed points. -/
theorem kComplementaryFlip_ne {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    kComplementaryFlip n k x ≠ x := by
  intro heq
  have hd := hammingDist_kComplementaryFlip hk1 hkn x
  rw [heq, hammingDist_self] at hd
  omega

/-- For `1 ≤ k ≤ n - 1`, `x` and `kComplementaryFlip n k x` are at Hamming distance at least `2`
and therefore not adjacent in `hypercubeGraph n`. -/
theorem not_adj_hypercubeGraph_kComplementaryFlip {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x : Fin n → Bool) :
    ¬ (hypercubeGraph n).Adj x (kComplementaryFlip n k x) := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one,
    hammingDist_kComplementaryFlip hk1 (by omega)]
  omega

/-- Predicate for a **$k$-complementary edge** between `x` and `y` in `Fin n → Bool`: `x ≠ y` and
`y = kComplementaryFlip n k x`. -/
def IsKComplementaryEdge (n k : ℕ) (x y : Fin n → Bool) : Prop :=
  x ≠ y ∧ y = kComplementaryFlip n k x

/-- Definitional unfolding of `SimpleGraph.IsKComplementaryEdge`. -/
theorem isKComplementaryEdge_def (n k : ℕ) (x y : Fin n → Bool) :
    IsKComplementaryEdge n k x y ↔ x ≠ y ∧ y = kComplementaryFlip n k x := Iff.rfl

@[simp, grind =] theorem isKComplementaryEdge_iff (n k : ℕ) (x y : Fin n → Bool) :
    IsKComplementaryEdge n k x y ↔ x ≠ y ∧ y = kComplementaryFlip n k x := Iff.rfl

/-- `SimpleGraph.IsKComplementaryEdge` is symmetric. -/
theorem isKComplementaryEdge_symm {n k : ℕ} {x y : Fin n → Bool}
    (h : IsKComplementaryEdge n k x y) : IsKComplementaryEdge n k y x := by
  refine ⟨h.1.symm, ?_⟩
  rw [h.2, kComplementaryFlip_kComplementaryFlip]

/-- `SimpleGraph.IsKComplementaryEdge` is irreflexive. -/
theorem isKComplementaryEdge_irrefl (n k : ℕ) (x : Fin n → Bool) :
    ¬ IsKComplementaryEdge n k x x :=
  fun h ↦ h.1 rfl

/-- Decidable instance for `SimpleGraph.IsKComplementaryEdge`. -/
instance instDecidableRelIsKComplementaryEdge (n k : ℕ) :
    DecidableRel (IsKComplementaryEdge n k) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ y = kComplementaryFlip n k x))

/-- For `1 ≤ k ≤ n - 1`, hypercube edges and $k$-complementary edges are disjoint. -/
theorem not_adj_hypercubeGraph_and_isKComplementaryEdge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x y : Fin n → Bool) :
    ¬ ((hypercubeGraph n).Adj x y ∧ IsKComplementaryEdge n k x y) := by
  rintro ⟨hadj, -, rfl⟩
  exact not_adj_hypercubeGraph_kComplementaryFlip hk1 hkn x hadj

end ComplementaryFlip

/-! ### 2. The $(n, k)$-Enhanced Hypercube Graph -/

section EnhancedHypercube

/-- The **$(n, k)$-enhanced hypercube** $Q_{n, k}$ on Boolean bitstrings `Fin n → Bool`, formed
from the $n$-dimensional hypercube `hypercubeGraph n` by adjoining all $k$-complementary edges
`IsKComplementaryEdge n k`. -/
def enhancedHypercubeGraph (n k : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := (hypercubeGraph n).Adj x y ∨ IsKComplementaryEdge n k x y
  symm := ⟨fun _ _ h ↦ h.imp (fun hq ↦ hq.symm) isKComplementaryEdge_symm⟩
  loopless := ⟨fun x h ↦ h.elim ((hypercubeGraph n).loopless.irrefl x)
    (isKComplementaryEdge_irrefl n k x)⟩

/-- Definitional unfolding of `SimpleGraph.enhancedHypercubeGraph` adjacency. -/
theorem enhancedHypercubeGraph_def (n k : ℕ) :
    (enhancedHypercubeGraph n k).Adj =
      fun x y ↦ (hypercubeGraph n).Adj x y ∨ IsKComplementaryEdge n k x y := rfl

@[simp, grind =] theorem enhancedHypercubeGraph_adj {n k : ℕ} {x y : Fin n → Bool} :
    (enhancedHypercubeGraph n k).Adj x y ↔
      (hypercubeGraph n).Adj x y ∨ IsKComplementaryEdge n k x y := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.enhancedHypercubeGraph`. -/
instance instDecidableRelEnhancedHypercubeGraphAdj (n k : ℕ) :
    DecidableRel (enhancedHypercubeGraph n k).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((hypercubeGraph n).Adj x y ∨ IsKComplementaryEdge n k x y))

/-- The $n$-dimensional hypercube is a spanning subgraph of every $(n, k)$-enhanced hypercube. -/
theorem hypercubeGraph_le_enhancedHypercubeGraph (n k : ℕ) :
    hypercubeGraph n ≤ enhancedHypercubeGraph n k :=
  fun _ _ hadj ↦ Or.inl hadj

/-- Every enhanced hypercube `enhancedHypercubeGraph n k` is connected. -/
theorem connected_enhancedHypercubeGraph (n k : ℕ) :
    (enhancedHypercubeGraph n k).Connected :=
  (connected_hypercubeGraph n).mono (hypercubeGraph_le_enhancedHypercubeGraph n k)

end EnhancedHypercube

/-! ### 3. Neighborhoods, Degrees, Regularity, and Edge Count -/

section DegreeAndEdges

/-- For `1 ≤ k ≤ n - 1`, the neighbor finset of `x` in `enhancedHypercubeGraph n k` is obtained by
inserting `kComplementaryFlip n k x` into the hypercube neighbor finset of `x`. -/
theorem neighborFinset_enhancedHypercubeGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x : Fin n → Bool) :
    (enhancedHypercubeGraph n k).neighborFinset x =
      insert (kComplementaryFlip n k x) ((hypercubeGraph n).neighborFinset x) := by
  ext y
  simp only [mem_neighborFinset, enhancedHypercubeGraph_adj, isKComplementaryEdge_iff,
    Finset.mem_insert]
  constructor
  · rintro (hq | ⟨-, rfl⟩)
    · exact Or.inr hq
    · exact Or.inl rfl
  · rintro (rfl | hq)
    · exact Or.inr ⟨(kComplementaryFlip_ne hk1 (by omega) x).symm, rfl⟩
    · exact Or.inl hq

/-- For `1 ≤ k ≤ n - 1`, every vertex of `enhancedHypercubeGraph n k` has degree `n + 1`. -/
@[simp] theorem degree_enhancedHypercubeGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x : Fin n → Bool) :
    (enhancedHypercubeGraph n k).degree x = n + 1 := by
  have hnotmem : kComplementaryFlip n k x ∉ (hypercubeGraph n).neighborFinset x := by
    rw [mem_neighborFinset]
    exact not_adj_hypercubeGraph_kComplementaryFlip hk1 hkn x
  rw [← card_neighborFinset_eq_degree, neighborFinset_enhancedHypercubeGraph hk1 hkn x,
    Finset.card_insert_of_notMem hnotmem, card_neighborFinset_eq_degree, degree_hypercubeGraph]

/-- For `1 ≤ k ≤ n - 1`, `enhancedHypercubeGraph n k` is `(n + 1)`-regular. -/
theorem isRegularOfDegree_enhancedHypercubeGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (enhancedHypercubeGraph n k).IsRegularOfDegree (n + 1) :=
  fun x ↦ degree_enhancedHypercubeGraph hk1 hkn x

/-- For `1 ≤ k ≤ n - 1`, the $(n, k)$-enhanced hypercube has `(n + 1) * 2 ^ (n - 1)` edges. -/
theorem card_edgeFinset_enhancedHypercubeGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    #(enhancedHypercubeGraph n k).edgeFinset = (n + 1) * 2 ^ (n - 1) := by
  have htwo : 2 * #(enhancedHypercubeGraph n k).edgeFinset = 2 ^ n * (n + 1) := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp [degree_enhancedHypercubeGraph hk1 hkn, Fintype.card_pi]
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ n * (n + 1) = 2 * ((n + 1) * 2 ^ (n - 1)) := by
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [h2]
    ring
  omega

end DegreeAndEdges

/-! ### 4. Structural Isomorphisms and Folded-Hypercube Automorphisms -/

section IsomorphismsAndAutomorphisms

/-- For `2 ≤ n`, `enhancedHypercubeGraph n 1` is isomorphic via the identity map to the folded
hypercube `foldedCubeGraph (n + 1)` on `Fin n → Bool`. -/
def enhancedHypercubeGraphOneIsoFoldedCubeGraph (n : ℕ) (hn : 2 ≤ n) :
    enhancedHypercubeGraph n 1 ≃g foldedCubeGraph (n + 1) where
  toEquiv := Equiv.refl (Fin n → Bool)
  map_rel_iff' {x y} := by
    change (foldedCubeGraph (n + 1)).Adj x y ↔ (enhancedHypercubeGraph n 1).Adj x y
    rw [foldedCubeGraph_adj_iff_short_or_long, isShortCubeEdge_iff,
      ← hypercubeGraph_adj_iff_hammingDist_eq_one, isLongCubeEdge_iff_eq_not (by omega),
      enhancedHypercubeGraph_adj, isKComplementaryEdge_iff,
      kComplementaryFlip_one_eq_cubeAntipode]
    constructor
    · rintro (hq | rfl)
      · exact Or.inl hq
      · exact Or.inr ⟨(cubeAntipode_ne (by omega) x).symm, rfl⟩
    · rintro (hq | ⟨-, rfl⟩)
      · exact Or.inl hq
      · exact Or.inr rfl

/-- Evaluation of `SimpleGraph.enhancedHypercubeGraphOneIsoFoldedCubeGraph`. -/
theorem enhancedHypercubeGraphOneIsoFoldedCubeGraph_apply (n : ℕ) (hn : 2 ≤ n)
    (x : Fin n → Bool) :
    enhancedHypercubeGraphOneIsoFoldedCubeGraph n hn x = x := rfl

/-- Evaluation of the inverse of `SimpleGraph.enhancedHypercubeGraphOneIsoFoldedCubeGraph`. -/
theorem enhancedHypercubeGraphOneIsoFoldedCubeGraph_symm_apply (n : ℕ) (hn : 2 ≤ n)
    (x : Fin n → Bool) :
    (enhancedHypercubeGraphOneIsoFoldedCubeGraph n hn).symm x = x := rfl

/-- Box-product recursion for enhanced hypercubes: for `1 ≤ k ≤ n`, splitting off the most
significant bit `Fin.last n` gives a graph isomorphism
`enhancedHypercubeGraph (n + 1) (k + 1) ≃g enhancedHypercubeGraph n k □ hypercubeGraph 1`. -/
def enhancedHypercubeGraphSuccIsoBoxProd (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    enhancedHypercubeGraph (n + 1) (k + 1) ≃g enhancedHypercubeGraph n k □ hypercubeGraph 1 where
  toFun x := (fun i ↦ x i.castSucc, fun _ ↦ x (Fin.last n))
  invFun p i := Fin.lastCases (p.2 0) p.1 i
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by
    ext i
    · simp
    · fin_cases i; simp
  map_rel_iff' {x y} := by
    simp only [boxProd_adj, Equiv.coe_fn_mk]
    have hlast_eq : ((fun _ : Fin 1 ↦ x (Fin.last n)) = (fun _ : Fin 1 ↦ y (Fin.last n))) ↔
        x (Fin.last n) = y (Fin.last n) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    have hlast_adj : (hypercubeGraph 1).Adj (fun _ : Fin 1 ↦ x (Fin.last n))
        (fun _ : Fin 1 ↦ y (Fin.last n)) ↔ x (Fin.last n) ≠ y (Fin.last n) := by
      rw [hypercubeGraph_adj]
      exact ⟨fun ⟨_, hne, _⟩ ↦ hne,
        fun hne ↦ ⟨0, hne, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩⟩
    have hflip : ∀ z : Fin (n + 1) → Bool,
        (fun i : Fin n ↦ kComplementaryFlip (n + 1) (k + 1) z i.castSucc) =
          kComplementaryFlip n k (fun i : Fin n ↦ z i.castSucc) := fun z ↦ by
      funext i
      simp only [kComplementaryFlip_apply, Fin.val_castSucc]
      have hiff : i.val + (k + 1) ≤ n + 1 ↔ i.val + k ≤ n := by omega
      simp [hiff]
    have hflip_last : ∀ z : Fin (n + 1) → Bool,
        kComplementaryFlip (n + 1) (k + 1) z (Fin.last n) = z (Fin.last n) := fun z ↦ by
      simp only [kComplementaryFlip_apply, Fin.val_last]
      have hgt : ¬ (n + (k + 1) ≤ n + 1) := by omega
      simp [hgt]
    rw [hlast_eq, hlast_adj, enhancedHypercubeGraph_adj, enhancedHypercubeGraph_adj,
      isKComplementaryEdge_iff, isKComplementaryEdge_iff]
    constructor
    · rintro (⟨hq | ⟨_, hcomp⟩, hlast⟩ | ⟨hlast, hinit⟩)
      · left
        rw [hypercubeGraph_adj] at hq ⊢
        obtain ⟨i, hne, heq⟩ := hq
        refine ⟨i.castSucc, hne, fun j hj ↦ ?_⟩
        refine Fin.lastCases (fun _ ↦ hlast)
          (fun m hm ↦ heq m fun hmi ↦ hm (congrArg Fin.castSucc hmi)) j hj
      · right
        have hy : y = kComplementaryFlip (n + 1) (k + 1) x := by
          funext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [hflip_last, hlast]
          · exact (congrFun hcomp i).trans (congrFun (hflip x).symm i)
        exact ⟨hy ▸ (kComplementaryFlip_ne (by omega) (by omega) x).symm, hy⟩
      · left
        rw [hypercubeGraph_adj]
        refine ⟨Fin.last n, hlast, fun j hj ↦ ?_⟩
        refine Fin.lastCases (fun h ↦ (h rfl).elim)
          (fun i _ ↦ congrFun hinit i) j hj
    · rintro (hq | ⟨_, hcomp⟩)
      · rw [hypercubeGraph_adj] at hq
        obtain ⟨j, hne, heq⟩ := hq
        refine Fin.lastCases ?_ (fun i hi_ne hi_eq ↦ ?_) j hne heq
        · intro hlast heq_last
          right
          exact ⟨hlast, funext fun i ↦ heq_last i.castSucc (Fin.castSucc_ne_last i)⟩
        · left
          refine ⟨Or.inl ?_, hi_eq (Fin.last n) (Fin.castSucc_ne_last i).symm⟩
          rw [hypercubeGraph_adj]
          exact ⟨i, hi_ne, fun m hmi ↦ hi_eq m.castSucc (Fin.castSucc_injective n |>.ne hmi)⟩
      · left
        have hlast : x (Fin.last n) = y (Fin.last n) := by
          rw [hcomp, hflip_last]
        have hinit : (fun i : Fin n ↦ y i.castSucc) =
            kComplementaryFlip n k (fun i : Fin n ↦ x i.castSucc) := by
          rw [hcomp, hflip]
        exact ⟨Or.inr ⟨hinit ▸ (kComplementaryFlip_ne hk1 hkn _).symm, hinit⟩, hlast⟩

@[simp] theorem enhancedHypercubeGraphSuccIsoBoxProd_apply (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin (n + 1) → Bool) :
    enhancedHypercubeGraphSuccIsoBoxProd n k hk1 hkn x =
      (fun i : Fin n ↦ x i.castSucc, fun _ : Fin 1 ↦ x (Fin.last n)) := rfl

@[simp] theorem enhancedHypercubeGraphSuccIsoBoxProd_symm_apply (n k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (p : (Fin n → Bool) × (Fin 1 → Bool)) (i : Fin (n + 1)) :
    (enhancedHypercubeGraphSuccIsoBoxProd n k hk1 hkn).symm p i =
      Fin.lastCases (p.2 0) p.1 i := rfl

/-- Coordinate-permutation automorphism of the folded hypercube `enhancedHypercubeGraph d 1`,
acting by precomposition with `σ.symm`. -/
def foldedHypercubeCoordPermIso (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    enhancedHypercubeGraph d 1 ≃g enhancedHypercubeGraph d 1 where
  toEquiv := σ.arrowCongr (Equiv.refl Bool)
  map_rel_iff' {x y} := by
    have hhc := (hammingGraphCongr σ (Equiv.refl Bool)).map_rel_iff' (a := x) (b := y)
    have hflip : ∀ z : Fin d → Bool,
        kComplementaryFlip d 1 (fun i ↦ z (σ.symm i)) =
          fun i ↦ kComplementaryFlip d 1 z (σ.symm i) := fun z ↦ by
      funext i
      simp only [kComplementaryFlip_one_eq_cubeAntipode, cubeAntipode_apply]
    change (hypercubeGraph d).Adj (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) ∨
        IsKComplementaryEdge d 1 (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) ↔
      (hypercubeGraph d).Adj x y ∨ IsKComplementaryEdge d 1 x y
    have hcomp_iff :
        IsKComplementaryEdge d 1 (fun i ↦ x (σ.symm i)) (fun i ↦ y (σ.symm i)) ↔
          IsKComplementaryEdge d 1 x y := by
      simp only [isKComplementaryEdge_iff, hflip]
      have heq_iff : ∀ a b : Fin d → Bool,
          ((fun i ↦ a (σ.symm i)) = (fun i ↦ b (σ.symm i))) ↔ a = b := fun a b ↦
        (σ.arrowCongr (Equiv.refl Bool)).injective.eq_iff
      rw [ne_eq, heq_iff, heq_iff]
    exact or_congr hhc hcomp_iff

@[simp] theorem foldedHypercubeCoordPermIso_apply (d : ℕ) (σ : Equiv.Perm (Fin d))
    (x : Fin d → Bool) :
    foldedHypercubeCoordPermIso d σ x = fun i ↦ x (σ.symm i) := rfl

@[simp] theorem foldedHypercubeCoordPermIso_symm_apply (d : ℕ) (σ : Equiv.Perm (Fin d))
    (x : Fin d → Bool) :
    (foldedHypercubeCoordPermIso d σ).symm x = fun i ↦ x (σ i) := rfl

private lemma flipLast_last (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    (if (⟨d - 1, by omega⟩ : Fin d).val + 1 < d then
      xor (x ⟨d - 1, by omega⟩) (x ⟨d - 1, by omega⟩) else x ⟨d - 1, by omega⟩) =
      x ⟨d - 1, by omega⟩ := by
  have hnot : ¬ (d - 1 + 1 < d) := by omega
  simp [hnot]

private lemma flipLast_involutive (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    (fun i : Fin d ↦
      if i.val + 1 < d then
        xor (if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i)
          (if (⟨d - 1, by omega⟩ : Fin d).val + 1 < d then
            xor (x ⟨d - 1, by omega⟩) (x ⟨d - 1, by omega⟩) else x ⟨d - 1, by omega⟩)
      else if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i) = x := by
  funext i
  rw [flipLast_last d hd x]
  by_cases hi : i.val + 1 < d
  · simp only [hi, ↓reduceIte]
    cases x i <;> cases x ⟨d - 1, by omega⟩ <;> rfl
  · simp [hi]

private lemma flipLast_kComplementaryFlip (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    (fun i : Fin d ↦
      if i.val + 1 < d then
        xor (kComplementaryFlip d 1 x i) (kComplementaryFlip d 1 x ⟨d - 1, by omega⟩)
      else kComplementaryFlip d 1 x i) =
      Function.update
        (fun i : Fin d ↦ if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i)
        ⟨d - 1, by omega⟩
        (!(if (⟨d - 1, by omega⟩ : Fin d).val + 1 < d then
          xor (x ⟨d - 1, by omega⟩) (x ⟨d - 1, by omega⟩) else x ⟨d - 1, by omega⟩)) := by
  funext i
  rw [flipLast_last d hd x]
  simp only [kComplementaryFlip_one_eq_cubeAntipode, cubeAntipode_apply]
  by_cases hi : i.val + 1 < d
  · have hne : i ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp only [hi, ↓reduceIte, Function.update_of_ne hne]
    cases x i <;> cases x ⟨d - 1, by omega⟩ <;> rfl
  · have heq : i = ⟨d - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    rw [heq]
    have hnot : ¬ (d - 1 + 1 < d) := by omega
    simp [hnot]

private lemma flipLast_update_last (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    (fun i : Fin d ↦
      if i.val + 1 < d then
        xor (Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩) i)
          (Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩) ⟨d - 1, by omega⟩)
      else Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩) i) =
      kComplementaryFlip d 1
        (fun i : Fin d ↦ if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i) := by
  funext i
  simp only [kComplementaryFlip_one_eq_cubeAntipode, cubeAntipode_apply, Function.update_self]
  by_cases hi : i.val + 1 < d
  · have hne : i ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp only [hi, ↓reduceIte, Function.update_of_ne hne]
    cases x i <;> cases x ⟨d - 1, by omega⟩ <;> rfl
  · have heq : i = ⟨d - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    rw [heq]
    have hnot : ¬ (d - 1 + 1 < d) := by omega
    simp [hnot]

private lemma flipLast_map_adj (d : ℕ) (hd : 2 ≤ d) {x y : Fin d → Bool}
    (hadj : (enhancedHypercubeGraph d 1).Adj x y) :
    (enhancedHypercubeGraph d 1).Adj
      (fun i ↦ if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i)
      (fun i ↦ if i.val + 1 < d then xor (y i) (y ⟨d - 1, by omega⟩) else y i) := by
  rw [enhancedHypercubeGraph_adj] at hadj ⊢
  rcases hadj with hq | ⟨-, rfl⟩
  · rw [hypercubeGraph_adj_iff_exists_update_not] at hq
    obtain ⟨j, rfl⟩ := hq
    by_cases hj : j.val + 1 < d
    · left
      rw [hypercubeGraph_adj_iff_exists_update_not]
      refine ⟨j, funext fun i ↦ ?_⟩
      have hlast_ne : (⟨d - 1, by omega⟩ : Fin d) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      by_cases hij : i = j
      · subst hij
        simp only [hj, ↓reduceIte, Function.update_self, Function.update_of_ne hlast_ne]
        cases x i <;> cases x ⟨d - 1, by omega⟩ <;> rfl
      · simp only [Function.update_of_ne hij, Function.update_of_ne hlast_ne]
    · right
      have hjeq : j = ⟨d - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      rw [hjeq, flipLast_update_last d hd x, isKComplementaryEdge_iff]
      exact ⟨(kComplementaryFlip_ne (by omega) (by omega) _).symm, rfl⟩
  · left
    rw [flipLast_kComplementaryFlip d hd x]
    exact adj_hypercubeGraph_update _ ⟨d - 1, by omega⟩ (Bool.not_ne_self _)

/-- Involutive graph automorphism of the folded hypercube `enhancedHypercubeGraph d 1` (for
`2 ≤ d`) sending `x` to `fun i ↦ if i.1 + 1 < d then xor (x i) (x ⟨d - 1, _⟩) else x i`, which
swaps complementary edges with last-coordinate hypercube edges. -/
def foldedHypercubeFlipLastAut (d : ℕ) (hd : 2 ≤ d) :
    enhancedHypercubeGraph d 1 ≃g enhancedHypercubeGraph d 1 where
  toFun x i := if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i
  invFun x i := if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i
  left_inv x := by exact flipLast_involutive d hd x
  right_inv x := by exact flipLast_involutive d hd x
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ?_, flipLast_map_adj d hd⟩
    have h' := flipLast_map_adj d hd h
    rwa [flipLast_involutive d hd x, flipLast_involutive d hd y] at h'

@[simp] theorem foldedHypercubeFlipLastAut_apply (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool)
    (i : Fin d) :
    foldedHypercubeFlipLastAut d hd x i =
      if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i := rfl

@[simp] theorem foldedHypercubeFlipLastAut_symm_apply (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool)
    (i : Fin d) :
    (foldedHypercubeFlipLastAut d hd).symm x i =
      if i.val + 1 < d then xor (x i) (x ⟨d - 1, by omega⟩) else x i := rfl

/-- `SimpleGraph.foldedHypercubeFlipLastAut d hd` is an involution. -/
theorem foldedHypercubeFlipLastAut_involutive (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    foldedHypercubeFlipLastAut d hd (foldedHypercubeFlipLastAut d hd x) = x :=
  flipLast_involutive d hd x

/-- `foldedHypercubeFlipLastAut` maps each complementary edge `(x, kComplementaryFlip d 1 x)` to a
last-coordinate hypercube flip. -/
theorem foldedHypercubeFlipLastAut_kComplementaryFlip (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    foldedHypercubeFlipLastAut d hd (kComplementaryFlip d 1 x) =
      Function.update (foldedHypercubeFlipLastAut d hd x) ⟨d - 1, by omega⟩
        (!(foldedHypercubeFlipLastAut d hd x ⟨d - 1, by omega⟩)) :=
  flipLast_kComplementaryFlip d hd x

/-- `foldedHypercubeFlipLastAut` maps each last-coordinate hypercube flip to the complementary
flip `kComplementaryFlip d 1`. -/
theorem foldedHypercubeFlipLastAut_update_last (d : ℕ) (hd : 2 ≤ d) (x : Fin d → Bool) :
    foldedHypercubeFlipLastAut d hd
        (Function.update x ⟨d - 1, by omega⟩ (!x ⟨d - 1, by omega⟩)) =
      kComplementaryFlip d 1 (foldedHypercubeFlipLastAut d hd x) :=
  flipLast_update_last d hd x

end IsomorphismsAndAutomorphisms

/-! ### 5. Concrete Witnesses on $Q_{3, 2}$ and $Q_{4, 2}$ -/

section Witnesses

/-- Regularity witness on $Q_{3, 2}$: `enhancedHypercubeGraph 3 2` is `4`-regular. -/
theorem isRegularOfDegree_enhancedHypercubeGraph_three_two :
    (enhancedHypercubeGraph 3 2).IsRegularOfDegree 4 :=
  isRegularOfDegree_enhancedHypercubeGraph (by omega) (by omega)

/-- Edge-count witness on $Q_{4, 2}$: `enhancedHypercubeGraph 4 2` has `40` edges. -/
theorem card_edgeFinset_enhancedHypercubeGraph_four_two :
    #(enhancedHypercubeGraph 4 2).edgeFinset = 40 := by
  simpa using card_edgeFinset_enhancedHypercubeGraph (n := 4) (k := 2) (by omega) (by omega)

/-- Positive complementary-adjacency witness on $Q_{4, 2}$: `![false, false, false, false]` and
`![true, true, true, false]` are adjacent via a `2`-complementary edge (and not adjacent in
`hypercubeGraph 4`). -/
theorem adj_enhancedHypercubeGraph_four_two_complementary_witness :
    (enhancedHypercubeGraph 4 2).Adj ![false, false, false, false] ![true, true, true, false] ∧
      ¬ (hypercubeGraph 4).Adj ![false, false, false, false] ![true, true, true, false] := by
  refine ⟨Or.inr ⟨by decide, ?_⟩, ?_⟩
  · funext i
    fin_cases i <;> decide
  · rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
    decide

/-- Negative non-adjacency witness on $Q_{4, 2}$: `![false, false, false, false]` and
`![true, true, false, false]` are distinct vertices at Hamming distance `2` that are not adjacent
in `enhancedHypercubeGraph 4 2`. -/
theorem not_adj_enhancedHypercubeGraph_four_two_witness :
    (![false, false, false, false] : Fin 4 → Bool) ≠ ![true, true, false, false] ∧
      ¬ (enhancedHypercubeGraph 4 2).Adj
        ![false, false, false, false] ![true, true, false, false] := by
  refine ⟨by decide, ?_⟩
  rw [enhancedHypercubeGraph_adj, hypercubeGraph_adj_iff_hammingDist_eq_one,
    isKComplementaryEdge_iff]
  rintro (hd | ⟨-, hcomp⟩)
  · revert hd; decide
  · have h2 := congrFun hcomp 2
    simp [kComplementaryFlip_apply] at h2

end Witnesses

end SimpleGraph
