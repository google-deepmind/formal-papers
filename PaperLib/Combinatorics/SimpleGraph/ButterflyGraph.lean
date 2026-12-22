module

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Bitwise

/-!
# The $r$-Dimensional Butterfly Network

This module develops the $r$-dimensional butterfly network $\mathrm{BF}(r)$ on vertex type
`Fin (r + 1) × (Fin r → Bool)`: adjacency, counts, bipartiteness, vertex degrees, edge count,
canonical involutive automorphisms, isometric recursive sub-butterfly embeddings and $1$-Lipschitz
retraction, boundary bit barriers, unique cross-level geodesics, connectedness, exact diameter
$2r$, MSB-first binary indexing, and concrete witnesses on $\mathrm{BF}(2)$.

## Main declarations
* `butterflyGraph`, `butterflyGraph_def`, `butterflyGraph_adj`, `butterflyGraph_adj_iff`,
  `butterflyGraph_adj_level_succ`, `card_butterflyVertex`, `isBipartite_butterflyGraph`,
  `degree_butterflyGraph_zero`, `degree_butterflyGraph_last`, `degree_butterflyGraph_internal`,
  `degree_butterflyGraph_eq_two_iff`, `card_edgeFinset_butterflyGraph`.
* `butterflyLevelZeroSwap`, `butterflyRevIso`, `butterflyLevelLastSwap`, `butterflySubEmbed`,
  `butterflyProj`, `butterflyProj_adj_or_eq`, `butterflyProj_butterflySubEmbed`,
  `dist_butterflySubEmbed`.
* `natAbs_level_sub_le_length_walk`, `walk_eq_bit_zero_of_forall_level_ne_zero`,
  `exists_level_zero_of_bit_zero_ne`, `walk_eq_bit_last_of_forall_level_ne_last`,
  `exists_level_last_of_bit_last_ne`, `butterflyCrossWalk`, `length_butterflyCrossWalk`,
  `getVert_butterflyCrossWalk`, `dist_butterflyGraph_zero_last`, `isGeodesic_butterflyCrossWalk`,
  `eq_butterflyCrossWalk_of_isGeodesic`, `support_inter_level_zero_butterflyCrossWalk`,
  `support_inter_level_last_butterflyCrossWalk`, `butterflySameLastBitWalk`,
  `butterflySameZeroBitWalk`, `connected_butterflyGraph`, `dist_butterflyGraph_le_two_mul`,
  `ediam_butterflyGraph`, `diam_butterflyGraph`, `butterflyFinEquiv`.
* `adj_butterflyGraph_two_witness`, `not_adj_butterflyGraph_two_witness`,
  `dist_butterflyGraph_two_cross_witness`, `dist_butterflyGraph_two_same_last_witness`,
  `dist_butterflyGraph_two_diff_last_witness`, `unique_geodesic_butterflyGraph_two_witness`.

## References

* Paul Manuel, Sandi Klavzar, R. Prabha, Andrew Arokiaraj, *The geodesic cover problem for
  butterfly networks*, arXiv:2210.12675 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section
namespace SimpleGraph

/-! ### 1. Definition and Basic Adjacency API -/
section Definition

/-- The $r$-dimensional **butterfly network** $\mathrm{BF}(r)$ on vertex set
`Fin (r + 1) × (Fin r → Bool)`: two vertices are adjacent iff their levels differ by `1` and
their bit strings agree outside the lower level's bit. -/
def butterflyGraph (r : ℕ) : SimpleGraph (Fin (r + 1) × (Fin r → Bool)) where
  Adj u v :=
    (if h : u.1.val < r then v.1.val = u.1.val + 1 ∧
      (v.2 = u.2 ∨ v.2 = Function.update u.2 ⟨u.1.val, h⟩ (!u.2 ⟨u.1.val, h⟩)) else False) ∨
    (if h : v.1.val < r then u.1.val = v.1.val + 1 ∧
      (u.2 = v.2 ∨ u.2 = Function.update v.2 ⟨v.1.val, h⟩ (!v.2 ⟨v.1.val, h⟩)) else False)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> split_ifs at h <;> omega⟩

/-- Computable adjacency decidability for `SimpleGraph.butterflyGraph r`. -/
instance instDecidableRelButterflyGraphAdj (r : ℕ) :
    DecidableRel (butterflyGraph r).Adj := fun u v ↦
  inferInstanceAs <| Decidable (
    (if h : u.1.val < r then v.1.val = u.1.val + 1 ∧
      (v.2 = u.2 ∨ v.2 = Function.update u.2 ⟨u.1.val, h⟩ (!u.2 ⟨u.1.val, h⟩)) else False) ∨
    (if h : v.1.val < r then u.1.val = v.1.val + 1 ∧
      (u.2 = v.2 ∨ u.2 = Function.update v.2 ⟨v.1.val, h⟩ (!v.2 ⟨v.1.val, h⟩)) else False))

/-- Definitional expansion of `SimpleGraph.butterflyGraph`. -/
theorem butterflyGraph_def (r : ℕ) :
    butterflyGraph r =
      { Adj := fun u v ↦
          (if h : u.1.val < r then v.1.val = u.1.val + 1 ∧
            (v.2 = u.2 ∨ v.2 = Function.update u.2 ⟨u.1.val, h⟩ (!u.2 ⟨u.1.val, h⟩)) else False) ∨
          (if h : v.1.val < r then u.1.val = v.1.val + 1 ∧
            (u.2 = v.2 ∨ u.2 = Function.update v.2 ⟨v.1.val, h⟩ (!v.2 ⟨v.1.val, h⟩)) else False)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by rcases h with h | h <;> split_ifs at h <;> omega⟩ } := rfl

/-- Adjacency in `SimpleGraph.butterflyGraph r` holds iff one vertex sits one level above the
other and their bit strings agree or differ solely at the lower level's bit. -/
@[simp, grind =]
theorem butterflyGraph_adj {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)} :
    (butterflyGraph r).Adj u v ↔
      (∃ h : u.1.val < r, v.1.val = u.1.val + 1 ∧
        (v.2 = u.2 ∨ v.2 = Function.update u.2 ⟨u.1.val, h⟩ (!u.2 ⟨u.1.val, h⟩))) ∨
      (∃ h : v.1.val < r, u.1.val = v.1.val + 1 ∧
        (u.2 = v.2 ∨ u.2 = Function.update v.2 ⟨v.1.val, h⟩ (!v.2 ⟨v.1.val, h⟩))) := by
  change (_ ∨ _) ↔ _; by_cases hu : u.1.val < r <;> by_cases hv : v.1.val < r <;> simp [hu, hv]

private lemma eq_or_eq_update_not_iff {r : ℕ} (j : Fin r) (s t : Fin r → Bool) :
    (t = s ∨ t = Function.update s j (!s j)) ↔ ∀ i : Fin r, i ≠ j → t i = s i := by
  refine ⟨fun h i hi ↦ h.elim (fun heq ↦ heq ▸ rfl) (fun heq ↦ heq ▸ Function.update_of_ne hi _ _),
    fun h ↦ ?_⟩
  by_cases htj : t j = s j
  · exact Or.inl (funext fun i ↦ if hij : i = j then hij ▸ htj else h i hij)
  · refine Or.inr (funext fun i ↦ ?_); by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; cases hsi : s i <;> cases hti : t i <;> simp_all
    · rw [Function.update_of_ne hij]; exact h i hij

/-- Coordinatewise adjacency characterization in `SimpleGraph.butterflyGraph r`. -/
theorem butterflyGraph_adj_iff {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)} :
    (butterflyGraph r).Adj u v ↔
      (v.1.val = u.1.val + 1 ∧ ∀ i : Fin r, i.val ≠ u.1.val → v.2 i = u.2 i) ∨
      (u.1.val = v.1.val + 1 ∧ ∀ i : Fin r, i.val ≠ v.1.val → u.2 i = v.2 i) := by
  rw [butterflyGraph_adj]; constructor
  · rintro (⟨h, hv, hbit⟩ | ⟨h, hu, hbit⟩)
    · exact Or.inl ⟨hv, fun i hi ↦ (eq_or_eq_update_not_iff ⟨u.1.val, h⟩ u.2 v.2).mp hbit i
        (fun heq ↦ hi (congrArg Fin.val heq))⟩
    · exact Or.inr ⟨hu, fun i hi ↦ (eq_or_eq_update_not_iff ⟨v.1.val, h⟩ v.2 u.2).mp hbit i
        (fun heq ↦ hi (congrArg Fin.val heq))⟩
  · rintro (⟨hv, hbit⟩ | ⟨hu, hbit⟩)
    · have h : u.1.val < r := by have := v.1.isLt; omega
      exact Or.inl ⟨h, hv, (eq_or_eq_update_not_iff ⟨u.1.val, h⟩ u.2 v.2).mpr fun i hi ↦
        hbit i (fun heq ↦ hi (Fin.ext heq))⟩
    · have h : v.1.val < r := by have := u.1.isLt; omega
      exact Or.inr ⟨h, hu, (eq_or_eq_update_not_iff ⟨v.1.val, h⟩ v.2 u.2).mpr fun i hi ↦
        hbit i (fun heq ↦ hi (Fin.ext heq))⟩

/-- Adjacency across a single level step `j.castSucc → j.succ` in `SimpleGraph.butterflyGraph r`. -/
theorem butterflyGraph_adj_level_succ {r : ℕ} (j : Fin r) (s t : Fin r → Bool) :
    (butterflyGraph r).Adj (j.castSucc, s) (j.succ, t) ↔
      t = s ∨ t = Function.update s j (!s j) := by
  rw [butterflyGraph_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨j.isLt, by simp [Fin.val_castSucc, Fin.val_succ], h⟩⟩
  rcases h with ⟨_, _, ht⟩ | ⟨_, h, _⟩
  · simpa using ht
  · simp only [Fin.val_castSucc, Fin.val_succ] at h; omega

/-- Coordinatewise form of adjacency across a single level step `j.castSucc → j.succ`. -/
theorem butterflyGraph_adj_level_succ_iff {r : ℕ} (j : Fin r) (s t : Fin r → Bool) :
    (butterflyGraph r).Adj (j.castSucc, s) (j.succ, t) ↔ ∀ i : Fin r, i ≠ j → t i = s i :=
  (butterflyGraph_adj_level_succ j s t).trans (eq_or_eq_update_not_iff j s t)
end Definition
/-! ### 2. Combinatorial Counts, Bipartiteness, Degrees, and Edge Count -/
section DegreesAndCounts

/-- The $r$-dimensional butterfly network has $(r + 1) \cdot 2^r$ vertices. -/
theorem card_butterflyVertex (r : ℕ) :
    Fintype.card (Fin (r + 1) × (Fin r → Bool)) = (r + 1) * 2 ^ r := by simp [Fintype.card_prod]

/-- Every butterfly network `SimpleGraph.butterflyGraph r` is bipartite via `v.1.1 % 2`. -/
theorem isBipartite_butterflyGraph (r : ℕ) : (butterflyGraph r).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ ⟨v.1.val % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv ↦ ?_⟩
  rcases butterflyGraph_adj_iff.mp huv with ⟨hv, _⟩ | ⟨hu, _⟩ <;> simp [Fin.ext_iff] <;> omega

private def butterflyUpPair {r : ℕ} (j : Fin (r + 1)) (hj : j.val < r) (s : Fin r → Bool) :
    Finset (Fin (r + 1) × (Fin r → Bool)) :=
  {(⟨j.val + 1, by omega⟩, s),
    (⟨j.val + 1, by omega⟩, Function.update s ⟨j.val, hj⟩ (!s ⟨j.val, hj⟩))}

private def butterflyDownPair {r : ℕ} (j : Fin (r + 1)) (hj0 : 0 < j.val) (s : Fin r → Bool) :
    Finset (Fin (r + 1) × (Fin r → Bool)) :=
  {(⟨j.val - 1, by omega⟩, s),
    (⟨j.val - 1, by omega⟩, Function.update s ⟨j.val - 1, by omega⟩ (!s ⟨j.val - 1, by omega⟩))}

private lemma card_butterflyUpPair {r : ℕ} (j : Fin (r + 1)) (hj : j.val < r) (s : Fin r → Bool) :
    (butterflyUpPair j hj s).card = 2 := Finset.card_pair fun heq ↦ by
  have hbit := congrFun (congrArg Prod.snd heq) ⟨j.val, hj⟩
  simp only [Function.update_self] at hbit; exact Bool.not_ne_self _ hbit.symm

private lemma card_butterflyDownPair {r : ℕ} (j : Fin (r + 1)) (hj0 : 0 < j.val) (s : Fin r →
    Bool) :
    (butterflyDownPair j hj0 s).card = 2 := Finset.card_pair fun heq ↦ by
  have hbit := congrFun (congrArg Prod.snd heq) ⟨j.val - 1, by omega⟩
  simp only [Function.update_self] at hbit; exact Bool.not_ne_self _ hbit.symm

private lemma neighborFinset_butterflyGraph_eq {r : ℕ} (j : Fin (r + 1)) (s : Fin r → Bool) :
    (butterflyGraph r).neighborFinset (j, s) =
      (if hj : j.val < r then butterflyUpPair j hj s else ∅) ∪
      (if hj0 : 0 < j.val then butterflyDownPair j hj0 s else ∅) := by
  ext v; rw [mem_neighborFinset, butterflyGraph_adj_iff, Finset.mem_union]; constructor
  · rintro (⟨hv, hbit⟩ | ⟨hj, hbit⟩)
    · left; dsimp at hv hbit; have hjr : j.val < r := by have := v.1.isLt; omega
      simp only [hjr, ↓reduceDIte, butterflyUpPair, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Fin.ext_iff]
      exact ((eq_or_eq_update_not_iff ⟨j.val, hjr⟩ s v.2).mpr
        (fun i hi ↦ hbit i fun heq ↦ hi (Fin.ext heq))).elim
        (fun h ↦ Or.inl ⟨hv, h⟩) (fun h ↦ Or.inr ⟨hv, h⟩)
    · right; dsimp at hj hbit; have hj0 : 0 < j.val := by omega
      simp only [hj0, ↓reduceDIte, butterflyDownPair, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Fin.ext_iff]
      exact ((eq_or_eq_update_not_iff ⟨j.val - 1, by omega⟩ s v.2).mpr
        (fun i hi ↦ (hbit i fun heq ↦ hi (Fin.ext (by dsimp at heq ⊢; omega))).symm)).elim
        (fun h ↦ Or.inl ⟨by omega, h⟩) (fun h ↦ Or.inr ⟨by omega, h⟩)
  · rintro (hv | hv)
    · by_cases hjr : j.val < r
      · simp only [hjr, ↓reduceDIte, butterflyUpPair, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hv
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, fun i _ ↦ by simp [h2]⟩
        · exact Or.inl ⟨h1, fun i hi ↦ by
            dsimp at hi
            have hne : i ≠ ⟨j.val, hjr⟩ := fun (heq : i = ⟨j.val, hjr⟩) ↦ hi (congrArg Fin.val heq)
            simp [h2, Function.update_of_ne hne]⟩
      · simp [hjr] at hv
    · by_cases hj0 : 0 < j.val
      · simp only [hj0, ↓reduceDIte, butterflyDownPair, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff] at hv
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by dsimp at h1 ⊢; omega, fun i _ ↦ by simp [h2]⟩
        · exact Or.inr ⟨by dsimp at h1 ⊢; omega, fun i hi ↦ by
            have hne : i ≠ ⟨j.val - 1, by omega⟩ := fun heq ↦
              hi (by have := congrArg Fin.val heq; dsimp at this h1 ⊢; omega)
            simp [h2, Function.update_of_ne hne]⟩
      · simp [hj0] at hv

/-- For `1 ≤ r`, every vertex at level `0` has degree `2` in `SimpleGraph.butterflyGraph r`. -/
theorem degree_butterflyGraph_zero {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (butterflyGraph r).degree (0, s) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_butterflyGraph_eq]
  have h0r : (0 : Fin (r + 1)).val < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  have hnot : ¬ (0 : Fin (r + 1)).val > 0 := by simp
  simp only [h0r, ↓reduceDIte, hnot, Finset.union_empty]; exact card_butterflyUpPair 0 h0r s

/-- For `1 ≤ r`, every vertex at level `r` has degree `2` in `SimpleGraph.butterflyGraph r`. -/
theorem degree_butterflyGraph_last {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (butterflyGraph r).degree (Fin.last r, s) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_butterflyGraph_eq]
  have hnot : ¬ (Fin.last r).val < r := by simp
  have hpos : 0 < (Fin.last r).val := Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  simp only [hnot, ↓reduceDIte, hpos, Finset.empty_union]
  exact card_butterflyDownPair (Fin.last r) hpos s

/-- Every internal vertex (`1 ≤ j.1 < r`) has degree `4` in `SimpleGraph.butterflyGraph r`. -/
theorem degree_butterflyGraph_internal {r : ℕ} {j : Fin (r + 1)} (hj0 : 1 ≤ j.val)
    (hjr : j.val < r) (s : Fin r → Bool) : (butterflyGraph r).degree (j, s) = 4 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_butterflyGraph_eq]
  simp only [hjr, ↓reduceDIte, show 0 < j.val from hj0]
  rw [Finset.card_union_of_disjoint, card_butterflyUpPair, card_butterflyDownPair]
  rw [Finset.disjoint_left]; intro v hup hdown
  simp only [butterflyUpPair, Finset.mem_insert, Finset.mem_singleton] at hup
  simp only [butterflyDownPair, Finset.mem_insert, Finset.mem_singleton] at hdown
  rcases hup with rfl | rfl <;> rcases hdown with h | h <;>
    have h1 := congrArg (fun x ↦ x.1.val) h <;> dsimp at h1 <;> omega

/-- For `2 ≤ r`, a vertex has degree `2` iff it lies on level `0` or level `r`. -/
theorem degree_butterflyGraph_eq_two_iff {r : ℕ} (hr : 2 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    (butterflyGraph r).degree v = 2 ↔ v.1.val = 0 ∨ v.1.val = r := by
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr; rcases v with ⟨j, s⟩
  by_cases hj0 : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj0; simp [degree_butterflyGraph_zero hr1 s]
  · by_cases hjr : j.val = r
    · obtain rfl : j = Fin.last r := Fin.ext hjr; simp [degree_butterflyGraph_last hr1 s]
    · simp [degree_butterflyGraph_internal (Nat.pos_of_ne_zero hj0)
        (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjr) s, hj0, hjr]

/-- The $r$-dimensional butterfly network has $r \cdot 2^{r + 1}$ edges. -/
theorem card_edgeFinset_butterflyGraph (r : ℕ) :
    (butterflyGraph r).edgeFinset.card = r * 2 ^ (r + 1) := by
  cases r with
  | zero =>
    have hempty : (butterflyGraph 0).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; refine Sym2.ind fun u v huv ↦ ?_
      rw [mem_edgeFinset, mem_edgeSet] at huv
      exact huv.ne (Prod.ext ((Fin.eq_zero u.1).trans (Fin.eq_zero v.1).symm)
        (funext fun i ↦ Fin.elim0 i))
    simp [hempty]
  | succ m =>
    have hsum := (butterflyGraph (m + 1)).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hsum
    have h0 : ∑ s : Fin (m + 1) → Bool, (butterflyGraph (m + 1)).degree (0, s) =
        2 ^ (m + 1) * 2 := by simp [degree_butterflyGraph_zero (Nat.succ_pos m)]
    have hlast : ∑ s : Fin (m + 1) → Bool,
        (butterflyGraph (m + 1)).degree ((Fin.last m).succ, s) = 2 ^ (m + 1) * 2 := by
      change ∑ s : Fin (m + 1) → Bool,
          (butterflyGraph (m + 1)).degree (Fin.last (m + 1), s) = 2 ^ (m + 1) * 2
      simp [degree_butterflyGraph_last (Nat.succ_pos m)]
    have hmid : ∑ k : Fin m, ∑ s : Fin (m + 1) → Bool,
        (butterflyGraph (m + 1)).degree (k.castSucc.succ, s) = m * (2 ^ (m + 1) * 4) := by
      have hterm : ∀ k : Fin m, ∑ s : Fin (m + 1) → Bool,
          (butterflyGraph (m + 1)).degree (k.castSucc.succ, s) = 2 ^ (m + 1) * 4 := fun k ↦ by
        simp [degree_butterflyGraph_internal (by simp : 1 ≤ k.castSucc.succ.val)
          (by simp [k.isLt] : k.castSucc.succ.val < m + 1)]
      simp [hterm]
    rw [h0, hlast, hmid] at hsum
    have hring : 2 ^ (m + 1) * 2 + (m * (2 ^ (m + 1) * 4) + 2 ^ (m + 1) * 2) =
        2 * ((m + 1) * 2 ^ (m + 1 + 1)) := by ring
    rw [hring] at hsum; exact Nat.eq_of_mul_eq_mul_left two_pos hsum.symm
end DegreesAndCounts
/-! ### 3. Canonical Automorphisms and Isometric Sub-Butterflies -/
section AutomorphismsAndEmbeddings

private lemma butterflyLevelZeroSwap_step {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (huv : (butterflyGraph r).Adj u v) :
    (butterflyGraph r).Adj
      (if u.1.val = 0 then u else (u.1, Function.update u.2 ⟨0, hr⟩ (!u.2 ⟨0, hr⟩)))
      (if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))) := by
  have hdir : ∀ {a b : Fin (r + 1) × (Fin r → Bool)},
      b.1.val = a.1.val + 1 → (∀ i : Fin r, i.val ≠ a.1.val → b.2 i = a.2 i) →
      (butterflyGraph r).Adj
        (if a.1.val = 0 then a else (a.1, Function.update a.2 ⟨0, hr⟩ (!a.2 ⟨0, hr⟩)))
        (if b.1.val = 0 then b else (b.1, Function.update b.2 ⟨0, hr⟩ (!b.2 ⟨0, hr⟩))) := by
    intro a b hlev hbit; rw [butterflyGraph_adj_iff]; left; have hb0 : b.1.val ≠ 0 := by omega
    by_cases ha0 : a.1.val = 0
    · rw [ha0] at hlev; simp only [ha0, ↓reduceIte, hb0]
      exact ⟨hlev, fun i hi ↦ by
        rw [Function.update_of_ne (fun heq ↦ hi (congrArg Fin.val heq))]
        exact hbit i (by simpa [ha0] using hi)⟩
    · simp only [ha0, ↓reduceIte, hb0]; refine ⟨hlev, fun i hi ↦ ?_⟩
      by_cases hi0 : i = ⟨0, hr⟩
      · subst hi0; simp only [Function.update_self]
        exact congrArg (·.not) (hbit ⟨0, hr⟩ fun h0 ↦ ha0 h0.symm)
      · simp only [Function.update_of_ne hi0]; exact hbit i hi
  rcases butterflyGraph_adj_iff.mp huv with ⟨hlev, hbit⟩ | ⟨hlev, hbit⟩
  · exact hdir hlev hbit
  · exact (hdir hlev hbit).symm

private lemma butterflyLevelZeroSwap_idem {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    (if (if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))).1.val = 0
      then (if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩)))
      else ((if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))).1,
        Function.update
          (if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))).2 ⟨0, hr⟩
          (!(if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))).2
            ⟨0, hr⟩))) = v := by
  by_cases hv : v.1.val = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]; ext1; · rfl
    · funext i; by_cases hi : i = ⟨0, hr⟩ <;> simp [hi]

/-- Involutive graph automorphism of `SimpleGraph.butterflyGraph r` (`1 ≤ r`) that fixes
level `0` and flips bit `0` at every vertex on levels `1, ..., r`. -/
def butterflyLevelZeroSwap (r : ℕ) (hr : 1 ≤ r) : butterflyGraph r ≃g butterflyGraph r where
  toFun v := if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))
  invFun v := if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩))
  left_inv v := by exact butterflyLevelZeroSwap_idem hr v
  right_inv v := by exact butterflyLevelZeroSwap_idem hr v
  map_rel_iff' := by
    intro u v; refine ⟨fun h ↦ ?_, butterflyLevelZeroSwap_step hr⟩
    have hstep := butterflyLevelZeroSwap_step hr h
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk] at hstep
    rwa [butterflyLevelZeroSwap_idem hr u, butterflyLevelZeroSwap_idem hr v] at hstep

/-- Definitional evaluation of `SimpleGraph.butterflyLevelZeroSwap`. -/
theorem butterflyLevelZeroSwap_def (r : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyLevelZeroSwap r hr v =
      if v.1.val = 0 then v else (v.1, Function.update v.2 ⟨0, hr⟩ (!v.2 ⟨0, hr⟩)) := rfl

@[simp] theorem butterflyLevelZeroSwap_zero {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    butterflyLevelZeroSwap r hr (0, s) = (0, s) := by simp [butterflyLevelZeroSwap_def]

/-- On any vertex with level `j.1 ≠ 0`, `SimpleGraph.butterflyLevelZeroSwap` flips bit `0`. -/
theorem butterflyLevelZeroSwap_of_ne_zero {r : ℕ} (hr : 1 ≤ r) {j : Fin (r + 1)} (hj : j.val ≠ 0)
    (s : Fin r → Bool) :
    butterflyLevelZeroSwap r hr (j, s) = (j, Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩)) := by
  simp [butterflyLevelZeroSwap_def, hj]

@[simp] theorem butterflyLevelZeroSwap_symm (r : ℕ) (hr : 1 ≤ r) :
    (butterflyLevelZeroSwap r hr).symm = butterflyLevelZeroSwap r hr := rfl

@[simp] theorem butterflyLevelZeroSwap_apply_apply (r : ℕ) (hr : 1 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyLevelZeroSwap r hr (butterflyLevelZeroSwap r hr v) = v :=
  (butterflyLevelZeroSwap r hr).left_inv v

/-- `SimpleGraph.butterflyLevelZeroSwap` swaps the two level-`1` neighbors of `(0, s)`. -/
theorem butterflyLevelZeroSwap_level_one {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    butterflyLevelZeroSwap r hr ((⟨1, Nat.succ_lt_succ hr⟩ : Fin (r + 1)), s) =
      (⟨1, Nat.succ_lt_succ hr⟩, Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩)) :=
  butterflyLevelZeroSwap_of_ne_zero hr one_ne_zero s

private lemma butterflyRevIso_step {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    (huv : (butterflyGraph r).Adj u v) :
    (butterflyGraph r).Adj
      (Fin.rev u.1, fun i ↦ u.2 (Fin.rev i)) (Fin.rev v.1, fun i ↦ v.2 (Fin.rev i)) := by
  have hdir : ∀ {a b : Fin (r + 1) × (Fin r → Bool)},
      b.1.val = a.1.val + 1 → (∀ i : Fin r, i.val ≠ a.1.val → b.2 i = a.2 i) →
      (butterflyGraph r).Adj
        (Fin.rev a.1, fun i ↦ a.2 (Fin.rev i)) (Fin.rev b.1, fun i ↦ b.2 (Fin.rev i)) := by
    intro a b hlev hbit; rw [butterflyGraph_adj_iff]; right
    have ha_lt : a.1.val < r := by have := b.1.isLt; omega
    refine ⟨by simp only [Fin.val_rev]; omega, fun i hi ↦ ?_⟩
    simp only [Fin.val_rev] at hi ⊢
    exact (hbit (Fin.rev i) (by simp only [Fin.val_rev]; omega)).symm
  rcases butterflyGraph_adj_iff.mp huv with ⟨hlev, hbit⟩ | ⟨hlev, hbit⟩
  · exact hdir hlev hbit
  · exact (hdir hlev hbit).symm

/-- Vertical-and-bit reversal involution `(j, s) ↦ (Fin.rev j, fun i ↦ s (Fin.rev i))` on
`SimpleGraph.butterflyGraph r`. -/
def butterflyRevIso (r : ℕ) : butterflyGraph r ≃g butterflyGraph r where
  toFun v := (Fin.rev v.1, fun i ↦ v.2 (Fin.rev i))
  invFun v := (Fin.rev v.1, fun i ↦ v.2 (Fin.rev i))
  left_inv v := by ext1 <;> simp [Fin.rev_rev]
  right_inv v := by ext1 <;> simp [Fin.rev_rev]
  map_rel_iff' := by
    intro u v; refine ⟨fun h ↦ ?_, fun h ↦ by exact butterflyRevIso_step h⟩
    have hstep := butterflyRevIso_step h; simpa [Fin.rev_rev] using hstep

@[simp] theorem butterflyRevIso_apply (r : ℕ) (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyRevIso r v = (Fin.rev v.1, fun i ↦ v.2 (Fin.rev i)) := rfl

@[simp] theorem butterflyRevIso_symm (r : ℕ) : (butterflyRevIso r).symm = butterflyRevIso r := rfl

/-- `SimpleGraph.butterflyRevIso` is involutive. -/
theorem butterflyRevIso_apply_apply (r : ℕ) (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyRevIso r (butterflyRevIso r v) = v := (butterflyRevIso r).left_inv v

/-- `SimpleGraph.butterflyRevIso` sends level `0` to `Fin.last r`. -/
theorem butterflyRevIso_zero (r : ℕ) (s : Fin r → Bool) :
    butterflyRevIso r (0, s) = (Fin.last r, fun i ↦ s (Fin.rev i)) := by simp

/-- `SimpleGraph.butterflyRevIso` sends `Fin.last r` to level `0`. -/
theorem butterflyRevIso_last (r : ℕ) (s : Fin r → Bool) :
    butterflyRevIso r (Fin.last r, s) = (0, fun i ↦ s (Fin.rev i)) := by simp

/-- Involutive automorphism of `SimpleGraph.butterflyGraph r` (`1 ≤ r`) fixing level `r` and
flipping bit `r - 1` on levels `< r`, obtained by conjugating `butterflyLevelZeroSwap`. -/
def butterflyLevelLastSwap (r : ℕ) (hr : 1 ≤ r) : butterflyGraph r ≃g butterflyGraph r :=
  (butterflyRevIso r).trans ((butterflyLevelZeroSwap r hr).trans (butterflyRevIso r))

@[simp] theorem butterflyLevelLastSwap_last {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    butterflyLevelLastSwap r hr (Fin.last r, s) = (Fin.last r, s) := by
  simp [butterflyLevelLastSwap]

/-- On any vertex at level `j.1 < r`, `SimpleGraph.butterflyLevelLastSwap` flips bit `r - 1`. -/
theorem butterflyLevelLastSwap_of_lt {r : ℕ} (hr : 1 ≤ r) {j : Fin (r + 1)} (hj : j.val < r)
    (s : Fin r → Bool) :
    butterflyLevelLastSwap r hr (j, s) =
      (j, Function.update s ⟨r - 1, Nat.sub_lt hr one_pos⟩
        (!s ⟨r - 1, Nat.sub_lt hr one_pos⟩)) := by
  have hrev_ne : (Fin.rev j).val ≠ 0 := by rw [Fin.val_rev]; omega
  simp only [butterflyLevelLastSwap, RelIso.trans_apply, butterflyRevIso_apply]
  rw [butterflyLevelZeroSwap_of_ne_zero hr hrev_ne]; ext1; · exact Fin.rev_rev j
  · funext i
    have hrev_zero : Fin.rev (⟨0, hr⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
      ext; simp [Fin.val_rev]
    by_cases hi : i = ⟨r - 1, Nat.sub_lt hr one_pos⟩
    · subst hi; simp [← hrev_zero]
    · have hrev_ne0 : Fin.rev i ≠ ⟨0, hr⟩ := fun h0 ↦ hi (by
        ext; have hval : r - (i.val + 1) = 0 := by simpa [Fin.val_rev] using congrArg Fin.val h0
        dsimp; omega)
      simp [Function.update_of_ne hrev_ne0, Fin.rev_rev, hi]

@[simp] theorem butterflyLevelLastSwap_symm (r : ℕ) (hr : 1 ≤ r) :
    (butterflyLevelLastSwap r hr).symm = butterflyLevelLastSwap r hr := by
  refine RelIso.ext fun v ↦ ?_; simp [butterflyLevelLastSwap]

@[simp] theorem butterflyLevelLastSwap_apply_apply (r : ℕ) (hr : 1 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyLevelLastSwap r hr (butterflyLevelLastSwap r hr v) = v := by
  simp [butterflyLevelLastSwap]

/-- Embedding of `SimpleGraph.butterflyGraph (r - 1)` onto levels `1..r` of
`SimpleGraph.butterflyGraph r` with bit `0` fixed to `b : Bool`. -/
def butterflySubEmbed (r : ℕ) (hr : 1 ≤ r) (b : Bool) :
    butterflyGraph (r - 1) ↪g butterflyGraph r where
  toFun v :=
    (⟨v.1.val + 1, by omega⟩, fun i ↦ if hi : i.val = 0 then b else v.2 ⟨i.val - 1, by omega⟩)
  inj' u v huv := by
    ext1
    · ext; have h1 := congrArg (fun x ↦ x.1.val) huv; dsimp at h1; omega
    · funext i; simpa using congrFun (congrArg Prod.snd huv) ⟨i.val + 1, by omega⟩
  map_rel_iff' := by
    intro u v
    change (butterflyGraph r).Adj
      (⟨u.1.val + 1, by omega⟩, fun i ↦ if hi : i.val = 0 then b else u.2 ⟨i.val - 1, by omega⟩)
      (⟨v.1.val + 1, by omega⟩, fun i ↦ if hi : i.val = 0 then b else v.2 ⟨i.val - 1, by omega⟩) ↔
      (butterflyGraph (r - 1)).Adj u v
    have hfw : ∀ {a b' : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)},
        b'.1.val + 1 = a.1.val + 1 + 1 →
        (∀ i : Fin r, i.val ≠ a.1.val + 1 →
          (if hi : i.val = 0 then b else b'.2 ⟨i.val - 1, by omega⟩) =
          (if hi : i.val = 0 then b else a.2 ⟨i.val - 1, by omega⟩)) →
        b'.1.val = a.1.val + 1 ∧ ∀ i : Fin (r - 1), i.val ≠ a.1.val → b'.2 i = a.2 i :=
      fun hlev hbit ↦ ⟨by omega, fun i hi ↦ by
        simpa using hbit ⟨i.val + 1, by omega⟩ (by dsimp; omega)⟩
    have hbw : ∀ {a b' : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)},
        b'.1.val = a.1.val + 1 → (∀ i : Fin (r - 1), i.val ≠ a.1.val → b'.2 i = a.2 i) →
        b'.1.val + 1 = a.1.val + 1 + 1 ∧ ∀ i : Fin r, i.val ≠ a.1.val + 1 →
          (if hi : i.val = 0 then b else b'.2 ⟨i.val - 1, by omega⟩) =
          (if hi : i.val = 0 then b else a.2 ⟨i.val - 1, by omega⟩) :=
      fun hlev hbit ↦ ⟨by omega, fun i hi ↦ by
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · dsimp at hi; simpa [hi0] using hbit ⟨i.val - 1, by omega⟩ (by dsimp; omega)⟩
    simp only [butterflyGraph_adj_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hfw h1 h2)) (fun ⟨h1, h2⟩ ↦ Or.inr (hfw h1 h2)),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (hbw h1 h2)) (fun ⟨h1, h2⟩ ↦ Or.inr (hbw h1 h2))⟩

/-- Evaluation of `SimpleGraph.butterflySubEmbed`. -/
theorem butterflySubEmbed_apply (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (v : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    butterflySubEmbed r hr b v =
      (⟨v.1.val + 1, by omega⟩, fun i ↦ if hi : i.val = 0 then b else v.2 ⟨i.val - 1, by omega⟩) :=
  rfl

@[simp] theorem butterflySubEmbed_bit_zero (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (v : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    (butterflySubEmbed r hr b v).2 ⟨0, hr⟩ = b := by simp [butterflySubEmbed_apply]

/-- Every vertex in the image of `SimpleGraph.butterflySubEmbed r hr b` lies at level `≥ 1`. -/
theorem one_le_level_butterflySubEmbed (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (v : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    1 ≤ (butterflySubEmbed r hr b v).1.val := by simp [butterflySubEmbed_apply]

/-- Contraction projection from `SimpleGraph.butterflyGraph r` onto
`SimpleGraph.butterflyGraph (r - 1)`: maps level `0` to `0`, level `j ≥ 1` to `j - 1`, and
drops bit `0`. -/
def butterflyProj (r : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) × (Fin r → Bool)) :
    Fin ((r - 1) + 1) × (Fin (r - 1) → Bool) :=
  (⟨v.1.val - 1, by omega⟩, fun i ↦ v.2 ⟨i.val + 1, by omega⟩)

/-- Evaluation of `SimpleGraph.butterflyProj`. -/
theorem butterflyProj_apply (r : ℕ) (hr : 1 ≤ r) (v : Fin (r + 1) × (Fin r → Bool)) :
    butterflyProj r hr v = (⟨v.1.val - 1, by omega⟩, fun i ↦ v.2 ⟨i.val + 1, by omega⟩) := rfl

/-- `SimpleGraph.butterflyProj` is $1$-Lipschitz on edges. -/
theorem butterflyProj_adj_or_eq (r : ℕ) (hr : 1 ≤ r) {u v : Fin (r + 1) × (Fin r → Bool)}
    (huv : (butterflyGraph r).Adj u v) :
    butterflyProj r hr u = butterflyProj r hr v ∨
      (butterflyGraph (r - 1)).Adj (butterflyProj r hr u) (butterflyProj r hr v) := by
  have hdir : ∀ {a b : Fin (r + 1) × (Fin r → Bool)},
      b.1.val = a.1.val + 1 → (∀ i : Fin r, i.val ≠ a.1.val → b.2 i = a.2 i) →
      butterflyProj r hr a = butterflyProj r hr b ∨
        (butterflyGraph (r - 1)).Adj (butterflyProj r hr a) (butterflyProj r hr b) := by
    intro a b hlev hbit; by_cases ha0 : a.1.val = 0
    · left; ext1; · ext; simp [butterflyProj_apply, ha0, hlev]
      · funext i; exact (hbit ⟨i.val + 1, by omega⟩ (by dsimp; omega)).symm
    · right; rw [butterflyGraph_adj_iff]
      exact Or.inl ⟨by dsimp [butterflyProj_apply]; omega, fun i hi ↦
        hbit ⟨i.val + 1, by omega⟩ (by dsimp [butterflyProj_apply] at hi ⊢; omega)⟩
  rcases butterflyGraph_adj_iff.mp huv with ⟨hlev, hbit⟩ | ⟨hlev, hbit⟩
  · exact hdir hlev hbit
  · exact (hdir hlev hbit).imp Eq.symm SimpleGraph.Adj.symm

@[simp] theorem butterflyProj_butterflySubEmbed (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (v : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    butterflyProj r hr (butterflySubEmbed r hr b v) = v := by
  ext1; · ext; simp [butterflyProj_apply, butterflySubEmbed_apply]
  · funext i; simp [butterflyProj_apply, butterflySubEmbed_apply]

private def walkProjButterfly {r : ℕ} (hr : 1 ≤ r) :
    ∀ {u v : Fin (r + 1) × (Fin r → Bool)}, (butterflyGraph r).Walk u v →
      (butterflyGraph (r - 1)).Walk (butterflyProj r hr u) (butterflyProj r hr v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) h q =>
    if heq : butterflyProj r hr u = butterflyProj r hr w then
      (walkProjButterfly hr q).copy heq.symm rfl
    else .cons ((butterflyProj_adj_or_eq r hr h).resolve_left heq) (walkProjButterfly hr q)

private lemma length_walkProjButterfly_le {r : ℕ} (hr : 1 ≤ r) :
    ∀ {u v : Fin (r + 1) × (Fin r → Bool)} (p : (butterflyGraph r).Walk u v),
      (walkProjButterfly hr p).length ≤ p.length
  | _, _, .nil => le_rfl
  | _, _, .cons _ q => by
    dsimp [walkProjButterfly]; split_ifs
    · simp only [Walk.length_copy]; exact (length_walkProjButterfly_le hr q).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (length_walkProjButterfly_le hr q)

/-- `SimpleGraph.butterflyProj r hr` is $1$-Lipschitz for extended graph distance. -/
theorem edist_butterflyProj_le (r : ℕ) (hr : 1 ≤ r) (u v : Fin (r + 1) × (Fin r → Bool)) :
    (butterflyGraph (r - 1)).edist (butterflyProj r hr u) (butterflyProj r hr v) ≤
      (butterflyGraph r).edist u v :=
  le_iInf fun p ↦ (edist_le (walkProjButterfly hr p)).trans
    (Nat.cast_le.mpr (length_walkProjButterfly_le hr p))

/-- `SimpleGraph.butterflyProj r hr` is $1$-Lipschitz for graph distance on reachable pairs. -/
theorem dist_butterflyProj_le (r : ℕ) (hr : 1 ≤ r) {u v : Fin (r + 1) × (Fin r → Bool)}
    (huv : (butterflyGraph r).Reachable u v) :
    (butterflyGraph (r - 1)).dist (butterflyProj r hr u) (butterflyProj r hr v) ≤
      (butterflyGraph r).dist u v :=
  ENat.toNat_le_toNat (edist_butterflyProj_le r hr u v) (edist_ne_top_iff_reachable.mpr huv)

/-- `SimpleGraph.butterflySubEmbed r hr b` is isometric in extended distance. -/
theorem edist_butterflySubEmbed (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (x y : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    (butterflyGraph r).edist (butterflySubEmbed r hr b x) (butterflySubEmbed r hr b y) =
      (butterflyGraph (r - 1)).edist x y := by
  refine le_antisymm ((butterflySubEmbed r hr b).toHom.edist_le x y) ?_
  simpa using edist_butterflyProj_le r hr (butterflySubEmbed r hr b x) (butterflySubEmbed r hr b y)

/-- `SimpleGraph.butterflySubEmbed r hr b` is isometric in shortest-path distance. -/
theorem dist_butterflySubEmbed (r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (x y : Fin ((r - 1) + 1) × (Fin (r - 1) → Bool)) :
    (butterflyGraph r).dist (butterflySubEmbed r hr b x) (butterflySubEmbed r hr b y) =
      (butterflyGraph (r - 1)).dist x y :=
  congrArg ENat.toNat (edist_butterflySubEmbed r hr b x y)
end AutomorphismsAndEmbeddings
/-! ### 4. Metric Bounds, Bit Barriers, Unique Cross-Level Geodesics, and Diameter -/
section MetricAndGeodesics
/-- Any walk length is at least the absolute level difference between its endpoints. -/
theorem natAbs_level_sub_le_length_walk {r : ℕ} {u v : Fin (r + 1) × (Fin r → Bool)}
    (p : (butterflyGraph r).Walk u v) : Int.natAbs ((u.1.val : ℤ) - v.1.val) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hstep : Int.natAbs ((x.1.val : ℤ) - y.1.val) = 1 := by
      rcases butterflyGraph_adj_iff.mp hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [Walk.length_cons]; omega

/-- Extended distance is at least the absolute level difference. -/
theorem natAbs_level_sub_le_edist {r : ℕ} (u v : Fin (r + 1) × (Fin r → Bool)) :
    (Int.natAbs ((u.1.val : ℤ) - v.1.val) : ℕ∞) ≤ (butterflyGraph r).edist u v :=
  le_iInf fun p ↦ Nat.cast_le.mpr (natAbs_level_sub_le_length_walk p)

/-- **Bit-$0$ barrier**: any walk (`1 ≤ r`) that never visits level `0` preserves bit `0`. -/
theorem walk_eq_bit_zero_of_forall_level_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (p : (butterflyGraph r).Walk u v)
    (hzero : ∀ w ∈ p.support, w.1.val ≠ 0) : u.2 ⟨0, hr⟩ = v.2 ⟨0, hr⟩ := by
  induction p with
  | nil => rfl
  | @cons x y z hxy q ih =>
    have hx0 : x.1.val ≠ 0 := hzero x (by simp); have hy0 : y.1.val ≠ 0 := hzero y (by simp)
    have hbit : x.2 ⟨0, hr⟩ = y.2 ⟨0, hr⟩ := by
      rcases butterflyGraph_adj_iff.mp hxy with ⟨_, h⟩ | ⟨_, h⟩
      · exact (h ⟨0, hr⟩ fun h0 ↦ hx0 h0.symm).symm
      · exact h ⟨0, hr⟩ fun h0 ↦ hy0 h0.symm
    exact hbit.trans (ih fun w hw ↦ hzero w (by simp [hw]))

/-- If `u` and `v` differ in bit `0`, every walk between them visits level `0`. -/
theorem exists_level_zero_of_bit_zero_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (hbit : u.2 ⟨0, hr⟩ ≠ v.2 ⟨0, hr⟩)
    (p : (butterflyGraph r).Walk u v) : ∃ w ∈ p.support, w.1.val = 0 := by
  by_contra hnone; push Not at hnone
  exact hbit (walk_eq_bit_zero_of_forall_level_ne_zero hr p hnone)

/-- Any walk between vertices differing in bit `0` has length at least `u.1.1 + v.1.1`. -/
theorem add_level_le_length_walk_of_bit_zero_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (hbit : u.2 ⟨0, hr⟩ ≠ v.2 ⟨0, hr⟩)
    (p : (butterflyGraph r).Walk u v) : u.1.val + v.1.val ≤ p.length := by
  obtain ⟨w, hw, hw0⟩ := exists_level_zero_of_bit_zero_ne hr hbit p
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
  have h1 := natAbs_level_sub_le_length_walk q₁; have h2 := natAbs_level_sub_le_length_walk q₂
  rw [Walk.length_append]; omega

/-- Extended-distance bit-$0$ barrier lower bound. -/
theorem add_level_le_edist_of_bit_zero_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (hbit : u.2 ⟨0, hr⟩ ≠ v.2 ⟨0, hr⟩) :
    ((u.1.val + v.1.val : ℕ) : ℕ∞) ≤ (butterflyGraph r).edist u v :=
  le_iInf fun p ↦ Nat.cast_le.mpr (add_level_le_length_walk_of_bit_zero_ne hr hbit p)

/-- **Bit-$(r-1)$ barrier**: walks (`1 ≤ r`) avoiding level `r` preserve bit `r - 1`. -/
theorem walk_eq_bit_last_of_forall_level_ne_last {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (p : (butterflyGraph r).Walk u v)
    (hlast : ∀ w ∈ p.support, w.1.val ≠ r) :
    u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ = v.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
  have hrev_idx : Fin.rev (⟨0, hr⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
    ext; simp [Fin.val_rev]
  have hp' := walk_eq_bit_zero_of_forall_level_ne_zero hr (p.map (butterflyRevIso r).toHom)
    fun w hw ↦ by
      rw [Walk.support_map, List.mem_map] at hw; obtain ⟨w₀, hw₀, rfl⟩ := hw
      have hw₀_ne := hlast w₀ hw₀; have hw₀_le : w₀.1.val ≤ r := Nat.le_of_lt_succ w₀.1.isLt
      change (butterflyRevIso r w₀).1.val ≠ 0; simp only [butterflyRevIso_apply, Fin.val_rev]; omega
  simpa [butterflyRevIso_apply, hrev_idx] using hp'

/-- If `u` and `v` differ in bit `r - 1`, every walk between them visits level `r`. -/
theorem exists_level_last_of_bit_last_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)}
    (hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ v.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    (p : (butterflyGraph r).Walk u v) : ∃ w ∈ p.support, w.1.val = r := by
  by_contra hnone; push Not at hnone
  exact hbit (walk_eq_bit_last_of_forall_level_ne_last hr p hnone)

/-- Any walk between vertices differing in bit `r - 1` has length `≥ (r - u.1.1) + (r - v.1.1)`. -/
theorem sub_level_add_le_length_walk_of_bit_last_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)}
    (hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ v.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    (p : (butterflyGraph r).Walk u v) : (r - u.1.val) + (r - v.1.val) ≤ p.length := by
  obtain ⟨w, hw, hwr⟩ := exists_level_last_of_bit_last_ne hr hbit p
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
  have h1 := natAbs_level_sub_le_length_walk q₁; have h2 := natAbs_level_sub_le_length_walk q₂
  have hu_le : u.1.val ≤ r := Nat.le_of_lt_succ u.1.isLt
  have hv_le : v.1.val ≤ r := Nat.le_of_lt_succ v.1.isLt
  rw [Walk.length_append]; omega

/-- Extended-distance bit-$(r-1)$ barrier lower bound. -/
theorem sub_level_add_le_edist_of_bit_last_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)}
    (hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ v.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    (((r - u.1.val) + (r - v.1.val) : ℕ) : ℕ∞) ≤ (butterflyGraph r).edist u v :=
  le_iInf fun p ↦ Nat.cast_le.mpr (sub_level_add_le_length_walk_of_bit_last_ne hr hbit p)

/-- Canonical shortest path from `(0, s)` at level `0` to `(Fin.last r, t)` at level `r`. -/
def butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) :
    (butterflyGraph r).Walk (0, s) (Fin.last r, t) :=
  (walkOfStepSeq (fun k : Fin (r + 1) ↦ (k, fun i ↦ if i.val < k.val then t i else s i))
    (fun k ↦ by
      rw [butterflyGraph_adj_level_succ_iff]; intro i hi
      have hne : i.val ≠ k.val := fun heq ↦ hi (Fin.ext heq)
      simp only [Fin.val_castSucc, Fin.val_succ, show i.val < k.val + 1 ↔
          i.val < k.val by omega])).copy
    (by ext1 <;> simp) (Prod.ext rfl (funext fun i ↦ by simp [i.isLt]))

@[simp] theorem length_butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) :
    (butterflyCrossWalk s t).length = r := by
  rw [butterflyCrossWalk, Walk.length_copy, length_walkOfStepSeq]

/-- At index `k ≤ r`, `(butterflyCrossWalk s t).getVert k` replaces the first `k` bits. -/
theorem getVert_butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) {k : ℕ} (hk : k ≤ r) :
    (butterflyCrossWalk s t).getVert k =
      (⟨k, Nat.lt_succ_of_le hk⟩, fun i ↦ if i.val < k then t i else s i) := by
  rw [butterflyCrossWalk, Walk.getVert_copy, getVert_walkOfStepSeq _ _ k hk]

/-- The distance between `(0, s)` and `(Fin.last r, t)` in `SimpleGraph.butterflyGraph r` is `r`. -/
theorem dist_butterflyGraph_zero_last {r : ℕ} (s t : Fin r → Bool) :
    (butterflyGraph r).dist (0, s) (Fin.last r, t) = r := by
  refine le_antisymm
    ((dist_le (butterflyCrossWalk s t)).trans_eq (length_butterflyCrossWalk s t)) ?_
  obtain ⟨q, hq⟩ := Reachable.exists_walk_length_eq_dist
    (⟨butterflyCrossWalk s t⟩ : (butterflyGraph r).Reachable (0, s) (Fin.last r, t))
  have hlow := natAbs_level_sub_le_length_walk q
  simp only [Fin.val_zero, CharP.cast_eq_zero, Fin.val_last, zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast] at hlow; omega

/-- `SimpleGraph.butterflyCrossWalk s t` is a geodesic in `SimpleGraph.butterflyGraph r`. -/
theorem isGeodesic_butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) :
    (butterflyCrossWalk s t).IsGeodesic := by
  rw [Walk.isGeodesic_iff, length_butterflyCrossWalk, dist_butterflyGraph_zero_last]

/-- **Uniqueness of cross-level geodesics**: `butterflyCrossWalk s t` is the unique geodesic from
`(0, s)` to `(Fin.last r, t)` in `SimpleGraph.butterflyGraph r`. -/
theorem eq_butterflyCrossWalk_of_isGeodesic {r : ℕ} {s t : Fin r → Bool}
    {p : (butterflyGraph r).Walk (0, s) (Fin.last r, t)} (hp : p.IsGeodesic) :
    p = butterflyCrossWalk s t := by
  have hlen : p.length = r := (Walk.isGeodesic_iff.mp hp).trans (dist_butterflyGraph_zero_last s t)
  have hlev : ∀ k ≤ r, (p.getVert k).1.val = k := fun k hk ↦ by
    have hpre := natAbs_level_sub_le_length_walk (p.take k)
    have hsuf := natAbs_level_sub_le_length_walk (p.drop k)
    rw [show (p.take k).length = k by simp [hlen, hk]] at hpre
    rw [show (p.drop k).length = r - k by simp [hlen]] at hsuf
    simp only [Fin.val_zero, CharP.cast_eq_zero, Fin.val_last] at hpre hsuf
    have hle_r : (p.getVert k).1.val ≤ r := Nat.le_of_lt_succ (p.getVert k).1.isLt; omega
  have hbit_ge : ∀ (i : Fin r) (m : ℕ), m ≤ i.val → (p.getVert m).2 i = s i := by
    intro i m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hadj := p.adj_getVert_succ (i := m) (by rw [hlen]; have := i.isLt; omega)
      have h1 := hlev m (by have := i.isLt; omega)
      have hstep : (p.getVert (m + 1)).2 i = (p.getVert m).2 i := by
        rcases butterflyGraph_adj_iff.mp hadj with ⟨_, h⟩ | ⟨_, _⟩
        · exact h i (by omega)
        · have h2 := hlev (m + 1) (by have := i.isLt; omega); omega
      exact hstep.trans (ih (by omega))
  have hbit_lt : ∀ (i : Fin r) (d : ℕ), d ≤ r - 1 - i.val → (p.getVert (r - d)).2 i = t i := by
    intro i d hd; induction d with
    | zero => simpa using congrFun (congrArg Prod.snd (p.getVert_of_length_le hlen.le)) i
    | succ d ih =>
      have hadj := p.adj_getVert_succ (i := r - (d + 1)) (by rw [hlen]; have := i.isLt; omega)
      rw [show r - (d + 1) + 1 = r - d by have := i.isLt; omega] at hadj
      have h1 := hlev (r - (d + 1)) (Nat.sub_le _ _); have h2 := hlev (r - d) (Nat.sub_le _ _)
      have hstep : (p.getVert (r - (d + 1))).2 i = (p.getVert (r - d)).2 i := by
        rcases butterflyGraph_adj_iff.mp hadj with ⟨_, h⟩ | ⟨_, _⟩
        · exact (h i (by have := i.isLt; omega)).symm
        · omega
      exact hstep.trans (ih (by omega))
  refine Walk.ext_getVert_le_length (hlen.trans (length_butterflyCrossWalk s t).symm) fun k hk ↦ ?_
  have hkr : k ≤ r := hlen ▸ hk; rw [getVert_butterflyCrossWalk s t hkr]
  ext1; · exact Fin.ext (hlev k hkr)
  · funext i; by_cases hik : i.val < k
    · simpa [hik, show r - (r - k) = k by omega] using hbit_lt i (r - k) (by omega)
    · simpa [hik] using hbit_ge i k (by omega)

/-- `SimpleGraph.butterflyCrossWalk s t` meets level `0` exclusively at `(0, s)`. -/
theorem support_inter_level_zero_butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) :
    ({w | w ∈ (butterflyCrossWalk s t).support} ∩ {w | w.1 = 0} : Set _) = {(0, s)} := by
  ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨hw, hw0⟩; obtain ⟨k, hget, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [getVert_butterflyCrossWalk s t (by simpa using hk)] at hget
    have hk0 : k = 0 := by
        have := congrArg (fun x ↦ x.1.val) hget; rw [hw0] at this; simpa using this
    subst hk0; simp [← hget]
  · rintro rfl; exact ⟨Walk.start_mem_support _, rfl⟩

/-- `SimpleGraph.butterflyCrossWalk s t` meets level `r` exclusively at `(Fin.last r, t)`. -/
theorem support_inter_level_last_butterflyCrossWalk {r : ℕ} (s t : Fin r → Bool) :
    ({w | w ∈ (butterflyCrossWalk s t).support} ∩ {w | w.1 = Fin.last r} : Set _) =
      {(Fin.last r, t)} := by
  ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨hw, hwr⟩; obtain ⟨k, hget, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [getVert_butterflyCrossWalk s t (by simpa using hk)] at hget
    have hkr : k = r := by
        have := congrArg (fun x ↦ x.1.val) hget; rw [hwr] at this; simpa using this
    subst hkr; rw [← hget]; ext1; · rfl
    · funext i; simp [i.isLt]
  · rintro rfl; exact ⟨Walk.end_mem_support _, rfl⟩

/-- Walk from `(Fin.last r, s)` to `(Fin.last r, t)` of length `2 * (r - 1)` avoiding level `0`. -/
def butterflySameZeroBitWalk {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨0, hr⟩ = t ⟨0, hr⟩) :
    (butterflyGraph r).Walk (Fin.last r, s) (Fin.last r, t) :=
  let b := s ⟨0, hr⟩
  let s' : Fin (r - 1) → Bool := fun i ↦ s ⟨i.val + 1, by omega⟩
  let t' : Fin (r - 1) → Bool := fun i ↦ t ⟨i.val + 1, by omega⟩
  let wSub := (butterflyCrossWalk s' s').reverse.append (butterflyCrossWalk s' t')
  (wSub.map (butterflySubEmbed r hr b).toHom).copy
    (by ext1; · ext; simp [butterflySubEmbed_apply]; omega
        · funext i; by_cases hi0 : i.val = 0
          · obtain rfl : i = ⟨0, hr⟩ := Fin.ext hi0; simp [butterflySubEmbed_apply, b]
          · simp only [RelHom.coeFn_mk, Function.Embedding.toFun_eq_coe,
              RelEmbedding.coe_toEmbedding, butterflySubEmbed_apply, hi0, ↓reduceDIte, s']
            exact congrArg s (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))))
    (by ext1; · ext; simp [butterflySubEmbed_apply]; omega
        · funext i; by_cases hi0 : i.val = 0
          · obtain rfl : i = ⟨0, hr⟩ := Fin.ext hi0; simp [butterflySubEmbed_apply, b, hst]
          · simp only [RelHom.coeFn_mk, Function.Embedding.toFun_eq_coe,
              RelEmbedding.coe_toEmbedding, butterflySubEmbed_apply, hi0, ↓reduceDIte, t']
            exact congrArg t (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0))))

@[simp] theorem length_butterflySameZeroBitWalk {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨0, hr⟩ = t ⟨0, hr⟩) : (butterflySameZeroBitWalk hr hst).length = 2 * (r - 1) := by
  simp [butterflySameZeroBitWalk]; omega

/-- Every vertex visited by `SimpleGraph.butterflySameZeroBitWalk` lies at level `≥ 1`. -/
theorem level_pos_of_mem_support_butterflySameZeroBitWalk {r : ℕ} (hr : 1 ≤ r)
    {s t : Fin r → Bool} (hst : s ⟨0, hr⟩ = t ⟨0, hr⟩)
    {w : Fin (r + 1) × (Fin r → Bool)} (hw : w ∈ (butterflySameZeroBitWalk hr hst).support) :
    1 ≤ w.1.val := by
  dsimp only [butterflySameZeroBitWalk] at hw
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw; exact one_le_level_butterflySubEmbed r hr (s ⟨0, hr⟩) u

/-- When `1 ≤ r` and `s ⟨0, hr⟩ = t ⟨0, hr⟩`,
`dist (Fin.last r, s) (Fin.last r, t) ≤ 2 * (r - 1)`. -/
theorem dist_butterflyGraph_last_le_of_zero_bit_eq {r : ℕ} (hr : 1 ≤ r)
    {s t : Fin r → Bool} (hst : s ⟨0, hr⟩ = t ⟨0, hr⟩) :
    (butterflyGraph r).dist (Fin.last r, s) (Fin.last r, t) ≤ 2 * (r - 1) :=
  (dist_le (butterflySameZeroBitWalk hr hst)).trans_eq (length_butterflySameZeroBitWalk hr hst)

/-- Walk from `(0, s)` to `(0, t)` of length `2 * (r - 1)` avoiding level `r`. -/
def butterflySameLastBitWalk {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = t ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    (butterflyGraph r).Walk (0, s) (0, t) :=
  let sRev : Fin r → Bool := fun i ↦ s (Fin.rev i); let tRev : Fin r → Bool := fun i ↦ t (Fin.rev i)
  have hrev_idx : Fin.rev (⟨0, hr⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
    ext; simp [Fin.val_rev]
  have hstRev : sRev ⟨0, hr⟩ = tRev ⟨0, hr⟩ := by simpa [sRev, tRev, hrev_idx] using hst
  ((butterflySameZeroBitWalk hr hstRev).map (butterflyRevIso r).toHom).copy
    (by ext1 <;> simp [sRev]) (by ext1 <;> simp [tRev])

@[simp] theorem length_butterflySameLastBitWalk {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = t ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    (butterflySameLastBitWalk hr hst).length = 2 * (r - 1) := by
  rw [butterflySameLastBitWalk, Walk.length_copy, Walk.length_map, length_butterflySameZeroBitWalk]

/-- Every vertex visited by `SimpleGraph.butterflySameLastBitWalk` lies strictly below level `r`. -/
theorem level_lt_of_mem_support_butterflySameLastBitWalk {r : ℕ} (hr : 1 ≤ r)
    {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = t ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    {w : Fin (r + 1) × (Fin r → Bool)} (hw : w ∈ (butterflySameLastBitWalk hr hst).support) :
    w.1.val < r := by
  dsimp only [butterflySameLastBitWalk] at hw
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
  have hpos := level_pos_of_mem_support_butterflySameZeroBitWalk hr _ hu
  change (butterflyRevIso r u).1.val < r; simp only [butterflyRevIso_apply, Fin.val_rev]; omega

/-- When `1 ≤ r` and `s ⟨r - 1, _⟩ = t ⟨r - 1, _⟩`, `dist (0, s) (0, t) ≤ 2 * (r - 1)`. -/
theorem dist_butterflyGraph_zero_le_of_last_bit_eq {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = t ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    (butterflyGraph r).dist (0, s) (0, t) ≤ 2 * (r - 1) :=
  (dist_le (butterflySameLastBitWalk hr hst)).trans_eq (length_butterflySameLastBitWalk hr hst)

private def butterflyVertDown {r : ℕ} (s : Fin r → Bool) :
    ∀ (k : ℕ) (hk : k ≤ r), (butterflyGraph r).Walk (⟨k, Nat.lt_succ_of_le hk⟩, s) (0, s)
  | 0, _ => .nil
  | k + 1, hk =>
    let kFin : Fin r := ⟨k, by omega⟩
    let hadj : (butterflyGraph r).Adj (⟨k + 1, Nat.lt_succ_of_le hk⟩, s) (kFin.castSucc, s) :=
      ((butterflyGraph_adj_level_succ kFin s s).mpr (Or.inl rfl)).symm
    .cons hadj (butterflyVertDown s k (Nat.le_of_succ_le hk))

private lemma length_butterflyVertDown {r : ℕ} (s : Fin r → Bool) (k : ℕ) (hk : k ≤ r) :
    (butterflyVertDown s k hk).length = k := by
  induction k with | zero => rfl | succ k ih => simp [butterflyVertDown, ih]

private def butterflyVertUp {r : ℕ} (s : Fin r → Bool) (k : ℕ) (hk : k ≤ r) :
    (butterflyGraph r).Walk (⟨k, Nat.lt_succ_of_le hk⟩, s) (Fin.last r, s) :=
  ((butterflyVertDown (fun i ↦ s (Fin.rev i)) (r - k) (Nat.sub_le r k)).map
    (butterflyRevIso r).toHom).copy
    (by ext1; · ext; simp [Fin.val_rev]; omega
        · funext i; simp)
    (by ext1 <;> simp)

private lemma length_butterflyVertUp {r : ℕ} (s : Fin r → Bool) (k : ℕ) (hk : k ≤ r) :
    (butterflyVertUp s k hk).length = r - k := by
  rw [butterflyVertUp, Walk.length_copy, Walk.length_map, length_butterflyVertDown]

/-- Every $r$-dimensional butterfly network `SimpleGraph.butterflyGraph r` is connected. -/
theorem connected_butterflyGraph (r : ℕ) : (butterflyGraph r).Connected :=
  Connected.mk fun u v ↦
    Reachable.trans ⟨butterflyVertDown u.2 u.1.val (Nat.le_of_lt_succ u.1.isLt)⟩
      (Reachable.trans ⟨butterflyCrossWalk u.2 v.2⟩
        (Reachable.symm ⟨butterflyVertUp v.2 v.1.val (Nat.le_of_lt_succ v.1.isLt)⟩))

/-- In `SimpleGraph.butterflyGraph r`, the distance is at least the absolute level difference. -/
theorem natAbs_level_sub_le_dist {r : ℕ} (u v : Fin (r + 1) × (Fin r → Bool)) :
    Int.natAbs ((u.1.val : ℤ) - v.1.val) ≤ (butterflyGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_butterflyGraph r).exists_walk_length_eq_dist u v
  exact hp ▸ natAbs_level_sub_le_length_walk p

/-- In `SimpleGraph.butterflyGraph r` (`1 ≤ r`), differing bit `0` gives `u.1.1 + v.1.1 ≤ dist`. -/
theorem add_level_le_dist_of_bit_zero_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)} (hbit : u.2 ⟨0, hr⟩ ≠ v.2 ⟨0, hr⟩) :
    u.1.val + v.1.val ≤ (butterflyGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_butterflyGraph r).exists_walk_length_eq_dist u v
  exact hp ▸ add_level_le_length_walk_of_bit_zero_ne hr hbit p

/-- In `SimpleGraph.butterflyGraph r` (`1 ≤ r`), differing bit `r - 1` gives
`(r - u.1.1) + (r - v.1.1) ≤ dist`. -/
theorem sub_level_add_le_dist_of_bit_last_ne {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin (r + 1) × (Fin r → Bool)}
    (hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ v.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    (r - u.1.val) + (r - v.1.val) ≤ (butterflyGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_butterflyGraph r).exists_walk_length_eq_dist u v
  exact hp ▸ sub_level_add_le_length_walk_of_bit_last_ne hr hbit p

/-- Every pair of vertices in `SimpleGraph.butterflyGraph r` lies at distance at most `2 * r`. -/
theorem dist_butterflyGraph_le_two_mul (r : ℕ) (u v : Fin (r + 1) × (Fin r → Bool)) :
    (butterflyGraph r).dist u v ≤ 2 * r := by
  rcases u with ⟨j, s⟩; rcases v with ⟨k, t⟩
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt; have hk : k.val ≤ r := Nat.le_of_lt_succ k.isLt
  by_cases hjk : j.val ≤ k.val
  · let p := ((butterflyVertDown s j.val hj).append (butterflyCrossWalk s t)).append
      (butterflyVertUp t k.val hk).reverse
    have hle : (butterflyGraph r).dist (j, s) (k, t) ≤ p.length := dist_le p
    simp only [p, Walk.length_append, Walk.length_reverse, length_butterflyVertDown,
      length_butterflyCrossWalk, length_butterflyVertUp] at hle; omega
  · let p := ((butterflyVertUp s j.val hj).append (butterflyCrossWalk t s).reverse).append
      (butterflyVertDown t k.val hk).reverse
    have hle : (butterflyGraph r).dist (j, s) (k, t) ≤ p.length := dist_le p
    simp only [p, Walk.length_append, Walk.length_reverse, length_butterflyVertUp,
      length_butterflyCrossWalk, length_butterflyVertDown] at hle; omega

/-- The extended diameter of `SimpleGraph.butterflyGraph r` equals `2 * r`. -/
@[simp] theorem ediam_butterflyGraph (r : ℕ) : (butterflyGraph r).ediam = (2 * r : ℕ) := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [← ((connected_butterflyGraph r) u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (dist_butterflyGraph_le_two_mul r u v)
  · cases r with
    | zero => simp
    | succ m =>
      let u : Fin (m + 2) × (Fin (m + 1) → Bool) := (0, fun _ ↦ false)
      let v : Fin (m + 2) × (Fin (m + 1) → Bool) := (0, fun _ ↦ true)
      have hlow := sub_level_add_le_edist_of_bit_last_ne (r := m + 1) (Nat.succ_pos m)
        (u := u) (v := v) (by simp [u, v])
      have hcalc : (2 * (m + 1) : ℕ∞) ≤ (butterflyGraph (m + 1)).edist u v := by
        simpa [u, v, two_mul] using hlow
      exact hcalc.trans edist_le_ediam

/-- The diameter of `SimpleGraph.butterflyGraph r` equals `2 * r`. -/
@[simp] theorem diam_butterflyGraph (r : ℕ) : (butterflyGraph r).diam = 2 * r := by
  simp [SimpleGraph.diam]

private lemma sum_butterflyBitVal_lt {r : ℕ} (s : Fin r → Bool) :
    ∑ i : Fin r, (s i).toNat * 2 ^ (r - 1 - i.val) < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin r, (s j.succ).toNat * 2 ^ (r + 1 - 1 - j.succ.val) =
        ∑ j : Fin r, (s j.succ).toNat * 2 ^ (r - 1 - j.val) := Finset.sum_congr rfl fun j _ ↦ by
      rw [show r + 1 - 1 - j.succ.val = r - 1 - j.val by simp [Fin.val_succ]; omega]
    rw [htail, show r + 1 - 1 - (0 : Fin (r + 1)).val = r by simp]
    have hlt := ih (fun j ↦ s j.succ); cases h : s 0 <;> simp [Nat.pow_succ] <;> omega

private lemma testBit_sum_butterflyBitVal {r : ℕ} (s : Fin r → Bool) {j : ℕ} (hj : j < r) :
    (∑ i : Fin r, (s i).toNat * 2 ^ (r - 1 - i.val)).testBit (r - 1 - j) = s ⟨j, hj⟩ := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [Fin.sum_univ_succ, show r + 1 - 1 - (0 : Fin (r + 1)).val = r by simp]
    have htail : ∑ k : Fin r, (s k.succ).toNat * 2 ^ (r + 1 - 1 - k.succ.val) =
        ∑ k : Fin r, (s k.succ).toNat * 2 ^ (r - 1 - k.val) := Finset.sum_congr rfl fun k _ ↦ by
      rw [show r + 1 - 1 - k.succ.val = r - 1 - k.val by simp [Fin.val_succ]; omega]
    rw [htail]; have hlt := sum_butterflyBitVal_lt (fun k : Fin r ↦ s k.succ)
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Fin.zero_eta]
      cases hs0 : s 0
      · simp [Nat.testBit_eq_false_of_lt hlt]
      · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt]
    · have hj' : j - 1 < r := by omega
      have hidx : (⟨j - 1, hj'⟩ : Fin r).succ = ⟨j, hj⟩ := by ext; simp; omega
      rw [show r + 1 - 1 - j = r - 1 - (j - 1) by omega]
      cases hs0 : s 0
      · simp only [Bool.toNat_false, zero_mul, zero_add]; rw [ih (fun k ↦ s k.succ) hj', hidx]
      · simp only [Bool.toNat_true, one_mul]
        rw [Nat.testBit_two_pow_add_gt (by omega : r - 1 - (j - 1) < r),
          ih (fun k ↦ s k.succ) hj', hidx]

/-- Most-significant-bit-first equivalence between `Fin (2 ^ r)` and `Fin r → Bool`. -/
def butterflyFinEquiv (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) where
  toFun k i := k.val.testBit (r - 1 - i.val)
  invFun s := ⟨∑ i : Fin r, (s i).toNat * 2 ^ (r - 1 - i.val), by exact sum_butterflyBitVal_lt s⟩
  left_inv k := by
    ext1; apply Nat.eq_of_testBit_eq; intro m; by_cases hm : m < r
    · conv_lhs => rw [← show r - 1 - (r - 1 - m) = m by omega]
      rw [testBit_sum_butterflyBitVal _ (by omega)]; simp [show r - 1 - (r - 1 - m) = m by omega]
    · have hk_lt : k.val < 2 ^ m := lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right two_pos (by omega))
      have hb_lt : (∑ i : Fin r, (k.val.testBit (r - 1 - i.val)).toNat * 2 ^ (r - 1 - i.val)) <
          2 ^ m :=
        lt_of_lt_of_le (sum_butterflyBitVal_lt _) (Nat.pow_le_pow_right two_pos (by omega))
      rw [Nat.testBit_eq_false_of_lt hb_lt, Nat.testBit_eq_false_of_lt hk_lt]
  right_inv s := by funext i; exact testBit_sum_butterflyBitVal s i.isLt

/-- Evaluation of `SimpleGraph.butterflyFinEquiv`. -/
theorem butterflyFinEquiv_apply (r : ℕ) (k : Fin (2 ^ r)) (i : Fin r) :
    butterflyFinEquiv r k i = k.val.testBit (r - 1 - i.val) := rfl

@[simp] theorem butterflyFinEquiv_bit_zero_of_lt {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : k.val < 2 ^ (r - 1)) : butterflyFinEquiv r k ⟨0, hr⟩ = false := by
  simp only [butterflyFinEquiv_apply, Nat.sub_zero]; exact Nat.testBit_eq_false_of_lt hk

@[simp] theorem butterflyFinEquiv_bit_zero_of_le {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : 2 ^ (r - 1) ≤ k.val) : butterflyFinEquiv r k ⟨0, hr⟩ = true := by
  have hk_lt : k.val < 2 * 2 ^ (r - 1) := by
    have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      cases r with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    exact h2 ▸ k.isLt
  have hdiv : k.val / 2 ^ (r - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hk) (by simpa [two_mul] using hk_lt)
  simp [butterflyFinEquiv_apply, Nat.testBit_eq_decide_div_mod_eq, hdiv]

@[simp] theorem butterflyFinEquiv_bit_last_of_even {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : Even k.val) : butterflyFinEquiv r k ⟨r - 1, Nat.sub_lt hr one_pos⟩ = false := by
  simp [butterflyFinEquiv_apply, Nat.testBit_zero, Nat.even_iff.mp hk]

@[simp] theorem butterflyFinEquiv_bit_last_of_odd {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : Odd k.val) : butterflyFinEquiv r k ⟨r - 1, Nat.sub_lt hr one_pos⟩ = true := by
  simp [butterflyFinEquiv_apply, Nat.testBit_zero, Nat.odd_iff.mp hk]

@[simp] theorem butterflyFinEquiv_cast_lt {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ (r - 1)))
    (i : Fin (r - 1)) :
    butterflyFinEquiv r ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right two_pos (by omega))⟩
      ⟨i.val + 1, by omega⟩ = butterflyFinEquiv (r - 1) k i := by
  simp [butterflyFinEquiv_apply, show r - 1 - (i.val + 1) = (r - 1) - 1 - i.val by omega]

@[simp] theorem butterflyFinEquiv_add_two_pow {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ (r - 1)))
    (i : Fin (r - 1)) :
    butterflyFinEquiv r ⟨k.val + 2 ^ (r - 1), by
        have h2 : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
          cases r with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_two]
        omega⟩ ⟨i.val + 1, by omega⟩ = butterflyFinEquiv (r - 1) k i := by
  simp only [butterflyFinEquiv_apply, show r - 1 - (i.val + 1) = (r - 1) - 1 - i.val by omega,
    add_comm k.val (2 ^ (r - 1))]
  exact Nat.testBit_two_pow_add_gt (by omega) k.val
end MetricAndGeodesics
/-! ### 5. Nontrivial Witnesses on `butterflyGraph 2` -/
section Witnesses
/-- **Adjacency witness** on `butterflyGraph 2`. -/
theorem adj_butterflyGraph_two_witness :
    (butterflyGraph 2).Adj (0, fun _ ↦ false) (1, fun i : Fin 2 ↦ decide (i.val = 0)) := by decide

/-- **Non-adjacency witnesses** on `butterflyGraph 2`. -/
theorem not_adj_butterflyGraph_two_witness :
    ¬ (butterflyGraph 2).Adj (0, fun _ ↦ false) (2, fun _ ↦ false) ∧
      ¬ (butterflyGraph 2).Adj (0, fun _ ↦ false) (1, fun _ ↦ true) := by decide

/-- **Cross-level distance witness** on `butterflyGraph 2`. -/
theorem dist_butterflyGraph_two_cross_witness :
    (butterflyGraph 2).dist (0, fun _ ↦ false) (Fin.last 2, fun _ ↦ true) = 2 :=
  dist_butterflyGraph_zero_last _ _

/-- **Same-last-bit distance witness** on `butterflyGraph 2`. -/
theorem dist_butterflyGraph_two_same_last_witness :
    (butterflyGraph 2).dist (0, fun _ ↦ false) (0, fun i : Fin 2 ↦ decide (i.val = 0)) = 2 := by
  let s : Fin 2 → Bool := fun _ ↦ false; let t : Fin 2 → Bool := fun i ↦ decide (i.val = 0)
  have hle : (butterflyGraph 2).dist (0, s) (0, t) ≤ 2 :=
    dist_butterflyGraph_zero_le_of_last_bit_eq (r := 2) (by decide) (s := s) (t := t) (by decide)
  have hne : ((0 : Fin 3), s) ≠ (0, t) := fun h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) 0; simp [s, t] at h0
  have hgt : 1 < (butterflyGraph 2).dist (0, s) (0, t) :=
    (connected_butterflyGraph 2).one_lt_dist_of_ne_of_not_adj hne (by decide)
  dsimp only [s, t] at hle hgt; omega

/-- **Opposite-last-bit diameter witness** on `butterflyGraph 2`. -/
theorem dist_butterflyGraph_two_diff_last_witness :
    (butterflyGraph 2).dist (0, fun _ ↦ false) (0, fun _ ↦ true) = 4 ∧
      (butterflyGraph 2).diam = 4 := by
  refine ⟨le_antisymm (dist_butterflyGraph_le_two_mul 2 _ _) ?_, by simp⟩
  simpa using sub_level_add_le_dist_of_bit_last_ne (r := 2) (by decide)
    (u := (0, fun _ ↦ false)) (v := (0, fun _ ↦ true)) (by decide)

/-- **Unique cross-level geodesic witness** on `butterflyGraph 2`. -/
theorem unique_geodesic_butterflyGraph_two_witness
    (p : (butterflyGraph 2).Walk (0, fun _ ↦ false) (Fin.last 2, fun _ ↦ true))
    (hp : p.IsGeodesic) :
    p = butterflyCrossWalk (fun _ ↦ false) (fun _ ↦ true) ∧
      p.getVert 1 = (1, fun i : Fin 2 ↦ decide (i.val = 0)) := by
  have heq := eq_butterflyCrossWalk_of_isGeodesic hp; refine ⟨heq, ?_⟩
  rw [heq, getVert_butterflyCrossWalk _ _ (by decide)]; ext1; · rfl
  · funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
end Witnesses
end SimpleGraph
