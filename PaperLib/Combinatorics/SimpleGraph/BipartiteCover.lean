module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.Bitwise

/-!
# Bipartite Coverings, Katona–Szemerédi Inequality, and Binary Separating Bipartitions

This module develops the theory of bipartite edge coverings of simple graphs, the
Katona–Szemerédi covering-degree inequality, its logarithmic lower bound for almost-complete
graphs, and canonical binary separating bipartitions:

1. **Bipartite coverings and covering degrees** (`SimpleGraph.IsBipartiteCover`,
   `SimpleGraph.bipartiteCoverDegree`, `SimpleGraph.bipartiteCoverMemDegree`): indexed families of
   disjoint vertex-pair parts `(A i, B i)` covering every edge of `G`, together with active
   incident-edge covering degree and membership degree, monotonicity, isomorphism transport, and
   base-case evaluations.
2. **Katona–Szemerédi inequality** (`SimpleGraph.exists_isIndepSet_sum_two_pow_neg_le`,
   `SimpleGraph.sum_two_pow_neg_bipartiteCoverDegree_top_le_one`,
   `SimpleGraph.exists_bipartiteCoverDegree_top_ge_logb`): elementary Boolean-cube double counting
   over all `2 ^ |ι|` sign assignments on active parts produces an independent set `I` of `G` with
   `∑ v, 2 ^ (-d(v)) ≤ |I|`, immediately yielding `∑ v, 2 ^ (-d(v)) ≤ 1` and a vertex of covering
   degree at least `log₂ |V|` for complete graphs.
3. **Almost-complete graph covering-degree lower bound**
   (`SimpleGraph.choose_two_card_le_card_edgeFinset_compl`,
   `SimpleGraph.exists_bipartiteCoverDegree_ge_log`): combining the Katona–Szemerédi inequality
   with the missing-edge bound `(|I| choose 2) ≤ |E(Gᶜ)|` shows that any graph on `n ≥ N₀` vertices
   with at most `c * n ^ (2 - ε)` non-edges has some vertex of bipartite covering degree at least
   `c' * log n`.
4. **Binary separating bipartitions** (`SimpleGraph.binaryBipartition`,
   `SimpleGraph.binaryBipartition_separates`, `SimpleGraph.orderedBinaryBipartitions`,
   `SimpleGraph.clog_two_le_log_div_log_two_add_one`): explicit bit-test separating bipartitions
   on `Fin m` of size `⌈log₂ m⌉` (unordered) and `2 ⌈log₂ m⌉` (ordered), together with the
   analytic bound `⌈log₂ m⌉ ≤ log m / log 2 + 1` for `m ≥ 1`.
5. **Nontrivial witnesses on `K₃`**: explicit covering of `⊤ : SimpleGraph (Fin 3)` by two
   bipartite graphs with covering degree at most `2`, and proof that one bipartite graph cannot
   cover `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.IsBipartiteCover`, `SimpleGraph.isBipartiteCover_def`,
  `SimpleGraph.isBipartiteCover_iff`, `SimpleGraph.IsBipartiteCover.anti`,
  `SimpleGraph.Iso.isBipartiteCover_iff`, `SimpleGraph.isBipartiteCover_bot`.
- `SimpleGraph.bipartiteCoverDegree`, `SimpleGraph.bipartiteCoverMemDegree`,
  `SimpleGraph.bipartiteCoverDegree_le_bipartiteCoverMemDegree`,
  `SimpleGraph.bipartiteCoverDegree_mono`, `SimpleGraph.bipartiteCoverDegree_bot`.
- `SimpleGraph.exists_isIndepSet_sum_two_pow_neg_le`: Katona–Szemerédi inequality for arbitrary
  finite graphs.
- `SimpleGraph.sum_two_pow_neg_bipartiteCoverDegree_top_le_one`,
  `SimpleGraph.exists_bipartiteCoverDegree_top_ge_logb`: Katona–Szemerédi corollaries for complete
  graphs.
- `SimpleGraph.choose_two_card_le_card_edgeFinset_compl`,
  `SimpleGraph.exists_bipartiteCoverDegree_ge_log`: missing-edge independent-set bound and
  logarithmic covering-degree lower bound for almost-complete graphs.
- `SimpleGraph.binaryBipartition`, `SimpleGraph.binaryBipartition_separates`,
  `SimpleGraph.orderedBinaryBipartitions`, `SimpleGraph.orderedBinaryBipartitions_separates`,
  `SimpleGraph.clog_two_le_log_div_log_two_add_one`: binary separating bipartitions and ceiling
  logarithm bound.
- `SimpleGraph.exists_isBipartiteCover_top_fin3_fin2`,
  `SimpleGraph.not_isBipartiteCover_top_fin3_unit`: positive and negative witnesses on `K₃`.

## References

* Vladimir Bošković, Balázs Keszegh, *Saturation and semisaturation of oriented graphs*,
  arXiv:2610.18600 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

universe u v

/-! ### 1. Bipartite Coverings and Covering Degrees -/

section BipartiteCover

variable {V W ι : Type*}

/-- A family of pairs of vertex sets `(A i, B i)` indexed by `ι` is a **bipartite covering** of a
simple graph `G` if `A i` and `B i` are disjoint for every `i : ι` and every edge `{u, v}` of `G`
crosses between `A i` and `B i` for some `i : ι`. -/
def IsBipartiteCover (G : SimpleGraph V) (A B : ι → Set V) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧
    ∀ u v, G.Adj u v → ∃ i, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)

/-- Definitional expansion of `SimpleGraph.IsBipartiteCover`. -/
lemma isBipartiteCover_def (G : SimpleGraph V) (A B : ι → Set V) :
    G.IsBipartiteCover A B =
      ((∀ i, Disjoint (A i) (B i)) ∧
        ∀ u v, G.Adj u v → ∃ i, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsBipartiteCover`. -/
@[grind =]
theorem isBipartiteCover_iff (G : SimpleGraph V) (A B : ι → Set V) :
    G.IsBipartiteCover A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧
        ∀ u v, G.Adj u v → ∃ i, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) :=
  Iff.rfl

/-- Bipartite coverings are antitone in the graph: a covering of `H` covers every subgraph
`G ≤ H`. -/
theorem IsBipartiteCover.anti {G H : SimpleGraph V} {A B : ι → Set V}
    (hH : H.IsBipartiteCover A B) (hGH : G ≤ H) : G.IsBipartiteCover A B :=
  ⟨hH.1, fun u v huv ↦ hH.2 u v (hGH huv)⟩

/-- Graph isomorphisms preserve bipartite coverings via forward image of parts. -/
theorem Iso.isBipartiteCover_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : ι → Set V) :
    G.IsBipartiteCover A B ↔ H.IsBipartiteCover (fun i ↦ e '' A i) (fun i ↦ e '' B i) := by
  constructor
  · rintro ⟨hdisj, hcov⟩
    refine ⟨fun i ↦ Set.disjoint_image_of_injective e.injective (hdisj i), fun u v huv ↦ ?_⟩
    have huv' : G.Adj (e.symm u) (e.symm v) := by
      simpa [e.apply_symm_apply] using e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using huv)
    obtain ⟨i, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := hcov _ _ huv'
    · exact ⟨i, Or.inl ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩,
        ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩⟩
    · exact ⟨i, Or.inr ⟨⟨e.symm v, hv, e.apply_symm_apply v⟩,
        ⟨e.symm u, hu, e.apply_symm_apply u⟩⟩⟩
  · rintro ⟨hdisj, hcov⟩
    refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [Set.disjoint_left]
      intro x hxA hxB
      exact Set.disjoint_left.mp (hdisj i) ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
    · obtain ⟨i, ⟨⟨u', hu', hfu⟩, ⟨v', hv', hfv⟩⟩ | ⟨⟨v', hv', hfv⟩, ⟨u', hu', hfu⟩⟩⟩ :=
        hcov (e u) (e v) (e.map_rel_iff.mpr huv)
      · exact ⟨i, Or.inl ⟨e.injective hfu ▸ hu', e.injective hfv ▸ hv'⟩⟩
      · exact ⟨i, Or.inr ⟨e.injective hfv ▸ hv', e.injective hfu ▸ hu'⟩⟩

/-- Any pairwise-disjoint family `(A i, B i)` forms a bipartite covering of the edgeless graph
`⊥`. -/
@[simp]
theorem isBipartiteCover_bot (A B : ι → Set V) :
    (⊥ : SimpleGraph V).IsBipartiteCover A B ↔ ∀ i, Disjoint (A i) (B i) := by
  simp [IsBipartiteCover]

/-- The **bipartite covering degree** of a vertex `v` in `G` with respect to `(A, B)`: the number
of indices `i : ι` for which the bipartite graph between `A i` and `B i` contains an edge of `G`
incident to `v`. -/
noncomputable def bipartiteCoverDegree [Fintype ι] (G : SimpleGraph V) (A B : ι → Set V)
    (v : V) : ℕ := by
  classical exact #{i : ι | ∃ w, G.Adj v w ∧ ((v ∈ A i ∧ w ∈ B i) ∨ (w ∈ A i ∧ v ∈ B i))}

/-- `Set.ncard` characterization of `SimpleGraph.bipartiteCoverDegree`. -/
lemma bipartiteCoverDegree_def [Fintype ι] (G : SimpleGraph V) (A B : ι → Set V) (v : V) :
    G.bipartiteCoverDegree A B v =
      {i : ι | ∃ w, G.Adj v w ∧ ((v ∈ A i ∧ w ∈ B i) ∨ (w ∈ A i ∧ v ∈ B i))}.ncard := by
  classical rw [bipartiteCoverDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- The **bipartite membership degree** of a vertex `v` with respect to `(A, B)`: the number of
indices `i : ι` such that `v ∈ A i ∪ B i`. -/
noncomputable def bipartiteCoverMemDegree [Fintype ι] (A B : ι → Set V) (v : V) : ℕ := by
  classical exact #{i : ι | v ∈ A i ∨ v ∈ B i}

/-- `Set.ncard` characterization of `SimpleGraph.bipartiteCoverMemDegree`. -/
lemma bipartiteCoverMemDegree_def [Fintype ι] (A B : ι → Set V) (v : V) :
    bipartiteCoverMemDegree A B v = {i : ι | v ∈ A i ∨ v ∈ B i}.ncard := by
  classical rw [bipartiteCoverMemDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- The active bipartite covering degree at `v` is at most the membership degree at `v`. -/
theorem bipartiteCoverDegree_le_bipartiteCoverMemDegree [Fintype ι] (G : SimpleGraph V)
    (A B : ι → Set V) (v : V) :
    G.bipartiteCoverDegree A B v ≤ bipartiteCoverMemDegree A B v := by
  rw [bipartiteCoverDegree_def, bipartiteCoverMemDegree_def]
  refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
  rcases hi with ⟨w, -, ⟨hv, -⟩ | ⟨-, hv⟩⟩
  · exact Or.inl hv
  · exact Or.inr hv

/-- The bipartite covering degree is monotone in the graph `G`. -/
theorem bipartiteCoverDegree_mono [Fintype ι] {G H : SimpleGraph V} (hGH : G ≤ H)
    (A B : ι → Set V) (v : V) :
    G.bipartiteCoverDegree A B v ≤ H.bipartiteCoverDegree A B v := by
  rw [bipartiteCoverDegree_def, bipartiteCoverDegree_def]
  refine Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _)
  rcases hi with ⟨w, hvw, hmem⟩
  exact ⟨w, hGH hvw, hmem⟩

/-- Every vertex has bipartite covering degree `0` in the edgeless graph `⊥`. -/
@[simp]
theorem bipartiteCoverDegree_bot [Fintype ι] (A B : ι → Set V) (v : V) :
    (⊥ : SimpleGraph V).bipartiteCoverDegree A B v = 0 := by
  simp [bipartiteCoverDegree_def]

/-- The bipartite covering degree of any vertex is at most `Fintype.card ι`. -/
theorem bipartiteCoverDegree_le_card [Fintype ι] (G : SimpleGraph V) (A B : ι → Set V) (v : V) :
    G.bipartiteCoverDegree A B v ≤ Fintype.card ι := by
  rw [bipartiteCoverDegree_def]
  calc
    {i : ι | ∃ w, G.Adj v w ∧ ((v ∈ A i ∧ w ∈ B i) ∨ (w ∈ A i ∧ v ∈ B i))}.ncard ≤
        (Set.univ : Set ι).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card ι := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

end BipartiteCover

/-! ### 2. Katona–Szemerédi Inequality -/

section KatonaSzemeredi

/-- For each assignment `x : ι → Bool`, the set of vertices compatible with `x` on the active
parts of a bipartite covering of `G` is an independent set of `G`. -/
private lemma isIndepSet_compatible_active {V ι : Type*} (G : SimpleGraph V) (A B : ι → Set V)
    (hcov : G.IsBipartiteCover A B) (x : ι → Bool) :
    G.IsIndepSet
      {v : V | ∀ i, ((v ∈ A i ∧ ∃ w ∈ B i, G.Adj v w) → x i = false) ∧
        ((v ∈ B i ∧ ∃ w ∈ A i, G.Adj v w) → x i = true)} := by
  intro u hu v hv _ huv
  obtain ⟨i, ⟨huA, hvB⟩ | ⟨hvA, huB⟩⟩ := hcov.2 u v huv
  · have hfalse : x i = false := (hu i).1 ⟨huA, v, hvB, huv⟩
    have htrue : x i = true := (hv i).2 ⟨hvB, u, huA, huv.symm⟩
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  · have hfalse : x i = false := (hv i).1 ⟨hvA, u, huB, huv.symm⟩
    have htrue : x i = true := (hu i).2 ⟨huB, v, hvA, huv⟩
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- For a fixed vertex `v`, the number of Boolean assignments `x : ι → Bool` compatible with `v`
on the active parts of a disjoint family `(A, B)` equals `2 ^ (|ι| - d_G(v))`. -/
private lemma card_compatible_assignments {V ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (A B : ι → Set V) (hdisj : ∀ i, Disjoint (A i) (B i)) (v : V) :
    ({x : ι → Bool |
        ∀ i, ((v ∈ A i ∧ ∃ w ∈ B i, G.Adj v w) → x i = false) ∧
          ((v ∈ B i ∧ ∃ w ∈ A i, G.Adj v w) → x i = true)} : Set (ι → Bool)).ncard =
      2 ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) := by
  classical
  let A' : ι → Set V := fun i ↦ {u ∈ A i | ∃ w ∈ B i, G.Adj u w}
  let B' : ι → Set V := fun i ↦ {u ∈ B i | ∃ w ∈ A i, G.Adj u w}
  let actSet : Set ι := {i : ι | ∃ w, G.Adj v w ∧ ((v ∈ A i ∧ w ∈ B i) ∨ (w ∈ A i ∧ v ∈ B i))}
  let act : Finset ι := actSet.toFinset
  have hact_card : #act = G.bipartiteCoverDegree A B v := by
    rw [bipartiteCoverDegree_def, ← Set.ncard_coe_finset]
    simp [act, actSet]
  have hmem_act : ∀ i, i ∈ act ↔ v ∈ A' i ∨ v ∈ B' i := by
    intro i
    simp only [act, actSet, Set.mem_toFinset, Set.mem_ofPred_eq, A', B']
    constructor
    · rintro ⟨w, hvw, ⟨hvA, hwB⟩ | ⟨hwA, hvB⟩⟩
      · exact Or.inl ⟨hvA, w, hwB, hvw⟩
      · exact Or.inr ⟨hvB, w, hwA, hvw⟩
    · rintro (⟨hvA, w, hwB, hvw⟩ | ⟨hvB, w, hwA, hvw⟩)
      · exact ⟨w, hvw, Or.inl ⟨hvA, hwB⟩⟩
      · exact ⟨w, hvw, Or.inr ⟨hwA, hvB⟩⟩
  have hdisj' : ∀ i, ¬ (v ∈ A' i ∧ v ∈ B' i) := by
    intro i ⟨hvA, hvB⟩
    exact Set.disjoint_left.mp (hdisj i) hvA.1 hvB.1
  let P : (ι → Bool) → Prop := fun x ↦ ∀ i, (v ∈ A' i → x i = false) ∧ (v ∈ B' i → x i = true)
  let S : Finset (ι → Bool) := univ.filter P
  let e : {x : ι → Bool // x ∈ S} ≃ ({i : ι // i ∉ act} → Bool) :=
    { toFun := fun x i ↦ x.val i.val
      invFun := fun y ↦
        ⟨fun i ↦ if hi : i ∈ act then if v ∈ A' i then false else true else y ⟨i, hi⟩, by
          simp only [S, mem_filter, mem_univ, true_and, P]
          intro i
          constructor
          · intro hvA
            have hi : i ∈ act := (hmem_act i).mpr (Or.inl hvA)
            simp [hi, hvA]
          · intro hvB
            have hi : i ∈ act := (hmem_act i).mpr (Or.inr hvB)
            have hvA : v ∉ A' i := fun h ↦ hdisj' i ⟨h, hvB⟩
            simp [hi, hvA]⟩
      left_inv := by
        intro ⟨x, hx⟩
        apply Subtype.ext
        funext i
        have hxP : P x := (mem_filter.mp hx).2
        by_cases hi : i ∈ act
        · simp only [dite_eq_left hi]
          rcases (hmem_act i).mp hi with hvA | hvB
          · simp [hvA, (hxP i).1 hvA]
          · have hvA : v ∉ A' i := fun h ↦ hdisj' i ⟨h, hvB⟩
            simp [hvA, (hxP i).2 hvB]
        · simp [dite_eq_right hi]
      right_inv := by
        intro y
        funext ⟨i, hi⟩
        simp [dite_eq_right hi] }
  have hcardS : #S = Fintype.card ({i : ι // i ∉ act} → Bool) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  have hcard_compl : Fintype.card {i : ι // i ∉ act} = Fintype.card ι - #act := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hS_coe : (S : Set (ι → Bool)) =
      {x : ι → Bool |
        ∀ i, ((v ∈ A i ∧ ∃ w ∈ B i, G.Adj v w) → x i = false) ∧
          ((v ∈ B i ∧ ∃ w ∈ A i, G.Adj v w) → x i = true)} := by
    ext x
    simp [S, P, A', B']
  calc
    ({x : ι → Bool |
        ∀ i, ((v ∈ A i ∧ ∃ w ∈ B i, G.Adj v w) → x i = false) ∧
          ((v ∈ B i ∧ ∃ w ∈ A i, G.Adj v w) → x i = true)} : Set (ι → Bool)).ncard = #S := by
      rw [← hS_coe, Set.ncard_coe_finset]
    _ = Fintype.card ({i : ι // i ∉ act} → Bool) := hcardS
    _ = 2 ^ Fintype.card {i : ι // i ∉ act} := by
      rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) := by
      rw [hcard_compl, hact_card]

/-- **Katona–Szemerédi inequality (1967)**: for any finite simple graph `G` and any finite
bipartite covering `(A, B)` of `G`, there exists an independent set `I` of `G` satisfying
`∑ v : V, 2 ^ (-G.bipartiteCoverDegree A B v) ≤ |I|`. -/
theorem exists_isIndepSet_sum_two_pow_neg_le {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (A B : ι → Set V) (hcov : G.IsBipartiteCover A B) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∑ v : V, (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ)) ≤ (#I : ℝ) := by
  classical
  let P : (ι → Bool) → V → Prop := fun x v ↦
    ∀ i, ((v ∈ A i ∧ ∃ w ∈ B i, G.Adj v w) → x i = false) ∧
      ((v ∈ B i ∧ ∃ w ∈ A i, G.Adj v w) → x i = true)
  let S : (ι → Bool) → Finset V := fun x ↦ univ.filter (P x)
  have hdouble :
      ∑ x : ι → Bool, #(S x) = ∑ v : V, 2 ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) := by
    calc
      ∑ x : ι → Bool, #(S x) =
          ∑ x : ι → Bool, ∑ v : V, if P x v then 1 else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [card_filter]
      _ = ∑ v : V, ∑ x : ι → Bool, if P x v then 1 else 0 := sum_comm
      _ = ∑ v : V, #(univ.filter fun x : ι → Bool ↦ P x v) := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [card_filter]
      _ = ∑ v : V, 2 ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← Set.ncard_coe_finset]
        convert card_compatible_assignments G A B hcov.1 v using 2
        ext x
        simp [P]
  have hne : (univ : Finset (ι → Bool)).Nonempty := ⟨fun _ ↦ false, mem_univ _⟩
  obtain ⟨x₀, -, hx₀max⟩ := exists_max_image univ (fun x ↦ #(S x)) hne
  have hsum_le :
      ∑ x : ι → Bool, #(S x) ≤ Fintype.card (ι → Bool) * #(S x₀) := by
    calc
      ∑ x : ι → Bool, #(S x) ≤ ∑ _x : ι → Bool, #(S x₀) :=
        sum_le_sum fun x _ ↦ hx₀max x (mem_univ x)
      _ = Fintype.card (ι → Bool) * #(S x₀) := by
        rw [sum_const, card_univ, smul_eq_mul]
  have hnat :
      ∑ v : V, 2 ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) ≤
        2 ^ Fintype.card ι * #(S x₀) := by
    rw [← hdouble]
    simpa [Fintype.card_fun, Fintype.card_bool] using hsum_le
  refine ⟨S x₀, ?_, ?_⟩
  · simpa [S, P] using isIndepSet_compatible_active G A B hcov x₀
  · have hreal :
        (∑ v : V, (2 : ℝ) ^ (Fintype.card ι - G.bipartiteCoverDegree A B v)) ≤
          (2 : ℝ) ^ Fintype.card ι * (#(S x₀) : ℝ) := by
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    rw [← mul_le_mul_iff_right₀ hpos]
    calc
      (2 : ℝ) ^ Fintype.card ι * ∑ v : V, (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ))
          = ∑ v : V, (2 : ℝ) ^ Fintype.card ι *
              (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ)) := by
        rw [mul_sum]
      _ = ∑ v : V, (2 : ℝ) ^ (Fintype.card ι - G.bipartiteCoverDegree A B v) := by
        refine sum_congr rfl fun v _ ↦ ?_
        have hle : G.bipartiteCoverDegree A B v ≤ Fintype.card ι :=
          bipartiteCoverDegree_le_card G A B v
        rw [← zpow_natCast (2 : ℝ) (Fintype.card ι), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_natCast (2 : ℝ)]
        congr 1
        omega
      _ ≤ (2 : ℝ) ^ Fintype.card ι * (#(S x₀) : ℝ) := hreal

/-- **Complete-graph Katona–Szemerédi inequality**: every bipartite covering of the complete graph
`⊤` on a finite vertex set `V` satisfies `∑ v : V, 2 ^ (-d(v)) ≤ 1`. -/
theorem sum_two_pow_neg_bipartiteCoverDegree_top_le_one {V ι : Type*} [Fintype V] [Fintype ι]
    (A B : ι → Set V) (hcov : (⊤ : SimpleGraph V).IsBipartiteCover A B) :
    ∑ v : V, (2 : ℝ) ^ (-((⊤ : SimpleGraph V).bipartiteCoverDegree A B v : ℤ)) ≤ 1 := by
  obtain ⟨I, hI, hsum⟩ :=
    exists_isIndepSet_sum_two_pow_neg_le (⊤ : SimpleGraph V) A B hcov
  have hcard : #I ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra huv
    exact hI hu hv huv huv
  have hcardR : (#I : ℝ) ≤ 1 := by exact_mod_cast hcard
  exact hsum.trans hcardR

/-- In any bipartite covering of the complete graph `⊤` on a nonempty finite vertex set `V`, some
vertex has bipartite covering degree at least `log₂ |V|`. -/
theorem exists_bipartiteCoverDegree_top_ge_logb {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    (A B : ι → Set V) (hcov : (⊤ : SimpleGraph V).IsBipartiteCover A B) :
    ∃ v : V, Real.logb 2 (Fintype.card V) ≤
      ((⊤ : SimpleGraph V).bipartiteCoverDegree A B v : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ v : V,
      ((Fintype.card V : ℝ))⁻¹ <
        (2 : ℝ) ^ (-((⊤ : SimpleGraph V).bipartiteCoverDegree A B v : ℤ)) := by
    intro v
    set d : ℕ := (⊤ : SimpleGraph V).bipartiteCoverDegree A B v
    have hdv : (d : ℝ) < Real.logb 2 (Fintype.card V) := hlt v
    have hpow : (2 : ℝ) ^ (d : ℝ) < (Fintype.card V : ℝ) := by
      calc
        (2 : ℝ) ^ (d : ℝ) < (2 : ℝ) ^ (Real.logb 2 (Fintype.card V)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdv
        _ = (Fintype.card V : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hcard_pos
    have hpow' : (2 : ℝ) ^ d < (Fintype.card V : ℝ) := by
      simpa [Real.rpow_natCast] using hpow
    have hinv : ((Fintype.card V : ℝ))⁻¹ < ((2 : ℝ) ^ d)⁻¹ :=
      inv_strictAnti₀ (by positivity) hpow'
    simpa [zpow_neg, zpow_natCast] using hinv
  have hsum_lt :
      (1 : ℝ) < ∑ v : V, (2 : ℝ) ^ (-((⊤ : SimpleGraph V).bipartiteCoverDegree A B v : ℤ)) := by
    calc
      (1 : ℝ) = ∑ _v : V, ((Fintype.card V : ℝ))⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      _ < ∑ v : V, (2 : ℝ) ^ (-((⊤ : SimpleGraph V).bipartiteCoverDegree A B v : ℤ)) :=
        sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ hterm v
  exact not_lt_of_ge (sum_two_pow_neg_bipartiteCoverDegree_top_le_one A B hcov) hsum_lt

end KatonaSzemeredi

/-! ### 3. Almost-Complete Graph Bipartite Covering Bound -/

section AlmostComplete

/-- Every independent set `I` of a simple graph `G` with finitely many non-edges induces
`(#I).choose 2` edges in the complement graph `Gᶜ`. -/
theorem choose_two_card_le_card_edgeFinset_compl {V : Type*}
    (G : SimpleGraph V) [Fintype Gᶜ.edgeSet] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (#I).choose 2 ≤ #(Gᶜ.edgeFinset) := by
  classical
  let f : {s : Finset V // s ∈ I.powersetCard 2} → Sym2 V := fun s ↦
    let h2 := (mem_powersetCard.mp s.property).2
    let ab := Finset.card_eq_two.mp h2
    s(ab.choose, ab.choose_spec.choose)
  have hf_mem : ∀ s, f s ∈ Gᶜ.edgeFinset := by
    intro s
    have hs := mem_powersetCard.mp s.property
    set ab := Finset.card_eq_two.mp hs.2
    set a := ab.choose
    set b := ab.choose_spec.choose
    have hab : a ≠ b ∧ s.val = {a, b} := ab.choose_spec.choose_spec
    have ha : a ∈ I := hs.1 (by simp [hab.2])
    have hb : b ∈ I := hs.1 (by simp [hab.2])
    rw [mem_edgeFinset, mem_edgeSet, compl_adj]
    exact ⟨hab.1, hI ha hb hab.1⟩
  have hf_toFinset : ∀ s, (f s).toFinset = s.val := by
    intro s
    have hs := mem_powersetCard.mp s.property
    set ab := Finset.card_eq_two.mp hs.2
    set a := ab.choose
    set b := ab.choose_spec.choose
    have hab : a ≠ b ∧ s.val = {a, b} := ab.choose_spec.choose_spec
    change s(a, b).toFinset = s.val
    rw [Sym2.toFinset_mk_eq, hab.2]
  have hf_inj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    rw [← hf_toFinset s, ← hf_toFinset t, hst]
  calc
    (#I).choose 2 = #(I.powersetCard 2) := (card_powersetCard 2 I).symm
    _ = Fintype.card {s : Finset V // s ∈ I.powersetCard 2} := (Fintype.card_coe _).symm
    _ = #(univ.image f) := (card_image_of_injective univ hf_inj).symm
    _ ≤ #(Gᶜ.edgeFinset) := card_le_card (image_subset_iff.mpr fun s _ ↦ hf_mem s)

/-- Auxiliary quadratic inequality: if `k.choose 2 ≤ M`, then `k ≤ 1 + √(2 M)`. -/
private lemma nat_le_one_add_sqrt_two_mul {k : ℕ} {M : ℝ}
    (h : ((k.choose 2 : ℕ) : ℝ) ≤ M) :
    (k : ℝ) ≤ 1 + Real.sqrt (2 * M) := by
  by_cases hk : k ≤ 1
  · have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith [Real.sqrt_nonneg (2 * M)]
  · push Not at hk
    have hchoose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hchooseR : (k : ℝ) * ((k : ℝ) - 1) ≤ 2 * M := by
      have h2 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have h4 : ((2 * k.choose 2 : ℕ) : ℝ) = (2 : ℝ) * ((k.choose 2 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [← h2, ← hchoose, h4]; linarith
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hsub : (k : ℝ) - 1 ≤ Real.sqrt (2 * M) := by
      rw [← Real.sqrt_sq hk1]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- **Almost-complete graph bipartite covering bound**: for any constants `c > 0` and `ε > 0`,
there exist `c' > 0` and `N₀ ≥ 2` such that every finite simple graph `G` on `n ≥ N₀` vertices
with at most `c * n ^ (2 - ε)` non-edges and every finite bipartite covering `(A, B)` of `G` admit
a vertex `v` of bipartite covering degree at least `c' * Real.log n`. -/
theorem exists_bipartiteCoverDegree_ge_log {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ c' > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {V : Type u} {ι : Type v} [Fintype V] [Fintype ι]
        (G : SimpleGraph V) [Fintype Gᶜ.edgeSet] (A B : ι → Set V),
        N₀ ≤ Fintype.card V →
        (#(Gᶜ.edgeFinset) : ℝ) ≤ c * (Fintype.card V : ℝ) ^ (2 - ε) →
        G.IsBipartiteCover A B →
        ∃ v : V, c' * Real.log (Fintype.card V) ≤ (G.bipartiteCoverDegree A B v : ℝ) := by
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : 2 * δ ≤ ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  let K : ℝ := 1 + Real.sqrt (2 * c)
  have hK_pos : 0 < K := by positivity
  let c' : ℝ := δ / (2 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc'_pos : 0 < c' := by positivity
  let M_real : ℝ := Real.exp (2 * Real.log K / δ)
  let N₀ : ℕ := max 2 (Nat.ceil M_real + 1)
  refine ⟨c', hc'_pos, N₀, le_max_left _ _, ?_⟩
  intro V ι _ _ G _ A B hN₀ hcompl hcov
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hN₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨I, hI, hsum⟩ := exists_isIndepSet_sum_two_pow_neg_le G A B hcov
  have hI_choose : ((#I).choose 2 : ℝ) ≤ c * (n : ℝ) ^ (2 - ε) :=
    (show ((#I).choose 2 : ℝ) ≤ (#(Gᶜ.edgeFinset) : ℝ) by
      exact_mod_cast choose_two_card_le_card_edgeFinset_compl G hI).trans hcompl
  have hpow_le : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - 2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hI_le_sqrt : (#I : ℝ) ≤ 1 + Real.sqrt (2 * (c * (n : ℝ) ^ (2 - 2 * δ))) :=
    nat_le_one_add_sqrt_two_mul
      (hI_choose.trans (mul_le_mul_of_nonneg_left hpow_le hc.le))
  have hsqrt_pow : Real.sqrt ((n : ℝ) ^ (2 - 2 * δ)) = (n : ℝ) ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 - δ) := Real.one_le_rpow hn1 (by linarith)
  have hI_le_K : (#I : ℝ) ≤ K * (n : ℝ) ^ (1 - δ) := by
    have hsqrt_eq :
        Real.sqrt (2 * (c * (n : ℝ) ^ (2 - 2 * δ))) = Real.sqrt (2 * c) * (n : ℝ) ^ (1 - δ) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), hsqrt_pow]
    rw [hsqrt_eq] at hI_le_sqrt
    exact hI_le_sqrt.trans (by dsimp [K]; nlinarith [Real.sqrt_nonneg (2 * c)])
  have hK_le_pow : K ≤ (n : ℝ) ^ (δ / 2) := by
    have hM_lt_n : M_real < (n : ℝ) := by
      have hN₀_leR : (Nat.ceil M_real : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right 2 (Nat.ceil M_real + 1)).trans hN₀
      linarith [Nat.le_ceil M_real]
    have hlogK : 2 * Real.log K / δ < Real.log (n : ℝ) := by
      simpa [M_real, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hM_lt_n
    have hmul : Real.log K ≤ (δ / 2) * Real.log (n : ℝ) := by
      linarith [(div_lt_iff₀ hδ_pos).mp hlogK]
    calc
      K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
      _ ≤ Real.exp ((δ / 2) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (n : ℝ) ^ (δ / 2) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hI_le_pow : (#I : ℝ) ≤ (n : ℝ) ^ (1 - δ / 2) := by
    calc
      (#I : ℝ) ≤ K * (n : ℝ) ^ (1 - δ) := hI_le_K
      _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right hK_le_pow (by positivity)
      _ = (n : ℝ) ^ (1 - δ / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  by_contra hlt
  push Not at hlt
  have hterm : ∀ v : V,
      (n : ℝ) ^ (-(δ / 2)) < (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ)) := by
    intro v
    set d : ℕ := G.bipartiteCoverDegree A B v
    have hdv : (d : ℝ) < c' * Real.log (n : ℝ) := hlt v
    have hexp : (d : ℝ) * Real.log 2 < (δ / 2) * Real.log (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hdv (by positivity : (0 : ℝ) < 2 * Real.log 2)
      have hc'eq : c' * Real.log (n : ℝ) * (2 * Real.log 2) = δ * Real.log (n : ℝ) := by
        dsimp [c']; field_simp [hlog2_pos.ne']
      linarith
    have hpow_lt : (2 : ℝ) ^ (d : ℝ) < (n : ℝ) ^ (δ / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos,
        mul_comm (Real.log 2), mul_comm (Real.log (n : ℝ))]
      exact Real.exp_lt_exp.mpr hexp
    have hinv : ((n : ℝ) ^ (δ / 2))⁻¹ < ((2 : ℝ) ^ d)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by simpa [Real.rpow_natCast] using hpow_lt)
    rw [← Real.rpow_neg hn_pos.le] at hinv
    simpa [zpow_neg, zpow_natCast] using hinv
  have hsum_gt :
      (n : ℝ) ^ (1 - δ / 2) <
        ∑ v : V, (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ)) := by
    calc
      (n : ℝ) ^ (1 - δ / 2) = (n : ℝ) * (n : ℝ) ^ (-(δ / 2)) := by
        conv_lhs => rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
      _ = ∑ _v : V, (n : ℝ) ^ (-(δ / 2)) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ < ∑ v : V, (2 : ℝ) ^ (-(G.bipartiteCoverDegree A B v : ℤ)) :=
        sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ hterm v
  exact not_lt_of_ge (hsum.trans hI_le_pow) hsum_gt

end AlmostComplete

/-! ### 4. Separating Bipartitions -/

section SeparatingBipartitions

/-- The `i`-th canonical binary bipartition side on `Fin m`: the set of elements whose `i`-th
binary bit is `true`. -/
def binaryBipartition (m : ℕ) (i : Fin (Nat.clog 2 m)) : Set (Fin m) :=
  {x | Nat.testBit x.val i.val}

/-- Definitional expansion of `SimpleGraph.binaryBipartition`. -/
lemma binaryBipartition_def (m : ℕ) (i : Fin (Nat.clog 2 m)) :
    binaryBipartition m i = {x | Nat.testBit x.val i.val} :=
  rfl

/-- Membership characterization for `SimpleGraph.binaryBipartition`. -/
@[simp, grind =]
theorem mem_binaryBipartition_iff (m : ℕ) (i : Fin (Nat.clog 2 m)) (x : Fin m) :
    x ∈ binaryBipartition m i ↔ Nat.testBit x.val i.val = true :=
  Iff.rfl

/-- Any two distinct elements of `Fin m` are separated by at least one of the `Nat.clog 2 m`
canonical binary bipartitions. -/
theorem binaryBipartition_separates (m : ℕ) {a b : Fin m} (hab : a ≠ b) :
    ∃ i : Fin (Nat.clog 2 m),
      (a ∈ binaryBipartition m i ∧ b ∉ binaryBipartition m i) ∨
        (b ∈ binaryBipartition m i ∧ a ∉ binaryBipartition m i) := by
  have hval : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hdiff : ∃ k : ℕ, a.val.testBit k ≠ b.val.testBit k := by
    by_contra hall
    push Not at hall
    exact hval (Nat.eq_of_testBit_eq hall)
  obtain ⟨k, hk⟩ := hdiff
  have hk_lt : k < Nat.clog 2 m := by
    by_contra hge
    have hle : Nat.clog 2 m ≤ k := Nat.le_of_not_lt hge
    have hm_le : m ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle
    have ha_false : a.val.testBit k = false := Nat.testBit_eq_false_of_lt (a.isLt.trans_le hm_le)
    have hb_false : b.val.testBit k = false := Nat.testBit_eq_false_of_lt (b.isLt.trans_le hm_le)
    exact hk (ha_false.trans hb_false.symm)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  cases ha : a.val.testBit k <;> cases hb : b.val.testBit k
  · exact False.elim (hk (ha.trans hb.symm))
  · exact Or.inr ⟨by simp [hb], by simp [ha]⟩
  · exact Or.inl ⟨by simp [ha], by simp [hb]⟩
  · exact False.elim (hk (ha.trans hb.symm))

/-- Ordered family of `2 * Nat.clog 2 m` binary bipartitions of `Fin m`: for each bit position
`i < Nat.clog 2 m`, includes both `(binaryBipartition m i, (binaryBipartition m i)ᶜ)` and its
reversed pair `((binaryBipartition m i)ᶜ, binaryBipartition m i)`. -/
def orderedBinaryBipartitions (m : ℕ) : Fin (2 * Nat.clog 2 m) → Set (Fin m) × Set (Fin m) :=
  fun j ↦
    if h : j.val < Nat.clog 2 m then
      (binaryBipartition m ⟨j.val, h⟩, (binaryBipartition m ⟨j.val, h⟩)ᶜ)
    else
      ((binaryBipartition m ⟨j.val - Nat.clog 2 m, by omega⟩)ᶜ,
        binaryBipartition m ⟨j.val - Nat.clog 2 m, by omega⟩)

/-- Definitional expansion of `SimpleGraph.orderedBinaryBipartitions`. -/
lemma orderedBinaryBipartitions_def (m : ℕ) (j : Fin (2 * Nat.clog 2 m)) :
    orderedBinaryBipartitions m j =
      if h : j.val < Nat.clog 2 m then
        (binaryBipartition m ⟨j.val, h⟩, (binaryBipartition m ⟨j.val, h⟩)ᶜ)
      else
        ((binaryBipartition m ⟨j.val - Nat.clog 2 m, by omega⟩)ᶜ,
          binaryBipartition m ⟨j.val - Nat.clog 2 m, by omega⟩) :=
  rfl

/-- Every pair in `SimpleGraph.orderedBinaryBipartitions` consists of disjoint sets. -/
theorem orderedBinaryBipartitions_disjoint (m : ℕ) (j : Fin (2 * Nat.clog 2 m)) :
    Disjoint (orderedBinaryBipartitions m j).1 (orderedBinaryBipartitions m j).2 := by
  rw [orderedBinaryBipartitions_def]
  split_ifs
  · exact disjoint_compl_right
  · exact disjoint_compl_left

/-- The two sides of every pair in `SimpleGraph.orderedBinaryBipartitions` cover `Set.univ`. -/
@[simp]
theorem orderedBinaryBipartitions_union (m : ℕ) (j : Fin (2 * Nat.clog 2 m)) :
    (orderedBinaryBipartitions m j).1 ∪ (orderedBinaryBipartitions m j).2 = Set.univ := by
  rw [orderedBinaryBipartitions_def]
  split_ifs
  · exact Set.union_compl_self _
  · exact Set.compl_union_self _

/-- For every ordered pair of distinct elements `a ≠ b` in `Fin m`, there exists an index
`j : Fin (2 * Nat.clog 2 m)` with `a` on the first side and `b` on the second side of
`orderedBinaryBipartitions m j`. -/
theorem orderedBinaryBipartitions_separates (m : ℕ) {a b : Fin m} (hab : a ≠ b) :
    ∃ j : Fin (2 * Nat.clog 2 m),
      a ∈ (orderedBinaryBipartitions m j).1 ∧ b ∈ (orderedBinaryBipartitions m j).2 := by
  obtain ⟨i, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := binaryBipartition_separates m hab
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp [orderedBinaryBipartitions_def, i.isLt, ha, hb]
  · refine ⟨⟨i.val + Nat.clog 2 m, by omega⟩, ?_⟩
    have hnot : ¬ (i.val + Nat.clog 2 m < Nat.clog 2 m) := by omega
    have hsub : i.val + Nat.clog 2 m - Nat.clog 2 m = i.val := by omega
    simp [orderedBinaryBipartitions_def, hnot, hsub, ha, hb]

/-- For every `m ≥ 1`, the binary ceiling logarithm satisfies
`Nat.clog 2 m ≤ Real.log m / Real.log 2 + 1`. -/
theorem clog_two_le_log_div_log_two_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log m / Real.log 2 + 1 := by
  have hceil : (Nat.clog 2 m : ℝ) = (⌈Real.logb 2 m⌉₊ : ℝ) := by
    exact_mod_cast (Real.natCeil_logb_natCast 2 m).symm
  rw [hceil, ← Real.logb]
  have hnonneg : 0 ≤ Real.logb 2 m :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  exact (Nat.ceil_lt_add_one hnonneg).le

end SeparatingBipartitions

/-! ### 5. Nontrivial Witnesses on `K₃` -/

section Witnesses

/-- Positive witness on the nontrivial complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`): there
exists a bipartite covering of `K₃` by `2` bipartite graphs whose covering degrees are all at
most `2`. -/
theorem exists_isBipartiteCover_top_fin3_fin2 :
    ∃ A B : Fin 2 → Set (Fin 3),
      (⊤ : SimpleGraph (Fin 3)).IsBipartiteCover A B ∧
        ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).bipartiteCoverDegree A B v ≤ 2 := by
  let A : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {0} else {1}
  let B : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {1, 2} else {2}
  refine ⟨A, B, ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · intro i
    fin_cases i <;> simp [A, B]
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact ⟨0, Or.inl ⟨by simp [A], by simp [B]⟩⟩
    · exact ⟨0, Or.inl ⟨by simp [A], by simp [B]⟩⟩
    · exact ⟨0, Or.inr ⟨by simp [A], by simp [B]⟩⟩
    · exact False.elim (huv rfl)
    · exact ⟨1, Or.inl ⟨by simp [A], by simp [B]⟩⟩
    · exact ⟨0, Or.inr ⟨by simp [A], by simp [B]⟩⟩
    · exact ⟨1, Or.inr ⟨by simp [A], by simp [B]⟩⟩
    · exact False.elim (huv rfl)
  · simpa using bipartiteCoverDegree_le_card (⊤ : SimpleGraph (Fin 3)) A B v

/-- Negative witness on the nontrivial complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`): no single
bipartite graph (indexed by `Unit`) can form a bipartite covering of `K₃`. -/
theorem not_isBipartiteCover_top_fin3_unit (A B : Unit → Set (Fin 3)) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartiteCover A B := by
  rintro ⟨hdisj, hcov⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  obtain ⟨⟨⟩, ⟨h0A, h1B⟩ | ⟨h1A, h0B⟩⟩ := hcov 0 1 h01
  · obtain ⟨⟨⟩, ⟨h1A, _⟩ | ⟨h2A, _⟩⟩ := hcov 1 2 h12
    · exact Set.disjoint_left.mp (hdisj ()) h1A h1B
    · obtain ⟨⟨⟩, ⟨_, h2B⟩ | ⟨_, h0B⟩⟩ := hcov 0 2 h02
      · exact Set.disjoint_left.mp (hdisj ()) h2A h2B
      · exact Set.disjoint_left.mp (hdisj ()) h0A h0B
  · obtain ⟨⟨⟩, ⟨_, h2B⟩ | ⟨_, h1B⟩⟩ := hcov 1 2 h12
    · obtain ⟨⟨⟩, ⟨h0A, _⟩ | ⟨h2A, _⟩⟩ := hcov 0 2 h02
      · exact Set.disjoint_left.mp (hdisj ()) h0A h0B
      · exact Set.disjoint_left.mp (hdisj ()) h2A h2B
    · exact Set.disjoint_left.mp (hdisj ()) h1A h1B

end Witnesses

end SimpleGraph
