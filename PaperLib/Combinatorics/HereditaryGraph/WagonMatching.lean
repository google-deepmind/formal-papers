module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching

/-!
# Wagon's $\chi$-Boundedness Bound for Induced-Matching-Free Graphs

This module formalizes Wagon's (1980) polynomial $\chi$-boundedness bound for graphs without
an induced matching of size `t` (equivalently, induced-$(t K_2)$-free or
induced-`starForest t 1`-free graphs) on canonical Mathlib `SimpleGraph` carriers:

1. **Wagon's recursive binding function** (`SimpleGraph.wagonChiBound`):
   defines $w(0, \omega) = 0$, $w(1, \omega) = \min(\omega, 1)$, $w(t + 2, 0) = 0$, and
   $w(t + 2, \omega + 1) = (\omega + 1) + \binom{\omega + 1}{2} w(t + 1, \omega + 1)$, together
   with monotonicity in both arguments and the polynomial upper bound
   $w(t, \omega) \le \omega^{2t - 2}$ for all $t \ge 1$ and $\omega \ge 1$.
2. **Exact induced-matching equivalence** (`starForest t 1` vs. `t`-edge induced matchings):
   proves on arbitrary vertex types `V : Type*` that `G.IsInducedSubgraphFree (starForest t 1)`
   holds if and only if `G` admits no `Finset` (or `Set`) induced matching of cardinality `t`.
3. **Wagon's coloring theorem** (`SimpleGraph.colorable_wagonChiBound_of_cliqueFree`):
   proves by induction on `t` that every finite `starForest t 1`-free and `K_{ω + 1}`-free graph
   is `wagonChiBound t ω`-colorable, yielding both `(starForest t 1).IsChiBoundedForWith
   (wagonChiBound t)` and the polynomial $\chi$-binding theorem
   `(starForest t 1).IsChiBoundedForWith (fun ω ↦ ω ^ (2 * t - 2))` for `1 ≤ t`, alongside
   direct induced-matching-free colorability and chromatic-number bounds.
4. **Concrete witnesses and sharpness**:
   exhibits `pathGraph 4` as a nontrivial `starForest 2 1`-free witness, `pathGraph 5` as a
   `starForest 2 1` non-free witness, `cycleGraph 5` achieving exact tightness
   `χ(C₅) = 3 = wagonChiBound 2 2` at `ω = 2`, and `t = 1` / `t = 0` boundary witnesses.

## Main declarations

- `SimpleGraph.wagonChiBound`, `SimpleGraph.wagonChiBound_zero_left`,
  `SimpleGraph.wagonChiBound_one_left`, `SimpleGraph.wagonChiBound_zero_right`,
  `SimpleGraph.wagonChiBound_succ_succ`, `SimpleGraph.wagonChiBound_one_succ`,
  `SimpleGraph.wagonChiBound_mono_right`, `SimpleGraph.wagonChiBound_mono_left`,
  `SimpleGraph.wagonChiBound_le_pow`.
- `SimpleGraph.nonempty_starForest_one_embedding_iff_exists_finset_isInducedMatching`,
  `SimpleGraph.isInducedSubgraphFree_starForest_one_iff_not_exists_finset_isInducedMatching`,
  `SimpleGraph.nonempty_starForest_one_embedding_iff_exists_set_isInducedMatching`,
  `SimpleGraph.isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching`.
- `SimpleGraph.colorable_wagonChiBound_of_cliqueFree`,
  `SimpleGraph.isChiBoundedForWith_starForest_one_wagonChiBound`,
  `SimpleGraph.colorable_wagonChiBound_of_not_exists_isInducedMatching`,
  `SimpleGraph.colorable_pow_of_not_exists_isInducedMatching`,
  `SimpleGraph.colorable_pow_of_not_exists_isInducedMatching_of_nonempty`,
  `SimpleGraph.chromaticNumber_le_pow_of_not_exists_isInducedMatching`,
  `SimpleGraph.chromaticNumber_le_pow_of_not_exists_isInducedMatching_of_nonempty`,
  `SimpleGraph.isChiBoundedForWith_starForest_one_pow`.
- `SimpleGraph.isInducedSubgraphFree_starForest_two_pathGraph_four`,
  `SimpleGraph.not_isInducedSubgraphFree_starForest_two_pathGraph_five`,
  `SimpleGraph.isInducedSubgraphFree_starForest_two_cycleGraph_five`,
  `SimpleGraph.wagonChiBound_two_two`,
  `SimpleGraph.chromaticNumber_cycleGraph_five_eq_wagonChiBound_two_two`,
  `SimpleGraph.isInducedSubgraphFree_starForest_one_bot_fin_two`,
  `SimpleGraph.not_isInducedSubgraphFree_starForest_one_top_fin_two`,
  `SimpleGraph.not_isInducedSubgraphFree_starForest_zero`.

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Wagon's Recursive Binding Function -/

section WagonBound

/-- Wagon's (1980) recursive $\chi$-binding function for induced-`starForest t 1`-free
(`t K₂`-free) graphs in terms of the forbidden induced matching size `t` and clique bound `ω`. -/
def wagonChiBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, ω => min ω 1
  | _ + 2, 0 => 0
  | t + 2, ω + 1 => (ω + 1) + (ω + 1).choose 2 * wagonChiBound (t + 1) (ω + 1)

@[simp]
lemma wagonChiBound_zero_left (ω : ℕ) : wagonChiBound 0 ω = 0 := by rfl

@[simp]
lemma wagonChiBound_one_left (ω : ℕ) : wagonChiBound 1 ω = min ω 1 := by rfl

@[simp]
lemma wagonChiBound_zero_right (t : ℕ) : wagonChiBound t 0 = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t => rfl

@[simp]
lemma wagonChiBound_succ_succ (t ω : ℕ) :
    wagonChiBound (t + 2) (ω + 1) =
      (ω + 1) + (ω + 1).choose 2 * wagonChiBound (t + 1) (ω + 1) := by
  rfl

/-- At `t = 1`, `wagonChiBound 1 (ω + 1)` equals `1`. -/
lemma wagonChiBound_one_succ (ω : ℕ) : wagonChiBound 1 (ω + 1) = 1 := by
  simp

/-- Wagon's binding function `wagonChiBound t` is monotone nondecreasing in the clique bound. -/
theorem wagonChiBound_mono_right (t : ℕ) : Monotone (wagonChiBound t) := by
  induction t with
  | zero =>
    intro a b _
    simp
  | succ m ih =>
    cases m with
    | zero =>
      intro a b hab
      simp only [Nat.zero_add, wagonChiBound_one_left]
      exact min_le_min hab le_rfl
    | succ t =>
      refine monotone_nat_of_le_succ fun ω ↦ ?_
      cases ω with
      | zero =>
        rw [wagonChiBound_zero_right]
        exact Nat.zero_le _
      | succ ω =>
        rw [wagonChiBound_succ_succ, wagonChiBound_succ_succ]
        have hch : (ω + 1).choose 2 ≤ (ω + 2).choose 2 :=
          Nat.choose_le_choose 2 (Nat.le_succ _)
        have hrec : wagonChiBound (t + 1) (ω + 1) ≤ wagonChiBound (t + 1) (ω + 2) :=
          ih (Nat.le_succ _)
        exact Nat.add_le_add (Nat.le_succ _) (Nat.mul_le_mul hch hrec)

/-- Wagon's binding function is monotone nondecreasing in the forbidden matching size `t`. -/
theorem wagonChiBound_mono_left (ω : ℕ) : Monotone (fun t ↦ wagonChiBound t ω) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  induction t with
  | zero =>
    rw [wagonChiBound_zero_left]
    exact Nat.zero_le _
  | succ t ih =>
    cases ω with
    | zero => simp
    | succ ω =>
      cases t with
      | zero =>
        rw [wagonChiBound_one_succ, wagonChiBound_succ_succ, wagonChiBound_one_succ, Nat.mul_one]
        exact (Nat.le_add_left 1 ω).trans (Nat.le_add_right _ _)
      | succ k =>
        rw [wagonChiBound_succ_succ, wagonChiBound_succ_succ]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_one_sub_one]
      ring

/-- Polynomial upper bound for Wagon's $\chi$-binding function: whenever `1 ≤ t` and `1 ≤ ω`,
`wagonChiBound t ω ≤ ω ^ (2 * t - 2)`. -/
theorem wagonChiBound_le_pow {t ω : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ ω) :
    wagonChiBound t ω ≤ ω ^ (2 * t - 2) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, ω = m + 1 := ⟨ω - 1, by omega⟩
  clear ht hω
  induction t' with
  | zero =>
    rw [Nat.zero_add, wagonChiBound_one_succ]
    simp
  | succ t' ih =>
    cases t' with
    | zero =>
      rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, wagonChiBound_succ_succ, wagonChiBound_one_succ,
        Nat.mul_one]
      refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
      rw [Nat.mul_add, two_mul_choose_two, Nat.add_one_sub_one]
      have hsq : m + 1 ≤ (m + 1) ^ 2 := by
        calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos m)
          _ = (m + 1) ^ 2 := (sq (m + 1)).symm
      have h2m : 2 * (m + 1) + (m + 1) * m = (m + 1) ^ 2 + (m + 1) := by ring
      rw [h2m, show 2 * (2 : ℕ) - 2 = 2 from rfl, show 2 * (m + 1) ^ 2 = (m + 1) ^ 2 + (m + 1) ^ 2
        from by ring]
      exact Nat.add_le_add_left hsq _
    | succ k =>
      have hmul : wagonChiBound (k + 2) (m + 1) ≤ (m + 1) ^ (2 * k + 2) := by
        simpa [Nat.mul_add] using ih
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, wagonChiBound_succ_succ]
      have hstep : (m + 1) + (m + 1).choose 2 * wagonChiBound (k + 2) (m + 1) ≤
          (m + 1) + (m + 1).choose 2 * (m + 1) ^ (2 * k + 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hmul) _
      refine hstep.trans (Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2))
      rw [Nat.mul_add, ← Nat.mul_assoc, two_mul_choose_two, Nat.add_one_sub_one]
      have hexp : 2 * (k + 1 + 2) - 2 = 2 * k + 4 := by omega
      rw [hexp]
      cases m with
      | zero => simp
      | succ m' =>
        have hlin : 2 * (m' + 2) ≤ (m' + 2) ^ (2 * k + 4) := by
          have h2le : 2 ≤ m' + 2 := by omega
          have hsq : 2 * (m' + 2) ≤ (m' + 2) ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_right _ h2le
          exact hsq.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 2 * k + 4))
        have hquad : (m' + 2) * (m' + 1) * (m' + 2) ^ (2 * k + 2) ≤ (m' + 2) ^ (2 * k + 4) := by
          calc (m' + 2) * (m' + 1) * (m' + 2) ^ (2 * k + 2)
              ≤ (m' + 2) * (m' + 2) * (m' + 2) ^ (2 * k + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
            _ = (m' + 2) ^ (2 * k + 4) := by
                rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, pow_add, sq]
                ring
        calc 2 * (m' + 2) + (m' + 2) * (m' + 1) * (m' + 2) ^ (2 * k + 2)
            ≤ (m' + 2) ^ (2 * k + 4) + (m' + 2) ^ (2 * k + 4) := Nat.add_le_add hlin hquad
          _ = 2 * (m' + 2) ^ (2 * k + 4) := by ring

end WagonBound

/-! ### 2. Induced-Matching Freeness and `t K₂` Star Forests -/

section StarForestOneMatching

variable {V : Type*}

private lemma starForest_one_adj_iff (t : ℕ) (u v : Fin t × Option (Fin 1)) :
    (starForest t 1).Adj u v ↔
      u.1 = v.1 ∧ ((u.2 = none ∧ v.2 = some 0) ∨ (u.2 = some 0 ∧ v.2 = none)) := by
  rw [starForest_adj, optionStarGraph_adj]
  rcases u.2 with _ | j₁ <;> rcases v.2 with _ | j₂ <;>
    simp [Subsingleton.elim _ (0 : Fin 1)]

/-- A graph `G` admits an induced embedding of `starForest t 1` if and only if it contains a
`Finset` induced matching of cardinality `t`. -/
theorem nonempty_starForest_one_embedding_iff_exists_finset_isInducedMatching
    (G : SimpleGraph V) (t : ℕ) :
    Nonempty (starForest t 1 ↪g G) ↔
      ∃ M : Finset (Sym2 V), M.card = t ∧ G.IsInducedMatching (M : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨f⟩
    let edgeOf : Fin t → Sym2 V := fun i ↦ s(f (i, none), f (i, some 0))
    have hedgeOf_inj : Function.Injective edgeOf := by
      intro i₁ i₂ heq
      have hmem : f (i₁, none) ∈ s(f (i₂, none), f (i₂, some 0)) := by
        change f (i₁, none) ∈ edgeOf i₂
        rw [← heq]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact congrArg Prod.fst (f.injective h)
      · have hsnd := congrArg Prod.snd (f.injective h)
        simp at hsnd
    refine ⟨Finset.univ.image edgeOf, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_fin]
    · rw [isInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · rintro _ he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact f.map_adj_iff.mpr ((starForest_adj t 1 _ _).mpr
          ⟨rfl, optionStarGraph_adj_none_some 1 0⟩)
      · rintro _ he₁ _ he₂ hne u hu v hv
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hi_ne : i₁ ≠ i₂ := fun hi ↦ hne (congrArg edgeOf hi)
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        all_goals
          refine ⟨f.injective.ne (fun h ↦ hi_ne (congrArg Prod.fst h)), fun hadj ↦ ?_⟩
          exact hi_ne ((starForest_adj t 1 _ _).mp (f.map_adj_iff.mp hadj)).1
  · rintro ⟨M, hcard, hM⟩
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hcard] : Fintype.card M = t)
    have hex : ∀ i : Fin t, ∃ u v : V, s(u, v) = (e.symm i).val :=
      fun i ↦ Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (e.symm i).val
    let u : Fin t → V := fun i ↦ (hex i).choose
    let v : Fin t → V := fun i ↦ (hex i).choose_spec.choose
    have huv_eq : ∀ i : Fin t, s(u i, v i) = (e.symm i).val :=
      fun i ↦ (hex i).choose_spec.choose_spec
    have hadj_uv : ∀ i : Fin t, G.Adj (u i) (v i) := fun i ↦ by
      have hed : s(u i, v i) ∈ G.edgeSet := huv_eq i ▸ hM.subset_edgeSet (e.symm i).property
      simpa using hed
    let φ : Fin t × Option (Fin 1) → V
      | (i, none) => u i
      | (i, some _) => v i
    have hφ_mem : ∀ i x, φ (i, x) ∈ (e.symm i).val := fun i x ↦ by
      rw [← huv_eq i]
      cases x with
      | none => exact Sym2.mem_mk_left _ _
      | some _ => exact Sym2.mem_mk_right _ _
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
      by_cases hi : i₁ = i₂
      · subst hi
        rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
        · rfl
        · exact absurd heq (hadj_uv i₁).ne
        · exact absurd heq.symm (hadj_uv i₁).ne
        · rw [Subsingleton.elim j₁ j₂]
      · have he_ne : (e.symm i₁).val ≠ (e.symm i₂).val :=
          fun h ↦ hi (e.symm.injective (Subtype.ext h))
        have hm₁ := hφ_mem i₁ x₁
        rw [heq] at hm₁
        exact absurd hm₁ (hM.not_mem_of_ne (e.symm i₂).property (e.symm i₁).property he_ne.symm
          (hφ_mem i₂ x₂))
    refine ⟨⟨⟨φ, hφ_inj⟩, fun {p q} ↦ ?_⟩⟩
    rcases p with ⟨i₁, x₁⟩
    rcases q with ⟨i₂, x₂⟩
    change G.Adj (φ (i₁, x₁)) (φ (i₂, x₂)) ↔ (starForest t 1).Adj (i₁, x₁) (i₂, x₂)
    by_cases hi : i₁ = i₂
    · subst hi
      rw [starForest_one_adj_iff]
      rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
      · simp [φ]
      · rw [Subsingleton.elim j₂ 0]
        simp [φ, hadj_uv i₁]
      · rw [Subsingleton.elim j₁ 0]
        simp [φ, (hadj_uv i₁).symm]
      · simp [φ]
    · have he_ne : (e.symm i₁).val ≠ (e.symm i₂).val :=
        fun h ↦ hi (e.symm.injective (Subtype.ext h))
      have hna : ¬ G.Adj (φ (i₁, x₁)) (φ (i₂, x₂)) :=
        hM.not_adj (e.symm i₁).property (e.symm i₂).property he_ne (hφ_mem i₁ x₁) (hφ_mem i₂ x₂)
      simp only [hna, false_iff]
      intro hadj
      exact hi ((starForest_adj t 1 _ _).mp hadj).1

/-- A graph `G` is induced-`starForest t 1`-free (`t K₂`-free) if and only if it has no
`Finset` induced matching of cardinality `t`. -/
theorem isInducedSubgraphFree_starForest_one_iff_not_exists_finset_isInducedMatching
    (G : SimpleGraph V) (t : ℕ) :
    G.IsInducedSubgraphFree (starForest t 1) ↔
      ¬ ∃ M : Finset (Sym2 V), M.card = t ∧ G.IsInducedMatching (M : Set (Sym2 V)) := by
  rw [isInducedSubgraphFree_iff, ← not_nonempty_iff,
    nonempty_starForest_one_embedding_iff_exists_finset_isInducedMatching]

/-- A graph `G` admits an induced embedding of `starForest t 1` if and only if it contains a
`Set` induced matching of `ncard` equal to `t`. -/
theorem nonempty_starForest_one_embedding_iff_exists_set_isInducedMatching
    (G : SimpleGraph V) (t : ℕ) :
    Nonempty (starForest t 1 ↪g G) ↔
      ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M := by
  rw [nonempty_starForest_one_embedding_iff_exists_finset_isInducedMatching]
  constructor
  · rintro ⟨M, hcard, hM⟩
    exact ⟨(M : Set (Sym2 V)), by simpa using hcard, hM⟩
  · rintro ⟨M, hcard, hM⟩
    cases t with
    | zero =>
      exact ⟨∅, Finset.card_empty, by simp⟩
    | succ k =>
      have hfin : M.Finite := Set.finite_of_ncard_pos (by omega)
      refine ⟨hfin.toFinset, ?_, ?_⟩
      · simpa [Set.ncard_eq_toFinset_card M hfin] using hcard
      · simpa [Set.Finite.coe_toFinset hfin] using hM

/-- A graph `G` is induced-`starForest t 1`-free (`t K₂`-free) if and only if it has no
`Set` induced matching of `ncard` equal to `t`. -/
theorem isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching
    (G : SimpleGraph V) (t : ℕ) :
    G.IsInducedSubgraphFree (starForest t 1) ↔
      ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M := by
  rw [isInducedSubgraphFree_iff, ← not_nonempty_iff,
    nonempty_starForest_one_embedding_iff_exists_set_isInducedMatching]

end StarForestOneMatching

/-! ### 3. Wagon's $\chi$-Boundedness Theorem -/

section WagonTheorem

variable {V : Type*}

private def privSet (G : SimpleGraph V) (K : Finset V) (v : V) : Set V :=
  {x | x = v ∨ (x ∉ K ∧ ∀ u ∈ K, u ≠ v → G.Adj u x)}

private lemma mem_privSet {G : SimpleGraph V} {K : Finset V} {v x : V} :
    x ∈ privSet G K v ↔ x = v ∨ (x ∉ K ∧ ∀ u ∈ K, u ≠ v → G.Adj u x) :=
  Iff.rfl

private lemma isIndepSet_privSet [Finite V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsNClique G.cliqueNum K) {v : V} (hv : v ∈ K) :
    G.IsIndepSet (privSet G K v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro x hx y hy hxy hadj
  rw [mem_privSet] at hx hy
  rcases hx with hxv | ⟨hxK, hxadj⟩ <;> rcases hy with hyv | ⟨hyK, hyadj⟩
  · exact hxy (hxv.trans hyv.symm)
  · have hcl : G.IsClique ((insert y K : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · by_cases hbv : b = v
        · rw [hbv, ← hxv]; exact hadj.symm
        · exact (hyadj b hb hbv).symm
      · by_cases hav : a = v
        · rw [hav, ← hxv]; exact hadj
        · exact hyadj a ha hav
      · exact hK.isClique ha hb hab
    have hle := hcl.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hyK, hK.card_eq] at hle
    omega
  · have hcl : G.IsClique ((insert x K : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · by_cases hbv : b = v
        · rw [hbv, ← hyv]; exact hadj
        · exact (hxadj b hb hbv).symm
      · by_cases hav : a = v
        · rw [hav, ← hyv]; exact hadj.symm
        · exact hxadj a ha hav
      · exact hK.isClique ha hb hab
    have hle := hcl.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hxK, hK.card_eq] at hle
    omega
  · let K' : Finset V := insert x (insert y (K.erase v))
    have hx_er : x ∉ K.erase v := fun h ↦ hxK (Finset.erase_subset v K h)
    have hy_er : y ∉ K.erase v := fun h ↦ hyK (Finset.erase_subset v K h)
    have hx_ins : x ∉ insert y (K.erase v) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hxy, hx_er⟩
    have hcl : G.IsClique (K' : Set V) := by
      intro a ha b hb hab
      simp only [K', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | ⟨haK, hav⟩ <;> rcases hb with rfl | rfl | ⟨hbK, hbv⟩
      · exact absurd rfl hab
      · exact hadj
      · exact (hxadj b hbK hbv).symm
      · exact hadj.symm
      · exact absurd rfl hab
      · exact (hyadj b hbK hbv).symm
      · exact hxadj a haK hav
      · exact hyadj a haK hav
      · exact hK.isClique haK hbK hab
    have hle := hcl.card_le_cliqueNum
    have hcard : K'.card = K.card + 1 := by
      rw [Finset.card_insert_of_notMem hx_ins, Finset.card_insert_of_notMem hy_er,
        Finset.card_erase_of_mem hv]
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    rw [hcard, hK.card_eq] at hle
    omega

private lemma colorable_one_of_isIndepSet {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) : (G.induce s).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hadj ↦
    absurd hadj (hs a.property b.property (fun h ↦ hadj.ne (Subtype.ext h)))⟩

private def nonAdjSet (G : SimpleGraph V) (K p : Finset V) : Set V :=
  {x | x ∉ K ∧ ∀ u ∈ p, ¬ G.Adj u x}

private lemma mem_nonAdjSet {G : SimpleGraph V} {K p : Finset V} {x : V} :
    x ∈ nonAdjSet G K p ↔ x ∉ K ∧ ∀ u ∈ p, ¬ G.Adj u x :=
  Iff.rfl

private lemma privSet_or_nonAdjSet_mem [Finite V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsNClique G.cliqueNum K) (x : V) :
    x ∈ (⋃ v ∈ K, privSet G K v) ∨ x ∈ (⋃ p ∈ K.powersetCard 2, nonAdjSet G K p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hxK : x ∈ K
  · exact Or.inl (Set.mem_biUnion hxK (Or.inl rfl))
  · let bad : Finset V := K.filter (fun u ↦ ¬ G.Adj u x)
    have hbad_ne : bad.Nonempty := by
      by_contra hbad_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hbad_empty
      have hadj_all : ∀ u ∈ K, G.Adj u x := fun u hu ↦ by
        by_contra hna
        have hmem : u ∈ bad := Finset.mem_filter.mpr ⟨hu, hna⟩
        rw [hbad_empty] at hmem
        exact Finset.notMem_empty u hmem
      have hcl : G.IsClique ((insert x K : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact (hadj_all b hb).symm
        · exact hadj_all a ha
        · exact hK.isClique ha hb hab
      have hle := hcl.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem hxK, hK.card_eq] at hle
      omega
    by_cases hcard : bad.card ≤ 1
    · have h1 : bad.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hbad_ne)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hv_mem : v ∈ bad := hv ▸ Finset.mem_singleton_self v
      have hvK : v ∈ K := (Finset.mem_filter.mp hv_mem).1
      refine Or.inl (Set.mem_biUnion hvK (Or.inr ⟨hxK, fun u hu huv ↦ ?_⟩))
      by_contra hna
      have hu_bad : u ∈ bad := Finset.mem_filter.mpr ⟨hu, hna⟩
      rw [hv, Finset.mem_singleton] at hu_bad
      exact huv hu_bad
    · have hge2 : 2 ≤ bad.card := by omega
      obtain ⟨p, hp_sub, hp_card⟩ := Finset.exists_subset_card_eq hge2
      have hp_mem : p ∈ K.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hp_sub.trans (Finset.filter_subset _ K), hp_card⟩
      refine Or.inr (Set.mem_biUnion hp_mem ⟨hxK, fun u hu ↦ ?_⟩)
      exact (Finset.mem_filter.mp (hp_sub hu)).2

private lemma isInducedSubgraphFree_induce_nonAdjSet {G : SimpleGraph V} {K p : Finset V}
    {t : ℕ} (hK : G.IsClique (K : Set V)) (hp : p ∈ K.powersetCard 2)
    (hF : G.IsInducedSubgraphFree (starForest (t + 2) 1)) :
    (G.induce (nonAdjSet G K p)).IsInducedSubgraphFree (starForest (t + 1) 1) := by
  classical
  intro ⟨ψ⟩
  obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨a, b, hab_ne, hp_eq⟩ := Finset.card_eq_two.mp hp_card
  have ha_p : a ∈ p := by rw [hp_eq]; exact Finset.mem_insert_self a {b}
  have hb_p : b ∈ p := by rw [hp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haK : a ∈ K := hp_sub ha_p
  have hbK : b ∈ K := hp_sub hb_p
  have hab : G.Adj a b := hK haK hbK hab_ne
  let edgeMap : Option (Fin 1) → V
    | none => a
    | some _ => b
  have hedgeMap_K : ∀ x, edgeMap x ∈ K := fun x ↦ by
    cases x with
    | none => exact haK
    | some _ => exact hbK
  have hedgeMap_p : ∀ x, edgeMap x ∈ p := fun x ↦ by
    cases x with
    | none => exact ha_p
    | some _ => exact hb_p
  let Φ : Fin (t + 2) × Option (Fin 1) → V := fun q ↦
    Fin.lastCases (edgeMap q.2) (fun i ↦ (ψ (i, q.2)).val) q.1
  have hΦ_last : ∀ x, Φ (Fin.last (t + 1), x) = edgeMap x := fun x ↦ by simp [Φ]
  have hΦ_cast : ∀ (i : Fin (t + 1)) x, Φ (i.castSucc, x) = (ψ (i, x)).val := fun i x ↦ by
    simp [Φ]
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    refine Fin.lastCases (motive := fun i₁ ↦ ∀ i₂, Φ (i₁, x₁) = Φ (i₂, x₂) →
      (i₁, x₁) = (i₂, x₂)) ?_ (fun i₁' ↦ ?_) i₁ i₂ heq
    · refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_)
      · rw [hΦ_last, hΦ_last] at h
        rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
        · rfl
        · exact absurd h hab_ne
        · exact absurd h.symm hab_ne
        · rw [Subsingleton.elim j₁ j₂]
      · rw [hΦ_last, hΦ_cast] at h
        exact absurd (h ▸ hedgeMap_K x₁) (ψ (i₂', x₂)).property.1
    · refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_)
      · rw [hΦ_cast, hΦ_last] at h
        exact absurd (h.symm ▸ hedgeMap_K x₂) (ψ (i₁', x₁)).property.1
      · rw [hΦ_cast, hΦ_cast] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ψ.injective (Subtype.ext h))
        rfl
  have hΦ_rel : ∀ {q₁ q₂ : Fin (t + 2) × Option (Fin 1)},
      G.Adj (Φ q₁) (Φ q₂) ↔ (starForest (t + 2) 1).Adj q₁ q₂ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    refine Fin.lastCases (motive := fun i₁ ↦ ∀ i₂, G.Adj (Φ (i₁, x₁)) (Φ (i₂, x₂)) ↔
      (starForest (t + 2) 1).Adj (i₁, x₁) (i₂, x₂)) ?_ (fun i₁' ↦ ?_) i₁ i₂
    · refine Fin.lastCases ?_ fun i₂' ↦ ?_
      · rw [hΦ_last, hΦ_last, starForest_one_adj_iff]
        rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
        · simp [edgeMap]
        · rw [Subsingleton.elim j₂ 0]
          simp [edgeMap, hab]
        · rw [Subsingleton.elim j₁ 0]
          simp [edgeMap, hab.symm]
        · simp [edgeMap]
      · rw [hΦ_last, hΦ_cast]
        have hna : ¬ G.Adj (edgeMap x₁) (ψ (i₂', x₂)).val :=
          (ψ (i₂', x₂)).property.2 _ (hedgeMap_p x₁)
        simp [hna, (Fin.castSucc_ne_last i₂').symm]
    · refine Fin.lastCases ?_ fun i₂' ↦ ?_
      · rw [hΦ_cast, hΦ_last]
        have hna : ¬ G.Adj (ψ (i₁', x₁)).val (edgeMap x₂) :=
          fun h ↦ (ψ (i₁', x₁)).property.2 _ (hedgeMap_p x₂) h.symm
        simp [hna, Fin.castSucc_ne_last i₁']
      · rw [hΦ_cast, hΦ_cast]
        have hrel : G.Adj (ψ (i₁', x₁)).val (ψ (i₂', x₂)).val ↔
            (starForest (t + 1) 1).Adj (i₁', x₁) (i₂', x₂) :=
          ψ.map_rel_iff
        simpa [Fin.castSucc_inj] using hrel
  exact hF ⟨⟨⟨Φ, hΦ_inj⟩, hΦ_rel⟩⟩

/-- **Wagon's coloring theorem.** Every finite induced-`starForest t 1`-free (`t K₂`-free) and
`K_{ω + 1}`-free graph is `wagonChiBound t ω`-colorable. -/
theorem colorable_wagonChiBound_of_cliqueFree {V : Type*} [Finite V] {G : SimpleGraph V}
    {t ω : ℕ} (hF : G.IsInducedSubgraphFree (starForest t 1)) (hC : G.CliqueFree (ω + 1)) :
    G.Colorable (wagonChiBound t ω) := by
  induction t generalizing V ω with
  | zero =>
    exfalso
    exact hF ⟨⟨⟨fun u ↦ u.1.elim0, fun u ↦ u.1.elim0⟩, fun {u} ↦ u.1.elim0⟩⟩
  | succ m ih =>
    cases m with
    | zero =>
      have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ by
        let φ : Fin 1 × Option (Fin 1) → V
          | (_, none) => u
          | (_, some _) => v
        have hφ_inj : Function.Injective φ := by
          rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
          have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
          subst hi
          rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
          · rfl
          · exact absurd heq hadj.ne
          · exact absurd heq.symm hadj.ne
          · rw [Subsingleton.elim j₁ j₂]
        have hφ_rel : ∀ {p q : Fin 1 × Option (Fin 1)},
            G.Adj (φ p) (φ q) ↔ (starForest 1 1).Adj p q := by
          rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
          have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
          subst hi
          rw [starForest_one_adj_iff]
          rcases x₁ with _ | j₁ <;> rcases x₂ with _ | j₂
          · simp [φ]
          · rw [Subsingleton.elim j₂ 0]
            simp [φ, hadj]
          · rw [Subsingleton.elim j₁ 0]
            simp [φ, hadj.symm]
          · simp [φ]
        exact hF ⟨⟨⟨φ, hφ_inj⟩, hφ_rel⟩⟩
      cases ω with
      | zero =>
        have : IsEmpty V := cliqueFree_one.mp hC
        exact Colorable.of_isEmpty _
      | succ ω =>
        rw [Nat.zero_add, wagonChiBound_one_succ]
        exact ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hadj ↦ by simp [hbot] at hadj⟩
    | succ t =>
      cases ω with
      | zero =>
        have : IsEmpty V := cliqueFree_one.mp hC
        rw [wagonChiBound_zero_right]
        exact Colorable.of_isEmpty _
      | succ ω =>
        cases isEmpty_or_nonempty V with
        | inl _ =>
          exact Colorable.of_isEmpty _
        | inr _ =>
          classical
          have : Fintype V := Fintype.ofFinite V
          rw [show t + 1 + 1 = t + 2 from rfl, wagonChiBound_succ_succ]
          rw [show t + 1 + 1 = t + 2 from rfl] at hF
          obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
          have hK_le : K.card ≤ ω + 1 := by
            by_contra hlt
            have hge : ω + 2 ≤ K.card := by omega
            obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq hge
            exact hC K' ⟨fun a ha b hb hab ↦ hK.isClique (hK'sub ha) (hK'sub hb) hab, hK'card⟩
          let S₁ : Set V := ⋃ v ∈ K, privSet G K v
          let S₂ : Set V := ⋃ p ∈ K.powersetCard 2, nonAdjSet G K p
          have hcol₁ : (G.induce S₁).Colorable (ω + 1) := by
            have hbi := colorable_induce_of_subset_biUnion (s := S₁) (A := K)
              (t := fun v ↦ privSet G K v) (c := fun _ ↦ 1) Set.Subset.rfl
              fun v hv ↦ colorable_one_of_isIndepSet (isIndepSet_privSet hK hv)
            have hsum : ∑ _v ∈ K, (1 : ℕ) = K.card := by simp
            rw [hsum] at hbi
            exact hbi.mono hK_le
          have hcol₂ :
              (G.induce S₂).Colorable ((ω + 1).choose 2 * wagonChiBound (t + 1) (ω + 1)) := by
            have hbi := colorable_induce_of_subset_biUnion (s := S₂) (A := K.powersetCard 2)
              (t := fun p ↦ nonAdjSet G K p) (c := fun _ ↦ wagonChiBound (t + 1) (ω + 1))
              Set.Subset.rfl fun p hp ↦
                ih (isInducedSubgraphFree_induce_nonAdjSet hK.isClique hp hF)
                  ((G.cliqueFree_induce_iff _ _).mpr hC.cliqueFreeOn)
            have hsum : ∑ _p ∈ K.powersetCard 2, wagonChiBound (t + 1) (ω + 1) =
                K.card.choose 2 * wagonChiBound (t + 1) (ω + 1) := by
              rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
            rw [hsum] at hbi
            exact hbi.mono (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hK_le))
          exact colorable_of_union_induce (privSet_or_nonAdjSet_mem hK) hcol₁ hcol₂

/-- The class of induced-`starForest t 1`-free (`t K₂`-free) graphs is $\chi$-bounded with
Wagon's recursive binding function `wagonChiBound t`. -/
theorem isChiBoundedForWith_starForest_one_wagonChiBound (t : ℕ) :
    (starForest t 1).IsChiBoundedForWith (wagonChiBound t) :=
  IsChiBoundedForWith.of_forall_cliqueFree_colorable fun _ _ _ _ hF hC ↦
    colorable_wagonChiBound_of_cliqueFree hF hC

/-- Every finite graph without an induced matching of size `t` is
`wagonChiBound t G.cliqueNum`-colorable. -/
theorem colorable_wagonChiBound_of_not_exists_isInducedMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ}
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    G.Colorable (wagonChiBound t G.cliqueNum) :=
  (isChiBoundedForWith_starForest_one_wagonChiBound t).colorable
    ((isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching G t).mpr hM)

/-- Every finite graph with `1 ≤ G.cliqueNum` and no induced matching of size `t ≥ 1` is
`G.cliqueNum ^ (2 * t - 2)`-colorable. -/
theorem colorable_pow_of_not_exists_isInducedMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ G.cliqueNum)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    G.Colorable (G.cliqueNum ^ (2 * t - 2)) :=
  (colorable_wagonChiBound_of_not_exists_isInducedMatching hM).mono (wagonChiBound_le_pow ht hω)

/-- Nonempty-carrier form of `SimpleGraph.colorable_pow_of_not_exists_isInducedMatching`:
every nonempty finite graph without an induced matching of size `t ≥ 1` is
`G.cliqueNum ^ (2 * t - 2)`-colorable. -/
theorem colorable_pow_of_not_exists_isInducedMatching_of_nonempty {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    G.Colorable (G.cliqueNum ^ (2 * t - 2)) :=
  colorable_pow_of_not_exists_isInducedMatching ht
    (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite) hM

/-- Wagon's chromatic number bound: every finite graph with `1 ≤ G.cliqueNum` and no induced
matching of size `t ≥ 1` satisfies `χ(G) ≤ ω(G) ^ (2 * t - 2)`. -/
theorem chromaticNumber_le_pow_of_not_exists_isInducedMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ G.cliqueNum)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    G.chromaticNumber ≤ ((G.cliqueNum ^ (2 * t - 2)) : ℕ∞) :=
  chromaticNumber_le_iff_colorable.mpr (colorable_pow_of_not_exists_isInducedMatching ht hω hM)

/-- Nonempty-carrier form of `SimpleGraph.chromaticNumber_le_pow_of_not_exists_isInducedMatching`:
every nonempty finite graph without an induced matching of size `t ≥ 1` satisfies
`χ(G) ≤ ω(G) ^ (2 * t - 2)`. -/
theorem chromaticNumber_le_pow_of_not_exists_isInducedMatching_of_nonempty {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    G.chromaticNumber ≤ ((G.cliqueNum ^ (2 * t - 2)) : ℕ∞) :=
  chromaticNumber_le_pow_of_not_exists_isInducedMatching ht
    (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite) hM

/-- For every `t ≥ 1`, the class of induced-`starForest t 1`-free (`t K₂`-free) graphs is
$\chi$-bounded with the polynomial binding function `fun ω ↦ ω ^ (2 * t - 2)`. -/
theorem isChiBoundedForWith_starForest_one_pow {t : ℕ} (ht : 1 ≤ t) :
    (starForest t 1).IsChiBoundedForWith (fun ω ↦ ω ^ (2 * t - 2)) := by
  refine (isChiBoundedForWith_starForest_one_wagonChiBound t).mono_right fun ω ↦ ?_
  cases ω with
  | zero =>
    rw [wagonChiBound_zero_right]
    exact Nat.zero_le _
  | succ ω =>
    exact wagonChiBound_le_pow ht (Nat.succ_pos ω)

end WagonTheorem

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Positive witness at `t = 2`: `pathGraph 4` is induced-`starForest 2 1`-free (`2K₂`-free). -/
theorem isInducedSubgraphFree_starForest_two_pathGraph_four :
    (pathGraph 4).IsInducedSubgraphFree (starForest 2 1) := by
  rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching,
    exists_set_isInducedMatching_ncard_two_iff]
  exact not_exists_isInducedMatching_card_two_pathGraph_four

/-- Negative witness at `t = 2`: `pathGraph 5` is not induced-`starForest 2 1`-free
(`{s(0, 1), s(3, 4)}` is a `2`-edge induced matching). -/
theorem not_isInducedSubgraphFree_starForest_two_pathGraph_five :
    ¬ (pathGraph 5).IsInducedSubgraphFree (starForest 2 1) := by
  rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching,
    exists_set_isInducedMatching_ncard_two_iff, not_not]
  exact exists_isInducedMatching_card_two_pathGraph_five

/-- Positive witness at `t = 2`: `cycleGraph 5` is induced-`starForest 2 1`-free (`2K₂`-free). -/
theorem isInducedSubgraphFree_starForest_two_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (starForest 2 1) := by
  rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching,
    exists_set_isInducedMatching_ncard_two_iff, exists_isInducedMatching_card_two_iff]
  rintro ⟨a, b, c, d, _, _, _, _, _, hcd_ne, hab, _, hac, had, hbc, hbd⟩
  have hna : ∀ u v : Fin 5, ¬ (cycleGraph 5).Adj u v →
      v = u ∨ v = u + 2 ∨ v = u + 3 := by decide
  have hnb : ∀ u v : Fin 5, (cycleGraph 5).Adj u v →
      (cycleGraph 5).Adj v (u + 2) ∨ (cycleGraph 5).Adj v (u + 3) := by decide
  have hc_ne : c ≠ a := fun h ↦ hbc (h ▸ hab.symm)
  have hd_ne : d ≠ a := fun h ↦ hbd (h ▸ hab.symm)
  have hc23 : c = a + 2 ∨ c = a + 3 := (hna a c hac).resolve_left hc_ne
  have hd23 : d = a + 2 ∨ d = a + 3 := (hna a d had).resolve_left hd_ne
  rcases hnb a b hab with hb2 | hb3
  · rcases hc23 with rfl | rfl <;> rcases hd23 with rfl | rfl
    · exact hcd_ne rfl
    · exact hbc hb2
    · exact hbd hb2
    · exact hcd_ne rfl
  · rcases hc23 with rfl | rfl <;> rcases hd23 with rfl | rfl
    · exact hcd_ne rfl
    · exact hbd hb3
    · exact hbc hb3
    · exact hcd_ne rfl

/-- Exact value of Wagon's bound at `t = 2, ω = 2`: `wagonChiBound 2 2 = 3`. -/
theorem wagonChiBound_two_two : wagonChiBound 2 2 = 3 := by
  decide

/-- Tightness witness at `t = 2`: `cycleGraph 5` is `starForest 2 1`-free with `ω(C₅) = 2` and
achieves `χ(C₅) = 3 = wagonChiBound 2 2`. -/
theorem chromaticNumber_cycleGraph_five_eq_wagonChiBound_two_two :
    (cycleGraph 5).chromaticNumber = (wagonChiBound 2 (cycleGraph 5).cliqueNum : ℕ∞) := by
  have hcl : (cycleGraph 5).cliqueNum = 2 := by
    apply le_antisymm
    · have htri : ∀ x y z : Fin 5,
          ¬ ((cycleGraph 5).Adj x y ∧ (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj y z) := by
        decide
      obtain ⟨K, hK⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
      have hle : K.card ≤ 2 := by
        by_contra hlt
        obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ K.card)
        obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp hK'card
        exact htri a b c
          ⟨hK.isClique (hK'sub (by simp)) (hK'sub (by simp)) hab_ne,
           hK.isClique (hK'sub (by simp)) (hK'sub (by simp)) hac_ne,
           hK.isClique (hK'sub (by simp)) (hK'sub (by simp)) hbc_ne⟩
      rwa [hK.card_eq] at hle
    · have h01 : (cycleGraph 5).Adj 0 1 := by decide
      have hcl2 : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact h01
        · exact h01.symm
        · exact absurd rfl hab
      simpa using hcl2.card_le_cliqueNum
  rw [isVertexCritical_cycleGraph_five.chromaticNumber_eq, hcl, wagonChiBound_two_two]

/-- Sharpness witness at `t = 1`: the edgeless graph `⊥` on `Fin 2` is `starForest 1 1`-free
with `ω = 1` and `χ = 1 = wagonChiBound 1 1 = 1 ^ (2 * 1 - 2)`. -/
theorem isInducedSubgraphFree_starForest_one_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsInducedSubgraphFree (starForest 1 1) ∧
      (⊥ : SimpleGraph (Fin 2)).cliqueNum = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).chromaticNumber =
        (wagonChiBound 1 (⊥ : SimpleGraph (Fin 2)).cliqueNum : ℕ∞) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching]
    rintro ⟨M, hcard, hM⟩
    obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hcard
    have hed : e ∈ (⊥ : SimpleGraph (Fin 2)).edgeSet := hM.subset_edgeSet (Set.mem_singleton e)
    induction e using Sym2.ind with
    | _ u v => simp at hed
  · simp [chromaticNumber_bot, wagonChiBound_one_left]

/-- Negative witness at `t = 1`: `K₂` (`⊤` on `Fin 2`) has a `1`-edge induced matching and fails
`IsInducedSubgraphFree (starForest 1 1)`, while `χ(K₂) = 2 > wagonChiBound 1 2 = 1`. -/
theorem not_isInducedSubgraphFree_starForest_one_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsInducedSubgraphFree (starForest 1 1) ∧
      (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 ∧
      wagonChiBound 1 (⊤ : SimpleGraph (Fin 2)).cliqueNum = 1 := by
  refine ⟨?_, by simp [chromaticNumber_top], by simp [cliqueNum_top]⟩
  rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching, not_not]
  exact ⟨{s(0, 1)}, Set.ncard_singleton _, isInducedMatching_singleton_iff.mpr (by decide)⟩

/-- Vacuousness witness at `t = 0`: no graph is `starForest 0 1`-free. -/
theorem not_isInducedSubgraphFree_starForest_zero {V : Type*} (G : SimpleGraph V) :
    ¬ G.IsInducedSubgraphFree (starForest 0 1) := by
  rw [isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching, not_not]
  exact ⟨∅, Set.ncard_empty _, isInducedMatching_empty⟩

end Witnesses

end SimpleGraph
