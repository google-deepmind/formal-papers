module

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Diagram
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort

/-!
# Discrete 1D Sublevel Persistence Diagrams and Elder-Rule Pairing

This module develops the discrete sublevel persistence diagram for finite real sequences
$v : \mathrm{Fin}(m + 1) \to \mathbb{R}$ via Elder-rule pairing along sorting permutations and
proves its persistent Betti rectangle-count characterization and permutation independence:

- `AlgebraicTopology.LocallyFiniteDiagram.single`: single-point persistence diagram
  $\delta_{(b, d)}$ for $b < d$.
- `AlgebraicTopology.diagramOfPairs`: persistence diagram summed over a list of index pairs.
- `AlgebraicTopology.gridRectCount`: discrete persistent Betti rectangle count for sublevel sets
  of $v : \mathrm{Fin}(m + 1) \to \mathbb{R}$.
- `AlgebraicTopology.gridIndexPairs`, `AlgebraicTopology.gridDiagramWithPerm`,
  `AlgebraicTopology.gridDiagram`: discrete Elder-rule persistence diagram constructed along a
  sorting permutation and proved independent of tie-breaking via `eq_of_rectCount_eq` under
  standard Lean axioms.
- `AlgebraicTopology.rectCount_gridDiagram`, `AlgebraicTopology.gridDiagramWithPerm_eq_of_monotone`,
  `AlgebraicTopology.min_max_mem_supp_gridDiagram`, `AlgebraicTopology.supp_gridDiagram_subset_Icc`,
  `AlgebraicTopology.gridDiagram_of_const`, `AlgebraicTopology.gridDiagram_concat_at_max`:
  rectangle-count identity, support bounds, global extremum pair membership, vanishing on constant
  grids, and additivity across shared global-maximum boundary vertices.

## Main declarations

- `AlgebraicTopology.LocallyFiniteDiagram.single`, `AlgebraicTopology.diagramOfPairs`
- `AlgebraicTopology.gridRectCount`, `AlgebraicTopology.gridIndexPairs`,
  `AlgebraicTopology.gridDiagramWithPerm`, `AlgebraicTopology.gridDiagram`
- `AlgebraicTopology.rectCount_gridDiagram`,
  `AlgebraicTopology.gridDiagramWithPerm_eq_of_monotone`
- `AlgebraicTopology.min_max_mem_supp_gridDiagram`,
  `AlgebraicTopology.supp_gridDiagram_subset_Icc`,
  `AlgebraicTopology.gridDiagram_of_const`,
  `AlgebraicTopology.gridDiagram_concat_at_max`

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology

/-! ### Single-point diagrams and pair-list diagrams -/

namespace LocallyFiniteDiagram

/-- Single-point persistence diagram $\delta_p$ of multiplicity $1$ at $p = (b, d)$ with $b < d$. -/
noncomputable def single (p : ℝ × ℝ) (hp : p.1 < p.2) : LocallyFiniteDiagram where
  mult q := if q = p then 1 else 0
  lt_of_mult_pos q h := by
    split_ifs at h with hq
    · subst hq; exact hp
    · omega
  finite_pers_gt ε _ := (Set.finite_singleton p).subset fun q ⟨_, hq⟩ ↦ by
    split_ifs at hq with hqp
    · exact hqp
    · omega

/-- Multiplicity of `single p hp` at `q`. -/
@[simp, grind =]
lemma single_mult (p : ℝ × ℝ) (hp : p.1 < p.2) (q : ℝ × ℝ) :
    (single p hp).mult q = if q = p then 1 else 0 := by rfl

/-- Support of `single p hp` is `{p}`. -/
@[simp]
lemma supp_single (p : ℝ × ℝ) (hp : p.1 < p.2) : (single p hp).supp = {p} := by
  ext q
  simp only [mem_supp_iff, single_mult, Set.mem_singleton_iff]
  split_ifs with hq <;> simp [hq]

/-- Rectangle count of `single p hp` for $r < s$. -/
lemma rectCount_single {p : ℝ × ℝ} (hp : p.1 < p.2) {r s : ℝ} (hrs : r < s) :
    (single p hp).rectCount r s = if p.1 ≤ r ∧ s < p.2 then 1 else 0 := by
  rw [rectCount_eq_sum_of_subset hrs (S := {p}) (fun q ⟨hq, _, _⟩ ↦ by
    rw [supp_single, Set.mem_singleton_iff] at hq
    exact Finset.mem_singleton.mpr hq)]
  simp only [Finset.sum_singleton, single_mult, ↓reduceIte]

end LocallyFiniteDiagram

private def slotAddEquiv (D₁ D₂ : LocallyFiniteDiagram) :
    (D₁ + D₂).Slot ≃ D₁.Slot ⊕ D₂.Slot where
  toFun s := match finSumFinEquiv.symm s.2 with
    | Sum.inl k₁ => Sum.inl ⟨s.1, k₁⟩
    | Sum.inr k₂ => Sum.inr ⟨s.1, k₂⟩
  invFun
    | Sum.inl s₁ => ⟨s₁.1, finSumFinEquiv (Sum.inl s₁.2)⟩
    | Sum.inr s₂ => ⟨s₂.1, finSumFinEquiv (Sum.inr s₂.2)⟩
  left_inv := fun ⟨p, k⟩ ↦ by
    dsimp only
    have h := (@finSumFinEquiv (D₁.mult p) (D₂.mult p)).apply_symm_apply k
    cases hk : (@finSumFinEquiv (D₁.mult p) (D₂.mult p)).symm k with
    | inl k₁ =>
      rw [hk] at h
      exact Sigma.ext rfl (heq_of_eq h)
    | inr k₂ =>
      rw [hk] at h
      exact Sigma.ext rfl (heq_of_eq h)
  right_inv x := by
    rcases x with ⟨p, k₁⟩ | ⟨p, k₂⟩ <;> simp

private lemma isBottleneckMatched_add {D₁ D₂ E₁ E₂ : LocallyFiniteDiagram} {δ : ℝ}
    (h₁ : IsBottleneckMatched D₁ E₁ δ) (h₂ : IsBottleneckMatched D₂ E₂ δ) :
    IsBottleneckMatched (D₁ + D₂) (E₁ + E₂) δ := by
  rcases h₁ with ⟨hδ, m₁, hp₁, hl₁, hr₁⟩
  rcases h₂ with ⟨_, m₂, hp₂, hl₂, hr₂⟩
  let eD := slotAddEquiv D₁ D₂
  let eE := slotAddEquiv E₁ E₂
  let mSum : (D₁.Slot ⊕ D₂.Slot) ≃. (E₁.Slot ⊕ E₂.Slot) :=
    { toFun := fun x ↦ match x with
        | Sum.inl s => (m₁ s).map Sum.inl
        | Sum.inr s => (m₂ s).map Sum.inr
      invFun := fun y ↦ match y with
        | Sum.inl t => (m₁.symm t).map Sum.inl
        | Sum.inr t => (m₂.symm t).map Sum.inr
      inv := fun x y ↦ by
        rcases x with s₁ | s₂ <;> rcases y with t₁ | t₂
        · simp [m₁.eq_some_iff]
        · simp
        · simp
        · simp [m₂.eq_some_iff] }
  let m : (D₁ + D₂).Slot ≃. (E₁ + E₂).Slot :=
    { toFun := fun s ↦ (mSum (eD s)).map eE.symm
      invFun := fun t ↦ (mSum.symm (eE t)).map eD.symm
      inv := fun s t ↦ by
        simp only [Option.map_eq_some_iff, eE.symm_apply_eq, eD.symm_apply_eq, mSum.eq_some_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨eE t, by simp [hx]⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨eD s, by simp [hy]⟩ }
  have heD_pt : ∀ s, (match eD s with | Sum.inl s₁ => D₁.point s₁ | Sum.inr s₂ => D₂.point s₂) =
      (D₁ + D₂).point s := fun ⟨p, k⟩ ↦ by
    simp only [eD, slotAddEquiv, Equiv.coe_fn_mk]
    generalize (@finSumFinEquiv (D₁.mult p) (D₂.mult p)).symm k = x
    cases x <;> rfl
  have heE_pt : ∀ t, (match eE t with | Sum.inl t₁ => E₁.point t₁ | Sum.inr t₂ => E₂.point t₂) =
      (E₁ + E₂).point t := fun ⟨p, k⟩ ↦ by
    simp only [eE, slotAddEquiv, Equiv.coe_fn_mk]
    generalize (@finSumFinEquiv (E₁.mult p) (E₂.mult p)).symm k = x
    cases x <;> rfl
  refine ⟨hδ, m, fun s t hst ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · change (mSum (eD s)).map eE.symm = some t at hst
    rw [Option.map_eq_some_iff] at hst
    rcases hst with ⟨y, hxy, rfl⟩
    have hptD := heD_pt s
    have hptE := heE_pt (eE.symm y)
    rw [eE.apply_symm_apply] at hptE
    rw [← hptD, ← hptE]
    cases hx : eD s with
    | inl s₁ =>
      rw [hx] at hxy
      dsimp [mSum] at hxy
      rw [Option.map_eq_some_iff] at hxy
      rcases hxy with ⟨t₁, ht₁, rfl⟩
      exact hp₁ s₁ t₁ ht₁
    | inr s₂ =>
      rw [hx] at hxy
      dsimp [mSum] at hxy
      rw [Option.map_eq_some_iff] at hxy
      rcases hxy with ⟨t₂, ht₂, rfl⟩
      exact hp₂ s₂ t₂ ht₂
  · change (mSum (eD s)).map eE.symm = none at hs
    rw [Option.map_eq_none_iff] at hs
    rw [← heD_pt s]
    cases hx : eD s with
    | inl s₁ =>
      rw [hx] at hs
      dsimp [mSum] at hs
      rw [Option.map_eq_none_iff] at hs
      exact hl₁ s₁ hs
    | inr s₂ =>
      rw [hx] at hs
      dsimp [mSum] at hs
      rw [Option.map_eq_none_iff] at hs
      exact hl₂ s₂ hs
  · change (mSum.symm (eE t)).map eD.symm = none at ht
    rw [Option.map_eq_none_iff] at ht
    rw [← heE_pt t]
    cases hy : eE t with
    | inl t₁ =>
      rw [hy] at ht
      have ht' : m₁.symm t₁ = none := by
        dsimp [mSum, PEquiv.symm] at ht
        exact Option.map_eq_none_iff.mp ht
      exact hr₁ t₁ ht'
    | inr t₂ =>
      rw [hy] at ht
      have ht' : m₂.symm t₂ = none := by
        dsimp [mSum, PEquiv.symm] at ht
        exact Option.map_eq_none_iff.mp ht
      exact hr₂ t₂ ht'

/-- Persistence diagram formed by summing `(v i, v j)` over all index pairs `(i, j)` in `pairs`
with `v i < v j`. -/
noncomputable def diagramOfPairs {m : ℕ} (v : Fin (m + 1) → ℝ) :
    List (Fin (m + 1) × Fin (m + 1)) → LocallyFiniteDiagram
  | [] => 0
  | p :: ps =>
    (if h : v p.1 < v p.2 then LocallyFiniteDiagram.single (v p.1, v p.2) h else 0) +
      diagramOfPairs v ps

@[simp]
lemma diagramOfPairs_nil {m : ℕ} (v : Fin (m + 1) → ℝ) : diagramOfPairs v [] = 0 := by rfl

@[simp]
lemma diagramOfPairs_cons {m : ℕ} (v : Fin (m + 1) → ℝ) (p : Fin (m + 1) × Fin (m + 1))
    (ps : List (Fin (m + 1) × Fin (m + 1))) :
    diagramOfPairs v (p :: ps) =
      (if h : v p.1 < v p.2 then LocallyFiniteDiagram.single (v p.1, v p.2) h else 0) +
        diagramOfPairs v ps := by rfl

/-- `diagramOfPairs` is additive under list concatenation `++`. -/
lemma diagramOfPairs_append {m : ℕ} (v : Fin (m + 1) → ℝ)
    (ps qs : List (Fin (m + 1) × Fin (m + 1))) :
    diagramOfPairs v (ps ++ qs) = diagramOfPairs v ps + diagramOfPairs v qs := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, add_assoc]

/-- Rectangle count of `diagramOfPairs v pairs` for $r < s$ counts pairs `(i, j)` with
$v(i) \le r$ and $s < v(j)$. -/
lemma rectCount_diagramOfPairs {m : ℕ} (v : Fin (m + 1) → ℝ)
    (pairs : List (Fin (m + 1) × Fin (m + 1))) {r s : ℝ} (hrs : r < s) :
    (diagramOfPairs v pairs).rectCount r s =
      (pairs.filter fun p ↦ decide (v p.1 ≤ r ∧ s < v p.2)).length := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    rw [diagramOfPairs_cons, LocallyFiniteDiagram.rectCount_add, ih, List.filter_cons]
    by_cases hcond : v p.1 ≤ r ∧ s < v p.2
    · have hlt : v p.1 < v p.2 := lt_of_le_of_lt hcond.1 (hrs.trans hcond.2)
      rw [dite_eq_left hlt, LocallyFiniteDiagram.rectCount_single hlt hrs, ite_eq_left hcond]
      simp [hcond, Nat.add_comm]
    · have hzero : (if h : v p.1 < v p.2 then
          LocallyFiniteDiagram.single (v p.1, v p.2) h else 0).rectCount r s = 0 := by
        split_ifs with hlt
        · rw [LocallyFiniteDiagram.rectCount_single hlt hrs, ite_eq_right hcond]
        · exact LocallyFiniteDiagram.rectCount_zero r s
      rw [hzero, zero_add]
      simp [hcond]

/-- Support of `diagramOfPairs v pairs` is contained in the image of `pairs` under
`p ↦ (v p.1, v p.2)`. -/
lemma supp_diagramOfPairs_subset {m : ℕ} (v : Fin (m + 1) → ℝ)
    (pairs : List (Fin (m + 1) × Fin (m + 1))) :
    (diagramOfPairs v pairs).supp ⊆
      {q : ℝ × ℝ | ∃ p ∈ pairs, v p.1 < v p.2 ∧ q = (v p.1, v p.2)} := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rw [diagramOfPairs_cons, LocallyFiniteDiagram.supp_add, Set.mem_union] at hq
    rcases hq with hq | hq
    · split_ifs at hq with hlt
      · rw [LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hq
        exact ⟨p, List.mem_cons_self .., hlt, hq⟩
      · simp at hq
    · obtain ⟨p', hp', hlt, rfl⟩ := ih hq
      exact ⟨p', List.mem_cons_of_mem p hp', hlt, rfl⟩

/-- Bottleneck matching between `diagramOfPairs v pairs` and `diagramOfPairs w pairs` for a shared
pair list `pairs` when $|v(i) - w(i)| \le \delta$ for all $i$. -/
lemma isBottleneckMatched_diagramOfPairs {m : ℕ} {v w : Fin (m + 1) → ℝ}
    (pairs : List (Fin (m + 1) × Fin (m + 1))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hvw : ∀ i : Fin (m + 1), |v i - w i| ≤ δ) :
    IsBottleneckMatched (diagramOfPairs v pairs) (diagramOfPairs w pairs) δ := by
  induction pairs with
  | nil => simpa using (IsBottleneckMatched.refl 0).mono hδ
  | cons p ps ih =>
    rw [diagramOfPairs_cons, diagramOfPairs_cons]
    refine isBottleneckMatched_add ?_ ih
    have hslot : ∀ {q₀ : ℝ × ℝ} (hq₀ : q₀.1 < q₀.2)
        (s : (LocallyFiniteDiagram.single q₀ hq₀).Slot),
        s = ⟨q₀, ⟨0, by simp⟩⟩ := by
      rintro q₀ hq₀ ⟨q, ⟨k, hk⟩⟩
      have hk' := hk
      dsimp only [LocallyFiniteDiagram.single] at hk'
      split_ifs at hk' with hq
      · subst q; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      · omega
    have hv1 : |v p.1 - w p.1| ≤ δ := hvw p.1
    have hv2 : |v p.2 - w p.2| ≤ δ := hvw p.2
    rw [abs_le] at hv1 hv2
    by_cases hv : v p.1 < v p.2
    · rw [dite_eq_left hv]
      by_cases hw : w p.1 < w p.2
      · rw [dite_eq_left hw]
        refine ⟨hδ,
          { toFun := fun _ ↦ some ⟨(w p.1, w p.2), ⟨0, by simp⟩⟩
            invFun := fun _ ↦ some ⟨(v p.1, v p.2), ⟨0, by simp⟩⟩
            inv := fun s t ↦ by rw [hslot hv s, hslot hw t]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ },
          fun s t _ ↦ ?_, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
        rw [hslot hv s, hslot hw t]
        change dist (v p.1, v p.2) (w p.1, w p.2) ≤ δ
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_le (abs_le.mpr hv1) (abs_le.mpr hv2)
      · rw [dite_eq_right hw]
        refine ⟨hδ, ⊥, fun _ _ h ↦ by simp at h, fun s _ ↦ ?_, fun t ↦ Fin.elim0 t.2⟩
        change dist s.1 (diagonalProj s.1) ≤ δ
        rw [congrArg Sigma.fst (hslot hv s), dist_diagonalProj, abs_of_pos (sub_pos.mpr hv)]
        push Not at hw; linarith
    · rw [dite_eq_right hv]
      by_cases hw : w p.1 < w p.2
      · rw [dite_eq_left hw]
        refine ⟨hδ, ⊥, fun _ _ h ↦ by simp at h, fun s ↦ Fin.elim0 s.2, fun t _ ↦ ?_⟩
        change dist t.1 (diagonalProj t.1) ≤ δ
        rw [congrArg Sigma.fst (hslot hw t), dist_diagonalProj, abs_of_pos (sub_pos.mpr hw)]
        push Not at hv; linarith
      · rw [dite_eq_right hw]
        simpa using (IsBottleneckMatched.refl 0).mono hδ

/-! ### Discrete sublevel component counts and Elder-rule pairing -/

/-- Left endpoint of a connected component of $\{i : \mathrm{Fin}(m + 1) \mid v(i) \le s\}$ that
meets $\{i : \mathrm{Fin}(m + 1) \mid v(i) \le r\}$. -/
def IsLeftEndMeeting {m : ℕ} (v : Fin (m + 1) → ℝ) (r s : ℝ) (l : Fin (m + 1)) : Prop :=
  (∀ hl : 0 < l.val, s < v ⟨l.val - 1, by omega⟩) ∧
    ∃ j : Fin (m + 1), l ≤ j ∧ (∀ k : Fin (m + 1), l ≤ k → k ≤ j → v k ≤ s) ∧ v j ≤ r

@[simp, grind =]
lemma isLeftEndMeeting_iff {m : ℕ} (v : Fin (m + 1) → ℝ) (r s : ℝ) (l : Fin (m + 1)) :
    IsLeftEndMeeting v r s l ↔
      (∀ hl : 0 < l.val, s < v ⟨l.val - 1, by omega⟩) ∧
        ∃ j : Fin (m + 1), l ≤ j ∧ (∀ k : Fin (m + 1), l ≤ k → k ≤ j → v k ≤ s) ∧ v j ≤ r := by
  rfl

/-- Discrete persistent Betti rectangle count for sublevel sets of $v : \mathrm{Fin}(m + 1) \to
\mathbb{R}$: the number of connected components of $\{i \mid v(i) \le s\}$ meeting $\{i \mid v(i)
\le r\}$ when $s < \max_i v(i)$, and $0$ otherwise. -/
noncomputable def gridRectCount {m : ℕ} (v : Fin (m + 1) → ℝ) (r s : ℝ) : ℕ := by
  classical
  exact if s < Finset.univ.sup' Finset.univ_nonempty v then
    (Finset.univ.filter (IsLeftEndMeeting v r s)).card
  else 0

/-- Explicit formula for `gridRectCount` in terms of `Nat.card`. -/
lemma gridRectCount_eq {m : ℕ} (v : Fin (m + 1) → ℝ) (r s : ℝ) :
    gridRectCount v r s = if s < Finset.univ.sup' Finset.univ_nonempty v then
      Nat.card {l : Fin (m + 1) // IsLeftEndMeeting v r s l} else 0 := by
  classical
  dsimp only [gridRectCount]
  split_ifs with hs
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rfl

private def IsActiveInterval (m : ℕ) (S : Finset (Fin (m + 1))) (l u : Fin (m + 1)) : Prop :=
  l ≤ u ∧ (∀ i : Fin (m + 1), l ≤ i → i ≤ u → i ∈ S) ∧
    (∀ hl : 0 < l.val, (⟨l.val - 1, by omega⟩ : Fin (m + 1)) ∉ S) ∧
    (∀ hu : u.val < m, (⟨u.val + 1, by omega⟩ : Fin (m + 1)) ∉ S)

private noncomputable def leftEndSet {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1)) :
    Finset (Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun l : Fin (m + 1) ↦
    l.val ≤ i.val - 1 ∧ ∀ q : Fin (m + 1), l.val ≤ q.val → q.val ≤ i.val - 1 → q ∈ S

private lemma leftEndSet_nonempty {m : ℕ} {S : Finset (Fin (m + 1))} {i : Fin (m + 1)}
    (hi : 0 < i.val) (hmem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    (leftEndSet S i).Nonempty := by
  classical
  refine ⟨⟨i.val - 1, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun q h1 h2 ↦ ?_⟩⟩
  change i.val - 1 ≤ q.val at h1
  have hq : q = ⟨i.val - 1, by omega⟩ := Fin.ext (by change q.val = i.val - 1; omega)
  exact hq ▸ hmem

private noncomputable def leftEndOf {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi : 0 < i.val) (hmem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S) : Fin (m + 1) :=
  (leftEndSet S i).min' (leftEndSet_nonempty hi hmem)

private lemma leftEndOf_le {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi : 0 < i.val) (hmem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    leftEndOf S i hi hmem ≤ ⟨i.val - 1, by omega⟩ := by
  classical
  exact Fin.mk_le_mk.mpr
    (Finset.mem_filter.mp (Finset.min'_mem (leftEndSet S i) (leftEndSet_nonempty hi hmem))).2.1

private lemma leftEndOf_isActive {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi_not : i ∉ S) (hi : 0 < i.val) (hmem : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    IsActiveInterval m S (leftEndOf S i hi hmem) ⟨i.val - 1, by omega⟩ := by
  classical
  have hmin : leftEndOf S i hi hmem ∈ leftEndSet S i :=
    Finset.min'_mem (leftEndSet S i) (leftEndSet_nonempty hi hmem)
  obtain ⟨hle, hall⟩ := (Finset.mem_filter.mp hmin).2
  refine ⟨Fin.mk_le_mk.mpr hle, fun q h1 h2 ↦ hall q h1 h2, fun hl hmem' ↦ ?_, fun _ hmem' ↦ ?_⟩
  · have hmemL :
        (⟨(leftEndOf S i hi hmem).val - 1, by omega⟩ : Fin (m + 1)) ∈ leftEndSet S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change (leftEndOf S i hi hmem).val - 1 ≤ i.val - 1; omega,
         fun q h1 h2 ↦ ?_⟩
      change (leftEndOf S i hi hmem).val - 1 ≤ q.val at h1
      by_cases hq : q.val = (leftEndOf S i hi hmem).val - 1
      · have hq_eq : q = ⟨(leftEndOf S i hi hmem).val - 1, by omega⟩ := Fin.ext hq
        exact hq_eq ▸ hmem'
      · exact hall q (by omega) h2
    have hle' := Finset.min'_le (leftEndSet S i) _ hmemL
    change (leftEndOf S i hi hmem).val ≤ (leftEndOf S i hi hmem).val - 1 at hle'
    omega
  · have hprev : (⟨(⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (by change (i.val - 1) + 1 = i.val; omega)
    rw [hprev] at hmem'
    exact hi_not hmem'

private noncomputable def rightEndSet {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1)) :
    Finset (Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun u : Fin (m + 1) ↦
    i.val + 1 ≤ u.val ∧ ∀ q : Fin (m + 1), i.val + 1 ≤ q.val → q.val ≤ u.val → q ∈ S

private lemma rightEndSet_nonempty {m : ℕ} {S : Finset (Fin (m + 1))} {i : Fin (m + 1)}
    (hi : i.val < m) (hmem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    (rightEndSet S i).Nonempty := by
  classical
  refine ⟨⟨i.val + 1, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, fun q h1 h2 ↦ ?_⟩⟩
  change q.val ≤ i.val + 1 at h2
  have hq : q = ⟨i.val + 1, by omega⟩ := Fin.ext (by change q.val = i.val + 1; omega)
  exact hq ▸ hmem

private noncomputable def rightEndOf {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi : i.val < m) (hmem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S) : Fin (m + 1) :=
  (rightEndSet S i).max' (rightEndSet_nonempty hi hmem)

private lemma rightEndOf_ge {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi : i.val < m) (hmem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    ⟨i.val + 1, by omega⟩ ≤ rightEndOf S i hi hmem := by
  classical
  exact Fin.mk_le_mk.mpr
    (Finset.mem_filter.mp (Finset.max'_mem (rightEndSet S i) (rightEndSet_nonempty hi hmem))).2.1

private lemma rightEndOf_isActive {m : ℕ} (S : Finset (Fin (m + 1))) (i : Fin (m + 1))
    (hi_not : i ∉ S) (hi : i.val < m) (hmem : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S) :
    IsActiveInterval m S ⟨i.val + 1, by omega⟩ (rightEndOf S i hi hmem) := by
  classical
  have hmax : rightEndOf S i hi hmem ∈ rightEndSet S i :=
    Finset.max'_mem (rightEndSet S i) (rightEndSet_nonempty hi hmem)
  obtain ⟨hle, hall⟩ := (Finset.mem_filter.mp hmax).2
  refine ⟨Fin.mk_le_mk.mpr hle, fun q h1 h2 ↦ hall q h1 h2, fun _ hmem' ↦ ?_, fun hu hmem' ↦ ?_⟩
  · have hnext : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (by change (i.val + 1) - 1 = i.val; omega)
    rw [hnext] at hmem'
    exact hi_not hmem'
  · have hmemR :
        (⟨(rightEndOf S i hi hmem).val + 1, by omega⟩ : Fin (m + 1)) ∈ rightEndSet S i := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change i.val + 1 ≤ (rightEndOf S i hi hmem).val + 1; omega,
         fun q h1 h2 ↦ ?_⟩
      change q.val ≤ (rightEndOf S i hi hmem).val + 1 at h2
      by_cases hq : q.val = (rightEndOf S i hi hmem).val + 1
      · have hq_eq : q = ⟨(rightEndOf S i hi hmem).val + 1, by omega⟩ := Fin.ext hq
        exact hq_eq ▸ hmem'
      · exact hall q h1 (by omega)
    have hle' := Finset.le_max' (rightEndSet S i) _ hmemR
    change (rightEndOf S i hi hmem).val + 1 ≤ (rightEndOf S i hi hmem).val at hle'
    omega

private noncomputable def minArgOf {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1))
    (l u : Fin (m + 1)) (hlu : l ≤ u) : Fin (m + 1) := by
  classical
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun q ↦ l ≤ q ∧ q ≤ u
  have hne : (I.image σ.symm).Nonempty := ⟨σ.symm l, Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlu⟩, rfl⟩⟩
  exact σ ((I.image σ.symm).min' hne)

private lemma minArgOf_mem_Icc {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1))
    (l u : Fin (m + 1)) (hlu : l ≤ u) :
    l ≤ minArgOf σ l u hlu ∧ minArgOf σ l u hlu ≤ u := by
  classical
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun q ↦ l ≤ q ∧ q ≤ u
  have hne : (I.image σ.symm).Nonempty := ⟨σ.symm l, Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlu⟩, rfl⟩⟩
  have hmem := Finset.min'_mem (I.image σ.symm) hne
  rcases Finset.mem_image.mp hmem with ⟨q, hq, heq⟩
  dsimp only [minArgOf]
  rw [← heq, σ.apply_symm_apply]
  exact (Finset.mem_filter.mp hq).2

private lemma minArgOf_le_of_monotone {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ))
    {l u q : Fin (m + 1)} (hlu : l ≤ u) (hlq : l ≤ q) (hqu : q ≤ u) :
    v (minArgOf σ l u hlu) ≤ v q := by
  classical
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ l ≤ j ∧ j ≤ u
  have hne : (I.image σ.symm).Nonempty := ⟨σ.symm l, Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlu⟩, rfl⟩⟩
  have hqI : σ.symm q ∈ I.image σ.symm :=
    Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlq, hqu⟩, rfl⟩
  have hle : (I.image σ.symm).min' hne ≤ σ.symm q := Finset.min'_le _ _ hqI
  have hmono := hσ hle
  dsimp only [Function.comp_apply] at hmono
  rw [σ.apply_symm_apply] at hmono
  exact hmono

private noncomputable def stepPairOf {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1))
    (S : Finset (Fin (m + 1))) (i : Fin (m + 1)) : Option (Fin (m + 1) × Fin (m + 1)) := by
  classical
  have hi2 := i.isLt
  exact if hL : ∃ hi : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S then
    if hR : ∃ hu : i.val < m, (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S then
      let lL := leftEndOf S i hL.1 hL.2
      let uR := rightEndOf S i hR.1 hR.2
      let idxL := minArgOf σ lL ⟨i.val - 1, by omega⟩ (leftEndOf_le S i hL.1 hL.2)
      let idxR := minArgOf σ ⟨i.val + 1, Nat.succ_lt_succ hR.1⟩ uR (rightEndOf_ge S i hR.1 hR.2)
      if σ.symm idxL < σ.symm idxR then some (idxR, i) else some (idxL, i)
    else none
  else none

private noncomputable def prefixSet {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1)) (k : ℕ) :
    Finset (Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun j : Fin (m + 1) ↦ (σ.symm j).val < k

private lemma prefixSet_zero {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1)) :
    prefixSet σ 0 = ∅ := by
  ext j; simp [prefixSet]

private lemma prefixSet_succ {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1)) {k : ℕ} (hk : k < m + 1) :
    prefixSet σ (k + 1) = insert (σ ⟨k, hk⟩) (prefixSet σ k) := by
  ext j
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
    · exact Or.inr h1
    · left
      have heq : σ.symm j = ⟨k, hk⟩ := Fin.ext h2
      exact (σ.symm_apply_eq.mp heq)
  · rintro (rfl | hlt)
    · simp
    · omega

private lemma apply_notMem_prefixSet {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1))
    {k : ℕ} (hk : k < m + 1) : σ ⟨k, hk⟩ ∉ prefixSet σ k := by
  simp [prefixSet]

private lemma prefixSet_top {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1)) :
    prefixSet σ (m + 1) = Finset.univ := by
  ext j
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact (σ.symm j).isLt

/-- Discrete Elder-rule index pairs produced along a permutation $\sigma$ of $\mathrm{Fin}(m + 1)$,
together with the global minimum-to-maximum pair $(\sigma(0), \sigma(m))$. -/
noncomputable def gridIndexPairs (m : ℕ) (σ : Fin (m + 1) ≃ Fin (m + 1)) :
    List (Fin (m + 1) × Fin (m + 1)) :=
  ((List.finRange (m + 1)).filterMap fun k ↦ stepPairOf σ (prefixSet σ k.val) (σ k)) ++
    [(σ 0, σ (Fin.last m))]

/-- Discrete Elder-rule persistence diagram of $v : \mathrm{Fin}(m + 1) \to \mathbb{R}$
constructed along a permutation $\sigma : \mathrm{Fin}(m + 1) \simeq \mathrm{Fin}(m + 1)$. -/
noncomputable def gridDiagramWithPerm {m : ℕ} (v : Fin (m + 1) → ℝ)
    (σ : Fin (m + 1) ≃ Fin (m + 1)) : LocallyFiniteDiagram :=
  diagramOfPairs v (gridIndexPairs m σ)

/-- Unfolding of `gridDiagramWithPerm` as `diagramOfPairs` over `gridIndexPairs`. -/
lemma gridDiagramWithPerm_eq_diagramOfPairs {m : ℕ} (v : Fin (m + 1) → ℝ)
    (σ : Fin (m + 1) ≃ Fin (m + 1)) :
    gridDiagramWithPerm v σ = diagramOfPairs v (gridIndexPairs m σ) := by rfl

/-- Discrete sublevel persistence diagram of $v : \mathrm{Fin}(m + 1) \to \mathbb{R}$,
defined via Elder-rule pairing along `Tuple.sort v`. -/
noncomputable def gridDiagram {m : ℕ} (v : Fin (m + 1) → ℝ) : LocallyFiniteDiagram :=
  gridDiagramWithPerm v (Tuple.sort v)

/-- Unfolding of `gridDiagram` in terms of `Tuple.sort`. -/
lemma gridDiagram_def {m : ℕ} (v : Fin (m + 1) → ℝ) :
    gridDiagram v = gridDiagramWithPerm v (Tuple.sort v) := by rfl

private noncomputable def activeFinset (m : ℕ) (S : Finset (Fin (m + 1))) :
    Finset (Fin (m + 1) × Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun p ↦ IsActiveInterval m S p.1 p.2

private noncomputable def activeMeetCount {m : ℕ} (v : Fin (m + 1) → ℝ) (r : ℝ)
    (S : Finset (Fin (m + 1))) : ℕ := by
  classical
  exact ((activeFinset m S).filter fun p ↦ ∃ j : Fin (m + 1), p.1 ≤ j ∧ j ≤ p.2 ∧ v j ≤ r).card

private lemma activeInterval_unique_right {m : ℕ} {S : Finset (Fin (m + 1))} {l u₁ u₂ : Fin (m + 1)}
    (h1 : IsActiveInterval m S l u₁) (h2 : IsActiveInterval m S l u₂) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · have hu : u₁.val < m := lt_of_lt_of_le hlt (Fin.le_last u₂)
    have hlt' : u₁.val < u₂.val := hlt
    have hl1 : l.val ≤ u₁.val := h1.1
    exact absurd (h2.2.1 ⟨u₁.val + 1, by omega⟩
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))) (h1.2.2.2 hu)
  · rfl
  · have hu : u₂.val < m := lt_of_lt_of_le hgt (Fin.le_last u₁)
    have hgt' : u₂.val < u₁.val := hgt
    have hl2 : l.val ≤ u₂.val := h2.1
    exact absurd (h1.2.1 ⟨u₂.val + 1, by omega⟩
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))) (h2.2.2.2 hu)

private lemma activeInterval_unique_left {m : ℕ} {S : Finset (Fin (m + 1))} {l₁ l₂ u : Fin (m + 1)}
    (h1 : IsActiveInterval m S l₁ u) (h2 : IsActiveInterval m S l₂ u) : l₁ = l₂ := by
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have hl : 0 < l₂.val := lt_of_le_of_lt (Nat.zero_le l₁.val) hlt
    have hlt' : l₁.val < l₂.val := hlt
    have hu2 : l₂.val ≤ u.val := h2.1
    exact absurd (h1.2.1 ⟨l₂.val - 1, by omega⟩
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))) (h2.2.2.1 hl)
  · rfl
  · have hl : 0 < l₁.val := lt_of_le_of_lt (Nat.zero_le l₂.val) hgt
    have hgt' : l₂.val < l₁.val := hgt
    have hu1 : l₁.val ≤ u.val := h1.1
    exact absurd (h2.2.1 ⟨l₁.val - 1, by omega⟩
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))) (h1.2.2.1 hl)

private lemma fin_le_of_val {n : ℕ} {a b : Fin n} (h : a.val ≤ b.val) : a ≤ b := h

private lemma card_filter_erase_eq {α : Type*} [DecidableEq α] (A : Finset α) (P : α → Prop)
    [DecidablePred P] {x : α} (hx : x ∈ A) :
    ((A.erase x).filter P).card + (if P x then 1 else 0) = (A.filter P).card := by
  rw [Finset.filter_erase]
  by_cases hpx : P x
  · simp [hpx, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx, hpx⟩)]
  · simp [hpx]

private lemma isActiveInterval_of_insert_disjoint {m : ℕ} {S : Finset (Fin (m + 1))}
    {i l u : Fin (m + 1)} (hact : IsActiveInterval m (insert i S) l u)
    (hni : ¬ (l ≤ i ∧ i ≤ u)) : IsActiveInterval m S l u :=
  ⟨hact.1, fun q hq1 hq2 ↦ (Finset.mem_insert.mp (hact.2.1 q hq1 hq2)).resolve_left
    fun h ↦ hni (h ▸ ⟨hq1, hq2⟩),
   fun hl hmem ↦ hact.2.2.1 hl (Finset.mem_insert_of_mem hmem),
   fun hu hmem ↦ hact.2.2.2 hu (Finset.mem_insert_of_mem hmem)⟩

private lemma split_left_of_insert {m : ℕ} {S : Finset (Fin (m + 1))} {i l u : Fin (m + 1)}
    (hi_not : i ∉ S) (hi_pos : 0 < i.val) (hL : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S)
    (hact : IsActiveInterval m (insert i S) l u) (hli : l ≤ i) (hiu : i ≤ u) :
    l.val < i.val ∧ IsActiveInterval m S l ⟨i.val - 1, by omega⟩ := by
  have hl_lt : l.val < i.val := lt_of_le_of_ne hli fun heq ↦
    (Fin.ext heq ▸ hact).2.2.1 hi_pos (Finset.mem_insert_of_mem hL)
  have hiu' : i.val ≤ u.val := hiu
  refine ⟨hl_lt, fin_le_of_val (by dsimp only; omega), fun q hq1 hq2 ↦ ?_,
    fun hl hmem ↦ hact.2.2.1 hl (Finset.mem_insert_of_mem hmem), fun _ hmem ↦ ?_⟩
  · have hq2_val : q.val ≤ i.val - 1 := hq2
    exact (Finset.mem_insert.mp (hact.2.1 q hq1 (fin_le_of_val (by omega)))).resolve_left
      fun heq ↦ by have : q.val = i.val := congrArg Fin.val heq; omega
  · have hprev : (⟨(⟨i.val - 1, by omega⟩ : Fin (m + 1)).val + 1, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    exact hi_not (hprev ▸ hmem)

private lemma split_right_of_insert {m : ℕ} {S : Finset (Fin (m + 1))} {i l u : Fin (m + 1)}
    (hi_not : i ∉ S) (hu_lt : i.val < m) (hR : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S)
    (hact : IsActiveInterval m (insert i S) l u) (hli : l ≤ i) (hiu : i ≤ u) :
    i.val < u.val ∧ IsActiveInterval m S ⟨i.val + 1, by omega⟩ u := by
  have hi_lt : i.val < u.val := lt_of_le_of_ne hiu fun heq ↦
    (Fin.ext heq.symm ▸ hact).2.2.2 hu_lt (Finset.mem_insert_of_mem hR)
  have hli' : l.val ≤ i.val := hli
  refine ⟨hi_lt, fin_le_of_val (by dsimp only; omega), fun q hq1 hq2 ↦ ?_, fun _ hmem ↦ ?_,
    fun hu hmem ↦ hact.2.2.2 hu (Finset.mem_insert_of_mem hmem)⟩
  · have hq1_val : i.val + 1 ≤ q.val := hq1
    exact (Finset.mem_insert.mp (hact.2.1 q (fin_le_of_val (by omega)) hq2)).resolve_left
      fun heq ↦ by have : q.val = i.val := congrArg Fin.val heq; omega
  · have hnext : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    exact hi_not (hnext ▸ hmem)

private lemma eq_of_insert_no_left {m : ℕ} {S : Finset (Fin (m + 1))} {i l u : Fin (m + 1)}
    (hL : ¬ ∃ hi : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S)
    (hact : IsActiveInterval m (insert i S) l u) (hli : l ≤ i) (hiu : i ≤ u) : l = i := by
  rcases lt_or_eq_of_le hli with hlt | heq
  · exfalso
    have hl : 0 < i.val := lt_of_le_of_lt (Nat.zero_le l.val) hlt
    have hlt' : l.val < i.val := hlt
    have hiu' : i.val ≤ u.val := hiu
    rcases Finset.mem_insert.mp (hact.2.1 ⟨i.val - 1, by omega⟩
      (fin_le_of_val (by dsimp only; omega)) (fin_le_of_val (by dsimp only; omega)))
      with heq | hmemS
    · have : i.val - 1 = i.val := congrArg Fin.val heq; omega
    · exact hL ⟨hl, hmemS⟩
  · exact heq

private lemma eq_of_insert_no_right {m : ℕ} {S : Finset (Fin (m + 1))} {i l u : Fin (m + 1)}
    (hR : ¬ ∃ hu : i.val < m, (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S)
    (hact : IsActiveInterval m (insert i S) l u) (hli : l ≤ i) (hiu : i ≤ u) : u = i := by
  rcases lt_or_eq_of_le hiu with hlt | heq
  · exfalso
    have hu : i.val < m := lt_of_lt_of_le hlt (Fin.le_last u)
    have hlt' : i.val < u.val := hlt
    have hli' : l.val ≤ i.val := hli
    rcases Finset.mem_insert.mp (hact.2.1 ⟨i.val + 1, by omega⟩
      (fin_le_of_val (by dsimp only; omega)) (fin_le_of_val (by dsimp only; omega)))
      with heq | hmemS
    · have : i.val + 1 = i.val := congrArg Fin.val heq; omega
    · exact hR ⟨hu, hmemS⟩
  · exact heq.symm

private lemma isActiveInterval_insert_of_disjoint {m : ℕ} {S : Finset (Fin (m + 1))}
    {i l u : Fin (m + 1)} (hact : IsActiveInterval m S l u)
    (hprev : ∀ hl : 0 < l.val, (⟨l.val - 1, by omega⟩ : Fin (m + 1)) ≠ i)
    (hnext : ∀ hu : u.val < m, (⟨u.val + 1, by omega⟩ : Fin (m + 1)) ≠ i) :
    IsActiveInterval m (insert i S) l u :=
  ⟨hact.1, fun q hq1 hq2 ↦ Finset.mem_insert_of_mem (hact.2.1 q hq1 hq2),
   fun hl hmem ↦ (Finset.mem_insert.mp hmem).elim (hprev hl) (hact.2.2.1 hl),
   fun hu hmem ↦ (Finset.mem_insert.mp hmem).elim (hnext hu) (hact.2.2.2 hu)⟩

private lemma activeMeetCount_insert_of_gt {m : ℕ} (v : Fin (m + 1) → ℝ)
    (σ : Fin (m + 1) ≃ Fin (m + 1)) (hσ : Monotone (v ∘ σ))
    {S : Finset (Fin (m + 1))} {i : Fin (m + 1)} (hi_not : i ∉ S)
    {r : ℝ} (hri : r < v i) :
    activeMeetCount v r (insert i S) +
      (match stepPairOf σ S i with
       | some p => if v p.1 ≤ r then 1 else 0
       | none => 0) = activeMeetCount v r S := by
  classical
  have hi2 := i.isLt
  let P : Fin (m + 1) × Fin (m + 1) → Prop :=
    fun p ↦ ∃ j : Fin (m + 1), p.1 ≤ j ∧ j ≤ p.2 ∧ v j ≤ r
  change ((activeFinset m (insert i S)).filter P).card +
      (match stepPairOf σ S i with
       | some p => if v p.1 ≤ r then 1 else 0
       | none => 0) = ((activeFinset m S).filter P).card
  have hP_insert : ∀ l u : Fin (m + 1), P (l, u) ↔
      ∃ j : Fin (m + 1), l ≤ j ∧ j ≤ u ∧ j ≠ i ∧ v j ≤ r := fun l u ↦
    ⟨fun ⟨j, h1, h2, hj⟩ ↦ ⟨j, h1, h2, fun hji ↦ by subst j; linarith, hj⟩,
     fun ⟨j, h1, h2, _, hj⟩ ↦ ⟨j, h1, h2, hj⟩⟩
  dsimp only [stepPairOf]
  by_cases hL : ∃ hi : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∈ S
  · rw [dite_eq_left hL]
    have hi_pos : 0 < i.val := hL.1
    obtain ⟨lL, hlL_eq⟩ : ∃ x, x = leftEndOf S i hL.1 hL.2 := ⟨_, rfl⟩
    obtain ⟨iPrev, hiPrev_eq⟩ : ∃ x : Fin (m + 1), x = ⟨i.val - 1, by omega⟩ := ⟨_, rfl⟩
    have hiPrev : iPrev.val = i.val - 1 := by rw [hiPrev_eq]
    have hactL : IsActiveInterval m S lL iPrev := by
      rw [hlL_eq, hiPrev_eq]; exact leftEndOf_isActive S i hi_not hL.1 hL.2
    have hlL_le : lL.val ≤ iPrev.val := hactL.1
    have hmem_L : (lL, iPrev) ∈ activeFinset m S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactL⟩
    by_cases hR : ∃ hu : i.val < m, (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S
    · rw [dite_eq_left hR]
      have hu_lt : i.val < m := hR.1
      obtain ⟨uR, huR_eq⟩ : ∃ x, x = rightEndOf S i hR.1 hR.2 := ⟨_, rfl⟩
      obtain ⟨iNext, hiNext_eq⟩ :
          ∃ x : Fin (m + 1), x = ⟨i.val + 1, Nat.succ_lt_succ hu_lt⟩ := ⟨_, rfl⟩
      have hiNext : iNext.val = i.val + 1 := by rw [hiNext_eq]
      have hactR : IsActiveInterval m S iNext uR := by
        rw [huR_eq, hiNext_eq]; exact rightEndOf_isActive S i hi_not hR.1 hR.2
      have huR_ge : iNext.val ≤ uR.val := hactR.1
      have hactLU : IsActiveInterval m (insert i S) lL uR := by
        refine ⟨fin_le_of_val (by omega), fun q h1 h2 ↦ ?_, fun hl hmem ↦ ?_, fun hu hmem ↦ ?_⟩
        · rcases lt_trichotomy q i with hlt | heq | hgt
          · have hlt' : q.val < i.val := hlt
            exact Finset.mem_insert_of_mem (hactL.2.1 q h1 (fin_le_of_val (by omega)))
          · exact heq ▸ Finset.mem_insert_self i S
          · have hgt' : i.val < q.val := hgt
            exact Finset.mem_insert_of_mem (hactR.2.1 q (fin_le_of_val (by omega)) h2)
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : lL.val - 1 = i.val := congrArg Fin.val h; omega) (hactL.2.2.1 hl)
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : uR.val + 1 = i.val := congrArg Fin.val h; omega) (hactR.2.2.2 hu)
      have hset : activeFinset m (insert i S) =
          insert (lL, uR) (((activeFinset m S).erase (lL, iPrev)).erase (iNext, uR)) := by
        ext ⟨l, u⟩
        simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · intro hact
          by_cases hi_in : l ≤ i ∧ i ≤ u
          · have h1 := (split_left_of_insert hi_not hi_pos hL.2 hact hi_in.1 hi_in.2).2
            have h2 := (split_right_of_insert hi_not hu_lt hR.2 hact hi_in.1 hi_in.2).2
            rw [← hiPrev_eq] at h1; rw [← hiNext_eq] at h2
            exact Or.inl ⟨activeInterval_unique_left h1 hactL, activeInterval_unique_right h2 hactR⟩
          · refine Or.inr ⟨fun ⟨hl_eq, _⟩ ↦ ?_, fun ⟨_, hu_eq⟩ ↦ ?_,
              isActiveInterval_of_insert_disjoint hact hi_in⟩
            · rw [hl_eq] at hact
              exact hact.2.2.1 (by omega)
                (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega))))
            · rw [hu_eq] at hact
              exact hact.2.2.2 (by omega)
                (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega))))
        · rintro (⟨rfl, rfl⟩ | ⟨hne2, hne1, hact⟩)
          · exact hactLU
          · exact isActiveInterval_insert_of_disjoint hact
              (fun _ heq ↦ hne2 (by
                have hval : l.val - 1 = i.val := congrArg Fin.val heq
                have hl_eq : l = iNext := Fin.ext (by omega)
                subst hl_eq; exact ⟨rfl, activeInterval_unique_right hact hactR⟩))
              (fun _ heq ↦ hne1 (by
                have hval : u.val + 1 = i.val := congrArg Fin.val heq
                have hu_eq : u = iPrev := Fin.ext (by omega)
                subst hu_eq; exact ⟨activeInterval_unique_left hact hactL, rfl⟩))
      have hPLU : P (lL, uR) ↔ P (lL, iPrev) ∨ P (iNext, uR) := by
        rw [hP_insert]; dsimp only [P]
        refine ⟨fun ⟨j, hj1, hj2, hne, hjr⟩ ↦ ?_, fun h ↦ h.elim ?_ ?_⟩
        · rcases lt_or_gt_of_ne (fun h : j.val = i.val ↦ hne (Fin.ext h)) with hlt | hgt
          · exact Or.inl ⟨j, hj1, fin_le_of_val (by omega), hjr⟩
          · exact Or.inr ⟨j, fin_le_of_val (by omega), hj2, hjr⟩
        · exact fun ⟨j, hj1, hj2, hjr⟩ ↦
            ⟨j, hj1, fin_le_of_val (by have : j.val ≤ iPrev.val := hj2; omega),
              fun h ↦ by have : j.val ≤ iPrev.val := hj2; have := congrArg Fin.val h; omega, hjr⟩
        · exact fun ⟨j, hj1, hj2, hjr⟩ ↦
            ⟨j, fin_le_of_val (by have : iNext.val ≤ j.val := hj1; omega), hj2,
              fun h ↦ by have : iNext.val ≤ j.val := hj1; have := congrArg Fin.val h; omega, hjr⟩
      have hpair_ne : (iNext, uR) ≠ (lL, iPrev) := fun h ↦ by
        have : iNext.val = lL.val := congrArg (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.val) h
        omega
      have hmem_R : (iNext, uR) ∈ (activeFinset m S).erase (lL, iPrev) :=
        Finset.mem_erase.mpr ⟨hpair_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactR⟩⟩
      have hnot_LU : (lL, uR) ∉ ((activeFinset m S).erase (lL, iPrev)).erase (iNext, uR) := by
        intro hmem
        have hact' :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))).2
        have : iPrev.val = uR.val := congrArg Fin.val (activeInterval_unique_right hactL hact')
        omega
      let idxL := minArgOf σ lL iPrev (fin_le_of_val hlL_le)
      let idxR := minArgOf σ iNext uR (fin_le_of_val huR_ge)
      have hPL : P (lL, iPrev) ↔ v idxL ≤ r :=
        ⟨fun ⟨j, hj1, hj2, hjr⟩ ↦
          (minArgOf_le_of_monotone hσ (fin_le_of_val hlL_le) hj1 hj2).trans hjr,
         fun hidx ↦ ⟨idxL, (minArgOf_mem_Icc σ lL iPrev _).1,
           (minArgOf_mem_Icc σ lL iPrev _).2, hidx⟩⟩
      have hPR : P (iNext, uR) ↔ v idxR ≤ r :=
        ⟨fun ⟨j, hj1, hj2, hjr⟩ ↦
          (minArgOf_le_of_monotone hσ (fin_le_of_val huR_ge) hj1 hj2).trans hjr,
         fun hidx ↦ ⟨idxR, (minArgOf_mem_Icc σ iNext uR _).1,
           (minArgOf_mem_Icc σ iNext uR _).2, hidx⟩⟩
      have hc1 := card_filter_erase_eq (activeFinset m S) P hmem_L
      have hc2 := card_filter_erase_eq ((activeFinset m S).erase (lL, iPrev)) P hmem_R
      have hnot_LU_filt :
          (lL, uR) ∉ (((activeFinset m S).erase (lL, iPrev)).erase (iNext, uR)).filter P :=
        fun h ↦ hnot_LU (Finset.mem_of_mem_filter _ h)
      have hmatch_eq :
          (match (if σ.symm idxL < σ.symm idxR then some (idxR, i) else some (idxL, i)) with
           | some p => if v p.1 ≤ r then 1 else 0
           | none => 0) = if v idxL ≤ r ∧ v idxR ≤ r then 1 else 0 := by
        by_cases hord : σ.symm idxL < σ.symm idxR
        · have hmono : v idxL ≤ v idxR := by simpa using hσ hord.le
          by_cases hvr : v idxR ≤ r
          · simp [hord, hvr, hmono.trans hvr]
          · simp [hord, hvr]
        · have hmono : v idxR ≤ v idxL := by simpa using hσ (not_lt.mp hord)
          by_cases hvl : v idxL ≤ r
          · simp [hord, hvl, hmono.trans hvl]
          · simp [hord, hvl]
      have h_idxL : minArgOf σ (leftEndOf S i hL.1 hL.2) ⟨i.val - 1, by omega⟩
          (leftEndOf_le S i hL.1 hL.2) = idxL := by
        dsimp only [idxL]; congr 1; exacts [hlL_eq.symm, hiPrev_eq.symm]
      have h_idxR : minArgOf σ ⟨i.val + 1, by omega⟩ (rightEndOf S i hR.1 hR.2)
          (rightEndOf_ge S i hR.1 hR.2) = idxR := by
        dsimp only [idxR]; congr 1; exacts [hiNext_eq.symm, huR_eq.symm]
      rw [h_idxL, h_idxR, hmatch_eq, hset, Finset.filter_insert]
      by_cases hp1 : P (lL, iPrev) <;> by_cases hp2 : P (iNext, uR)
      · rw [ite_eq_left (hPLU.mpr (Or.inl hp1)), Finset.card_insert_of_notMem hnot_LU_filt,
          ite_eq_left ⟨hPL.mp hp1, hPR.mp hp2⟩]
        simp only [hp1, hp2, ↓reduceIte] at hc1 hc2; omega
      · rw [ite_eq_left (hPLU.mpr (Or.inl hp1)), Finset.card_insert_of_notMem hnot_LU_filt,
          ite_eq_right (fun h ↦ hp2 (hPR.mpr h.2))]
        simp only [hp1, hp2, ↓reduceIte] at hc1 hc2; omega
      · rw [ite_eq_left (hPLU.mpr (Or.inr hp2)), Finset.card_insert_of_notMem hnot_LU_filt,
          ite_eq_right (fun h ↦ hp1 (hPL.mpr h.1))]
        simp only [hp1, hp2, ↓reduceIte] at hc1 hc2; omega
      · rw [ite_eq_right (fun h ↦ (hPLU.mp h).elim hp1 hp2),
          ite_eq_right (fun h ↦ hp1 (hPL.mpr h.1))]
        simp only [hp1, hp2, ↓reduceIte] at hc1 hc2; omega
    · rw [dite_eq_right hR]
      have hactLi : IsActiveInterval m (insert i S) lL i := by
        refine ⟨fin_le_of_val (by omega), fun q h1 h2 ↦ ?_, fun hl hmem ↦ ?_, fun hu hmem ↦ ?_⟩
        · rcases lt_or_eq_of_le h2 with hlt | heq
          · have hlt' : q.val < i.val := hlt
            exact Finset.mem_insert_of_mem (hactL.2.1 q h1 (fin_le_of_val (by omega)))
          · exact heq.symm ▸ Finset.mem_insert_self i S
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : lL.val - 1 = i.val := congrArg Fin.val h; omega) (hactL.2.2.1 hl)
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : i.val + 1 = i.val := congrArg Fin.val h; omega)
            (fun hmemS ↦ hR ⟨hu, hmemS⟩)
      have hset : activeFinset m (insert i S) =
          insert (lL, i) ((activeFinset m S).erase (lL, iPrev)) := by
        ext ⟨l, u⟩
        simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · intro hact
          by_cases hi_in : l ≤ i ∧ i ≤ u
          · have hu_eq := eq_of_insert_no_right hR hact hi_in.1 hi_in.2
            have h1 := (split_left_of_insert hi_not hi_pos hL.2 hact hi_in.1 hi_in.2).2
            rw [← hiPrev_eq] at h1
            exact Or.inl ⟨activeInterval_unique_left h1 hactL, hu_eq⟩
          · refine Or.inr ⟨fun ⟨_, hu_eq⟩ ↦ ?_, isActiveInterval_of_insert_disjoint hact hi_in⟩
            rw [hu_eq] at hact
            exact hact.2.2.2 (by omega)
              (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega))))
        · rintro (⟨rfl, hu_eq⟩ | ⟨hne, hact⟩)
          · exact hu_eq.symm ▸ hactLi
          · exact isActiveInterval_insert_of_disjoint hact
              (fun _ heq ↦ by
                have hval : l.val - 1 = i.val := congrArg Fin.val heq
                have := l.isLt
                have hl_i : l = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact hR ⟨by omega, hl_i ▸ hact.2.1 l le_rfl hact.1⟩)
              (fun _ heq ↦ hne (by
                have hval : u.val + 1 = i.val := congrArg Fin.val heq
                have hu_eq : u = iPrev := Fin.ext (by omega)
                subst hu_eq; exact ⟨activeInterval_unique_left hact hactL, rfl⟩))
      have hP_eq : P (lL, i) ↔ P (lL, iPrev) := by
        rw [hP_insert]; dsimp only [P]
        exact ⟨fun ⟨j, hj1, hj2, hne, hjr⟩ ↦ ⟨j, hj1, fin_le_of_val (by
            have : j.val ≤ i.val := hj2
            have : j.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega), hjr⟩,
          fun ⟨j, hj1, hj2, hjr⟩ ↦
            ⟨j, hj1, fin_le_of_val (by have : j.val ≤ iPrev.val := hj2; omega),
              fun h ↦ by have : j.val ≤ iPrev.val := hj2; have := congrArg Fin.val h; omega, hjr⟩⟩
      have hnot_Li_filt : (lL, i) ∉ ((activeFinset m S).erase (lL, iPrev)).filter P := fun h ↦ by
        have hact' :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ h))).2
        have : iPrev.val = i.val := congrArg Fin.val (activeInterval_unique_right hactL hact')
        omega
      have hc1 := card_filter_erase_eq (activeFinset m S) P hmem_L
      rw [hset, Finset.filter_insert, add_zero]
      by_cases hp : P (lL, iPrev)
      · rw [ite_eq_left (hP_eq.mpr hp), Finset.card_insert_of_notMem hnot_Li_filt]
        simpa [hp] using hc1
      · rw [ite_eq_right (mt hP_eq.mp hp)]
        simpa [hp] using hc1
  · rw [dite_eq_right hL]
    by_cases hR : ∃ hu : i.val < m, (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ∈ S
    · have hu_lt : i.val < m := hR.1
      obtain ⟨uR, huR_eq⟩ : ∃ x, x = rightEndOf S i hR.1 hR.2 := ⟨_, rfl⟩
      obtain ⟨iNext, hiNext_eq⟩ :
          ∃ x : Fin (m + 1), x = ⟨i.val + 1, Nat.succ_lt_succ hu_lt⟩ := ⟨_, rfl⟩
      have hiNext : iNext.val = i.val + 1 := by rw [hiNext_eq]
      have hactR : IsActiveInterval m S iNext uR := by
        rw [huR_eq, hiNext_eq]; exact rightEndOf_isActive S i hi_not hR.1 hR.2
      have huR_ge : iNext.val ≤ uR.val := hactR.1
      have hactiR : IsActiveInterval m (insert i S) i uR := by
        refine ⟨fin_le_of_val (by omega), fun q h1 h2 ↦ ?_, fun hl hmem ↦ ?_, fun hu hmem ↦ ?_⟩
        · rcases lt_or_eq_of_le h1 with hlt | heq
          · have hlt' : i.val < q.val := hlt
            exact Finset.mem_insert_of_mem (hactR.2.1 q (fin_le_of_val (by omega)) h2)
          · exact heq ▸ Finset.mem_insert_self i S
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : i.val - 1 = i.val := congrArg Fin.val h; omega)
            (fun hmemS ↦ hL ⟨hl, hmemS⟩)
        · exact (Finset.mem_insert.mp hmem).elim
            (fun h ↦ by have : uR.val + 1 = i.val := congrArg Fin.val h; omega) (hactR.2.2.2 hu)
      have hset : activeFinset m (insert i S) =
          insert (i, uR) ((activeFinset m S).erase (iNext, uR)) := by
        ext ⟨l, u⟩
        simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · intro hact
          by_cases hi_in : l ≤ i ∧ i ≤ u
          · have hl_eq := eq_of_insert_no_left hL hact hi_in.1 hi_in.2
            have h2 := (split_right_of_insert hi_not hu_lt hR.2 hact hi_in.1 hi_in.2).2
            rw [← hiNext_eq] at h2
            exact Or.inl ⟨hl_eq, activeInterval_unique_right h2 hactR⟩
          · refine Or.inr ⟨fun ⟨hl_eq, _⟩ ↦ ?_, isActiveInterval_of_insert_disjoint hact hi_in⟩
            rw [hl_eq] at hact
            exact hact.2.2.1 (by omega)
              (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega))))
        · rintro (⟨hl_eq, rfl⟩ | ⟨hne, hact⟩)
          · exact hl_eq.symm ▸ hactiR
          · exact isActiveInterval_insert_of_disjoint hact
              (fun _ heq ↦ hne (by
                have hval : l.val - 1 = i.val := congrArg Fin.val heq
                have hl_eq : l = iNext := Fin.ext (by omega)
                subst hl_eq; exact ⟨rfl, activeInterval_unique_right hact hactR⟩))
              (fun _ heq ↦ by
                have hval : u.val + 1 = i.val := congrArg Fin.val heq
                have hu_i : u = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                exact hL ⟨by omega, hu_i ▸ hact.2.1 u hact.1 le_rfl⟩)
      have hP_eq : P (i, uR) ↔ P (iNext, uR) := by
        rw [hP_insert]; dsimp only [P]
        exact ⟨fun ⟨j, hj1, hj2, hne, hjr⟩ ↦ ⟨j, fin_le_of_val (by
            have : i.val ≤ j.val := hj1
            have : j.val ≠ i.val := fun h ↦ hne (Fin.ext h); omega), hj2, hjr⟩,
          fun ⟨j, hj1, hj2, hjr⟩ ↦
            ⟨j, fin_le_of_val (by have : iNext.val ≤ j.val := hj1; omega), hj2,
              fun h ↦ by have : iNext.val ≤ j.val := hj1; have := congrArg Fin.val h; omega, hjr⟩⟩
      have hmem_R : (iNext, uR) ∈ activeFinset m S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactR⟩
      have hnot_iR_filt : (i, uR) ∉ ((activeFinset m S).erase (iNext, uR)).filter P := fun h ↦ by
        have hact' :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ h))).2
        have : iNext.val = i.val := congrArg Fin.val (activeInterval_unique_left hactR hact')
        omega
      have hcR := card_filter_erase_eq (activeFinset m S) P hmem_R
      rw [hset, Finset.filter_insert, add_zero]
      by_cases hp : P (iNext, uR)
      · rw [ite_eq_left (hP_eq.mpr hp), Finset.card_insert_of_notMem hnot_iR_filt]
        simpa [hp] using hcR
      · rw [ite_eq_right (mt hP_eq.mp hp)]
        simpa [hp] using hcR
    · have hact_ii : IsActiveInterval m (insert i S) i i :=
        ⟨le_rfl, fun q h1 h2 ↦ le_antisymm h2 h1 ▸ Finset.mem_insert_self i S,
         fun hl hmem ↦ (Finset.mem_insert.mp hmem).elim
           (fun h ↦ by have : i.val - 1 = i.val := congrArg Fin.val h; omega)
           (fun hmemS ↦ hL ⟨hl, hmemS⟩),
         fun hu hmem ↦ (Finset.mem_insert.mp hmem).elim
           (fun h ↦ by have : i.val + 1 = i.val := congrArg Fin.val h; omega)
           (fun hmemS ↦ hR ⟨hu, hmemS⟩)⟩
      have hset : activeFinset m (insert i S) = insert (i, i) (activeFinset m S) := by
        ext ⟨l, u⟩
        simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Prod.mk.injEq]
        refine ⟨fun hact ↦ ?_,
          fun h ↦ h.elim (fun ⟨hl_eq, hu_eq⟩ ↦ hl_eq.symm ▸ hu_eq.symm ▸ hact_ii) fun hact ↦ ?_⟩
        · by_cases hi_in : l ≤ i ∧ i ≤ u
          · exact Or.inl ⟨eq_of_insert_no_left hL hact hi_in.1 hi_in.2,
              eq_of_insert_no_right hR hact hi_in.1 hi_in.2⟩
          · exact Or.inr (isActiveInterval_of_insert_disjoint hact hi_in)
        · exact isActiveInterval_insert_of_disjoint hact
            (fun _ heq ↦ by
              have hval : l.val - 1 = i.val := congrArg Fin.val heq
              have := l.isLt
              have hl_i : l = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact hR ⟨by omega, hl_i ▸ hact.2.1 l le_rfl hact.1⟩)
            (fun _ heq ↦ by
              have hval : u.val + 1 = i.val := congrArg Fin.val heq
              have hu_i : u = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact hL ⟨by omega, hu_i ▸ hact.2.1 u hact.1 le_rfl⟩)
      have hnot_Pii : ¬ P (i, i) := fun ⟨j, hj1, hj2, hjr⟩ ↦ by
        have := le_antisymm hj2 hj1; subst j; linarith
      rw [hset, Finset.filter_insert, ite_eq_right hnot_Pii, add_zero]

private lemma apply_zero_eq_inf' {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ)) :
    v (σ 0) = Finset.univ.inf' Finset.univ_nonempty v := by
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ ?_) (Finset.inf'_le _ (Finset.mem_univ _))
  simpa using hσ (Fin.zero_le (σ.symm j))

private lemma apply_last_eq_sup' {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ)) :
    v (σ (Fin.last m)) = Finset.univ.sup' Finset.univ_nonempty v := by
  refine le_antisymm (Finset.le_sup' _ (Finset.mem_univ _)) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  simpa using hσ (Fin.le_last (σ.symm j))

private lemma stepPairOf_snd {m : ℕ} (σ : Fin (m + 1) ≃ Fin (m + 1))
    (S : Finset (Fin (m + 1))) (i : Fin (m + 1)) {p : Fin (m + 1) × Fin (m + 1)}
    (hp : stepPairOf σ S i = some p) : p.2 = i := by
  dsimp only [stepPairOf] at hp
  split_ifs at hp <;> simp_all [Prod.ext_iff]

private def optContrib {β : Type*} (P : β → Bool) : Option β → ℕ
  | some b => if P b then 1 else 0
  | none => 0

private lemma filter_filterMap_length {α β : Type*} (L : List α) (f : α → Option β)
    (P : β → Bool) :
    ((L.filterMap f).filter P).length = (L.map fun a ↦ optContrib P (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hf : f a with
    | none => simp [List.filterMap, hf, optContrib, ih]
    | some b => cases hP : P b <;> simp [List.filterMap, hf, optContrib, hP, ih, Nat.add_comm]

private lemma filter_filterMap_finRange_length {n : ℕ} {β : Type*}
    (f : Fin n → Option β) (P : β → Bool) :
    (((List.finRange n).filterMap f).filter P).length =
      ∑ k ∈ Finset.range n, if hk : k < n then optContrib P (f ⟨k, hk⟩) else 0 := by
  rw [filter_filterMap_length, ← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange, Finset.sum_fin_eq_sum_range]

private lemma downward_closed_eq_filter_lt {n : ℕ} (A : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ A → a ∈ A) :
    A = Finset.univ.filter fun k : Fin n ↦ k.val < A.card := by
  have hcard_le : A.card ≤ n := (A.card_le_univ).trans (by simp)
  let B : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val < A.card
  have hB_card : B.card = A.card := by
    have hB_eq : B = Finset.univ.map ⟨fun i : Fin A.card ↦ ⟨i.val, i.isLt.trans_le hcard_le⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext k
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [hB_eq, Finset.card_map, Finset.card_fin]
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) hB_card.le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hge
  have hsub : B ⊆ A.erase a := fun b hb ↦ by
    have hb_lt : b.val < A.card := (Finset.mem_filter.mp hb).2
    exact Finset.mem_erase.mpr
      ⟨fun hba ↦ by subst hba; omega, hdown b a (fin_le_of_val (by omega)) ha⟩
  have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)
  omega

private lemma activeMeetCount_univ {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ)) (r : ℝ) :
    activeMeetCount v r Finset.univ = if v (σ 0) ≤ r then 1 else 0 := by
  classical
  have huniv : activeFinset m Finset.univ = {(0, Fin.last m)} := by
    ext ⟨l, u⟩
    simp only [activeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, hl, hu⟩
      refine ⟨Fin.ext (Nat.eq_zero_of_not_pos fun h ↦ hl h (Finset.mem_univ _)),
        Fin.ext (by
          simp only [Fin.val_last]; have := u.isLt; by_contra h
          exact hu (by omega) (Finset.mem_univ _))⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Fin.zero_le _, fun _ _ _ ↦ Finset.mem_univ _,
        fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ by simp [Fin.val_last] at h⟩
  dsimp only [activeMeetCount]
  rw [huniv, Finset.filter_singleton]
  have hex : (∃ j : Fin (m + 1), (0 : Fin (m + 1)) ≤ j ∧ j ≤ Fin.last m ∧ v j ≤ r) ↔
      v (σ 0) ≤ r :=
    ⟨fun ⟨j, _, _, hj⟩ ↦ by
      rw [apply_zero_eq_inf' hσ]; exact (Finset.inf'_le _ (Finset.mem_univ j)).trans hj,
     fun h0 ↦ ⟨σ 0, Fin.zero_le _, Fin.le_last _, h0⟩⟩
  by_cases h0 : v (σ 0) ≤ r
  · rw [ite_eq_left (hex.mpr h0), ite_eq_left h0]; rfl
  · rw [ite_eq_right (mt hex.mp h0), ite_eq_right h0]; rfl

private lemma activeMeetCount_sublevel {m : ℕ} (v : Fin (m + 1) → ℝ) (r s : ℝ) :
    activeMeetCount v r (Finset.univ.filter fun j : Fin (m + 1) ↦ v j ≤ s) =
      Nat.card {l : Fin (m + 1) // IsLeftEndMeeting v r s l} := by
  classical
  let Sub : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ v j ≤ s
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only [activeMeetCount]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun ⟨l, u⟩ hp ↦ ?_)
      (fun ⟨l₁, u₁⟩ hp₁ ⟨l₂, u₂⟩ hp₂ h ↦ ?_) (fun l hl ↦ ?_)
  · obtain ⟨hact, j, hj1, hj2, hjr⟩ := Finset.mem_filter.mp hp
    have hact' := (Finset.mem_filter.mp hact).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hl ↦ ?_,
      j, hj1, fun k hk1 hk2 ↦ (Finset.mem_filter.mp (hact'.2.1 k hk1 (hk2.trans hj2))).2, hjr⟩
    have hnot := hact'.2.2.1 hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot
  · dsimp only at h; subst h
    exact Prod.ext rfl (activeInterval_unique_right
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2)
  · obtain ⟨hl_prev, j, hj1, hjs, hjr⟩ := (Finset.mem_filter.mp hl).2
    let U : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun u ↦ l ≤ u ∧ ∀ q, l ≤ q → q ≤ u → q ∈ Sub
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1,
      fun q hq1 hq2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs q hq1 hq2⟩⟩
    let u := U.max' ⟨j, hjU⟩
    obtain ⟨hlu, hall⟩ := (Finset.mem_filter.mp (Finset.max'_mem U ⟨j, hjU⟩)).2
    have hact : IsActiveInterval m Sub l u := by
      refine ⟨hlu, hall, fun hpos hmem ↦ not_lt_of_ge (Finset.mem_filter.mp hmem).2 (hl_prev hpos),
        fun hu hmem ↦ ?_⟩
      have hlu_val : l.val ≤ u.val := hlu
      have hmemU : (⟨u.val + 1, by omega⟩ : Fin (m + 1)) ∈ U := by
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fin_le_of_val (by dsimp only; omega), fun q hq1 hq2 ↦ ?_⟩
        rcases lt_or_eq_of_le (show q.val ≤ u.val + 1 from hq2) with hlt | heq
        · exact hall q hq1 (fin_le_of_val (by omega))
        · exact (show q = ⟨u.val + 1, by omega⟩ from Fin.ext heq) ▸ hmem
      have hle' : u.val + 1 ≤ u.val := Finset.le_max' U _ hmemU
      omega
    exact ⟨(l, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩,
      j, hj1, Finset.le_max' U _ hjU, hjr⟩, rfl⟩

/-! ### Rectangle-count characterization, permutation independence, and concatenation -/

/-- Rectangle count of `gridDiagramWithPerm v σ` along any permutation `σ` sorting `v` equals
`gridRectCount v r s` for all $r < s$. -/
theorem rectCount_gridDiagramWithPerm {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ)) {r s : ℝ} (hrs : r < s) :
    (gridDiagramWithPerm v σ).rectCount r s = gridRectCount v r s := by
  rw [gridDiagramWithPerm_eq_diagramOfPairs, rectCount_diagramOfPairs v _ hrs, gridIndexPairs,
    List.filter_append, List.length_append, filter_filterMap_finRange_length, gridRectCount_eq,
    ← apply_last_eq_sup' hσ]
  let g : ℕ → ℕ := fun k ↦
    if hk : k < m + 1 then
      optContrib (fun p ↦ decide (v p.1 ≤ r ∧ s < v p.2))
        (stepPairOf σ (prefixSet σ k) (σ ⟨k, hk⟩))
    else 0
  change ∑ k ∈ Finset.range (m + 1), g k +
      ([(σ 0, σ (Fin.last m))].filter fun p ↦ decide (v p.1 ≤ r ∧ s < v p.2)).length = _
  classical
  by_cases hs : s < v (σ (Fin.last m))
  · rw [ite_eq_left hs]
    let A : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ v (σ k) ≤ s
    have hA : A = Finset.univ.filter fun k : Fin (m + 1) ↦ k.val < A.card :=
      downward_closed_eq_filter_lt A fun a b hab hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ hab).trans (Finset.mem_filter.mp hb).2⟩
    have hKs_le : A.card ≤ m + 1 := (A.card_le_univ).trans (by simp)
    have hk_le_iff : ∀ k : Fin (m + 1), v (σ k) ≤ s ↔ k.val < A.card := fun k ↦ by
      simpa [A] using congrArg (k ∈ ·) hA
    have hpre_Ks : prefixSet σ A.card = Finset.univ.filter fun j : Fin (m + 1) ↦ v j ≤ s := by
      ext j; simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hk_le_iff (σ.symm j), σ.apply_symm_apply]
    have hsum_pre : ∑ k ∈ Finset.range A.card, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < A.card := Finset.mem_range.mp hk
      have hk_m : k < m + 1 := hk_lt.trans_le hKs_le
      have hvs : v (σ ⟨k, hk_m⟩) ≤ s := (hk_le_iff ⟨k, hk_m⟩).mpr hk_lt
      dsimp only [g]; rw [dite_eq_left hk_m]
      cases hp : stepPairOf σ (prefixSet σ k) (σ ⟨k, hk_m⟩) with
      | none => rfl
      | some p => simp [optContrib, stepPairOf_snd σ _ _ hp, not_lt_of_ge hvs]
    have htele : ∀ n : ℕ, A.card ≤ n → n ≤ m + 1 →
        activeMeetCount v r (prefixSet σ n) + ∑ k ∈ Finset.range n, g k =
          activeMeetCount v r (prefixSet σ A.card) := by
      intro n h1
      induction n, h1 using Nat.le_induction with
      | base => intro _; simp [hsum_pre]
      | succ k hAk ih =>
        intro h2
        have hkm : k < m + 1 := Nat.lt_of_succ_le h2
        have hsk : s < v (σ ⟨k, hkm⟩) :=
          not_le.mp (mt (hk_le_iff ⟨k, hkm⟩).mp (by dsimp only; omega))
        have hgk : g k = match stepPairOf σ (prefixSet σ k) (σ ⟨k, hkm⟩) with
            | some p => if v p.1 ≤ r then 1 else 0
            | none => 0 := by
          dsimp only [g]; rw [dite_eq_left hkm]
          cases hp : stepPairOf σ (prefixSet σ k) (σ ⟨k, hkm⟩) with
          | none => rfl
          | some p => simp [optContrib, stepPairOf_snd σ _ _ hp, hsk]
        have hstep := activeMeetCount_insert_of_gt v σ hσ (apply_notMem_prefixSet σ hkm)
          (hrs.trans hsk)
        rw [← prefixSet_succ σ hkm, ← hgk] at hstep
        have hih := ih (Nat.le_of_succ_le h2)
        rw [Finset.sum_range_succ]; omega
    have htail : ([(σ 0, σ (Fin.last m))].filter fun p ↦ decide (v p.1 ≤ r ∧ s < v p.2)).length =
        activeMeetCount v r (prefixSet σ (m + 1)) := by
      rw [prefixSet_top, activeMeetCount_univ hσ]
      by_cases h0 : v (σ 0) ≤ r <;> simp [h0, hs]
    rw [htail, add_comm, htele (m + 1) hKs_le le_rfl, hpre_Ks, activeMeetCount_sublevel]
  · rw [ite_eq_right hs]
    push Not at hs
    have hsum0 : ∑ k ∈ Finset.range (m + 1), g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m + 1 := Finset.mem_range.mp hk
      have hvs : v (σ ⟨k, hkm⟩) ≤ s := (hσ (Fin.le_last ⟨k, hkm⟩)).trans hs
      dsimp only [g]; rw [dite_eq_left hkm]
      cases hp : stepPairOf σ (prefixSet σ k) (σ ⟨k, hkm⟩) with
      | none => rfl
      | some p => simp [optContrib, stepPairOf_snd σ _ _ hp, not_lt_of_ge hvs]
    have htail0 :
        ([(σ 0, σ (Fin.last m))].filter fun p ↦ decide (v p.1 ≤ r ∧ s < v p.2)).length = 0 := by
      simp [not_lt_of_ge hs]
    omega

/-- Rectangle count of `gridDiagram v` equals `gridRectCount v r s` for all $r < s$. -/
theorem rectCount_gridDiagram {m : ℕ} (v : Fin (m + 1) → ℝ) {r s : ℝ} (hrs : r < s) :
    (gridDiagram v).rectCount r s = gridRectCount v r s :=
  rectCount_gridDiagramWithPerm (Tuple.monotone_sort v) hrs

/-- Permutation independence: any sorting permutation $\sigma$ of $v$ yields `gridDiagram v`. -/
theorem gridDiagramWithPerm_eq_of_monotone {m : ℕ} {v : Fin (m + 1) → ℝ}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} (hσ : Monotone (v ∘ σ)) :
    gridDiagramWithPerm v σ = gridDiagram v :=
  eq_of_rectCount_eq fun _ _ hrs ↦
    (rectCount_gridDiagramWithPerm hσ hrs).trans (rectCount_gridDiagram v hrs).symm

/-- Every point in `(gridDiagram v).supp` has the form `(v i, v j)` with `v i < v j`. -/
lemma supp_gridDiagram_subset_pairs {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (gridDiagram v).supp ⊆ {q : ℝ × ℝ | ∃ i j : Fin (m + 1), v i < v j ∧ q = (v i, v j)} := by
  intro q hq
  obtain ⟨⟨i, j⟩, _, hlt, rfl⟩ := supp_diagramOfPairs_subset v _ hq
  exact ⟨i, j, hlt, rfl⟩

/-- Support of `gridDiagram v` is finite. -/
lemma finite_supp_gridDiagram {m : ℕ} (v : Fin (m + 1) → ℝ) : (gridDiagram v).supp.Finite :=
  (Set.finite_range fun p : Fin (m + 1) × Fin (m + 1) ↦ (v p.1, v p.2)).subset fun q hq ↦ by
    obtain ⟨i, j, _, rfl⟩ := supp_gridDiagram_subset_pairs v hq
    exact ⟨(i, j), rfl⟩

/-- Every point $(b, d)$ in `(gridDiagram v).supp` satisfies $\min_i v(i) \le b$ and
$d \le \max_i v(i)$. -/
theorem supp_gridDiagram_subset_Icc {m : ℕ} (v : Fin (m + 1) → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ (gridDiagram v).supp) :
    Finset.univ.inf' Finset.univ_nonempty v ≤ p.1 ∧
      p.2 ≤ Finset.univ.sup' Finset.univ_nonempty v := by
  obtain ⟨i, j, _, rfl⟩ := supp_gridDiagram_subset_pairs v hp
  exact ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ j)⟩

/-- Whenever $\min_i v(i) < \max_i v(i)$, the global extremum pair $(\min_i v(i), \max_i v(i))$
lies in `(gridDiagram v).supp`. -/
theorem min_max_mem_supp_gridDiagram {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hlt : Finset.univ.inf' Finset.univ_nonempty v < Finset.univ.sup' Finset.univ_nonempty v) :
    (Finset.univ.inf' Finset.univ_nonempty v, Finset.univ.sup' Finset.univ_nonempty v) ∈
      (gridDiagram v).supp := by
  let σ := Tuple.sort v
  have hσ : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have h0 : v (σ 0) = Finset.univ.inf' Finset.univ_nonempty v := apply_zero_eq_inf' hσ
  have hm : v (σ (Fin.last m)) = Finset.univ.sup' Finset.univ_nonempty v := apply_last_eq_sup' hσ
  have hlt' : v (σ 0) < v (σ (Fin.last m)) := by rwa [h0, hm]
  rw [gridDiagram_def, gridDiagramWithPerm_eq_diagramOfPairs, gridIndexPairs,
    diagramOfPairs_append, LocallyFiniteDiagram.supp_add]
  refine Set.mem_union_right _ ?_
  rw [diagramOfPairs_cons, diagramOfPairs_nil, add_zero, dite_eq_left hlt',
    LocallyFiniteDiagram.supp_single, ← h0, ← hm]
  exact Set.mem_singleton _

/-- Persistence diagram of a constant grid sequence is zero. -/
theorem gridDiagram_of_const {m : ℕ} (c : ℝ) : gridDiagram (fun _ : Fin (m + 1) ↦ c) = 0 := by
  apply eq_of_rectCount_eq
  intro r s hrs
  rw [rectCount_gridDiagram _ hrs, LocallyFiniteDiagram.rectCount_zero, gridRectCount_eq]
  split_ifs with hs
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin (m + 1) ↦ c) = c :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin (m + 1) ↦ c) (Finset.mem_univ (0 : Fin (m + 1))))
    rw [hsup] at hs
    have hempty : IsEmpty {l : Fin (m + 1) // IsLeftEndMeeting (fun _ ↦ c) r s l} :=
      ⟨fun ⟨l, _, j, hlj, hjs, _⟩ ↦ not_lt_of_ge (hjs l le_rfl hlj) hs⟩
    exact @Nat.card_of_isEmpty _ hempty
  · rfl

/-- Concatenation additivity at a shared global maximum: if $v : \mathrm{Fin}(m_1 + m_2 + 1) \to
\mathbb{R}$ restricts to $v_1$ on $\{0, \dots, m_1\}$ and $v_2$ on $\{m_1, \dots, m_1 + m_2\}$
with a common global maximum $M = v_1(m_1) = v_2(0)$, then
`gridDiagram v = gridDiagram v₁ + gridDiagram v₂`. -/
theorem gridDiagram_concat_at_max {m₁ m₂ : ℕ} {v₁ : Fin (m₁ + 1) → ℝ} {v₂ : Fin (m₂ + 1) → ℝ}
    {v : Fin (m₁ + m₂ + 1) → ℝ} {M : ℝ}
    (hv₁ : ∀ i : Fin (m₁ + 1), v ⟨i.val, by omega⟩ = v₁ i)
    (hv₂ : ∀ j : Fin (m₂ + 1), v ⟨m₁ + j.val, by omega⟩ = v₂ j)
    (hv₁_last : v₁ (Fin.last m₁) = M) (hv₂_zero : v₂ 0 = M)
    (hv₁_le : ∀ i, v₁ i ≤ M) (hv₂_le : ∀ j, v₂ j ≤ M) :
    gridDiagram v = gridDiagram v₁ + gridDiagram v₂ := by
  classical
  apply eq_of_rectCount_eq
  intro r s hrs
  rw [rectCount_gridDiagram v hrs, LocallyFiniteDiagram.rectCount_add,
    rectCount_gridDiagram v₁ hrs, rectCount_gridDiagram v₂ hrs]
  let f₁ : Fin (m₁ + 1) ↪ Fin (m₁ + m₂ + 1) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin (m₂ + 1) ↪ Fin (m₁ + m₂ + 1) :=
    ⟨fun j ↦ ⟨m₁ + j.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hf₁_val : ∀ i, (f₁ i).val = i.val := fun _ ↦ rfl
  have hf₂_val : ∀ j, (f₂ j).val = m₁ + j.val := fun _ ↦ rfl
  have hvf₁ : ∀ i, v (f₁ i) = v₁ i := hv₁
  have hvf₂ : ∀ j, v (f₂ j) = v₂ j := hv₂
  have hvm₁ : v (f₁ (Fin.last m₁)) = M := (hvf₁ (Fin.last m₁)).trans hv₁_last
  have hsup₁ : Finset.univ.sup' Finset.univ_nonempty v₁ = M :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hv₁_le i)
      (hv₁_last ▸ Finset.le_sup' v₁ (Finset.mem_univ (Fin.last m₁)))
  have hsup₂ : Finset.univ.sup' Finset.univ_nonempty v₂ = M :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hv₂_le j)
      (hv₂_zero ▸ Finset.le_sup' v₂ (Finset.mem_univ (0 : Fin (m₂ + 1))))
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = M := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
      (hvm₁ ▸ Finset.le_sup' v (Finset.mem_univ (f₁ (Fin.last m₁))))
    by_cases hk : k.val ≤ m₁
    · rw [show k = f₁ ⟨k.val, by omega⟩ from rfl]; exact (hvf₁ _).trans_le (hv₁_le _)
    · rw [show k = f₂ ⟨k.val - m₁, by omega⟩ from Fin.ext (by simp only [hf₂_val]; omega)]
      exact (hvf₂ _).trans_le (hv₂_le _)
  dsimp only [gridRectCount]
  rw [hsup, hsup₁, hsup₂]
  split_ifs with hs
  · let S := Finset.univ.filter (IsLeftEndMeeting v r s)
    let S₁ := Finset.univ.filter (IsLeftEndMeeting v₁ r s)
    let S₂ := Finset.univ.filter (IsLeftEndMeeting v₂ r s)
    have hS₁_lt : ∀ i ∈ S₁, i.val < m₁ := fun i hi ↦ by
      obtain ⟨_, j, hij, hjs, _⟩ := (Finset.mem_filter.mp hi).2
      have hne : i ≠ Fin.last m₁ := fun heq ↦
        not_lt_of_ge (hv₁_last ▸ heq ▸ hjs i le_rfl hij) hs
      have := i.isLt; have : i.val ≠ m₁ := fun h ↦ hne (Fin.ext h); omega
    have hS₂_pos : ∀ j ∈ S₂, 0 < j.val := fun j hj ↦ by
      obtain ⟨_, q, hjq, hqs, _⟩ := (Finset.mem_filter.mp hj).2
      have hne : j ≠ 0 := fun heq ↦ not_lt_of_ge (hv₂_zero ▸ heq ▸ hqs j le_rfl hjq) hs
      exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    have hdisj : Disjoint (S₁.map f₁) (S₂.map f₂) := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk₁
      obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp hk₂
      have hval : m₁ + j.val = i.val := by
        simpa only [hf₁_val, hf₂_val] using congrArg Fin.val heq
      have := hS₁_lt i hi; have := hS₂_pos j hj; omega
    have hunion : S = S₁.map f₁ ∪ S₂.map f₂ := by
      ext l
      simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro ⟨hl_prev, j, hlj, hjs, hjr⟩
        have hvl : v l ≤ s := hjs l le_rfl hlj
        rcases lt_trichotomy l.val m₁ with hlt | heq | hgt
        · left
          refine ⟨⟨l.val, by omega⟩, ⟨fun hp ↦ by rw [← hvf₁]; exact hl_prev hp, ?_⟩, rfl⟩
          have hjm₁ : j.val < m₁ := by
            by_contra hge
            have h1 : l ≤ f₁ (Fin.last m₁) :=
              fin_le_of_val (by simp only [hf₁_val, Fin.val_last]; omega)
            have h2 : f₁ (Fin.last m₁) ≤ j :=
              fin_le_of_val (by simp only [hf₁_val, Fin.val_last]; omega)
            exact not_lt_of_ge (hvm₁ ▸ hjs _ h1 h2) hs
          exact ⟨⟨j.val, by omega⟩, fin_le_of_val hlj, fun q hq1 hq2 ↦ by
            rw [← hvf₁ q]; exact hjs (f₁ q) hq1 hq2, by rwa [← hvf₁ ⟨j.val, by omega⟩]⟩
        · exfalso
          have hl_eq : l = f₁ (Fin.last m₁) :=
            Fin.ext (by simp only [hf₁_val, Fin.val_last, heq])
          exact not_lt_of_ge (hvm₁ ▸ hl_eq ▸ hvl) hs
        · right
          have hlj_val : l.val ≤ j.val := hlj
          refine ⟨⟨l.val - m₁, by omega⟩, ⟨fun hp ↦ ?_, ?_⟩,
            Fin.ext (by simp only [hf₂_val]; omega)⟩
          · rw [← hvf₂]
            convert hl_prev (by omega) using 2
            exact Fin.ext (by simp only [hf₂_val]; omega)
          · refine ⟨⟨j.val - m₁, by omega⟩, fin_le_of_val (by dsimp only; omega),
              fun q hq1 hq2 ↦ ?_, ?_⟩
            · have hq1_val : l.val - m₁ ≤ q.val := hq1
              have hq2_val : q.val ≤ j.val - m₁ := hq2
              rw [← hvf₂ q]
              exact hjs (f₂ q) (fin_le_of_val (by simp only [hf₂_val]; omega))
                (fin_le_of_val (by simp only [hf₂_val]; omega))
            · rw [← hvf₂]
              convert hjr using 2
              exact Fin.ext (by simp only [hf₂_val]; omega)
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hi_lt : i.val < m₁ := hS₁_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          obtain ⟨hi_prev, q, hiq, hqs, hqr⟩ := hi
          have hq_lt : q.val ≤ m₁ := by have := q.isLt; omega
          refine ⟨fun hp ↦ ?_, f₁ q, hiq, fun k hk1 hk2 ↦ ?_, by rwa [hvf₁ q]⟩
          · have hpeq : (⟨(f₁ i).val - 1, by omega⟩ : Fin (m₁ + m₂ + 1)) =
                f₁ ⟨i.val - 1, by omega⟩ := rfl
            rw [hpeq, hvf₁]; exact hi_prev hp
          · have hk2_val : k.val ≤ (f₁ q).val := hk2
            rw [hf₁_val] at hk2_val
            rw [show k = f₁ ⟨k.val, by omega⟩ from rfl, hvf₁]
            exact hqs ⟨k.val, by omega⟩ hk1 hk2
        · have hj_pos : 0 < j.val := hS₂_pos j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          obtain ⟨hj_prev, q, hjq, hqs, hqr⟩ := hj
          have hjq_val : j.val ≤ q.val := hjq
          refine ⟨fun _ ↦ ?_, f₂ q, fin_le_of_val (by simp only [hf₂_val]; omega),
            fun k hk1 hk2 ↦ ?_, by rwa [hvf₂ q]⟩
          · have hpeq : (⟨(f₂ j).val - 1, by omega⟩ : Fin (m₁ + m₂ + 1)) =
                f₂ ⟨j.val - 1, by omega⟩ := Fin.ext (by simp only [hf₂_val]; omega)
            rw [hpeq, hvf₂]; exact hj_prev hj_pos
          · have hk1_val : (f₂ j).val ≤ k.val := hk1
            have hk2_val : k.val ≤ (f₂ q).val := hk2
            rw [hf₂_val] at hk1_val hk2_val
            have := q.isLt
            rw [show k = f₂ ⟨k.val - m₁, by omega⟩ from Fin.ext (by simp only [hf₂_val]; omega),
              hvf₂]
            exact hqs ⟨k.val - m₁, by omega⟩ (fin_le_of_val (by dsimp only; omega))
              (fin_le_of_val (by dsimp only; omega))
    change S.card = S₁.card + S₂.card
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  · rfl

end AlgebraicTopology
