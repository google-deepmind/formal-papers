module

public import PaperLib.Combinatorics.Digraph.PathBoxProduct

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Box Product of Path Complexes and Graded Cross Product

This module defines the Cartesian box product `PX.boxProd PY` of GLMY path complexes, proves
compatibility with the Cartesian box product of loopless digraphs, establishes closure of
allowed and $\partial$-invariant chains under the cross product together with the graded Leibniz
law on `invariantSubmodule`, and lifts the cross product to the `ℤ`-graded chain complex
`chainComplex` under standard Lean axioms:

1. **Box product of path complexes and digraph compatibility**: `RegularPath.IsBoxOf`,
   `PathComplex.boxProd`, closure of allowed paths under `interleave`, and compatibility
   `Digraph.pathComplex_boxProd`.
2. **Invariance and graded Leibniz law**: `PathComplex.invariantCast`, `invariantCrossProduct`,
   and the graded Leibniz identities for `invariantBoundary`.
3. **Chain-complex reindexing and cross product**: `PathComplex.chainCast` and
   `chainCrossProduct` on `(P.chainComplex R).X i`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl.
  Math. Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*,
  Comm. Anal. Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.RegularPath.IsBoxOf`, `PathHomology.PathComplex.boxProd`,
  `PathHomology.interleave_mem_boxProd_allowed`, `Digraph.pathComplex_boxProd`
- `PathHomology.PathComplex.invariantCast`, `PathHomology.crossProduct_mem_allowedSubmodule`,
  `PathHomology.crossProduct_mem_invariantSubmodule`, `PathHomology.invariantCrossProduct`,
  `PathHomology.invariantBoundary_invariantCrossProduct_succ_zero`,
  `PathHomology.invariantBoundary_invariantCrossProduct_zero_succ`,
  `PathHomology.invariantBoundary_invariantCrossProduct_succ_succ`
- `PathHomology.PathComplex.chainCast`, `PathHomology.chainCrossProduct`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PathHomology

section BoxProdPathComplex
variable {V : Type*} {X : Type u} {Y : Type v}

@[simp] theorem PathComplex.cast_mem_allowed_iff (P : PathComplex V) {p q : ℕ} (h : p = q)
    {γ : RegularPath V p} : γ.cast h ∈ P.allowed q ↔ γ ∈ P.allowed p := by subst h; simp

private def countBefore {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) : ℕ :=
  (s.filter fun k : Fin r ↦ (k : ℕ) < (m : ℕ)).card

@[simp] private theorem countBefore_zero {r : ℕ} (s : Finset (Fin r)) : countBefore s 0 = 0 := by
  simp [countBefore]

private theorem countBefore_last {r : ℕ} (s : Finset (Fin r)) :
    countBefore s (Fin.last r) = s.card := by
  rw [countBefore, Finset.filter_eq_self.mpr fun k _ ↦ k.isLt]

private theorem countBefore_succ {r : ℕ} (s : Finset (Fin r)) (k : Fin r) :
    countBefore s k.succ = countBefore s k.castSucc + if k ∈ s then 1 else 0 := by
  classical
  by_cases hk : k ∈ s
  · have heq : s.filter (fun t : Fin r ↦ (t : ℕ) < k.val + 1) =
        insert k (s.filter fun t : Fin r ↦ (t : ℕ) < k.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨ht, h⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
        (fun hlt ↦ Or.inr ⟨ht, hlt⟩) fun h' ↦ Or.inl (Fin.ext h'),
        by rintro (rfl | ⟨ht, hlt⟩); exacts [⟨hk, Nat.lt_succ_self _⟩, ⟨ht, by omega⟩]⟩
    simp only [countBefore, Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte]
    exact Finset.card_insert_of_notMem (by simp)
  · have heq : s.filter (fun t : Fin r ↦ (t : ℕ) < k.val + 1) =
        s.filter fun t : Fin r ↦ (t : ℕ) < k.val := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim id
        fun h' ↦ absurd (Fin.ext h' ▸ ht) hk⟩, fun ⟨ht, h⟩ ↦ ⟨ht, by omega⟩⟩
    simp only [countBefore, Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte, add_zero]

private theorem countBefore_add_compl {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m + countBefore sᶜ m = (m : ℕ) := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih =>
    by_cases hk : k ∈ s <;> simp only [countBefore_succ, Finset.mem_compl, hk, ↓reduceIte,
      not_true_eq_false, not_false_eq_true, Fin.val_succ, Fin.val_castSucc] at ih ⊢ <;> omega

private theorem countBefore_le_val {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m ≤ (m : ℕ) := by have := countBefore_add_compl s m; omega

private theorem countBefore_le_card {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m ≤ s.card := Finset.card_filter_le _ _

private theorem countBefore_lt_card_of_mem {r : ℕ} {s : Finset (Fin r)} {k : Fin r}
    (hk : k ∈ s) : countBefore s k.castSucc < s.card := by
  have h1 := countBefore_succ s k; have h2 := countBefore_le_card s k.succ
  simp only [hk, ↓reduceIte] at h1; omega

private theorem exists_countBefore_eq {r : ℕ} (s : Finset (Fin r)) (i : ℕ) (hi : i ≤ s.card) :
    ∃ m : Fin (r + 1), countBefore s m = i := by
  have h : ∀ m : Fin (r + 1), ∀ j ≤ countBefore s m,
      ∃ m' : Fin (r + 1), countBefore s m' = j := by
    intro m; induction m using Fin.induction with
    | zero =>
      intro j hj; simp only [countBefore_zero, Nat.le_zero] at hj; exact ⟨0, by simp [hj]⟩
    | succ k ih =>
      intro j hj; rw [countBefore_succ] at hj
      by_cases hj' : j ≤ countBefore s k.castSucc
      · exact ih j hj'
      · refine ⟨k.succ, ?_⟩
        rw [countBefore_succ]; split_ifs at hj ⊢ <;> omega
  exact h (Fin.last r) i (by rwa [countBefore_last])

private theorem exists_mem_countBefore_eq {r : ℕ} (s : Finset (Fin r)) (i : ℕ) (hi : i < s.card) :
    ∃ k ∈ s, countBefore s k.castSucc = i := by
  have h : ∀ m : Fin (r + 1), ∀ j < countBefore s m,
      ∃ k ∈ s, countBefore s k.castSucc = j := by
    intro m; induction m using Fin.induction with
    | zero => intro j hj; simp at hj
    | succ t ih =>
      intro j hj; rw [countBefore_succ] at hj
      by_cases hj' : j < countBefore s t.castSucc
      · exact ih j hj'
      · split_ifs at hj with ht <;> [exact ⟨t, ht, by omega⟩; omega]
  exact h (Fin.last r) i (by rwa [countBefore_last])

private theorem stepLeftCount_eq_countBefore {r : ℕ} (z : RegularPath (X × Y) r)
    (m : Fin (r + 1)) : stepLeftCount z m = countBefore (xStepFinset z) m := by
  rw [stepLeftCount_def, countBefore]

private theorem stepRightCount_eq_countBefore_compl {r : ℕ} (z : RegularPath (X × Y) r)
    (m : Fin (r + 1)) : stepRightCount z m = countBefore (xStepFinset z)ᶜ m := by
  have h := countBefore_add_compl (xStepFinset z) m
  rw [stepRightCount_def, stepLeftCount_eq_countBefore]; omega

private theorem card_compl_xStepFinset {r : ℕ} (z : RegularPath (X × Y) r) :
    (xStepFinset z)ᶜ.card = projRightLen z := by
  rw [Finset.card_compl, Fintype.card_fin, projRightLen_def, projLeftLen_def]

private theorem step_isStepLike_dropLast {r : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) : z.dropLast.val.IsStepLike := by
  rw [ElementaryPath.isStepLike_iff] at hz ⊢; intro k
  simpa only [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply, Fin.succ_castSucc]
    using hz k.castSucc

private theorem step_isStepLike_dropFirst {r : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) : z.dropFirst.val.IsStepLike := by
  rw [ElementaryPath.isStepLike_iff] at hz ⊢; intro k
  simpa only [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply, Fin.succ_castSucc]
    using hz k.succ

private theorem mem_xStepFinset_dropLast {r : ℕ} (z : RegularPath (X × Y) (r + 1)) (k : Fin r) :
    k ∈ xStepFinset z.dropLast ↔ k.castSucc ∈ xStepFinset z := by
  simp only [mem_xStepFinset_iff, RegularPath.dropLast_coe, ElementaryPath.dropLast_apply,
    Fin.succ_castSucc]

private theorem mem_xStepFinset_dropFirst {r : ℕ} (z : RegularPath (X × Y) (r + 1)) (k : Fin r) :
    k ∈ xStepFinset z.dropFirst ↔ k.succ ∈ xStepFinset z := by
  simp only [mem_xStepFinset_iff, RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply,
    Fin.succ_castSucc]

private theorem countBefore_dropLast_aux {r : ℕ} (s : Finset (Fin (r + 1))) (s' : Finset (Fin r))
    (hs : ∀ k : Fin r, k ∈ s' ↔ k.castSucc ∈ s) (m : Fin (r + 1)) :
    countBefore s' m = countBefore s m.castSucc := by
  classical
  rw [countBefore, countBefore]
  refine Finset.card_bij (fun k _ ↦ k.castSucc) ?_
    (fun _ _ _ _ h ↦ Fin.castSucc_injective r h) ?_
  · intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨(hs k).mp hk.1, hk.2⟩
  · intro t ht; simp only [Finset.mem_filter, Fin.val_castSucc] at ht
    have hlt : t.val < r := lt_of_lt_of_le ht.2 (Nat.lt_succ_iff.mp m.isLt)
    have hcast : (⟨t.val, hlt⟩ : Fin r).castSucc = t := Fin.ext rfl
    exact ⟨⟨t.val, hlt⟩, Finset.mem_filter.mpr ⟨(hs _).mpr (by rw [hcast]; exact ht.1), ht.2⟩,
      hcast⟩

private theorem countBefore_shift_aux {r : ℕ} (s : Finset (Fin (r + 1))) (s' : Finset (Fin r))
    (hs : ∀ k : Fin r, k ∈ s' ↔ k.succ ∈ s) (m : Fin (r + 1)) :
    countBefore s m.succ = countBefore s' m + if (0 : Fin (r + 1)) ∈ s then 1 else 0 := by
  classical
  induction m using Fin.induction with
  | zero =>
    have h0 : s'.filter (fun k : Fin r ↦ (k : ℕ) < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (by simp)
    have h1 : s.filter (fun t : Fin (r + 1) ↦ (t : ℕ) < 1) =
        if (0 : Fin (r + 1)) ∈ s then {0} else ∅ := by
      split_ifs with hz
      · ext t; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
        exact ⟨fun ⟨_, ht⟩ ↦ by omega, fun ht ↦ by
          have ht0 : t = 0 := Fin.ext (by rw [Fin.val_zero]; exact ht)
          exact ⟨ht0 ▸ hz, by omega⟩⟩
      · ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨ht, hlt⟩
        have ht0 : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        exact hz (ht0 ▸ ht)
    rw [countBefore, countBefore, Fin.val_succ, Fin.val_zero, zero_add, h0, h1, Finset.card_empty,
      zero_add]
    split_ifs <;> simp
  | succ k ih =>
    have h1 : countBefore s k.succ.succ =
        countBefore s k.succ.castSucc + if k.succ ∈ s then 1 else 0 :=
      countBefore_succ s k.succ
    have h2 : countBefore s' k.succ =
        countBefore s' k.castSucc + if k ∈ s' then 1 else 0 :=
      countBefore_succ s' k
    rw [Fin.succ_castSucc] at ih
    rw [h1, h2, ih]
    simp only [hs k]
    omega

private theorem stepLeftCount_dropLast {r : ℕ} (z : RegularPath (X × Y) (r + 1))
    (m : Fin (r + 1)) : stepLeftCount z.dropLast m = stepLeftCount z m.castSucc := by
  rw [stepLeftCount_eq_countBefore, stepLeftCount_eq_countBefore]
  exact countBefore_dropLast_aux (xStepFinset z) (xStepFinset z.dropLast)
    (mem_xStepFinset_dropLast z) m

private theorem stepRightCount_dropLast {r : ℕ} (z : RegularPath (X × Y) (r + 1))
    (m : Fin (r + 1)) : stepRightCount z.dropLast m = stepRightCount z m.castSucc := by
  simp only [stepRightCount_def, Fin.val_castSucc, stepLeftCount_dropLast]

private theorem projLeftLen_dropLast {r : ℕ} (z : RegularPath (X × Y) (r + 1)) :
    projLeftLen z = projLeftLen z.dropLast + if Fin.last r ∈ xStepFinset z then 1 else 0 := by
  have h := countBefore_succ (xStepFinset z) (Fin.last r : Fin (r + 1))
  have h1 : (Fin.last r : Fin (r + 1)).succ = Fin.last (r + 1) := rfl
  rw [h1, countBefore_last, ← projLeftLen_def, ← stepLeftCount_eq_countBefore,
    ← stepLeftCount_dropLast, stepLeftCount_eq_countBefore, countBefore_last, ← projLeftLen_def]
    at h
  exact h

private theorem stepLeftCount_dropFirst {r : ℕ} (z : RegularPath (X × Y) (r + 1))
    (m : Fin (r + 1)) :
    stepLeftCount z m.succ = stepLeftCount z.dropFirst m +
      if (0 : Fin (r + 1)) ∈ xStepFinset z then 1 else 0 := by
  rw [stepLeftCount_eq_countBefore, stepLeftCount_eq_countBefore]
  exact countBefore_shift_aux (xStepFinset z) (xStepFinset z.dropFirst)
    (mem_xStepFinset_dropFirst z) m

private theorem stepRightCount_dropFirst {r : ℕ} (z : RegularPath (X × Y) (r + 1))
    (m : Fin (r + 1)) :
    stepRightCount z m.succ = stepRightCount z.dropFirst m +
      if (0 : Fin (r + 1)) ∈ xStepFinset z then 0 else 1 := by
  rw [stepRightCount_def, stepRightCount_def, stepLeftCount_dropFirst, Fin.val_succ]
  have hle : stepLeftCount z.dropFirst m ≤ m.val := by
    rw [stepLeftCount_eq_countBefore]; exact countBefore_le_val _ _
  split_ifs <;> omega

private theorem projLeftLen_dropFirst {r : ℕ} (z : RegularPath (X × Y) (r + 1)) :
    projLeftLen z = projLeftLen z.dropFirst +
      if (0 : Fin (r + 1)) ∈ xStepFinset z then 1 else 0 := by
  have h := stepLeftCount_dropFirst z (Fin.last r)
  have h1 : (Fin.last r : Fin (r + 1)).succ = Fin.last (r + 1) := rfl
  rw [h1, stepLeftCount_eq_countBefore, countBefore_last, ← projLeftLen_def,
    stepLeftCount_eq_countBefore, countBefore_last, ← projLeftLen_def] at h
  exact h

private theorem regPath_eq_comp_of_count {W : Type*} {r p q : ℕ} {γ₁ : RegularPath W p}
    {γ₂ : RegularPath W q} (s : Finset (Fin r)) (hs : s.card = p) (g : Fin (p + 1) → Fin (q + 1))
    (off : ℕ) (hg : ∀ i : Fin (p + 1), (g i).val = i.val + off)
    (hmatch : ∀ m : Fin (r + 1), ∃ (h₁ : countBefore s m < p + 1)
      (h₂ : countBefore s m + off < q + 1),
      γ₁.val ⟨countBefore s m, h₁⟩ = γ₂.val ⟨countBefore s m + off, h₂⟩) :
    γ₁.val = γ₂.val ∘ g := by
  ext i
  obtain ⟨m, hm⟩ := exists_countBefore_eq s i.val (by rw [hs]; exact Nat.lt_succ_iff.mp i.isLt)
  obtain ⟨h₁, h₂, hval⟩ := hmatch m
  have hi1 : (⟨countBefore s m, h₁⟩ : Fin (p + 1)) = i := Fin.ext hm
  have hi2 : g i = ⟨countBefore s m + off, h₂⟩ := Fin.ext (by simp [hg i, hm])
  rw [Function.comp_apply, hi2, ← hi1, hval]

/-- A regular `r`-path `z` on `X × Y` is a box product path of `(PX, PY)` when it is
step-like and its left and right projections are allowed in `PX` and `PY`. -/
def RegularPath.IsBoxOf (PX : PathComplex X) (PY : PathComplex Y) {r : ℕ}
    (z : RegularPath (X × Y) r) : Prop :=
  ∃ hz : z.val.IsStepLike,
    projLeft z hz ∈ PX.allowed (projLeftLen z) ∧
      projRight z hz ∈ PY.allowed (projRightLen z)

theorem RegularPath.isBoxOf_def (PX : PathComplex X) (PY : PathComplex Y) {r : ℕ}
    (z : RegularPath (X × Y) r) :
    z.IsBoxOf PX PY = ∃ hz : z.val.IsStepLike,
      projLeft z hz ∈ PX.allowed (projLeftLen z) ∧
        projRight z hz ∈ PY.allowed (projRightLen z) := by rfl

@[grind =] theorem RegularPath.isBoxOf_iff (PX : PathComplex X) (PY : PathComplex Y) {r : ℕ}
    (z : RegularPath (X × Y) r) :
    z.IsBoxOf PX PY ↔ ∃ hz : z.val.IsStepLike,
      projLeft z hz ∈ PX.allowed (projLeftLen z) ∧
        projRight z hz ∈ PY.allowed (projRightLen z) := by rfl

@[simp] theorem RegularPath.isBoxOf_cast_iff (PX : PathComplex X) (PY : PathComplex Y)
    {p q : ℕ} (h : p = q) (z : RegularPath (X × Y) p) :
    (z.cast h).IsBoxOf PX PY ↔ z.IsBoxOf PX PY := by subst h; simp

private theorem projLeft_eq_comp_of_dropLast {r q : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) (hzL : z.dropLast.val.IsStepLike)
    (g : Fin (projLeftLen z.dropLast + 1) → Fin (q + 1)) (hq : projLeftLen z = q)
    (hg : ∀ i, (g i).val = i.val) :
    (projLeft z.dropLast hzL).val = ((projLeft z hz).cast hq).val ∘ g := by
  subst hq
  refine regPath_eq_comp_of_count (xStepFinset z.dropLast) (projLeftLen_def _).symm g 0 hg
    fun m ↦ ?_
  rw [← stepLeftCount_eq_countBefore]
  have hle : stepLeftCount z m.castSucc ≤ projLeftLen z := stepLeftCount_le z m.castSucc
  refine ⟨Nat.lt_succ_of_le (stepLeftCount_le z.dropLast m), by
    rw [stepLeftCount_dropLast]; exact Nat.lt_succ_of_le hle, ?_⟩
  rw [projLeft_stepLeftCount, RegularPath.cast_rfl, RegularPath.dropLast_coe,
    ElementaryPath.dropLast_apply, ← projLeft_stepLeftCount z hz m.castSucc]
  exact congrArg (projLeft z hz).val (Fin.ext (by simp [stepLeftCount_dropLast]))

private theorem projRight_eq_comp_of_dropLast {r q : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) (hzL : z.dropLast.val.IsStepLike)
    (g : Fin (projRightLen z.dropLast + 1) → Fin (q + 1)) (hq : projRightLen z = q)
    (hg : ∀ i, (g i).val = i.val) :
    (projRight z.dropLast hzL).val = ((projRight z hz).cast hq).val ∘ g := by
  subst hq
  refine regPath_eq_comp_of_count (xStepFinset z.dropLast)ᶜ (card_compl_xStepFinset _) g 0 hg
    fun m ↦ ?_
  rw [← stepRightCount_eq_countBefore_compl]
  have hle : stepRightCount z m.castSucc ≤ projRightLen z := stepRightCount_le z m.castSucc
  refine ⟨Nat.lt_succ_of_le (stepRightCount_le z.dropLast m), by
    rw [stepRightCount_dropLast]; exact Nat.lt_succ_of_le hle, ?_⟩
  rw [projRight_stepRightCount, RegularPath.cast_rfl, RegularPath.dropLast_coe,
    ElementaryPath.dropLast_apply, ← projRight_stepRightCount z hz m.castSucc]
  exact congrArg (projRight z hz).val (Fin.ext (by simp [stepRightCount_dropLast]))

private theorem projLeft_eq_comp_of_dropFirst {r q : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) (hzF : z.dropFirst.val.IsStepLike)
    (g : Fin (projLeftLen z.dropFirst + 1) → Fin (q + 1)) (off : ℕ)
    (hq : projLeftLen z = q) (hg : ∀ i, (g i).val = i.val + off)
    (hoff : ∀ m, stepLeftCount z m.succ = stepLeftCount z.dropFirst m + off) :
    (projLeft z.dropFirst hzF).val = ((projLeft z hz).cast hq).val ∘ g := by
  subst hq
  refine regPath_eq_comp_of_count (xStepFinset z.dropFirst) (projLeftLen_def _).symm g off hg
    fun m ↦ ?_
  rw [← stepLeftCount_eq_countBefore]
  have hle : stepLeftCount z m.succ ≤ projLeftLen z := stepLeftCount_le z m.succ
  refine ⟨Nat.lt_succ_of_le (stepLeftCount_le z.dropFirst m), by
    rw [← hoff m]; exact Nat.lt_succ_of_le hle, ?_⟩
  rw [projLeft_stepLeftCount, RegularPath.cast_rfl, RegularPath.dropFirst_coe,
    ElementaryPath.dropFirst_apply, ← projLeft_stepLeftCount z hz m.succ]
  exact congrArg (projLeft z hz).val (Fin.ext (by simp [hoff m]))

private theorem projRight_eq_comp_of_dropFirst {r q : ℕ} {z : RegularPath (X × Y) (r + 1)}
    (hz : z.val.IsStepLike) (hzF : z.dropFirst.val.IsStepLike)
    (g : Fin (projRightLen z.dropFirst + 1) → Fin (q + 1)) (off : ℕ)
    (hq : projRightLen z = q) (hg : ∀ i, (g i).val = i.val + off)
    (hoff : ∀ m, stepRightCount z m.succ = stepRightCount z.dropFirst m + off) :
    (projRight z.dropFirst hzF).val = ((projRight z hz).cast hq).val ∘ g := by
  subst hq
  refine regPath_eq_comp_of_count (xStepFinset z.dropFirst)ᶜ (card_compl_xStepFinset _) g off hg
    fun m ↦ ?_
  rw [← stepRightCount_eq_countBefore_compl]
  have hle : stepRightCount z m.succ ≤ projRightLen z := stepRightCount_le z m.succ
  refine ⟨Nat.lt_succ_of_le (stepRightCount_le z.dropFirst m), by
    rw [← hoff m]; exact Nat.lt_succ_of_le hle, ?_⟩
  rw [projRight_stepRightCount, RegularPath.cast_rfl, RegularPath.dropFirst_coe,
    ElementaryPath.dropFirst_apply, ← projRight_stepRightCount z hz m.succ]
  exact congrArg (projRight z hz).val (Fin.ext (by simp [hoff m]))

/-- Dropping the last vertex preserves box-product allowedness. -/
theorem RegularPath.IsBoxOf.dropLast {PX : PathComplex X} {PY : PathComplex Y} {r : ℕ}
    {z : RegularPath (X × Y) (r + 1)} (hzBox : z.IsBoxOf PX PY) :
    z.dropLast.IsBoxOf PX PY := by
  obtain ⟨hz, hx, hy⟩ := hzBox
  have hzL : z.dropLast.val.IsStepLike := step_isStepLike_dropLast hz
  have hlen := projLeftLen_dropLast z
  have hr1 := projLeftLen_add_projRightLen z
  have hr2 := projLeftLen_add_projRightLen z.dropLast
  refine ⟨hzL, ?_, ?_⟩
  · by_cases hl : Fin.last r ∈ xStepFinset z
    · simp only [hl, ↓reduceIte] at hlen
      have hdrop : projLeft z.dropLast hzL = ((projLeft z hz).cast hlen).dropLast := by
        apply RegularPath.ext; intro i
        rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply]
        exact congrFun
          (projLeft_eq_comp_of_dropLast hz hzL Fin.castSucc hlen (fun _ ↦ rfl)) i
      rw [hdrop]; exact PX.dropLast_mem ((PX.cast_mem_allowed_iff hlen).mpr hx)
    · simp only [hl, ↓reduceIte, add_zero] at hlen
      have hcast : projLeft z.dropLast hzL = (projLeft z hz).cast hlen :=
        Subtype.ext (projLeft_eq_comp_of_dropLast hz hzL id hlen (fun _ ↦ rfl))
      rw [hcast]; exact (PX.cast_mem_allowed_iff hlen).mpr hx
  · by_cases hl : Fin.last r ∈ xStepFinset z
    · simp only [hl, ↓reduceIte] at hlen
      have hreq : projRightLen z = projRightLen z.dropLast := by omega
      have hcast : projRight z.dropLast hzL = (projRight z hz).cast hreq :=
        Subtype.ext (projRight_eq_comp_of_dropLast hz hzL id hreq (fun _ ↦ rfl))
      rw [hcast]; exact (PY.cast_mem_allowed_iff hreq).mpr hy
    · simp only [hl, ↓reduceIte, add_zero] at hlen
      have hreq : projRightLen z = projRightLen z.dropLast + 1 := by omega
      have hdrop : projRight z.dropLast hzL = ((projRight z hz).cast hreq).dropLast := by
        apply RegularPath.ext; intro j
        rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply]
        exact congrFun
          (projRight_eq_comp_of_dropLast hz hzL Fin.castSucc hreq (fun _ ↦ rfl)) j
      rw [hdrop]; exact PY.dropLast_mem ((PY.cast_mem_allowed_iff hreq).mpr hy)

/-- Dropping the first vertex preserves box-product allowedness. -/
theorem RegularPath.IsBoxOf.dropFirst {PX : PathComplex X} {PY : PathComplex Y} {r : ℕ}
    {z : RegularPath (X × Y) (r + 1)} (hzBox : z.IsBoxOf PX PY) :
    z.dropFirst.IsBoxOf PX PY := by
  obtain ⟨hz, hx, hy⟩ := hzBox
  have hzF : z.dropFirst.val.IsStepLike := step_isStepLike_dropFirst hz
  have hlen := projLeftLen_dropFirst z
  have hr1 := projLeftLen_add_projRightLen z
  have hr2 := projLeftLen_add_projRightLen z.dropFirst
  refine ⟨hzF, ?_, ?_⟩
  · by_cases h0 : (0 : Fin (r + 1)) ∈ xStepFinset z
    · simp only [h0, ↓reduceIte] at hlen
      have hdrop : projLeft z.dropFirst hzF = ((projLeft z hz).cast hlen).dropFirst := by
        apply RegularPath.ext; intro i
        rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply]
        exact congrFun (projLeft_eq_comp_of_dropFirst hz hzF Fin.succ 1 hlen (fun _ ↦ rfl)
          fun m ↦ by rw [stepLeftCount_dropFirst, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]) i
      rw [hdrop]; exact PX.dropFirst_mem ((PX.cast_mem_allowed_iff hlen).mpr hx)
    · simp only [h0, ↓reduceIte, add_zero] at hlen
      have hcast : projLeft z.dropFirst hzF = (projLeft z hz).cast hlen :=
        Subtype.ext (projLeft_eq_comp_of_dropFirst hz hzF id 0 hlen (fun _ ↦ rfl) fun m ↦ by
          rw [stepLeftCount_dropFirst, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), add_zero])
      rw [hcast]; exact (PX.cast_mem_allowed_iff hlen).mpr hx
  · by_cases h0 : (0 : Fin (r + 1)) ∈ xStepFinset z
    · simp only [h0, ↓reduceIte] at hlen
      have hreq : projRightLen z = projRightLen z.dropFirst := by omega
      have hcast : projRight z.dropFirst hzF = (projRight z hz).cast hreq :=
        Subtype.ext (projRight_eq_comp_of_dropFirst hz hzF id 0 hreq (fun _ ↦ rfl) fun m ↦ by
          rw [stepRightCount_dropFirst, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), add_zero])
      rw [hcast]; exact (PY.cast_mem_allowed_iff hreq).mpr hy
    · simp only [h0, ↓reduceIte, add_zero] at hlen
      have hreq : projRightLen z = projRightLen z.dropFirst + 1 := by omega
      have hdrop : projRight z.dropFirst hzF = ((projRight z hz).cast hreq).dropFirst := by
        apply RegularPath.ext; intro j
        rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply]
        exact congrFun (projRight_eq_comp_of_dropFirst hz hzF Fin.succ 1 hreq (fun _ ↦ rfl)
          fun m ↦ by rw [stepRightCount_dropFirst, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]) j
      rw [hdrop]; exact PY.dropFirst_mem ((PY.cast_mem_allowed_iff hreq).mpr hy)

private theorem interleave_mem_isBoxOf {PX : PathComplex X} {PY : PathComplex Y} {p q : ℕ}
    {x : RegularPath X p} {y : RegularPath Y q} (hx : x ∈ PX.allowed p) (hy : y ∈ PY.allowed q)
    (σ : StepShuffle p q) : (interleave x y σ).IsBoxOf PX PY :=
  ⟨interleave_isStepLike x y σ,
    (PX.cast_mem_allowed_iff (projLeftLen_interleave x y σ)).mp
      (by rwa [projLeft_interleave]),
    (PY.cast_mem_allowed_iff (projRightLen_interleave x y σ)).mp
      (by rwa [projRight_interleave])⟩

/-- Box product `PX.boxProd PY` of two GLMY path complexes `PX` on `X` and `PY` on `Y`. -/
def PathComplex.boxProd (PX : PathComplex X) (PY : PathComplex Y) : PathComplex (X × Y) where
  allowed r := {z : RegularPath (X × Y) r | z.IsBoxOf PX PY}
  exists_nonempty := by
    obtain ⟨x, hx⟩ := PX.allowed_zero_nonempty
    obtain ⟨y, hy⟩ := PY.allowed_zero_nonempty
    exact ⟨0, interleave x y (StepShuffle.canonical 0 0),
      interleave_mem_isBoxOf hx hy (StepShuffle.canonical 0 0)⟩
  dropLast_mem {_ _} hz := hz.dropLast
  dropFirst_mem {_ _} hz := hz.dropFirst

@[simp, grind =] theorem PathComplex.mem_boxProd_allowed_iff (PX : PathComplex X)
    (PY : PathComplex Y) {r : ℕ} {z : RegularPath (X × Y) r} :
    z ∈ (PX.boxProd PY).allowed r ↔ z.IsBoxOf PX PY := by rfl

/-- Staircase interleaving of allowed paths lies in the box-product path complex. -/
theorem interleave_mem_boxProd_allowed {PX : PathComplex X} {PY : PathComplex Y} {p q : ℕ}
    {x : RegularPath X p} {y : RegularPath Y q} (hx : x ∈ PX.allowed p) (hy : y ∈ PY.allowed q)
    (σ : StepShuffle p q) : interleave x y σ ∈ (PX.boxProd PY).allowed (p + q) :=
  interleave_mem_isBoxOf hx hy σ

end BoxProdPathComplex
end PathHomology

namespace Digraph
section BoxProd
open PathHomology
variable {X : Type u} {Y : Type v}

/-- The GLMY path complex of a Cartesian box product of loopless digraphs equals the box product
of their path complexes:
`(GX.boxProd GY).pathComplex = (GX.pathComplex).boxProd (GY.pathComplex)`. -/
theorem pathComplex_boxProd [Nonempty X] [Nonempty Y] (GX : Digraph X)
    (GY : Digraph Y) (hGX : GX.IsLoopless) (hGY : GY.IsLoopless) :
    (GX.boxProd GY).pathComplex (hGX.boxProd hGY) =
      (GX.pathComplex hGX).boxProd (GY.pathComplex hGY) := by
  ext r z
  rw [Digraph.mem_pathComplex_allowed_iff, PathComplex.mem_boxProd_allowed_iff,
    RegularPath.isBoxOf_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hz : z.val.IsStepLike := ElementaryPath.isStepLike_iff.mpr fun k ↦ by
      rcases (GX.boxProd_adj GY _ _).mp (h k) with ⟨_, hy⟩ | ⟨hx, _⟩
      exacts [Or.inr hy, Or.inl hx]
    refine ⟨hz, Digraph.mem_pathComplex_allowed_iff.mpr fun i ↦ ?_,
      Digraph.mem_pathComplex_allowed_iff.mpr fun j ↦ ?_⟩
    · obtain ⟨k, hk, hcnt⟩ := exists_mem_countBefore_eq (xStepFinset z) i.val
        (by simpa only [projLeftLen_def] using i.isLt)
      rw [← stepLeftCount_eq_countBefore] at hcnt
      have hsucc : stepLeftCount z k.succ = i.val + 1 := by
        rw [stepLeftCount_eq_countBefore, countBefore_succ,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'), ← stepLeftCount_eq_countBefore, hcnt]
      have hi0 : (⟨stepLeftCount z k.castSucc,
          Nat.lt_succ_of_le (stepLeftCount_le z k.castSucc)⟩ :
          Fin (projLeftLen z + 1)) = i.castSucc := Fin.ext hcnt
      have hi1 : (⟨stepLeftCount z k.succ,
          Nat.lt_succ_of_le (stepLeftCount_le z k.succ)⟩ :
          Fin (projLeftLen z + 1)) = i.succ := Fin.ext hsucc
      rw [← hi0, projLeft_stepLeftCount, ← hi1, projLeft_stepLeftCount]
      rcases (GX.boxProd_adj GY _ _).mp (h k) with ⟨hadj, _⟩ | ⟨_, hadj⟩
      · exact hadj
      · exact absurd ((mem_xStepFinset_iff.mp hk)) (hGY.ne_of_adj hadj)
    · obtain ⟨k, hk, hcnt⟩ := exists_mem_countBefore_eq (xStepFinset z)ᶜ j.val
        (by simpa only [card_compl_xStepFinset] using j.isLt)
      rw [← stepRightCount_eq_countBefore_compl] at hcnt
      have hsucc : stepRightCount z k.succ = j.val + 1 := by
        rw [stepRightCount_eq_countBefore_compl, countBefore_succ,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'),
          ← stepRightCount_eq_countBefore_compl, hcnt]
      have hj0 : (⟨stepRightCount z k.castSucc,
          Nat.lt_succ_of_le (stepRightCount_le z k.castSucc)⟩ :
          Fin (projRightLen z + 1)) = j.castSucc := Fin.ext hcnt
      have hj1 : (⟨stepRightCount z k.succ,
          Nat.lt_succ_of_le (stepRightCount_le z k.succ)⟩ :
          Fin (projRightLen z + 1)) = j.succ := Fin.ext hsucc
      rw [← hj0, projRight_stepRightCount, ← hj1, projRight_stepRightCount]
      rcases (GX.boxProd_adj GY _ _).mp (h k) with ⟨_, hy⟩ | ⟨_, hadj⟩
      · exact absurd (mem_xStepFinset_iff.mpr hy) (Finset.mem_compl.mp hk)
      · exact hadj
  · rintro ⟨hz, hx, hy⟩ k
    rw [Digraph.mem_pathComplex_allowed_iff] at hx hy
    rw [Digraph.boxProd_adj]
    by_cases hk : k ∈ xStepFinset z
    · refine Or.inl ⟨?_, mem_xStepFinset_iff.mp hk⟩
      have hlt : stepLeftCount z k.castSucc < projLeftLen z := by
        rw [projLeftLen_def, stepLeftCount_eq_countBefore]
        exact countBefore_lt_card_of_mem hk
      let i : Fin (projLeftLen z) := ⟨stepLeftCount z k.castSucc, hlt⟩
      have hsucc : stepLeftCount z k.succ = i.val + 1 := by
        rw [stepLeftCount_eq_countBefore, countBefore_succ,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'), ← stepLeftCount_eq_countBefore]
      have hi0 : (⟨stepLeftCount z k.castSucc,
          Nat.lt_succ_of_le (stepLeftCount_le z k.castSucc)⟩ :
          Fin (projLeftLen z + 1)) = i.castSucc := rfl
      have hi1 : (⟨stepLeftCount z k.succ,
          Nat.lt_succ_of_le (stepLeftCount_le z k.succ)⟩ :
          Fin (projLeftLen z + 1)) = i.succ := Fin.ext hsucc
      have hadj := hx i
      rwa [← hi0, projLeft_stepLeftCount, ← hi1, projLeft_stepLeftCount] at hadj
    · refine Or.inr ⟨?_, ?_⟩
      · exact (RegularPath.step_dichotomy hz k).elim
          (fun ⟨_, hy'⟩ ↦ absurd (mem_xStepFinset_iff.mpr hy') hk) (fun ⟨hx', _⟩ ↦ hx')
      · have hk' : k ∈ (xStepFinset z)ᶜ := Finset.mem_compl.mpr hk
        have hlt : stepRightCount z k.castSucc < projRightLen z := by
          rw [← card_compl_xStepFinset, stepRightCount_eq_countBefore_compl]
          exact countBefore_lt_card_of_mem hk'
        let j : Fin (projRightLen z) := ⟨stepRightCount z k.castSucc, hlt⟩
        have hsucc : stepRightCount z k.succ = j.val + 1 := by
          rw [stepRightCount_eq_countBefore_compl, countBefore_succ,
            ite_eq_left_iff.mpr (fun h' ↦ absurd hk' h'),
            ← stepRightCount_eq_countBefore_compl]
        have hj0 : (⟨stepRightCount z k.castSucc,
            Nat.lt_succ_of_le (stepRightCount_le z k.castSucc)⟩ :
            Fin (projRightLen z + 1)) = j.castSucc := rfl
        have hj1 : (⟨stepRightCount z k.succ,
            Nat.lt_succ_of_le (stepRightCount_le z k.succ)⟩ :
            Fin (projRightLen z + 1)) = j.succ := Fin.ext hsucc
        have hadj := hy j
        rwa [← hj0, projRight_stepRightCount, ← hj1, projRight_stepRightCount] at hadj

end BoxProd
end Digraph

namespace PathHomology
section AllowedInvariantAndLeibniz
variable {V : Type*} {X : Type u} {Y : Type v}

theorem RegularPathSpace.cast_mem_allowedSubmodule_iff {P : PathComplex V}
    {R : Type*} [CommRing R] {p q : ℕ} (h : p = q) {v : RegularPathSpace R V p} :
    RegularPathSpace.cast R h v ∈ P.allowedSubmodule R q ↔ v ∈ P.allowedSubmodule R p := by
  subst h; simp

@[simp] theorem RegularPathSpace.cast_mem_invariantSubmodule_iff {P : PathComplex V}
    {R : Type*} [CommRing R] {p q : ℕ} (h : p = q) {v : RegularPathSpace R V p} :
    RegularPathSpace.cast R h v ∈ P.invariantSubmodule R q ↔ v ∈ P.invariantSubmodule R p := by
  subst h; simp

/-- Linear equivalence reindexing `P.invariantSubmodule R p` along `h : p = q`. -/
noncomputable def PathComplex.invariantCast (P : PathComplex V) (R : Type*) [CommRing R]
    {p q : ℕ} (h : p = q) : P.invariantSubmodule R p ≃ₗ[R] P.invariantSubmodule R q where
  toFun v := ⟨RegularPathSpace.cast R h v.val,
    (RegularPathSpace.cast_mem_invariantSubmodule_iff h).mpr v.property⟩
  invFun w := ⟨RegularPathSpace.cast R h.symm w.val,
    (RegularPathSpace.cast_mem_invariantSubmodule_iff h.symm).mpr w.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv v := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)

@[simp, grind =] theorem PathComplex.invariantCast_coe (P : PathComplex V) (R : Type*)
    [CommRing R] {p q : ℕ} (h : p = q) (v : P.invariantSubmodule R p) :
    (P.invariantCast R h v : RegularPathSpace R V q) = RegularPathSpace.cast R h v.val := by rfl

@[simp] theorem PathComplex.invariantCast_rfl (P : PathComplex V) (R : Type*) [CommRing R]
    (p : ℕ) : P.invariantCast R (rfl : p = p) = LinearEquiv.refl R _ := by
  ext v; simp

@[simp] theorem PathComplex.invariantCast_symm (P : PathComplex V) (R : Type*) [CommRing R]
    {p q : ℕ} (h : p = q) : (P.invariantCast R h).symm = P.invariantCast R h.symm := by
  subst h; simp

@[simp] theorem PathComplex.invariantCast_cast (P : PathComplex V) (R : Type*) [CommRing R]
    {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (v : P.invariantSubmodule R p) :
    P.invariantCast R h₂ (P.invariantCast R h₁ v) = P.invariantCast R (h₁.trans h₂) v := by
  subst h₁ h₂; simp

/-- Compatibility of `invariantBoundary` with degree reindexing `invariantCast`. -/
theorem PathComplex.invariantBoundary_invariantCast (P : PathComplex V) (R : Type*) [CommRing R]
    {p q : ℕ} (h : p = q) (v : P.invariantSubmodule R (p + 1)) :
    P.invariantBoundary R q (P.invariantCast R (congrArg (· + 1) h) v) =
      P.invariantCast R h (P.invariantBoundary R p v) := by
  subst h; simp

/-- The cross product of allowed regular chains is allowed in the box product. -/
theorem crossProduct_mem_allowedSubmodule {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type*} [CommRing R] {p q : ℕ} {u : RegularPathSpace R X p}
    {v : RegularPathSpace R Y q} (hu : u ∈ PX.allowedSubmodule R p)
    (hv : v ∈ PY.allowedSubmodule R q) :
    crossProduct R p q u v ∈ (PX.boxProd PY).allowedSubmodule R (p + q) := by
  rw [PathComplex.allowedSubmodule_eq_span] at hu hv
  refine Submodule.span_induction (p := fun u _ ↦ crossProduct R p q u v ∈
      (PX.boxProd PY).allowedSubmodule R (p + q))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha) hu
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ crossProduct R p q (regBasisElem R x) v ∈
      (PX.boxProd PY).allowedSubmodule R (p + q))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hv
  rintro _ ⟨y, hy, rfl⟩
  rw [crossProduct_regBasisElem]
  exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _
    ((PX.boxProd PY).regBasisElem_mem_allowedSubmodule
      (interleave_mem_boxProd_allowed hx hy σ))

/-- The cross product of $\partial$-invariant chains is $\partial$-invariant in the box product.
-/
theorem crossProduct_mem_invariantSubmodule {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type*} [CommRing R] {p q : ℕ} {u : RegularPathSpace R X p}
    {v : RegularPathSpace R Y q} (hu : u ∈ PX.invariantSubmodule R p)
    (hv : v ∈ PY.invariantSubmodule R q) :
    crossProduct R p q u v ∈ (PX.boxProd PY).invariantSubmodule R (p + q) := by
  have huA := PX.invariantSubmodule_le_allowedSubmodule R p hu
  have hvA := PY.invariantSubmodule_le_allowedSubmodule R q hv
  cases p with
  | zero =>
    cases q with
    | zero =>
      rw [PathComplex.invariantSubmodule_zero]
      exact crossProduct_mem_allowedSubmodule huA hvA
    | succ q' =>
      rw [← RegularPathSpace.cast_mem_invariantSubmodule_iff (Nat.zero_add (q' + 1)),
        PathComplex.mem_invariantSubmodule_succ, RegularPathSpace.cast_mem_allowedSubmodule_iff]
      refine ⟨crossProduct_mem_allowedSubmodule huA hvA, ?_⟩
      rw [regularBoundary_crossProduct_zero_succ, RegularPathSpace.cast_mem_allowedSubmodule_iff]
      exact crossProduct_mem_allowedSubmodule huA (PY.mem_invariantSubmodule_succ.mp hv).2
  | succ p' =>
    cases q with
    | zero =>
      rw [PathComplex.mem_invariantSubmodule_succ]
      refine ⟨crossProduct_mem_allowedSubmodule huA hvA, ?_⟩
      rw [regularBoundary_crossProduct_succ_zero]
      exact crossProduct_mem_allowedSubmodule (PX.mem_invariantSubmodule_succ.mp hu).2 hvA
    | succ q' =>
      change crossProduct R (p' + 1) (q' + 1) u v ∈
        (PX.boxProd PY).invariantSubmodule R (p' + 1 + q' + 1)
      rw [PathComplex.mem_invariantSubmodule_succ]
      refine ⟨crossProduct_mem_allowedSubmodule huA hvA, ?_⟩
      rw [regularBoundary_crossProduct_succ_succ]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · rw [RegularPathSpace.cast_mem_allowedSubmodule_iff]
        exact crossProduct_mem_allowedSubmodule (PX.mem_invariantSubmodule_succ.mp hu).2 hvA
      · exact crossProduct_mem_allowedSubmodule huA (PY.mem_invariantSubmodule_succ.mp hv).2

/-- Bilinear cross product restricted to $\partial$-invariant chain spaces:
$\Omega_p(P_X; R) \otimes_R \Omega_q(P_Y; R) \to \Omega_{p+q}(P_X \Box P_Y; R)$. -/
noncomputable def invariantCrossProduct (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type*) [CommRing R] (p q : ℕ) :
    PX.invariantSubmodule R p →ₗ[R] PY.invariantSubmodule R q →ₗ[R]
      (PX.boxProd PY).invariantSubmodule R (p + q) where
  toFun u :=
    { toFun := fun v ↦
        ⟨crossProduct R p q u.val v.val, crossProduct_mem_invariantSubmodule u.property v.property⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add (crossProduct R p q u.val) v₁.val v₂.val)
      map_smul' := fun r v ↦ Subtype.ext (map_smul (crossProduct R p q u.val) r v.val) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun (map_add (crossProduct R p q) u₁.val u₂.val) v.val)
  map_smul' r u := LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun (map_smul (crossProduct R p q) r u.val) v.val)

@[simp, grind =] theorem invariantCrossProduct_coe (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type*) [CommRing R] {p q : ℕ} (u : PX.invariantSubmodule R p)
    (v : PY.invariantSubmodule R q) :
    (invariantCrossProduct PX PY R p q u v : RegularPathSpace R (X × Y) (p + q)) =
      crossProduct R p q u.val v.val := by rfl

/-- Graded Leibniz boundary identity on `invariantCrossProduct` in bidegree `(p + 1, 0)`. -/
theorem invariantBoundary_invariantCrossProduct_succ_zero (PX : PathComplex X)
    (PY : PathComplex Y) (R : Type*) [CommRing R] {p : ℕ}
    (u : PX.invariantSubmodule R (p + 1)) (v : PY.invariantSubmodule R 0) :
    (PX.boxProd PY).invariantBoundary R p (invariantCrossProduct PX PY R (p + 1) 0 u v) =
      invariantCrossProduct PX PY R p 0 (PX.invariantBoundary R p u) v := by
  apply Subtype.ext
  rw [PathComplex.invariantBoundary_coe, invariantCrossProduct_coe, invariantCrossProduct_coe,
    PathComplex.invariantBoundary_coe, regularBoundary_crossProduct_succ_zero]

/-- Graded Leibniz boundary identity on `invariantCrossProduct` in bidegree `(0, q + 1)`. -/
theorem invariantBoundary_invariantCrossProduct_zero_succ (PX : PathComplex X)
    (PY : PathComplex Y) (R : Type*) [CommRing R] {q : ℕ}
    (u : PX.invariantSubmodule R 0) (v : PY.invariantSubmodule R (q + 1)) :
    (PX.boxProd PY).invariantBoundary R q
        ((PX.boxProd PY).invariantCast R (Nat.zero_add (q + 1))
          (invariantCrossProduct PX PY R 0 (q + 1) u v)) =
      (PX.boxProd PY).invariantCast R (Nat.zero_add q)
        (invariantCrossProduct PX PY R 0 q u (PY.invariantBoundary R q v)) := by
  apply Subtype.ext; simp [regularBoundary_crossProduct_zero_succ]

/-- Graded Leibniz boundary identity on `invariantCrossProduct` in bidegree `(p + 1, q + 1)`. -/
theorem invariantBoundary_invariantCrossProduct_succ_succ (PX : PathComplex X)
    (PY : PathComplex Y) (R : Type*) [CommRing R] {p q : ℕ}
    (u : PX.invariantSubmodule R (p + 1)) (v : PY.invariantSubmodule R (q + 1)) :
    (PX.boxProd PY).invariantBoundary R (p + 1 + q)
        (invariantCrossProduct PX PY R (p + 1) (q + 1) u v) =
      (PX.boxProd PY).invariantCast R (Nat.succ_add p q).symm
        (invariantCrossProduct PX PY R p (q + 1) (PX.invariantBoundary R p u) v) +
      (-1 : R) ^ (p + 1) •
        invariantCrossProduct PX PY R (p + 1) q u (PY.invariantBoundary R q v) := by
  apply Subtype.ext; simp [regularBoundary_crossProduct_succ_succ]

/-- Linear equivalence reindexing `(P.chainComplex R).X i` along `h : i = j`. -/
noncomputable def PathComplex.chainCast (P : PathComplex V) (R : Type w) [CommRing R]
    {i j : ℤ} (h : i = j) : ((P.chainComplex R).X i) ≃ₗ[R] ((P.chainComplex R).X j) := by
  subst h; exact LinearEquiv.refl R _

@[simp] theorem PathComplex.chainCast_rfl (P : PathComplex V) (R : Type w) [CommRing R]
    (i : ℤ) : P.chainCast R (rfl : i = i) = LinearEquiv.refl R _ := by rfl

@[simp] theorem PathComplex.chainCast_symm (P : PathComplex V) (R : Type w) [CommRing R]
    {i j : ℤ} (h : i = j) : (P.chainCast R h).symm = P.chainCast R h.symm := by
  subst h; rfl

@[simp] theorem PathComplex.chainCast_cast (P : PathComplex V) (R : Type w) [CommRing R]
    {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) (v : (P.chainComplex R).X i) :
    P.chainCast R h₂ (P.chainCast R h₁ v) = P.chainCast R (h₁.trans h₂) v := by
  subst h₁ h₂; rfl

/-- Compatibility of `chainCast` with `invariantCast` in nonnegative degrees. -/
theorem PathComplex.chainCast_ofNat (P : PathComplex V) (R : Type w) [CommRing R]
    {p q : ℕ} (h : p = q) (v : P.invariantSubmodule R p) :
    P.chainCast R (congrArg Int.ofNat h) v = P.invariantCast R h v := by
  subst h; rw [PathComplex.invariantCast_rfl]; rfl

/-- `ℤ`-graded bilinear cross product on GLMY chain complexes, matching `invariantCrossProduct` in
nonnegative degrees and vanishing whenever `i < 0` or `j < 0`. -/
noncomputable def chainCrossProduct (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] :
    (i j : ℤ) → ((PX.chainComplex R).X i) →ₗ[R] ((PY.chainComplex R).X j) →ₗ[R]
      (((PX.boxProd PY).chainComplex R).X (i + j))
  | Int.ofNat p, Int.ofNat q => invariantCrossProduct PX PY R p q
  | Int.negSucc _, _ => 0
  | Int.ofNat _, Int.negSucc _ => 0

@[simp] theorem chainCrossProduct_ofNat (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] (p q : ℕ) (u : PX.invariantSubmodule R p)
    (v : PY.invariantSubmodule R q) :
    chainCrossProduct PX PY R (p : ℤ) (q : ℤ) u v = invariantCrossProduct PX PY R p q u v := by
  rfl

@[simp] theorem chainCrossProduct_neg_left (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] {i : ℤ} (hi : i < 0) (j : ℤ) :
    chainCrossProduct PX PY R i j = 0 := by
  cases i with
  | ofNat _ => rw [Int.ofNat_eq_natCast] at hi; exact absurd hi (by omega)
  | negSucc _ => rfl

@[simp] theorem chainCrossProduct_neg_right (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] (i : ℤ) {j : ℤ} (hj : j < 0) :
    chainCrossProduct PX PY R i j = 0 := by
  cases i with
  | negSucc _ => rfl
  | ofNat _ =>
    cases j with
    | ofNat _ => rw [Int.ofNat_eq_natCast] at hj; exact absurd hj (by omega)
    | negSucc _ => rfl

end AllowedInvariantAndLeibniz
end PathHomology
