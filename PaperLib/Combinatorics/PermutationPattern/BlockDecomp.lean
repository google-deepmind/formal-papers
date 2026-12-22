module

public import PaperLib.Combinatorics.PermutationPattern.Fishburn
public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf

/-!
# Block Decomposition of `(231, 321)`-Avoiding Permutations

Structural prefix characterization and canonical block decomposition of `(231, 321)`-avoiding
permutations on `Fin n`. Every `(231, 321)`-avoiding permutation `ω : Equiv.Perm (Fin n)` of
positive length with `k = (ω 0).val` maps `1 ≤ i ≤ k` to `i - 1` and maps `k < i` into
`{k + 1, ..., n - 1}`, splitting uniquely as the direct sum `headLastPerm k ⊕ τ` of the cyclic
prefix block `[k, 0, 1, ..., k - 1]` and a smaller `(231, 321)`-avoiding permutation `τ` of
length `n - 1 - k`.

## Main declarations

- `Equiv.Perm.castPerm`, `Equiv.Perm.castPerm_apply`, `Equiv.Perm.castPerm_injective`,
  `Equiv.Perm.castPerm_castPerm`, `Equiv.Perm.castPerm_refl`, `Equiv.Perm.castPerm_one`,
  `Equiv.Perm.containsPattern_castPerm_iff`, `Equiv.Perm.avoidsPattern_castPerm_iff`: casting
  permutations along size equalities `m = n` and pattern-avoidance invariance.
- `Equiv.Perm.one_avoidsPattern_perm231`, `Equiv.Perm.one_avoidsPattern_perm321`: avoidance of
  `231` and `321` by the identity permutation.
- `Equiv.Perm.headLastPerm`: the cyclic prefix block `[k, 0, 1, ..., k - 1]` on `Fin (k + 1)`,
  with evaluation and avoidance theorems for `231`, `321`, `132`, `213`, `2143`, and `312`
  (`iff k ≤ 1`).
- `Equiv.Perm.avoids_perm231_perm321_prefix_structure`, `Equiv.Perm.tailPermOfAvoids`,
  `Equiv.Perm.eq_castPerm_directSum_tailPermOfAvoids`, `Equiv.Perm.tailPermOfAvoids_avoids`,
  `Equiv.Perm.avoids231And321DecompEquiv`, `Equiv.Perm.decomp_eq_of_avoids`,
  `Equiv.Perm.castPerm_eq_of_directSum_headLastPerm`, `Equiv.Perm.eq_castPerm_of_castPerm_eq`:
  exact prefix structure, tail extraction, and canonical sigma-type block-decomposition
  bijection for `S_n(231, 321)` (`0 < n`).
- `Equiv.Perm.headLastPerm_and_decomp_fin4_witnesses`: concrete `Fin 4` `by decide` witnesses
  for `headLastPerm` and `avoids231And321DecompEquiv`.

## References

* Yujie Du, Philip B. Zhang, *Enumerations of some pattern-avoiding Fishburn permutations*,
  arXiv:2302.13767 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section CastAndPermHelpers

/-- Cast a permutation along a size equality `m = n` via `Fin.castOrderIso`. -/
@[expose] def castPerm {m n : ℕ} (h : m = n) : Perm (Fin m) ≃ Perm (Fin n) :=
  Equiv.permCongr (Fin.castOrderIso h).toEquiv

/-- Definitional unfolding of `Equiv.Perm.castPerm`. -/
theorem castPerm_def {m n : ℕ} (h : m = n) :
    castPerm h = Equiv.permCongr (Fin.castOrderIso h).toEquiv :=
  rfl

@[simp, grind =] theorem castPerm_apply {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) (x : Fin n) :
    castPerm h σ x = (σ (x.cast h.symm)).cast h :=
  rfl

/-- Casting permutations along `m = n` is injective. -/
theorem castPerm_injective {m n : ℕ} (h : m = n) : Function.Injective (@castPerm m n h) :=
  (castPerm h).injective

/-- Transitivity of `castPerm` along composed size equalities `a = b` and `b = c`. -/
theorem castPerm_castPerm {a b c : ℕ} (h1 : a = b) (h2 : b = c) (σ : Perm (Fin a)) :
    castPerm h2 (castPerm h1 σ) = castPerm (h1.trans h2) σ := by
  subst h1 h2
  ext x
  simp [castPerm]

/-- Casting along a reflexive size equality is the identity. -/
theorem castPerm_refl {a : ℕ} (h : a = a) (σ : Perm (Fin a)) : castPerm h σ = σ := by
  ext x
  simp [castPerm]

/-- Casting the identity permutation along `m = n` yields the identity permutation. -/
theorem castPerm_one {m n : ℕ} (h : m = n) : castPerm h 1 = 1 := by
  subst h
  ext x
  simp [castPerm]

/-- The identity permutation on `Fin n` avoids `231`. -/
theorem one_avoidsPattern_perm231 (n : ℕ) :
    (1 : Perm (Fin n)).AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPattern_perm231_iff]
  intro a b c hab hbc ⟨hca, _⟩
  simp only [Perm.one_apply] at hca
  exact lt_asymm (hab.trans hbc) hca

/-- The identity permutation on `Fin n` avoids `321`. -/
theorem one_avoidsPattern_perm321 (n : ℕ) :
    (1 : Perm (Fin n)).AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff]
  intro a b c hab hbc ⟨hcb, _⟩
  simp only [Perm.one_apply] at hcb
  exact lt_asymm hbc hcb

/-- Casting preserves and reflects pattern containment. -/
theorem containsPattern_castPerm_iff {m n : ℕ} (h : m = n) (σ : Perm (Fin m))
    (π : PatternPerm) : (castPerm h σ).ContainsPattern π ↔ σ.ContainsPattern π := by
  have hid : castPerm (rfl : m = m) σ = σ := castPerm_refl rfl σ
  subst h
  rw [hid]

/-- Casting preserves and reflects pattern avoidance. -/
@[grind =] theorem avoidsPattern_castPerm_iff {m n : ℕ} (h : m = n) (σ : Perm (Fin m))
    (π : PatternPerm) : (castPerm h σ).AvoidsPattern π ↔ σ.AvoidsPattern π :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_castPerm_iff h σ π).not.trans (avoidsPattern_iff _ _).symm)

end CastAndPermHelpers

section HeadLastPerm

/-- The cyclic prefix block `[k, 0, 1, ..., k - 1]` of length `k + 1`, sending `0 ↦ Fin.last k`
and `i.succ ↦ i.castSucc`. -/
@[expose] def headLastPerm (k : ℕ) : Perm (Fin (k + 1)) where
  toFun := Fin.cases (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv y := by cases y using Fin.lastCases <;> simp

/-- Definitional unfolding of `Equiv.Perm.headLastPerm` on elements of `Fin (k + 1)`. -/
theorem headLastPerm_def (k : ℕ) (x : Fin (k + 1)) :
    headLastPerm k x = Fin.cases (Fin.last k) Fin.castSucc x :=
  rfl

@[simp, grind =] theorem headLastPerm_zero (k : ℕ) : headLastPerm k 0 = Fin.last k :=
  rfl

@[simp, grind =] theorem headLastPerm_succ (k : ℕ) (i : Fin k) :
    headLastPerm k i.succ = i.castSucc :=
  rfl

@[simp, grind =] theorem headLastPerm_symm_last (k : ℕ) :
    (headLastPerm k).symm (Fin.last k) = 0 := by
  simp [headLastPerm]

@[simp, grind =] theorem headLastPerm_symm_castSucc (k : ℕ) (i : Fin k) :
    (headLastPerm k).symm i.castSucc = i.succ := by
  simp [headLastPerm]

@[simp, grind =] theorem headLastPerm_zero_eq_one : headLastPerm 0 = 1 := by
  ext x
  fin_cases x
  rfl

/-- For any positive index `i : Fin (k + 1)`, `(headLastPerm k i).val = i.val - 1`. -/
theorem val_headLastPerm_of_pos {k : ℕ} {i : Fin (k + 1)} (hi : 0 < i.val) :
    (headLastPerm k i).val = i.val - 1 := by
  obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (Fin.lt_def.mpr hi))
  simp

private lemma headLastPerm_lt_of_pos {k : ℕ} {a b : Fin (k + 1)} (ha : 0 < a.val) (hab : a < b) :
    headLastPerm k a < headLastPerm k b := by
  have hb : 0 < b.val := lt_trans ha hab
  rw [Fin.lt_def, val_headLastPerm_of_pos ha, val_headLastPerm_of_pos hb]
  have hab' : a.val < b.val := hab
  omega

/-- The cyclic prefix block `headLastPerm k` avoids `231` for all `k`. -/
theorem headLastPerm_avoidsPattern_perm231 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPattern_perm231_iff]
  intro a b c hab hbc ⟨hca, habv⟩
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [headLastPerm_zero] at habv
    exact not_lt_of_ge (Fin.le_last _) habv
  · exact lt_asymm (headLastPerm_lt_of_pos (Nat.pos_of_ne_zero ha0) (hab.trans hbc)) hca

/-- The cyclic prefix block `headLastPerm k` avoids `321` for all `k`. -/
theorem headLastPerm_avoidsPattern_perm321 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff]
  intro a b c hab hbc ⟨hcb, _⟩
  have hb : 0 < b.val := lt_of_le_of_lt (Nat.zero_le a.val) hab
  exact lt_asymm (headLastPerm_lt_of_pos hb hbc) hcb

/-- The cyclic prefix block `headLastPerm k` avoids `132` for all `k`. -/
theorem headLastPerm_avoidsPattern_perm132 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff]
  intro a b c hab hbc ⟨hac, hcb⟩
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [headLastPerm_zero] at hac
    exact not_lt_of_ge (Fin.le_last _) hac
  · exact lt_asymm (headLastPerm_lt_of_pos (lt_trans (Nat.pos_of_ne_zero ha0) hab) hbc) hcb

/-- The cyclic prefix block `headLastPerm k` avoids `213` for all `k`. -/
theorem headLastPerm_avoidsPattern_perm213 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm213 := by
  rw [avoidsPattern_perm213_iff]
  intro a b c hab hbc ⟨hba, hac⟩
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [headLastPerm_zero] at hac
    exact not_lt_of_ge (Fin.le_last _) hac
  · exact lt_asymm (headLastPerm_lt_of_pos (Nat.pos_of_ne_zero ha0) hab) hba

/-- The cyclic prefix block `headLastPerm k` avoids `2143` for all `k`. -/
theorem headLastPerm_avoidsPattern_perm2143 (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm2143 := by
  rw [avoidsPattern_perm2143_iff]
  intro a b c d hab _ _ ⟨hba, had, _⟩
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [headLastPerm_zero] at had
    exact not_lt_of_ge (Fin.le_last _) had
  · exact lt_asymm (headLastPerm_lt_of_pos (Nat.pos_of_ne_zero ha0) hab) hba

/-- The cyclic prefix block `headLastPerm k` avoids `312` iff `k ≤ 1`. -/
theorem headLastPerm_avoidsPattern_perm312_iff (k : ℕ) :
    (headLastPerm k).AvoidsPattern PatternPerm.perm312 ↔ k ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    have hk2 : 2 ≤ k := by omega
    let i0 : Fin (k + 1) := ⟨0, by omega⟩
    let i1 : Fin (k + 1) := ⟨1, by omega⟩
    let i2 : Fin (k + 1) := ⟨2, by omega⟩
    have h01 : i0 < i1 := Fin.lt_def.mpr Nat.zero_lt_one
    have h12 : i1 < i2 := Fin.lt_def.mpr Nat.one_lt_two
    refine (avoidsPattern_perm312_iff (headLastPerm k)).mp h i0 i1 i2 h01 h12 ⟨?_, ?_⟩
    · rw [Fin.lt_def, val_headLastPerm_of_pos (by dsimp [i1]; decide),
        val_headLastPerm_of_pos (by dsimp [i2]; decide)]
      dsimp [i1, i2]
      decide
    · have hi0 : i0 = 0 := Fin.ext rfl
      rw [hi0, headLastPerm_zero, Fin.lt_def, Fin.val_last,
        val_headLastPerm_of_pos (by dsimp [i2]; decide)]
      dsimp [i2]
      omega
  · intro hk
    exact avoidsPattern_of_lt (headLastPerm k) (by simp only [PatternPerm.size_perm312]; omega)

end HeadLastPerm

section BlockDecomposition

/-- **Prefix structure of `S_n(231, 321)`**: for `0 < n`, any `(231, 321)`-avoiding permutation
`ω : Perm (Fin n)` with `k = (ω ⟨0, hn⟩).val` satisfies `(ω i).val = i.val - 1` for `1 ≤ i ≤ k`
and `k < (ω i).val` for `k < i`. -/
theorem avoids_perm231_perm321_prefix_structure {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    (∀ i : Fin n, 1 ≤ i.val → i.val ≤ (ω ⟨0, hn⟩).val → (ω i).val = i.val - 1) ∧
      (∀ i : Fin n, (ω ⟨0, hn⟩).val < i.val → (ω ⟨0, hn⟩).val < (ω i).val) := by
  let k : ℕ := (ω ⟨0, hn⟩).val
  have hk_lt : k < n := (ω ⟨0, hn⟩).isLt
  have hstep : ∀ {q p : Fin n}, ⟨0, hn⟩ < q → q < p → (ω p).val < k → ω q < ω p := by
    intro q p h0q hqp hp_lt
    rcases lt_or_gt_of_ne (fun h ↦ hqp.ne (ω.injective h)) with hqp_v | hpq_v
    · exact hqp_v
    · exfalso
      have hne0 : ω q ≠ ω ⟨0, hn⟩ := fun h ↦ h0q.ne' (ω.injective h)
      rcases lt_or_gt_of_ne hne0 with hq0 | h0q_v
      · exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, hn⟩ q p h0q hqp ⟨hpq_v, hq0⟩
      · exact (avoidsPattern_perm231_iff ω).mp h231 ⟨0, hn⟩ q p h0q hqp
          ⟨Fin.lt_def.mpr hp_lt, h0q_v⟩
  let A : Finset (Fin n) := Finset.univ.filter fun p ↦ (ω p).val < k
  let B : Finset (Fin n) := Finset.univ.filter fun p ↦ 1 ≤ p.val ∧ p.val ≤ k
  have hA_card : A.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun p _ ↦ (ω p).val)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p₁ _ p₂ _ heq ↦ ω.injective (Fin.ext heq)) ?_
    intro v hv
    have hv_lt : v < k := Finset.mem_range.mp hv
    refine ⟨ω.symm ⟨v, hv_lt.trans hk_lt⟩, ?_,
      congrArg Fin.val (ω.apply_symm_apply ⟨v, hv_lt.trans hk_lt⟩)⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hv_lt
  have hB_card : B.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun p _ ↦ p.val - 1) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Fin.ext (by omega)
    · intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      exact ⟨⟨j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  have hA_sub_B : A ⊆ B := by
    intro p hp
    have hp_val : (ω p).val < k := (Finset.mem_filter.mp hp).2
    have hp_pos : 1 ≤ p.val := Nat.pos_of_ne_zero fun h0 ↦ by
      have hpeq : p = ⟨0, hn⟩ := Fin.ext h0
      rw [hpeq] at hp_val
      exact lt_irrefl k hp_val
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_pos, ?_⟩
    by_contra hp_gt
    let C : Finset (Fin n) := Finset.univ.filter fun q ↦ 1 ≤ q.val ∧ q.val ≤ p.val
    have hC_sub_A : C ⊆ A := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      rcases eq_or_lt_of_le hq'.2 with hqp | hqp
      · have hqeq : q = p := Fin.ext hqp
        exact hqeq ▸ hp
      · have h0q : ⟨0, hn⟩ < q := Fin.lt_def.mpr (by dsimp; omega)
        have hlt := hstep h0q (Fin.lt_def.mpr hqp) hp_val
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt hp_val⟩
    have hC_card : C.card = p.val := by
      rw [← Finset.card_range p.val]
      refine Finset.card_bij (fun q _ ↦ q.val - 1) ?_ ?_ ?_
      · intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        exact Fin.ext (by omega)
      · intro j hj
        have hj_lt : j < p.val := Finset.mem_range.mp hj
        have hp_lt : p.val < n := p.isLt
        exact ⟨⟨j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have hle := Finset.card_le_card hC_sub_A
    omega
  have hAB : A = B := Finset.eq_of_subset_of_card_le hA_sub_B (by omega)
  constructor
  · intro i hi1 hik
    let f : Fin k → Fin k := fun j ↦ ⟨(ω ⟨j.val + 1, by omega⟩).val, by
      have hm : (⟨j.val + 1, by omega⟩ : Fin n) ∈ A := by
        rw [hAB]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      exact (Finset.mem_filter.mp hm).2⟩
    have hf_sm : StrictMono f := by
      intro a b hab
      have h0a : (⟨0, hn⟩ : Fin n) < ⟨a.val + 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hab' : (⟨a.val + 1, by omega⟩ : Fin n) < ⟨b.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; have : a.val < b.val := hab; omega)
      have hbm : (⟨b.val + 1, by omega⟩ : Fin n) ∈ A := by
        rw [hAB]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      exact Fin.lt_def.mpr (hstep h0a hab' (Finset.mem_filter.mp hbm).2)
    have hfeq : f ⟨i.val - 1, by omega⟩ = ⟨i.val - 1, by omega⟩ :=
      congrFun hf_sm.eq_id ⟨i.val - 1, by omega⟩
    have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin k).val + 1, by omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    simpa [f, hidx] using congrArg Fin.val hfeq
  · intro i hik
    have hi_not_B : i ∉ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hAB] at hi_not_B
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not_B
    have hne : i ≠ ⟨0, hn⟩ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
    have hvne : ω i ≠ ω ⟨0, hn⟩ := fun h ↦ hne (ω.injective h)
    exact lt_of_le_of_ne hi_not_B fun heq ↦ hvne (Fin.ext heq.symm)

/-- The upper-block tail permutation `τ : Perm (Fin (n - 1 - (ω ⟨0, hn⟩).val))` extracted from a
`(231, 321)`-avoiding permutation `ω : Perm (Fin n)` (`0 < n`). -/
@[expose] def tailPermOfAvoids {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n))
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    Perm (Fin (n - 1 - (ω ⟨0, hn⟩).val)) :=
  let k := ω ⟨0, hn⟩
  have hk_lt : k.val < n := k.isLt
  have hst := avoids_perm231_perm321_prefix_structure hn h231 h321
  have hval_gt : ∀ x : Fin n, k.val < (ω x).val → k.val < x.val := fun x hx ↦ by
    by_contra hle
    by_cases hx0 : x.val = 0
    · have hxeq : x = ⟨0, hn⟩ := Fin.ext hx0
      rw [hxeq] at hx
      exact lt_irrefl k.val hx
    · have h1 := hst.1 x (Nat.pos_of_ne_zero hx0) (by omega)
      omega
  have hto_lt : ∀ j : Fin (n - 1 - k.val),
      (ω ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - (k.val + 1) <
        n - 1 - k.val := fun j ↦ by
    have hjlt := j.isLt
    have hs := hst.2 ⟨k.val + 1 + j.val, by omega⟩ (by dsimp; omega)
    have hlt := (ω ⟨k.val + 1 + j.val, by omega⟩).isLt
    omega
  have hinv_lt : ∀ v : Fin (n - 1 - k.val),
      (ω.symm ⟨k.val + 1 + v.val, by have := v.isLt; omega⟩).val - (k.val + 1) <
        n - 1 - k.val := fun v ↦ by
    have hvlt := v.isLt
    let x := ω.symm ⟨k.val + 1 + v.val, by omega⟩
    have hx_val : (ω x).val = k.val + 1 + v.val := congrArg Fin.val (ω.apply_symm_apply _)
    have hx_gt : k.val < x.val := hval_gt x (by omega)
    have hx_lt := x.isLt
    omega
  { toFun := fun j ↦
      ⟨(ω ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - (k.val + 1), hto_lt j⟩
    invFun := fun v ↦
      ⟨(ω.symm ⟨k.val + 1 + v.val, by have := v.isLt; omega⟩).val - (k.val + 1), hinv_lt v⟩
    left_inv := fun j ↦ Fin.ext <| by
      have hjlt := j.isLt
      have hs := hst.2 ⟨k.val + 1 + j.val, by omega⟩ (by dsimp; omega)
      have hidx : (⟨k.val + 1 + ((ω ⟨k.val + 1 + j.val, by omega⟩).val - (k.val + 1)),
          by omega⟩ : Fin n) = ω ⟨k.val + 1 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only
      rw [hidx, Equiv.symm_apply_apply]
      dsimp
      omega
    right_inv := fun v ↦ Fin.ext <| by
      have hvlt := v.isLt
      let x := ω.symm ⟨k.val + 1 + v.val, by omega⟩
      have hx_val : (ω x).val = k.val + 1 + v.val := congrArg Fin.val (ω.apply_symm_apply _)
      have hx_gt : k.val < x.val := hval_gt x (by omega)
      have hidx : (⟨k.val + 1 + (x.val - (k.val + 1)), by omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rw [hidx, hx_val]
      omega }

/-- Pointwise value formula for `tailPermOfAvoids`. -/
theorem tailPermOfAvoids_val {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n))
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (j : Fin (n - 1 - (ω ⟨0, hn⟩).val)) :
    (tailPermOfAvoids hn ω h231 h321 j).val =
      (ω ⟨(ω ⟨0, hn⟩).val + 1 + j.val, by have := j.isLt; omega⟩).val -
        ((ω ⟨0, hn⟩).val + 1) :=
  rfl

/-- Recovery identity: any `(231, 321)`-avoiding `ω : Perm (Fin n)` (`0 < n`) equals
`castPerm hkn (directSum (headLastPerm (ω ⟨0, hn⟩).val) (tailPermOfAvoids hn ω h231 h321))`. -/
theorem eq_castPerm_directSum_tailPermOfAvoids {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    let k := ω ⟨0, hn⟩
    have hkn : k.val + 1 + (n - 1 - k.val) = n := by have := k.isLt; omega
    ω = castPerm hkn (directSum (headLastPerm k.val) (tailPermOfAvoids hn ω h231 h321)) := by
  intro k hkn
  have hst := avoids_perm231_perm321_prefix_structure hn h231 h321
  ext x
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  dsimp only [Fin.val_cast]
  split_ifs with hx
  · by_cases hx0 : x.val = 0
    · have hxeq : x = ⟨0, hn⟩ := Fin.ext hx0
      subst hxeq
      have h0 : (⟨0, hx⟩ : Fin (k.val + 1)) = 0 := Fin.ext rfl
      rw [h0, headLastPerm_zero, Fin.val_last]
    · rw [val_headLastPerm_of_pos (by dsimp; omega)]
      exact hst.1 x (Nat.pos_of_ne_zero hx0) (by omega)
  · have hs := hst.2 x (by omega)
    have hidx : (⟨k.val + 1 + (x.val - (k.val + 1)), by have := k.isLt; omega⟩ : Fin n) = x :=
      Fin.ext (by dsimp; omega)
    rw [tailPermOfAvoids_val]
    change (ω x).val = k.val + 1 + ((ω ⟨k.val + 1 + (x.val - (k.val + 1)), _⟩).val - (k.val + 1))
    rw [hidx]
    omega

/-- The extracted tail permutation `tailPermOfAvoids` also avoids `231` and `321`. -/
theorem tailPermOfAvoids_avoids {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    (tailPermOfAvoids hn ω h231 h321).AvoidsPattern PatternPerm.perm231 ∧
      (tailPermOfAvoids hn ω h231 h321).AvoidsPattern PatternPerm.perm321 := by
  have heq := eq_castPerm_directSum_tailPermOfAvoids hn h231 h321
  have hds := heq ▸ (⟨h231, h321⟩ :
    ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321)
  rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
    avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff] at hds
  exact ⟨hds.1.2, hds.2.2⟩

private lemma sigma_perm_eq {n : ℕ} {k₁ k₂ : Fin n}
    {τ₁ : {τ : Perm (Fin (n - 1 - k₁.val)) //
      τ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm321}}
    {τ₂ : {τ : Perm (Fin (n - 1 - k₂.val)) //
      τ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm321}}
    (hk : k₁ = k₂) (hτ : castPerm (by rw [hk]) τ₁.val = τ₂.val) :
    (⟨k₁, τ₁⟩ : Σ k : Fin n, {τ : Perm (Fin (n - 1 - k.val)) //
      τ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm321}) = ⟨k₂, τ₂⟩ := by
  subst hk
  congr 1
  exact Subtype.ext ((castPerm_refl rfl τ₁.val).symm.trans hτ)

/-- Uniqueness of the upper-block tail permutation under casted `headLastPerm` direct sums. -/
theorem castPerm_eq_of_directSum_headLastPerm {n k₁ k₂ m : ℕ} (hk : k₁ = k₂)
    (hm : n - 1 - k₁ = m) (h1 : k₁ + 1 + (n - 1 - k₁) = n) (h2 : k₂ + 1 + m = n)
    (τ₁ : Perm (Fin (n - 1 - k₁))) (τ₂ : Perm (Fin m))
    (heq : castPerm h1 (directSum (headLastPerm k₁) τ₁) =
      castPerm h2 (directSum (headLastPerm k₂) τ₂)) :
    castPerm hm τ₁ = τ₂ := by
  subst hk hm
  exact (directSum_inj.mp (castPerm_injective h1 heq)).2

/-- Head value of `castPerm h (directSum (headLastPerm k) τ)` is `k`. -/
theorem head_castPerm_directSum_headLastPerm {n k m : ℕ} (hn : 0 < n)
    (h : k + 1 + m = n) (τ : Perm (Fin m)) :
    (castPerm h (directSum (headLastPerm k) τ) ⟨0, hn⟩).val = k := by
  rw [castPerm_apply, Fin.val_cast, val_directSum]
  simp only [Fin.val_cast]
  split_ifs with hlt
  · have hz : (⟨0, hlt⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rw [hz, headLastPerm_zero, Fin.val_last]
  · omega

/-- Canonical block-decomposition bijection between `S_n(231, 321)` and
`Σ k : Fin n, S_{n - 1 - k}(231, 321)` for `0 < n`. -/
@[expose] def avoids231And321DecompEquiv (n : ℕ) (hn : 0 < n) :
    {ω : Perm (Fin n) //
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321} ≃
      Σ k : Fin n, {τ : Perm (Fin (n - 1 - k.val)) //
        τ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm321} where
  toFun ω :=
    ⟨ω.val ⟨0, hn⟩, ⟨tailPermOfAvoids hn ω.val ω.property.1 ω.property.2,
      tailPermOfAvoids_avoids hn ω.property.1 ω.property.2⟩⟩
  invFun p :=
    have hkn : p.1.val + 1 + (n - 1 - p.1.val) = n := by have := p.1.isLt; omega
    ⟨castPerm hkn (directSum (headLastPerm p.1.val) p.2.val), by
      rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
        avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
      exact ⟨⟨headLastPerm_avoidsPattern_perm231 p.1.val, p.2.property.1⟩,
        ⟨headLastPerm_avoidsPattern_perm321 p.1.val, p.2.property.2⟩⟩⟩
  left_inv ω := Subtype.ext
      (eq_castPerm_directSum_tailPermOfAvoids hn ω.property.1 ω.property.2).symm
  right_inv p := by
    rcases p with ⟨k, ⟨τ, h231, h321⟩⟩
    have hkn : k.val + 1 + (n - 1 - k.val) = n := by have := k.isLt; omega
    let ω : Perm (Fin n) := castPerm hkn (directSum (headLastPerm k.val) τ)
    have h0 : ω ⟨0, hn⟩ = k := Fin.ext (head_castPerm_directSum_headLastPerm hn hkn τ)
    have hω_av : ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
      dsimp [ω]
      rw [avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
        avoidsPattern_directSum_perm231_iff, avoidsPattern_directSum_perm321_iff]
      exact ⟨⟨headLastPerm_avoidsPattern_perm231 k.val, h231⟩,
        ⟨headLastPerm_avoidsPattern_perm321 k.val, h321⟩⟩
    refine sigma_perm_eq h0 ?_
    have hdecomp := eq_castPerm_directSum_tailPermOfAvoids hn hω_av.1 hω_av.2
    exact castPerm_eq_of_directSum_headLastPerm (congrArg Fin.val h0) (by rw [h0]) _ _ _ _
      hdecomp.symm

@[simp, grind =] theorem fst_avoids231And321DecompEquiv (n : ℕ) (hn : 0 < n)
    (ω : {ω : Perm (Fin n) //
      ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321}) :
    (avoids231And321DecompEquiv n hn ω).1 = ω.val ⟨0, hn⟩ :=
  rfl

@[simp, grind =] theorem coe_avoids231And321DecompEquiv_symm (n : ℕ) (hn : 0 < n)
    (p : Σ k : Fin n, {τ : Perm (Fin (n - 1 - k.val)) //
      τ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm321}) :
    ((avoids231And321DecompEquiv n hn).symm p : Perm (Fin n)) =
      castPerm (by have := p.1.isLt; omega : p.1.val + 1 + (n - 1 - p.1.val) = n)
        (directSum (headLastPerm p.1.val) p.2.val) :=
  rfl

/-- Block-decomposition recovery identity for `avoids231And321DecompEquiv`. -/
theorem decomp_eq_of_avoids {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (h231 : ω.AvoidsPattern PatternPerm.perm231) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    castPerm (by
        have := (avoids231And321DecompEquiv n hn ⟨ω, h231, h321⟩).1.isLt
        omega :
        (avoids231And321DecompEquiv n hn ⟨ω, h231, h321⟩).1.val + 1 +
          (n - 1 - (avoids231And321DecompEquiv n hn ⟨ω, h231, h321⟩).1.val) = n)
      (directSum
        (headLastPerm (avoids231And321DecompEquiv n hn ⟨ω, h231, h321⟩).1.val)
        (avoids231And321DecompEquiv n hn ⟨ω, h231, h321⟩).2.val) = ω := by
  have h := congrArg Subtype.val
    ((avoids231And321DecompEquiv n hn).symm_apply_apply ⟨ω, h231, h321⟩)
  rw [coe_avoids231And321DecompEquiv_symm] at h
  exact h

/-- Congruent direct-sum lifting from equal tail permutations under `castPerm`. -/
theorem eq_castPerm_of_castPerm_eq {n k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    (h1 : k₁ + 1 + m₁ = n) (h2 : k₂ + 1 + m₂ = n)
    (τ₁ : Perm (Fin m₁)) (τ₂ : Perm (Fin m₂)) (hτ : castPerm hm τ₁ = τ₂) :
    castPerm h1 (directSum (headLastPerm k₁) τ₁) =
      castPerm h2 (directSum (headLastPerm k₂) τ₂) := by
  subst hk hm hτ
  rfl

end BlockDecomposition

section Witnesses

/-- Concrete `Fin 4` evaluation witnesses for `headLastPerm 3` and the block decomposition
`avoids231And321DecompEquiv` on `(0 1)(2 3) = [1, 0, 3, 2]`. -/
theorem headLastPerm_and_decomp_fin4_witnesses :
    (headLastPerm 3 : Perm (Fin 4)) 0 = 3 ∧
      (headLastPerm 3 : Perm (Fin 4)) 1 = 0 ∧
      (headLastPerm 3 : Perm (Fin 4)) 2 = 1 ∧
      (headLastPerm 3 : Perm (Fin 4)) 3 = 2 ∧
      (avoids231And321DecompEquiv 4 (by decide)
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by decide⟩).1 = 1 ∧
      ((avoids231And321DecompEquiv 4 (by decide)).symm
        ⟨1, ⟨headLastPerm 1, by decide⟩⟩ : Perm (Fin 4)) =
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
  decide

end Witnesses

end Equiv.Perm
