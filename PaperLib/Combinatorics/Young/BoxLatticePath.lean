/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Young.BoxSymmetricDiff

import PaperLib.Combinatorics.Young.RowLens

/-!
# Lattice-Path Representation and First-Return Decomposition for `BoxDiagram`

This module develops the lattice-path bijection (`equivLatticePath`) for rectangular Young
diagrams `YoungDiagram.BoxDiagram a b`, the diagonal slice membership characterization
(`mem_iff_le_pathEastPrefix`), the East-prefix area metric identity
(`symmDiffCard_eq_sum_pathEastPrefix`), and the first-return decomposition recurrences for
balanced and nonnegative lattice-path pairs (`card_nonnegPathPairSet_rec`,
`card_balancedPathPairs_rec`, `sum_pairArea_nonneg_rec`, `sum_pairArea_balanced_rec`).

## Main declarations

- `YoungDiagram.BoxDiagram.northStepEmb`, `YoungDiagram.BoxDiagram.equivLatticePath`,
  `YoungDiagram.BoxDiagram.coe_equivLatticePath_apply`,
  `YoungDiagram.BoxDiagram.northStepEmb_equivLatticePath_symm`,
  `YoungDiagram.BoxDiagram.rowLen_equivLatticePath_symm_of_lt`,
  `YoungDiagram.BoxDiagram.rowLen_equivLatticePath_symm_of_ge`,
  `YoungDiagram.BoxDiagram.pathEastPrefix`: lattice-path representation of `BoxDiagram a b`
  (`false` = East, `true` = North), forward and inverse evaluation API, and East-step prefix count.
- `YoungDiagram.BoxDiagram.mem_iff_le_pathEastPrefix`,
  `YoungDiagram.BoxDiagram.mem_equivLatticePath_symm_iff`,
  `YoungDiagram.BoxDiagram.rowLen_equivLatticePath_symm_eq_card`,
  `YoungDiagram.BoxDiagram.symmDiffCard_eq_sum_pathEastPrefix`: diagonal slice characterizations
  and discrete area identity for `lam.1.symmDiffCard mu.1`.
- `YoungDiagram.BoxDiagram.balancedPathPairs`, `YoungDiagram.BoxDiagram.nonnegPathPairSet`,
  `YoungDiagram.BoxDiagram.pairArea`,
  `YoungDiagram.BoxDiagram.sum_pairArea_balancedPathPairs_eq_symmDiffSumDiag`: balanced and
  nonnegative lattice-path pairs, enclosed vertical area, and reduction of `symmDiffSumDiag a b`.
- `YoungDiagram.BoxDiagram.card_nonnegPathPairSet_rec`,
  `YoungDiagram.BoxDiagram.card_balancedPathPairs_rec`,
  `YoungDiagram.BoxDiagram.sum_pairArea_nonneg_rec`,
  `YoungDiagram.BoxDiagram.sum_pairArea_balanced_rec`: first-return decomposition recurrences.

## References

* Rebecca Bourn, William Q. Erickson, *Palindromicity of the numerator of a statistical
  generating function*, arXiv:2307.02652 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped symmDiff

namespace YoungDiagram

namespace BoxDiagram

/-! ### Lattice-path representation and slice metric -/

/-- Strictly increasing positions of North (`true`) steps along the lattice path of
`lam : BoxDiagram a b`, indexing rows from the bottom via `k ↦ lam.1.rowLen (a - 1 - k) + k`. -/
def northStepEmb {a b : ℕ} (lam : BoxDiagram a b) : Fin a ↪o Fin (a + b) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨lam.val.rowLen (a - 1 - k.val) + k.val, by
      have hk := k.isLt; have hle := lam.rowLen_le (a - 1 - k.val); omega⟩)
    (fun k₁ k₂ hk ↦ by
      rw [Fin.lt_def] at hk ⊢
      have hanti := lam.val.rowLen_anti (a - 1 - k₂.val) (a - 1 - k₁.val) (by omega)
      dsimp only; omega)

/-- Value of `northStepEmb lam k` in `ℕ`. -/
@[simp, grind =]
theorem coe_northStepEmb_apply {a b : ℕ} (lam : BoxDiagram a b) (k : Fin a) :
    (lam.northStepEmb k : ℕ) = lam.val.rowLen (a - 1 - k.val) + k.val := (rfl)

private theorem strictMono_fin_add_sub_le {m N : ℕ} (e : Fin m ↪o Fin N) {i j : Fin m}
    (hij : i ≤ j) : (e i : ℕ) + (j.val - i.val) ≤ (e j : ℕ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from hij)
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    let i₁ : Fin m := ⟨i.val + 1, by omega⟩
    have hstep : (e i : ℕ) < (e i₁ : ℕ) :=
      Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [i₁]; omega)))
    have hih := ih (i := i₁) (Fin.le_def.mpr (by dsimp [i₁]; omega)) (by dsimp [i₁]; omega)
    dsimp [i₁] at hstep hih; omega

private theorem antitone_pathRowLen {a b : ℕ} (e : Fin a ↪o Fin (a + b)) :
    Antitone (fun i : Fin a ↦ (e ⟨a - 1 - i.val, by omega⟩ : ℕ) - (a - 1 - i.val)) :=
  fun i₁ i₂ hi ↦ by
    have hi' : i₁.val ≤ i₂.val := hi
    have he := strictMono_fin_add_sub_le e
      (show (⟨a - 1 - i₂.val, by omega⟩ : Fin a) ≤ ⟨a - 1 - i₁.val, by omega⟩ by
        change a - 1 - i₂.val ≤ a - 1 - i₁.val; omega)
    dsimp only at he ⊢; omega

private theorem pathRowLen_le {a b : ℕ} (e : Fin a ↪o Fin (a + b)) (i : Fin a) :
    (e ⟨a - 1 - i.val, by omega⟩ : ℕ) - (a - 1 - i.val) ≤ b := by
  have hi := i.isLt
  have he := strictMono_fin_add_sub_le e
    (show (⟨a - 1 - i.val, by omega⟩ : Fin a) ≤ ⟨a - 1, by omega⟩ by
      change a - 1 - i.val ≤ a - 1; omega)
  have hlt := (e ⟨a - 1, by omega⟩).isLt
  dsimp only at he ⊢; omega

private theorem card_filter_true_add_false {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ p i = true).card +
      (Finset.univ.filter fun i : Fin n ↦ p i = false).card = n := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ p i = true)
  have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬ (p i = true)) =
      Finset.univ.filter fun i : Fin n ↦ p i = false := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  rwa [hneg, Finset.card_univ, Fintype.card_fin] at hpart

private theorem card_filter_fin_lt {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < t).card = t := by
  conv_rhs => rw [← Finset.card_range t]
  refine Finset.card_nbij Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
  · simp only [Finset.mem_coe, Finset.mem_range] at hx
    exact ⟨⟨x, hx.trans_le ht⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩

/-- A lattice path in `Fin (a + b) → Bool` with `b` East (`false`) steps has `a` North (`true`)
steps. -/
private theorem card_filter_true_of_card_filter_false {a b : ℕ} (p : Fin (a + b) → Bool)
    (hp : (Finset.univ.filter fun i ↦ p i = false).card = b) :
    (Finset.univ.filter fun i ↦ p i = true).card = a := by
  have ht := card_filter_true_add_false p; rw [hp] at ht; exact Nat.add_right_cancel ht

private def boxDiagramOfPath {a b : ℕ}
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b}) :
    BoxDiagram a b :=
  let e : Fin a ↪o Fin (a + b) := (Finset.univ.filter fun t ↦ p.val t = true).orderEmbOfFin
    (card_filter_true_of_card_filter_false p.val p.property)
  ⟨ofRowLensFin (fun i : Fin a ↦ (e ⟨a - 1 - i.val, by omega⟩ : ℕ) - (a - 1 - i.val))
      (antitone_pathRowLen e),
    fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le b)
      · rw [rowLen_ofRowLensFin _ _ ⟨0, ha⟩]; exact pathRowLen_le e ⟨0, ha⟩⟩⟩

/-- Canonical bijection between `BoxDiagram a b` and lattice paths from `(0, 0)` to `(b, a)`
encoded as `Fin (a + b) → Bool` (`false` = East, `true` = North) with exactly `b` East steps. -/
@[no_expose]
def equivLatticePath (a b : ℕ) :
    BoxDiagram a b ≃
      {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b} where
  toFun lam :=
    ⟨fun t ↦ decide (∃ k : Fin a, lam.northStepEmb k = t), by
      have ht := card_filter_true_add_false
        (fun t : Fin (a + b) ↦ decide (∃ k : Fin a, lam.northStepEmb k = t))
      have himg : (Finset.univ.filter fun t : Fin (a + b) ↦
          decide (∃ k : Fin a, lam.northStepEmb k = t) = true) =
          Finset.univ.image lam.northStepEmb := by ext t; simp
      rw [himg, Finset.card_image_of_injective _ lam.northStepEmb.injective, Finset.card_univ,
        Fintype.card_fin] at ht
      exact Nat.add_left_cancel ht⟩
  invFun := boxDiagramOfPath
  left_inv lam := by
    refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
    let p : Fin (a + b) → Bool := fun t ↦ decide (∃ k : Fin a, lam.northStepEmb k = t)
    have hS : (Finset.univ.filter fun t : Fin (a + b) ↦ p t = true).card = a := by
      have himg : (Finset.univ.filter fun t : Fin (a + b) ↦ p t = true) =
          Finset.univ.image lam.northStepEmb := by ext t; simp [p]
      rw [himg, Finset.card_image_of_injective _ lam.northStepEmb.injective, Finset.card_univ,
        Fintype.card_fin]
    have he : (Finset.univ.filter fun t : Fin (a + b) ↦ p t = true).orderEmbOfFin hS =
        lam.northStepEmb :=
      (Finset.orderEmbOfFin_unique' hS fun k ↦ by simp [p]).symm
    by_cases hi : i < a
    · change (ofRowLensFin _ _).rowLen i = lam.val.rowLen i
      rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, he, coe_northStepEmb_apply]
      dsimp only; rw [show a - 1 - (a - 1 - i) = i by omega]; omega
    · change (ofRowLensFin _ _).rowLen i = lam.val.rowLen i
      rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (not_lt.mp hi))]
  right_inv p := by
    refine Subtype.ext (funext fun t ↦ ?_)
    let S : Finset (Fin (a + b)) := Finset.univ.filter fun u ↦ p.val u = true
    have hS : S.card = a := card_filter_true_of_card_filter_false p.val p.property
    let e : Fin a ↪o Fin (a + b) := S.orderEmbOfFin hS
    have hnorth : (boxDiagramOfPath p).northStepEmb = e := by
      ext k; rw [coe_northStepEmb_apply]
      change (ofRowLensFin _ _).rowLen (a - 1 - k.val) + k.val = (e k : ℕ)
      rw [rowLen_ofRowLensFin _ _ ⟨a - 1 - k.val, by omega⟩]
      have h := strictMono_fin_add_sub_le e (Fin.le_def.mpr (Nat.zero_le k.val))
        (i := ⟨0, Nat.zero_lt_of_lt k.isLt⟩)
      dsimp only [S, e] at h ⊢
      simp only [show a - 1 - (a - 1 - k.val) = k.val by omega, Fin.eta]; omega
    change decide (∃ k : Fin a, (boxDiagramOfPath p).northStepEmb k = t) = p.val t
    rw [hnorth]
    by_cases hp : p.val t = true
    · have ht : (t : Fin (a + b)) ∈ (S : Set (Fin (a + b))) :=
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hp⟩)
      rw [← Finset.range_orderEmbOfFin S hS] at ht
      obtain ⟨k, hk⟩ := Set.mem_range.mp ht; rw [hp, decide_eq_true_eq]; exact ⟨k, hk⟩
    · rw [Bool.eq_false_iff.mpr hp, decide_eq_false_iff_not]
      rintro ⟨k, rfl⟩; exact hp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS k)).2

/-- Value of `(equivLatticePath a b lam).val` at step `t`. -/
@[simp, grind =]
theorem coe_equivLatticePath_apply (a b : ℕ) (lam : BoxDiagram a b) (t : Fin (a + b)) :
    (equivLatticePath a b lam).val t =
      decide (∃ k : Fin a, lam.val.rowLen (a - 1 - k.val) + k.val = t.val) := by
  change decide (∃ k : Fin a, lam.northStepEmb k = t) = _
  simp only [Fin.ext_iff, coe_northStepEmb_apply]

/-- The North-step order embedding of `(equivLatticePath a b).symm p` equals the increasing
enumeration `orderEmbOfFin` of the `true` steps of `p`. -/
@[simp]
theorem northStepEmb_equivLatticePath_symm (a b : ℕ)
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b}) :
    ((equivLatticePath a b).symm p).northStepEmb =
      (Finset.univ.filter fun t ↦ p.val t = true).orderEmbOfFin
        (by
          have ht := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (a + b)))) (p := fun t ↦ p.val t = true)
          simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at ht
          rw [p.property] at ht; exact Nat.add_right_cancel ht) := by
  refine Finset.orderEmbOfFin_unique'
    (card_filter_true_of_card_filter_false p.val p.property) fun k ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hp := congrFun (congrArg Subtype.val ((equivLatticePath a b).apply_symm_apply p))
    (((equivLatticePath a b).symm p).northStepEmb k)
  rw [← hp, coe_equivLatticePath_apply, decide_eq_true_eq]; exact ⟨k, rfl⟩

/-- For `i < a`, row `i` of `(equivLatticePath a b).symm p` has length
`e ⟨a - 1 - i, _⟩ - (a - 1 - i)`, where `e` is the increasing enumeration of the North (`true`)
steps of `p`. -/
theorem rowLen_equivLatticePath_symm_of_lt {a b : ℕ}
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b})
    {i : ℕ} (hi : i < a) :
    ((equivLatticePath a b).symm p).val.rowLen i =
      (((Finset.univ.filter fun t ↦ p.val t = true).orderEmbOfFin
        ((by
          have ht := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (a + b)))) (p := fun t ↦ p.val t = true)
          simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at ht
          rw [p.property] at ht; exact Nat.add_right_cancel ht) :
          (Finset.univ.filter fun t ↦ p.val t = true).card = a)) ⟨a - 1 - i, by omega⟩ : ℕ) -
        (a - 1 - i) := by
  have h := coe_northStepEmb_apply ((equivLatticePath a b).symm p) ⟨a - 1 - i, by omega⟩
  rw [northStepEmb_equivLatticePath_symm] at h; dsimp only at h
  rw [show a - 1 - (a - 1 - i) = i by omega] at h; omega

/-- Outside the `a` bounding rows (`a ≤ i`), `((equivLatticePath a b).symm p).val.rowLen i = 0`. -/
@[simp, grind =]
theorem rowLen_equivLatticePath_symm_of_ge {a b : ℕ}
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b})
    {i : ℕ} (hi : a ≤ i) :
    ((equivLatticePath a b).symm p).val.rowLen i = 0 :=
  rowLen_eq_zero_iff.mpr ((((equivLatticePath a b).symm p).colLen_zero_le).trans hi)

/-- Number of East (`false`) steps strictly before index `t` along a lattice path
`p : Fin n → Bool`. -/
def pathEastPrefix {n : ℕ} (p : Fin n → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = false).card

/-- Definitional unfolding of `BoxDiagram.pathEastPrefix`. -/
theorem pathEastPrefix_def {n : ℕ} (p : Fin n → Bool) (t : ℕ) :
    pathEastPrefix p t =
      (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = false).card := (rfl)

/-- Zero prefix of East steps vanishes. -/
@[simp]
theorem pathEastPrefix_zero {n : ℕ} (p : Fin n → Bool) : pathEastPrefix p 0 = 0 := by
  simp [pathEastPrefix_def]

/-- `pathEastPrefix p t` is bounded above by `t`. -/
theorem pathEastPrefix_le {n : ℕ} (p : Fin n → Bool) (t : ℕ) : pathEastPrefix p t ≤ t := by
  rw [pathEastPrefix_def]
  calc (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = false).card
      ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < t).card :=
        Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
    _ ≤ (Finset.range t).card :=
        Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ by simpa using (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
    _ = t := Finset.card_range t

/-- For `n ≤ t`, `pathEastPrefix p t` equals the total number of East steps of `p`. -/
theorem pathEastPrefix_of_ge {n : ℕ} (p : Fin n → Bool) {t : ℕ} (ht : n ≤ t) :
    pathEastPrefix p t = (Finset.univ.filter fun i : Fin n ↦ p i = false).card := by
  rw [pathEastPrefix_def]; congr 1; ext i; simp [i.isLt.trans_le ht]

/-- `pathEastPrefix p t` never exceeds the total East-step count of `p`. -/
theorem pathEastPrefix_le_total {n : ℕ} (p : Fin n → Bool) (t : ℕ) :
    pathEastPrefix p t ≤ (Finset.univ.filter fun i : Fin n ↦ p i = false).card := by
  rw [pathEastPrefix_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2

/-- Step recurrence for `pathEastPrefix` at `t < n`. -/
theorem pathEastPrefix_succ {n : ℕ} (p : Fin n → Bool) {t : ℕ} (ht : t < n) :
    pathEastPrefix p (t + 1) = pathEastPrefix p t + if p ⟨t, ht⟩ = false then 1 else 0 := by
  rw [pathEastPrefix_def, pathEastPrefix_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin n ↦ i.val < t + 1 ∧ p i = false)
    (p := fun i : Fin n ↦ i.val < t)
  have h1 : ((Finset.univ.filter fun i : Fin n ↦ i.val < t + 1 ∧ p i = false).filter
      fun i ↦ i.val < t) = Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = false := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hp⟩, hlt⟩ ↦ ⟨hlt, hp⟩, fun ⟨hlt, hp⟩ ↦ ⟨⟨by omega, hp⟩, hlt⟩⟩
  have h2 : ((Finset.univ.filter fun i : Fin n ↦ i.val < t + 1 ∧ p i = false).filter
      fun i ↦ ¬ i.val < t) = if p ⟨t, ht⟩ = false then {⟨t, ht⟩} else ∅ := by
    ext i; split_ifs with hpt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      refine ⟨fun ⟨⟨hlt, _⟩, hnlt⟩ ↦ by omega, fun hi ↦ ?_⟩
      have hi' : i = ⟨t, ht⟩ := Fin.ext hi
      subst hi'; exact ⟨⟨Nat.lt_succ_self t, hpt⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hlt, hp⟩, hnlt⟩
      have hi' : i = ⟨t, ht⟩ := Fin.ext (by dsimp only; omega)
      subst hi'; exact hpt hp
  rw [h1, h2] at hpart; split_ifs at hpart <;> simp_all

/-- Monotonicity of `pathEastPrefix p` in `t`. -/
theorem pathEastPrefix_mono {n : ℕ} (p : Fin n → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pathEastPrefix p t₁ ≤ pathEastPrefix p t₂ := by
  rw [pathEastPrefix_def, pathEastPrefix_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨hi.1.trans_le h, hi.2⟩

/-- For `t ≤ n`, East-prefix plus North-prefix up to `t` equals `t`. -/
theorem pathEastPrefix_add_north_eq {n : ℕ} (p : Fin n → Bool) {t : ℕ} (ht : t ≤ n) :
    pathEastPrefix p t +
      (Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = true).card = t := by
  rw [pathEastPrefix_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin n ↦ i.val < t) (p := fun i ↦ p i = false)
  have h1 : ((Finset.univ.filter fun i : Fin n ↦ i.val < t).filter fun i ↦ p i = false) =
      Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = false := by ext i; simp
  have h2 : ((Finset.univ.filter fun i : Fin n ↦ i.val < t).filter fun i ↦ ¬ (p i = false)) =
      Finset.univ.filter fun i : Fin n ↦ i.val < t ∧ p i = true := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
  rw [h1, h2, card_filter_fin_lt ht] at hpart
  exact hpart

/-- Lower bound `t - a ≤ pathEastPrefix p t` for any lattice path with `b` East steps in
`Fin (a + b)`. -/
theorem sub_le_pathEastPrefix {a b : ℕ} (p : Fin (a + b) → Bool)
    (hp : (Finset.univ.filter fun i ↦ p i = false).card = b) {t : ℕ} (ht : t ≤ a + b) :
    t - a ≤ pathEastPrefix p t := by
  have hsum := pathEastPrefix_add_north_eq p ht
  have hnorth_tot : (Finset.univ.filter fun i : Fin (a + b) ↦ p i = true).card = a := by
    have h := card_filter_true_add_false p; rw [hp] at h; exact Nat.add_right_cancel h
  have hnorth_le :
      (Finset.univ.filter fun i : Fin (a + b) ↦ i.val < t ∧ p i = true).card ≤ a := by
    calc
      (Finset.univ.filter fun i : Fin (a + b) ↦ i.val < t ∧ p i = true).card
        ≤ (Finset.univ.filter fun i : Fin (a + b) ↦ p i = true).card :=
          Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      _ = a := hnorth_tot
  omega

/-- **Slice lemma.** For `lam : BoxDiagram a b` and `i < a`, `j < b`, cell `(i, j)` lies in
`lam.val` if and only if `j + 1 ≤ pathEastPrefix (equivLatticePath a b lam).val (a + j - i)`. -/
theorem mem_iff_le_pathEastPrefix {a b : ℕ} (lam : BoxDiagram a b) {i j : ℕ}
    (hi : i < a) (hj : j < b) :
    (i, j) ∈ lam.val ↔ j + 1 ≤ pathEastPrefix (equivLatticePath a b lam).val (a + j - i) := by
  let p := (equivLatticePath a b lam).val
  let T := a + j - i
  have hsum := pathEastPrefix_add_north_eq p (by omega : T ≤ a + b)
  have hp_eq : ∀ t : Fin (a + b), p t = true ↔ ∃ k : Fin a, lam.northStepEmb k = t := fun t ↦ by
    dsimp [p]; rw [coe_equivLatticePath_apply, decide_eq_true_eq]
    simp only [Fin.ext_iff, coe_northStepEmb_apply]
  have hnorth : (Finset.univ.filter fun t : Fin (a + b) ↦ t.val < T ∧ p t = true).card =
      (Finset.univ.filter fun k : Fin a ↦ (lam.northStepEmb k : ℕ) < T).card := by
    refine (Finset.card_nbij (fun k : Fin a ↦ lam.northStepEmb k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ lam.northStepEmb.injective h) (fun t ht ↦ ?_)).symm
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
      exact ⟨hk, (hp_eq (lam.northStepEmb k)).mpr ⟨k, rfl⟩⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rcases (hp_eq t).mp ht.2 with ⟨k, rfl⟩; exact ⟨k, ht.1, rfl⟩
  let k₀ : Fin a := ⟨a - 1 - i, by omega⟩
  have hk_card :
      (Finset.univ.filter fun k : Fin a ↦ (lam.northStepEmb k : ℕ) < T).card ≤ k₀.val ↔
      T ≤ (lam.northStepEmb k₀ : ℕ) := by
    constructor
    · intro hle; by_contra! hlt
      have hsub : (Finset.univ.filter fun k : Fin a ↦ k.val ≤ k₀.val) ⊆
          Finset.univ.filter fun k : Fin a ↦ (lam.northStepEmb k : ℕ) < T := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lt_of_le_of_lt (lam.northStepEmb.monotone hk) hlt
      have hlt_eq : (Finset.univ.filter fun k : Fin a ↦ k.val ≤ k₀.val) =
          Finset.univ.filter fun k : Fin a ↦ k.val < k₀.val + 1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
      have hcard_le :
          (Finset.univ.filter fun k : Fin a ↦ k.val ≤ k₀.val).card = k₀.val + 1 := by
        rw [hlt_eq]; exact card_filter_fin_lt (by omega)
      have hcard := (Finset.card_le_card hsub).trans hle
      omega
    · intro hge
      have hsub : (Finset.univ.filter fun k : Fin a ↦ (lam.northStepEmb k : ℕ) < T) ⊆
          Finset.univ.filter fun k : Fin a ↦ k.val < k₀.val := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lam.northStepEmb.lt_iff_lt.mp (Fin.lt_def.mpr (lt_of_lt_of_le hk hge))
      exact (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt k₀.isLt.le)
  have hmem_emb : T ≤ (lam.northStepEmb k₀ : ℕ) ↔ (i, j) ∈ lam.val := by
    rw [coe_northStepEmb_apply, YoungDiagram.mem_iff_lt_rowLen]
    dsimp [T, k₀]; rw [show a - 1 - (a - 1 - i) = i by omega]; omega
  change (i, j) ∈ lam.val ↔ j + 1 ≤ pathEastPrefix p T
  rw [← hmem_emb, ← hk_card, ← hnorth]; dsimp [p, T, k₀] at hsum ⊢; omega

/-- Cell membership in `(equivLatticePath a b).symm p` inside the `a × b` bounding box: for
`i < a` and `j < b`, `(i, j)` lies in the diagram iff
`j + 1 ≤ pathEastPrefix p.val (a + j - i)`. -/
@[simp, grind =]
theorem mem_equivLatticePath_symm_iff {a b : ℕ}
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b})
    {i j : ℕ} (hi : i < a) (hj : j < b) :
    (i, j) ∈ ((equivLatticePath a b).symm p).val ↔
      j + 1 ≤ pathEastPrefix p.val (a + j - i) := by
  rw [mem_iff_le_pathEastPrefix ((equivLatticePath a b).symm p) hi hj,
    (equivLatticePath a b).apply_symm_apply]

/-- For `i < a`, row `i` of `(equivLatticePath a b).symm p` counts the columns `j < b` satisfying
`j + 1 ≤ pathEastPrefix p.val (a + j - i)`. -/
theorem rowLen_equivLatticePath_symm_eq_card {a b : ℕ}
    (p : {p : Fin (a + b) → Bool // (Finset.univ.filter fun i ↦ p i = false).card = b})
    {i : ℕ} (hi : i < a) :
    ((equivLatticePath a b).symm p).val.rowLen i =
      ((Finset.range b).filter fun j ↦ j + 1 ≤ pathEastPrefix p.val (a + j - i)).card := by
  have hle : ((equivLatticePath a b).symm p).val.rowLen i ≤ b :=
    ((equivLatticePath a b).symm p).rowLen_le i
  have hset : ((Finset.range b).filter fun j ↦ j + 1 ≤ pathEastPrefix p.val (a + j - i)) =
      Finset.range (((equivLatticePath a b).symm p).val.rowLen i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hjb, hp⟩ ↦ mem_iff_lt_rowLen.mp
      ((mem_equivLatticePath_symm_iff p hi hjb).mpr hp), fun hj ↦ ?_⟩
    have hjb : j < b := hj.trans_le hle
    exact ⟨hjb, (mem_equivLatticePath_symm_iff p hi hjb).mp (mem_iff_lt_rowLen.mpr hj)⟩
  rw [hset, Finset.card_range]

private lemma card_symmDiff_Ico {c e₁ e₂ : ℕ} (h₁ : c ≤ e₁) (h₂ : c ≤ e₂) :
    (Finset.Ico c e₁ ∆ Finset.Ico c e₂).card = Int.natAbs ((e₁ : ℤ) - e₂) := by
  have hinter : Finset.Ico c e₁ ∩ Finset.Ico c e₂ = Finset.Ico c (min e₁ e₂) := by
    ext j; simp only [Finset.mem_inter, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico c e₁ \ Finset.Ico c e₂)
      (Finset.Ico c e₂ \ Finset.Ico c e₁) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsum : (Finset.Ico c e₁ ∆ Finset.Ico c e₂).card +
      2 * (Finset.Ico c e₁ ∩ Finset.Ico c e₂).card = (e₁ - c) + (e₂ - c) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have hs1 := Finset.card_sdiff_add_card_inter (Finset.Ico c e₁) (Finset.Ico c e₂)
    have hs2 := Finset.card_sdiff_add_card_inter (Finset.Ico c e₂) (Finset.Ico c e₁)
    rw [Finset.inter_comm] at hs2; simp only [Nat.card_Ico] at hs1 hs2; omega
  rw [hinter, Nat.card_Ico] at hsum; omega

private lemma mem_boxTop_of_mem_symmDiff {a b : ℕ} {lam mu : BoxDiagram a b} {c : ℕ × ℕ}
    (hc : c ∈ lam.val.cells ∆ mu.val.cells) : c.1 < a ∧ c.2 < b := by
  rw [← mem_boxTop_iff]
  simp only [Finset.mem_symmDiff, mem_cells] at hc
  rcases hc with ⟨hc1, _⟩ | ⟨hc2, _⟩
  · exact lam.le_boxTop hc1
  · exact mu.le_boxTop hc2

/-- The symmetric difference cardinality `lam.val.symmDiffCard mu.val` equals the sum of vertical
distances `|E_p(t) - E_q(t)|` between the East-prefix profiles of their lattice paths over
`t ∈ {0, ..., a + b}`. -/
theorem symmDiffCard_eq_sum_pathEastPrefix {a b : ℕ} (lam mu : BoxDiagram a b) :
    lam.val.symmDiffCard mu.val =
      ∑ t ∈ Finset.range (a + b + 1),
        Int.natAbs ((pathEastPrefix (equivLatticePath a b lam).val t : ℤ) -
          pathEastPrefix (equivLatticePath a b mu).val t) := by
  rw [symmDiffCard_def]
  have hmaps : ∀ c ∈ lam.val.cells ∆ mu.val.cells,
      a + c.2 - c.1 ∈ Finset.range (a + b + 1) := by
    intro c hc; obtain ⟨hi, hj⟩ := mem_boxTop_of_mem_symmDiff hc
    rw [Finset.mem_range]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  let p := equivLatticePath a b lam; let q := equivLatticePath a b mu
  let e₁ := pathEastPrefix p.val t; let e₂ := pathEastPrefix q.val t
  have h1_ge : t - a ≤ e₁ := sub_le_pathEastPrefix p.val p.property ht_le
  have h2_ge : t - a ≤ e₂ := sub_le_pathEastPrefix q.val q.property ht_le
  have h1_le_t : e₁ ≤ t := pathEastPrefix_le p.val t
  have h2_le_t : e₂ ≤ t := pathEastPrefix_le q.val t
  have h1_le_b : e₁ ≤ b := (pathEastPrefix_le_total p.val t).trans_eq p.property
  have h2_le_b : e₂ ≤ b := (pathEastPrefix_le_total q.val t).trans_eq q.property
  rw [← card_symmDiff_Ico h1_ge h2_ge]
  refine Finset.card_bij (fun c _ ↦ c.2) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter] at hc
    obtain ⟨hi, hj⟩ := mem_boxTop_of_mem_symmDiff hc.1
    have h1_mem : c ∈ lam.val ↔ c.2 + 1 ≤ e₁ :=
      (mem_iff_le_pathEastPrefix lam hi hj).trans (by rw [hc.2])
    have h2_mem : c ∈ mu.val ↔ c.2 + 1 ≤ e₂ :=
      (mem_iff_le_pathEastPrefix mu hi hj).trans (by rw [hc.2])
    have hj_ge : t - a ≤ c.2 := by have := hc.2; omega
    have hsd := Finset.mem_symmDiff.mp hc.1
    simp only [mem_cells] at hsd
    simp only [Finset.mem_symmDiff, Finset.mem_Ico]
    rcases hsd with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
    · exact Or.inl ⟨⟨hj_ge, by have := h1_mem.mp hc1; omega⟩, fun h' ↦ (h2_mem.not.mp hc2) h'.2⟩
    · exact Or.inr ⟨⟨hj_ge, by have := h2_mem.mp hc2; omega⟩, fun h' ↦ (h1_mem.not.mp hc1) h'.2⟩
  · simp only [Finset.mem_filter] at hc₁ hc₂
    have hb₁ := mem_boxTop_of_mem_symmDiff hc₁.1
    have hb₂ := mem_boxTop_of_mem_symmDiff hc₂.1
    have hd₁ := hc₁.2; have hd₂ := hc₂.2; exact Prod.ext (by omega) h
  · simp only [Finset.mem_symmDiff, Finset.mem_Ico] at hj
    have hj_lt_max : j < max e₁ e₂ := by rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    have hj_lt_t : j < t := lt_of_lt_of_le hj_lt_max (max_le h1_le_t h2_le_t)
    have hj_lt_b : j < b := lt_of_lt_of_le hj_lt_max (max_le h1_le_b h2_le_b)
    have hj_ge : t - a ≤ j := by
      rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h1.1
      · exact h2.1
    let i := a + j - t
    have hi_lt : i < a := by dsimp [i]; omega
    have hdiag : a + j - i = t := by dsimp [i]; omega
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_symmDiff, mem_cells]
    refine ⟨?_, hdiag⟩
    have hlam := (mem_iff_le_pathEastPrefix lam hi_lt hj_lt_b).trans (by rw [hdiag])
    have hmu := (mem_iff_le_pathEastPrefix mu hi_lt hj_lt_b).trans (by rw [hdiag])
    rcases hj with ⟨⟨_, hlt1⟩, hn2⟩ | ⟨⟨_, hlt2⟩, hn1⟩
    · exact Or.inl ⟨hlam.mpr hlt1, fun h ↦ hn2 ⟨hj_ge, hmu.mp h⟩⟩
    · exact Or.inr ⟨hmu.mpr hlt2, fun h ↦ hn1 ⟨hj_ge, hlam.mp h⟩⟩

/-! ### Balanced and nonnegative lattice-path pairs and first-return decomposition -/

/-- Ordered pairs of lattice paths of length `a + b` each having exactly `b` East (`false`)
steps. -/
def balancedPathPairs (a b : ℕ) : Finset ((Fin (a + b) → Bool) × (Fin (a + b) → Bool)) :=
  Finset.univ.filter fun pq ↦
    (Finset.univ.filter fun i ↦ pq.1 i = false).card = b ∧
    (Finset.univ.filter fun i ↦ pq.2 i = false).card = b

/-- Definitional unfolding of `BoxDiagram.balancedPathPairs`. -/
theorem balancedPathPairs_def (a b : ℕ) :
    balancedPathPairs a b =
      Finset.univ.filter fun pq : (Fin (a + b) → Bool) × (Fin (a + b) → Bool) ↦
        (Finset.univ.filter fun i ↦ pq.1 i = false).card = b ∧
        (Finset.univ.filter fun i ↦ pq.2 i = false).card = b := (rfl)

/-- Membership characterization for `BoxDiagram.balancedPathPairs`. -/
@[simp, grind =]
theorem mem_balancedPathPairs {a b : ℕ} {pq : (Fin (a + b) → Bool) × (Fin (a + b) → Bool)} :
    pq ∈ balancedPathPairs a b ↔
      (Finset.univ.filter fun i ↦ pq.1 i = false).card = b ∧
      (Finset.univ.filter fun i ↦ pq.2 i = false).card = b := by
  simp [balancedPathPairs_def]

/-- Nonnegative balanced lattice-path pairs `(p, q)` satisfying
`pathEastPrefix q t ≤ pathEastPrefix p t` for all `t ≤ a + b`. -/
def nonnegPathPairSet (a b : ℕ) : Finset ((Fin (a + b) → Bool) × (Fin (a + b) → Bool)) :=
  (balancedPathPairs a b).filter fun pq ↦
    ∀ t ≤ a + b, pathEastPrefix pq.2 t ≤ pathEastPrefix pq.1 t

/-- Definitional unfolding of `BoxDiagram.nonnegPathPairSet`. -/
theorem nonnegPathPairSet_def (a b : ℕ) :
    nonnegPathPairSet a b =
      (balancedPathPairs a b).filter fun pq ↦
        ∀ t ≤ a + b, pathEastPrefix pq.2 t ≤ pathEastPrefix pq.1 t := (rfl)

/-- Membership characterization for `BoxDiagram.nonnegPathPairSet`. -/
@[simp, grind =]
theorem mem_nonnegPathPairSet {a b : ℕ} {pq : (Fin (a + b) → Bool) × (Fin (a + b) → Bool)} :
    pq ∈ nonnegPathPairSet a b ↔
      pq ∈ balancedPathPairs a b ∧ ∀ t ≤ a + b, pathEastPrefix pq.2 t ≤ pathEastPrefix pq.1 t := by
  simp [nonnegPathPairSet_def]

/-- Discrete vertical area `∑_{t=0}^n |E_p(t) - E_q(t)|` enclosed by a pair of lattice paths
`p, q : Fin n → Bool`. -/
def pairArea (n : ℕ) (pq : (Fin n → Bool) × (Fin n → Bool)) : ℕ :=
  ∑ t ∈ Finset.range (n + 1), Int.natAbs ((pathEastPrefix pq.1 t : ℤ) - pathEastPrefix pq.2 t)

/-- Definitional unfolding of `BoxDiagram.pairArea`. -/
theorem pairArea_def (n : ℕ) (pq : (Fin n → Bool) × (Fin n → Bool)) :
    pairArea n pq =
      ∑ t ∈ Finset.range (n + 1),
        Int.natAbs ((pathEastPrefix pq.1 t : ℤ) - pathEastPrefix pq.2 t) :=
  (rfl)

/-- On any pair of length `0`, `pairArea` vanishes. -/
@[simp]
theorem pairArea_zero (pq : (Fin 0 → Bool) × (Fin 0 → Bool)) : pairArea 0 pq = 0 := by
  simp [pairArea_def]

/-- Summing `pairArea (a + b)` over `balancedPathPairs a b` recovers `symmDiffSumDiag a b`. -/
theorem sum_pairArea_balancedPathPairs_eq_symmDiffSumDiag (a b : ℕ) :
    ∑ pq ∈ balancedPathPairs a b, pairArea (a + b) pq = symmDiffSumDiag a b := by
  rw [symmDiffSumDiag_def, symmDiffSum_def, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (fun pq ↦ (if h : pq ∈ balancedPathPairs a b then
      ((equivLatticePath a b).symm ⟨pq.1, (mem_balancedPathPairs.mp h).1⟩,
       (equivLatticePath a b).symm ⟨pq.2, (mem_balancedPathPairs.mp h).2⟩)
      else (boxBot a b, boxBot a b)))
    (fun lm ↦ ((equivLatticePath a b lm.1).val, (equivLatticePath a b lm.2).val))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun lm _ ↦ mem_balancedPathPairs.mpr ⟨(equivLatticePath a b lm.1).property,
      (equivLatticePath a b lm.2).property⟩)
    (fun pq hpq ↦ by simp only [hpq, ↓reduceDIte, Equiv.apply_symm_apply])
    (fun lm _ ↦ by
      have hl : ((equivLatticePath a b lm.1).val, (equivLatticePath a b lm.2).val) ∈
          balancedPathPairs a b :=
        mem_balancedPathPairs.mpr
          ⟨(equivLatticePath a b lm.1).property, (equivLatticePath a b lm.2).property⟩
      simp only [hl, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply])
    (fun pq hpq ↦ by
      simp only [hpq, ↓reduceDIte]
      have h1 : (equivLatticePath a b ((equivLatticePath a b).symm
          ⟨pq.1, (mem_balancedPathPairs.mp hpq).1⟩)).val = pq.1 := by simp
      have h2 : (equivLatticePath a b ((equivLatticePath a b).symm
          ⟨pq.2, (mem_balancedPathPairs.mp hpq).2⟩)).val = pq.2 := by simp
      symm; rw [symmDiffCard_eq_sum_pathEastPrefix, h1, h2, ← pairArea_def])

private def stepPairLists : ℕ → Finset (List (Bool × Bool))
  | 0 => {[]}
  | n + 1 =>
    ([ (false, false), (true, true), (false, true), (true, false) ].toFinset ×ˢ
      stepPairLists n).image fun p ↦ p.1 :: p.2

private lemma mem_stepPairLists {n : ℕ} {l : List (Bool × Bool)} :
    l ∈ stepPairLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [stepPairLists]
  | succ n ih =>
    cases l with
    | nil => simp [stepPairLists]
    | cons x xs =>
      simp only [stepPairLists, Finset.mem_image, Finset.mem_product, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false, ih, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨-, hlen⟩, _, rfl⟩; exact hlen
      · intro hlen; refine ⟨(x, xs), ⟨?_, hlen⟩, rfl, rfl⟩
        rcases x with ⟨_ | _, _ | _⟩ <;> simp

private def listEast₁ (l : List (Bool × Bool)) : ℕ := l.countP (fun x ↦ !x.1)

private def listEast₂ (l : List (Bool × Bool)) : ℕ := l.countP (fun x ↦ !x.2)

@[simp] private lemma listEast₁_nil : listEast₁ [] = 0 := rfl

@[simp] private lemma listEast₂_nil : listEast₂ [] = 0 := rfl

private lemma listEast₁_cons (x : Bool × Bool) (l : List (Bool × Bool)) :
    listEast₁ (x :: l) = (if x.1 = false then 1 else 0) + listEast₁ l := by
  simp [listEast₁, List.countP_cons]; cases x.1 <;> simp [Nat.add_comm]

private lemma listEast₂_cons (x : Bool × Bool) (l : List (Bool × Bool)) :
    listEast₂ (x :: l) = (if x.2 = false then 1 else 0) + listEast₂ l := by
  simp [listEast₂, List.countP_cons]; cases x.2 <;> simp [Nat.add_comm]

private lemma listEast₁_append (l₁ l₂ : List (Bool × Bool)) :
    listEast₁ (l₁ ++ l₂) = listEast₁ l₁ + listEast₁ l₂ := by
  simp [listEast₁, List.countP_append]

private lemma listEast₂_append (l₁ l₂ : List (Bool × Bool)) :
    listEast₂ (l₁ ++ l₂) = listEast₂ l₁ + listEast₂ l₂ := by
  simp [listEast₂, List.countP_append]

private lemma listEast₁_le_length (l : List (Bool × Bool)) : listEast₁ l ≤ l.length :=
  List.countP_le_length

private lemma listEast₂_le_length (l : List (Bool × Bool)) : listEast₂ l ≤ l.length :=
  List.countP_le_length

private def balLists (a b : ℕ) : Finset (List (Bool × Bool)) :=
  (stepPairLists (a + b)).filter fun l ↦ listEast₁ l = b ∧ listEast₂ l = b

private def nnLists (a b : ℕ) : Finset (List (Bool × Bool)) :=
  (balLists a b).filter fun l ↦ ∀ t ≤ l.length, listEast₂ (l.take t) ≤ listEast₁ (l.take t)

private def listArea (l : List (Bool × Bool)) : ℕ :=
  ∑ t ∈ Finset.range (l.length + 1), Int.natAbs ((listEast₁ (l.take t) : ℤ) - listEast₂ (l.take t))

private def toPairList {n : ℕ} (pq : (Fin n → Bool) × (Fin n → Bool)) : List (Bool × Bool) :=
  List.ofFn fun i : Fin n ↦ (pq.1 i, pq.2 i)

private def ofPairList (n : ℕ) (l : List (Bool × Bool)) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun i ↦ (l.getD i.val (false, false)).1, fun i ↦ (l.getD i.val (false, false)).2)

private lemma listEast_toPairList_take {n : ℕ} (pq : (Fin n → Bool) × (Fin n → Bool)) {t : ℕ}
    (ht : t ≤ n) :
    listEast₁ ((toPairList pq).take t) = pathEastPrefix pq.1 t ∧
    listEast₂ ((toPairList pq).take t) = pathEastPrefix pq.2 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
    have htake : (toPairList pq).take (t + 1) =
        (toPairList pq).take t ++ [(pq.1 ⟨t, ht⟩, pq.2 ⟨t, ht⟩)] := by
      rw [toPairList, List.take_add_one,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact ht), Option.toList_some]
      simp
    rw [htake, listEast₁_append, listEast₂_append, ih1, ih2, pathEastPrefix_succ pq.1 ht,
      pathEastPrefix_succ pq.2 ht]
    simp [listEast₁_cons, listEast₂_cons]

private lemma toPairList_ofPairList {n : ℕ} {l : List (Bool × Bool)} (h : l.length = n) :
    toPairList (ofPairList n l) = l :=
  List.ext_getElem (by simp [toPairList, h]) fun i _ hi2 ↦ by
    simp [toPairList, ofPairList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

private lemma sum_pair_eq_sum_list (a b : ℕ) (onlyNonneg : Bool) (useArea : Bool) :
    ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet a b else balancedPathPairs a b),
      (if useArea then pairArea (a + b) pq else 1) =
    ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b),
      (if useArea then listArea l else 1) := by
  refine Finset.sum_nbij' toPairList (ofPairList (a + b)) ?_ ?_ ?_ ?_ ?_
  · intro pq hpq
    have hbal : pq ∈ balancedPathPairs a b := by
      cases onlyNonneg <;> [exact hpq; exact (mem_nonnegPathPairSet.mp hpq).1]
    have hlen : (toPairList pq).length = a + b := List.length_ofFn
    have he := listEast_toPairList_take pq le_rfl
    rw [List.take_of_length_le hlen.le, pathEastPrefix_of_ge pq.1 le_rfl,
      pathEastPrefix_of_ge pq.2 le_rfl, (mem_balancedPathPairs.mp hbal).1,
      (mem_balancedPathPairs.mp hbal).2] at he
    have hmb : toPairList pq ∈ balLists a b := by
      simp only [balLists, Finset.mem_filter, mem_stepPairLists, hlen, he, and_self]
    cases onlyNonneg
    · exact hmb
    · simp only [↓reduceIte, mem_nonnegPathPairSet] at hpq
      simp only [↓reduceIte, nnLists, Finset.mem_filter, hlen]
      refine ⟨hmb, fun t ht ↦ ?_⟩
      rw [(listEast_toPairList_take pq ht).1, (listEast_toPairList_take pq ht).2]
      exact hpq.2 t ht
  · intro l hl
    have hbl : l ∈ balLists a b := by
      cases onlyNonneg <;> [exact hl; exact (Finset.mem_filter.mp hl).1]
    simp only [balLists, Finset.mem_filter, mem_stepPairLists] at hbl
    have he := listEast_toPairList_take (ofPairList (a + b) l) le_rfl
    rw [toPairList_ofPairList hbl.1, List.take_of_length_le hbl.1.le, pathEastPrefix_of_ge _ le_rfl,
      pathEastPrefix_of_ge _ le_rfl] at he
    have hbp : ofPairList (a + b) l ∈ balancedPathPairs a b :=
      mem_balancedPathPairs.mpr ⟨he.1.symm.trans hbl.2.1, he.2.symm.trans hbl.2.2⟩
    cases onlyNonneg
    · exact hbp
    · simp only [↓reduceIte, nnLists, Finset.mem_filter, hbl.1] at hl
      simp only [↓reduceIte, mem_nonnegPathPairSet]
      refine ⟨hbp, fun t ht ↦ ?_⟩
      have het := listEast_toPairList_take (ofPairList (a + b) l) ht
      rw [toPairList_ofPairList hbl.1] at het; rw [← het.1, ← het.2]; exact hl.2 t ht
  · intro pq _; ext i <;> simp [toPairList, ofPairList, List.getD_eq_getElem?_getD]
  · intro l hl
    have hbl : l ∈ balLists a b := by
      cases onlyNonneg <;> [exact hl; exact (Finset.mem_filter.mp hl).1]
    exact toPairList_ofPairList (mem_stepPairLists.mp (Finset.mem_filter.mp hbl).1)
  · intro pq _; cases useArea
    · rfl
    · simp only [↓reduceIte, pairArea_def, listArea]
      rw [show (toPairList pq).length = a + b from List.length_ofFn]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [(listEast_toPairList_take pq ht_le).1, (listEast_toPairList_take pq ht_le).2]

private lemma sum_lists_split {a b : ℕ} (hab : 0 < a + b) (onlyNonneg : Bool)
    (f : List (Bool × Bool) → ℕ) :
    ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b), f l =
      ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b).filter
        (fun l ↦ l.head? = some (false, false)), f l +
      ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b).filter
        (fun l ↦ l.head? = some (true, true)), f l +
      ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b).filter
        (fun l ↦ l.head? = some (false, true)), f l +
      ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b).filter
        (fun l ↦ l.head? = some (true, false)), f l := by
  let S := if onlyNonneg then nnLists a b else balLists a b
  have hne : ∀ l ∈ S, ∃ x, l.head? = some x := fun l hl ↦ by
    have hbl : l ∈ balLists a b := by
      cases onlyNonneg <;> [exact hl; exact (Finset.mem_filter.mp hl).1]
    have hlen : l.length = a + b := mem_stepPairLists.mp (Finset.mem_filter.mp hbl).1
    cases l with | nil => simp at hlen; omega | cons x _ => exact ⟨x, rfl⟩
  have h1 := (Finset.sum_filter_add_sum_filter_not S (fun l ↦ l.head? = some (false, false)) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (S.filter fun l ↦ ¬ l.head? = some (false, false)) (fun l ↦ l.head? = some (true, true)) f).symm
  have h3 := (Finset.sum_filter_add_sum_filter_not
    ((S.filter fun l ↦ ¬ l.head? = some (false, false)).filter
      fun l ↦ ¬ l.head? = some (true, true))
    (fun l ↦ l.head? = some (false, true)) f).symm
  have hff : (S.filter fun l ↦ ¬ l.head? = some (false, false)).filter
      (fun l ↦ l.head? = some (true, true)) = S.filter (fun l ↦ l.head? = some (true, true)) := by
    ext l; simp only [Finset.mem_filter]; aesop
  have hft : ((S.filter fun l ↦ ¬ l.head? = some (false, false)).filter
      fun l ↦ ¬ l.head? = some (true, true)).filter (fun l ↦ l.head? = some (false, true)) =
      S.filter (fun l ↦ l.head? = some (false, true)) := by
    ext l; simp only [Finset.mem_filter]; aesop
  have htf : ((S.filter fun l ↦ ¬ l.head? = some (false, false)).filter
      fun l ↦ ¬ l.head? = some (true, true)).filter (fun l ↦ ¬ l.head? = some (false, true)) =
      S.filter (fun l ↦ l.head? = some (true, false)) := by
    ext l; simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨⟨hl, hn1⟩, hn2⟩, hn3⟩ ↦ ?_,
      fun ⟨hl, h⟩ ↦ ⟨⟨⟨hl, by simp [h]⟩, by simp [h]⟩, by simp [h]⟩⟩
    obtain ⟨⟨_ | _, _ | _⟩, hx⟩ := hne l hl <;> simp_all
  rw [hff] at h2; rw [hft, htf] at h3; dsimp only [S] at h1 h2 h3; omega

private lemma sum_sameHead_eq {a b : ℕ} (step : Bool) (onlyNonneg : Bool) (useArea : Bool) :
    ∑ l ∈ (if onlyNonneg then nnLists a b else balLists a b).filter
        (fun l ↦ l.head? = some (step, step)),
      (if useArea then listArea l else 1) =
    if (if step then a else b) = 0 then 0 else
      let a' := if step then a - 1 else a; let b' := if step then b else b - 1
      ∑ l' ∈ (if onlyNonneg then nnLists a' b' else balLists a' b'),
        (if useArea then listArea l' else 1) := by
  by_cases h0 : (if step then a else b) = 0
  · simp only [h0, ↓reduceIte]
    refine Finset.sum_eq_zero fun l hl ↦ ?_; exfalso
    simp only [Finset.mem_filter] at hl
    have hbal : l ∈ balLists a b := by
      cases onlyNonneg <;> [exact hl.1; exact (Finset.mem_filter.mp hl.1).1]
    simp only [balLists, Finset.mem_filter, mem_stepPairLists] at hbal
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hl; rw [hl.2] at hbal
      cases step
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0; subst h0
        have := hbal.2.1; rw [listEast₁_cons] at this; simp at this
      · simp only [↓reduceIte] at h0; subst h0
        have := listEast₁_le_length xs; rw [List.length_cons, zero_add, listEast₁_cons] at hbal
        simp only [Bool.true_eq_false, ↓reduceIte, zero_add] at hbal; omega
  · simp only [h0, ↓reduceIte]
    let a' := if step then a - 1 else a; let b' := if step then b else b - 1
    refine Finset.sum_nbij' List.tail (fun l' ↦ (step, step) :: l') ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_filter] at hl
      have hbal : l ∈ balLists a b := by
        cases onlyNonneg <;> [exact hl.1; exact (Finset.mem_filter.mp hl.1).1]
      cases l with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hl
        have hx : x = (step, step) := hl.2; subst hx
        simp only [balLists, Finset.mem_filter, mem_stepPairLists, List.length_cons,
          listEast₁_cons, listEast₂_cons] at hbal
        have hbal' : xs ∈ balLists a' b' := by
          simp only [balLists, Finset.mem_filter, mem_stepPairLists]
          cases step <;> dsimp only [a', b'] at h0 ⊢ <;> simp_all <;> omega
        cases onlyNonneg
        · exact hbal'
        · simp only [↓reduceIte, nnLists, Finset.mem_filter, List.length_cons,
            List.tail_cons] at hl ⊢
          refine ⟨hbal', fun t ht ↦ ?_⟩
          have hxs_len := mem_stepPairLists.mp (Finset.mem_filter.mp hbal').1
          have hle := hl.1.2 (t + 1) (by omega)
          rw [List.take_succ_cons, listEast₁_cons, listEast₂_cons] at hle
          cases step <;> dsimp only at hle ⊢ <;> omega
    · intro l' hl'; simp only [Finset.mem_filter]
      have hbal' : l' ∈ balLists a' b' := by
        cases onlyNonneg <;> [exact hl'; exact (Finset.mem_filter.mp hl').1]
      simp only [balLists, Finset.mem_filter, mem_stepPairLists] at hbal'
      have hbal : (step, step) :: l' ∈ balLists a b := by
        simp only [balLists, Finset.mem_filter, mem_stepPairLists, List.length_cons,
          listEast₁_cons, listEast₂_cons]
        cases step <;> dsimp only [a', b'] at h0 hbal' ⊢ <;> simp_all <;> omega
      cases onlyNonneg
      · exact ⟨hbal, rfl⟩
      · simp only [↓reduceIte, nnLists, Finset.mem_filter] at hl' ⊢
        refine ⟨⟨hbal, fun t ht ↦ ?_⟩, rfl⟩
        cases t with
        | zero => simp
        | succ t =>
          rw [List.take_succ_cons, listEast₁_cons, listEast₂_cons]
          have hle := hl'.2 t (by simp at ht; omega); dsimp only; omega
    · intro l hl; simp only [Finset.mem_filter] at hl
      cases l with
      | nil => simp at hl
      | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hl; simp [hl.2]
    · intro _ _; rfl
    · intro l hl; cases useArea
      · rfl
      · simp only [Finset.mem_filter] at hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hl; rw [hl.2]
          simp only [↓reduceIte, listArea, List.length_cons, List.tail_cons]
          rw [Finset.sum_range_succ']
          simp only [List.take_zero, listEast₁_nil, listEast₂_nil, Nat.cast_zero, sub_self,
            Int.natAbs_zero, add_zero]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [List.take_succ_cons, listEast₁_cons, listEast₂_cons]; dsimp only; congr 1; omega

private lemma nnLists_NE_empty (a b : ℕ) :
    (nnLists a b).filter (fun l ↦ l.head? = some (true, false)) = ∅ := by
  ext l; simp only [Finset.mem_filter, nnLists, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨_, hnn⟩ hhead
  cases l with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; rw [hhead] at hnn
    have hle := hnn 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, listEast₁_cons, listEast₂_cons,
      listEast₁_nil, listEast₂_nil] at hle; simp at hle

private lemma listEast_map_swap (l : List (Bool × Bool)) :
    listEast₁ (l.map Prod.swap) = listEast₂ l ∧ listEast₂ (l.map Prod.swap) = listEast₁ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listEast₁_cons, listEast₂_cons, Prod.fst_swap, Prod.snd_swap,
      ih.1, ih.2, and_self]

private lemma mem_balLists_map_swap {a b : ℕ} {l : List (Bool × Bool)} (h : l ∈ balLists a b) :
    l.map Prod.swap ∈ balLists a b := by
  have h' := Finset.mem_filter.mp h
  simp only [balLists, Finset.mem_filter, mem_stepPairLists, List.length_map]
  exact ⟨mem_stepPairLists.mp h'.1, (listEast_map_swap l).1 ▸ h'.2.2,
    (listEast_map_swap l).2 ▸ h'.2.1⟩

private lemma sum_balLists_NE_eq_EN (a b : ℕ) (useArea : Bool) :
    ∑ l ∈ (balLists a b).filter (fun l ↦ l.head? = some (true, false)),
      (if useArea then listArea l else 1) =
    ∑ l ∈ (balLists a b).filter (fun l ↦ l.head? = some (false, true)),
      (if useArea then listArea l else 1) := by
  refine Finset.sum_nbij' (List.map Prod.swap) (List.map Prod.swap) ?_ ?_
    (fun l _ ↦ by simp [Function.comp_def]) (fun l _ ↦ by simp [Function.comp_def]) ?_
  · intro l hl; simp only [Finset.mem_filter] at hl ⊢
    refine ⟨mem_balLists_map_swap hl.1, ?_⟩
    cases l with | nil => simp at hl | cons x xs => simp_all
  · intro l hl; simp only [Finset.mem_filter] at hl ⊢
    refine ⟨mem_balLists_map_swap hl.1, ?_⟩
    cases l with | nil => simp at hl | cons x xs => simp_all
  · intro l _; cases useArea
    · rfl
    · simp only [↓reduceIte, listArea, List.length_map]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← List.map_take, (listEast_map_swap (l.take t)).1, (listEast_map_swap (l.take t)).2,
        ← Int.natAbs_neg, neg_sub]

private lemma balLists_EN_zero (a b : ℕ) (hz : a = 0 ∨ b = 0) :
    (balLists a b).filter (fun l ↦ l.head? = some (false, true)) = ∅ := by
  ext l; simp only [Finset.mem_filter, balLists, mem_stepPairLists, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨hlen, h1, h2⟩ hhead
  cases l with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; rw [hhead] at h1 h2 hlen
    rcases hz with rfl | rfl
    · have := listEast₂_le_length xs; rw [listEast₂_cons] at h2; simp at h2 hlen; omega
    · rw [listEast₁_cons] at h1; simp at h1

private noncomputable def listReturnTime (l : List (Bool × Bool)) : ℕ :=
  let S := (Finset.Icc 1 l.length).filter (fun t ↦ listEast₁ (l.take t) = listEast₂ (l.take t))
  if h : S.Nonempty then S.min' h else 2

private lemma list_firstReturn_spec {l : List (Bool × Bool)} (hlen : 0 < l.length)
    (heq : listEast₁ l = listEast₂ l) (hhead : l.head? = some (false, true)) :
    let k := listReturnTime l
    2 ≤ k ∧ k ≤ l.length ∧
    (∀ t, 1 ≤ t → t < k → listEast₂ (l.take t) < listEast₁ (l.take t)) ∧
    (∃ l₁ l₂, l = (false, true) :: l₁ ++ (true, false) :: l₂ ∧ l₁.length = k - 2 ∧
      listEast₁ l₁ = listEast₂ l₁ ∧
      (∀ t ≤ l₁.length, listEast₂ (l₁.take t) ≤ listEast₁ (l₁.take t))) := by
  let S := (Finset.Icc 1 l.length).filter (fun t ↦ listEast₁ (l.take t) = listEast₂ (l.take t))
  have hS : S.Nonempty := ⟨l.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlen, le_rfl⟩, by
    simpa [List.take_of_length_le] using heq⟩⟩
  have hk_def : listReturnTime l = S.min' hS := by simp [listReturnTime, S, hS]
  set k := S.min' hS
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hk_icc := Finset.mem_Icc.mp hk_mem.1
  have hk_eq : listEast₁ (l.take k) = listEast₂ (l.take k) := hk_mem.2
  rw [hk_def]
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hk_le_len : k ≤ xs.length + 1 := hk_icc.2
    have hk_ge2 : 2 ≤ k := by
      by_contra! hlt; have hk1 : k = 1 := by omega
      rw [hk1] at hk_eq; simp [listEast₁_cons, listEast₂_cons] at hk_eq
    have hlt_all : ∀ t, 1 ≤ t → t < k →
        listEast₂ (((false, true) :: xs).take t) < listEast₁ (((false, true) :: xs).take t) := by
      intro t ht1 htk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
      induction d with
      | zero => simp [listEast₁_cons, listEast₂_cons]
      | succ d ih =>
        have hlt_prev := ih (by omega)
        have hlt_len : 1 + d < ((false, true) :: xs).length := by
          change 1 + d < xs.length + 1; omega
        have htake := List.take_add_one (l := (false, true) :: xs) (i := 1 + d)
        rw [List.getElem?_eq_getElem hlt_len, Option.toList_some] at htake
        have hne : 1 + (d + 1) ∉ S := fun hmem ↦ by have := Finset.min'_le S _ hmem; omega
        simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and] at hne
        have hne' := hne ⟨by omega, by change 1 + (d + 1) ≤ xs.length + 1; omega⟩
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega, htake, listEast₁_append, listEast₂_append,
          listEast₁_cons, listEast₂_cons] at hne' ⊢
        simp only [listEast₁_nil, listEast₂_nil, add_zero] at hne' ⊢
        split_ifs at hne' ⊢ <;> omega
    have hlt_prev := hlt_all (k - 1) (by omega) (by omega)
    have htake_k : ((false, true) :: xs).take k = ((false, true) :: xs).take (k - 1) ++
        [((false, true) :: xs)[k - 1]'(by change k - 1 < xs.length + 1; omega)] := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by change k - 1 < xs.length + 1; omega),
        Option.toList_some]
    rw [htake_k, listEast₁_append, listEast₂_append, listEast₁_cons, listEast₂_cons] at hk_eq
    simp only [listEast₁_nil, listEast₂_nil, add_zero] at hk_eq
    have hk_pair : ((false, true) :: xs)[k - 1]'(by change k - 1 < xs.length + 1; omega) =
        (true, false) := by
      rcases hx : ((false, true) :: xs)[k - 1]'(by change k - 1 < xs.length + 1; omega) with
        ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂
      · simp only [hx, ↓reduceIte] at hk_eq; omega
      · simp only [hx, Bool.true_eq_false, ↓reduceIte, add_zero] at hk_eq; omega
      · rfl
      · simp only [hx, Bool.true_eq_false, ↓reduceIte, add_zero] at hk_eq; omega
    have hxs_prev : xs[k - 2]'(by omega) = (true, false) := by
      have hidx : ((false, true) :: xs)[(k - 2) + 1]'(by omega) =
          ((false, true) :: xs)[k - 1]'(by change k - 1 < xs.length + 1; omega) := by
        congr 1; omega
      rw [← List.getElem_cons_succ (a := (false, true)) (as := xs) (i := k - 2)
        (h := by simp; omega), hidx, hk_pair]
    have hlen_l1 : (xs.take (k - 2)).length = k - 2 := by
      rw [List.length_take]; exact Nat.min_eq_left (by omega)
    refine ⟨hk_ge2, hk_le_len, hlt_all, xs.take (k - 2), xs.drop (k - 1), ?_, hlen_l1, ?_, ?_⟩
    · have hdrop : xs.drop (k - 2) = (true, false) :: xs.drop (k - 1) := by
        rw [← hxs_prev, ← List.getElem_cons_drop (i := k - 2) (by omega)]; congr 2; omega
      rw [List.cons_append]; congr 1; rw [← hdrop, List.take_append_drop]
    · rw [hk_pair] at hk_eq; simp only [Bool.true_eq_false, ↓reduceIte, add_zero] at hk_eq
      rw [show k - 1 = (k - 2) + 1 by omega, List.take_succ_cons, listEast₁_cons,
        listEast₂_cons] at hk_eq
      simp at hk_eq; omega
    · intro t ht
      have hlt := hlt_all (t + 1) (by omega) (by rw [hlen_l1] at ht; omega)
      rw [List.take_succ_cons, listEast₁_cons, listEast₂_cons] at hlt
      rw [List.take_take, min_eq_left (by rw [hlen_l1] at ht; omega)]; simp at hlt; omega

private lemma take_splice_left (l₁ l₂ : List (Bool × Bool)) {t : ℕ} (ht : t ≤ l₁.length) :
    ((false, true) :: l₁ ++ (true, false) :: l₂).take (t + 1) = (false, true) :: l₁.take t := by
  rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length ht]

private lemma take_splice_right (l₁ l₂ : List (Bool × Bool)) (s : ℕ) :
    ((false, true) :: l₁ ++ (true, false) :: l₂).take (l₁.length + 2 + s) =
      ((false, true) :: l₁ ++ [(true, false)]) ++ l₂.take s := by
  rw [List.cons_append, show l₁.length + 2 + s = (l₁.length + (s + 1)) + 1 by omega,
    List.take_succ_cons, List.take_append, List.take_of_length_le (by omega),
    show l₁.length + (s + 1) - l₁.length = s + 1 by omega, List.take_succ_cons]
  simp only [List.cons_append, List.append_assoc, List.nil_append]

private lemma listEast_splice_prefix (l₁ : List (Bool × Bool)) :
    listEast₁ ((false, true) :: l₁ ++ [(true, false)]) = 1 + listEast₁ l₁ ∧
    listEast₂ ((false, true) :: l₁ ++ [(true, false)]) = listEast₂ l₁ + 1 := by
  rw [List.cons_append, listEast₁_cons, listEast₁_append, listEast₁_cons,
    listEast₂_cons, listEast₂_append, listEast₂_cons]; simp

private lemma listReturnTime_splice (l₁ l₂ : List (Bool × Bool)) (heq : listEast₁ l₁ = listEast₂ l₁)
    (hnn : ∀ t ≤ l₁.length, listEast₂ (l₁.take t) ≤ listEast₁ (l₁.take t)) :
    listReturnTime ((false, true) :: l₁ ++ (true, false) :: l₂) = l₁.length + 2 := by
  let l := (false, true) :: l₁ ++ (true, false) :: l₂
  let S := (Finset.Icc 1 l.length).filter (fun t ↦ listEast₁ (l.take t) = listEast₂ (l.take t))
  have htake_r : l.take (l₁.length + 2) = (false, true) :: l₁ ++ [(true, false)] := by
    simpa only [Nat.add_zero, List.take_zero, List.append_nil] using take_splice_right l₁ l₂ 0
  have heq_r : listEast₁ (l.take (l₁.length + 2)) = listEast₂ (l.take (l₁.length + 2)) := by
    rw [htake_r, (listEast_splice_prefix l₁).1, (listEast_splice_prefix l₁).2, heq]; omega
  have hlen_l : l₁.length + 2 ≤ l.length := by
    change l₁.length + 2 ≤ ((false, true) :: (l₁ ++ (true, false) :: l₂)).length
    simp only [List.length_cons, List.length_append]; omega
  have hS : S.Nonempty := ⟨l₁.length + 2, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hlen_l⟩, heq_r⟩⟩
  have hdef : listReturnTime l = S.min' hS := by
    change (if h : S.Nonempty then S.min' h else 2) = S.min' hS
    simp only [hS, ↓reduceDIte]
  change listReturnTime l = l₁.length + 2
  rw [hdef]
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hlen_l⟩, heq_r⟩)) (Finset.le_min' _ _ _ fun t ht ↦ ?_)
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht; by_contra! hlt
  have ht_le : t - 1 ≤ l₁.length := by omega
  have htake : l.take t = (false, true) :: l₁.take (t - 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    rw [ht1]; exact take_splice_left l₁ l₂ ht_le
  rw [htake, listEast₁_cons, listEast₂_cons] at ht
  have := hnn (t - 1) ht_le
  simp only [↓reduceIte, Bool.true_eq_false, zero_add] at ht; omega

private lemma splice_drop_eq (l₁ l₂ : List (Bool × Bool)) :
    ((false, true) :: l₁ ++ (true, false) :: l₂).drop (l₁.length + 2) = l₂ := by
  rw [List.cons_append, show l₁.length + 2 = (l₁.length + 1) + 1 by omega,
    List.drop_succ_cons, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show l₁.length + 1 - l₁.length = 1 by omega, List.drop_succ_cons, List.drop_zero]

private lemma splice_listArea (l₁ l₂ : List (Bool × Bool)) (heq : listEast₁ l₁ = listEast₂ l₁)
    (hnn : ∀ t ≤ l₁.length, listEast₂ (l₁.take t) ≤ listEast₁ (l₁.take t)) :
    listArea ((false, true) :: l₁ ++ (true, false) :: l₂) =
      (l₁.length + 1) + listArea l₁ + listArea l₂ := by
  have hlen_split : ((false, true) :: l₁ ++ (true, false) :: l₂).length + 1 =
      1 + (l₁.length + 1) + (l₂.length + 1) := by
    rw [List.cons_append, List.length_cons, List.length_append, List.length_cons]; omega
  simp only [listArea]
  conv_lhs => rw [hlen_split, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  simp only [List.take_zero, listEast₁_nil, listEast₂_nil, Nat.cast_zero, sub_self,
    Int.natAbs_zero, zero_add]
  have hmid : ∑ t ∈ Finset.range (l₁.length + 1),
      Int.natAbs ((listEast₁ (((false, true) :: l₁ ++ (true, false) :: l₂).take (1 + t)) : ℤ) -
        listEast₂ (((false, true) :: l₁ ++ (true, false) :: l₂).take (1 + t))) =
      (l₁.length + 1) + ∑ t ∈ Finset.range (l₁.length + 1),
        Int.natAbs ((listEast₁ (l₁.take t) : ℤ) - listEast₂ (l₁.take t)) := by
    have hterm : ∀ t ∈ Finset.range (l₁.length + 1),
        Int.natAbs ((listEast₁ (((false, true) :: l₁ ++ (true, false) :: l₂).take (1 + t)) : ℤ) -
          listEast₂ (((false, true) :: l₁ ++ (true, false) :: l₂).take (1 + t))) =
        1 + Int.natAbs ((listEast₁ (l₁.take t) : ℤ) - listEast₂ (l₁.take t)) := fun t ht ↦ by
      have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [add_comm 1 t, take_splice_left l₁ l₂ ht_le, listEast₁_cons, listEast₂_cons]
      have := hnn t ht_le; simp only [Bool.true_eq_false, ↓reduceIte, zero_add]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
  have htail : ∑ s ∈ Finset.range (l₂.length + 1),
      Int.natAbs ((listEast₁ (((false, true) :: l₁ ++ (true, false) :: l₂).take
          (1 + (l₁.length + 1) + s)) : ℤ) -
        listEast₂ (((false, true) :: l₁ ++ (true, false) :: l₂).take
          (1 + (l₁.length + 1) + s))) =
      ∑ s ∈ Finset.range (l₂.length + 1),
        Int.natAbs ((listEast₁ (l₂.take s) : ℤ) - listEast₂ (l₂.take s)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show 1 + (l₁.length + 1) + s = l₁.length + 2 + s by omega, take_splice_right l₁ l₂ s,
      listEast₁_append, listEast₂_append, (listEast_splice_prefix l₁).1,
      (listEast_splice_prefix l₁).2, heq]
    congr 1; omega
  rw [hmid, htail]

private lemma sum_lists_EN_eq {a' b' : ℕ} (onlyNonneg : Bool) (useArea : Bool) :
    ∑ l ∈ (if onlyNonneg then nnLists (a' + 1) (b' + 1) else balLists (a' + 1) (b' + 1)).filter
        (fun l ↦ l.head? = some (false, true)),
      (if useArea then listArea l else 1) =
    ∑ ab ∈ Finset.range (a' + 1) ×ˢ Finset.range (b' + 1),
      ∑ p ∈ nnLists ab.1 ab.2 ×ˢ
          (if onlyNonneg then nnLists (a' - ab.1) (b' - ab.2)
            else balLists (a' - ab.1) (b' - ab.2)),
        (if useArea then (ab.1 + ab.2 + 1) + listArea p.1 + listArea p.2 else 1) := by
  let cod := (Finset.range (a' + 1) ×ˢ Finset.range (b' + 1)).biUnion fun ab ↦
    nnLists ab.1 ab.2 ×ˢ
      (if onlyNonneg then nnLists (a' - ab.1) (b' - ab.2) else balLists (a' - ab.1) (b' - ab.2))
  have hcod_sum : ∑ p ∈ cod,
      (if useArea then (p.1.length + 1) + listArea p.1 + listArea p.2 else 1) =
      ∑ ab ∈ Finset.range (a' + 1) ×ˢ Finset.range (b' + 1),
        ∑ p ∈ nnLists ab.1 ab.2 ×ˢ
            (if onlyNonneg then nnLists (a' - ab.1) (b' - ab.2)
              else balLists (a' - ab.1) (b' - ab.2)),
          (if useArea then (ab.1 + ab.2 + 1) + listArea p.1 + listArea p.2 else 1) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      cases useArea
      · rfl
      · have hm := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
        simp [mem_stepPairLists.mp hm.1]
    · intro ab₁ _ ab₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨l₁, l₂⟩ h1 h2
      have hm1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
      have hm2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1
      have hl1 := mem_stepPairLists.mp hm1.1; have hl2 := mem_stepPairLists.mp hm2.1
      apply hne; ext <;> omega
  rw [← hcod_sum]; symm
  refine Finset.sum_nbij' (fun p ↦ (false, true) :: p.1 ++ (true, false) :: p.2)
    (fun l ↦ (l.tail.take (listReturnTime l - 2), l.drop (listReturnTime l))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [cod, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨a₁, b₁⟩, _, hp₁, hp₂⟩
    have hbal₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
    have hnn₁ := (Finset.mem_filter.mp hp₁).2
    have hbal₂ : p.2 ∈ balLists (a' - a₁) (b' - b₁) := by
      cases onlyNonneg <;> [exact hp₂; exact (Finset.mem_filter.mp hp₂).1]
    have hbal₂' := Finset.mem_filter.mp hbal₂
    have hlen₁ := mem_stepPairLists.mp hbal₁.1; have hlen₂ := mem_stepPairLists.mp hbal₂'.1
    have hbal : (false, true) :: p.1 ++ (true, false) :: p.2 ∈ balLists (a' + 1) (b' + 1) := by
      simp only [balLists, Finset.mem_filter, mem_stepPairLists, List.length_cons,
        List.length_append]
      rw [List.cons_append, listEast₁_cons, listEast₁_append, listEast₁_cons,
        listEast₂_cons, listEast₂_append, listEast₂_cons]
      simp [hlen₁, hlen₂, hbal₁.2.1, hbal₁.2.2, hbal₂'.2.1, hbal₂'.2.2]; omega
    simp only [Finset.mem_filter]; refine ⟨?_, rfl⟩
    cases onlyNonneg
    · exact hbal
    · simp only [↓reduceIte, nnLists, Finset.mem_filter] at hp₂ ⊢
      refine ⟨hbal, fun t ht ↦ ?_⟩
      cases t with
      | zero => simp
      | succ t =>
        by_cases ht1 : t ≤ p.1.length
        · rw [take_splice_left p.1 p.2 ht1, listEast₁_cons, listEast₂_cons]
          simp; have := hnn₁ t ht1; omega
        · rw [show t + 1 = p.1.length + 2 + (t - (p.1.length + 1)) by omega,
            take_splice_right p.1 p.2, listEast₁_append, listEast₂_append,
            (listEast_splice_prefix p.1).1, (listEast_splice_prefix p.1).2]
          have hnn₂ := hp₂.2 (t - (p.1.length + 1)) (by simp at ht; omega); omega
  · intro l hl; simp only [Finset.mem_filter] at hl
    have hbal : l ∈ balLists (a' + 1) (b' + 1) := by
      cases onlyNonneg <;> [exact hl.1; exact (Finset.mem_filter.mp hl.1).1]
    have hlen : l.length = a' + 1 + (b' + 1) := mem_stepPairLists.mp (Finset.mem_filter.mp hbal).1
    have he := (Finset.mem_filter.mp hbal).2
    obtain ⟨hk_ge2, _, _, l₁, l₂, hl_eq, hl₁_len, hl₁_eq, hl₁_nn⟩ :=
      list_firstReturn_spec (by omega) (he.1.trans he.2.symm) hl.2
    rw [← hl₁_len, show listReturnTime l = l₁.length + 2 by omega, hl_eq,
      splice_drop_eq l₁ l₂, List.cons_append, List.tail_cons, List.take_left]
    have hlen_sum : l₁.length + 2 + l₂.length = a' + 1 + (b' + 1) := by
      have := congrArg List.length hl_eq; simp at this; omega
    have he12 : 1 + listEast₁ l₁ + listEast₁ l₂ = b' + 1 ∧
        listEast₂ l₁ + 1 + listEast₂ l₂ = b' + 1 := by
      have h1 := congrArg listEast₁ hl_eq; have h2 := congrArg listEast₂ hl_eq
      rw [List.cons_append, listEast₁_cons, listEast₁_append, listEast₁_cons] at h1
      rw [List.cons_append, listEast₂_cons, listEast₂_append, listEast₂_cons] at h2
      simp at h1 h2; omega
    let b₁ := listEast₁ l₁; let a₁ := l₁.length - b₁
    have := listEast₁_le_length l₁; have := listEast₁_le_length l₂
    simp only [cod, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range]
    refine ⟨(a₁, b₁), ⟨by dsimp [a₁, b₁]; omega, by dsimp [b₁]; omega⟩, ?_, ?_⟩
    · simp only [nnLists, balLists, Finset.mem_filter, mem_stepPairLists]
      exact ⟨⟨by dsimp [a₁, b₁]; omega, rfl, hl₁_eq.symm⟩, hl₁_nn⟩
    · have hbal₂ : l₂ ∈ balLists (a' - a₁) (b' - b₁) := by
        simp only [balLists, Finset.mem_filter, mem_stepPairLists]
        exact ⟨by dsimp [a₁, b₁]; omega, by dsimp [b₁]; omega, by dsimp [b₁]; omega⟩
      cases onlyNonneg
      · exact hbal₂
      · simp only [↓reduceIte, nnLists, Finset.mem_filter] at hl ⊢
        refine ⟨hbal₂, fun t ht ↦ ?_⟩
        have hle := hl.1.2 (l₁.length + 2 + t) (by omega)
        rw [hl_eq, take_splice_right l₁ l₂ t, listEast₁_append, listEast₂_append,
          (listEast_splice_prefix l₁).1, (listEast_splice_prefix l₁).2] at hle; omega
  · intro p hp
    simp only [cod, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨a₁, b₁⟩, _, hp₁, _⟩
    have hbal₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
    have hnn₁ := (Finset.mem_filter.mp hp₁).2
    rw [listReturnTime_splice p.1 p.2 (hbal₁.2.1.trans hbal₁.2.2.symm) hnn₁, splice_drop_eq,
      List.cons_append, List.tail_cons, show p.1.length + 2 - 2 = p.1.length by omega,
      List.take_left]
  · intro l hl; simp only [Finset.mem_filter] at hl
    have hbal : l ∈ balLists (a' + 1) (b' + 1) := by
      cases onlyNonneg <;> [exact hl.1; exact (Finset.mem_filter.mp hl.1).1]
    have hlen : l.length = a' + 1 + (b' + 1) := mem_stepPairLists.mp (Finset.mem_filter.mp hbal).1
    have he := (Finset.mem_filter.mp hbal).2
    obtain ⟨hk_ge2, _, _, l₁, l₂, hl_eq, hl₁_len, _, _⟩ :=
      list_firstReturn_spec (by omega) (he.1.trans he.2.symm) hl.2
    have htail_eq : ((false, true) :: l₁ ++ (true, false) :: l₂).tail =
        l₁ ++ (true, false) :: l₂ := rfl
    dsimp only
    rw [← hl₁_len, show listReturnTime l = l₁.length + 2 by omega, hl_eq,
      splice_drop_eq, htail_eq, List.take_left, ← hl_eq]
  · intro p hp; cases useArea
    · rfl
    · simp only [cod, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨a₁, b₁⟩, _, hp₁, _⟩
      have hbal₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
      exact (splice_listArea p.1 p.2 (hbal₁.2.1.trans hbal₁.2.2.symm)
        (Finset.mem_filter.mp hp₁).2).symm

private lemma sum_pair_rec (a b : ℕ) (onlyNonneg : Bool) (useArea : Bool) :
    ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet a b else balancedPathPairs a b),
      (if useArea then pairArea (a + b) pq else 1) =
    if a = 0 ∧ b = 0 then (if useArea then 0 else 1) else
      (if b = 0 then 0 else
        ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet a (b - 1) else balancedPathPairs a (b - 1)),
          (if useArea then pairArea (a + (b - 1)) pq else 1)) +
      (if a = 0 then 0 else
        ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet (a - 1) b else balancedPathPairs (a - 1) b),
          (if useArea then pairArea ((a - 1) + b) pq else 1)) +
      (if a = 0 ∨ b = 0 then 0 else
        (if onlyNonneg then 1 else 2) *
          ∑ a₁ ∈ Finset.range a, ∑ b₁ ∈ Finset.range b,
            ∑ p ∈ (nonnegPathPairSet a₁ b₁) ×ˢ
                (if onlyNonneg then nonnegPathPairSet (a - 1 - a₁) (b - 1 - b₁)
                  else balancedPathPairs (a - 1 - a₁) (b - 1 - b₁)),
              (if useArea then (a₁ + b₁ + 1) + pairArea (a₁ + b₁) p.1 +
                pairArea ((a - 1 - a₁) + (b - 1 - b₁)) p.2 else 1)) := by
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00; simp only [and_self, ↓reduceIte]
    have huniq : balancedPathPairs 0 0 = {(Fin.elim0, Fin.elim0)} := by
      ext pq; simp only [mem_balancedPathPairs, Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun _ ↦ ⟨funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩,
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; simp⟩
    have huniq' : nonnegPathPairSet 0 0 = {(Fin.elim0, Fin.elim0)} := by
      ext pq; simp only [mem_nonnegPathPairSet, mem_balancedPathPairs, Finset.mem_singleton,
        Prod.ext_iff]
      exact ⟨fun _ ↦ ⟨funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩,
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; simp⟩
    cases onlyNonneg <;> cases useArea <;> simp [huniq, huniq']
  · have hab : 0 < a + b := by omega
    simp only [h00, ↓reduceIte]
    rw [sum_pair_eq_sum_list a b onlyNonneg useArea,
      sum_lists_split hab onlyNonneg (fun l ↦ if useArea then listArea l else 1)]
    have hee := sum_sameHead_eq (a := a) (b := b) false onlyNonneg useArea
    have hnn := sum_sameHead_eq (a := a) (b := b) true onlyNonneg useArea
    simp only [Bool.false_eq_true, ↓reduceIte] at hee hnn; rw [hee, hnn]
    have hsb : (if b = 0 then 0 else
        ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet a (b - 1) else balancedPathPairs a (b - 1)),
          if useArea then pairArea (a + (b - 1)) pq else 1) =
        if b = 0 then 0 else ∑ l ∈ (if onlyNonneg then nnLists a (b - 1) else balLists a (b - 1)),
          if useArea then listArea l else 1 := by
      by_cases hb0 : b = 0 <;> simp only [hb0, ↓reduceIte]
      exact sum_pair_eq_sum_list a (b - 1) onlyNonneg useArea
    have hsa : (if a = 0 then 0 else
        ∑ pq ∈ (if onlyNonneg then nonnegPathPairSet (a - 1) b else balancedPathPairs (a - 1) b),
          if useArea then pairArea ((a - 1) + b) pq else 1) =
        if a = 0 then 0 else ∑ l ∈ (if onlyNonneg then nnLists (a - 1) b else balLists (a - 1) b),
          if useArea then listArea l else 1 := by
      by_cases ha0 : a = 0 <;> simp only [ha0, ↓reduceIte]
      exact sum_pair_eq_sum_list (a - 1) b onlyNonneg useArea
    rw [hsb, hsa]
    by_cases hz : a = 0 ∨ b = 0
    · simp only [hz, ↓reduceIte]
      have hen_empty : (if onlyNonneg then nnLists a b else balLists a b).filter
          (fun l ↦ l.head? = some (false, true)) = ∅ := by
        cases onlyNonneg
        · exact balLists_EN_zero a b hz
        · ext l; simp only [↓reduceIte, Finset.mem_filter, nnLists, Finset.notMem_empty,
            iff_false, not_and]
          rintro ⟨hbal, _⟩ hhead
          have hmem : l ∈ (balLists a b).filter (fun l ↦ l.head? = some (false, true)) :=
            Finset.mem_filter.mpr ⟨hbal, hhead⟩
          rw [balLists_EN_zero a b hz] at hmem; simp at hmem
      have hne_empty : (if onlyNonneg then nnLists a b else balLists a b).filter
          (fun l ↦ l.head? = some (true, false)) = ∅ := by
        cases onlyNonneg
        · ext l; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hbal hhead
          have hmem : l.map Prod.swap ∈ (balLists a b).filter
              (fun l ↦ l.head? = some (false, true)) :=
            Finset.mem_filter.mpr ⟨mem_balLists_map_swap hbal, by cases l <;> simp_all⟩
          rw [balLists_EN_zero a b hz] at hmem; simp at hmem
        · exact nnLists_NE_empty a b
      rw [hen_empty, hne_empty]; simp
    · simp only [hz, ↓reduceIte]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
      simp only [Nat.add_one_sub_one]
      have hen := sum_lists_EN_eq (a' := a') (b' := b') onlyNonneg useArea
      have hprod : ∑ ab ∈ Finset.range (a' + 1) ×ˢ Finset.range (b' + 1),
          ∑ p ∈ nnLists ab.1 ab.2 ×ˢ
              (if onlyNonneg then nnLists (a' - ab.1) (b' - ab.2)
                else balLists (a' - ab.1) (b' - ab.2)),
            (if useArea then (ab.1 + ab.2 + 1) + listArea p.1 + listArea p.2 else 1) =
          ∑ a₁ ∈ Finset.range (a' + 1), ∑ b₁ ∈ Finset.range (b' + 1),
            ∑ p ∈ nonnegPathPairSet a₁ b₁ ×ˢ
                (if onlyNonneg then nonnegPathPairSet (a' - a₁) (b' - b₁)
                  else balancedPathPairs (a' - a₁) (b' - b₁)),
              (if useArea then (a₁ + b₁ + 1) + pairArea (a₁ + b₁) p.1 +
                pairArea ((a' - a₁) + (b' - b₁)) p.2 else 1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_product]
        have h1 := sum_pair_eq_sum_list a₁ b₁ true useArea
        have h2 := sum_pair_eq_sum_list (a' - a₁) (b' - b₁) onlyNonneg useArea
        have h1c := sum_pair_eq_sum_list a₁ b₁ true false
        have h2c := sum_pair_eq_sum_list (a' - a₁) (b' - b₁) onlyNonneg false
        simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const, smul_eq_mul,
          mul_one] at h1c h2c
        cases useArea
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
          rw [h1c, h2c]
        · simp only [↓reduceIte] at h1 h2 ⊢
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
          rw [h1, h2, h1c, h2c]
      rw [hprod] at hen
      cases onlyNonneg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hen ⊢
        rw [sum_balLists_NE_eq_EN, hen]; ring
      · simp only [↓reduceIte] at hen ⊢
        rw [nnLists_NE_empty, Finset.sum_empty, add_zero, hen, one_mul]

/-- First-return recurrence for the cardinality of `nonnegPathPairSet a b`. -/
theorem card_nonnegPathPairSet_rec (a b : ℕ) :
    (nonnegPathPairSet a b).card =
      if a = 0 ∧ b = 0 then 1 else
        (if b = 0 then 0 else (nonnegPathPairSet a (b - 1)).card) +
        (if a = 0 then 0 else (nonnegPathPairSet (a - 1) b).card) +
        (if a = 0 ∨ b = 0 then 0 else
          ∑ a₁ ∈ Finset.range a, ∑ b₁ ∈ Finset.range b,
            (nonnegPathPairSet a₁ b₁).card *
              (nonnegPathPairSet (a - 1 - a₁) (b - 1 - b₁)).card) := by
  have h := sum_pair_rec a b true false
  simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const, smul_eq_mul, mul_one, one_mul] at h
  rw [h]; by_cases h00 : a = 0 ∧ b = 0
  · simp [h00]
  · simp only [h00, ↓reduceIte]; by_cases hz : a = 0 ∨ b = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.card_product _ _)

/-- First-return recurrence for the cardinality of `balancedPathPairs a b`. -/
theorem card_balancedPathPairs_rec (a b : ℕ) :
    (balancedPathPairs a b).card =
      if a = 0 ∧ b = 0 then 1 else
        (if b = 0 then 0 else (balancedPathPairs a (b - 1)).card) +
        (if a = 0 then 0 else (balancedPathPairs (a - 1) b).card) +
        (if a = 0 ∨ b = 0 then 0 else
          2 * ∑ a₁ ∈ Finset.range a, ∑ b₁ ∈ Finset.range b,
            (nonnegPathPairSet a₁ b₁).card *
              (balancedPathPairs (a - 1 - a₁) (b - 1 - b₁)).card) := by
  have h := sum_pair_rec a b false false
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]; by_cases h00 : a = 0 ∧ b = 0
  · simp [h00]
  · simp only [h00, ↓reduceIte]; by_cases hz : a = 0 ∨ b = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      exact congrArg _ (congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _))

/-- First-return recurrence for the total enclosed area over `nonnegPathPairSet a b`. -/
theorem sum_pairArea_nonneg_rec (a b : ℕ) :
    ∑ pq ∈ nonnegPathPairSet a b, pairArea (a + b) pq =
      (if b = 0 then 0 else ∑ pq ∈ nonnegPathPairSet a (b - 1), pairArea (a + (b - 1)) pq) +
      (if a = 0 then 0 else ∑ pq ∈ nonnegPathPairSet (a - 1) b, pairArea ((a - 1) + b) pq) +
      (if a = 0 ∨ b = 0 then 0 else
        ∑ a₁ ∈ Finset.range a, ∑ b₁ ∈ Finset.range b,
          ((a₁ + b₁ + 1) * (nonnegPathPairSet a₁ b₁).card *
              (nonnegPathPairSet (a - 1 - a₁) (b - 1 - b₁)).card +
            (∑ pq₁ ∈ nonnegPathPairSet a₁ b₁, pairArea (a₁ + b₁) pq₁) *
              (nonnegPathPairSet (a - 1 - a₁) (b - 1 - b₁)).card +
            (nonnegPathPairSet a₁ b₁).card *
              (∑ pq₂ ∈ nonnegPathPairSet (a - 1 - a₁) (b - 1 - b₁),
                pairArea ((a - 1 - a₁) + (b - 1 - b₁)) pq₂))) := by
  have h := sum_pair_rec a b true true; simp only [↓reduceIte, one_mul] at h; rw [h]
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00; simp
  · simp only [h00, ↓reduceIte]; by_cases hz : a = 0 ∨ b = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      refine congrArg _ (Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_)
      simp_rw [Finset.sum_product, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum]; ring

/-- First-return recurrence for the total enclosed area over `balancedPathPairs a b`. -/
theorem sum_pairArea_balanced_rec (a b : ℕ) :
    ∑ pq ∈ balancedPathPairs a b, pairArea (a + b) pq =
      (if b = 0 then 0 else ∑ pq ∈ balancedPathPairs a (b - 1), pairArea (a + (b - 1)) pq) +
      (if a = 0 then 0 else ∑ pq ∈ balancedPathPairs (a - 1) b, pairArea ((a - 1) + b) pq) +
      (if a = 0 ∨ b = 0 then 0 else
        2 * ∑ a₁ ∈ Finset.range a, ∑ b₁ ∈ Finset.range b,
          ((a₁ + b₁ + 1) * (nonnegPathPairSet a₁ b₁).card *
              (balancedPathPairs (a - 1 - a₁) (b - 1 - b₁)).card +
            (∑ pq₁ ∈ nonnegPathPairSet a₁ b₁, pairArea (a₁ + b₁) pq₁) *
              (balancedPathPairs (a - 1 - a₁) (b - 1 - b₁)).card +
            (nonnegPathPairSet a₁ b₁).card *
              (∑ pq₂ ∈ balancedPathPairs (a - 1 - a₁) (b - 1 - b₁),
                pairArea ((a - 1 - a₁) + (b - 1 - b₁)) pq₂))) := by
  have h := sum_pair_rec a b false true; simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [h]
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00; simp
  · simp only [h00, ↓reduceIte]; by_cases hz : a = 0 ∨ b = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      refine congrArg _ (congrArg (2 * ·)
        (Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_))
      simp_rw [Finset.sum_product, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum]; ring

end BoxDiagram

end YoungDiagram
