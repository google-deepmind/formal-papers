/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Fundamental Quasisymmetric Polynomials, Compositions, and Schur Positivity

Bridge between descent sets, strong compositions, dominance order, standard Young tableaux,
Gessel's fundamental quasisymmetric polynomials, and Schur positivity.

## Main declarations

- **Descent sets and compositions**: `DualEquivalence.descentSetToComp`,
  `DualEquivalence.compToDescentSet`, `DualEquivalence.compWeight_descentSetToComp`,
  `DualEquivalence.le_compWeight_take_descentSetToComp_iff`,
  `DualEquivalence.compToDescentSet_descentSetToComp`,
  `DualEquivalence.descentSetToComp_compToDescentSet`, `DualEquivalence.descentSetCompEquiv`.
- **Composition dominance**: `DualEquivalence.CompDominates`,
  `DualEquivalence.CompDominates.antisymm`, `DualEquivalence.compDominates_descentSetToComp_iff`,
  `DualEquivalence.compDominates_compl_iff`, `DualEquivalence.rowLengthsComp`,
  `DualEquivalence.compDominates_rowLengthsComp_ofPartition_iff`.
- **Tableaux descents**: `DualEquivalence.sytDescentSet`,
  `DualEquivalence.rowIndex_lt_succ_iff_colIndex_ge`, `DualEquivalence.sytDescentSet_transpose`,
  `DualEquivalence.descentSetToComp_rowSuperstandard`,
  `DualEquivalence.descentSetToComp_compl_colSuperstandard`,
  `DualEquivalence.compDominates_rowSuperstandard`,
  `DualEquivalence.compDominates_rowSuperstandard_eq_iff`,
  `DualEquivalence.compDominates_colSuperstandard`,
  `DualEquivalence.compDominates_colSuperstandard_eq_iff`.
- **Fundamental quasisymmetric polynomials**: `DualEquivalence.descentCompatibleSeqs`,
  `DualEquivalence.seqWeight`, `DualEquivalence.fundamentalQSym`,
  `DualEquivalence.fundamentalQSym_isHomogeneous`, `DualEquivalence.map_fundamentalQSym`,
  `DualEquivalence.coeff_fundamentalQSym`,
  `DualEquivalence.diagramSchurPoly_eq_sum_fundamentalQSym`,
  `DualEquivalence.schurPoly_eq_sum_fundamentalQSym`.
- **Schur positivity and witnesses**: `DualEquivalence.IsSchurPositive`,
  `DualEquivalence.IsSchurPositive.zero`, `DualEquivalence.IsSchurPositive.add`,
  `DualEquivalence.IsSchurPositive.sum`, `DualEquivalence.IsSchurPositive.isSymmetric`,
  `DualEquivalence.IsSchurPositivePoly`, `DualEquivalence.IsSchurPositivePoly.zero`,
  `DualEquivalence.IsSchurPositivePoly.add`, `DualEquivalence.IsSchurPositivePoly.sum`,
  `DualEquivalence.IsSchurPositivePoly.spec`, `DualEquivalence.IsSchurPositivePoly.isSymmetric`,
  `DualEquivalence.isSchurPositivePoly_schurPoly`, `DualEquivalence.schur_coeff_eq_of_eq_sum`,
  `DualEquivalence.not_isSchurPositive_of_neg_coeff`,
  `DualEquivalence.fundamentalQSym_ne_zero_witness`.

## References

* Jinting Liang, *Enriched toric $[\vec{D}]$-partitions*, arXiv:2209.00051 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace DualEquivalence

open Finset MvPolynomial TauCeti

section Compositions

private theorem compWeight_take_le (l : List ℕ+) (k : ℕ) :
    NSym.compWeight (l.take k) ≤ NSym.compWeight l := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
      rcases k with _ | k; · simp
      simp only [List.take_succ_cons, NSym.compWeight_cons]; exact Nat.add_le_add_left (ih k) a.val

private theorem compWeight_take_strictMono {I : List ℕ+} {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (h2 : r₂ ≤ I.length) : NSym.compWeight (I.take r₁) < NSym.compWeight (I.take r₂) := by
  induction I generalizing r₁ r₂ with
  | nil => simp at h2; omega
  | cons a t ih =>
      rcases r₂ with _ | r₂; · omega
      rcases r₁ with _ | r₁
      · simp only [List.take_zero, NSym.compWeight_nil, List.take_succ_cons, NSym.compWeight_cons]
        have := a.pos; omega
      · simp only [List.take_succ_cons, NSym.compWeight_cons]
        exact Nat.add_lt_add_left (ih (by omega) (Nat.le_of_succ_le_succ h2)) a.val

private theorem eq_of_compWeight_take_eq {I J : List ℕ+}
    (hw : NSym.compWeight I = NSym.compWeight J)
    (heq : ∀ k, NSym.compWeight (I.take k) = NSym.compWeight (J.take k)) : I = J := by
  induction I generalizing J with
  | nil =>
      rcases J with _ | ⟨b, _⟩; · rfl
      simp only [NSym.compWeight_nil, NSym.compWeight_cons] at hw; have := b.pos; omega
  | cons a I ih =>
      rcases J with _ | ⟨b, J⟩
      · simp only [NSym.compWeight_cons, NSym.compWeight_nil] at hw; have := a.pos; omega
      · obtain rfl : a = b := PNat.eq (by simpa using heq 1)
        exact congrArg (a :: ·) (ih (by simp only [NSym.compWeight_cons] at hw; omega) fun k ↦ by
          have hk := heq (k + 1)
          simp only [List.take_succ_cons, NSym.compWeight_cons] at hk; omega)

private def shiftDes {n : ℕ} (D : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i ↦ i.succ ∈ D

/-- The strong composition of `n` associated to a descent set `D : Finset (Fin (n - 1))`. -/
def descentSetToComp : (n : ℕ) → Finset (Fin (n - 1)) → List ℕ+
  | 0, _ => []
  | 1, _ => [1]
  | n + 2, D =>
      if (0 : Fin (n + 1)) ∈ D then 1 :: descentSetToComp (n + 1) (shiftDes D)
      else match descentSetToComp (n + 1) (shiftDes D) with
        | [] => [1] | a :: t => (a + 1) :: t

@[simp]
theorem descentSetToComp_zero (D : Finset (Fin (0 - 1))) : descentSetToComp 0 D = [] := by
  rw [descentSetToComp]

private theorem descentSetToComp_succ_ne_nil :
    ∀ (n : ℕ) (D : Finset (Fin n)), descentSetToComp (n + 1) D ≠ []
  | 0, _ => by simp [descentSetToComp]
  | n + 1, D => by simp only [descentSetToComp]; split_ifs <;> [simp; (split <;> simp)]

/-- The weight of `descentSetToComp n D` is `n`. -/
@[simp]
theorem compWeight_descentSetToComp :
    ∀ (n : ℕ) (D : Finset (Fin (n - 1))), NSym.compWeight (descentSetToComp n D) = n
  | 0, _ => by rw [descentSetToComp_zero]; rfl
  | 1, _ => by simp [descentSetToComp]
  | n + 2, D => by
      have ih := compWeight_descentSetToComp (n + 1) (shiftDes D)
      have hne := descentSetToComp_succ_ne_nil n (shiftDes D)
      simp only [descentSetToComp]; split_ifs
      · simp only [NSym.compWeight_cons, ih, PNat.val_ofNat]; omega
      · rcases hR : descentSetToComp (n + 1) (shiftDes D) with _ | ⟨a, t⟩; · exact absurd hR hne
        rw [hR] at ih; simp only [NSym.compWeight_cons, PNat.add_coe, PNat.val_ofNat] at ih ⊢; omega

/-- Threshold characterization of prefix sums of `descentSetToComp n D`. -/
theorem le_compWeight_take_descentSetToComp_iff : ∀ {n : ℕ} (D : Finset (Fin (n - 1))) (k m : ℕ),
    m ≤ n → (m ≤ NSym.compWeight ((descentSetToComp n D).take k) ↔
      m = 0 ∨ (D.filter (fun j : Fin (n - 1) ↦ j.val + 1 < m)).card < k)
  | 0, _, _, m, hm => by obtain rfl : m = 0 := by omega
                         simp
  | 1, _, k, m, hm => by
      rcases m with _ | m'; · simp
      obtain rfl : m' = 0 := by omega
      rcases k with _ | k' <;> simp [descentSetToComp]
  | n + 2, D, k, m, hm => by
      rcases m with _ | m'; · simp
      simp only [Nat.succ_ne_zero, false_or]
      have hcard : (D.filter (fun j : Fin (n + 2 - 1) ↦ j.val + 1 < m' + 1)).card =
          (if (0 : Fin (n + 1)) ∈ D ∧ 0 < m' then 1 else 0) +
            ((shiftDes D).filter (fun j : Fin n ↦ j.val + 1 < m')).card := by
        have hcf : ∀ {r} (S : Finset (Fin r)) (p : Fin r → Prop) [DecidablePred p],
            (S.filter p).card = ∑ j : Fin r, if j ∈ S ∧ p j then 1 else 0 := fun S p _ ↦ by
          rw [← card_filter]; congr 1; ext; simp
        change (D.filter (fun j : Fin (n + 1) ↦ j.val + 1 < m' + 1)).card = _
        rw [hcf, hcf, Fin.sum_univ_succ]; simp [shiftDes]
      have ih := le_compWeight_take_descentSetToComp_iff (n := n + 1) (shiftDes D)
      rw [hcard]; simp only [descentSetToComp]
      by_cases h0 : (0 : Fin (n + 1)) ∈ D
      · rw [ite_eq_left h0]; rcases k with _ | k'; · simp
        simp only [List.take_succ_cons, NSym.compWeight_cons, PNat.val_ofNat]
        rcases m' with _ | m''; · simp
        rw [ite_eq_left ⟨h0, Nat.zero_lt_succ _⟩]
        simpa [Nat.add_comm 1, Nat.add_lt_add_iff_right] using ih k' (m'' + 1) (by omega)
      · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 h.1, Nat.zero_add]
        rcases hR : descentSetToComp (n + 1) (shiftDes D) with _ | ⟨a, t⟩
        · exact absurd hR (descentSetToComp_succ_ne_nil n (shiftDes D))
        rcases k with _ | k'; · simp
        simp only [List.take_succ_cons, NSym.compWeight_cons, PNat.add_coe, PNat.val_ofNat]
        rcases m' with _ | m''; · simp; omega
        have hih := ih (k' + 1) (m'' + 1) (by omega); rw [hR] at hih
        simp only [List.take_succ_cons, NSym.compWeight_cons, Nat.succ_ne_zero, false_or] at hih
        simpa [Nat.add_right_comm] using hih

/-- The descent set in `Fin (NSym.compWeight I - 1)` of a strong composition `I`. -/
def compToDescentSet (I : List ℕ+) : Finset (Fin (NSym.compWeight I - 1)) :=
  univ.filter fun j ↦ ∃ k : Fin I.length, 1 ≤ k.val ∧ NSym.compWeight (I.take k.val) = j.val + 1

@[simp]
theorem mem_compToDescentSet_iff {I : List ℕ+} {j : Fin (NSym.compWeight I - 1)} :
    j ∈ compToDescentSet I ↔ ∃ k, 1 ≤ k ∧ k < I.length ∧ NSym.compWeight (I.take k) = j.val + 1 :=
  mem_filter.trans ⟨fun ⟨_, k, h1, h2⟩ ↦ ⟨k.val, h1, k.isLt, h2⟩,
    fun ⟨k, h1, h2, h3⟩ ↦ ⟨mem_univ _, ⟨k, h2⟩, h1, h3⟩⟩

/-- Casting a descent set across equal lengths preserves `descentSetToComp`. -/
theorem descentSetToComp_map_finCongr {m n : ℕ} (h : m = n) (D : Finset (Fin (m - 1))) :
    descentSetToComp n (D.map (finCongr (by rw [h])).toEmbedding) = descentSetToComp m D := by
  subst h; refine eq_of_compWeight_take_eq (by simp) fun k ↦ le_antisymm ?_ ?_ <;>
  · rw [le_compWeight_take_descentSetToComp_iff _ _ _
      ((compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _))]
    simpa using (le_compWeight_take_descentSetToComp_iff _ k _
      ((compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _))).mp le_rfl

private theorem card_filter_lt_succ {n : ℕ} (D : Finset (Fin n)) (j : Fin n) :
    (D.filter fun i : Fin n ↦ i.val < j.val + 1).card =
      (D.filter fun i : Fin n ↦ i.val < j.val).card + if j ∈ D then 1 else 0 := by
  split_ifs with hj
  · rw [show D.filter (fun i : Fin n ↦ i.val < j.val + 1) =
        insert j (D.filter fun i : Fin n ↦ i.val < j.val) by
      ext i; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hD, h⟩ ↦ (Nat.lt_or_eq_of_le (by omega : i.val ≤ j.val)).elim
        (fun hl ↦ .inr ⟨hD, hl⟩) fun h ↦ .inl (Fin.ext h),
        fun h ↦ h.elim (fun he ↦ he.symm ▸ ⟨hj, Nat.lt_succ_self _⟩) fun ⟨hD, hl⟩ ↦ ⟨hD, by omega⟩⟩,
      card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]; exact congrArg card <| filter_congr fun i hD ↦
      ⟨fun h ↦ Nat.lt_of_le_of_ne (by omega) fun he ↦ hj (Fin.ext he ▸ hD), Nat.lt_succ_of_lt⟩

/-- Taking `compToDescentSet` of `descentSetToComp n D` recovers `D`. -/
@[simp]
theorem compToDescentSet_descentSetToComp (n : ℕ) (D : Finset (Fin (n - 1))) :
    (compToDescentSet (descentSetToComp n D)).map
        (finCongr (by rw [compWeight_descentSetToComp])).toEmbedding = D := by
  cases n with
  | zero => ext j; exact Fin.elim0 j
  | succ n =>
      ext j; simp only [mem_map, mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
      set L := descentSetToComp (n + 1) D
      have hL : NSym.compWeight L = n + 1 := compWeight_descentSetToComp (n + 1) D
      have hcf := card_filter_lt_succ D j
      have heq_iff : ∀ k, NSym.compWeight (L.take k) = j.val + 1 ↔
          (D.filter fun i : Fin (n + 1 - 1) ↦ i.val < j.val).card < k ∧
            k ≤ (D.filter fun i : Fin (n + 1 - 1) ↦ i.val < j.val + 1).card := fun k ↦ by
        have h1 := le_compWeight_take_descentSetToComp_iff D k (j.val + 1) (by omega)
        have h2 := le_compWeight_take_descentSetToComp_iff D k (j.val + 2) (by omega)
        simp only [Nat.succ_ne_zero, false_or, Nat.add_lt_add_iff_right] at h1 h2
        rw [show NSym.compWeight (L.take k) = j.val + 1 ↔
            j.val + 1 ≤ NSym.compWeight (L.take k) ∧ ¬ j.val + 2 ≤ NSym.compWeight (L.take k) by
            omega, h1, h2, not_lt]
      refine ⟨fun ⟨i, ⟨k, _, _, hs⟩, hij⟩ ↦ by
          have : i.val = j.val := congrArg Fin.val hij; rw [this, heq_iff] at hs
          by_cases hj : j ∈ D
          · exact hj
          · rw [ite_eq_right hj] at hcf; omega, fun hj ↦ ?_⟩
      set k := (D.filter fun i : Fin (n + 1 - 1) ↦ i.val < j.val + 1).card
      rw [ite_eq_left hj] at hcf; have hs := (heq_iff k).mpr ⟨by omega, le_rfl⟩
      refine ⟨⟨j.val, by rw [hL]; exact j.isLt⟩, ⟨k, by omega, ?_, hs⟩, Fin.ext rfl⟩
      by_contra hge; rw [List.take_of_length_le (not_lt.mp hge), hL] at hs; omega

private theorem le_compWeight_take_iff_card_compToDescentSet (I : List ℕ+) (k m : ℕ)
    (hm : m ≤ NSym.compWeight I) : m ≤ NSym.compWeight (I.take k) ↔
      m = 0 ∨ ((compToDescentSet I).filter fun j ↦ j.val + 1 < m).card < k := by
  rcases m with _ | m'; · simp
  simp only [Nat.succ_ne_zero, false_or]
  have hpos : ∀ {r}, 1 ≤ r → r ≤ I.length → 0 < NSym.compWeight (I.take r) := fun h1 h2 ↦ by
    simpa using compWeight_take_strictMono (I := I) (r₁ := 0) (by omega) h2
  have hmono : ∀ {a b}, a ≤ b → NSym.compWeight (I.take a) ≤ NSym.compWeight (I.take b) :=
    fun {a b} h ↦ by
      rw [show I.take a = (I.take b).take a by rw [List.take_take, min_eq_left h]]
      exact compWeight_take_le _ _
  set S := (Ico 1 I.length).filter fun r ↦ NSym.compWeight (I.take r) < m' + 1
  have hS : ((compToDescentSet I).filter fun j ↦ j.val + 1 < m' + 1).card = S.card :=
    (card_bij (fun r hr ↦ (⟨NSym.compWeight (I.take r) - 1, by
        have ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hr).1
        have := compWeight_take_strictMono (I := I) h2 le_rfl; rw [List.take_length] at this
        have := hpos h1 h2.le; omega⟩ : Fin (NSym.compWeight I - 1)))
      (fun r hr ↦ by
        have ⟨hI, hlt⟩ := mem_filter.mp hr; have ⟨h1, h2⟩ := mem_Ico.mp hI; have := hpos h1 h2.le
        exact mem_filter.mpr ⟨mem_compToDescentSet_iff.mpr ⟨r, h1, h2, by dsimp; omega⟩,
          by dsimp; omega⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hr₁).1
        have ⟨h3, h4⟩ := mem_Ico.mp (mem_filter.mp hr₂).1
        have := hpos h1 h2.le; have := hpos h3 h4.le
        have hv : NSym.compWeight (I.take r₁) = NSym.compWeight (I.take r₂) := by
          have := congrArg Fin.val h; dsimp at this; omega
        exact (lt_trichotomy r₁ r₂).elim
          (fun hl ↦ absurd hv (compWeight_take_strictMono hl h4.le).ne) fun h ↦
          h.elim id fun hg ↦ absurd hv.symm (compWeight_take_strictMono hg h2.le).ne)
      fun j hj ↦ by
        have ⟨hD, hlt⟩ := mem_filter.mp hj; obtain ⟨r, h1, h2, hs⟩ := mem_compToDescentSet_iff.mp hD
        exact ⟨r, mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, by omega⟩, Fin.ext (by dsimp; omega)⟩).symm
  rw [hS]; refine ⟨fun hle ↦ ?_, fun hlt ↦ not_lt.mp fun hlt' ↦ ?_⟩
  · have hk : 1 ≤ k := by rcases k with _ | _ <;> [simp at hle; omega]
    have := card_le_card (s := S) (t := Ico 1 k) fun r hr ↦ by
      have ⟨hI, hlt⟩ := mem_filter.mp hr
      refine mem_Ico.mpr ⟨(mem_Ico.mp hI).1, not_le.mp fun hkr ↦ ?_⟩
      have := hmono hkr; omega
    rw [Nat.card_Ico] at this; omega
  · have hkl : k < I.length := not_le.mp fun hge ↦ by rw [List.take_of_length_le hge] at hlt'; omega
    have := card_le_card (s := Ico 1 (k + 1)) (t := S) fun r hr ↦ by
      have ⟨h1, h2⟩ := mem_Ico.mp hr
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, (hmono (by omega : r ≤ k)).trans_lt hlt'⟩
    rw [Nat.card_Ico] at this; omega

/-- Applying `descentSetToComp` to `compToDescentSet I` recovers `I`. -/
@[simp]
theorem descentSetToComp_compToDescentSet (I : List ℕ+) :
    descentSetToComp (NSym.compWeight I) (compToDescentSet I) = I :=
  eq_of_compWeight_take_eq (compWeight_descentSetToComp _ _) fun k ↦ le_antisymm
    ((le_compWeight_take_iff_card_compToDescentSet I k _
      ((compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _))).mpr
      ((le_compWeight_take_descentSetToComp_iff _ k _
        ((compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _))).mp le_rfl))
    ((le_compWeight_take_descentSetToComp_iff _ k _ (compWeight_take_le I k)).mpr
      ((le_compWeight_take_iff_card_compToDescentSet I k _ (compWeight_take_le I k)).mp le_rfl))

/-- Canonical bijection between descent sets in `Fin (n - 1)` and strong compositions of `n`. -/
def descentSetCompEquiv (n : ℕ) :
    Finset (Fin (n - 1)) ≃ {I : List ℕ+ // NSym.compWeight I = n} where
  toFun D := ⟨descentSetToComp n D, compWeight_descentSetToComp n D⟩
  invFun I := (compToDescentSet I.val).map (finCongr (by rw [I.property])).toEmbedding
  left_inv D := compToDescentSet_descentSetToComp n D
  right_inv I := by apply Subtype.ext; rcases I with ⟨I, rfl⟩; simp

@[simp]
theorem descentSetCompEquiv_apply (n : ℕ) (D : Finset (Fin (n - 1))) :
    (descentSetCompEquiv n D).val = descentSetToComp n D := by rw [descentSetCompEquiv]; rfl

@[simp]
theorem descentSetCompEquiv_symm_apply (n : ℕ) (I : {I : List ℕ+ // NSym.compWeight I = n}) :
    (descentSetCompEquiv n).symm I =
      (compToDescentSet I.val).map (finCongr (by rw [I.property])).toEmbedding := by
  rw [descentSetCompEquiv]; rfl

end Compositions

section CompDominance

/-- Dominance order on strong compositions: equal weight and pointwise prefix-sum dominance. -/
def CompDominates (I J : List ℕ+) : Prop :=
  NSym.compWeight I = NSym.compWeight J ∧
    ∀ k : ℕ, NSym.compWeight (J.take k) ≤ NSym.compWeight (I.take k)

theorem compDominates_iff {I J : List ℕ+} :
    CompDominates I J ↔ NSym.compWeight I = NSym.compWeight J ∧
      ∀ k : ℕ, NSym.compWeight (J.take k) ≤ NSym.compWeight (I.take k) := Iff.rfl

@[simp, refl]
theorem compDominates_refl (I : List ℕ+) : CompDominates I I := ⟨rfl, fun _ ↦ le_rfl⟩

@[trans]
theorem CompDominates.trans {I J K : List ℕ+} (h₁ : CompDominates I J) (h₂ : CompDominates J K) :
    CompDominates I K := ⟨h₁.1.trans h₂.1, fun k ↦ (h₂.2 k).trans (h₁.2 k)⟩

/-- Dominance on strong compositions is antisymmetric. -/
theorem CompDominates.antisymm {I J : List ℕ+} (h₁ : CompDominates I J) (h₂ : CompDominates J I) :
    I = J := eq_of_compWeight_take_eq h₁.1 fun k ↦ le_antisymm (h₂.2 k) (h₁.2 k)

/-- Dominance of descent-set compositions is equivalent to reverse prefix-count comparison. -/
theorem compDominates_descentSetToComp_iff {n : ℕ} (D₁ D₂ : Finset (Fin (n - 1))) :
    CompDominates (descentSetToComp n D₁) (descentSetToComp n D₂) ↔
      ∀ m ≤ n, (D₁.filter fun j ↦ j.val + 1 < m).card ≤ (D₂.filter fun j ↦ j.val + 1 < m).card := by
  simp only [compDominates_iff, compWeight_descentSetToComp, true_and]
  refine ⟨fun h m hm ↦ ?_, fun h k ↦ ?_⟩
  · rcases m with _ | m'; · simp
    set c := (D₂.filter fun j ↦ j.val + 1 < m' + 1).card
    rcases (le_compWeight_take_descentSetToComp_iff D₁ (c + 1) (m' + 1) hm).mp
      (((le_compWeight_take_descentSetToComp_iff D₂ (c + 1) (m' + 1) hm).mpr
        (.inr (Nat.lt_succ_self c))).trans (h (c + 1))) with h0 | hlt <;> omega
  · have hm := (compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp n D₂)
    exact (le_compWeight_take_descentSetToComp_iff D₁ k _ hm).mpr
      (((le_compWeight_take_descentSetToComp_iff D₂ k _ hm).mp le_rfl).imp id
        fun hlt ↦ (h _ hm).trans_lt hlt)

/-- **Complement reversal**: complementing descent sets reverses composition dominance. -/
theorem compDominates_compl_iff {n : ℕ} (D₁ D₂ : Finset (Fin (n - 1))) :
    CompDominates (descentSetToComp n D₁) (descentSetToComp n D₂) ↔
      CompDominates (descentSetToComp n (univ \ D₂)) (descentSetToComp n (univ \ D₁)) := by
  simp only [compDominates_descentSetToComp_iff]
  have hp : ∀ (D : Finset (Fin (n - 1))) (m : ℕ), (D.filter fun j ↦ j.val + 1 < m).card +
      ((univ \ D).filter fun j ↦ j.val + 1 < m).card =
      (univ.filter fun j : Fin (n - 1) ↦ j.val + 1 < m).card := fun D m ↦ by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun j h1 h2 ↦
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1)]
    congr 1; ext j; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
  constructor <;> intro h m hm <;> (have := hp D₁ m; have := hp D₂ m; have := h m hm; omega)

/-- The strong composition formed by the positive row lengths of a Young diagram `μ`. -/
def rowLengthsComp (μ : YoungDiagram) : List ℕ+ :=
  (List.finRange (μ.colLen 0)).map fun i ↦ Nat.toPNat (μ.rowLen i.val)
    (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))

@[simp]
theorem length_rowLengthsComp (μ : YoungDiagram) : (rowLengthsComp μ).length = μ.colLen 0 := by
  rw [rowLengthsComp, List.length_map, List.length_finRange]

@[simp]
theorem map_val_rowLengthsComp (μ : YoungDiagram) :
    (rowLengthsComp μ).map PNat.val = μ.rowLens := by
  rw [rowLengthsComp, YoungDiagram.rowLens]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]; rfl

@[simp]
theorem compWeight_rowLengthsComp (μ : YoungDiagram) :
    NSym.compWeight (rowLengthsComp μ) = μ.card := by
  rw [NSym.compWeight_def, map_val_rowLengthsComp, YoungDiagram.sum_rowLens_eq_card]

@[simp]
theorem compWeight_take_rowLengthsComp (μ : YoungDiagram) (k : ℕ) :
    NSym.compWeight ((rowLengthsComp μ).take k) = (μ.rowLens.take k).sum := by
  rw [NSym.compWeight_def, List.map_take, map_val_rowLengthsComp]

/-- For partitions of `n`, `CompDominates` on `rowLengthsComp` agrees with `Partition.Dominates`. -/
@[simp]
theorem compDominates_rowLengthsComp_ofPartition_iff {n : ℕ} {μ ν : n.Partition} :
    CompDominates (rowLengthsComp (YoungDiagram.ofPartition μ))
      (rowLengthsComp (YoungDiagram.ofPartition ν)) ↔ μ.Dominates ν := by
  simp [compDominates_iff, Nat.Partition.dominates_iff,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]

end CompDominance

section SYTDescent

private theorem syt_apply_pos {μ : YoungDiagram} (T : StandardYoungTableau μ) (a : Fin μ.card) :
    T ⟨(T.toTableau.rowIndex a, T.toTableau.colIndex a), T.toTableau.rowIndex_colIndex_mem a⟩ =
      a := by
  rw [show (⟨_, T.toTableau.rowIndex_colIndex_mem a⟩ : ↥μ.cells) = T.toTableau.symm a from
    Subtype.ext (Prod.ext (YoungTableau.rowIndex_def _ a) (YoungTableau.colIndex_def _ a)),
    ← StandardYoungTableau.toTableau_apply, Equiv.apply_symm_apply]

/-- Descent set of `T : StandardYoungTableau μ`: indices `j` with `rowIndex j < rowIndex (j+1)`. -/
def sytDescentSet {μ : YoungDiagram} (T : StandardYoungTableau μ) : Finset (Fin (μ.card - 1)) :=
  univ.filter fun j ↦
    T.toTableau.rowIndex ⟨j.val, by omega⟩ < T.toTableau.rowIndex ⟨j.val + 1, by omega⟩

@[simp]
theorem mem_sytDescentSet_iff {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (j : Fin (μ.card - 1)) : j ∈ sytDescentSet T ↔
      T.toTableau.rowIndex ⟨j.val, by omega⟩ < T.toTableau.rowIndex ⟨j.val + 1, by omega⟩ := by
  simp [sytDescentSet]

private theorem syt_gap_of_row_col_lt {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {a b : Fin μ.card} (hr : T.toTableau.rowIndex a < T.toTableau.rowIndex b)
    (hc : T.toTableau.colIndex a < T.toTableau.colIndex b) : a.val + 1 < b.val := by
  have hb := T.toTableau.rowIndex_colIndex_mem b; have hm := μ.up_left_mem hr.le le_rfl hb
  have h1 : a.val < (T ⟨_, hm⟩).val := by simpa [syt_apply_pos T a] using T.row_strict hc hm
  have h2 : (T ⟨_, hm⟩).val < b.val := by simpa [syt_apply_pos T b] using T.col_strict hr hb
  omega

/-- Consecutive labels in a SYT satisfy `rowIndex j < rowIndex (j+1) ↔ colIndex (j+1) ≤ colIndex j`.
-/
theorem rowIndex_lt_succ_iff_colIndex_ge {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (j : Fin (μ.card - 1)) :
    T.toTableau.rowIndex ⟨j.val, by omega⟩ < T.toTableau.rowIndex ⟨j.val + 1, by omega⟩ ↔
      T.toTableau.colIndex ⟨j.val + 1, by omega⟩ ≤ T.toTableau.colIndex ⟨j.val, by omega⟩ := by
  set a : Fin μ.card := ⟨j.val, by omega⟩; set b : Fin μ.card := ⟨j.val + 1, by omega⟩
  refine ⟨fun hr ↦ not_lt.mp fun hc ↦ by
      have := syt_gap_of_row_col_lt T hr hc; dsimp [a, b] at this; omega,
    fun hc ↦ not_le.mp fun hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with hre | hrl <;> rcases eq_or_lt_of_le hc with hce | hcl
  · have : b.val = a.val := congrArg Fin.val (T.toTableau.rowIndex_colIndex_injective
      (Prod.ext hre hce)); dsimp [a, b] at this; omega
  · have : b.val < a.val := T.lt_of_colIndex_lt hre hcl; dsimp [a, b] at this; omega
  · have : b.val < a.val := T.lt_of_rowIndex_lt hce hrl; dsimp [a, b] at this; omega
  · have := syt_gap_of_row_col_lt T hrl hcl; dsimp [a, b] at this; omega

/-- **Transposition complements the descent set of a standard Young tableau.** -/
@[simp]
theorem sytDescentSet_transpose {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    (sytDescentSet T.transpose).map (finCongr (by rw [YoungDiagram.card_transpose])).toEmbedding =
      univ \ sytDescentSet T := by
  ext j; simp only [mem_map, mem_sytDescentSet_iff, Equiv.toEmbedding_apply, finCongr_apply,
    mem_sdiff, mem_univ, true_and, StandardYoungTableau.transpose_toTableau,
    YoungTableau.rowIndex_transpose, rowIndex_lt_succ_iff_colIndex_ge, not_le]
  exact ⟨fun ⟨_, hi, hij⟩ ↦ hij ▸ hi,
    fun h ↦ ⟨⟨j.val, by rw [YoungDiagram.card_transpose]; exact j.isLt⟩, h, Fin.ext rfl⟩⟩

/-- The composition associated to `sytDescentSet (rowSuperstandard μ)` is `rowLengthsComp μ`. -/
@[simp]
theorem descentSetToComp_rowSuperstandard (μ : YoungDiagram) :
    descentSetToComp μ.card (sytDescentSet (StandardYoungTableau.rowSuperstandard μ)) =
      rowLengthsComp μ := by
  set T := StandardYoungTableau.rowSuperstandard μ
  have hD : sytDescentSet T = (compToDescentSet (rowLengthsComp μ)).map
      (finCongr (by rw [compWeight_rowLengthsComp])).toEmbedding := by
    ext j; simp only [mem_map, mem_compToDescentSet_iff, Equiv.toEmbedding_apply,
      mem_sytDescentSet_iff, length_rowLengthsComp, compWeight_take_rowLengthsComp,
      YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
    refine ⟨fun hlt ↦ ?_, fun ⟨i, ⟨k, hk1, hk2, hsum⟩, hij⟩ ↦ ?_⟩
    · set a : Fin μ.card := ⟨j.val, by omega⟩; set b : Fin μ.card := ⟨j.val + 1, by omega⟩
      have hread : ∀ x : Fin μ.card,
          ∑ r ∈ range (T.toTableau.rowIndex x), μ.rowLen r + T.toTableau.colIndex x = x.val :=
        fun x ↦ by simpa [T, StandardYoungTableau.rowSuperstandard_apply_val,
          YoungDiagram.readingIndex_def] using congrArg Fin.val (syt_apply_pos T x)
      have ha := hread a; have hb := hread b
      have hja : a.val = j.val := rfl; have hjb : b.val = j.val + 1 := rfl
      have hm := sum_le_sum_of_subset (f := μ.rowLen) (range_subset_range.mpr hlt)
      rw [sum_range_succ] at hm
      have := YoungDiagram.mem_iff_lt_rowLen.mp (T.toTableau.rowIndex_colIndex_mem a)
      have := YoungDiagram.lt_colLen_zero_of_mem (T.toTableau.rowIndex_colIndex_mem b)
      exact ⟨⟨j.val, by rw [compWeight_rowLengthsComp]; exact j.isLt⟩, ⟨T.toTableau.rowIndex a + 1,
        by omega, by omega, by dsimp only; rw [sum_range_succ]; omega⟩, Fin.ext rfl⟩
    · have hij_val : i.val = j.val := congrArg Fin.val hij; rw [hij_val] at hsum
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : k - 1 < μ.colLen 0))
      have hrow : ∀ c (hc : c ∈ μ) (x : Fin μ.card), T ⟨c, hc⟩ = x →
          T.toTableau.rowIndex x = c.1 := fun c hc x hx ↦ by
        rw [← hx, ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply]
      have hra := hrow (k - 1, μ.rowLen (k - 1) - 1) (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        ⟨j.val, by omega⟩ (Fin.ext (by
          rw [StandardYoungTableau.rowSuperstandard_apply_val, YoungDiagram.readingIndex_def]
          dsimp only; conv_lhs at hsum => rw [show k = (k - 1) + 1 by omega, sum_range_succ]
          omega))
      have hrb := hrow (k, 0) (YoungDiagram.mem_iff_lt_colLen.mpr hk2) ⟨j.val + 1, by omega⟩
        (Fin.ext (by rw [StandardYoungTableau.rowSuperstandard_apply_val,
          YoungDiagram.readingIndex_def]; dsimp only; omega))
      omega
  rw [hD, descentSetToComp_map_finCongr (compWeight_rowLengthsComp μ),
    descentSetToComp_compToDescentSet]

/-- The composition of `univ \ sytDescentSet (colSuperstandard μ)` is `rowLengthsComp μ.transpose`.
-/
@[simp]
theorem descentSetToComp_compl_colSuperstandard (μ : YoungDiagram) :
    descentSetToComp μ.card (univ \ sytDescentSet (StandardYoungTableau.colSuperstandard μ)) =
      rowLengthsComp μ.transpose := by
  rw [← sytDescentSet_transpose (StandardYoungTableau.colSuperstandard μ),
    descentSetToComp_map_finCongr μ.card_transpose, StandardYoungTableau.transpose_colSuperstandard,
    descentSetToComp_rowSuperstandard]

private theorem rowIndex_le_card_des {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ∀ v (hv : v < μ.card), T.toTableau.rowIndex ⟨v, hv⟩ ≤
      ((sytDescentSet T).filter fun j ↦ j.val < v).card := fun v ↦ by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      intro hv; rcases v with _ | k
      · by_contra hne
        have hlt := T.col_strict (by omega : 0 < T.toTableau.rowIndex ⟨0, hv⟩)
          (T.toTableau.rowIndex_colIndex_mem ⟨0, hv⟩)
        rw [syt_apply_pos T ⟨0, hv⟩] at hlt; exact Nat.not_lt_zero _ hlt
      · set m : Fin μ.card := ⟨k + 1, hv⟩; set j : Fin (μ.card - 1) := ⟨k, by omega⟩
        have hstep := card_filter_lt_succ (sytDescentSet T) j
        change ((sytDescentSet T).filter fun i ↦ i.val < k + 1).card =
          ((sytDescentSet T).filter fun i ↦ i.val < k).card +
            if j ∈ sytDescentSet T then 1 else 0 at hstep
        rw [hstep]; split_ifs with hj
        · by_cases hrm : T.toTableau.rowIndex m = 0; · omega
          have hmem := T.toTableau.rowIndex_colIndex_mem m; set r := T.toTableau.rowIndex m - 1
          set p := T ⟨(r, T.toTableau.colIndex m), μ.up_left_mem (by omega) le_rfl hmem⟩
          have hpm : p < m := by
            simpa [syt_apply_pos T m] using
              T.col_strict (by omega : r < T.toTableau.rowIndex m) hmem
          have hpm' : p.val < k + 1 := hpm; have hp := ih p.val hpm' p.isLt
          rw [show T.toTableau.rowIndex p = r by
            dsimp [p]; rw [← StandardYoungTableau.toTableau_apply,
              YoungTableau.rowIndex_apply]] at hp
          have := card_le_card (s := (sytDescentSet T).filter fun i ↦ i.val < p.val)
            (t := (sytDescentSet T).filter fun i ↦ i.val < k) fun i hi ↦
              mem_filter.mpr ⟨(mem_filter.mp hi).1, by have := (mem_filter.mp hi).2; omega⟩
          omega
        · rw [mem_sytDescentSet_iff] at hj
          have hnot : ¬ T.toTableau.rowIndex ⟨k, by omega⟩ < T.toTableau.rowIndex m := hj
          have := ih k (Nat.lt_succ_self k) (by omega); omega

private theorem card_filter_val_lt {n s : ℕ} (hs : s ≤ n) :
    (univ.filter fun x : Fin n ↦ x.val < s).card = s := by
  rw [Finset.card_bij (fun (x : Fin n) _ ↦ x.val) (fun _ hx ↦ mem_range.mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, (mem_range.mp hi).trans_le hs⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩), card_range]

private theorem filter_val_lt_sub {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : ℕ) :
    (univ.filter fun x : Fin μ.card ↦
        x.val < NSym.compWeight ((descentSetToComp μ.card (sytDescentSet T)).take k)) ⊆
      univ.filter fun x : Fin μ.card ↦ T.toTableau.rowIndex x < k := fun x hx ↦ by
  set s := NSym.compWeight ((descentSetToComp μ.card (sytDescentSet T)).take k)
  have hs : s ≤ μ.card := (compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _)
  have hx' : x.val < s := (mem_filter.mp hx).2
  have hrow : T.toTableau.rowIndex x ≤ ((sytDescentSet T).filter fun j ↦ j.val < x.val).card :=
    rowIndex_le_card_des T x.val x.isLt
  have hd : ((sytDescentSet T).filter fun j ↦ j.val + 1 < s).card < k := by
    rcases (le_compWeight_take_descentSetToComp_iff (sytDescentSet T) k s hs).mp le_rfl with
      h0 | hlt <;> [omega; exact hlt]
  have := card_le_card (s := (sytDescentSet T).filter fun j ↦ j.val < x.val)
    (t := (sytDescentSet T).filter fun j ↦ j.val + 1 < s) fun j hj ↦
      mem_filter.mpr ⟨(mem_filter.mp hj).1, by have := (mem_filter.mp hj).2; omega⟩
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

/-- **Dominance maximality of the row-superstandard tableau** of shape `μ`. -/
theorem compDominates_rowSuperstandard {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    CompDominates (rowLengthsComp μ) (descentSetToComp μ.card (sytDescentSet T)) :=
  ⟨(compWeight_rowLengthsComp μ).trans (compWeight_descentSetToComp _ _).symm, fun k ↦ by
    rw [compWeight_take_rowLengthsComp, ← T.toTableau.card_filter_rowIndex_lt k,
      ← card_filter_val_lt ((compWeight_take_le _ k).trans_eq (compWeight_descentSetToComp _ _))]
    exact card_le_card (filter_val_lt_sub T k)⟩

/-- **Uniqueness of the dominant SYT**: its descent composition dominates `λ` iff `T = T_λ^row`. -/
theorem compDominates_rowSuperstandard_eq_iff {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    CompDominates (descentSetToComp μ.card (sytDescentSet T)) (rowLengthsComp μ) ↔
      T = StandardYoungTableau.rowSuperstandard μ := by
  refine ⟨fun hdom ↦ StandardYoungTableau.rowIndex_injective μ (funext fun x ↦ ?_),
    fun h ↦ h ▸ by rw [descentSetToComp_rowSuperstandard]⟩
  have hset : ∀ (U : StandardYoungTableau μ),
      descentSetToComp μ.card (sytDescentSet U) = rowLengthsComp μ → ∀ k,
      (univ.filter fun y : Fin μ.card ↦ U.toTableau.rowIndex y < k) =
        univ.filter fun y : Fin μ.card ↦ y.val < (μ.rowLens.take k).sum := fun U hU k ↦ by
    have hsub := filter_val_lt_sub U k; rw [hU, compWeight_take_rowLengthsComp] at hsub
    have hs : (μ.rowLens.take k).sum ≤ μ.card := by
      rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst]; exact card_filter_le _ _
    have := card_filter_val_lt hs; have := U.toTableau.card_filter_rowIndex_lt k
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hiff : ∀ k, T.toTableau.rowIndex x < k ↔
      (StandardYoungTableau.rowSuperstandard μ).toTableau.rowIndex x < k := fun k ↦ by
    simpa using Finset.ext_iff.mp ((hset T (hdom.antisymm (compDominates_rowSuperstandard T)) k)
      |>.trans (hset _ (descentSetToComp_rowSuperstandard μ) k).symm) x
  exact le_antisymm (Nat.le_of_lt_succ ((hiff _).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((hiff _).mp (Nat.lt_succ_self _)))

/-- **Dominance minimality of the column-superstandard tableau** of shape `μ`. -/
theorem compDominates_colSuperstandard {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    CompDominates (descentSetToComp μ.card (sytDescentSet T))
      (descentSetToComp μ.card (sytDescentSet (StandardYoungTableau.colSuperstandard μ))) := by
  rw [compDominates_compl_iff, descentSetToComp_compl_colSuperstandard, ← sytDescentSet_transpose T,
    descentSetToComp_map_finCongr μ.card_transpose]
  exact compDominates_rowSuperstandard T.transpose

/-- **Uniqueness of the subordinate (dominance-minimal) SYT** of shape `μ`. -/
theorem compDominates_colSuperstandard_eq_iff {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    CompDominates
        (descentSetToComp μ.card (sytDescentSet (StandardYoungTableau.colSuperstandard μ)))
        (descentSetToComp μ.card (sytDescentSet T)) ↔
      T = StandardYoungTableau.colSuperstandard μ := by
  refine ⟨fun h ↦ (StandardYoungTableau.transposeEquiv μ).injective ?_, fun h ↦ h ▸ by rfl⟩
  have h' := (compDominates_compl_iff _ _).mp h
  rw [descentSetToComp_compl_colSuperstandard, ← sytDescentSet_transpose T,
    descentSetToComp_map_finCongr μ.card_transpose] at h'
  simp [(compDominates_rowSuperstandard_eq_iff T.transpose).mp h']

end SYTDescent

section FundamentalQSym

/-- Weakly increasing sequences `f : Fin n → Fin d` with strict increases at descents in `D`. -/
def descentCompatibleSeqs (d n : ℕ) (D : Finset (Fin (n - 1))) : Finset (Fin n → Fin d) :=
  univ.filter fun f ↦ Monotone f ∧ ∀ j ∈ D, f ⟨j.val, by omega⟩ < f ⟨j.val + 1, by omega⟩

@[simp]
theorem mem_descentCompatibleSeqs_iff {d n : ℕ} {D : Finset (Fin (n - 1))} {f : Fin n → Fin d} :
    f ∈ descentCompatibleSeqs d n D ↔
      Monotone f ∧ ∀ j ∈ D, f ⟨j.val, by omega⟩ < f ⟨j.val + 1, by omega⟩ := by
  simp [descentCompatibleSeqs]

/-- Exponent vector `Fin d →₀ ℕ` recording fiber cardinalities of `f : Fin n → Fin d`. -/
noncomputable def seqWeight {d n : ℕ} (f : Fin n → Fin d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (univ.filter fun k ↦ f k = i).card

@[simp]
theorem seqWeight_apply {d n : ℕ} (f : Fin n → Fin d) (i : Fin d) :
    seqWeight f i = (univ.filter fun k ↦ f k = i).card := by rw [seqWeight]; rfl

/-- The sum of entries of `seqWeight f` equals `n`. -/
theorem sum_seqWeight {d n : ℕ} (f : Fin n → Fin d) : ∑ i : Fin d, seqWeight f i = n := by
  simp only [seqWeight_apply]
  simpa using (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    fun _ _ ↦ mem_univ _).symm

/-- Variable product along `f` equals `monomial (seqWeight f) 1`. -/
theorem prod_X_eq_monomial_seqWeight (R : Type*) [CommSemiring R] {d n : ℕ} (f : Fin n → Fin d) :
    (∏ k : Fin n, (X (f k) : MvPolynomial (Fin d) R)) = monomial (seqWeight f) 1 := by
  rw [← prod_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ ↦ mem_univ _),
    monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact prod_congr rfl fun i _ ↦ by
    rw [seqWeight_apply, ← prod_const]; exact prod_congr rfl fun _ hk ↦ by rw [(mem_filter.mp hk).2]

/-- **Gessel's fundamental quasisymmetric polynomial** `Q_{D, n}(x₀, …, x_{d-1})` over `R`. -/
noncomputable def fundamentalQSym (R : Type*) [CommSemiring R] (d n : ℕ)
    (D : Finset (Fin (n - 1))) : MvPolynomial (Fin d) R :=
  ∑ f ∈ descentCompatibleSeqs d n D, ∏ k : Fin n, X (f k)

/-- Unfolded formula for `fundamentalQSym`. -/
theorem fundamentalQSym_def (R : Type*) [CommSemiring R] (d n : ℕ) (D : Finset (Fin (n - 1))) :
    fundamentalQSym R d n D = ∑ f ∈ descentCompatibleSeqs d n D, ∏ k : Fin n, X (f k) := by
  rw [fundamentalQSym]

/-- Monomial expansion of `fundamentalQSym`. -/
theorem fundamentalQSym_eq_sum_monomial (R : Type*) [CommSemiring R] (d n : ℕ)
    (D : Finset (Fin (n - 1))) :
    fundamentalQSym R d n D = ∑ f ∈ descentCompatibleSeqs d n D, monomial (seqWeight f) 1 := by
  rw [fundamentalQSym_def]; exact sum_congr rfl fun f _ ↦ prod_X_eq_monomial_seqWeight R f

/-- In degree `0`, `fundamentalQSym` equals `1`. -/
@[simp]
theorem fundamentalQSym_zero (R : Type*) [CommSemiring R] (d : ℕ) (D : Finset (Fin (0 - 1))) :
    fundamentalQSym R d 0 D = 1 := by
  rw [fundamentalQSym_def, show descentCompatibleSeqs d 0 D = univ from eq_univ_iff_forall.mpr
    fun _ ↦ mem_descentCompatibleSeqs_iff.mpr ⟨fun a _ _ ↦ Fin.elim0 a, fun j _ ↦ Fin.elim0 j⟩,
    univ_unique, sum_singleton, univ_eq_empty, prod_empty]

/-- In `0` variables and positive degree, `fundamentalQSym` equals `0`. -/
@[simp]
theorem fundamentalQSym_zero_vars (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (D : Finset (Fin (n - 1))) : fundamentalQSym R 0 n D = 0 := by
  rw [fundamentalQSym_def, show descentCompatibleSeqs 0 n D = ∅ from
    eq_empty_of_forall_notMem fun f _ ↦ Fin.elim0 (f ⟨0, hn⟩), sum_empty]

/-- `fundamentalQSym R d n D` is homogeneous of degree `n`. -/
theorem fundamentalQSym_isHomogeneous (R : Type*) [CommSemiring R] (d n : ℕ)
    (D : Finset (Fin (n - 1))) : (fundamentalQSym R d n D).IsHomogeneous n := by
  rw [fundamentalQSym_eq_sum_monomial]
  exact IsHomogeneous.sum _ _ _ fun f _ ↦
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (sum_seqWeight f))

/-- Semiring homomorphisms commute with `fundamentalQSym`. -/
theorem map_fundamentalQSym {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d n : ℕ) (D : Finset (Fin (n - 1))) :
    map φ (fundamentalQSym R d n D) = fundamentalQSym S d n D := by
  simp only [fundamentalQSym_eq_sum_monomial, map_sum, map_monomial, map_one]

/-- Coefficient formula for `fundamentalQSym`. -/
theorem coeff_fundamentalQSym (R : Type*) [CommSemiring R] (d n : ℕ) (D : Finset (Fin (n - 1)))
    (e : Fin d →₀ ℕ) : (fundamentalQSym R d n D).coeff e =
      (((descentCompatibleSeqs d n D).filter fun f ↦ seqWeight f = e).card : R) := by
  classical
  simp only [fundamentalQSym_eq_sum_monomial, coeff_sum, coeff_monomial, eq_comm (a := e),
    sum_boole]

private def cellKey {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) (c : ↥μ.cells) : ℕ ×ₗ ℕ :=
  toLex (U.val c.val.1 c.val.2, c.val.2)

private theorem cellKey_inj {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) :
    Function.Injective (cellKey U) := fun c₁ c₂ h ↦ by
  have h1 : U.val c₁.val.1 c₁.val.2 = U.val c₂.val.1 c₂.val.2 := congrArg (fun p ↦ (ofLex p).1) h
  have h2 : c₁.val.2 = c₂.val.2 := congrArg (fun p ↦ (ofLex p).2) h
  refine Subtype.ext (Prod.ext ?_ h2)
  rcases lt_trichotomy c₁.val.1 c₂.val.1 with hl | he | hg
  · have := U.val.col_strict hl (h2.symm ▸ c₂.property : (c₂.val.1, c₁.val.2) ∈ μ)
    rw [h2] at this h1; omega
  · exact he
  · have := U.val.col_strict hg (h2 ▸ c₁.property : (c₁.val.1, c₂.val.2) ∈ μ)
    rw [← h2] at this h1; omega

private noncomputable def stdTab {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) :
    StandardYoungTableau μ :=
  let S := univ.image (cellKey U)
  have hcard : S.card = μ.card := by
    rw [card_image_of_injective _ (cellKey_inj U), card_univ, Fintype.card_coe]
  let e : ↥μ.cells ≃ Fin μ.card :=
    (Equiv.ofBijective (fun c : ↥μ.cells ↦ (⟨cellKey U c, mem_image_of_mem _ (mem_univ c)⟩ : S))
      ⟨fun _ _ h ↦ cellKey_inj U (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦
        let ⟨c, _, hc⟩ := mem_image.mp hy; ⟨c, Subtype.ext hc⟩⟩).trans
      (S.orderIsoOfFin hcard).symm.toEquiv
  have hlt : ∀ c₁ c₂, e c₁ < e c₂ ↔ cellKey U c₁ < cellKey U c₂ := fun _ _ ↦
    (S.orderIsoOfFin hcard).symm.lt_iff_lt
  { toTableau := e
    row_strict' h hc := (hlt _ _).mpr <| Prod.Lex.lt_iff.mpr <| by
      dsimp [cellKey]; exact (eq_or_lt_of_le (U.val.row_weak_of_le h.le hc)).elim
        (fun he ↦ .inr ⟨he, h⟩) .inl
    col_strict' h hc := (hlt _ _).mpr <| Prod.Lex.lt_iff.mpr <| .inl (U.val.col_strict h hc) }

private theorem stdTab_lt_iff {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ)
    (c₁ c₂ : ↥μ.cells) : stdTab U c₁ < stdTab U c₂ ↔ cellKey U c₁ < cellKey U c₂ :=
  ((univ.image (cellKey U)).orderIsoOfFin (by
    rw [card_image_of_injective _ (cellKey_inj U), card_univ, Fintype.card_coe])).symm.lt_iff_lt

private noncomputable def stdSeq {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) :
    Fin μ.card → Fin d := fun k ↦
  let c := (stdTab U).toTableau.symm k
  ⟨U.val c.val.1 c.val.2, U.property c.val.1 c.val.2 c.property⟩

private theorem stdSeq_mem {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) :
    stdSeq U ∈ descentCompatibleSeqs d μ.card (sytDescentSet (stdTab U)) := by
  have hk : ∀ {k₁ k₂ : Fin μ.card}, k₁ < k₂ →
      cellKey U ((stdTab U).toTableau.symm k₁) < cellKey U ((stdTab U).toTableau.symm k₂) :=
    fun h ↦ (stdTab_lt_iff U _ _).mp
      (by simpa only [← StandardYoungTableau.toTableau_apply, Equiv.apply_symm_apply] using h)
  refine mem_descentCompatibleSeqs_iff.mpr ⟨fun k₁ k₂ h12 ↦ ?_, fun j hj ↦ ?_⟩
  · rcases eq_or_lt_of_le h12 with rfl | hl; · exact le_rfl
    exact Fin.le_def.mpr ((Prod.Lex.lt_iff.mp (hk hl)).elim le_of_lt fun h ↦ h.1.le)
  · rw [mem_sytDescentSet_iff, rowIndex_lt_succ_iff_colIndex_ge, YoungTableau.colIndex_def,
      YoungTableau.colIndex_def] at hj
    exact (Prod.Lex.lt_iff.mp (hk (Fin.lt_def.mpr (Nat.lt_succ_self j.val) :
      (⟨j.val, by omega⟩ : Fin μ.card) < ⟨j.val + 1, by omega⟩))).elim
      (fun hlt ↦ Fin.lt_def.mpr hlt) fun ⟨_, hc⟩ ↦ absurd hc hj.not_gt

private theorem no_des_on_eq_fiber {d : ℕ} {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {f : Fin μ.card → Fin d} (hf : f ∈ descentCompatibleSeqs d μ.card (sytDescentSet T))
    {a b : Fin μ.card} (hab : a.val < b.val) (hfe : (f a).val = (f b).val) :
    T.toTableau.rowIndex b ≤ T.toTableau.rowIndex a ∧
      T.toTableau.colIndex a < T.toTableau.colIndex b := by
  have ⟨hmono, hdes⟩ := mem_descentCompatibleSeqs_iff.mp hf
  have hstep : ∀ t (ht : a.val + t ≤ b.val),
      T.toTableau.rowIndex ⟨a.val + t, by omega⟩ ≤ T.toTableau.rowIndex a ∧
        T.toTableau.colIndex a + t ≤ T.toTableau.colIndex ⟨a.val + t, by omega⟩ := by
    intro t; induction t with
    | zero => intro _; exact ⟨le_of_eq (by congr 1), le_of_eq (by simp)⟩
    | succ t ih =>
        intro ht; have ⟨hr, hc⟩ := ih (by omega)
        have hn : (⟨a.val + t, by omega⟩ : Fin (μ.card - 1)) ∉ sytDescentSet T := fun hD ↦ by
          have : (f a).val < (f b).val := lt_of_le_of_lt (hmono (Fin.le_def.mpr (by simp)))
            (lt_of_lt_of_le (hdes _ hD) (hmono (Fin.le_def.mpr ht)))
          omega
        have hnr : T.toTableau.rowIndex ⟨a.val + (t + 1), by omega⟩ ≤
            T.toTableau.rowIndex ⟨a.val + t, by omega⟩ :=
          not_lt.mp ((mem_sytDescentSet_iff T _).not.mp hn)
        have hnc : T.toTableau.colIndex ⟨a.val + t, by omega⟩ <
            T.toTableau.colIndex ⟨a.val + (t + 1), by omega⟩ := by
          rw [mem_sytDescentSet_iff, rowIndex_lt_succ_iff_colIndex_ge, not_le] at hn; exact hn
        exact ⟨hnr.trans hr, by omega⟩
  have ⟨hr, hc⟩ := hstep (b.val - a.val) (by omega)
  rw [show (⟨a.val + (b.val - a.val), _⟩ : Fin μ.card) = b from Fin.ext (by dsimp; omega)] at hr hc
  exact ⟨hr, by omega⟩

private noncomputable def destd {d : ℕ} {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (f : Fin μ.card → Fin d) (hf : f ∈ descentCompatibleSeqs d μ.card (sytDescentSet T)) :
    BoundedSSYT d μ := by
  classical
  have ⟨hmono, _⟩ := mem_descentCompatibleSeqs_iff.mp hf
  refine ⟨{
    entry i j := if h : (i, j) ∈ μ then (f (T ⟨(i, j), h⟩)).val else 0
    row_weak' h12 hc := by
      simp only [dite_eq_left (μ.up_left_mem le_rfl h12.le hc), dite_eq_left hc]
      exact hmono (T.row_strict h12 hc).le
    col_strict' {i₁ i₂ j} h12 hc := by
      have hc₁ := μ.up_left_mem h12.le le_rfl hc
      simp only [dite_eq_left hc₁, dite_eq_left hc]
      have hab := T.col_strict h12 hc
      refine lt_of_le_of_ne (hmono hab.le) fun heq ↦ ?_
      have hr := (no_des_on_eq_fiber T hf hab heq).1
      simp only [← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply] at hr; omega
    zeros' h := dite_eq_right h }, fun i j hm ↦ by
      change (if h : (i, j) ∈ μ then (f (T ⟨(i, j), h⟩)).val else 0) < d
      rw [dite_eq_left hm]; exact (f _).isLt⟩

private theorem destd_std {d : ℕ} {μ : YoungDiagram} (U : BoundedSSYT d μ) :
    destd (stdTab U) (stdSeq U) (stdSeq_mem U) = U := Subtype.ext <| SemistandardYoungTableau.ext
  fun i j ↦ by
    change (if h : (i, j) ∈ μ then (stdSeq U (stdTab U ⟨(i, j), h⟩)).val else 0) = _
    split_ifs with hm
    · simp only [stdSeq, ← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
    · exact (U.val.zeros hm).symm

private theorem std_destd {d : ℕ} {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (f : Fin μ.card → Fin d) (hf : f ∈ descentCompatibleSeqs d μ.card (sytDescentSet T)) :
    stdTab (destd T f hf) = T ∧ stdSeq (destd T f hf) = f := by
  set U := destd T f hf
  have hU : ∀ c : ↥μ.cells, U.val c.val.1 c.val.2 = (f (T c)).val := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    change (if h : (i, j) ∈ μ then (f (T ⟨(i, j), h⟩)).val else 0) = _
    rw [dite_eq_left ((μ.mem_cells _).mp hij)]
  have hT : stdTab U = T := by
    have hsm : StrictMono fun k : Fin μ.card ↦ stdTab U (T.toTableau.symm k) := fun k₁ k₂ h12 ↦ by
      set c₁ := T.toTableau.symm k₁; set c₂ := T.toTableau.symm k₂
      have hlt : T c₁ < T c₂ := by
        simpa only [c₁, c₂, ← StandardYoungTableau.toTableau_apply, Equiv.apply_symm_apply]
          using h12
      rw [stdTab_lt_iff, cellKey, cellKey, Prod.Lex.lt_iff, hU c₁, hU c₂]; dsimp only [ofLex_toLex]
      rcases eq_or_lt_of_le (Fin.le_def.mp ((mem_descentCompatibleSeqs_iff.mp hf).1 hlt.le)) with
        heq | hlf; swap; · exact .inl hlf
      refine .inr ⟨heq, ?_⟩
      simpa only [← StandardYoungTableau.toTableau_apply, YoungTableau.colIndex_apply] using
        (no_des_on_eq_fiber T hf hlt heq).2
    exact StandardYoungTableau.ext fun c ↦ by
      simpa only [← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply, id_eq] using
        congrFun hsm.eq_id (T c)
  exact ⟨hT, funext fun k ↦ Fin.ext (by
    dsimp [stdSeq]; rw [hU, show (stdTab U).toTableau.symm k = T.toTableau.symm k by rw [hT],
      ← StandardYoungTableau.toTableau_apply, Equiv.apply_symm_apply])⟩

/-- **Gessel's fundamental expansion of diagram Schur polynomials** over any commutative semiring.
-/
theorem diagramSchurPoly_eq_sum_fundamentalQSym (R : Type*) [CommSemiring R] (d : ℕ)
    (μ : YoungDiagram) : TauCeti.diagramSchurPoly d R μ =
      ∑ T : StandardYoungTableau μ, fundamentalQSym R d μ.card (sytDescentSet T) := by
  rw [TauCeti.diagramSchurPoly_eq_sum]; simp_rw [fundamentalQSym_eq_sum_monomial]
  rw [← sum_sigma univ (fun T ↦ descentCompatibleSeqs d μ.card (sytDescentSet T))
    fun p ↦ monomial (seqWeight p.2) (1 : R)]
  refine sum_bij' (fun U _ ↦ ⟨stdTab U, stdSeq U⟩) (fun p hp ↦ destd p.1 p.2 (mem_sigma.mp hp).2)
    (fun U _ ↦ mem_sigma.mpr ⟨mem_univ _, stdSeq_mem U⟩) (fun _ _ ↦ mem_univ _)
    (fun U _ ↦ destd_std U)
    (fun ⟨T, f⟩ hp ↦ let ⟨h1, h2⟩ := std_destd T f (mem_sigma.mp hp).2; Sigma.ext h1 (heq_of_eq h2))
    fun U _ ↦ congrArg (monomial · 1) <| Finsupp.ext fun i ↦ ?_
  rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, seqWeight_apply]
  exact card_bij (fun c hc ↦ stdTab U ⟨c, (mem_filter.mp hc).1⟩)
    (fun c hc ↦ mem_filter.mpr ⟨mem_univ _, Fin.ext (by
      simp only [stdSeq, ← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
      exact (mem_filter.mp hc).2)⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((stdTab U).injective h)) fun k hk ↦
      let c := (stdTab U).toTableau.symm k
      ⟨c.val, mem_filter.mpr ⟨c.property, by
        simpa [stdSeq] using congrArg Fin.val (mem_filter.mp hk).2⟩,
        by simpa only [← StandardYoungTableau.toTableau_apply] using
          (stdTab U).toTableau.apply_symm_apply k⟩

/-- **Gessel's fundamental expansion of partition Schur polynomials** in `Fin d`. -/
theorem schurPoly_eq_sum_fundamentalQSym (R : Type*) [CommSemiring R] (d n : ℕ)
    (μ : n.Partition) : TauCeti.schurPoly (Fin d) R μ =
      ∑ T : StandardYoungTableau (YoungDiagram.ofPartition μ),
        fundamentalQSym R d (YoungDiagram.ofPartition μ).card (sytDescentSet T) := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    diagramSchurPoly_eq_sum_fundamentalQSym]

end FundamentalQSym

section SchurPositivity

/-- A polynomial `p : MvPolynomial (Fin d) ℤ` is **Schur positive** of degree `n` if it is an `ℕ`-
linear combination of Schur polynomials `s_λ` over partitions `λ` of `n`. -/
def IsSchurPositive (n d : ℕ) (p : MvPolynomial (Fin d) ℤ) : Prop :=
  ∃ c : n.Partition → ℕ, p = ∑ l : n.Partition, (c l : ℤ) • TauCeti.schurPoly (Fin d) ℤ l

theorem isSchurPositive_iff {n d : ℕ} {p : MvPolynomial (Fin d) ℤ} : IsSchurPositive n d p ↔
    ∃ c : n.Partition → ℕ, p = ∑ l : n.Partition, (c l : ℤ) • TauCeti.schurPoly (Fin d) ℤ l := .rfl

/-- Uniform **Schur positivity** of a family `f : ∀ d, MvPolynomial (Fin d) ℤ` of degree `n`. -/
def IsSchurPositivePoly (n : ℕ) (f : ∀ d, MvPolynomial (Fin d) ℤ) : Prop :=
  ∃ c : n.Partition → ℕ, ∀ d, f d = ∑ l : n.Partition, (c l : ℤ) • TauCeti.schurPoly (Fin d) ℤ l

theorem isSchurPositivePoly_iff {n : ℕ} {f : ∀ d, MvPolynomial (Fin d) ℤ} :
    IsSchurPositivePoly n f ↔ ∃ c : n.Partition → ℕ,
      ∀ d, f d = ∑ l : n.Partition, (c l : ℤ) • TauCeti.schurPoly (Fin d) ℤ l := .rfl

/-- `0` is Schur positive of any degree `n`. -/
theorem IsSchurPositive.zero (n d : ℕ) : IsSchurPositive n d 0 :=
  ⟨fun _ ↦ 0, by simp⟩

/-- Schur positivity is closed under addition. -/
theorem IsSchurPositive.add {n d : ℕ} {p q : MvPolynomial (Fin d) ℤ}
    (hp : IsSchurPositive n d p) (hq : IsSchurPositive n d q) :
    IsSchurPositive n d (p + q) := by
  obtain ⟨c₁, h₁⟩ := hp; obtain ⟨c₂, h₂⟩ := hq
  refine ⟨fun l ↦ c₁ l + c₂ l, ?_⟩
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_add, add_smul]

/-- Schur positivity is closed under finite sums. -/
theorem IsSchurPositive.sum {ι : Type*} (s : Finset ι) {n d : ℕ}
    (f : ι → MvPolynomial (Fin d) ℤ) (hf : ∀ i ∈ s, IsSchurPositive n d (f i)) :
    IsSchurPositive n d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSchurPositive.zero n d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every Schur-positive polynomial in `Fin d` variables is symmetric. -/
theorem IsSchurPositive.isSymmetric {n d : ℕ} {p : MvPolynomial (Fin d) ℤ}
    (hp : IsSchurPositive n d p) : p.IsSymmetric := by
  obtain ⟨c, rfl⟩ := hp
  intro e
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_zsmul, TauCeti.schurPoly_isSymmetric l e]

/-- The zero family is uniformly Schur positive of any degree `n`. -/
theorem IsSchurPositivePoly.zero (n : ℕ) : IsSchurPositivePoly n (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

/-- Uniform Schur positivity is closed under pointwise addition. -/
theorem IsSchurPositivePoly.add {n : ℕ} {f g : ∀ d, MvPolynomial (Fin d) ℤ}
    (hf : IsSchurPositivePoly n f) (hg : IsSchurPositivePoly n g) :
    IsSchurPositivePoly n (fun d ↦ f d + g d) := by
  obtain ⟨c₁, h₁⟩ := hf; obtain ⟨c₂, h₂⟩ := hg
  refine ⟨fun l ↦ c₁ l + c₂ l, fun d ↦ ?_⟩
  dsimp only
  rw [h₁ d, h₂ d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_add, add_smul]

/-- Uniform Schur positivity is closed under finite pointwise sums. -/
theorem IsSchurPositivePoly.sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → ∀ d, MvPolynomial (Fin d) ℤ) (hf : ∀ i ∈ s, IsSchurPositivePoly n (f i)) :
    IsSchurPositivePoly n (fun d ↦ ∑ i ∈ s, f i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSchurPositivePoly.zero n
  | insert a s ha ih =>
    have hfun : (fun d ↦ ∑ i ∈ insert a s, f i d) = fun d ↦ f a d + ∑ i ∈ s, f i d :=
      funext fun d ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Specializing a uniformly Schur-positive family to `d` variables gives `IsSchurPositive`. -/
theorem IsSchurPositivePoly.spec {n : ℕ} {f : ∀ d, MvPolynomial (Fin d) ℤ}
    (hf : IsSchurPositivePoly n f) (d : ℕ) : IsSchurPositive n d (f d) :=
  let ⟨c, hc⟩ := hf; ⟨c, hc d⟩

/-- Every uniformly Schur-positive family is symmetric in every number of variables `d`. -/
theorem IsSchurPositivePoly.isSymmetric {n : ℕ} {f : ∀ d, MvPolynomial (Fin d) ℤ}
    (hf : IsSchurPositivePoly n f) (d : ℕ) : (f d).IsSymmetric :=
  (hf.spec d).isSymmetric

/-- Every Schur polynomial `s_λ` is uniformly Schur positive. -/
theorem isSchurPositivePoly_schurPoly (n : ℕ) (l : n.Partition) :
    IsSchurPositivePoly n (fun d ↦ TauCeti.schurPoly (Fin d) ℤ l) := by
  classical
  exact ⟨fun μ ↦ if μ = l then 1 else 0, fun d ↦ by simp [apply_ite (fun k : ℕ ↦ (k : ℤ))]⟩

/-- **Uniqueness of Schur coefficients** in `d ≥ n` variables over any commutative ring `R`. -/
theorem schur_coeff_eq_of_eq_sum {R : Type*} [CommRing R] {n d : ℕ} (hnd : n ≤ d)
    {a b : n.Partition → R} (h : ∑ l, a l • TauCeti.schurPoly (Fin d) R l =
      ∑ l, b l • TauCeti.schurPoly (Fin d) R l) : a = b := by
  have hli := TauCeti.linearIndependent_schurPoly (σ := Fin d) (R := R) (n := n) (by simpa)
  exact funext fun l ↦ sub_eq_zero.mp (linearIndependent_iff'.mp hli univ (fun l ↦ a l - b l)
    (by simp only [sub_smul, sum_sub_distrib, h, sub_self]) l (mem_univ l))

/-- **Refuting Schur positivity**: a negative Schur coefficient in `d ≥ n` variables precludes
`IsSchurPositive`. -/
theorem not_isSchurPositive_of_neg_coeff {n d : ℕ} (hnd : n ≤ d) {p : MvPolynomial (Fin d) ℤ}
    {a : n.Partition → ℤ} (hp : p = ∑ l, a l • TauCeti.schurPoly (Fin d) ℤ l) {l₀ : n.Partition}
    (hneg : a l₀ < 0) : ¬ IsSchurPositive n d p := fun ⟨c, hc⟩ ↦ by
  have := congrFun (schur_coeff_eq_of_eq_sum hnd (hp.symm.trans hc)) l₀; omega

end SchurPositivity

section Witnesses

/-- Positive witness for `CompDominates`: `[2, 1]` dominates `[1, 2]`. -/
theorem compDominates_witness_pos : CompDominates [2, 1] [1, 2] :=
  ⟨by simp [NSym.compWeight_def], fun k ↦ by rcases k with _ | _ | k <;> simp [NSym.compWeight_def]⟩

/-- Negative witness for `CompDominates`: `[1, 2]` does not dominate `[2, 1]`. -/
theorem compDominates_witness_neg : ¬ CompDominates [1, 2] [2, 1] := fun h ↦ by
  have h1 := h.2 1; simp [NSym.compWeight_def] at h1

/-- Positive witness for `sytDescentSet`: `0` is a descent of `rowSuperstandard` on `(1, 1)`. -/
theorem sytDescentSet_witness_pos :
    (⟨0, by simp⟩ : Fin ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).card - 1)) ∈
      sytDescentSet (StandardYoungTableau.rowSuperstandard
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))) := by
  set μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2); by_contra hnot
  have he : sytDescentSet (StandardYoungTableau.rowSuperstandard μ) = ∅ :=
    eq_empty_of_forall_notMem fun j hj ↦ hnot (by
      have : j.val < 1 := by simpa [μ] using j.isLt
      rwa [show j = ⟨0, by simp [μ]⟩ from Fin.ext (by change j.val = 0; omega)] at hj)
  have hl := congrArg List.length (descentSetToComp_rowSuperstandard μ)
  rw [he, show μ.card = 2 from YoungDiagram.card_ofPartition _, length_rowLengthsComp,
    YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts] at hl
  simp [descentSetToComp] at hl

/-- Negative witness for `sytDescentSet`: `0` is not a descent of `rowSuperstandard` on `(2)`. -/
theorem sytDescentSet_witness_neg :
    (⟨0, by simp⟩ : Fin ((YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).card - 1)) ∉
      sytDescentSet (StandardYoungTableau.rowSuperstandard
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))) := by
  rw [mem_sytDescentSet_iff]; dsimp only; intro hlt
  have := YoungDiagram.lt_colLen_zero_of_mem ((StandardYoungTableau.rowSuperstandard
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2))).toTableau.rowIndex_colIndex_mem
      ⟨0 + 1, by simp⟩)
  have := YoungDiagram.colLen_ofPartition_indiscrete_le_one 2; omega

/-- Positive witness for `IsSchurPositive`: every Schur polynomial `s_λ` is Schur positive. -/
theorem isSchurPositive_schurPoly (n d : ℕ) (l : n.Partition) :
    IsSchurPositive n d (TauCeti.schurPoly (Fin d) ℤ l) := by
  classical exact ⟨fun μ ↦ if μ = l then 1 else 0, by simp [apply_ite (fun k : ℕ ↦ (k : ℤ))]⟩

/-- Negative witness for `IsSchurPositive`: for `n ≤ d`, `-s_λ` is not Schur positive. -/
theorem not_isSchurPositive_neg_schurPoly {n d : ℕ} (hnd : n ≤ d) (l : n.Partition) :
    ¬ IsSchurPositive n d (-TauCeti.schurPoly (Fin d) ℤ l) := by
  classical
  exact not_isSchurPositive_of_neg_coeff hnd (a := fun μ ↦ if μ = l then -1 else 0) (by simp)
    (l₀ := l) (by simp)

/-- Non-degeneracy witness for `fundamentalQSym` on `Fin 2` over any nontrivial `CommSemiring`. -/
theorem fundamentalQSym_ne_zero_witness (R : Type*) [CommSemiring R] [Nontrivial R] :
    fundamentalQSym R 2 2 ∅ ≠ 0 := fun h0 ↦ by
  have hc : (fundamentalQSym R 2 2 ∅).coeff (Finsupp.single (0 : Fin 2) 2) = 0 := by simp [h0]
  rw [coeff_fundamentalQSym, show ((descentCompatibleSeqs 2 2 ∅).filter
      fun f ↦ seqWeight f = Finsupp.single 0 2).card = 1 from card_eq_one.mpr ⟨fun _ ↦ 0,
    eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_descentCompatibleSeqs_iff.mpr
      ⟨fun _ _ _ ↦ le_rfl, fun _ h ↦ absurd h (notMem_empty _)⟩, by ext i; fin_cases i <;> simp⟩,
      fun g hg ↦ funext fun k ↦ by
        have h2 : (univ.filter fun i : Fin 2 ↦ g i = 0).card = 2 := by
          simpa using congrArg (fun w : Fin 2 →₀ ℕ ↦ w 0) (mem_filter.mp hg).2
        have hall : (univ.filter fun i : Fin 2 ↦ g i = 0) = univ :=
          eq_of_subset_of_card_le (subset_univ _) (by simp [h2])
        have hk : k ∈ univ.filter fun i : Fin 2 ↦ g i = 0 := by rw [hall]; exact mem_univ k
        exact (mem_filter.mp hk).2⟩⟩, Nat.cast_one] at hc
  exact one_ne_zero hc

end Witnesses

end DualEquivalence
