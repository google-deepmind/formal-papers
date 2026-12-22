module

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Tail Decomposition, Left-Inversion Encoding, and Vincular `0\underline{11}` Statistics

Extends `Combinatorics.InversionSequence n` (`(i : Fin n) → Fin ((i : ℕ) + 1)`) with inductive
tail decomposition (`snocEquiv`), the left-inversion bijection (`permEquiv`) from
`Equiv.Perm (Fin n)`, adjacent-equality (`\underline{00}`) and positive-adjacent-equality counts,
vincular `0\underline{11}` containment and avoidance, and exact linear recurrences and small-value
evaluations for their enumerative distributions.

## Main declarations

- `val_lt`, `snoc`, `init`, `last`, `snocEquiv`: coordinate bound and tail decomposition.
- `ofPerm`, `rank_ofPerm_eq_card_inversions`, `ofPerm_bijective`, `permEquiv`: left-inversion
  bijection `Equiv.Perm (Fin n) ≃ InversionSequence n`.
- `adjEqualIndices`, `adjEqualCount`, `posAdjEqualIndices`, `posAdjEqualCount`,
  `ContainsVincular011`, `AvoidsVincular011`, `containsVincular011_iff_posAdjEqualCount_pos`,
  `avoidsVincular011_iff_posAdjEqualCount_eq_zero`: vincular statistics and `0\underline{11}`
  avoidance characterization.
- `countAdjEqual`, `countPosAdjEqual`, `countAvoidsVincular011`, `countPosAdjEqual_le_succ`,
  `countAdjEqual_add_two_succ`, `countPosAdjEqual_add_two_zero`, `countAvoidsVincular011_add_two`,
  `countPosAdjEqual_add_two_succ`, `intCast_countPosAdjEqual_add_two`: counting arrays,
  monotonicity, exact recurrences (including the unified `ℤ`-recurrence), and small evaluations.

## References

* Shuzhen Lv, Philip B. Zhang, *Joint equidistributions of mesh patterns 123 and 321 with
  symmetric and minus-antipodal shadings*, arXiv:2501.00357 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics.InversionSequence

variable {n : ℕ}

/-- Every coordinate value `(e i : ℕ)` of `e : InversionSequence n` is strictly less than `n`. -/
theorem val_lt (e : InversionSequence n) (i : Fin n) : (e i : ℕ) < n :=
  (val_le_coe e i).trans_lt i.isLt

/-- Append `x : Fin (n + 1)` to `e : InversionSequence n`. -/
@[expose] def snoc (e : InversionSequence n) (x : Fin (n + 1)) : InversionSequence (n + 1) :=
  Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin ((i : ℕ) + 1)) e x

theorem snoc_def (e : InversionSequence n) (x : Fin (n + 1)) :
    snoc e x = Fin.snoc (α := fun i : Fin (n + 1) ↦ Fin ((i : ℕ) + 1)) e x := rfl

@[simp, grind =] theorem snoc_castSucc (e : InversionSequence n) (x : Fin (n + 1)) (i : Fin n) :
    snoc e x i.castSucc = e i :=
  Fin.snoc_castSucc (α := fun k : Fin (n + 1) ↦ Fin ((k : ℕ) + 1)) x e i

@[simp, grind =] theorem snoc_last (e : InversionSequence n) (x : Fin (n + 1)) :
    snoc e x (Fin.last n) = x :=
  Fin.snoc_last (α := fun k : Fin (n + 1) ↦ Fin ((k : ℕ) + 1)) x e

/-- Drop the final entry of `e : InversionSequence (n + 1)` to obtain its length-`n` prefix. -/
@[expose] def init (e : InversionSequence (n + 1)) : InversionSequence n := fun i ↦ e i.castSucc

theorem init_def (e : InversionSequence (n + 1)) : init e = fun i : Fin n ↦ e i.castSucc := rfl

@[simp, grind =] theorem init_apply (e : InversionSequence (n + 1)) (i : Fin n) :
    init e i = e i.castSucc := rfl

/-- The final entry `e (Fin.last n) : Fin (n + 1)` of `e : InversionSequence (n + 1)`. -/
@[expose] def last (e : InversionSequence (n + 1)) : Fin (n + 1) := e (Fin.last n)

theorem last_def (e : InversionSequence (n + 1)) : last e = e (Fin.last n) := rfl

@[simp, grind =] theorem init_snoc (e : InversionSequence n) (x : Fin (n + 1)) :
    init (snoc e x) = e := funext fun i ↦ snoc_castSucc e x i

@[simp, grind =] theorem last_snoc (e : InversionSequence n) (x : Fin (n + 1)) :
    last (snoc e x) = x := snoc_last e x

@[simp, grind =] theorem snoc_init (e : InversionSequence (n + 1)) :
    snoc (init e) (last e) = e :=
  funext fun i ↦ Fin.lastCases (snoc_last (init e) (last e)) (snoc_castSucc (init e) (last e)) i

/-- Equivalence decomposing `InversionSequence (n + 1)` as `InversionSequence n × Fin (n + 1)`. -/
@[expose] def snocEquiv (n : ℕ) :
    InversionSequence (n + 1) ≃ InversionSequence n × Fin (n + 1) where
  toFun e := (init e, last e)
  invFun p := snoc p.1 p.2
  left_inv := snoc_init
  right_inv p := Prod.ext (init_snoc p.1 p.2) (last_snoc p.1 p.2)

theorem snocEquiv_def (n : ℕ) : snocEquiv n =
    { toFun := fun e ↦ (init e, last e), invFun := fun p ↦ snoc p.1 p.2, left_inv := snoc_init,
      right_inv := fun p ↦ Prod.ext (init_snoc p.1 p.2) (last_snoc p.1 p.2) } := rfl

@[simp, grind =] theorem snocEquiv_apply (e : InversionSequence (n + 1)) :
    snocEquiv n e = (init e, last e) := rfl

@[simp, grind =] theorem snocEquiv_symm_apply (p : InversionSequence n × Fin (n + 1)) :
    (snocEquiv n).symm p = snoc p.1 p.2 := rfl

/-- The left-inversion sequence of `σ : Equiv.Perm (Fin n)` counting `k < i` with `σ i < σ k`. -/
@[expose] def ofPerm (σ : Equiv.Perm (Fin n)) : InversionSequence n :=
  fun i ↦ ⟨(Finset.univ.filter fun k : Fin n ↦ k < i ∧ σ i < σ k).card, by
    have hsub : (Finset.univ.filter fun k : Fin n ↦ k < i ∧ σ i < σ k) ⊆ Finset.Iio i :=
      fun k hk ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hk).2.1
    exact Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans_eq (by simp))⟩

theorem ofPerm_def (σ : Equiv.Perm (Fin n)) : ofPerm σ = fun i ↦
    ⟨(Finset.univ.filter fun k : Fin n ↦ k < i ∧ σ i < σ k).card, (ofPerm σ i).isLt⟩ := rfl

@[simp, grind =] theorem val_ofPerm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofPerm σ i : ℕ) = (Finset.univ.filter fun k : Fin n ↦ k < i ∧ σ i < σ k).card := rfl

/-- The rank (coordinate sum) of `ofPerm σ` equals the total number of inversions of `σ`. -/
theorem rank_ofPerm_eq_card_inversions (σ : Equiv.Perm (Fin n)) :
    rank (ofPerm σ) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [rank_def, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [val_ofPerm, Finset.card_filter]

private lemma card_Ioi_perm_eq_ofPerm_add (π : Equiv.Perm (Fin n)) (i : Fin n) :
    n - 1 - (π i : ℕ) =
      (ofPerm π i : ℕ) + (Finset.univ.filter fun j : Fin n ↦ i < j ∧ π i < π j).card := by
  have himg : (Finset.univ.filter fun k : Fin n ↦ π i < π k).map π.toEmbedding =
      Finset.Ioi (π i) := by
    ext y; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_Ioi]
    exact ⟨fun ⟨k, hk, hky⟩ ↦ hky ▸ hk, fun hy ↦ ⟨π.symm y, by simpa using hy, by simp⟩⟩
  rw [← Fin.card_Ioi, ← himg, Finset.card_map]
  have hpart : (Finset.univ.filter fun k : Fin n ↦ π i < π k) =
      (Finset.univ.filter fun k : Fin n ↦ k < i ∧ π i < π k) ∪
        (Finset.univ.filter fun j : Fin n ↦ i < j ∧ π i < π j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hk ↦ (lt_trichotomy k i).elim (fun hlt ↦ Or.inl ⟨hlt, hk⟩)
      (fun h ↦ h.elim (fun hEq ↦ absurd (hEq ▸ hk) (lt_irrefl _)) fun hgt ↦ Or.inr ⟨hgt, hk⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < i ∧ π i < π k)
      (Finset.univ.filter fun j : Fin n ↦ i < j ∧ π i < π j) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj, val_ofPerm]

private lemma ofPerm_lt_contradiction {σ τ : Equiv.Perm (Fin n)} {i : Fin n}
    (heq_i : (ofPerm σ i : ℕ) = (ofPerm τ i : ℕ)) (hgt_eq : ∀ j : Fin n, i < j → σ j = τ j)
    (hlt : σ i < τ i) : False := by
  set Aσ := Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ i < σ j
  set Aτ := Finset.univ.filter fun j : Fin n ↦ i < j ∧ τ i < τ j
  have hsub : Aτ ⊆ Aσ := fun j hj ↦ by
    simp only [Aτ, Aσ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hlt.trans (hgt_eq j hj.1 ▸ hj.2)⟩
  set D := Aσ \ Aτ
  have hA_card : Aσ.card = D.card + Aτ.card := (Finset.card_sdiff_add_card_eq_card hsub).symm
  have hD_ssub : D.map σ.toEmbedding ⊂ Finset.Ioc (σ i) (τ i) := by
    rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun y hy ↦ ?_, fun hEq ↦ ?_⟩
    · rcases Finset.mem_map.mp hy with ⟨j, hjD, rfl⟩
      simp only [D, Aσ, Aτ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hjD
      exact Finset.mem_Ioc.mpr
        ⟨hjD.1.2, le_of_not_gt fun hgt ↦ hjD.2 ⟨hjD.1.1, hgt_eq j hjD.1.1 ▸ hgt⟩⟩
    · rcases Finset.mem_map.mp (hEq ▸ Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩) with ⟨j, hjD, hj_eq⟩
      have hjgt : i < j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjD).1).2.1
      exact (ne_of_gt hjgt) (τ.injective ((hgt_eq j hjgt).symm.trans hj_eq))
  have hD_lt : D.card < (τ i : ℕ) - (σ i : ℕ) := by
    simpa [Fin.card_Ioc] using Finset.card_lt_card hD_ssub
  have hσ_eq : n - 1 - (σ i : ℕ) = (ofPerm σ i : ℕ) + Aσ.card := card_Ioi_perm_eq_ofPerm_add σ i
  have hτ_eq : n - 1 - (τ i : ℕ) = (ofPerm τ i : ℕ) + Aτ.card := card_Ioi_perm_eq_ofPerm_add τ i
  have hτ_lt : (τ i : ℕ) < n := (τ i).isLt; have hστ : (σ i : ℕ) < (τ i : ℕ) := hlt; omega

/-- The left-inversion map `ofPerm : Equiv.Perm (Fin n) → InversionSequence n` is injective. -/
theorem ofPerm_injective : Function.Injective (ofPerm (n := n)) := by
  intro σ τ h; by_contra hne
  obtain ⟨j₀, hj₀⟩ := DFunLike.ne_iff.mp hne
  set S := Finset.univ.filter fun j : Fin n ↦ σ j ≠ τ j
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let i : Fin n := S.max' hS
  have hi_ne : σ i ≠ τ i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hgt_eq : ∀ j : Fin n, i < j → σ j = τ j := fun j hij ↦ by
    by_contra hj
    exact not_le_of_gt hij (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  have heq_i : (ofPerm σ i : ℕ) = (ofPerm τ i : ℕ) := congrArg (fun e ↦ (e i : ℕ)) h
  exact (lt_or_gt_of_ne hi_ne).elim (ofPerm_lt_contradiction heq_i hgt_eq)
    (ofPerm_lt_contradiction heq_i.symm fun j hij ↦ (hgt_eq j hij).symm)

/-- The left-inversion map `ofPerm : Equiv.Perm (Fin n) → InversionSequence n` is bijective. -/
theorem ofPerm_bijective : Function.Bijective (ofPerm (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨ofPerm_injective, by rw [Fintype.card_perm, Fintype.card_fin, card]⟩

/-- Canonical bijection `Equiv.Perm (Fin n) ≃ InversionSequence n` induced by `ofPerm`. -/
noncomputable def permEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ InversionSequence n :=
  Equiv.ofBijective ofPerm ofPerm_bijective

theorem permEquiv_def (n : ℕ) : permEquiv n = Equiv.ofBijective ofPerm ofPerm_bijective := by rfl

@[simp, grind =] theorem permEquiv_apply (σ : Equiv.Perm (Fin n)) :
    permEquiv n σ = ofPerm σ := by rfl

@[simp, grind =] theorem ofPerm_permEquiv_symm (e : InversionSequence n) :
    ofPerm ((permEquiv n).symm e) = e := (permEquiv n).apply_symm_apply e

@[simp, grind =] theorem permEquiv_symm_ofPerm (σ : Equiv.Perm (Fin n)) :
    (permEquiv n).symm (ofPerm σ) = σ := (permEquiv n).symm_apply_apply σ

/-- Indices `j : Fin n` of adjacent equal pairs `(e j : ℕ) = (e ⟨j + 1, h⟩ : ℕ)`. -/
@[expose] def adjEqualIndices (e : InversionSequence n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ ∃ h : (j : ℕ) + 1 < n, (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ)

theorem adjEqualIndices_def (e : InversionSequence n) : adjEqualIndices e =
    Finset.univ.filter fun j : Fin n ↦
      ∃ h : (j : ℕ) + 1 < n, (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ) := rfl

theorem mem_adjEqualIndices {e : InversionSequence n} {j : Fin n} :
    j ∈ adjEqualIndices e ↔ ∃ h : (j : ℕ) + 1 < n, (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ) := by
  simp [adjEqualIndices]

/-- Number of adjacent equal pairs `(e j : ℕ) = (e ⟨j + 1, h⟩ : ℕ)` in `e`. -/
@[expose] def adjEqualCount (e : InversionSequence n) : ℕ := (adjEqualIndices e).card

theorem adjEqualCount_def (e : InversionSequence n) :
    adjEqualCount e = (adjEqualIndices e).card := rfl

/-- Indices `j : Fin n` of positive adjacent equalities `0 < (e j : ℕ) = (e ⟨j + 1, h⟩ : ℕ)`. -/
@[expose] def posAdjEqualIndices (e : InversionSequence n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    ∃ h : (j : ℕ) + 1 < n, 0 < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ)

theorem posAdjEqualIndices_def (e : InversionSequence n) : posAdjEqualIndices e =
    Finset.univ.filter fun j : Fin n ↦
      ∃ h : (j : ℕ) + 1 < n, 0 < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ) := rfl

theorem mem_posAdjEqualIndices {e : InversionSequence n} {j : Fin n} :
    j ∈ posAdjEqualIndices e ↔
      ∃ h : (j : ℕ) + 1 < n, 0 < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, h⟩ : ℕ) := by
  simp [posAdjEqualIndices]

/-- Number of positive adjacent equal pairs `0 < (e j : ℕ) = (e ⟨j + 1, h⟩ : ℕ)` in `e`. -/
@[expose] def posAdjEqualCount (e : InversionSequence n) : ℕ := (posAdjEqualIndices e).card

theorem posAdjEqualCount_def (e : InversionSequence n) :
    posAdjEqualCount e = (posAdjEqualIndices e).card := rfl

/-- Every positive adjacent equality is an adjacent equality. -/
theorem posAdjEqualIndices_subset_adjEqualIndices (e : InversionSequence n) :
    posAdjEqualIndices e ⊆ adjEqualIndices e := fun _ hj ↦
  let ⟨h, _, heq⟩ := mem_posAdjEqualIndices.mp hj; mem_adjEqualIndices.mpr ⟨h, heq⟩

/-- `posAdjEqualCount` is bounded above by `adjEqualCount`. -/
theorem posAdjEqualCount_le_adjEqualCount (e : InversionSequence n) :
    posAdjEqualCount e ≤ adjEqualCount e :=
  Finset.card_le_card (posAdjEqualIndices_subset_adjEqualIndices e)

/-- Any inversion sequence of length `n` has at most `n - 1` adjacent equal pairs. -/
theorem adjEqualCount_le (e : InversionSequence n) : adjEqualCount e ≤ n - 1 := by
  have hsub : (adjEqualIndices e).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range (n - 1) := by
    intro k hk; rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    rcases mem_adjEqualIndices.mp hj with ⟨h, _⟩; exact Finset.mem_range.mpr (by dsimp; omega)
  simpa [adjEqualCount] using Finset.card_le_card hsub

/-- Any inversion sequence of length `n` has at most `n - 2` positive adjacent equal pairs. -/
theorem posAdjEqualCount_le (e : InversionSequence n) : posAdjEqualCount e ≤ n - 2 := by
  have hsub : (posAdjEqualIndices e).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico 1 (n - 1) := by
    intro k hk; rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    rcases mem_posAdjEqualIndices.mp hj with ⟨h, hpos, _⟩; have hj_le := val_le_coe e j
    exact Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Ico, ← posAdjEqualCount_def] at hcard; omega

@[simp, grind =] theorem adjEqualCount_zero (e : InversionSequence 0) : adjEqualCount e = 0 :=
  Nat.eq_zero_of_le_zero (adjEqualCount_le e)

@[simp, grind =] theorem adjEqualCount_one (e : InversionSequence 1) : adjEqualCount e = 0 :=
  Nat.eq_zero_of_le_zero (adjEqualCount_le e)

@[simp, grind =] theorem posAdjEqualCount_zero (e : InversionSequence 0) :
    posAdjEqualCount e = 0 := Nat.eq_zero_of_le_zero (posAdjEqualCount_le e)

@[simp, grind =] theorem posAdjEqualCount_one (e : InversionSequence 1) :
    posAdjEqualCount e = 0 := Nat.eq_zero_of_le_zero (posAdjEqualCount_le e)

@[simp, grind =] theorem posAdjEqualCount_two (e : InversionSequence 2) :
    posAdjEqualCount e = 0 := Nat.eq_zero_of_le_zero (posAdjEqualCount_le e)

/-- Containment of the vincular pattern `0\underline{11}`: indices `i < j` with `j + 1 < n`,
`(e i : ℕ) < (e j : ℕ)`, and `(e j : ℕ) = (e ⟨j + 1, hj⟩ : ℕ)`. -/
@[expose] def ContainsVincular011 (e : InversionSequence n) : Prop :=
  ∃ i j : Fin n, ∃ hj : (j : ℕ) + 1 < n,
    i < j ∧ (e i : ℕ) < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, hj⟩ : ℕ)

theorem containsVincular011_def (e : InversionSequence n) :
    ContainsVincular011 e = (∃ i j : Fin n, ∃ hj : (j : ℕ) + 1 < n,
      i < j ∧ (e i : ℕ) < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, hj⟩ : ℕ)) := rfl

theorem containsVincular011_iff {e : InversionSequence n} :
    ContainsVincular011 e ↔ ∃ i j : Fin n, ∃ hj : (j : ℕ) + 1 < n,
      i < j ∧ (e i : ℕ) < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, hj⟩ : ℕ) := Iff.rfl

/-- Computable decidability of `ContainsVincular011`. -/
instance instDecidableContainsVincular011 (e : InversionSequence n) :
    Decidable (ContainsVincular011 e) :=
  inferInstanceAs (Decidable (∃ i j : Fin n, ∃ hj : (j : ℕ) + 1 < n,
    i < j ∧ (e i : ℕ) < (e j : ℕ) ∧ (e j : ℕ) = (e ⟨(j : ℕ) + 1, hj⟩ : ℕ)))

/-- Avoidance of the vincular pattern `0\underline{11}`. -/
@[expose] def AvoidsVincular011 (e : InversionSequence n) : Prop := ¬ ContainsVincular011 e

theorem avoidsVincular011_def (e : InversionSequence n) :
    AvoidsVincular011 e = ¬ ContainsVincular011 e := rfl

theorem avoidsVincular011_iff_not_contains {e : InversionSequence n} :
    AvoidsVincular011 e ↔ ¬ ContainsVincular011 e := Iff.rfl

/-- Computable decidability of `AvoidsVincular011`. -/
instance instDecidableAvoidsVincular011 (e : InversionSequence n) :
    Decidable (AvoidsVincular011 e) := inferInstanceAs (Decidable (¬ ContainsVincular011 e))

/-- `e` contains `0\underline{11}` iff `posAdjEqualCount e > 0`. -/
theorem containsVincular011_iff_posAdjEqualCount_pos (e : InversionSequence n) :
    ContainsVincular011 e ↔ 0 < posAdjEqualCount e := by
  rw [posAdjEqualCount_def, Finset.card_pos, ← Finset.ne_empty_iff_nonempty, ne_eq,
    Finset.eq_empty_iff_forall_notMem]; push Not
  refine ⟨fun ⟨i, j, hj, _, hlt, heq⟩ ↦ ⟨j, mem_posAdjEqualIndices.mpr ⟨hj, by omega, heq⟩⟩, ?_⟩
  rintro ⟨j, hj⟩; rcases mem_posAdjEqualIndices.mp hj with ⟨h, hpos, heq⟩
  have hj_le := val_le_coe e j; have hn : 0 < n := by omega
  exact ⟨⟨0, hn⟩, j, h, Fin.mk_lt_of_lt_val (by omega), (val_zero e hn).symm ▸ hpos, heq⟩

/-- `e` avoids `0\underline{11}` iff `posAdjEqualCount e = 0`. -/
theorem avoidsVincular011_iff_posAdjEqualCount_eq_zero (e : InversionSequence n) :
    AvoidsVincular011 e ↔ posAdjEqualCount e = 0 := by
  rw [avoidsVincular011_iff_not_contains, containsVincular011_iff_posAdjEqualCount_pos,
    Nat.not_lt, Nat.le_zero]

/-- `Fin.last n` never belongs to `adjEqualIndices e`. -/
@[simp] theorem last_notMem_adjEqualIndices (e : InversionSequence (n + 1)) :
    Fin.last n ∉ adjEqualIndices e := by simp [mem_adjEqualIndices]

/-- `Fin.last n` never belongs to `posAdjEqualIndices e`. -/
@[simp] theorem last_notMem_posAdjEqualIndices (e : InversionSequence (n + 1)) :
    Fin.last n ∉ posAdjEqualIndices e := by simp [mem_posAdjEqualIndices]

private lemma mem_adjEqualIndices_snoc {e : InversionSequence (n + 1)} {x : Fin (n + 2)}
    {j : Fin (n + 2)} :
    j ∈ adjEqualIndices (snoc e x) ↔ j ∈ (adjEqualIndices e).map Fin.castSuccEmb ∨
      (j = (Fin.last n).castSucc ∧ (x : ℕ) = (e (Fin.last n) : ℕ)) := by
  refine Fin.lastCases ?_ (fun k ↦ Fin.lastCases ?_ (fun m ↦ ?_) k) j
  · simp only [mem_adjEqualIndices, Fin.val_last, lt_self_iff_false, IsEmpty.exists_iff,
      Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Nat.add_eq_left,
      one_ne_zero, false_and, or_false, false_iff, not_exists]
    rintro a ⟨_, hval⟩; exact ne_of_lt a.isLt hval
  · have hn1 : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
    simp only [mem_adjEqualIndices, Fin.val_castSucc, Fin.val_last, hn1, snoc_castSucc,
      exists_true_left, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
      lt_self_iff_false, IsEmpty.exists_iff, true_and, false_or]
    change (e (Fin.last n) : ℕ) = (snoc e x (Fin.last (n + 1)) : ℕ) ↔ _; rw [snoc_last, eq_comm]
  · have hm1 : (m : ℕ) + 1 < n + 1 := Nat.add_lt_add_right m.isLt 1
    have hm2 : (m : ℕ) + 1 < n + 2 := Nat.lt_succ_of_lt hm1
    have hne : m.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last m)
    simp only [mem_adjEqualIndices, Fin.val_castSucc, hm2, snoc_castSucc, exists_true_left,
      Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, hm1, hne,
      false_and, or_false]
    change (e m.castSucc : ℕ) = (snoc e x (⟨(m : ℕ) + 1, hm1⟩ : Fin (n + 1)).castSucc : ℕ) ↔ _
    rw [snoc_castSucc]

/-- Exact transition formula for `adjEqualIndices` under `snoc`. -/
theorem adjEqualIndices_snoc (e : InversionSequence (n + 1)) (x : Fin (n + 2)) :
    adjEqualIndices (snoc e x) = if (x : ℕ) = (e (Fin.last n) : ℕ) then
      insert (Fin.last n).castSucc ((adjEqualIndices e).map Fin.castSuccEmb)
    else (adjEqualIndices e).map Fin.castSuccEmb := by
  split_ifs with hx <;> ext j <;> rw [mem_adjEqualIndices_snoc]
  · simp [hx, or_comm]
  · simp [hx]

/-- Exact transition formula for `adjEqualCount` under `snoc`. -/
theorem adjEqualCount_snoc (e : InversionSequence (n + 1)) (x : Fin (n + 2)) :
    adjEqualCount (snoc e x) =
      if (x : ℕ) = (e (Fin.last n) : ℕ) then adjEqualCount e + 1 else adjEqualCount e := by
  rw [adjEqualCount_def, adjEqualIndices_snoc]; split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ← adjEqualCount_def]
  · rw [Finset.card_map, ← adjEqualCount_def]

private lemma mem_posAdjEqualIndices_snoc {e : InversionSequence (n + 1)} {x : Fin (n + 2)}
    {j : Fin (n + 2)} :
    j ∈ posAdjEqualIndices (snoc e x) ↔ j ∈ (posAdjEqualIndices e).map Fin.castSuccEmb ∨
      (j = (Fin.last n).castSucc ∧
        0 < (e (Fin.last n) : ℕ) ∧ (x : ℕ) = (e (Fin.last n) : ℕ)) := by
  have hiff : ∀ {m : ℕ} (w : InversionSequence m) (i : Fin m),
      i ∈ posAdjEqualIndices w ↔ 0 < (w i : ℕ) ∧ i ∈ adjEqualIndices w := fun w i ↦ by
    simp only [mem_posAdjEqualIndices, mem_adjEqualIndices]
    exact ⟨fun ⟨h, hp, he⟩ ↦ ⟨hp, h, he⟩, fun ⟨hp, h, he⟩ ↦ ⟨h, hp, he⟩⟩
  rw [hiff, mem_adjEqualIndices_snoc]; refine ⟨?_, ?_⟩
  · rintro ⟨hpos, hm | ⟨rfl, hx⟩⟩
    · rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
      rw [Fin.castSuccEmb_apply, snoc_castSucc] at hpos
      exact Or.inl (Finset.mem_map.mpr ⟨k, (hiff e k).mpr ⟨hpos, hk⟩, rfl⟩)
    · rw [snoc_castSucc] at hpos; exact Or.inr ⟨rfl, hpos, hx⟩
  · rintro (hm | ⟨rfl, hp, hx⟩)
    · rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩; rcases (hiff e k).mp hk with ⟨hp, ha⟩
      exact ⟨by simpa using hp, Or.inl (Finset.mem_map.mpr ⟨k, ha, rfl⟩)⟩
    · exact ⟨by simpa using hp, Or.inr ⟨rfl, hx⟩⟩

/-- Exact transition formula for `posAdjEqualIndices` under `snoc`. -/
theorem posAdjEqualIndices_snoc (e : InversionSequence (n + 1)) (x : Fin (n + 2)) :
    posAdjEqualIndices (snoc e x) =
      if 0 < (e (Fin.last n) : ℕ) ∧ (x : ℕ) = (e (Fin.last n) : ℕ) then
        insert (Fin.last n).castSucc ((posAdjEqualIndices e).map Fin.castSuccEmb)
      else (posAdjEqualIndices e).map Fin.castSuccEmb := by
  split_ifs with h <;> ext j <;> rw [mem_posAdjEqualIndices_snoc]
  · rw [Finset.mem_insert]; simp [h.1, h.2, or_comm]
  · exact or_iff_left fun ⟨_, hp, hx⟩ ↦ h ⟨hp, hx⟩

/-- Exact transition formula for `posAdjEqualCount` under `snoc`. -/
theorem posAdjEqualCount_snoc (e : InversionSequence (n + 1)) (x : Fin (n + 2)) :
    posAdjEqualCount (snoc e x) =
      if 0 < (e (Fin.last n) : ℕ) ∧ (x : ℕ) = (e (Fin.last n) : ℕ) then posAdjEqualCount e + 1
      else posAdjEqualCount e := by
  rw [posAdjEqualCount_def, posAdjEqualIndices_snoc]; split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ← posAdjEqualCount_def]
  · rw [Finset.card_map, ← posAdjEqualCount_def]

@[simp, grind =] theorem posAdjEqualCount_snoc_zero (d : InversionSequence n) :
    posAdjEqualCount (snoc d 0) = posAdjEqualCount d := by
  cases n with
  | zero => simp
  | succ m =>
    rw [posAdjEqualCount_snoc]; split_ifs with h
    · exact absurd h.2 (by simp [ne_of_lt h.1])
    · rfl

/-- Number of inversion sequences of length `n` with `k` adjacent equal pairs. -/
@[expose] def countAdjEqual (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun e : InversionSequence n ↦ adjEqualCount e = k).card

theorem countAdjEqual_def (n k : ℕ) : countAdjEqual n k =
    (Finset.univ.filter fun e : InversionSequence n ↦ adjEqualCount e = k).card := rfl

/-- Number of inversion sequences of length `n` with `k` positive adjacent equal pairs. -/
@[expose] def countPosAdjEqual (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun e : InversionSequence n ↦ posAdjEqualCount e = k).card

theorem countPosAdjEqual_def (n k : ℕ) : countPosAdjEqual n k =
    (Finset.univ.filter fun e : InversionSequence n ↦ posAdjEqualCount e = k).card := rfl

/-- Number of `0\underline{11}`-avoiding inversion sequences of length `n`. -/
@[expose] def countAvoidsVincular011 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun e : InversionSequence n ↦ AvoidsVincular011 e).card

theorem countAvoidsVincular011_def (n : ℕ) : countAvoidsVincular011 n =
    (Finset.univ.filter fun e : InversionSequence n ↦ AvoidsVincular011 e).card := rfl

/-- `countAvoidsVincular011 n` equals `countPosAdjEqual n 0`. -/
theorem countAvoidsVincular011_eq_countPosAdjEqual_zero (n : ℕ) :
    countAvoidsVincular011 n = countPosAdjEqual n 0 := by
  rw [countAvoidsVincular011_def, countPosAdjEqual_def]
  congr 1; ext e; simp [avoidsVincular011_iff_posAdjEqualCount_eq_zero]

/-- `countAdjEqual n k` vanishes whenever `k > n - 1`. -/
theorem countAdjEqual_eq_zero_of_gt {n k : ℕ} (hk : n - 1 < k) : countAdjEqual n k = 0 := by
  rw [countAdjEqual_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _; have hle := adjEqualCount_le e; omega

/-- `countPosAdjEqual n k` vanishes whenever `k > n - 2`. -/
theorem countPosAdjEqual_eq_zero_of_gt {n k : ℕ} (hk : n - 2 < k) : countPosAdjEqual n k = 0 := by
  rw [countPosAdjEqual_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _; have hle := posAdjEqualCount_le e; omega

private lemma sum_card_level_eq_factorial {n : ℕ} (stat : InversionSequence n → ℕ)
    (hle : ∀ e : InversionSequence n, stat e ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (Finset.univ.filter fun e : InversionSequence n ↦ stat e = k).card = n.factorial := by
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.range (n + 1)).biUnion
        (fun k ↦ Finset.univ.filter fun e : InversionSequence n ↦ stat e = k) = Finset.univ := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact ⟨stat e, Nat.lt_succ_of_le (hle e), rfl⟩
    rw [huniv, Finset.card_univ, card]
  · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)

/-- The row sum of `countAdjEqual n k` over `0 ≤ k ≤ n` equals `n!`. -/
theorem sum_countAdjEqual (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), countAdjEqual n k = n.factorial :=
  sum_card_level_eq_factorial adjEqualCount fun e ↦ (adjEqualCount_le e).trans (Nat.sub_le n 1)

/-- The row sum of `countPosAdjEqual n k` over `0 ≤ k ≤ n` equals `n!`. -/
theorem sum_countPosAdjEqual (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), countPosAdjEqual n k = n.factorial :=
  sum_card_level_eq_factorial posAdjEqualCount fun e ↦
    (posAdjEqualCount_le e).trans (Nat.sub_le n 2)

private def snocZeroEmb (n : ℕ) : InversionSequence n ↪ InversionSequence (n + 1) where
  toFun d := snoc d 0
  inj' _ _ h := by simpa only [init_snoc] using congrArg init h

private lemma snocZeroEmb_apply (d : InversionSequence n) : snocZeroEmb n d = snoc d 0 := rfl

/-- Zero-tail bijection: sequences of length `n + 1` ending in `0` with `k` positive adjacent
equalities are in bijection with length-`n` sequences having `k` positive adjacent equalities. -/
theorem card_last_eq_zero_and_posAdjEqualCount_eq (n k : ℕ) :
    (Finset.univ.filter fun e : InversionSequence (n + 1) ↦
      (e (Fin.last n) : ℕ) = 0 ∧ posAdjEqualCount e = k).card = countPosAdjEqual n k := by
  have himg : (Finset.univ.filter fun d : InversionSequence n ↦ posAdjEqualCount d = k).map
        (snocZeroEmb n) =
      Finset.univ.filter fun e : InversionSequence (n + 1) ↦
        (e (Fin.last n) : ℕ) = 0 ∧ posAdjEqualCount e = k := by
    ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      snocZeroEmb_apply]
    refine ⟨fun ⟨d, hdk, hde⟩ ↦ hde ▸ ⟨by simp, (posAdjEqualCount_snoc_zero d).trans hdk⟩, ?_⟩
    rintro ⟨hlast, hek⟩
    have hsnoc : snoc (init e) 0 = e := by
      have hl : last e = 0 := Fin.ext (by simpa [last_def] using hlast)
      simpa [hl] using snoc_init e
    exact ⟨init e, (posAdjEqualCount_snoc_zero (init e)).symm.trans (hsnoc.symm ▸ hek), hsnoc⟩
  rw [← himg, Finset.card_map, countPosAdjEqual_def]

/-- Length monotonicity: `countPosAdjEqual n k ≤ countPosAdjEqual (n + 1) k`. -/
theorem countPosAdjEqual_le_succ (n k : ℕ) :
    countPosAdjEqual n k ≤ countPosAdjEqual (n + 1) k := by
  rw [← card_last_eq_zero_and_posAdjEqualCount_eq n k, countPosAdjEqual_def]
  exact Finset.card_le_card fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.2⟩

private lemma sum_ite_mul_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℕ) :
    (∑ a : α, if p a then c else 0) = c * (Finset.univ.filter p).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

private lemma sum_snoc_split {n : ℕ} (g : InversionSequence (n + 2) → ℕ)
    (c : InversionSequence (n + 1) → ℕ)
    (hc : ∀ (e : InversionSequence (n + 1)) (x : Fin (n + 2)),
      (x : ℕ) ≠ (e (Fin.last n) : ℕ) → g (snoc e x) = c e) :
    ∑ d : InversionSequence (n + 2), g d = ∑ e : InversionSequence (n + 1),
      (g (snoc e (e (Fin.last n)).castSucc) + (n + 1) * c e) := by
  rw [← (snocEquiv (n + 1)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let x₀ : Fin (n + 2) := (e (Fin.last n)).castSucc
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  simp_rw [snocEquiv_symm_apply]; congr 1
  rw [Finset.sum_congr rfl (g := fun _ ↦ c e) fun x hx ↦
    hc e x fun hv ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hv)]; simp

private lemma sum_snoc_fiber_adjEqual (n m : ℕ) :
    countAdjEqual (n + 2) m = ∑ e : InversionSequence (n + 1),
      ((if adjEqualCount e = m then n + 1 else 0) +
        (if adjEqualCount e + 1 = m then 1 else 0)) := by
  rw [countAdjEqual_def, Finset.card_filter,
    sum_snoc_split _ (fun e ↦ if adjEqualCount e = m then 1 else 0)
      fun e x hne ↦ by simp [adjEqualCount_snoc, hne]]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [adjEqualCount_snoc, Fin.val_castSucc, ↓reduceIte]; split_ifs <;> omega

/-- Recurrence for `countAdjEqual (n + 2) 0`. -/
theorem countAdjEqual_add_two_zero (n : ℕ) :
    countAdjEqual (n + 2) 0 = (n + 1) * countAdjEqual (n + 1) 0 := by
  rw [sum_snoc_fiber_adjEqual n 0]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
  exact sum_ite_mul_card _ (n + 1)

/-- Closed form `countAdjEqual (n + 1) 0 = n!`. -/
theorem countAdjEqual_succ_zero (n : ℕ) : countAdjEqual (n + 1) 0 = n.factorial := by
  induction n with
  | zero => simp [countAdjEqual_def]
  | succ m ih => rw [countAdjEqual_add_two_zero m, ih, Nat.factorial_succ]

/-- Two-term recurrence for `countAdjEqual (n + 2) (k + 1)`. -/
theorem countAdjEqual_add_two_succ (n k : ℕ) :
    countAdjEqual (n + 2) (k + 1) =
      (n + 1) * countAdjEqual (n + 1) (k + 1) + countAdjEqual (n + 1) k := by
  rw [sum_snoc_fiber_adjEqual n (k + 1), Finset.sum_add_distrib]; congr 1
  · exact sum_ite_mul_card _ (n + 1)
  · rw [countAdjEqual_def, Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma sum_snoc_fiber_posAdjEqual (n m : ℕ) :
    countPosAdjEqual (n + 2) m = ∑ e : InversionSequence (n + 1),
      ((if posAdjEqualCount e = m then n + 1 else 0) +
        (if (e (Fin.last n) : ℕ) = 0 ∧ posAdjEqualCount e = m then 1 else 0) +
        (if 0 < (e (Fin.last n) : ℕ) ∧ posAdjEqualCount e + 1 = m then 1 else 0)) := by
  rw [countPosAdjEqual_def, Finset.card_filter,
    sum_snoc_split _ (fun e ↦ if posAdjEqualCount e = m then 1 else 0)
      fun e x hne ↦ by simp [posAdjEqualCount_snoc, hne]]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases Nat.eq_zero_or_pos (e (Fin.last n) : ℕ) with hz | hpos
  · simp only [posAdjEqualCount_snoc, Fin.val_castSucc, hz, lt_self_iff_false, ↓reduceIte,
      true_and, false_and, add_zero]; split_ifs <;> omega
  · simp only [posAdjEqualCount_snoc, Fin.val_castSucc, hpos, ne_of_gt hpos, and_true, true_and,
      false_and, ↓reduceIte]; split_ifs <;> omega

/-- Exact recurrence for `countPosAdjEqual (n + 2) 0`. -/
theorem countPosAdjEqual_add_two_zero (n : ℕ) :
    countPosAdjEqual (n + 2) 0 =
      (n + 1) * countPosAdjEqual (n + 1) 0 + countPosAdjEqual n 0 := by
  rw [sum_snoc_fiber_posAdjEqual n 0]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
  rw [Finset.sum_add_distrib]; congr 1
  · exact sum_ite_mul_card _ (n + 1)
  · rw [← card_last_eq_zero_and_posAdjEqualCount_eq n 0, Finset.card_filter]

/-- Exact recurrence for `countAvoidsVincular011 (n + 2)`. -/
theorem countAvoidsVincular011_add_two (n : ℕ) :
    countAvoidsVincular011 (n + 2) =
      (n + 1) * countAvoidsVincular011 (n + 1) + countAvoidsVincular011 n := by
  simp_rw [countAvoidsVincular011_eq_countPosAdjEqual_zero]; exact countPosAdjEqual_add_two_zero n

theorem countPosAdjEqual_add_two_succ_add (n k : ℕ) :
    countPosAdjEqual (n + 2) (k + 1) + countPosAdjEqual n k =
      (n + 1) * countPosAdjEqual (n + 1) (k + 1) + countPosAdjEqual (n + 1) k +
        countPosAdjEqual n (k + 1) := by
  rw [sum_snoc_fiber_posAdjEqual n (k + 1), ← card_last_eq_zero_and_posAdjEqualCount_eq n k,
    ← card_last_eq_zero_and_posAdjEqualCount_eq n (k + 1)]
  have hterm1 :
      ∑ e : InversionSequence (n + 1), (if posAdjEqualCount e = k + 1 then n + 1 else 0) =
        (n + 1) * countPosAdjEqual (n + 1) (k + 1) := sum_ite_mul_card _ (n + 1)
  have hterm3 : ∑ e : InversionSequence (n + 1),
        (if 0 < (e (Fin.last n) : ℕ) ∧ posAdjEqualCount e + 1 = k + 1 then 1 else 0) +
      (Finset.univ.filter fun e : InversionSequence (n + 1) ↦
        (e (Fin.last n) : ℕ) = 0 ∧ posAdjEqualCount e = k).card =
      countPosAdjEqual (n + 1) k := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, countPosAdjEqual_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases Nat.eq_zero_or_pos (e (Fin.last n) : ℕ) with hz | hpos
    · simp [hz]
    · simp [hpos, ne_of_gt hpos]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hterm1, ← Finset.card_filter]; omega

theorem countPosAdjEqual_add_two_succ (n k : ℕ) :
    countPosAdjEqual (n + 2) (k + 1) =
      (n + 1) * countPosAdjEqual (n + 1) (k + 1) + countPosAdjEqual (n + 1) k +
        countPosAdjEqual n (k + 1) - countPosAdjEqual n k := by
  have hsum := countPosAdjEqual_add_two_succ_add n k; omega

theorem intCast_countPosAdjEqual_add_two_succ (n k : ℕ) :
    (countPosAdjEqual (n + 2) (k + 1) : ℤ) =
      (n + 1 : ℤ) * countPosAdjEqual (n + 1) (k + 1) + countPosAdjEqual (n + 1) k +
        countPosAdjEqual n (k + 1) - countPosAdjEqual n k := by
  have hsum := congrArg (Nat.cast (R := ℤ)) (countPosAdjEqual_add_two_succ_add n k)
  push_cast at hsum; omega

/-- Unified `ℤ`-recurrence for `countPosAdjEqual (n + 2) k` valid across all `k : ℕ`. -/
theorem intCast_countPosAdjEqual_add_two (n k : ℕ) :
    (countPosAdjEqual (n + 2) k : ℤ) = (n + 1 : ℤ) * countPosAdjEqual (n + 1) k +
      (if k = 0 then 0 else countPosAdjEqual (n + 1) (k - 1)) + countPosAdjEqual n k -
      (if k = 0 then 0 else countPosAdjEqual n (k - 1)) := by
  rcases k with _ | m
  · simp [countPosAdjEqual_add_two_zero]
  · simpa using intCast_countPosAdjEqual_add_two_succ n m

/-- Evaluation of `countPosAdjEqual 0 k`. -/
@[simp, grind =] theorem countPosAdjEqual_zero (k : ℕ) :
    countPosAdjEqual 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | m; · simp [countPosAdjEqual_def]
  simpa using countPosAdjEqual_eq_zero_of_gt (n := 0) (k := m + 1) (by omega)

@[simp, grind =] theorem countPosAdjEqual_one (k : ℕ) :
    countPosAdjEqual 1 k = if k = 0 then 1 else 0 := by
  rcases k with _ | m; · simp [countPosAdjEqual_def]
  simpa using countPosAdjEqual_eq_zero_of_gt (n := 1) (k := m + 1) (by omega)

@[simp, grind =] theorem countPosAdjEqual_two (k : ℕ) :
    countPosAdjEqual 2 k = if k = 0 then 2 else 0 := by
  rcases k with _ | m; · rw [countPosAdjEqual_add_two_zero 0]; simp
  simpa using countPosAdjEqual_eq_zero_of_gt (n := 2) (k := m + 1) (by omega)

@[simp, grind =] theorem countPosAdjEqual_three (k : ℕ) :
    countPosAdjEqual 3 k = if k = 0 then 5 else if k = 1 then 1 else 0 := by
  rcases k with _ | _ | m
  · rw [countPosAdjEqual_add_two_zero 1]; simp
  · rw [countPosAdjEqual_add_two_succ 1 0]; simp
  · simpa using countPosAdjEqual_eq_zero_of_gt (n := 3) (k := m + 2) (by omega)

@[simp, grind =] theorem countAvoidsVincular011_zero : countAvoidsVincular011 0 = 1 :=
  (countAvoidsVincular011_eq_countPosAdjEqual_zero 0).trans (countPosAdjEqual_zero 0)

@[simp, grind =] theorem countAvoidsVincular011_one : countAvoidsVincular011 1 = 1 :=
  (countAvoidsVincular011_eq_countPosAdjEqual_zero 1).trans (countPosAdjEqual_one 0)

@[simp, grind =] theorem countAvoidsVincular011_two : countAvoidsVincular011 2 = 2 :=
  (countAvoidsVincular011_eq_countPosAdjEqual_zero 2).trans (countPosAdjEqual_two 0)

@[simp, grind =] theorem countAvoidsVincular011_three : countAvoidsVincular011 3 = 5 :=
  (countAvoidsVincular011_eq_countPosAdjEqual_zero 3).trans (countPosAdjEqual_three 0)

@[simp, grind =] theorem countAvoidsVincular011_four : countAvoidsVincular011 4 = 17 := by
  rw [countAvoidsVincular011_add_two 2]; simp

/-- Unique extremal count `countPosAdjEqual (m + 3) (m + 1) = 1` for all `m : ℕ`. -/
theorem countPosAdjEqual_add_three_add_one (m : ℕ) :
    countPosAdjEqual (m + 3) (m + 1) = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hrec : countPosAdjEqual (r + 4) (r + 2) + countPosAdjEqual (r + 2) (r + 1) =
        (r + 3) * countPosAdjEqual (r + 3) (r + 2) + countPosAdjEqual (r + 3) (r + 1) +
          countPosAdjEqual (r + 2) (r + 2) := countPosAdjEqual_add_two_succ_add (r + 2) (r + 1)
    have hz1 : countPosAdjEqual (r + 2) (r + 1) = 0 := countPosAdjEqual_eq_zero_of_gt (by omega)
    have hz2 : countPosAdjEqual (r + 3) (r + 2) = 0 := countPosAdjEqual_eq_zero_of_gt (by omega)
    have hz3 : countPosAdjEqual (r + 2) (r + 2) = 0 := countPosAdjEqual_eq_zero_of_gt (by omega)
    rw [hz1, hz2, hz3, ih] at hrec; omega

/-- Separating benchmarks at `(n, k) = (2, 0)` and `(3, 1)`. -/
theorem countAdjEqual_two_zero : countAdjEqual 2 0 = 1 := countAdjEqual_succ_zero 1

theorem countAdjEqual_two_zero_ne_countPosAdjEqual :
    countAdjEqual 2 0 ≠ countPosAdjEqual 2 0 := by
  rw [countAdjEqual_two_zero, countPosAdjEqual_two 0]; decide

theorem countAdjEqual_three_one : countAdjEqual 3 1 = 3 := by
  have hsum := sum_countAdjEqual 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hz2 : countAdjEqual 2 2 = 0 := countAdjEqual_eq_zero_of_gt (by omega)
  have h20 := countAdjEqual_two_zero
  have h21 : countAdjEqual 2 1 = 1 := by have hf2 : (2 : ℕ).factorial = 2 := rfl; omega
  rw [countAdjEqual_add_two_succ 1 0, h21, h20]

theorem countAdjEqual_three_one_ne_countPosAdjEqual :
    countAdjEqual 3 1 ≠ countPosAdjEqual 3 1 := by
  rw [countAdjEqual_three_one, countPosAdjEqual_three 1]; decide

/-- Minimal `0\underline{11}`-containing witness `(0, 1, 1)` and avoidance of `⊥`. -/
@[expose] def seq011 : InversionSequence 3 :=
  snoc (snoc (snoc (⊥ : InversionSequence 0) 0) 1) 1

theorem seq011_def : seq011 = snoc (snoc (snoc (⊥ : InversionSequence 0) 0) 1) 1 := rfl

theorem containsVincular011_seq011 : ContainsVincular011 seq011 := by decide

theorem avoidsVincular011_bot (n : ℕ) : AvoidsVincular011 (⊥ : InversionSequence n) := by
  rw [avoidsVincular011_iff_posAdjEqualCount_eq_zero, posAdjEqualCount_def,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj; rcases mem_posAdjEqualIndices.mp hj with ⟨_, hpos, _⟩
  rw [bot_apply] at hpos; exact Nat.lt_irrefl 0 hpos

end Combinatorics.InversionSequence
