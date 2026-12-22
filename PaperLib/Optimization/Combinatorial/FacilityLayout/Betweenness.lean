module

public import PaperLib.Optimization.Combinatorial.FacilityLayout.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Betweenness Indicators and Amaral's Exactness Theorem

Polyhedral linearization of the single-row facility layout problem (SRFLP) via three-facility
betweenness indicators `x i k j ∈ {0, 1}` recording whether facility `k` lies strictly between
facilities `i` and `j` along a permutation `π : Equiv.Perm (Fin n)`.

## Main definitions

- `PaperLib.FacilityLayout.IsFacilityBetween`, `PaperLib.FacilityLayout.betweennessIndicator`:
  three-facility betweenness relation and binary indicator `x^π_{i,k,j}`.
- `PaperLib.FacilityLayout.amaralFixedTerm`, `PaperLib.FacilityLayout.amaralVarTerm`,
  `PaperLib.FacilityLayout.amaralMIPObj`: fixed, variable, and full objective functionals for
  Amaral's betweenness MIP.
- `PaperLib.FacilityLayout.IsBetweennessPolytope`, `PaperLib.FacilityLayout.IsAmaralFeasible`,
  `PaperLib.FacilityLayout.IsOrderedBetweennessFeasible`: continuous LP relaxation polytope,
  symmetric binary feasible set, and ordered-index MIP feasibility predicate.
- `PaperLib.FacilityLayout.pairwiseBetweennessCount`: pairwise betweenness count reconstructing
  slot ranks from feasible betweenness vectors.

## Main results

- `PaperLib.FacilityLayout.facDist_eq_amaralDist`,
  `PaperLib.FacilityLayout.amaralMIPObj_betweennessIndicator_eq_facObj`,
  `PaperLib.FacilityLayout.amaralMIPObj_betweennessIndicator_eq_posObj`,
  `PaperLib.FacilityLayout.amaralVarTerm_eq_of_eq_on_ordered`,
  `PaperLib.FacilityLayout.amaralMIPObj_eq_of_eq_on_ordered`: linear distance decomposition and
  exact agreement with the SRFLP objectives.
- `PaperLib.FacilityLayout.isAmaralFeasible_iff_isBetweennessPolytope_and_binary`,
  `PaperLib.FacilityLayout.four_facility_sum_eq_zero_or_two_of_constraints`,
  `PaperLib.FacilityLayout.isAmaralFeasible_of_isOrderedBetweennessFeasible`: polyhedral
  characterizations and automatic four-facility parity.
- `PaperLib.FacilityLayout.exists_perm_betweennessIndicator_eq_of_isAmaralFeasible`,
  `PaperLib.FacilityLayout.exists_perm_betweennessIndicator_eq_of_isOrderedBetweennessFeasible`,
  `PaperLib.FacilityLayout.betweennessIndicator_eq_iff`,
  `PaperLib.FacilityLayout.amaralMIPObj_opt_le_of_isOrderedBetweennessFeasible`,
  `PaperLib.FacilityLayout.exists_isAmaralFeasible_min_eq_facObj_min`: Amaral's exactness
  converse, uniqueness up to layout reversal, and MIP optimality equivalence.

## References

- André R. S. Amaral, *A new lower bound for the single row facility layout problem*, Discrete
  Applied Mathematics 157 (2009), 183–190, DOI `10.1016/j.dam.2008.06.002`.
- Sujeevraja Sanjeevi and Kiavash Kianfar, *A polyhedral study of triplet formulation for single
  row facility layout problem*, Discrete Applied Mathematics 158 (2010), 1861–1867,
  DOI `10.1016/j.dam.2010.07.005`.
- André R. S. Amaral and Adam N. Letchford, *A polyhedral approach to the single row facility
  layout problem*, Mathematical Programming 141 (2013), 453–477,
  DOI `10.1007/s10107-012-0533-z`.
- Bernhard Korte and Jens Vygen, *Combinatorial Optimization*, Springer (2012),
  DOI `10.1007/978-3-642-24488-9`.
* Thomas Pammer, Markus Sinnl, *A matheuristic for solving the single row facility layout
  problem*, arXiv:2506.09793 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FacilityLayout

open Finset

/-! ### 1. Betweenness relation and indicator -/

section BetweennessRelation
variable {n : ℕ}

/-- Three-facility betweenness relation: `k` lies strictly between `i` and `j` under layout `π`. -/
def IsFacilityBetween (π : Equiv.Perm (Fin n)) (i k j : Fin n) : Prop :=
  (π.symm i < π.symm k ∧ π.symm k < π.symm j) ∨ (π.symm j < π.symm k ∧ π.symm k < π.symm i)

/-- Decidability of `IsFacilityBetween`. -/
instance instDecidableIsFacilityBetween (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    Decidable (IsFacilityBetween π i k j) :=
  inferInstanceAs (Decidable ((π.symm i < π.symm k ∧ π.symm k < π.symm j) ∨
    (π.symm j < π.symm k ∧ π.symm k < π.symm i)))

theorem isFacilityBetween_iff (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    IsFacilityBetween π i k j ↔
      (π.symm i < π.symm k ∧ π.symm k < π.symm j) ∨
        (π.symm j < π.symm k ∧ π.symm k < π.symm i) := Iff.rfl

/-- Symmetry of the betweenness relation in its outer endpoint facilities `i` and `j`. -/
theorem isFacilityBetween_comm (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    IsFacilityBetween π i k j ↔ IsFacilityBetween π j k i := or_comm

@[simp] theorem not_isFacilityBetween_self_left (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    ¬ IsFacilityBetween π i i j := by simp [isFacilityBetween_iff]

@[simp] theorem not_isFacilityBetween_self_right (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    ¬ IsFacilityBetween π i j j := by simp [isFacilityBetween_iff]

@[simp] theorem not_isFacilityBetween_same_endpoints (π : Equiv.Perm (Fin n)) (i k : Fin n) :
    ¬ IsFacilityBetween π i k i := by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact lt_asymm h1 h2

@[simp] theorem isFacilityBetween_reverseLayout (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    IsFacilityBetween (reverseLayout π) i k j ↔ IsFacilityBetween π i k j := by
  simp only [isFacilityBetween_iff, reverseLayout_symm_apply, Fin.rev_lt_rev]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩

section ZeroOne
variable {R : Type*} [Zero R] [One R]

/-- Binary betweenness indicator `x^π_{i,k,j} ∈ {0, 1}` for layout `π`. -/
def betweennessIndicator (π : Equiv.Perm (Fin n)) (i k j : Fin n) : R :=
  if IsFacilityBetween π i k j then 1 else 0

theorem betweennessIndicator_def (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) π i k j =
      if IsFacilityBetween π i k j then 1 else 0 := by rfl

/-- Outer symmetry of `betweennessIndicator` in its endpoint facilities `i` and `j`. -/
theorem betweennessIndicator_comm (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) π i k j = betweennessIndicator (R := R) π j k i := by
  simp only [betweennessIndicator_def, isFacilityBetween_comm]

/-- Every entry of `betweennessIndicator` is binary (`0` or `1`). -/
theorem betweennessIndicator_eq_zero_or_one (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) π i k j = 0 ∨ betweennessIndicator (R := R) π i k j = 1 := by
  by_cases h : IsFacilityBetween π i k j <;> simp [betweennessIndicator_def, h]

@[simp] theorem betweennessIndicator_self_left (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    betweennessIndicator (R := R) π i i j = 0 := by simp [betweennessIndicator_def]

@[simp] theorem betweennessIndicator_self_right (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    betweennessIndicator (R := R) π i j j = 0 := by simp [betweennessIndicator_def]

@[simp] theorem betweennessIndicator_same_endpoints (π : Equiv.Perm (Fin n)) (i k : Fin n) :
    betweennessIndicator (R := R) π i k i = 0 := by simp [betweennessIndicator_def]

@[simp] theorem betweennessIndicator_reverseLayout (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) (reverseLayout π) i k j =
      betweennessIndicator (R := R) π i k j := by simp [betweennessIndicator_def]

theorem betweennessIndicator_eq_one_iff [NeZero (1 : R)] (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) π i k j = 1 ↔ IsFacilityBetween π i k j := by
  by_cases h : IsFacilityBetween π i k j <;> simp [betweennessIndicator_def, h, NeZero.ne' (1 : R)]

theorem betweennessIndicator_eq_zero_iff [NeZero (1 : R)] (π : Equiv.Perm (Fin n)) (i k j : Fin n) :
    betweennessIndicator (R := R) π i k j = 0 ↔ ¬ IsFacilityBetween π i k j := by
  by_cases h : IsFacilityBetween π i k j <;> simp [betweennessIndicator_def, h, NeZero.ne (1 : R)]
end ZeroOne

/-- Three-facility sum identity for pairwise distinct facilities `i, j, k`. -/
theorem betweennessIndicator_three_sum_eq_one {R : Type*} [AddMonoidWithOne R]
    (π : Equiv.Perm (Fin n)) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    betweennessIndicator (R := R) π i k j + betweennessIndicator (R := R) π i j k +
        betweennessIndicator (R := R) π j i k = 1 := by
  have := Fin.val_ne_of_ne (π.symm.injective.ne hij)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hik)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hjk)
  simp only [betweennessIndicator_def, isFacilityBetween_iff, Fin.lt_def]
  split_ifs <;> first | (simp; done) | omega

/-- Four-facility parity law: for `a, b, c ≠ h`, the sum centered at `h` is `0` or `2`. -/
theorem betweennessIndicator_four_facility_sum_eq_zero_or_two {R : Type*} [AddMonoidWithOne R]
    (π : Equiv.Perm (Fin n)) {a b c h : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    betweennessIndicator (R := R) π a h b + betweennessIndicator (R := R) π a h c +
        betweennessIndicator (R := R) π b h c = 0 ∨
      betweennessIndicator (R := R) π a h b + betweennessIndicator (R := R) π a h c +
        betweennessIndicator (R := R) π b h c = 2 := by
  have := Fin.val_ne_of_ne (π.symm.injective.ne hah)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hbh)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hch)
  simp only [betweennessIndicator_def, isFacilityBetween_iff, Fin.lt_def]
  split_ifs <;> first | (left; simp; done) | (right; simp [one_add_one_eq_two]; done) | omega

section OrderedIndicator
variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- Four-facility sum upper bound: for `a, b, c ≠ h`, the sum centered at `h` is at most `2`. -/
theorem betweennessIndicator_four_facility_sum_le_two
    (π : Equiv.Perm (Fin n)) {a b c h : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    betweennessIndicator (R := R) π a h b + betweennessIndicator (R := R) π a h c +
        betweennessIndicator (R := R) π b h c ≤ 2 := by
  rcases betweennessIndicator_four_facility_sum_eq_zero_or_two (R := R) π hah hbh hch with h | h <;>
    rw [h]
  exact zero_le_two

/-- First triangle inequality for `betweennessIndicator` centered at `h`. -/
theorem betweennessIndicator_triangle_one
    (π : Equiv.Perm (Fin n)) {a b c h : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    0 ≤ betweennessIndicator (R := R) π a h b + betweennessIndicator (R := R) π a h c -
        betweennessIndicator (R := R) π b h c := by
  have := Fin.val_ne_of_ne (π.symm.injective.ne hah)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hbh)
  have := Fin.val_ne_of_ne (π.symm.injective.ne hch)
  simp only [betweennessIndicator_def, isFacilityBetween_iff, Fin.lt_def]
  split_ifs <;> first
    | (simp; done) | (rw [sub_zero, one_add_one_eq_two]; exact zero_le_two) | omega

/-- Second triangle inequality for `betweennessIndicator` centered at `h`. -/
theorem betweennessIndicator_triangle_two
    (π : Equiv.Perm (Fin n)) {a b c h : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    0 ≤ betweennessIndicator (R := R) π a h b - betweennessIndicator (R := R) π a h c +
        betweennessIndicator (R := R) π b h c := by
  have htri := betweennessIndicator_triangle_one (R := R) π hbh hah hch
  rw [betweennessIndicator_comm π b h a] at htri; simpa [sub_add_eq_add_sub] using htri

/-- Third triangle inequality for `betweennessIndicator` centered at `h`. -/
theorem betweennessIndicator_triangle_three
    (π : Equiv.Perm (Fin n)) {a b c h : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    0 ≤ -betweennessIndicator (R := R) π a h b + betweennessIndicator (R := R) π a h c +
        betweennessIndicator (R := R) π b h c := by
  have htri := betweennessIndicator_triangle_one (R := R) π hch hah hbh
  rw [betweennessIndicator_comm π c h a, betweennessIndicator_comm π c h b] at htri
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htri
end OrderedIndicator
end BetweennessRelation

/-! ### 2. Amaral MIP objective, feasibility predicates, and betweenness counts -/

section AmaralObjective
variable {n : ℕ}

/-- Fixed (layout-independent) half-length term of Amaral's betweenness MIP objective. -/
def amaralFixedTerm {R : Type*} [Field R] (ℓ : Fin n → R) (w : Fin n → Fin n → R) : R :=
  ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), w u v * ((ℓ u + ℓ v) / 2)

theorem amaralFixedTerm_def {R : Type*} [Field R] (ℓ : Fin n → R) (w : Fin n → Fin n → R) :
    amaralFixedTerm ℓ w =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), w u v * ((ℓ u + ℓ v) / 2) := by rfl

/-- Variable (betweenness-dependent) term of Amaral's betweenness MIP objective. -/
def amaralVarTerm {R : Type*} [CommSemiring R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (x : Fin n → Fin n → Fin n → R) : R :=
  ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·),
    w u v * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ u ∧ k ≠ v), ℓ k * x u k v

theorem amaralVarTerm_def {R : Type*} [CommSemiring R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (x : Fin n → Fin n → Fin n → R) :
    amaralVarTerm ℓ w x = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·),
      w u v * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ u ∧ k ≠ v), ℓ k * x u k v := by
  rfl

/-- Full Amaral betweenness MIP objective. -/
def amaralMIPObj {R : Type*} [Field R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (x : Fin n → Fin n → Fin n → R) : R :=
  amaralFixedTerm ℓ w + amaralVarTerm ℓ w x

theorem amaralMIPObj_def {R : Type*} [Field R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (x : Fin n → Fin n → Fin n → R) :
    amaralMIPObj ℓ w x = amaralFixedTerm ℓ w + amaralVarTerm ℓ w x := by rfl

private lemma sum_Ioo_eq_sum_betweennessIndicator {R : Type*} [CommSemiring R]
    (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) {u v : Fin n} (hpq : π.symm u < π.symm v) :
    ∑ r ∈ Ioo (π.symm u) (π.symm v), ℓ (π r) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ u ∧ k ≠ v),
        ℓ k * betweennessIndicator (R := R) π u k v := by
  have hterm : ∀ k, ℓ k * betweennessIndicator (R := R) π u k v =
      if IsFacilityBetween π u k v then ℓ k else 0 := fun k ↦ by
    by_cases h : IsFacilityBetween π u k v <;> simp [betweennessIndicator_def, h]
  simp_rw [hterm, ← sum_filter]
  refine sum_nbij' (fun r ↦ π r) (fun k ↦ π.symm k) ?_ ?_
    (fun r _ ↦ Equiv.symm_apply_apply π r) (fun k _ ↦ Equiv.apply_symm_apply π k) (fun _ _ ↦ rfl)
  · intro r hr; simp only [mem_Ioo] at hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      fun h ↦ ne_of_gt hr.1 (by rw [← h, Equiv.symm_apply_apply]),
      fun h ↦ ne_of_lt hr.2 (by rw [← h, Equiv.symm_apply_apply])⟩, ?_⟩
    rw [isFacilityBetween_iff, Equiv.symm_apply_apply]; exact Or.inl hr
  · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk
    exact mem_Ioo.mpr (hk.2.resolve_right fun h2 ↦ lt_asymm hpq (lt_trans h2.1 h2.2))

/-- Linear distance decomposition for distinct facilities `u ≠ v`. -/
theorem facDist_eq_amaralDist {R : Type*} [Field R] (ℓ : Fin n → R) (π : Equiv.Perm (Fin n))
    {u v : Fin n} (huv : u ≠ v) :
    facDist ℓ π u v = (ℓ u + ℓ v) / 2 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ u ∧ k ≠ v),
        ℓ k * betweennessIndicator (R := R) π u k v := by
  rcases lt_or_gt_of_ne (π.symm.injective.ne huv) with hlt | hgt
  · rw [facDist_def, posDist_of_lt ℓ π hlt, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      sum_Ioo_eq_sum_betweennessIndicator (R := R) ℓ π hlt]
  · rw [facDist_symm, facDist_def, posDist_of_lt ℓ π hgt, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, add_comm (ℓ v) (ℓ u),
      sum_Ioo_eq_sum_betweennessIndicator (R := R) ℓ π hgt]
    exact congrArg _ (sum_congr (by ext k; simp [and_comm])
      fun k _ ↦ by rw [betweennessIndicator_comm])

/-- Evaluating Amaral's MIP objective at `betweennessIndicator π` recovers `facObj ℓ w π`. -/
theorem amaralMIPObj_betweennessIndicator_eq_facObj {R : Type*} [Field R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) :
    amaralMIPObj ℓ w (betweennessIndicator (R := R) π) = facObj ℓ w π := by
  rw [amaralMIPObj_def, amaralFixedTerm_def, amaralVarTerm_def, facObj_def, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_; rw [← sum_add_distrib]
  exact sum_congr rfl fun v hv ↦ by
    rw [facDist_eq_amaralDist ℓ π (ne_of_lt (by simpa using hv)), mul_add]

/-- Evaluating Amaral's MIP objective at `betweennessIndicator π` recovers `posObj ℓ w π`
for symmetric weights in characteristic zero. -/
theorem amaralMIPObj_betweennessIndicator_eq_posObj {R : Type*} [Field R] [CharZero R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R) (hw : ∀ u v, w u v = w v u)
    (π : Equiv.Perm (Fin n)) :
    amaralMIPObj ℓ w (betweennessIndicator (R := R) π) = posObj ℓ w π := by
  rw [amaralMIPObj_betweennessIndicator_eq_facObj, posObj_eq_facObj ℓ w hw π]

/-- Two arrays agreeing on all ordered triples `(u, k, v)` with `u < v` and `k ≠ u, v` yield the
same variable betweenness objective `amaralVarTerm`. -/
theorem amaralVarTerm_eq_of_eq_on_ordered {R : Type*} [CommSemiring R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    {x y : Fin n → Fin n → Fin n → R}
    (hxy : ∀ u v k : Fin n, u < v → k ≠ u → k ≠ v → x u k v = y u k v) :
    amaralVarTerm ℓ w x = amaralVarTerm ℓ w y := by
  rw [amaralVarTerm_def, amaralVarTerm_def]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v hv ↦ ?_
  have huv : u < v := (mem_filter.mp hv).2
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hku, hkv⟩ := (mem_filter.mp hk).2
  rw [hxy u v k huv hku hkv]

/-- Two arrays agreeing on all ordered triples `(u, k, v)` with `u < v` and `k ≠ u, v` yield the
same full Amaral MIP objective `amaralMIPObj`. -/
theorem amaralMIPObj_eq_of_eq_on_ordered {R : Type*} [Field R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    {x y : Fin n → Fin n → Fin n → R}
    (hxy : ∀ u v k : Fin n, u < v → k ≠ u → k ≠ v → x u k v = y u k v) :
    amaralMIPObj ℓ w x = amaralMIPObj ℓ w y := by
  rw [amaralMIPObj_def, amaralMIPObj_def, amaralVarTerm_eq_of_eq_on_ordered ℓ w hxy]
end AmaralObjective

section Feasibility
variable {n : ℕ}

section PreorderFeasibility
variable {R : Type*} [Ring R] [Preorder R]

/-- Continuous LP relaxation polytope `P_bet(n) ⊆ [0, 1]^{V_n^3}` for Amaral's betweenness
formulation on `Fin n`. -/
structure IsBetweennessPolytope (x : Fin n → Fin n → Fin n → R) : Prop where
  /-- Outer symmetry in the endpoint facilities. -/
  symm : ∀ i k j : Fin n, x i k j = x j k i
  /-- Vanishing on degenerate triples where two indices coincide. -/
  degenerate_zero : ∀ i k j : Fin n, i = j ∨ k = i ∨ k = j → x i k j = 0
  /-- Three-facility sum constraint for pairwise distinct facilities. -/
  three_sum : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → x i k j + x i j k + x j i k = 1
  /-- Four-facility sum upper bound for pairwise distinct facilities. -/
  four_sum : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → x i h j + x i h k + x j h k ≤ 2
  /-- First triangle inequality at center `h`. -/
  triangle_one : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ x i h j + x i h k - x j h k
  /-- Second triangle inequality at center `h`. -/
  triangle_two : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ x i h j - x i h k + x j h k
  /-- Third triangle inequality at center `h`. -/
  triangle_three : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ -x i h j + x i h k + x j h k
  /-- Unit-interval lower bound `0 ≤ x_{i,k,j}`. -/
  nonneg : ∀ i k j : Fin n, 0 ≤ x i k j
  /-- Unit-interval upper bound `x_{i,k,j} ≤ 1`. -/
  le_one : ∀ i k j : Fin n, x i k j ≤ 1

theorem isBetweennessPolytope_iff (x : Fin n → Fin n → Fin n → R) :
    IsBetweennessPolytope x ↔
      (∀ i k j : Fin n, x i k j = x j k i) ∧
      (∀ i k : Fin n, x i k i = 0) ∧
      (∀ i j : Fin n, x i i j = 0) ∧
      (∀ i j : Fin n, x i j j = 0) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → x i k j + x i j k + x j i k = 1) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        x i h j + x i h k + x j h k ≤ 2) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j + x i h k - x j h k) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j - x i h k + x j h k) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ -x i h j + x i h k + x j h k) ∧
      (∀ i k j : Fin n, 0 ≤ x i k j ∧ x i k j ≤ 1) :=
  ⟨fun hx ↦ ⟨hx.symm, fun i k ↦ hx.degenerate_zero i k i (Or.inl rfl),
    fun i j ↦ hx.degenerate_zero i i j (Or.inr (Or.inl rfl)),
      fun i j ↦ hx.degenerate_zero i j j (Or.inr (Or.inr rfl)), hx.three_sum, hx.four_sum,
        hx.triangle_one, hx.triangle_two, hx.triangle_three,
      fun i k j ↦ ⟨hx.nonneg i k j, hx.le_one i k j⟩⟩,
    fun ⟨h1, h2a, h2b, h2c, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨h1, fun _ _ _ h ↦ by rcases h with rfl | rfl | rfl; exacts [h2a _ _, h2b _ _, h2c _ _],
        h3, h4, h5, h6, h7, fun i k j ↦ (h8 i k j).1, fun i k j ↦ (h8 i k j).2⟩⟩

/-- Full symmetric binary feasibility predicate for Amaral's betweenness polytope on `Fin n`. -/
structure IsAmaralFeasible (x : Fin n → Fin n → Fin n → R) : Prop where
  /-- Outer symmetry in the endpoint facilities. -/
  symm : ∀ i k j : Fin n, x i k j = x j k i
  /-- Vanishing on degenerate triples where two indices coincide. -/
  degenerate_zero : ∀ i k j : Fin n, i = j ∨ k = i ∨ k = j → x i k j = 0
  /-- Three-facility sum constraint for pairwise distinct facilities. -/
  three_sum : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → x i k j + x i j k + x j i k = 1
  /-- Four-facility sum upper bound for pairwise distinct facilities. -/
  four_sum : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → x i h j + x i h k + x j h k ≤ 2
  /-- First triangle inequality at center `h`. -/
  triangle_one : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ x i h j + x i h k - x j h k
  /-- Second triangle inequality at center `h`. -/
  triangle_two : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ x i h j - x i h k + x j h k
  /-- Third triangle inequality at center `h`. -/
  triangle_three : ∀ i j k h : Fin n,
    i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k → 0 ≤ -x i h j + x i h k + x j h k
  /-- Binary integrality: every entry equals `0` or `1`. -/
  binary : ∀ i k j : Fin n, x i k j = 0 ∨ x i k j = 1

theorem isAmaralFeasible_iff (x : Fin n → Fin n → Fin n → R) :
    IsAmaralFeasible x ↔
      (∀ i k j : Fin n, x i k j = x j k i) ∧
      (∀ i k : Fin n, x i k i = 0) ∧
      (∀ i j : Fin n, x i i j = 0) ∧
      (∀ i j : Fin n, x i j j = 0) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → x i k j + x i j k + x j i k = 1) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        x i h j + x i h k + x j h k ≤ 2) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j + x i h k - x j h k) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j - x i h k + x j h k) ∧
      (∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ -x i h j + x i h k + x j h k) ∧
      (∀ i k j : Fin n, x i k j = 0 ∨ x i k j = 1) :=
  ⟨fun hx ↦ ⟨hx.symm, fun i k ↦ hx.degenerate_zero i k i (Or.inl rfl),
    fun i j ↦ hx.degenerate_zero i i j (Or.inr (Or.inl rfl)),
      fun i j ↦ hx.degenerate_zero i j j (Or.inr (Or.inr rfl)), hx.three_sum, hx.four_sum,
        hx.triangle_one, hx.triangle_two, hx.triangle_three, hx.binary⟩,
    fun ⟨h1, h2a, h2b, h2c, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨h1, fun _ _ _ h ↦ by rcases h with rfl | rfl | rfl; exacts [h2a _ _, h2b _ _, h2c _ _],
        h3, h4, h5, h6, h7, h8⟩⟩

/-- Every binary Amaral-feasible array lies in the continuous betweenness polytope `P_bet(n)`
whenever `0 ≤ 1`. -/
theorem IsAmaralFeasible.isBetweennessPolytope [ZeroLEOneClass R]
    {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x) :
    IsBetweennessPolytope x where
  symm := hx.symm
  degenerate_zero := hx.degenerate_zero
  three_sum := hx.three_sum
  four_sum := hx.four_sum
  triangle_one := hx.triangle_one
  triangle_two := hx.triangle_two
  triangle_three := hx.triangle_three
  nonneg i k j := by rcases hx.binary i k j with h | h <;> simp [h]
  le_one i k j := by rcases hx.binary i k j with h | h <;> simp [h]

/-- Binary feasible set characterization: `P_bet^ℤ(n) = P_bet(n) ∩ {0, 1}^{V_n^3}`. -/
theorem isAmaralFeasible_iff_isBetweennessPolytope_and_binary [ZeroLEOneClass R]
    (x : Fin n → Fin n → Fin n → R) :
    IsAmaralFeasible x ↔
      IsBetweennessPolytope x ∧ ∀ i k j : Fin n, x i k j = 0 ∨ x i k j = 1 :=
  ⟨fun hx ↦ ⟨hx.isBetweennessPolytope, hx.binary⟩,
    fun ⟨hp, hbin⟩ ↦ ⟨hp.symm, hp.degenerate_zero, hp.three_sum, hp.four_sum,
      hp.triangle_one, hp.triangle_two, hp.triangle_three, hbin⟩⟩

/-- Ordered-index binary feasibility predicate matching Amaral's betweenness MIP constraints. -/
structure IsOrderedBetweennessFeasible (x : Fin n → Fin n → Fin n → R) : Prop where
  /-- Three-facility sum constraint for strictly ordered triples `i < j < k`. -/
  three_sum : ∀ i j k : Fin n, i < j → j < k → x i k j + x i j k + x j i k = 1
  /-- Four-facility sum upper bound for `i < j < k` and `h ∉ {i, j, k}`. -/
  four_sum : ∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
    x i h j + x i h k + x j h k ≤ 2
  /-- First triangle inequality for `i < j < k` and `h ∉ {i, j, k}`. -/
  triangle_one : ∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
    0 ≤ x i h j + x i h k - x j h k
  /-- Second triangle inequality for `i < j < k` and `h ∉ {i, j, k}`. -/
  triangle_two : ∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
    0 ≤ x i h j - x i h k + x j h k
  /-- Third triangle inequality for `i < j < k` and `h ∉ {i, j, k}`. -/
  triangle_three : ∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
    0 ≤ -x i h j + x i h k + x j h k
  /-- Binary integrality on ordered endpoint pairs `i < j` with `k ∉ {i, j}`. -/
  binary : ∀ i j k : Fin n, i < j → k ≠ i → k ≠ j → x i k j = 0 ∨ x i k j = 1

theorem isOrderedBetweennessFeasible_iff (x : Fin n → Fin n → Fin n → R) :
    IsOrderedBetweennessFeasible x ↔
      (∀ i j k : Fin n, i < j → j < k → x i k j + x i j k + x j i k = 1) ∧
      (∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
        x i h j + x i h k + x j h k ≤ 2) ∧
      (∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j + x i h k - x j h k) ∧
      (∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ x i h j - x i h k + x j h k) ∧
      (∀ i j k h : Fin n, i < j → j < k → h ≠ i → h ≠ j → h ≠ k →
        0 ≤ -x i h j + x i h k + x j h k) ∧
      (∀ i j k : Fin n, i < j → k ≠ i → k ≠ j → x i k j = 0 ∨ x i k j = 1) :=
  ⟨fun hx ↦ ⟨hx.three_sum, hx.four_sum, hx.triangle_one, hx.triangle_two, hx.triangle_three,
    hx.binary⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every symmetric feasible array restricts to an ordered-index feasible array. -/
theorem IsAmaralFeasible.isOrderedBetweennessFeasible {x : Fin n → Fin n → Fin n → R}
    (hx : IsAmaralFeasible x) : IsOrderedBetweennessFeasible x where
  three_sum _ _ _ h1 h2 := hx.three_sum _ _ _ (ne_of_lt h1) (ne_of_lt (h1.trans h2)) (ne_of_lt h2)
  four_sum _ _ _ _ h1 h2 :=
    hx.four_sum _ _ _ _ (ne_of_lt h1) (ne_of_lt (h1.trans h2)) (ne_of_lt h2)
  triangle_one _ _ _ _ h1 h2 :=
    hx.triangle_one _ _ _ _ (ne_of_lt h1) (ne_of_lt (h1.trans h2)) (ne_of_lt h2)
  triangle_two _ _ _ _ h1 h2 :=
    hx.triangle_two _ _ _ _ (ne_of_lt h1) (ne_of_lt (h1.trans h2)) (ne_of_lt h2)
  triangle_three _ _ _ _ h1 h2 :=
    hx.triangle_three _ _ _ _ (ne_of_lt h1) (ne_of_lt (h1.trans h2)) (ne_of_lt h2)
  binary _ _ _ _ _ _ := hx.binary _ _ _
end PreorderFeasibility

/-- Forward direction: `betweennessIndicator π` satisfies `IsAmaralFeasible`. -/
theorem isAmaralFeasible_betweennessIndicator {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] (π : Equiv.Perm (Fin n)) :
    IsAmaralFeasible (betweennessIndicator (R := R) π) where
  symm := betweennessIndicator_comm π
  degenerate_zero _ _ _ h := by rcases h with rfl | rfl | rfl <;> simp
  three_sum _ _ _ := betweennessIndicator_three_sum_eq_one π
  four_sum _ _ _ _ _ _ _ h1 h2 h3 :=
    betweennessIndicator_four_facility_sum_le_two π h1.symm h2.symm h3.symm
  triangle_one _ _ _ _ _ _ _ h1 h2 h3 := betweennessIndicator_triangle_one π h1.symm h2.symm h3.symm
  triangle_two _ _ _ _ _ _ _ h1 h2 h3 := betweennessIndicator_triangle_two π h1.symm h2.symm h3.symm
  triangle_three _ _ _ _ _ _ _ h1 h2 h3 :=
    betweennessIndicator_triangle_three π h1.symm h2.symm h3.symm
  binary := betweennessIndicator_eq_zero_or_one π

/-- Forward direction: `betweennessIndicator π` satisfies `IsOrderedBetweennessFeasible`. -/
theorem isOrderedBetweennessFeasible_betweennessIndicator {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] (π : Equiv.Perm (Fin n)) :
    IsOrderedBetweennessFeasible (betweennessIndicator (R := R) π) :=
  (isAmaralFeasible_betweennessIndicator (R := R) π).isOrderedBetweennessFeasible
end Feasibility

section BetweennessCount
variable {n : ℕ}

/-- Pairwise betweenness count `β(x, i, j) = ∑_{k ≠ i, j} x_{i, k, j}`. -/
def pairwiseBetweennessCount {R : Type*} [AddCommMonoid R]
    (x : Fin n → Fin n → Fin n → R) (i j : Fin n) : R :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), x i k j

theorem pairwiseBetweennessCount_def {R : Type*} [AddCommMonoid R]
    (x : Fin n → Fin n → Fin n → R) (i j : Fin n) :
    pairwiseBetweennessCount x i j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ i ∧ k ≠ j), x i k j := by rfl

/-- Symmetry of the pairwise betweenness count for `betweennessIndicator π` in its endpoints. -/
theorem pairwiseBetweennessCount_betweennessIndicator_comm {R : Type*} [AddCommMonoidWithOne R]
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairwiseBetweennessCount (betweennessIndicator (R := R) π) i j =
      pairwiseBetweennessCount (betweennessIndicator (R := R) π) j i :=
  sum_congr (by ext k; simp [and_comm]) fun k _ ↦ betweennessIndicator_comm π i k j

/-- Casting the natural-number pairwise betweenness count to any semiring `R`. -/
theorem pairwiseBetweennessCount_betweennessIndicator_eq_natCast {R : Type*} [Semiring R]
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairwiseBetweennessCount (betweennessIndicator (R := R) π) i j =
      ((pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) i j : ℕ) : R) := by
  rw [pairwiseBetweennessCount_def, pairwiseBetweennessCount_def, Nat.cast_sum]
  exact sum_congr rfl fun k _ ↦ by
    by_cases h : IsFacilityBetween π i k j <;> simp [betweennessIndicator_def, h]

private lemma pairwiseBetweennessCount_perm_of_lt (π : Equiv.Perm (Fin n)) {p q : Fin n}
    (hpq : p < q) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) (π p) (π q) = q.val - p.val - 1 := by
  have hsum := sum_Ioo_eq_sum_betweennessIndicator (R := ℕ) (fun _ ↦ (1 : ℕ)) π
    (show π.symm (π p) < π.symm (π q) by simpa using hpq)
  rw [← Fin.card_Ioo, pairwiseBetweennessCount_def]; simpa [Equiv.symm_apply_apply] using hsum.symm

/-- Slot-gap formula: for `p, q : Fin n`, `β(x^π, π p, π q) = max p q - min p q - 1`. -/
theorem pairwiseBetweennessCount_betweennessIndicator_perm_apply
    (π : Equiv.Perm (Fin n)) (p q : Fin n) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) (π p) (π q) =
      max p.val q.val - min p.val q.val - 1 := by
  rcases lt_trichotomy p q with h | rfl | h
  · rw [pairwiseBetweennessCount_perm_of_lt π h]; have := Fin.lt_def.mp h; omega
  · simp [pairwiseBetweennessCount_def]
  · rw [pairwiseBetweennessCount_betweennessIndicator_comm, pairwiseBetweennessCount_perm_of_lt π h]
    have := Fin.lt_def.mp h; omega

/-- Universal upper bound: the pairwise betweenness count of any two facilities is `≤ n - 2`. -/
theorem pairwiseBetweennessCount_le_sub_two (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) i j ≤ n - 2 := by
  have := (π.symm i).isLt; have := (π.symm j).isLt
  have h := pairwiseBetweennessCount_betweennessIndicator_perm_apply π (π.symm i) (π.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; rw [h]; omega

/-- Border-pair characterization: for `2 ≤ n` and `i ≠ j`, `β(x^π, i, j) = n - 2` iff
`{i, j} = {π 0, π (n - 1)}`. -/
theorem pairwiseBetweennessCount_eq_sub_two_iff (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) i j = n - 2 ↔
      (i = π ⟨0, by omega⟩ ∧ j = π ⟨n - 1, by omega⟩) ∨
        (i = π ⟨n - 1, by omega⟩ ∧ j = π ⟨0, by omega⟩) := by
  have h := pairwiseBetweennessCount_betweennessIndicator_perm_apply π (π.symm i) (π.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; rw [h]
  have := (π.symm i).isLt; have := (π.symm j).isLt
  have := Fin.val_ne_of_ne (π.symm.injective.ne hij)
  have hmk : ∀ u r (hr : r < n), (π.symm u).val = r → u = π ⟨r, hr⟩ := fun u r hr hv ↦
    π.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hv)
  refine ⟨fun heq ↦ ?_, fun hor ↦ by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Equiv.symm_apply_apply] <;> omega⟩
  have hcases : ((π.symm i).val = 0 ∧ (π.symm j).val = n - 1) ∨
      ((π.symm i).val = n - 1 ∧ (π.symm j).val = 0) := by omega
  exact hcases.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hmk i 0 (by omega) h1, hmk j (n - 1) (by omega) h2⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hmk i (n - 1) (by omega) h1, hmk j 0 (by omega) h2⟩)

/-- Forward position recovery from the left border facility `π 0`. -/
theorem pairwiseBetweennessCount_first_add_two (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {j : Fin n} (hj : j ≠ π ⟨0, hn⟩) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) (π ⟨0, hn⟩) j + 2 =
      (π.symm j).val + 1 := by
  have h := pairwiseBetweennessCount_betweennessIndicator_perm_apply π ⟨0, hn⟩ (π.symm j)
  rw [Equiv.apply_symm_apply] at h; rw [h]
  have : (π.symm j).val ≠ 0 := fun hv ↦
    hj (π.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hv))
  dsimp only; omega

/-- Reversed position recovery from the right border facility `π (n - 1)`. -/
theorem pairwiseBetweennessCount_last_add_two (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {j : Fin n} (hj : j ≠ π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π)
        (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) j + 2 = n - (π.symm j).val := by
  have h := pairwiseBetweennessCount_betweennessIndicator_perm_apply π
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (π.symm j)
  rw [Equiv.apply_symm_apply] at h; rw [h]; have := (π.symm j).isLt
  have : (π.symm j).val ≠ n - 1 := fun hv ↦
    hj (π.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hv))
  dsimp only; omega
end BetweennessCount

/-! ### 3. Amaral's Exactness Theorem (converse, uniqueness, and MIP optimality) -/

section Exactness

variable {n : ℕ}

private def symmetrizeBetweenness {R : Type*} [Zero R]
    (x : Fin n → Fin n → Fin n → R) (i k j : Fin n) : R :=
  if k = i ∨ k = j then 0 else if i < j then x i k j else if j < i then x j k i else 0

private lemma symmetrizeBetweenness_of_ne {R : Type*} [Zero R] (x : Fin n → Fin n → Fin n → R)
    {i k j : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    symmetrizeBetweenness x i k j = if i < j then x i k j else x j k i := by
  rcases lt_or_gt_of_ne hij with h | h <;> simp [symmetrizeBetweenness, hki, hkj, h, not_lt_of_gt]

private lemma symmetrizeBetweenness_symm {R : Type*} [Zero R] (x : Fin n → Fin n → Fin n → R)
    (i k j : Fin n) : symmetrizeBetweenness x i k j = symmetrizeBetweenness x j k i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetrizeBetweenness, h, not_lt_of_gt h, or_comm]
  · rfl
  · simp [symmetrizeBetweenness, h, not_lt_of_gt h, or_comm]

private lemma symmetrizeBetweenness_degenerate {R : Type*} [Zero R]
    (x : Fin n → Fin n → Fin n → R) {i k j : Fin n} (hdeg : i = j ∨ k = i ∨ k = j) :
    symmetrizeBetweenness x i k j = 0 := by
  rcases hdeg with rfl | rfl | rfl <;> simp [symmetrizeBetweenness]

section OrderedRingExactness
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma other_two_zero_of_three_sum_eq_one {a b c : R} (hsum : a + b + c = 1) (ha : a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) : b = 0 ∧ c = 0 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | linarith

/-- Automatic four-facility parity: any outer-symmetric binary array satisfying the three-facility
sum and triangle inequalities satisfies `x a h b + x a h c + x b h c ∈ {0, 2}` for all pairwise
distinct `a, b, c, h`. -/
theorem four_facility_sum_eq_zero_or_two_of_constraints {x : Fin n → Fin n → Fin n → R}
    (hsymm : ∀ i k j : Fin n, x i k j = x j k i)
    (hbin : ∀ i k j : Fin n, i ≠ j → k ≠ i → k ≠ j → x i k j = 0 ∨ x i k j = 1)
    (hthree : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → x i k j + x i j k + x j i k = 1)
    (htri : ∀ i j k h : Fin n, i ≠ j → i ≠ k → j ≠ k → h ≠ i → h ≠ j → h ≠ k →
      0 ≤ x i h j + x i h k - x j h k)
    {a b c h : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    x a h b + x a h c + x b h c = 0 ∨ x a h b + x a h c + x b h c = 2 := by
  rcases hbin a h b hab hah.symm hbh.symm with h1 | h1 <;>
    rcases hbin a h c hac hah.symm hch.symm with h2 | h2 <;>
    rcases hbin b h c hbc hbh.symm hch.symm with h3 | h3
  · left; linarith
  · linarith [htri a b c h hab hac hbc hah.symm hbh.symm hch.symm]
  · linarith [htri b a c h hab.symm hbc hac hbh.symm hah.symm hch.symm, hsymm b h a]
  · right; linarith
  · linarith [htri c a b h hac.symm hbc.symm hab hch.symm hah.symm hbh.symm,
      hsymm c h a, hsymm c h b]
  · right; linarith
  · right; linarith
  · exfalso
    have hab0 := other_two_zero_of_three_sum_eq_one (hthree a b h hab hah hbh) h1
      (hbin a b h hah hab.symm hbh) (hbin b a h hbh hab hah)
    have hac0 := other_two_zero_of_three_sum_eq_one (hthree a c h hac hah hch) h2
      (hbin a c h hah hac.symm hch) (hbin c a h hch hac hah)
    have hbc0 := other_two_zero_of_three_sum_eq_one (hthree b c h hbc hbh hch) h3
      (hbin b c h hbh hbc.symm hch) (hbin c b h hch hbc hbh)
    have hsum := hthree a b c hab hac hbc
    rcases hbin a c b hab hac.symm hbc.symm with _ | _
    · rcases hbin a b c hac hab.symm hbc with _ | _
      · rcases hbin b a c hbc hab hac with _ | _
        · linarith
        · linarith [htri h b c a hbh.symm hch.symm hbc hah hab hac,
            hsymm h a b, hsymm h a c, hab0.2, hac0.2]
      · linarith [htri h a c b hah.symm hch.symm hac hbh hab.symm hbc,
          hsymm h b a, hsymm h b c, hab0.1, hbc0.2]
    · linarith [htri h a b c hah.symm hbh.symm hab hch hac.symm hbc.symm,
        hsymm h c a, hsymm h c b, hac0.1, hbc0.1]

private lemma symmetrizeBetweenness_three_sum {x : Fin n → Fin n → Fin n → R}
    (hx : IsOrderedBetweennessFeasible x) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    symmetrizeBetweenness x a c b + symmetrizeBetweenness x a b c +
        symmetrizeBetweenness x b a c = 1 := by
  rw [symmetrizeBetweenness_of_ne x hab hac.symm hbc.symm,
    symmetrizeBetweenness_of_ne x hac hab.symm hbc, symmetrizeBetweenness_of_ne x hbc hab hac]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;> simp only [h1, h2, h3, not_lt_of_gt, ↓reduceIte]
  · exact hx.three_sum a b c h1 h3
  · linarith [hx.three_sum a c b h2 h3]
  · exact (lt_asymm (lt_trans h1 h3) h2).elim
  · linarith [hx.three_sum c a b h2 h1]
  · linarith [hx.three_sum b a c h1 h2]
  · exact (lt_asymm (lt_trans h2 h3) h1).elim
  · linarith [hx.three_sum b c a h3 h2]
  · linarith [hx.three_sum c b a h3 h1]

private lemma symmetrizeBetweenness_triangle_one {x : Fin n → Fin n → Fin n → R}
    (hx : IsOrderedBetweennessFeasible x) {a b c h : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) :
    0 ≤ symmetrizeBetweenness x a h b + symmetrizeBetweenness x a h c -
        symmetrizeBetweenness x b h c := by
  rw [symmetrizeBetweenness_of_ne x hab hha hhb, symmetrizeBetweenness_of_ne x hac hha hhc,
    symmetrizeBetweenness_of_ne x hbc hhb hhc]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;> simp only [h1, h2, h3, not_lt_of_gt, ↓reduceIte]
  · exact hx.triangle_one a b c h h1 h3 hha hhb hhc
  · linarith [hx.triangle_one a c b h h2 h3 hha hhc hhb]
  · exact (lt_asymm (lt_trans h1 h3) h2).elim
  · linarith [hx.triangle_two c a b h h2 h1 hhc hha hhb]
  · linarith [hx.triangle_two b a c h h1 h2 hhb hha hhc]
  · exact (lt_asymm (lt_trans h2 h3) h1).elim
  · linarith [hx.triangle_three b c a h h3 h2 hhb hhc hha]
  · linarith [hx.triangle_three c b a h h3 h1 hhc hhb hha]

private lemma isAmaralFeasible_symmetrizeBetweenness {x : Fin n → Fin n → Fin n → R}
    (hx : IsOrderedBetweennessFeasible x) : IsAmaralFeasible (symmetrizeBetweenness x) := by
  have hbin : ∀ i k j : Fin n,
      symmetrizeBetweenness x i k j = 0 ∨ symmetrizeBetweenness x i k j = 1 := fun i k j ↦ by
    by_cases hd : i = j ∨ k = i ∨ k = j
    · exact Or.inl (symmetrizeBetweenness_degenerate x hd)
    · push Not at hd; rw [symmetrizeBetweenness_of_ne x hd.1 hd.2.1 hd.2.2]
      split_ifs with hlt
      · exact hx.binary i j k hlt hd.2.1 hd.2.2
      · exact hx.binary j i k (lt_of_le_of_ne (not_lt.mp hlt) hd.1.symm) hd.2.2 hd.2.1
  refine ⟨symmetrizeBetweenness_symm x, fun _ _ _ h ↦ symmetrizeBetweenness_degenerate x h,
    fun _ _ _ ↦ symmetrizeBetweenness_three_sum hx, ?_,
    fun _ _ _ _ ↦ symmetrizeBetweenness_triangle_one hx, ?_, ?_, hbin⟩
  · intro i j k h hij hik hjk hhi hhj hhk
    rcases four_facility_sum_eq_zero_or_two_of_constraints (symmetrizeBetweenness_symm x)
        (fun a b c _ _ _ ↦ hbin a b c) (fun _ _ _ ↦ symmetrizeBetweenness_three_sum hx)
        (fun _ _ _ _ ↦ symmetrizeBetweenness_triangle_one hx)
        hij hik hjk hhi.symm hhj.symm hhk.symm with _ | _ <;> linarith
  · intro i j k h hij hik hjk hhi hhj hhk
    linarith [symmetrizeBetweenness_triangle_one hx hij.symm hjk hik hhj hhi hhk,
      symmetrizeBetweenness_symm x j h i]
  · intro i j k h hij hik hjk hhi hhj hhk
    linarith [symmetrizeBetweenness_triangle_one hx hik.symm hjk.symm hij hhk hhi hhj,
      symmetrizeBetweenness_symm x k h i, symmetrizeBetweenness_symm x k h j]

/-- Any outer-symmetric array vanishing on degenerate triples that satisfies
`IsOrderedBetweennessFeasible` satisfies full `IsAmaralFeasible`. -/
theorem isAmaralFeasible_of_isOrderedBetweennessFeasible {x : Fin n → Fin n → Fin n → R}
    (hsymm : ∀ i k j : Fin n, x i k j = x j k i)
    (hdeg : ∀ i k j : Fin n, i = j ∨ k = i ∨ k = j → x i k j = 0)
    (hx : IsOrderedBetweennessFeasible x) : IsAmaralFeasible x := by
  have heq : symmetrizeBetweenness x = x := by
    funext i k j
    by_cases hd : i = j ∨ k = i ∨ k = j
    · rw [symmetrizeBetweenness_degenerate x hd, hdeg i k j hd]
    · push Not at hd; rw [symmetrizeBetweenness_of_ne x hd.1 hd.2.1 hd.2.2]
      split_ifs <;> first | rfl | exact hsymm j k i
  rw [← heq]; exact isAmaralFeasible_symmetrizeBetweenness hx

private lemma amaral_four_parity {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    {a b c h : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) :
    x a h b + x a h c + x b h c = 0 ∨ x a h b + x a h c + x b h c = 2 :=
  four_facility_sum_eq_zero_or_two_of_constraints hx.symm (fun i k j _ _ _ ↦ hx.binary i k j)
    hx.three_sum hx.triangle_one hab hac hbc hah hbh hch

private lemma amaral_sameSide_trans {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    {h a b c : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h)
    (hab0 : x a h b = 0) (hbc0 : x b h c = 0) : x a h c = 0 := by
  by_cases hab : a = b; · subst hab; exact hbc0
  by_cases hbc : b = c; · subst hbc; exact hab0
  by_cases hac : a = c; · subst hac; exact hx.degenerate_zero a h a (Or.inl rfl)
  rcases amaral_four_parity hx hab hac hbc hah hbh hch with _ | _ <;>
    rcases hx.binary a h c with _ | _ <;> linarith

private lemma amaral_oppSide_oppSide {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    {h a b c : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h)
    (hab1 : x a h b = 1) (hbc1 : x b h c = 1) : x a h c = 0 := by
  have hab : a ≠ b := fun hE ↦ by linarith [hx.degenerate_zero a h b (Or.inl hE)]
  have hbc : b ≠ c := fun hE ↦ by linarith [hx.degenerate_zero b h c (Or.inl hE)]
  by_cases hac : a = c; · subst hac; exact hx.degenerate_zero a h a (Or.inl rfl)
  rcases amaral_four_parity hx hab hac hbc hah hbh hch with _ | _ <;>
    rcases hx.binary a h c with _ | _ <;> linarith

private lemma amaral_sameSide_oppSide {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    {h a b c : Fin n} (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h)
    (hab0 : x a h b = 0) (hbc1 : x b h c = 1) : x a h c = 1 :=
  (hx.binary a h c).resolve_left fun h0 ↦ by
    linarith [amaral_sameSide_trans hx hbh hah hch (by rw [hx.symm]; exact hab0) h0]

private lemma amaral_side_card_add {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    (h a : Fin n) :
    ((Finset.univ.erase h).filter (fun v ↦ x a h v = 0)).card +
        ((Finset.univ.erase h).filter (fun v ↦ x a h v = 1)).card = n - 1 := by
  have hdisj : Disjoint ((Finset.univ.erase h).filter (fun v ↦ x a h v = 0))
      ((Finset.univ.erase h).filter (fun v ↦ x a h v = 1)) :=
    disjoint_left.mpr fun _ hA hB ↦ by linarith [(mem_filter.mp hA).2, (mem_filter.mp hB).2]
  have hunion : ((Finset.univ.erase h).filter (fun v ↦ x a h v = 0)) ∪
      ((Finset.univ.erase h).filter (fun v ↦ x a h v = 1)) = Finset.univ.erase h := by
    ext v; simp only [mem_union, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun hv ↦ hv.elim And.left And.left,
      fun hv ↦ (hx.binary a h v).elim (fun h0 ↦ Or.inl ⟨hv, h0⟩) (fun h1 ↦ Or.inr ⟨hv, h1⟩)⟩
  rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ h), card_fin]

private lemma amaral_sepCount_eq {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x)
    {h a : Fin n} (hah : a ≠ h) :
    ((Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin n × Fin n ↦ x pq.1 h pq.2 = 1)).card =
      2 * ((Finset.univ.erase h).filter (fun v ↦ x a h v = 0)).card *
        ((Finset.univ.erase h).filter (fun v ↦ x a h v = 1)).card := by
  let A := (Finset.univ.erase h).filter (fun v ↦ x a h v = 0)
  let B := (Finset.univ.erase h).filter (fun v ↦ x a h v = 1)
  have hdisj : Disjoint (A ×ˢ B) (B ×ˢ A) := disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [(mem_filter.mp (mem_product.mp h1).1).2, (mem_filter.mp (mem_product.mp h2).1).2]
  have hset : (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin n × Fin n ↦ x pq.1 h pq.2 = 1) =
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_product, mem_univ, and_self, true_and, mem_union, A, B, mem_erase,
      and_true]
    refine ⟨fun hpq ↦ ?_, ?_⟩
    · have hph : p ≠ h := fun hE ↦ by linarith [hx.degenerate_zero p h q (Or.inr (Or.inl hE.symm))]
      have hqh : q ≠ h := fun hE ↦ by linarith [hx.degenerate_zero p h q (Or.inr (Or.inr hE.symm))]
      rcases hx.binary a h p with hap | hap <;> rcases hx.binary a h q with haq | haq
      · exfalso; linarith [amaral_sameSide_trans hx hph hah hqh (by rw [hx.symm]; exact hap) haq]
      · exact Or.inl ⟨⟨hph, hap⟩, ⟨hqh, haq⟩⟩
      · exact Or.inr ⟨⟨hph, hap⟩, ⟨hqh, haq⟩⟩
      · exfalso; linarith [amaral_oppSide_oppSide hx hph hah hqh (by rw [hx.symm]; exact hap) haq]
    · rintro (⟨⟨hph, hap⟩, ⟨hqh, haq⟩⟩ | ⟨⟨hph, hap⟩, ⟨hqh, haq⟩⟩)
      · exact amaral_sameSide_oppSide hx hph hah hqh (by rw [hx.symm]; exact hap) haq
      · rw [hx.symm]; exact amaral_sameSide_oppSide hx hqh hah hph (by rw [hx.symm]; exact haq) hap
  rw [hset, card_union_of_disjoint hdisj, card_product, card_product]; ring

private lemma exists_endpoint_of_isAmaralFeasible (hn : 0 < n)
    {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x) :
    ∃ e : Fin n, ∀ a b : Fin n, x a e b = 0 := by
  let sep : Fin n → ℕ := fun h ↦
    ((Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin n × Fin n ↦ x pq.1 h pq.2 = 1)).card
  obtain ⟨h, _, hmin⟩ := exists_min_image Finset.univ sep ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨h, fun a b ↦ ?_⟩; by_contra hne0
  have hab1 : x a h b = 1 := (hx.binary a h b).resolve_left hne0
  have hah : a ≠ h := fun hE ↦ hne0 (hx.degenerate_zero a h b (Or.inr (Or.inl hE.symm)))
  have hbh : b ≠ h := fun hE ↦ hne0 (hx.degenerate_zero a h b (Or.inr (Or.inr hE.symm)))
  let A₀ := (Finset.univ.erase h).filter (fun v ↦ x a h v = 0)
  let B₀ := (Finset.univ.erase h).filter (fun v ↦ x a h v = 1)
  have hABsum : A₀.card + B₀.card = n - 1 := amaral_side_card_add hx h a
  have hsep_h : sep h = 2 * A₀.card * B₀.card := amaral_sepCount_eq hx hah
  have hstep : ∀ (u : Fin n) (S : Finset (Fin n)), u ≠ h → h ∉ S → (∀ v ∈ S, x u h v = 1) →
      n - 1 - S.card ≤ S.card → sep h = 2 * (n - 1 - S.card) * S.card → S.card < n - 1 → False := by
    intro u S huh hhS hS1 hSle hseph' hSlt
    let C := (Finset.univ.erase u).filter (fun v ↦ x h u v = 0)
    let D := (Finset.univ.erase u).filter (fun v ↦ x h u v = 1)
    have hCDsum : C.card + D.card = n - 1 := amaral_side_card_add hx u h
    have hsep_u : sep u = 2 * C.card * D.card := amaral_sepCount_eq hx huh.symm
    have hSC : S.card + 1 ≤ C.card := by
      rw [← card_insert_of_notMem hhS]; refine card_le_card fun v hv ↦ ?_
      rcases mem_insert.mp hv with rfl | hvS
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨huh.symm, mem_univ _⟩,
          hx.degenerate_zero _ _ _ (Or.inl rfl)⟩
      · have hvu : v ≠ u := fun hE ↦ by
          linarith [hx.degenerate_zero u h v (Or.inl hE.symm), hS1 v hvS]
        have h0 := other_two_zero_of_three_sum_eq_one
          (hx.three_sum u v h hvu.symm huh (fun hE ↦ hhS (hE ▸ hvS))) (hS1 v hvS)
          (hx.binary u v h) (hx.binary v u h)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hvu, mem_univ _⟩, by rw [hx.symm]; exact h0.2⟩
    have hlt_prod : C.card * D.card < (n - 1 - S.card) * S.card := by
      set a' := n - 1 - S.card; set k := a' - D.card
      rw [show a' = D.card + k by omega, show C.card = S.card + k by omega]
      linarith [Nat.mul_lt_mul_of_pos_left (show D.card < S.card by omega) (show 0 < k by omega)]
    have hle_min := hmin u (mem_univ u)
    rw [hseph', hsep_u, mul_assoc, mul_assoc] at hle_min; omega
  have hApos : 0 < A₀.card := card_pos.mpr ⟨a, mem_filter.mpr
    ⟨mem_erase.mpr ⟨hah, mem_univ _⟩, hx.degenerate_zero a h a (Or.inl rfl)⟩⟩
  have hBpos : 0 < B₀.card :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbh, mem_univ _⟩, hab1⟩⟩
  by_cases hle : A₀.card ≤ B₀.card
  · exact hstep a B₀ hah (fun hh ↦ (mem_erase.mp (mem_filter.mp hh).1).1 rfl)
      (fun _ hv ↦ (mem_filter.mp hv).2) (by omega) (by rw [hsep_h]; congr 2; omega) (by omega)
  · refine hstep b A₀ hbh (fun hh ↦ (mem_erase.mp (mem_filter.mp hh).1).1 rfl)
      (fun v hv ↦ ?_) (by omega)
      (by rw [hsep_h, mul_assoc, mul_comm A₀.card B₀.card, ← mul_assoc]; congr 2; omega) (by omega)
    obtain ⟨hvE, hav⟩ := mem_filter.mp hv; rw [hx.symm]
    exact amaral_sameSide_oppSide hx (ne_of_mem_erase hvE) hah hbh (by rw [hx.symm]; exact hav) hab1

private lemma exists_perm_of_strictTotalOrder (r : Fin n → Fin n → Prop)
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, a ≠ b → r a b ∨ r b a) :
    ∃ π : Equiv.Perm (Fin n), ∀ u v : Fin n, π.symm u < π.symm v ↔ r u v := by
  classical
  let rank : Fin n → Fin n := fun v ↦
    ⟨(Finset.univ.filter (fun u ↦ r u v)).card,
      lt_of_lt_of_eq (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun hE ↦
        hirr v (mem_filter.mp (show v ∈ Finset.univ.filter (fun u ↦ r u v) by
          rw [hE]; exact mem_univ v)).2⟩)) (card_fin n)⟩
  have hmono : ∀ u v, r u v → rank u < rank v := fun u v huv ↦
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun w hw ↦ mem_filter.mpr ⟨mem_univ w, htrans w u v (mem_filter.mp hw).2 huv⟩, fun hE ↦
        hirr u (mem_filter.mp (show u ∈ Finset.univ.filter (fun w ↦ r w u) by
          rw [hE]; exact mem_filter.mpr ⟨mem_univ u, huv⟩)).2⟩)
  have hinj : Function.Injective rank := fun u v huv ↦ by
    by_contra hne
    exact (htrich u v hne).elim (fun h ↦ ne_of_lt (hmono u v h) huv)
      (fun h ↦ ne_of_gt (hmono v u h) huv)
  refine ⟨(Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hinj)).symm, fun u v ↦ ?_⟩
  rw [Equiv.symm_symm]
  exact ⟨fun hlt ↦ (htrich u v (fun hE ↦ ne_of_lt hlt (by rw [hE]))).resolve_right
    (fun h ↦ lt_asymm hlt (hmono v u h)), hmono u v⟩

/-- Amaral's Exactness Converse: every binary feasible array `x` satisfying `IsAmaralFeasible x`
equals `betweennessIndicator π` for some layout permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_perm_betweennessIndicator_eq_of_isAmaralFeasible
    {x : Fin n → Fin n → Fin n → R} (hx : IsAmaralFeasible x) :
    ∃ π : Equiv.Perm (Fin n), ∀ i k j : Fin n,
      x i k j = betweennessIndicator (R := R) π i k j := by
  by_cases hn : n = 0; · subst hn; exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  obtain ⟨e, he⟩ := exists_endpoint_of_isAmaralFeasible (Nat.pos_of_ne_zero hn) hx
  let ltRel : Fin n → Fin n → Prop := fun u v ↦ (u = e ∧ v ≠ e) ∨ (u ≠ e ∧ v ≠ e ∧ x e u v = 1)
  have hrev0 : ∀ a b, a ≠ e → b ≠ e → x e a b = 1 → x a b e = 0 := fun a b hae hbe h1 ↦ by
    have hab : a ≠ b := fun hE ↦ by linarith [hx.degenerate_zero e a b (Or.inr (Or.inr hE))]
    rw [hx.symm]; linarith [hx.three_sum e a b hae.symm hbe.symm hab, he a b]
  have hirr : ∀ u, ¬ ltRel u u := by
    rintro u (⟨rfl, hne⟩ | ⟨_, _, h1⟩); · exact hne rfl
    · linarith [hx.degenerate_zero e u u (Or.inr (Or.inr rfl))]
  have htrich : ∀ u v, u ≠ v → ltRel u v ∨ ltRel v u := fun u v huv ↦ by
    by_cases hue : u = e; · exact Or.inl (Or.inl ⟨hue, fun hve ↦ huv (hue.trans hve.symm)⟩)
    by_cases hve : v = e; · exact Or.inr (Or.inl ⟨hve, hue⟩)
    have := hx.three_sum e u v (Ne.symm hue) (Ne.symm hve) huv
    rcases hx.binary e u v with h1 | h1
    · rcases hx.binary e v u with h2 | h2
      · linarith [he u v]
      · exact Or.inr (Or.inr ⟨hve, hue, h2⟩)
    · exact Or.inl (Or.inr ⟨hue, hve, h1⟩)
  have hasym : ∀ u v, ltRel u v → ¬ ltRel v u := by
    rintro u v (⟨rfl, hve⟩ | ⟨hue, hve, h1⟩) (⟨hve', _⟩ | ⟨_, he', h2⟩)
    · exact hve hve'
    · exact he' rfl
    · exact hve hve'
    · have h0 := hrev0 u v hue hve h1; rw [hx.symm] at h0; linarith
  have htrans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := fun a b c hab hbc ↦ by
    have hbe : b ≠ e := hab.elim And.right (fun h ↦ h.2.1)
    have hce : c ≠ e := hbc.elim And.right (fun h ↦ h.2.1)
    by_cases hae : a = e; · exact Or.inl ⟨hae, hce⟩
    have h1 : x e a b = 1 := hab.elim (fun h ↦ (hae h.1).elim) (fun h ↦ h.2.2)
    have h2 : x e b c = 1 := hbc.elim (fun h ↦ (hbe h.1).elim) (fun h ↦ h.2.2)
    have hab_ne : a ≠ b := fun hE ↦ by linarith [hx.degenerate_zero e a b (Or.inr (Or.inr hE))]
    have hbc_ne : b ≠ c := fun hE ↦ by linarith [hx.degenerate_zero e b c (Or.inr (Or.inr hE))]
    have hac_ne : a ≠ c := fun hE ↦ hasym a b hab (hE ▸ hbc)
    have habc1 := amaral_sameSide_oppSide hx hab_ne hbe.symm hbc_ne.symm (hrev0 a b hae hbe h1) h2
    have hcab0 : x c a b = 0 := by
      rw [hx.symm]; exact (other_two_zero_of_three_sum_eq_one
        (by linarith [hx.three_sum a b c hab_ne hac_ne hbc_ne])
        habc1 (hx.binary a c b) (hx.binary b a c)).2
    exact Or.inr ⟨hae, hce, by
      rw [hx.symm]; exact amaral_sameSide_oppSide hx hac_ne.symm hab_ne.symm (Ne.symm hae)
        hcab0 (by rw [hx.symm]; exact h1)⟩
  obtain ⟨π, hπ⟩ := exists_perm_of_strictTotalOrder ltRel hirr htrans htrich
  have hbet_one : ∀ i k j, ltRel i k → ltRel k j → x i k j = 1 := fun i k j hik hkj ↦ by
    have hke : k ≠ e := hik.elim And.right (fun h ↦ h.2.1)
    have hkj1 : x e k j = 1 := hkj.elim (fun h ↦ (hke h.1).elim) (fun h ↦ h.2.2)
    by_cases hie : i = e; · subst hie; exact hkj1
    exact amaral_sameSide_oppSide hx (fun hE ↦ hirr i (hE ▸ hik)) hke.symm
      (fun hE ↦ hirr k (hE.symm ▸ hkj))
      (hrev0 i k hie hke (hik.elim (fun h ↦ (hie h.1).elim) (fun h ↦ h.2.2))) hkj1
  have hbet_imp : ∀ i k j, IsFacilityBetween π i k j → x i k j = 1 := by
    rintro i k j (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hbet_one i k j ((hπ i k).mp h1) ((hπ k j).mp h2)
    · rw [hx.symm]; exact hbet_one j k i ((hπ j k).mp h1) ((hπ k i).mp h2)
  refine ⟨π, fun i k j ↦ ?_⟩
  by_cases hdeg : i = j ∨ k = i ∨ k = j
  · rw [hx.degenerate_zero i k j hdeg]; rcases hdeg with rfl | rfl | rfl <;> simp
  · push Not at hdeg; obtain ⟨hij, hki, hkj⟩ := hdeg
    by_cases hbet : IsFacilityBetween π i k j
    · simp only [betweennessIndicator_def, hbet, ↓reduceIte]; exact hbet_imp i k j hbet
    · simp only [betweennessIndicator_def, hbet, ↓reduceIte]
      have h3 := betweennessIndicator_three_sum_eq_one (R := R) π hij hki.symm hkj.symm
      simp only [betweennessIndicator_def, hbet, ↓reduceIte, zero_add] at h3
      have hor : x i j k = 1 ∨ x j i k = 1 := by
        by_cases h1 : IsFacilityBetween π i j k
        · exact Or.inl (hbet_imp i j k h1)
        · refine Or.inr (hbet_imp j i k ?_); by_contra h2; simp [h1, h2] at h3
      have := hx.three_sum i j k hij hki.symm hkj.symm
      rcases hor with _ | _ <;> rcases hx.binary i k j with _ | _ <;>
        rcases hx.binary i j k with _ | _ <;> rcases hx.binary j i k with _ | _ <;> linarith

/-- Converse exactness for ordered-index feasibility: every array satisfying
`IsOrderedBetweennessFeasible` agrees on all ordered triples (`i < j`, `k ∉ {i, j}`) with
`betweennessIndicator π` for some layout permutation `π`. -/
theorem exists_perm_betweennessIndicator_eq_of_isOrderedBetweennessFeasible
    {x : Fin n → Fin n → Fin n → R} (hx : IsOrderedBetweennessFeasible x) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j k : Fin n, i < j → k ≠ i → k ≠ j →
      x i k j = betweennessIndicator (R := R) π i k j := by
  obtain ⟨π, hπ⟩ := exists_perm_betweennessIndicator_eq_of_isAmaralFeasible
    (isAmaralFeasible_symmetrizeBetweenness hx)
  refine ⟨π, fun i j k hij hki hkj ↦ ?_⟩
  rw [← hπ i k j, symmetrizeBetweenness_of_ne x (ne_of_lt hij) hki hkj]; simp [hij]
end OrderedRingExactness

section UniquenessAndOptimality

private lemma perm_eq_of_isFacilityBetween_iff_of_zero_eq (hn : 0 < n)
    {π σ : Equiv.Perm (Fin n)}
    (h : ∀ i k j : Fin n, IsFacilityBetween π i k j ↔ IsFacilityBetween σ i k j)
    (h0 : σ ⟨0, hn⟩ = π ⟨0, hn⟩) : σ = π := by
  suffices hsymm : ∀ u : Fin n, σ.symm u = π.symm u by
    ext i; exact congrArg Fin.val (σ.symm.injective
      (by rw [Equiv.symm_apply_apply, hsymm (π i), Equiv.symm_apply_apply]))
  intro u
  by_cases hu : u = π ⟨0, hn⟩
  · rw [hu, ← h0, Equiv.symm_apply_apply, h0, Equiv.symm_apply_apply]
  · have hcnt : pairwiseBetweennessCount (betweennessIndicator (R := ℕ) π) (π ⟨0, hn⟩) u =
        pairwiseBetweennessCount (betweennessIndicator (R := ℕ) σ) (σ ⟨0, hn⟩) u := by
      simp only [pairwiseBetweennessCount_def, h0]
      exact sum_congr rfl fun k _ ↦ by simp only [betweennessIndicator_def, h]
    have := pairwiseBetweennessCount_first_add_two hn π hu
    have := pairwiseBetweennessCount_first_add_two hn σ (by rwa [h0])
    exact Fin.ext (by omega)

/-- Uniqueness up to layout reversal: two layouts induce the same betweenness indicator array
(over any type with `0`, `1`, and `1 ≠ 0`) iff they are equal or reversals of each other. -/
theorem betweennessIndicator_eq_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (π σ : Equiv.Perm (Fin n)) :
    (∀ i k j : Fin n,
      betweennessIndicator (R := R) π i k j = betweennessIndicator (R := R) σ i k j) ↔
      σ = π ∨ σ = reverseLayout π := by
  refine ⟨fun heq ↦ ?_, fun h i k j ↦ h.elim (fun h ↦ by rw [h])
    (fun h ↦ by rw [h, betweennessIndicator_reverseLayout])⟩
  have hiff : ∀ i k j, IsFacilityBetween π i k j ↔ IsFacilityBetween σ i k j := fun i k j ↦ by
    rw [← betweennessIndicator_eq_one_iff (R := R) π,
      ← betweennessIndicator_eq_one_iff (R := R) σ, heq i k j]
  by_cases h1 : n ≤ 1; · left; ext i; omega
  have hnpos : 0 < n := by omega
  have hend : σ ⟨0, hnpos⟩ = π ⟨0, hnpos⟩ ∨ σ ⟨0, hnpos⟩ = π ⟨n - 1, by omega⟩ := by
    by_contra hnot; push Not at hnot
    have hne0 : (π.symm (σ ⟨0, hnpos⟩)).val ≠ 0 := fun hv ↦
      hnot.1 (π.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hv))
    have hneLast : (π.symm (σ ⟨0, hnpos⟩)).val ≠ n - 1 := fun hv ↦
      hnot.2 (π.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext hv))
    have hbet : IsFacilityBetween π (π ⟨0, hnpos⟩) (σ ⟨0, hnpos⟩) (π ⟨n - 1, by omega⟩) := by
      rw [isFacilityBetween_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Or.inl ⟨Fin.lt_def.mpr (by dsimp only; omega),
        Fin.lt_def.mpr (by dsimp only; have := (π.symm (σ ⟨0, hnpos⟩)).isLt; omega)⟩
    have hbet' := (hiff _ _ _).mp hbet
    rw [isFacilityBetween_iff, Equiv.symm_apply_apply] at hbet'
    rcases hbet' with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt)
  rcases hend with h0 | hlast
  · exact Or.inl (perm_eq_of_isFacilityBetween_iff_of_zero_eq hnpos hiff h0)
  · refine Or.inr (perm_eq_of_isFacilityBetween_iff_of_zero_eq hnpos
      (fun i k j ↦ by rw [isFacilityBetween_reverseLayout]; exact hiff i k j) ?_)
    rw [reverseLayout_apply]; convert hlast using 2; ext; simp [Fin.val_rev]

/-- Exact MIP optimality lower bound: if `π₀` minimizes `facObj ℓ w`, then
`facObj ℓ w π₀ ≤ amaralMIPObj ℓ w x` for every ordered-index feasible array `x`. -/
theorem amaralMIPObj_opt_le_of_isOrderedBetweennessFeasible
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R) {π₀ : Equiv.Perm (Fin n)}
    (hopt : ∀ π : Equiv.Perm (Fin n), facObj ℓ w π₀ ≤ facObj ℓ w π)
    {x : Fin n → Fin n → Fin n → R} (hx : IsOrderedBetweennessFeasible x) :
    facObj ℓ w π₀ ≤ amaralMIPObj ℓ w x := by
  obtain ⟨π, hπ⟩ := exists_perm_betweennessIndicator_eq_of_isOrderedBetweennessFeasible hx
  have hobj : amaralMIPObj ℓ w x = amaralMIPObj ℓ w (betweennessIndicator (R := R) π) := by
    rw [amaralMIPObj_def, amaralMIPObj_def]; congr 1
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v hv ↦ congrArg _ (sum_congr rfl fun k hk ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [hπ u v k (by simpa using hv) hk.1 hk.2]
  rw [hobj, amaralMIPObj_betweennessIndicator_eq_facObj]; exact hopt π

/-- Exact equivalence of the optimal Amaral MIP value and the optimal SRFLP layout value. -/
theorem exists_isAmaralFeasible_min_eq_facObj_min
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ℓ : Fin n → R) (w : Fin n → Fin n → R) :
    ∃ (π₀ : Equiv.Perm (Fin n)) (x₀ : Fin n → Fin n → Fin n → R),
      IsAmaralFeasible x₀ ∧ (∀ π : Equiv.Perm (Fin n), facObj ℓ w π₀ ≤ facObj ℓ w π) ∧
      (∀ x : Fin n → Fin n → Fin n → R, IsAmaralFeasible x →
        amaralMIPObj ℓ w x₀ ≤ amaralMIPObj ℓ w x) ∧
      amaralMIPObj ℓ w x₀ = facObj ℓ w π₀ := by
  obtain ⟨π₀, _, hmin⟩ := exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Fin n))) (facObj ℓ w) ⟨Equiv.refl _, mem_univ _⟩
  have hopt : ∀ π : Equiv.Perm (Fin n), facObj ℓ w π₀ ≤ facObj ℓ w π := fun π ↦ hmin π (mem_univ π)
  refine ⟨π₀, betweennessIndicator (R := R) π₀, isAmaralFeasible_betweennessIndicator π₀,
    hopt, fun x hx ↦ ?_, amaralMIPObj_betweennessIndicator_eq_facObj ℓ w π₀⟩
  rw [amaralMIPObj_betweennessIndicator_eq_facObj]
  exact amaralMIPObj_opt_le_of_isOrderedBetweennessFeasible ℓ w hopt hx.isOrderedBetweennessFeasible
end UniquenessAndOptimality

end Exactness

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin (n + 4)` -/

section Witnesses

/-- Nontrivial positive witness on `Fin (n + 4)`: the identity layout indicator satisfies both
`IsAmaralFeasible` and `IsOrderedBetweennessFeasible` and attains both `1` and `0`. -/
private theorem betweenness_feasible_witness (n : ℕ) :
    let x := betweennessIndicator (R := ℚ) (Equiv.refl (Fin (n + 4)))
    IsAmaralFeasible x ∧ IsOrderedBetweennessFeasible x ∧
      x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 ∧
      x ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
  intro x
  refine ⟨isAmaralFeasible_betweennessIndicator (R := ℚ) _,
    isOrderedBetweennessFeasible_betweennessIndicator (R := ℚ) _, ?_, ?_⟩
  · rw [betweennessIndicator_eq_one_iff, isFacilityBetween_iff]
    exact Or.inl ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
  · rw [betweennessIndicator_eq_zero_iff, isFacilityBetween_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by simp [Fin.lt_def])

/-- Nontrivial negative witness on `Fin (n + 4)`: flipping a single symmetric entry `(0, 3, 1)`
of the identity betweenness indicator violates the third triangle inequality at `(0, 1, 2, 3)`,
hence fails both `IsOrderedBetweennessFeasible` and `IsAmaralFeasible`. -/
private theorem betweenness_infeasible_witness (n : ℕ) :
    let e0 : Fin (n + 4) := ⟨0, by omega⟩
    let e1 : Fin (n + 4) := ⟨1, by omega⟩
    let e3 : Fin (n + 4) := ⟨3, by omega⟩
    let x : Fin (n + 4) → Fin (n + 4) → Fin (n + 4) → ℚ := fun i k j ↦
      if (i = e0 ∧ k = e3 ∧ j = e1) ∨ (i = e1 ∧ k = e3 ∧ j = e0) then 1
      else betweennessIndicator (R := ℚ) (Equiv.refl (Fin (n + 4))) i k j
    ¬ IsOrderedBetweennessFeasible x ∧ ¬ IsAmaralFeasible x := by
  intro e0 e1 e3 x
  have hnotOrd : ¬ IsOrderedBetweennessFeasible x := fun hx ↦ by
    let e2 : Fin (n + 4) := ⟨2, by omega⟩
    have htri := hx.triangle_three e0 e1 e2 e3 (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega)) (by simp [e0, e3, Fin.ext_iff])
      (by simp [e1, e3, Fin.ext_iff]) (by simp [e2, e3, Fin.ext_iff])
    have h031 : x e0 e3 e1 = 1 := by simp [x]
    have hzero : ∀ a : Fin (n + 4), a.val < 2 → x a e3 e2 = 0 := fun a ha ↦ by
      have hne : ¬ ((a = e0 ∧ e3 = e3 ∧ e2 = e1) ∨ (a = e1 ∧ e3 = e3 ∧ e2 = e0)) := by
        rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> (have := congrArg Fin.val h; simp [e0, e1, e2] at this)
      dsimp only [x]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, betweennessIndicator_eq_zero_iff,
        isFacilityBetween_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
        (have := Fin.lt_def.mp h; simp only [Equiv.refl_symm, Equiv.refl_apply, e2, e3] at this
         omega)
    linarith [hzero e0 (by simp [e0]), hzero e1 (by simp [e1])]
  exact ⟨hnotOrd, fun hx ↦ hnotOrd hx.isOrderedBetweennessFeasible⟩

/-- Nontrivial fractional LP witness on `Fin (n + 3)`: setting every non-degenerate triple to
`1 / 3` yields a strictly fractional point in `IsBetweennessPolytope` that is not binary
(`¬ IsAmaralFeasible`). -/
private theorem betweenness_fractional_lp_witness (n : ℕ) :
    let x : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → ℚ := fun i k j ↦
      if i ≠ j ∧ k ≠ i ∧ k ≠ j then (1 : ℚ) / 3 else 0
    IsBetweennessPolytope x ∧ ¬ IsAmaralFeasible x := by
  intro x
  have hval : ∀ {a b c : Fin (n + 3)}, a ≠ c → b ≠ a → b ≠ c → x a b c = 1 / 3 :=
    fun hac hba hbc ↦ by simp [x, hac, hba, hbc]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i k j
      dsimp only [x]
      by_cases h : i ≠ j ∧ k ≠ i ∧ k ≠ j
      · have h' : j ≠ i ∧ k ≠ j ∧ k ≠ i := ⟨h.1.symm, h.2.2, h.2.1⟩
        simp [h, h']
      · have h' : ¬ (j ≠ i ∧ k ≠ j ∧ k ≠ i) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1.symm, h3, h2⟩
        simp [h, h']
    · intro i k j h
      dsimp only [x]
      have hnd : ¬ (i ≠ j ∧ k ≠ i ∧ k ≠ j) := by
        rintro ⟨h1, h2, h3⟩
        rcases h with rfl | rfl | rfl <;> contradiction
      simp [hnd]
    · intro i j k hij hik hjk
      rw [hval hij hik.symm hjk.symm, hval hik hij.symm hjk, hval hjk hij hik]; norm_num
    · intro i j k h hij hik hjk hi hj hk
      rw [hval hij hi hj, hval hik hi hk, hval hjk hj hk]; norm_num
    · intro i j k h hij hik hjk hi hj hk
      rw [hval hij hi hj, hval hik hi hk, hval hjk hj hk]; norm_num
    · intro i j k h hij hik hjk hi hj hk
      rw [hval hij hi hj, hval hik hi hk, hval hjk hj hk]; norm_num
    · intro i j k h hij hik hjk hi hj hk
      rw [hval hij hi hj, hval hik hi hk, hval hjk hj hk]; norm_num
    · intro i k j; dsimp only [x]; split_ifs <;> norm_num
    · intro i k j; dsimp only [x]; split_ifs <;> norm_num
  · intro hx
    have hbin := hx.binary ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    have h012 : x ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 / 3 :=
      hval (by simp) (by simp) (by simp)
    rw [h012] at hbin
    rcases hbin with h | h <;> norm_num at h

end Witnesses

end PaperLib.FacilityLayout
