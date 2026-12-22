module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Strand Pairs and Elementary Lawrence–Krammer–Bigelow Operators

This module defines the strictly ordered strand pairs `TauCeti.BraidGroup.StrandPair n` of
cardinality `Nat.choose n 2` together with their natural embeddings, reversal involution, and
permutation action, and constructs the seven-case elementary Lawrence–Krammer–Bigelow (LKB)
basis operators `TauCeti.BraidGroup.krammerVec` and matrices `TauCeti.BraidGroup.krammerMatrix`
over arbitrary commutative rings.

## Main declarations

- `TauCeti.BraidGroup.StrandPair`, `TauCeti.BraidGroup.adjPair`,
  `TauCeti.BraidGroup.StrandPair.castSucc`, `TauCeti.BraidGroup.StrandPair.succ`,
  `TauCeti.BraidGroup.StrandPair.rev`, `TauCeti.BraidGroup.StrandPair.permAct`,
  `TauCeti.BraidGroup.strandPairEquivPowersetCardTwo`, `TauCeti.BraidGroup.card_strandPair`:
  strictly ordered strand pairs, strand-inclusion/shift maps, reversal involution, permutation
  action, and cardinality `Nat.choose n 2`.
- `TauCeti.BraidGroup.krammerVec`, `TauCeti.BraidGroup.krammerMatrix`,
  `TauCeti.BraidGroup.krammerMatrix_mulVec_single`:
  the seven-case elementary LKB operators and matrices over arbitrary commutative rings.

## References

* Valeriy G. Bardakov, Nafaa Chbili, Tatyana A. Kozlovskaya, *Extensions of braid group
  representations to the monoid of singular braids*, arXiv:2403.00516 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti.BraidGroup

/-! ### 1. Strictly Ordered Strand Pairs -/

section StrandPair

/-- Strictly ordered strand pairs `(j, k)` (`0 ≤ j < k < n`), indexing the standard basis of the
Lawrence–Krammer–Bigelow module of `BraidGroup n`. -/
abbrev StrandPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- There are no ordered strand pairs on `0` strands. -/
instance instIsEmptyStrandPairZero : IsEmpty (StrandPair 0) := ⟨fun p ↦ p.val.1.elim0⟩

/-- There are no ordered strand pairs on `1` strand. -/
instance instIsEmptyStrandPairOne : IsEmpty (StrandPair 1) :=
  ⟨fun p ↦ by have := p.val.1.isLt; have := p.val.2.isLt; have : (p.val.1 : ℕ) < p.val.2 :=
    p.property; omega⟩

/-- On at most `1` strand, `StrandPair n` is empty. -/
theorem isEmpty_strandPair_of_le_one {n : ℕ} (hn : n ≤ 1) : IsEmpty (StrandPair n) :=
  ⟨fun p ↦ by have := p.val.1.isLt; have := p.val.2.isLt; have : (p.val.1 : ℕ) < p.val.2 :=
    p.property; omega⟩

/-- Extensionality for `StrandPair n` by its two `Fin n` coordinates. -/
@[ext]
theorem StrandPair.ext {n : ℕ} {p q : StrandPair n} (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 =
    q.val.2) :
    p = q := Subtype.ext (Prod.ext h₁ h₂)

/-- Explicit constructor for `StrandPair n` from `j < k` in `Fin n`. -/
def StrandPair.mk' {n : ℕ} (j k : Fin n) (h : j < k) : StrandPair n := ⟨(j, k), h⟩

/-- Definitional unfolding of `StrandPair.mk'`. -/
theorem StrandPair.mk'_def {n : ℕ} (j k : Fin n) (h : j < k) :
    StrandPair.mk' j k h = ⟨(j, k), h⟩ := (rfl)

/-- First coordinate of `StrandPair.mk' j k h`. -/
@[simp, grind =]
theorem StrandPair.mk'_fst {n : ℕ} (j k : Fin n) (h : j < k) :
    (StrandPair.mk' j k h).val.1 = j := (rfl)

/-- Second coordinate of `StrandPair.mk' j k h`. -/
@[simp, grind =]
theorem StrandPair.mk'_snd {n : ℕ} (j k : Fin n) (h : j < k) :
    (StrandPair.mk' j k h).val.2 = k := (rfl)

/-- For every crossing index `i : Fin (n - 1)`, `strand i < strandSucc i`. -/
theorem strand_lt_strandSucc {n : ℕ} (i : Fin (n - 1)) : strand i < strandSucc i := by
  simp [Fin.lt_def]

/-- The adjacent strand pair `(i, i + 1)` crossed by the elementary braid `sigma i`. -/
def adjPair {n : ℕ} (i : Fin (n - 1)) : StrandPair n :=
  StrandPair.mk' (strand i) (strandSucc i) (strand_lt_strandSucc i)

/-- Definitional unfolding of `adjPair`. -/
theorem adjPair_def {n : ℕ} (i : Fin (n - 1)) :
    adjPair i = StrandPair.mk' (strand i) (strandSucc i) (strand_lt_strandSucc i) := (rfl)

/-- First coordinate of `adjPair i` is `strand i`. -/
@[simp, grind =]
theorem adjPair_fst {n : ℕ} (i : Fin (n - 1)) : (adjPair i).val.1 = strand i := (rfl)

/-- Second coordinate of `adjPair i` is `strandSucc i`. -/
@[simp, grind =]
theorem adjPair_snd {n : ℕ} (i : Fin (n - 1)) : (adjPair i).val.2 = strandSucc i := (rfl)

/-- Inclusion of `StrandPair n` into `StrandPair (n + 1)` on the first `n` strands via
`Fin.castSucc`. -/
def StrandPair.castSucc {n : ℕ} (p : StrandPair n) : StrandPair (n + 1) :=
  StrandPair.mk' p.val.1.castSucc p.val.2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr p.property)

/-- Definitional unfolding of `StrandPair.castSucc`. -/
theorem StrandPair.castSucc_def {n : ℕ} (p : StrandPair n) :
    p.castSucc =
      StrandPair.mk' p.val.1.castSucc p.val.2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr p.property)
        := (rfl)

/-- First coordinate of `p.castSucc`. -/
@[simp, grind =]
theorem StrandPair.castSucc_fst {n : ℕ} (p : StrandPair n) :
    p.castSucc.val.1 = p.val.1.castSucc := (rfl)

/-- Second coordinate of `p.castSucc`. -/
@[simp, grind =]
theorem StrandPair.castSucc_snd {n : ℕ} (p : StrandPair n) :
    p.castSucc.val.2 = p.val.2.castSucc := (rfl)

/-- `StrandPair.castSucc` is injective. -/
theorem StrandPair.castSucc_injective {n : ℕ} :
    Function.Injective (StrandPair.castSucc (n := n)) := fun _ _ h ↦
  StrandPair.ext (Fin.castSucc_inj.mp (congrArg (fun r : StrandPair (n + 1) ↦ r.val.1) h))
    (Fin.castSucc_inj.mp (congrArg (fun r : StrandPair (n + 1) ↦ r.val.2) h))

/-- Upper shift `StrandPair n → StrandPair (n + 1)` sending `(j, k)` to `(j + 1, k + 1)` via
`Fin.succ`. -/
def StrandPair.succ {n : ℕ} (p : StrandPair n) : StrandPair (n + 1) :=
  StrandPair.mk' p.val.1.succ p.val.2.succ (Fin.succ_lt_succ_iff.mpr p.property)

/-- Definitional unfolding of `StrandPair.succ`. -/
theorem StrandPair.succ_def {n : ℕ} (p : StrandPair n) :
    p.succ = StrandPair.mk' p.val.1.succ p.val.2.succ (Fin.succ_lt_succ_iff.mpr p.property) := (rfl)

/-- First coordinate of `p.succ`. -/
@[simp, grind =]
theorem StrandPair.succ_fst {n : ℕ} (p : StrandPair n) : p.succ.val.1 = p.val.1.succ := (rfl)

/-- Second coordinate of `p.succ`. -/
@[simp, grind =]
theorem StrandPair.succ_snd {n : ℕ} (p : StrandPair n) : p.succ.val.2 = p.val.2.succ := (rfl)

/-- `StrandPair.succ` is injective. -/
theorem StrandPair.succ_injective {n : ℕ} :
    Function.Injective (StrandPair.succ (n := n)) := fun _ _ h ↦
  StrandPair.ext (Fin.succ_inj.mp (congrArg (fun r : StrandPair (n + 1) ↦ r.val.1) h))
    (Fin.succ_inj.mp (congrArg (fun r : StrandPair (n + 1) ↦ r.val.2) h))

/-- Order-reversing involution `(j, k) ↦ (n - 1 - k, n - 1 - j)` on `StrandPair n`. -/
def StrandPair.rev {n : ℕ} : StrandPair n ≃ StrandPair n where
  toFun p := StrandPair.mk' p.val.2.rev p.val.1.rev (Fin.rev_lt_rev.mpr p.property)
  invFun p := StrandPair.mk' p.val.2.rev p.val.1.rev (Fin.rev_lt_rev.mpr p.property)
  left_inv p := StrandPair.ext (Fin.rev_rev p.val.1) (Fin.rev_rev p.val.2)
  right_inv p := StrandPair.ext (Fin.rev_rev p.val.1) (Fin.rev_rev p.val.2)

/-- First coordinate of `StrandPair.rev p`. -/
@[simp, grind =]
theorem StrandPair.rev_fst {n : ℕ} (p : StrandPair n) :
    (StrandPair.rev p).val.1 = p.val.2.rev := (rfl)

/-- Second coordinate of `StrandPair.rev p`. -/
@[simp, grind =]
theorem StrandPair.rev_snd {n : ℕ} (p : StrandPair n) :
    (StrandPair.rev p).val.2 = p.val.1.rev := (rfl)

/-- `StrandPair.rev` is self-inverse as an equivalence. -/
@[simp, grind =]
theorem StrandPair.rev_symm {n : ℕ} : (StrandPair.rev (n := n)).symm = StrandPair.rev := (rfl)

/-- Applying `StrandPair.rev` twice returns the original strand pair. -/
@[simp, grind =]
theorem StrandPair.rev_rev {n : ℕ} (p : StrandPair n) : StrandPair.rev (StrandPair.rev p) = p :=
  StrandPair.ext (Fin.rev_rev _) (Fin.rev_rev _)

/-- `StrandPair.rev` is involutive. -/
theorem StrandPair.rev_involutive {n : ℕ} : Function.Involutive (StrandPair.rev (n := n)) :=
  StrandPair.rev_rev

/-- Action of a strand permutation `σ : Equiv.Perm (Fin n)` on `StrandPair n`, sending `(j, k)` to
`(min (σ j) (σ k), max (σ j) (σ k))`. -/
def StrandPair.permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) : StrandPair n ≃ StrandPair n where
  toFun p := StrandPair.mk' (min (σ p.val.1) (σ p.val.2)) (max (σ p.val.1) (σ p.val.2))
    (min_lt_max.mpr (σ.injective.ne p.property.ne))
  invFun p := StrandPair.mk' (min (σ⁻¹ p.val.1) (σ⁻¹ p.val.2)) (max (σ⁻¹ p.val.1) (σ⁻¹ p.val.2))
    (min_lt_max.mpr (σ⁻¹.injective.ne p.property.ne))
  left_inv p := by
    rcases le_total (σ p.val.1) (σ p.val.2) with h | h
    · exact StrandPair.ext (by simp [min_eq_left h, max_eq_right h, min_eq_left p.property.le])
        (by simp [min_eq_left h, max_eq_right h, max_eq_right p.property.le])
    · exact StrandPair.ext (by simp [min_eq_right h, max_eq_left h, min_comm,
      min_eq_left p.property.le])
        (by simp [min_eq_right h, max_eq_left h, max_comm, max_eq_right p.property.le])
  right_inv p := by
    rcases le_total (σ.symm p.val.1) (σ.symm p.val.2) with h | h
    · exact StrandPair.ext (by simp [min_eq_left h, max_eq_right h, min_eq_left p.property.le])
        (by simp [min_eq_left h, max_eq_right h, max_eq_right p.property.le])
    · exact StrandPair.ext (by simp [min_eq_right h, max_eq_left h, min_comm,
      min_eq_left p.property.le])
        (by simp [min_eq_right h, max_eq_left h, max_comm, max_eq_right p.property.le])

/-- Definitional unfolding of `StrandPair.permAct σ p`. -/
theorem StrandPair.permAct_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : StrandPair n) :
    StrandPair.permAct σ p =
      StrandPair.mk' (min (σ p.val.1) (σ p.val.2)) (max (σ p.val.1) (σ p.val.2))
        (min_lt_max.mpr (σ.injective.ne p.property.ne)) := (rfl)

/-- First coordinate of `StrandPair.permAct σ p`. -/
@[simp, grind =]
theorem StrandPair.permAct_fst {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : StrandPair n) :
    (StrandPair.permAct σ p).val.1 = min (σ p.val.1) (σ p.val.2) := (rfl)

/-- Second coordinate of `StrandPair.permAct σ p`. -/
@[simp, grind =]
theorem StrandPair.permAct_snd {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : StrandPair n) :
    (StrandPair.permAct σ p).val.2 = max (σ p.val.1) (σ p.val.2) := (rfl)

/-- The identity permutation acts trivially on `StrandPair n`. -/
@[simp, grind =]
theorem StrandPair.permAct_one {n : ℕ} :
    StrandPair.permAct (1 : Equiv.Perm (Fin n)) = Equiv.refl (StrandPair n) :=
  Equiv.ext fun p ↦ StrandPair.ext (min_eq_left p.property.le) (max_eq_right p.property.le)

/-- Multiplicativity of `StrandPair.permAct` on elements `p : StrandPair n`. -/
@[simp, grind =]
theorem StrandPair.permAct_mul_apply {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : StrandPair n) :
    StrandPair.permAct (σ * τ) p = StrandPair.permAct σ (StrandPair.permAct τ p) :=
  by
  rcases le_total (τ p.val.1) (τ p.val.2) with h | h
  · refine StrandPair.ext ?_ ?_ <;> simp [min_eq_left h, max_eq_right h]
  · refine StrandPair.ext ?_ ?_
    · simp [min_eq_right h, max_eq_left h, min_comm]
    · simp [min_eq_right h, max_eq_left h, max_comm]

/-- Composition law for `StrandPair.permAct` as equivalences on `StrandPair n`. -/
theorem StrandPair.permAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    StrandPair.permAct (σ * τ) = (StrandPair.permAct τ).trans (StrandPair.permAct σ) :=
  Equiv.ext (StrandPair.permAct_mul_apply σ τ)

/-- Inverse equivalence of `StrandPair.permAct σ` is `StrandPair.permAct σ⁻¹`. -/
@[simp, grind =]
theorem StrandPair.permAct_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (StrandPair.permAct σ).symm = StrandPair.permAct σ⁻¹ := (rfl)

/-- Bijection between `StrandPair n` and `2`-element subsets of `Fin n`. -/
def strandPairEquivPowersetCardTwo (n : ℕ) :
    StrandPair n ≃ ↑(Finset.powersetCard 2 (Finset.univ : Finset (Fin n))) where
  toFun p := ⟨{p.val.1, p.val.2},
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.property.ne⟩⟩
  invFun s := by
    have hcard : s.val.card = 2 := (Finset.mem_powersetCard.mp s.property).2
    have hne : s.val.Nonempty := Finset.card_pos.mp (by omega)
    refine StrandPair.mk' (s.val.min' hne) (s.val.max' hne) ?_
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hcard
    exact lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ _)) fun heq ↦ hxy <| by
      have hx : x ∈ s.val := hs ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ s.val := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact le_antisymm (le_trans (Finset.le_max' _ x hx) (heq ▸ Finset.min'_le _ y hy))
        (le_trans (Finset.le_max' _ y hy) (heq ▸ Finset.min'_le _ x hx))
  left_inv p := StrandPair.ext (by simp [min_eq_left p.property.le])
    (by simp [max_eq_right p.property.le])
  right_inv s := by
    apply Subtype.ext
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · simp [hs, min_eq_left hlt.le, max_eq_right hlt.le]
    · simp_rw [hs, Finset.pair_comm x y]
      simp [min_eq_left hgt.le, max_eq_right hgt.le]

/-- `StrandPair n` has cardinality `Nat.choose n 2`. -/
@[simp, grind =]
theorem card_strandPair (n : ℕ) : Fintype.card (StrandPair n) = Nat.choose n 2 := by
  rw [Fintype.card_congr (strandPairEquivPowersetCardTwo n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end StrandPair

/-! ### 2. Elementary Lawrence–Krammer–Bigelow Operators and Matrices -/

section ElementaryMatrices

variable {R : Type*} [CommRing R] {n : ℕ}

/-- If `p : StrandPair n` has `p.1.1 = strand i` and `p.1.2 ≠ strandSucc i`, then
`strandSucc i < p.1.2`. -/
theorem strandSucc_lt_snd_of_fst_eq {n : ℕ} {i : Fin (n - 1)} {p : StrandPair n}
    (hjeq : p.val.1 = strand i) (hkeq : p.val.2 ≠ strandSucc i) : strandSucc i < p.val.2 := by
  have hlt : (p.val.1 : ℕ) < (p.val.2 : ℕ) := p.property
  have hjv : (p.val.1 : ℕ) = i := (congrArg Fin.val hjeq).trans (val_strand i)
  have hkv : (p.val.2 : ℕ) ≠ (i : ℕ) + 1 := fun h ↦
    hkeq (Fin.ext (h.trans (val_strandSucc i).symm))
  rw [Fin.lt_def, val_strandSucc]; omega

/-- Action of the `i`-th elementary Lawrence–Krammer–Bigelow operator `K_i(q, t)` on the basis
vector indexed by `p = (j, k) : StrandPair n`, defined across the seven disjoint relative-position
cases of `{j, k}` and `{i, i + 1}`. -/
def krammerVec (q t : R) (i : Fin (n - 1)) (p : StrandPair n) : StrandPair n → R :=
  if hji : p.val.1 < strand i then
    if p.val.2 < strand i then Pi.single p 1
    else if p.val.2 = strand i then
      (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' p.val.1 (strandSucc i) (hji.trans (strand_lt_strandSucc i))) 1
    else if p.val.2 = strandSucc i then
      Pi.single (StrandPair.mk' p.val.1 (strand i) hji) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1
    else Pi.single p 1 + (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1
  else if hjeq : p.val.1 = strand i then
    if hkeq : p.val.2 = strandSucc i then (t * q ^ 2) • Pi.single (adjPair i) 1
    else
      Pi.single (StrandPair.mk' (strandSucc i) p.val.2 (strandSucc_lt_snd_of_fst_eq hjeq hkeq)) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1
  else if hjeq' : p.val.1 = strandSucc i then
    q • Pi.single (StrandPair.mk' (strand i) p.val.2
        ((strand_lt_strandSucc i).trans (hjeq' ▸ p.property))) 1 + (1 - q) • Pi.single p 1
  else Pi.single p 1

/-- Definitional unfolding of `krammerVec`. -/
theorem krammerVec_def (q t : R) (i : Fin (n - 1)) (p : StrandPair n) :
    krammerVec q t i p =
      if hji : p.val.1 < strand i then
        if p.val.2 < strand i then Pi.single p 1
        else if p.val.2 = strand i then
          (1 - q) • Pi.single p 1 +
            q • Pi.single
              (StrandPair.mk' p.val.1 (strandSucc i) (hji.trans (strand_lt_strandSucc i))) 1
        else if p.val.2 = strandSucc i then
          Pi.single (StrandPair.mk' p.val.1 (strand i) hji) 1 +
            (t * q * (q - 1)) • Pi.single (adjPair i) 1
        else Pi.single p 1 + (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1
      else if hjeq : p.val.1 = strand i then
        if hkeq : p.val.2 = strandSucc i then (t * q ^ 2) • Pi.single (adjPair i) 1
        else
          Pi.single (StrandPair.mk' (strandSucc i) p.val.2
            (strandSucc_lt_snd_of_fst_eq hjeq hkeq)) 1 +
            (t * q * (q - 1)) • Pi.single (adjPair i) 1
      else if hjeq' : p.val.1 = strandSucc i then
        q • Pi.single (StrandPair.mk' (strand i) p.val.2
            ((strand_lt_strandSucc i).trans (hjeq' ▸ p.property))) 1 + (1 - q) • Pi.single p 1
      else Pi.single p 1 := (rfl)

/-- Disjointness case (`k < i` or `i + 1 < j`): `krammerVec q t i p = Pi.single p 1`. -/
@[simp, grind =]
theorem krammerVec_of_disjoint (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.val.2 < strand i ∨ strandSucc i < p.val.1) :
    krammerVec q t i p = Pi.single p 1 := by
  rw [krammerVec_def]
  rcases h with hk | hj
  · rw [dite_eq_left (p.property.trans hk), ite_eq_left hk]
  · rw [dite_eq_right (not_lt.mpr ((strand_lt_strandSucc i).trans hj).le),
      dite_eq_right (((strand_lt_strandSucc i).trans hj).ne'), dite_eq_right hj.ne']

/-- Adjacent pair case (`j = i`, `k = i + 1`): `krammerVec q t i (adjPair i)` scales
`Pi.single (adjPair i) 1` by `t * q ^ 2`. -/
@[simp, grind =]
theorem krammerVec_adjPair (q t : R) (i : Fin (n - 1)) :
    krammerVec q t i (adjPair i) = (t * q ^ 2) • Pi.single (adjPair i) 1 := by
  rw [krammerVec_def, dite_eq_right (by rw [adjPair_fst]; exact lt_irrefl _),
    dite_eq_left (adjPair_fst i), dite_eq_left (adjPair_snd i)]

/-- Left-touching lower strand case (`j < i`, `k = i`): `krammerVec q t i p` equals
`(1 - q) • Pi.single p 1 + q • Pi.single (j, i + 1) 1`. -/
@[simp, grind =]
theorem krammerVec_of_lt_eq_strand (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.val.2 = strand i) :
    krammerVec q t i p =
      (1 - q) • Pi.single p 1 +
        q • Pi.single
          (StrandPair.mk' p.val.1 (strandSucc i)
            ((h ▸ p.property).trans (strand_lt_strandSucc i))) 1 := by
  rw [krammerVec_def, dite_eq_left (h ▸ p.property), ite_eq_right (by rw [h]; exact lt_irrefl _),
    ite_eq_left h]

/-- Left-touching upper strand case (`j < i`, `k = i + 1`): `krammerVec q t i p` equals
`Pi.single (j, i) 1 + (t * q * (q - 1)) • Pi.single (adjPair i) 1`. -/
@[simp, grind =]
theorem krammerVec_of_lt_eq_strandSucc (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.val.1 < strand i) (h₂ : p.val.2 = strandSucc i) :
    krammerVec q t i p =
      Pi.single (StrandPair.mk' p.val.1 (strand i) h₁) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 := by
  rw [krammerVec_def, dite_eq_left h₁,
    ite_eq_right (by rw [h₂]; exact not_lt.mpr (strand_lt_strandSucc i).le),
    ite_eq_right (by rw [h₂]; exact (strand_ne_strandSucc i).symm), ite_eq_left h₂]

/-- Right-touching lower strand case (`j = i`, `i + 1 < k`): `krammerVec q t i p` equals
`Pi.single (i + 1, k) 1 + (t * q * (q - 1)) • Pi.single (adjPair i) 1`. -/
@[simp, grind =]
theorem krammerVec_of_eq_strand_lt (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.val.1 = strand i) (h₂ : strandSucc i < p.val.2) :
    krammerVec q t i p =
      Pi.single (StrandPair.mk' (strandSucc i) p.val.2 h₂) 1 +
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 := by
  rw [krammerVec_def, dite_eq_right (by rw [h₁]; exact lt_irrefl _), dite_eq_left h₁,
    dite_eq_right h₂.ne']

/-- Right-touching upper strand case (`j = i + 1`, `i + 1 < k`): `krammerVec q t i p` equals
`q • Pi.single (i, k) 1 + (1 - q) • Pi.single p 1`. -/
@[simp, grind =]
theorem krammerVec_of_eq_strandSucc_lt (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.val.1 = strandSucc i) :
    krammerVec q t i p =
      q • Pi.single
          (StrandPair.mk' (strand i) p.val.2 ((strand_lt_strandSucc i).trans (h ▸ p.property))) 1 +
        (1 - q) • Pi.single p 1 := by
  rw [krammerVec_def, dite_eq_right (by rw [h]; exact not_lt.mpr (strand_lt_strandSucc i).le),
    dite_eq_right (by rw [h]; exact (strand_ne_strandSucc i).symm), dite_eq_left h]

/-- Straddling case (`j < i` and `i + 1 < k`): `krammerVec q t i p` equals
`Pi.single p 1 + (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1`. -/
@[simp, grind =]
theorem krammerVec_of_straddle (q t : R) (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.val.1 < strand i) (h₂ : strandSucc i < p.val.2) :
    krammerVec q t i p = Pi.single p 1 + (t * (q - 1) ^ 2) • Pi.single (adjPair i) 1 := by
  rw [krammerVec_def, dite_eq_left h₁,
    ite_eq_right (not_lt.mpr ((strand_lt_strandSucc i).trans h₂).le),
    ite_eq_right (((strand_lt_strandSucc i).trans h₂).ne'), ite_eq_right h₂.ne']

/-- Matrix of the `i`-th elementary Lawrence–Krammer–Bigelow operator `K_i(q, t)` in the standard
`StrandPair n` basis (whose `p`-th column is `krammerVec q t i p`). -/
def krammerMatrix (q t : R) (i : Fin (n - 1)) : Matrix (StrandPair n) (StrandPair n) R :=
  Matrix.of fun r p ↦ krammerVec q t i p r

/-- Definitional unfolding of `krammerMatrix`. -/
theorem krammerMatrix_def (q t : R) (i : Fin (n - 1)) :
    krammerMatrix q t i = Matrix.of fun r p ↦ krammerVec q t i p r := (rfl)

/-- Entrywise evaluation of `krammerMatrix q t i`. -/
@[simp, grind =]
theorem krammerMatrix_apply (q t : R) (i : Fin (n - 1)) (r p : StrandPair n) :
    krammerMatrix q t i r p = krammerVec q t i p r := (rfl)

/-- Column `p` of `krammerMatrix q t i` is `krammerVec q t i p`. -/
@[simp, grind =]
theorem col_krammerMatrix (q t : R) (i : Fin (n - 1)) (p : StrandPair n) :
    (krammerMatrix q t i).col p = krammerVec q t i p := (rfl)

/-- Matrix-vector action of `krammerMatrix q t i` on the standard basis vector `Pi.single p 1`. -/
@[grind =]
theorem krammerMatrix_mulVec_single (q t : R) (i : Fin (n - 1)) (p : StrandPair n) :
    krammerMatrix q t i *ᵥ Pi.single p 1 = krammerVec q t i p := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, krammerMatrix_apply]

end ElementaryMatrices

end TauCeti.BraidGroup
