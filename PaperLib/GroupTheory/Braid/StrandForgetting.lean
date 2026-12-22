module

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness
public import PaperLib.KnotTheory.BraidWord.StrandPerm

import Mathlib.Tactic.Group

/-!
# Strand-Forgetting Homomorphisms and Linking Numbers on Pure Braids

This module develops strand-forgetting homomorphisms and pairwise linking numbers on the classical
pure braid group `TauCeti.BraidGroup.pureSubgroup n`:

1. **Strand-forgetting homomorphisms**: the last-strand deletion homomorphism
   `TauCeti.BraidGroup.deleteLastHom`, arbitrary single-strand deletion
   `TauCeti.BraidGroup.deleteStrandHom`, and the functorial strand-forgetting homomorphism
   `TauCeti.BraidGroup.forgetStrandsHom` along any order-preserving embedding
   `f : Fin m ↪o Fin n`, together with exact evaluations on the Markov–Artin generators
   `pureBraidGen i j hij`.
2. **Pairwise linking numbers and unlinked pure braids**: the additive invariant
   `TauCeti.BraidGroup.linkingNumber` extracted from the Artin exponent sum on 2-strand
   subbraids, and the pairwise-unlinked predicate `TauCeti.BraidGroup.IsUnlinked`.

## Main declarations

* `TauCeti.BraidGroup.deleteLastHom`, `TauCeti.BraidGroup.pureConjAut`,
  `TauCeti.BraidGroup.deleteStrandHom`, `TauCeti.BraidGroup.forgetStrandsHom`,
  `TauCeti.BraidGroup.forgetStrandsHom_refl`, `TauCeti.BraidGroup.forgetStrandsHom_trans`,
  `TauCeti.BraidGroup.forgetStrandsHom_pureBraidGen`:
  strand-forgetting homomorphisms on `pureSubgroup n`.
* `TauCeti.BraidGroup.pairOrderEmb`, `TauCeti.BraidGroup.linkingNumber`,
  `TauCeti.BraidGroup.two_mul_linkingNumber_eq_exponentSum`,
  `TauCeti.BraidGroup.linkingNumber_one`, `TauCeti.BraidGroup.linkingNumber_mul`,
  `TauCeti.BraidGroup.linkingNumber_inv`, `TauCeti.BraidGroup.linkingNumber_pureBraidGen`,
  `TauCeti.BraidGroup.linkingNumber_sigma_sq`, `TauCeti.BraidGroup.IsUnlinked`,
  `TauCeti.BraidGroup.isUnlinked_one`, `TauCeti.BraidGroup.IsUnlinked.mul`,
  `TauCeti.BraidGroup.IsUnlinked.inv`, `TauCeti.BraidGroup.IsUnlinked.forgetStrandsHom`:
  pairwise linking numbers and unlinked pure braids.

## References

* Maxim Arnold, Christian Kondor, *Topological invariants of sorting networks*, arXiv:2104.12715
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.BraidGroup

/-! ### 1. Strand-Forgetting Homomorphisms on `pureSubgroup n` -/

section StrandForgetting

/-- Last-strand deletion homomorphism `pureSubgroup (n + 1) →* pureSubgroup n` given by the
right projection of the Markov–Artin pure braid combing isomorphism `pureBraidCombingEquiv n`. -/
noncomputable def deleteLastHom (n : ℕ) : pureSubgroup (n + 1) →* pureSubgroup n :=
  (SemidirectProduct.rightHom).comp (pureBraidCombingEquiv n).symm.toMonoidHom

/-- Definitional formula for `deleteLastHom n`. -/
theorem deleteLastHom_def (n : ℕ) :
    deleteLastHom n =
      (SemidirectProduct.rightHom).comp (pureBraidCombingEquiv n).symm.toMonoidHom :=
  (rfl)

/-- Characterization of `deleteLastHom n p = q`: `p.1` factors as
`pureLastHom n u * castSuccHom n q.1` for some `u : FreeGroup (Fin n)`. -/
theorem deleteLastHom_eq_iff {n : ℕ} (p : pureSubgroup (n + 1)) (q : pureSubgroup n) :
    deleteLastHom n p = q ↔
        ∃ u : FreeGroup (Fin n), p.val = pureLastHom n u * castSuccHom n q.val := by
  constructor
  · intro hq
    refine ⟨((pureBraidCombingEquiv n).symm p).left, ?_⟩
    have hcomb := pureBraidCombingEquiv_symm_left_mul_right p
    have hr : ((pureBraidCombingEquiv n).symm p).right = q := hq
    rw [hr] at hcomb
    exact hcomb.symm
  · rintro ⟨u, hu⟩
    have hp : p = pureBraidCombingEquiv n ⟨u, q⟩ :=
      Subtype.ext (hu.trans (coe_pureBraidCombingEquiv_apply ⟨u, q⟩).symm)
    rw [deleteLastHom_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hp,
      MulEquiv.symm_apply_apply]
    rfl

/-- `deleteLastHom n` annihilates every last-strand combing element `pureLastHom n u`. -/
@[simp, grind =]
theorem deleteLastHom_pureLastHom (n : ℕ) (u : FreeGroup (Fin n)) :
    deleteLastHom n ⟨pureLastHom n u, pureLastHom_mem_pureSubgroup u⟩ = 1 := by
  rw [deleteLastHom_eq_iff]
  exact ⟨u, by simp⟩

/-- `deleteLastHom n` is a left inverse to `castSuccHom n` on `pureSubgroup n`. -/
@[simp, grind =]
theorem deleteLastHom_castSuccHom (n : ℕ) (q : pureSubgroup n) :
    deleteLastHom n ⟨castSuccHom n q.val,
        (mem_pureSubgroup_castSuccHom_iff q.val).mpr q.property⟩ = q := by
  rw [deleteLastHom_eq_iff]
  exact ⟨1, by simp⟩

/-- Inner conjugation automorphism of `pureSubgroup n` induced by an ambient braid
`g : BraidGroup n`. -/
def pureConjAut {n : ℕ} (g : BraidGroup n) : pureSubgroup n ≃* pureSubgroup n where
  toFun p := ⟨g * p.val * g⁻¹, (inferInstance : (pureSubgroup n).Normal).conj_mem _ p.property g⟩
  invFun p := ⟨g⁻¹ * p.val * g, by
    simpa using (inferInstance : (pureSubgroup n).Normal).conj_mem _ p.property g⁻¹⟩
  left_inv p := Subtype.ext (by group)
  right_inv p := Subtype.ext (by group)
  map_mul' p q := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp, grind =]
theorem coe_pureConjAut_apply {n : ℕ} (g : BraidGroup n) (p : pureSubgroup n) :
    (pureConjAut g p : BraidGroup n) = g * p.val * g⁻¹ :=
  (rfl)

private def downSweep (n k : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | l + 1 =>
    if h : k + l < n - 1 then
      sigma ⟨k + l, h⟩ * downSweep n k l
    else
      1

@[simp]
private lemma downSweep_zero (n k : ℕ) : downSweep n k 0 = 1 := rfl

private lemma downSweep_succ_right (n k l : ℕ) (h : k + l < n - 1) :
    downSweep n k (l + 1) = sigma ⟨k + l, h⟩ * downSweep n k l := by
  rw [downSweep, dite_eq_left h]

private lemma downSweep_succ_left (n k l : ℕ) (h : k + l < n - 1) :
    downSweep n k (l + 1) = downSweep n (k + 1) l * sigma ⟨k, by omega⟩ := by
  induction l with
  | zero =>
    rw [downSweep_succ_right n k 0 h, downSweep_zero, downSweep_zero, mul_one, one_mul]
    rfl
  | succ t ih =>
    rw [downSweep_succ_right n k (t + 1) h, ih (by omega), ← mul_assoc,
      downSweep_succ_right n (k + 1) t (by omega)]
    congr 1
    congr 1
    exact congrArg sigma
      (Fin.ext (show (⟨k + (t + 1), h⟩ : Fin (n - 1)).val =
        (⟨(k + 1) + t, by omega⟩ : Fin (n - 1)).val by dsimp only; omega))

/-- Single-strand deletion homomorphism `pureSubgroup (n + 1) →* pureSubgroup n` removing strand
`k : Fin (n + 1)` by sweeping strand `k` to the top position `Fin.last n` and applying
`deleteLastHom n`. -/
noncomputable def deleteStrandHom {n : ℕ} (k : Fin (n + 1)) :
    pureSubgroup (n + 1) →* pureSubgroup n :=
  (deleteLastHom n).comp (pureConjAut (downSweep (n + 1) k.val (n - k.val))).toMonoidHom

/-- Deleting the top strand `Fin.last n` coincides with `deleteLastHom n`. -/
@[simp, grind =]
theorem deleteStrandHom_last (n : ℕ) : deleteStrandHom (Fin.last n) = deleteLastHom n := by
  ext p
  simp [deleteStrandHom, pureConjAut]

private lemma ascSweep_succ_left' {n : ℕ} (i l : ℕ) (h : i + l < n - 1) :
    ascSweep n i (l + 1) = sigma ⟨i, by omega⟩ * ascSweep n (i + 1) l := by
  simpa only [Nat.add_comm 1 l, ascSweep_one, sigmaNat_eq_sigma (by omega : i < n - 1)] using
    ascSweep_add n i 1 l

private lemma sigma_comm_ascSweep_of_lt' {n : ℕ} (r : Fin (n - 1)) (i l : ℕ)
    (hr : r.val + 2 ≤ i) :
    sigma r * ascSweep n i l = ascSweep n i l * sigma r := by
  induction l with
  | zero => simp
  | succ t ih =>
    rw [ascSweep_succ, ← sigmaNat_eq_sigma r.isLt, ← mul_assoc, sigmaNat_eq_sigma r.isLt, ih,
        mul_assoc,
      ← sigmaNat_eq_sigma r.isLt, sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), mul_assoc]

private lemma sigma_comm_ascSweep_of_gt' {n : ℕ} (r : Fin (n - 1)) (i l : ℕ)
    (hr : i + l + 1 ≤ r.val) :
    sigma r * ascSweep n i l = ascSweep n i l * sigma r := by
  induction l with
  | zero => simp
  | succ t ih =>
    rw [ascSweep_succ, ← sigmaNat_eq_sigma r.isLt, ← mul_assoc, sigmaNat_eq_sigma r.isLt, ih
        (by omega),
      mul_assoc, ← sigmaNat_eq_sigma r.isLt, sigmaNat_mul_sigmaNat_comm (Or.inr
          (by omega)), mul_assoc]

private lemma mul_inv_comm_of_mul_comm {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a := by
  apply mul_right_cancel (b := b)
  calc a * b⁻¹ * b = a := by group
    _ = b⁻¹ * (b * a) := by group
    _ = b⁻¹ * (a * b) := by rw [← h]
    _ = b⁻¹ * a * b := by group

private lemma sigma_comm_pureBraidGen_of_lt {n : ℕ} (r : Fin (n - 1)) {a b : Fin n}
    (hab : a < b) (hr : r.val + 1 < a.val) :
    sigma r * pureBraidGen a b hab * (sigma r)⁻¹ = pureBraidGen a b hab := by
  rw [pureBraidGen_def]
  have h1 : sigma r * ascSweep n a.val (b.val - 1 - a.val) =
      ascSweep n a.val (b.val - 1 - a.val) * sigma r :=
    sigma_comm_ascSweep_of_lt' r a.val _ (by omega)
  have h2 : sigma r * sigma ⟨b.val - 1, by omega⟩ =
      sigma ⟨b.val - 1, by omega⟩ * sigma r :=
    sigma_mul_sigma_comm (Or.inl (show r.val + 2 ≤ b.val - 1 by omega))
  have h3 : sigma r * (ascSweep n a.val (b.val - 1 - a.val))⁻¹ =
      (ascSweep n a.val (b.val - 1 - a.val))⁻¹ * sigma r :=
    mul_inv_comm_of_mul_comm h1
  calc sigma r * (ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
        (ascSweep n a.val (b.val - 1 - a.val))⁻¹) * (sigma r)⁻¹
      = ascSweep n a.val (b.val - 1 - a.val) * (sigma r * sigma ⟨b.val - 1, by omega⟩ ^ 2) *
          (ascSweep n a.val (b.val - 1 - a.val))⁻¹ * (sigma r)⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, h1]; group
    _ = ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
          (sigma r * (ascSweep n a.val (b.val - 1 - a.val))⁻¹) * (sigma r)⁻¹ := by
        rw [sq, ← mul_assoc (sigma r), h2, mul_assoc _ (sigma r), h2]; group
    _ = ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
          (ascSweep n a.val (b.val - 1 - a.val))⁻¹ := by
        rw [h3]; group

private lemma sigma_comm_pureBraidGen_of_gt {n : ℕ} (r : Fin (n - 1)) {a b : Fin n}
    (hab : a < b) (hr : b.val < r.val) :
    sigma r * pureBraidGen a b hab * (sigma r)⁻¹ = pureBraidGen a b hab := by
  rw [pureBraidGen_def]
  have h1 : sigma r * ascSweep n a.val (b.val - 1 - a.val) =
      ascSweep n a.val (b.val - 1 - a.val) * sigma r :=
    sigma_comm_ascSweep_of_gt' r a.val _ (by omega)
  have h2 : sigma r * sigma ⟨b.val - 1, by omega⟩ =
      sigma ⟨b.val - 1, by omega⟩ * sigma r :=
    sigma_mul_sigma_comm (Or.inr (show (b.val - 1) + 2 ≤ r.val by omega))
  have h3 : sigma r * (ascSweep n a.val (b.val - 1 - a.val))⁻¹ =
      (ascSweep n a.val (b.val - 1 - a.val))⁻¹ * sigma r :=
    mul_inv_comm_of_mul_comm h1
  calc sigma r * (ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
        (ascSweep n a.val (b.val - 1 - a.val))⁻¹) * (sigma r)⁻¹
      = ascSweep n a.val (b.val - 1 - a.val) * (sigma r * sigma ⟨b.val - 1, by omega⟩ ^ 2) *
          (ascSweep n a.val (b.val - 1 - a.val))⁻¹ * (sigma r)⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, h1]; group
    _ = ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
          (sigma r * (ascSweep n a.val (b.val - 1 - a.val))⁻¹) * (sigma r)⁻¹ := by
        rw [sq, ← mul_assoc (sigma r), h2, mul_assoc _ (sigma r), h2]; group
    _ = ascSweep n a.val (b.val - 1 - a.val) * sigma ⟨b.val - 1, by omega⟩ ^ 2 *
          (ascSweep n a.val (b.val - 1 - a.val))⁻¹ := by
        rw [h3]; group

private lemma sigma_conj_pureBraidGen_right {n : ℕ} (r : Fin (n - 1)) {a b : Fin n}
    (hab : a < b) (har : a.val < r.val) (hbr : r.val + 1 = b.val) :
    sigma r * pureBraidGen a b hab * (sigma r)⁻¹ =
      pureBraidGen a ⟨r.val, by have := r.isLt; omega⟩ (Fin.mk_lt_mk.mpr har) := by
  have hl : b.val - 1 - a.val = (r.val - 1 - a.val) + 1 := by omega
  have hb_idx : (⟨b.val - 1, by omega⟩ : Fin (n - 1)) = r :=
      Fin.ext (show b.val - 1 = r.val by omega)
  have hr1_lt : r.val - 1 < n - 1 := by have := r.isLt; omega
  have hr_sub : a.val + (r.val - 1 - a.val) = r.val - 1 := by omega
  rw [pureBraidGen_def, hl, ascSweep_succ, hr_sub, sigmaNat_eq_sigma hr1_lt, hb_idx]
  have hbraid_raw : sigma r * sigma ⟨r.val - 1, hr1_lt⟩ * sigma r =
      sigma ⟨r.val - 1, hr1_lt⟩ * sigma r * sigma ⟨r.val - 1, hr1_lt⟩ :=
    sigma_braid (Or.inr (show (r.val - 1) + 1 = r.val by omega))
  set p := ascSweep n a.val (r.val - 1 - a.val)
  set s0 := sigma ⟨r.val - 1, hr1_lt⟩
  set s1 := sigma r
  have hp_comm : s1 * p = p * s1 := sigma_comm_ascSweep_of_gt' r a.val _ (by omega)
  have hcore : s1 * (s0 * s1 ^ 2 * s0⁻¹) * s1⁻¹ = s0 ^ 2 := by
    calc s1 * (s0 * s1 ^ 2 * s0⁻¹) * s1⁻¹
        = (s1 * s0 * s1) * s1 * s0⁻¹ * s1⁻¹ := by rw [sq]; group
      _ = (s0 * s1 * s0) * s1 * s0⁻¹ * s1⁻¹ := by rw [hbraid_raw]
      _ = s0 * (s1 * s0 * s1) * s0⁻¹ * s1⁻¹ := by group
      _ = s0 * (s0 * s1 * s0) * s0⁻¹ * s1⁻¹ := by rw [hbraid_raw]
      _ = s0 ^ 2 := by rw [sq]; group
  rw [pureBraidGen_def]
  simp only
  calc s1 * (p * s0 * s1 ^ 2 * (p * s0)⁻¹) * s1⁻¹
      = (s1 * p) * (s0 * s1 ^ 2 * s0⁻¹) * (s1 * p)⁻¹ := by group
    _ = (p * s1) * (s0 * s1 ^ 2 * s0⁻¹) * (p * s1)⁻¹ := by rw [hp_comm]
    _ = p * (s1 * (s0 * s1 ^ 2 * s0⁻¹) * s1⁻¹) * p⁻¹ := by group
    _ = p * s0 ^ 2 * p⁻¹ := by rw [hcore]

private lemma sigma_comm_pureBraidGen_between {n : ℕ} (r : Fin (n - 1)) {a b : Fin n}
    (hab : a < b) (har : a.val < r.val) (hbr : r.val + 1 < b.val) :
    sigma r * pureBraidGen a b hab * (sigma r)⁻¹ = pureBraidGen a b hab := by
  have hb_lt_n : b.val < n := b.isLt
  obtain ⟨d, hd⟩ : ∃ d, b.val - (r.val + 2) = d := ⟨_, rfl⟩
  induction d generalizing b with
  | zero =>
    have hb_eq : b.val = r.val + 2 := by omega
    have hr1_lt : r.val - 1 < n - 1 := by omega
    have hr1_lt' : r.val + 1 < n - 1 := by omega
    have hl : b.val - 1 - a.val = ((r.val - 1 - a.val) + 1) + 1 := by omega
    have hidx1_lt : a.val + (r.val - 1 - a.val) < n - 1 := by omega
    have hidx2_lt : a.val + ((r.val - 1 - a.val) + 1) < n - 1 := by omega
    have hb1_idx : (⟨b.val - 1, by omega⟩ : Fin (n - 1)) = ⟨r.val + 1, hr1_lt'⟩ :=
      Fin.ext (show b.val - 1 = r.val + 1 by omega)
    have hidx1 : (⟨a.val + (r.val - 1 - a.val), hidx1_lt⟩ : Fin (n - 1)) = ⟨r.val - 1, hr1_lt⟩ :=
      Fin.ext (show a.val + (r.val - 1 - a.val) = r.val - 1 by omega)
    have hidx2 : (⟨a.val + ((r.val - 1 - a.val) + 1), hidx2_lt⟩ : Fin (n - 1)) = r :=
      Fin.ext (show a.val + ((r.val - 1 - a.val) + 1) = r.val by omega)
    rw [pureBraidGen_def, hl, ascSweep_succ, ascSweep_succ,
      sigmaNat_eq_sigma hidx1_lt, sigmaNat_eq_sigma hidx2_lt, hidx1, hidx2, hb1_idx]
    have h01 : sigma r * sigma ⟨r.val - 1, hr1_lt⟩ * sigma r =
        sigma ⟨r.val - 1, hr1_lt⟩ * sigma r * sigma ⟨r.val - 1, hr1_lt⟩ :=
      sigma_braid (Or.inr (show (r.val - 1) + 1 = r.val by omega))
    have h02 : sigma ⟨r.val - 1, hr1_lt⟩ * sigma ⟨r.val + 1, hr1_lt'⟩ =
        sigma ⟨r.val + 1, hr1_lt'⟩ * sigma ⟨r.val - 1, hr1_lt⟩ :=
      sigma_mul_sigma_comm (Or.inl (show (r.val - 1) + 2 ≤ r.val + 1 by omega))
    set p := ascSweep n a.val (r.val - 1 - a.val)
    set s0 := sigma ⟨r.val - 1, hr1_lt⟩
    set s1 := sigma r
    set s2 := sigma ⟨r.val + 1, hr1_lt'⟩
    have hp_comm : s1 * p = p * s1 := sigma_comm_ascSweep_of_gt' r a.val _ (by omega)
    have hconj : s1 * s0 * s1 * s2 * s1⁻¹ * s0⁻¹ * s1⁻¹ = s0 * s1 * s2 * s1⁻¹ * s0⁻¹ := by
      have h1 : s1 * s0 * s1 * s2 * s1⁻¹ * s0⁻¹ * s1⁻¹ =
          (s1 * s0 * s1) * s2 * (s1 * s0 * s1)⁻¹ := by group
      rw [h1, h01]
      calc (s0 * s1 * s0) * s2 * (s0 * s1 * s0)⁻¹
          = s0 * s1 * (s0 * s2) * s0⁻¹ * s1⁻¹ * s0⁻¹ := by group
        _ = s0 * s1 * (s2 * s0) * s0⁻¹ * s1⁻¹ * s0⁻¹ := by rw [h02]
        _ = s0 * s1 * s2 * s1⁻¹ * s0⁻¹ := by group
    have hmid : s1 * (s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹) * s1⁻¹ =
        s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹ := by
      calc s1 * (s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹) * s1⁻¹
          = (s1 * s0 * s1 * s2 * s1⁻¹ * s0⁻¹ * s1⁻¹) *
              (s1 * s0 * s1 * s2 * s1⁻¹ * s0⁻¹ * s1⁻¹) := by rw [sq]; group
        _ = (s0 * s1 * s2 * s1⁻¹ * s0⁻¹) * (s0 * s1 * s2 * s1⁻¹ * s0⁻¹) := by rw [hconj]
        _ = s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹ := by rw [sq]; group
    calc s1 * (p * s0 * s1 * s2 ^ 2 * (p * s0 * s1)⁻¹) * s1⁻¹
        = (s1 * p) * (s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹) * (s1 * p)⁻¹ := by group
      _ = (p * s1) * (s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹) * (p * s1)⁻¹ := by rw [hp_comm]
      _ = p * (s1 * (s0 * s1 * s2 ^ 2 * s1⁻¹ * s0⁻¹) * s1⁻¹) * p⁻¹ := by group
      _ = p * s0 * s1 * s2 ^ 2 * (p * s0 * s1)⁻¹ := by rw [hmid]; group
  | succ d ih =>
    have hb_ge : r.val + 3 ≤ b.val := by omega
    have hb1_lt : b.val - 1 < n := by omega
    have hb1_lt' : b.val - 1 < n - 1 := by omega
    have hab1 : a.val < b.val - 1 := by omega
    have hstep_b : (b.val - 1) + 1 = b.val := by omega
    have hcomm_ineq : r.val + 2 ≤ b.val - 1 := by omega
    have hbr_prev : r.val + 1 < b.val - 1 := by omega
    have hd_prev : (b.val - 1) - (r.val + 2) = d := by omega
    have hstep : pureBraidGen a b hab =
        (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ * pureBraidGen a ⟨b.val - 1, hb1_lt⟩
          (Fin.mk_lt_mk.mpr hab1) * sigma ⟨b.val - 1, hb1_lt'⟩ := by
      have hconj := sigma_conj_pureBraidGen_right ⟨b.val - 1, hb1_lt'⟩ hab hab1 hstep_b
      have hconj' : sigma ⟨b.val - 1, hb1_lt'⟩ * pureBraidGen a b hab *
          (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ =
          pureBraidGen a ⟨b.val - 1, hb1_lt⟩ (Fin.mk_lt_mk.mpr hab1) := by
        convert hconj using 2
      rw [← hconj']
      group
    have hcomm_b1 : sigma r * sigma ⟨b.val - 1, hb1_lt'⟩ =
        sigma ⟨b.val - 1, hb1_lt'⟩ * sigma r :=
      sigma_mul_sigma_comm (Or.inl hcomm_ineq)
    have hcomm_b1_inv : sigma r * (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ =
        (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ * sigma r :=
      mul_inv_comm_of_mul_comm hcomm_b1
    rw [hstep]
    calc sigma r * ((sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ * pureBraidGen a ⟨b.val - 1, hb1_lt⟩
          (Fin.mk_lt_mk.mpr hab1) * sigma ⟨b.val - 1, hb1_lt'⟩) * (sigma r)⁻¹
        = (sigma r * (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹) * pureBraidGen a ⟨b.val - 1, hb1_lt⟩
            (Fin.mk_lt_mk.mpr hab1) * (sigma ⟨b.val - 1, hb1_lt'⟩ * (sigma r)⁻¹) := by group
      _ = (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ *
            (sigma r * pureBraidGen a ⟨b.val - 1, hb1_lt⟩ (Fin.mk_lt_mk.mpr hab1) * (sigma r)⁻¹) *
            sigma ⟨b.val - 1, hb1_lt'⟩ := by
          rw [hcomm_b1_inv]
          have hinv2 : sigma ⟨b.val - 1, hb1_lt'⟩ * (sigma r)⁻¹ =
              (sigma r)⁻¹ * sigma ⟨b.val - 1, hb1_lt'⟩ := by
            calc sigma ⟨b.val - 1, hb1_lt'⟩ * (sigma r)⁻¹
                = (sigma r)⁻¹ * (sigma r * sigma ⟨b.val - 1, hb1_lt'⟩) * (sigma r)⁻¹ := by group
              _ = (sigma r)⁻¹ * (sigma ⟨b.val - 1, hb1_lt'⟩ * sigma r) * (sigma r)⁻¹ := by
                  rw [hcomm_b1]
              _ = (sigma r)⁻¹ * sigma ⟨b.val - 1, hb1_lt'⟩ := by group
          rw [hinv2]; group
      _ = (sigma ⟨b.val - 1, hb1_lt'⟩)⁻¹ * pureBraidGen a ⟨b.val - 1, hb1_lt⟩
            (Fin.mk_lt_mk.mpr hab1) * sigma ⟨b.val - 1, hb1_lt'⟩ := by
          rw [ih (Fin.mk_lt_mk.mpr hab1) hbr_prev hb1_lt hd_prev]

private lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {x y : G}
    (h : IsConj x y) : IsConj (f x) (f y) := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩
  exact isConj_iff.mpr ⟨f c, by simp⟩

private def adjSwap {n : ℕ} (r : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨r.val, by have := r.isLt; omega⟩ ⟨r.val + 1, by have := r.isLt; omega⟩

private def sweepPerm (n k : ℕ) : ℕ → Equiv.Perm (Fin (n + 1))
  | 0 => 1
  | l + 1 =>
    if h : k + l < n then
      sweepPerm n (k + 1) l * adjSwap ⟨k, by omega⟩
    else
      1

private lemma sweepPerm_apply_self {n : ℕ} :
    ∀ (l k : ℕ) (hkl : k + l ≤ n),
      sweepPerm n k l ⟨k, by omega⟩ = ⟨k + l, by omega⟩
  | 0, k, hkl => Fin.ext (by simp [sweepPerm])
  | l + 1, k, hkl => by
    have hlt : k + l < n := by omega
    have hk_lt_n : k < n := by omega
    have hk_lt : k < n + 1 := by omega
    have hk1_lt : k + 1 < n + 1 := by omega
    rw [sweepPerm, dite_eq_left hlt, Equiv.Perm.mul_apply]
    have hswap : adjSwap ⟨k, hk_lt_n⟩ ⟨k, hk_lt⟩ = ⟨k + 1, hk1_lt⟩ :=
      Equiv.swap_apply_left _ _
    rw [hswap]
    have hfin : (⟨k + 1 + l, by omega⟩ : Fin (n + 1)) =
        ⟨k + (l + 1), by omega⟩ :=
      Fin.ext (show (⟨k + 1 + l, by omega⟩ : Fin (n + 1)).val =
        (⟨k + (l + 1), by omega⟩ : Fin (n + 1)).val by dsimp only; omega)
    exact (sweepPerm_apply_self l (k + 1) (by omega)).trans hfin

private lemma sigma_conj_pureBraidGen_isConj {n : ℕ} (r : Fin n) {a b : Fin (n + 1)} (hab : a < b) :
    let τ := adjSwap r
    let a' := min (τ a) (τ b)
    let b' := max (τ a) (τ b)
    have ha'b' : a' < b' := min_lt_max.mpr (τ.injective.ne hab.ne)
    IsConj (pureConjAut (sigma (⟨r.val, by have := r.isLt; omega⟩ : Fin (n + 1 - 1)))
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩)
      ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
  intro τ a' b' ha'b'
  have hr_lt : r.val < n := r.isLt
  have ha_lt : a.val < n + 1 := a.isLt
  have hb_lt : b.val < n + 1 := b.isLt
  have hab_lt : a.val < b.val := hab
  let r' : Fin (n + 1 - 1) := ⟨r.val, by omega⟩
  by_cases hr1 : r.val + 1 = a.val
  · have ha_eq : a = ⟨r.val + 1, by omega⟩ := Fin.ext hr1.symm
    have hta : τ a = ⟨r.val, by omega⟩ := by
      simp only [ha_eq, τ, adjSwap, Equiv.swap_apply_right]
    have htb : τ b = b := Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only; omega))
    have hlt' : (⟨r.val, by omega⟩ : Fin (n + 1)) < b :=
      Fin.mk_lt_mk.mpr (show (⟨r.val, by omega⟩ : Fin (n + 1)).val < b.val by dsimp only; omega)
    have ha'_eq : a' = ⟨r.val, by omega⟩ := by simp only [a', hta, htb, min_eq_left hlt'.le]
    have hb'_eq : b' = b := by simp only [b', hta, htb, max_eq_right hlt'.le]
    have heq : pureConjAut (sigma r')
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
        ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
      ext
      simp only [coe_pureConjAut_apply]
      have hstep := pureBraidGen_step_left (n := n + 1) (i := ⟨r.val, by omega⟩) (j := b)
        (show (⟨r.val, by omega⟩ : Fin (n + 1)).val + 1 < b.val by dsimp only; omega)
      have ha_fin : (⟨(⟨r.val, by omega⟩ : Fin (n + 1)).val + 1, by omega⟩ : Fin (n + 1)) = a :=
        Fin.ext (by dsimp only; exact hr1)
      have hr_fin : (⟨(⟨r.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (n + 1 - 1)) =
          r' := rfl
      have hstep' : sigma r' * pureBraidGen a b hab * (sigma r')⁻¹ =
          pureBraidGen ⟨r.val, by omega⟩ b hlt' := by
        simpa only [ha_fin, hr_fin] using hstep.symm
      rw [hstep']
      congr 1
      · exact ha'_eq.symm
      · exact hb'_eq.symm
    rw [heq]
  · by_cases hr2 : a.val < r.val ∧ r.val + 1 = b.val
    · have hta : τ a = a := Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by dsimp only; omega))
        (Fin.ne_of_val_ne (by dsimp only; omega))
      have hb_eq : b = ⟨r.val + 1, by omega⟩ := Fin.ext hr2.2.symm
      have htb : τ b = ⟨r.val, by omega⟩ := by
        simp only [hb_eq, τ, adjSwap, Equiv.swap_apply_right]
      have hlt' : a < ⟨r.val, by omega⟩ :=
        Fin.mk_lt_mk.mpr (show a.val < (⟨r.val, by omega⟩ : Fin (n + 1)).val by dsimp only; omega)
      have ha'_eq : a' = a := by simp only [a', hta, htb, min_eq_left hlt'.le]
      have hb'_eq : b' = ⟨r.val, by omega⟩ := by simp only [b', hta, htb, max_eq_right hlt'.le]
      have heq : pureConjAut (sigma r')
          ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
          ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
        ext
        simp only [coe_pureConjAut_apply]
        rw [sigma_conj_pureBraidGen_right r' hab hr2.1 hr2.2]
        congr 1
        · exact ha'_eq.symm
        · exact hb'_eq.symm
      rw [heq]
    · by_cases hr3 : r.val + 1 < a.val
      · have hta : τ a = a := Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp only; omega))
          (Fin.ne_of_val_ne (by dsimp only; omega))
        have htb : τ b = b := Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp only; omega))
          (Fin.ne_of_val_ne (by dsimp only; omega))
        have ha'_eq : a' = a := by simp only [a', hta, htb, min_eq_left hab.le]
        have hb'_eq : b' = b := by simp only [b', hta, htb, max_eq_right hab.le]
        have heq : pureConjAut (sigma r')
            ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
            ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
          ext
          simp only [coe_pureConjAut_apply]
          rw [sigma_comm_pureBraidGen_of_lt r' hab hr3]
          congr 1
          · exact ha'_eq.symm
          · exact hb'_eq.symm
        rw [heq]
      · by_cases hr4 : b.val < r.val
        · have hta : τ a = a := Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by dsimp only; omega))
            (Fin.ne_of_val_ne (by dsimp only; omega))
          have htb : τ b = b := Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by dsimp only; omega))
            (Fin.ne_of_val_ne (by dsimp only; omega))
          have ha'_eq : a' = a := by simp only [a', hta, htb, min_eq_left hab.le]
          have hb'_eq : b' = b := by simp only [b', hta, htb, max_eq_right hab.le]
          have heq : pureConjAut (sigma r')
              ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
              ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
            ext
            simp only [coe_pureConjAut_apply]
            rw [sigma_comm_pureBraidGen_of_gt r' hab hr4]
            congr 1
            · exact ha'_eq.symm
            · exact hb'_eq.symm
          rw [heq]
        · by_cases hr5 : a.val < r.val
          · have hle_b : r.val ≤ b.val := Nat.not_lt.mp hr4
            have hne_b : r.val + 1 ≠ b.val := fun h ↦ hr2 ⟨hr5, h⟩
            have hta : τ a = a := Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by dsimp only; omega))
              (Fin.ne_of_val_ne (by dsimp only; omega))
            by_cases hbr_eq : b.val = r.val
            · have hb_eq : b = ⟨r.val, by omega⟩ := Fin.ext hbr_eq
              have htb : τ b = ⟨r.val + 1, by omega⟩ := by
                simp only [hb_eq, τ, adjSwap, Equiv.swap_apply_left]
              have hlt' : a < ⟨r.val + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (show a.val < (⟨r.val + 1, by omega⟩ : Fin (n + 1)).val by
                  dsimp only; omega)
              have ha'_eq : a' = a := by simp only [a', hta, htb, min_eq_left hlt'.le]
              have hb'_eq : b' = ⟨r.val + 1, by omega⟩ := by
                simp only [b', hta, htb, max_eq_right hlt'.le]
              have hlt_r : (⟨r.val, by omega⟩ : Fin (n + 1)) < ⟨r.val + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val)
              let c : pureSubgroup (n + 1) :=
                ⟨pureBraidGen ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ hlt_r,
                  pureBraidGen_mem_pureSubgroup _ _ _⟩
              have hc_eq : (c : BraidGroup (n + 1)) = sigma r' ^ 2 :=
                pureBraidGen_of_succ hlt_r rfl
              have hc_inv_eq : ((c⁻¹ : pureSubgroup (n + 1)) : BraidGroup (n + 1)) =
                  (sigma r' ^ 2)⁻¹ := by
                rw [Subgroup.coe_inv, hc_eq]
              have hstep := sigma_conj_pureBraidGen_right r' hlt' hr5 rfl
              have hgen_r : pureBraidGen a ⟨r.val, by omega⟩ (Fin.mk_lt_mk.mpr hr5) =
                  pureBraidGen a b hab := by
                congr 1
                exact hb_eq.symm
              rw [hgen_r] at hstep
              rw [isConj_iff]
              refine ⟨c⁻¹, ?_⟩
              ext
              simp only [Subgroup.coe_mul, coe_pureConjAut_apply, inv_inv, hc_eq, hc_inv_eq]
              change (sigma r' ^ 2)⁻¹ * (sigma r' * pureBraidGen a b hab * (sigma r')⁻¹) *
                (sigma r' ^ 2) = pureBraidGen a' b' ha'b'
              have htarget : pureBraidGen a ⟨r.val + 1, by omega⟩ hlt' =
                  pureBraidGen a' b' ha'b' := by
                congr 1
                · exact ha'_eq.symm
                · exact hb'_eq.symm
              rw [← htarget, ← hstep, sq]
              group
            · have hbr : r.val + 1 < b.val := by omega
              have htb : τ b = b := Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by dsimp only; omega))
                (Fin.ne_of_val_ne (by dsimp only; omega))
              have ha'_eq : a' = a := by simp only [a', hta, htb, min_eq_left hab.le]
              have hb'_eq : b' = b := by simp only [b', hta, htb, max_eq_right hab.le]
              have heq : pureConjAut (sigma r')
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
                  ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
                ext
                simp only [coe_pureConjAut_apply]
                rw [sigma_comm_pureBraidGen_between r' hab hr5 hbr]
                congr 1
                · exact ha'_eq.symm
                · exact hb'_eq.symm
              rw [heq]
          · have hle_a : a.val ≤ r.val + 1 := Nat.not_lt.mp hr3
            have hle_r : r.val ≤ a.val := Nat.not_lt.mp hr5
            have har_eq : r.val = a.val := by omega
            have ha_eq : a = ⟨r.val, by omega⟩ := Fin.ext har_eq.symm
            have hta : τ a = ⟨r.val + 1, by omega⟩ := by
              simp only [ha_eq, τ, adjSwap, Equiv.swap_apply_left]
            by_cases hr6 : r.val + 1 = b.val
            · have hb_eq : b = ⟨r.val + 1, by omega⟩ := Fin.ext hr6.symm
              have htb : τ b = ⟨r.val, by omega⟩ := by
                simp only [hb_eq, τ, adjSwap, Equiv.swap_apply_right]
              have hle_r1 : (⟨r.val, by omega⟩ : Fin (n + 1)) ≤ ⟨r.val + 1, by omega⟩ :=
                Fin.mk_le_mk.mpr (Nat.le_succ r.val)
              have ha'_eq : a' = a := by
                have hmin : min (τ a) (τ b) = ⟨r.val, by omega⟩ := by
                  simp only [hta, htb, min_eq_right hle_r1]
                exact hmin.trans ha_eq.symm
              have hb'_eq : b' = b := by
                have hmax : max (τ a) (τ b) = ⟨r.val + 1, by omega⟩ := by
                  simp only [hta, htb, max_eq_left hle_r1]
                exact hmax.trans hb_eq.symm
              have heq : pureConjAut (sigma r')
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
                  ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
                ext
                simp only [coe_pureConjAut_apply]
                rw [pureBraidGen_of_succ hab (by omega)]
                have hr_fin : (⟨a.val, by omega⟩ : Fin (n + 1 - 1)) = r' := Fin.ext har_eq.symm
                rw [hr_fin]
                calc sigma r' * (sigma r' ^ 2) * (sigma r')⁻¹
                    = sigma r' ^ 2 := by rw [sq]; group
                  _ = pureBraidGen a b hab := by
                      rw [pureBraidGen_of_succ hab (by omega), hr_fin]
                  _ = pureBraidGen a' b' ha'b' := by
                      congr 1
                      · exact ha'_eq.symm
                      · exact hb'_eq.symm
              rw [heq]
            · have hle_b : r.val ≤ b.val := Nat.not_lt.mp hr4
              have hbr : r.val + 1 < b.val := by omega
              have htb : τ b = b := Equiv.swap_apply_of_ne_of_ne
                (Fin.ne_of_val_ne (by dsimp only; omega))
                (Fin.ne_of_val_ne (by dsimp only; omega))
              have hlt' : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) < b :=
                Fin.mk_lt_mk.mpr (show (⟨r.val + 1, by omega⟩ : Fin (n + 1)).val < b.val by
                  dsimp only; omega)
              have ha'_eq : a' = ⟨r.val + 1, by omega⟩ := by
                simp only [a', hta, htb, min_eq_left hlt'.le]
              have hb'_eq : b' = b := by
                simp only [b', hta, htb, max_eq_right hlt'.le]
              have hlt_r : (⟨r.val, by omega⟩ : Fin (n + 1)) < ⟨r.val + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (show (⟨r.val, by omega⟩ : Fin (n + 1)).val <
                  (⟨r.val + 1, by omega⟩ : Fin (n + 1)).val by dsimp only; omega)
              let c : pureSubgroup (n + 1) :=
                ⟨pureBraidGen ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ hlt_r,
                  pureBraidGen_mem_pureSubgroup _ _ _⟩
              rw [isConj_iff]
              refine ⟨c⁻¹, ?_⟩
              ext
              simp only [Subgroup.coe_mul, coe_pureConjAut_apply, inv_inv]
              have hc_eq : (c : BraidGroup (n + 1)) = sigma r' ^ 2 :=
                pureBraidGen_of_succ hlt_r rfl
              have hc_inv_eq : ((c⁻¹ : pureSubgroup (n + 1)) : BraidGroup (n + 1)) =
                  (sigma r' ^ 2)⁻¹ := by
                rw [Subgroup.coe_inv, hc_eq]
              have hstep := pureBraidGen_step_left (n := n + 1) (i := ⟨r.val, by omega⟩) (j := b)
                (show (⟨r.val, by omega⟩ : Fin (n + 1)).val + 1 < b.val by dsimp only; omega)
              have hr_fin :
                  (⟨(⟨r.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (n + 1 - 1)) = r' := rfl
              have ha1_fin :
                  (⟨(⟨r.val, by omega⟩ : Fin (n + 1)).val + 1, by omega⟩ : Fin (n + 1)) = a' :=
                ha'_eq.symm
              have hb_fin : b = b' := hb'_eq.symm
              have hstep' : pureBraidGen a b hab =
                  sigma r' * pureBraidGen a' b' ha'b' * (sigma r')⁻¹ := by
                simpa only [ha_eq, hr_fin, ha1_fin, hb_fin] using hstep
              rw [hc_eq, hc_inv_eq]
              change (sigma r' ^ 2)⁻¹ * (sigma r' * pureBraidGen a b hab * (sigma r')⁻¹) *
                (sigma r' ^ 2) = pureBraidGen a' b' ha'b'
              rw [hstep']
              group

private lemma downSweep_conj_pureBraidGen_isConj {n : ℕ} :
    ∀ (l k : ℕ) (_hkl : k + l ≤ n) {a b : Fin (n + 1)} (hab : a < b),
      let σ := sweepPerm n k l
      let a' := min (σ a) (σ b)
      let b' := max (σ a) (σ b)
      have ha'b' : a' < b' := min_lt_max.mpr (σ.injective.ne hab.ne)
      IsConj (pureConjAut (downSweep (n + 1) k l)
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩)
        ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩
  | 0, k, _, a, b, hab => by
    intro σ a' b' ha'b'
    have ha'_eq : a' = a := by
      simp only [a', σ, sweepPerm, Equiv.Perm.one_apply, min_eq_left hab.le]
    have hb'_eq : b' = b := by
      simp only [b', σ, sweepPerm, Equiv.Perm.one_apply, max_eq_right hab.le]
    have heq : pureConjAut (downSweep (n + 1) k 0)
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
        ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
      ext
      simp only [downSweep_zero, coe_pureConjAut_apply, one_mul, inv_one, mul_one]
      congr 1
      · exact ha'_eq.symm
      · exact hb'_eq.symm
    rw [heq]
  | l + 1, k, hkl, a, b, hab => by
    intro σ a' b' ha'b'
    have hlt : k + l < n := by omega
    have hstep1 := sigma_conj_pureBraidGen_isConj (⟨k, by omega⟩ : Fin n) hab
    dsimp only at hstep1
    set τ := adjSwap (⟨k, by omega⟩ : Fin n)
    set a1 := min (τ a) (τ b)
    set b1 := max (τ a) (τ b)
    have ha1b1 : a1 < b1 := min_lt_max.mpr (τ.injective.ne hab.ne)
    have hstep1_map := isConj_map (pureConjAut (downSweep (n + 1) (k + 1) l)).toMonoidHom hstep1
    have hconj_comp : pureConjAut (downSweep (n + 1) k (l + 1))
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ =
        pureConjAut (downSweep (n + 1) (k + 1) l)
          (pureConjAut (sigma ⟨k, by omega⟩)
            ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩) := by
      ext
      simp only [coe_pureConjAut_apply, downSweep_succ_left (n + 1) k l (by omega)]
      group
    have hstep2 := downSweep_conj_pureBraidGen_isConj l (k + 1) (by omega) ha1b1
    dsimp only at hstep2
    have hperm_eq : ∀ x : Fin (n + 1),
        sweepPerm n (k + 1) l (τ x) = σ x := by
      intro x
      simp only [σ, sweepPerm, dite_eq_left hlt, Equiv.Perm.mul_apply, τ]
    have hset_eq : ({min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1),
        max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)} : Finset (Fin (n + 1))) =
        {a', b'} := by
      have h12 : ({a1, b1} : Finset (Fin (n + 1))) = {τ a, τ b} := by
        rcases le_total (τ a) (τ b) with hle | hle
        · simp [a1, b1, min_eq_left hle, max_eq_right hle]
        · simp [a1, b1, min_eq_right hle, max_eq_left hle, Finset.pair_comm (τ a) (τ b)]
      have h34 : ({min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1),
          max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)} : Finset (Fin (n + 1))) =
          {sweepPerm n (k + 1) l a1, sweepPerm n (k + 1) l b1} := by
        rcases le_total (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) with hle | hle
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right hle, max_eq_left hle, Finset.pair_comm _ _]
      have h56 : ({a', b'} : Finset (Fin (n + 1))) = {σ a, σ b} := by
        rcases le_total (σ a) (σ b) with hle | hle
        · simp [a', b', min_eq_left hle, max_eq_right hle]
        · simp [a', b', min_eq_right hle, max_eq_left hle, Finset.pair_comm (σ a) (σ b)]
      calc ({min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1),
              max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)} : Finset (Fin (n + 1)))
          = ({a1, b1} : Finset (Fin (n + 1))).image (sweepPerm n (k + 1) l) := by
            rw [h34, Finset.image_insert, Finset.image_singleton]
        _ = ({τ a, τ b} : Finset (Fin (n + 1))).image (sweepPerm n (k + 1) l) := by rw [h12]
        _ = {sweepPerm n (k + 1) l (τ a), sweepPerm n (k + 1) l (τ b)} := by
            rw [Finset.image_insert, Finset.image_singleton]
        _ = {σ a, σ b} := by simp only [hperm_eq]
        _ = {a', b'} := h56.symm
    have hlt_ab : a'.val < b'.val := ha'b'
    have hle_mm : (min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val ≤
        (max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val := min_le_max
    have hmin_eq : min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) = a' := by
      have hmin_mem : min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) ∈
          ({a', b'} : Finset (Fin (n + 1))) := by
        rw [← hset_eq]; exact Finset.mem_insert_self _ _
      have hmax_mem : max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) ∈
          ({a', b'} : Finset (Fin (n + 1))) := by
        rw [← hset_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmin_mem hmax_mem
      rcases hmin_mem with h1 | h1 <;> rcases hmax_mem with h2 | h2
      · exact h1
      · exact h1
      · have h1v : (min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = b'.val :=
          congrArg Fin.val h1
        have h2v : (max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = a'.val :=
          congrArg Fin.val h2
        omega
      · have h1v : (min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = b'.val :=
          congrArg Fin.val h1
        have h2v : (max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = b'.val :=
          congrArg Fin.val h2
        have hne : min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) ≠
            max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) :=
          min_lt_max.mpr ((sweepPerm n (k + 1) l).injective.ne ha1b1.ne) |>.ne
        exact absurd (h1.trans h2.symm) hne
    have hmax_eq : max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) = b' := by
      have hmax_mem : max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) ∈
          ({a', b'} : Finset (Fin (n + 1))) := by
        rw [← hset_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmax_mem
      rcases hmax_mem with h2 | h2
      · have h1v : (min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = a'.val :=
          congrArg Fin.val hmin_eq
        have h2v : (max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1)).val = a'.val :=
          congrArg Fin.val h2
        have hne : min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) ≠
            max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1) :=
          min_lt_max.mpr ((sweepPerm n (k + 1) l).injective.ne ha1b1.ne) |>.ne
        exact absurd (hmin_eq.trans h2.symm) hne
      · exact h2
    have hgen_eq :
        (⟨pureBraidGen (min (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1))
            (max (sweepPerm n (k + 1) l a1) (sweepPerm n (k + 1) l b1))
            (min_lt_max.mpr ((sweepPerm n (k + 1) l).injective.ne ha1b1.ne)),
          pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup (n + 1)) =
        ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ := by
      ext
      dsimp only
      congr 1
    rw [hconj_comp]
    exact (hstep1_map.trans hstep2).trans (hgen_eq ▸ IsConj.refl _)

private lemma downSweep_comm_pureBraidGen_of_gt {n : ℕ} :
    ∀ (l k : ℕ) (_hkl : k + l ≤ n - 1) {a b : Fin n} (hab : a < b) (_hb : b.val < k),
      downSweep n k l * pureBraidGen a b hab * (downSweep n k l)⁻¹ = pureBraidGen a b hab
  | 0, _, _, _, _, _, _ => by simp
  | l + 1, k, hkl, a, b, hab, hb => by
    rw [downSweep_succ_left n k l (by omega)]
    have ih := downSweep_comm_pureBraidGen_of_gt l (k + 1) (by omega) hab (by omega)
    calc (downSweep n (k + 1) l * sigma ⟨k, by omega⟩) * pureBraidGen a b hab *
          (downSweep n (k + 1) l * sigma ⟨k, by omega⟩)⁻¹
        = downSweep n (k + 1) l * (sigma ⟨k, by omega⟩ * pureBraidGen a b hab *
            (sigma ⟨k, by omega⟩)⁻¹) * (downSweep n (k + 1) l)⁻¹ := by group
      _ = downSweep n (k + 1) l * pureBraidGen a b hab * (downSweep n (k + 1) l)⁻¹ := by
          rw [sigma_comm_pureBraidGen_of_gt ⟨k, by omega⟩ hab hb]
      _ = pureBraidGen a b hab := ih

private lemma downSweep_conj_pureBraidGen_right {n : ℕ} :
    ∀ (l k : ℕ) (_hkl : k + l ≤ n) {a b : Fin n} (hab : a < b)
      (_ha : a.val < k) (_hb : k ≤ b.val) (_hbl : b.val < k + l),
      downSweep (n + 1) k l * pureBraidGen a.castSucc b.succ
          (Fin.castSucc_lt_succ_iff.mpr hab.le) * (downSweep (n + 1) k l)⁻¹ =
        pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab)
  | 0, _, _, _, _, _, ha, hb, hbl => by omega
  | l + 1, k, hkl, a, b, hab, ha, hb, hbl => by
    have hab_lt : a.val < b.val := hab
    have ha_lt : a.val < n := a.isLt
    have hb_lt : b.val < n := b.isLt
    have ha_succ : a.val < k + 1 := Nat.lt_succ_of_lt ha
    have hbl_succ : b.val < (k + 1) + l := by have := hb; omega
    rw [downSweep_succ_left (n + 1) k l (by omega)]
    by_cases hkb : k < b.val
    · have ih := downSweep_conj_pureBraidGen_right l (k + 1) (by omega) hab
        ha_succ hkb hbl_succ
      have hcomm := sigma_comm_pureBraidGen_between ⟨k, by omega⟩
        (Fin.castSucc_lt_succ_iff.mpr hab.le)
        (show a.castSucc.val < k by simp only [Fin.val_castSucc]; exact ha)
        (show k + 1 < b.succ.val by simp only [Fin.val_succ]; omega)
      calc (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩) *
            pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
            (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩)⁻¹
          = downSweep (n + 1) (k + 1) l *
              (sigma ⟨k, by omega⟩ *
                pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
                (sigma ⟨k, by omega⟩)⁻¹) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by group
        _ = downSweep (n + 1) (k + 1) l *
              pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by rw [hcomm]
        _ = pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) := ih
    · have hkb_eq : k = b.val := by omega
      have hstep := sigma_conj_pureBraidGen_right ⟨k, by omega⟩
        (Fin.castSucc_lt_succ_iff.mpr hab.le)
        (show a.castSucc.val < k by simp only [Fin.val_castSucc]; exact ha)
        (show k + 1 = b.succ.val by simp only [Fin.val_succ]; omega)
      have hb_fin : (⟨k, by omega⟩ : Fin (n + 1)) = b.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; exact hkb_eq)
      have hcomm := downSweep_comm_pureBraidGen_of_gt l (k + 1) (by omega)
        (Fin.castSucc_lt_castSucc_iff.mpr hab)
        (show b.castSucc.val < k + 1 by simp only [Fin.val_castSucc]; omega)
      calc (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩) *
            pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
            (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩)⁻¹
          = downSweep (n + 1) (k + 1) l *
              (sigma ⟨k, by omega⟩ *
                pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
                (sigma ⟨k, by omega⟩)⁻¹) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by group
        _ = downSweep (n + 1) (k + 1) l *
              pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by rw [hstep]; simp only [hb_fin]
        _ = pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) := hcomm

private lemma downSweep_conj_pureBraidGen_both {n : ℕ} :
    ∀ (l k : ℕ) (_hkl : k + l ≤ n) {a b : Fin n} (hab : a < b)
      (_ha : k ≤ a.val) (_hbl : b.val < k + l),
      downSweep (n + 1) k l * pureBraidGen a.succ b.succ
          (Fin.succ_lt_succ_iff.mpr hab) * (downSweep (n + 1) k l)⁻¹ =
        pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab)
  | 0, _, _, a, b, hab, _ha, hbl => by
    have : a.val < b.val := hab
    omega
  | l + 1, k, hkl, a, b, hab, ha, hbl => by
    have hab_lt : a.val < b.val := hab
    have ha_lt : a.val < n := a.isLt
    have hb_lt : b.val < n := b.isLt
    rw [downSweep_succ_left (n + 1) k l (by omega)]
    by_cases hka : k < a.val
    · have ih := downSweep_conj_pureBraidGen_both l (k + 1) (by omega) hab
        hka (by omega)
      have hcomm := sigma_comm_pureBraidGen_of_lt ⟨k, by omega⟩
        (Fin.succ_lt_succ_iff.mpr hab)
        (show k + 1 < a.succ.val by simp only [Fin.val_succ]; omega)
      calc (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩) *
            pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
            (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩)⁻¹
          = downSweep (n + 1) (k + 1) l *
              (sigma ⟨k, by omega⟩ *
                pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
                (sigma ⟨k, by omega⟩)⁻¹) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by group
        _ = downSweep (n + 1) (k + 1) l *
              pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by rw [hcomm]
        _ = pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) := ih
    · have hka_eq : k = a.val := by omega
      have hraw := pureBraidGen_step_left (n := n + 1) (i := a.castSucc) (j := b.succ)
        (show a.castSucc.val + 1 < b.succ.val by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hk_lt1 : k < n + 1 - 1 := by omega
      have ha_lt1 : a.castSucc.val < n + 1 - 1 := by simp only [Fin.val_castSucc]; omega
      have hasucc_fin : (⟨a.val + 1, by omega⟩ : Fin (n + 1)) = a.succ :=
        Fin.ext (by simp only [Fin.val_succ])
      have hk_fin : (⟨k, hk_lt1⟩ : Fin (n + 1 - 1)) = ⟨a.castSucc.val, ha_lt1⟩ :=
        Fin.ext (show (⟨k, hk_lt1⟩ : Fin (n + 1 - 1)).val = a.castSucc.val by
          simp only [Fin.val_castSucc]; exact hka_eq)
      have hstep : sigma ⟨k, by omega⟩ *
          pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
          (sigma ⟨k, by omega⟩)⁻¹ =
          pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) := by
        simpa only [hk_fin, Fin.val_castSucc, hasucc_fin] using hraw.symm
      have hmid := downSweep_conj_pureBraidGen_right l (k + 1) (by omega) hab
        (by omega) (by omega) (by omega)
      calc (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩) *
            pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
            (downSweep (n + 1) (k + 1) l * sigma ⟨k, by omega⟩)⁻¹
          = downSweep (n + 1) (k + 1) l *
              (sigma ⟨k, by omega⟩ *
                pureBraidGen a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) *
                (sigma ⟨k, by omega⟩)⁻¹) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by group
        _ = downSweep (n + 1) (k + 1) l *
              pureBraidGen a.castSucc b.succ (Fin.castSucc_lt_succ_iff.mpr hab.le) *
              (downSweep (n + 1) (k + 1) l)⁻¹ := by rw [hstep]
        _ = pureBraidGen a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab) := hmid

/-- Deleting strand `k` annihilates `pureBraidGen i j hij` whenever `i = k` or `j = k`. -/
theorem deleteStrandHom_pureBraidGen_of_eq {n : ℕ} (k : Fin (n + 1)) {i j : Fin (n + 1)}
    (hij : i < j) (hk : i = k ∨ j = k) :
    deleteStrandHom k ⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ = 1 := by
  have hk_lt : k.val < n + 1 := k.isLt
  have hnk : k.val + (n - k.val) ≤ n := by omega
  have hconj := downSweep_conj_pureBraidGen_isConj (n - k.val) k.val hnk hij
  dsimp only at hconj
  set σ := sweepPerm n k.val (n - k.val)
  set a' := min (σ i) (σ j)
  set b' := max (σ i) (σ j)
  have ha'b' : a' < b' := min_lt_max.mpr (σ.injective.ne hij.ne)
  have hσk : σ k = Fin.last n := by
    have h1 := sweepPerm_apply_self (n - k.val) k.val hnk
    have h2 : (⟨k.val + (n - k.val), by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (show (⟨k.val + (n - k.val), by omega⟩ : Fin (n + 1)).val =
        (Fin.last n).val by simp only [Fin.val_last]; omega)
    exact h1.trans h2
  have hb'_last : b' = Fin.last n := by
    apply le_antisymm (Fin.le_last _)
    rcases hk with rfl | rfl
    · rw [← hσk]
      exact le_max_left _ _
    · rw [← hσk]
      exact le_max_right _ _
  have ha'_lt : a'.val < n := by
    have hlt : a'.val < b'.val := ha'b'
    rw [hb'_last, Fin.val_last] at hlt
    exact hlt
  have hdel_target :
      deleteLastHom n
        ⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ = 1 := by
    have hval : pureBraidGen a' b' ha'b' =
        pureLastHom n (FreeGroup.of ⟨a'.val, ha'_lt⟩)⁻¹ := by
      rw [map_inv, pureLastHom_of, pureLastGen_def, inv_inv]
      congr 1
    have hgen_eq :
        (⟨pureBraidGen a' b' ha'b', pureBraidGen_mem_pureSubgroup a' b' ha'b'⟩ :
          pureSubgroup (n + 1)) =
        ⟨pureLastHom n (FreeGroup.of ⟨a'.val, ha'_lt⟩)⁻¹, pureLastHom_mem_pureSubgroup _⟩ :=
      Subtype.ext hval
    rw [hgen_eq, deleteLastHom_pureLastHom]
  have hmap_conj := isConj_map (deleteLastHom n) hconj
  rw [hdel_target] at hmap_conj
  exact isConj_one_left.mp hmap_conj

/-- Deleting strand `k` maps `pureBraidGen (Fin.succAbove k a) (Fin.succAbove k b)` to
`pureBraidGen a b`. -/
theorem deleteStrandHom_pureBraidGen_succAbove {n : ℕ} (k : Fin (n + 1)) {a b : Fin n}
    (hab : a < b) :
    deleteStrandHom k
      ⟨pureBraidGen (Fin.succAbove k a) (Fin.succAbove k b)
        (Fin.succAbove_lt_succAbove_iff.mpr hab),
       pureBraidGen_mem_pureSubgroup _ _ _⟩ =
      ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ := by
  have hab_lt : a.val < b.val := hab
  have ha_lt : a.val < n := a.isLt
  have hb_lt : b.val < n := b.isLt
  have hk_lt : k.val < n + 1 := k.isLt
  rw [deleteStrandHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, deleteLastHom_eq_iff,
    coe_pureConjAut_apply]
  refine ⟨1, ?_⟩
  rw [map_one, one_mul, castSuccHom_pureBraidGen]
  by_cases hbk : b.castSucc < k
  · have hbk' : b.val < k.val := hbk
    have hak : a.castSucc < k := lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hab) hbk
    simp only [Fin.succAbove_of_castSucc_lt k a hak, Fin.succAbove_of_castSucc_lt k b hbk]
    exact downSweep_comm_pureBraidGen_of_gt (n - k.val) k.val (by omega) _
      (show b.castSucc.val < k.val by simp only [Fin.val_castSucc]; omega)
  · rw [not_lt] at hbk
    have hbk' : k.val ≤ b.val := hbk
    by_cases hak : a.castSucc < k
    · have hak' : a.val < k.val := hak
      simp only [Fin.succAbove_of_castSucc_lt k a hak, Fin.succAbove_of_le_castSucc k b hbk]
      exact downSweep_conj_pureBraidGen_right (n - k.val) k.val (by omega) hab
        hak' hbk' (by omega)
    · rw [not_lt] at hak
      have hak' : k.val ≤ a.val := hak
      simp only [Fin.succAbove_of_le_castSucc k a hak, Fin.succAbove_of_le_castSucc k b hbk]
      exact downSweep_conj_pureBraidGen_both (n - k.val) k.val (by omega) hab
        hak' (by omega)

private def unsuccAbove {n : ℕ} (k y : Fin (n + 2)) : Fin (n + 1) :=
  if h : y < k then
    ⟨y.val, by have := k.isLt; omega⟩
  else
    ⟨y.val - 1, by have := y.isLt; omega⟩

private lemma succAbove_unsuccAbove {n : ℕ} (k y : Fin (n + 2)) (hy : y ≠ k) :
    k.succAbove (unsuccAbove k y) = y := by
  have hy_lt : y.val < n + 2 := y.isLt
  have hk_lt : k.val < n + 2 := k.isLt
  by_cases h : y < k
  · have h' : y.val < k.val := h
    have hcast : (⟨y.val, by omega⟩ : Fin (n + 1)).castSucc < k := by
      rw [Fin.lt_def, Fin.val_castSucc]; exact h'
    simp only [unsuccAbove, dite_eq_left h, Fin.succAbove_of_castSucc_lt k _ hcast]
    exact Fin.ext rfl
  · have h' : k.val < y.val := by
      have hle : k.val ≤ y.val := Nat.not_lt.mp h
      have hne : y.val ≠ k.val := fun heq ↦ hy (Fin.ext heq)
      omega
    have hy1_lt : y.val - 1 < n + 1 := by omega
    have hy1_succ : (y.val - 1) + 1 = y.val := by omega
    have hle_nat : k.val ≤ y.val - 1 := by omega
    have hcast : k ≤ (⟨y.val - 1, hy1_lt⟩ : Fin (n + 1)).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]; exact hle_nat
    simp only [unsuccAbove, dite_eq_right h, Fin.succAbove_of_le_castSucc k _ hcast]
    exact Fin.ext (by simp only [Fin.val_succ]; exact hy1_succ)

private def predAboveOrderEmb {n : ℕ} (k : Fin (n + 2)) {m : ℕ} (f : Fin m ↪o Fin (n + 2))
    (hk : k ∉ Set.range f) : Fin m ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun x ↦ unsuccAbove k (f x)) fun x y hxy ↦ by
    rw [← Fin.succAbove_lt_succAbove_iff (p := k),
      succAbove_unsuccAbove k (f x) (fun h ↦ hk ⟨x, h⟩),
      succAbove_unsuccAbove k (f y) (fun h ↦ hk ⟨y, h⟩)]
    exact f.strictMono hxy

private lemma succAbove_predAboveOrderEmb {n : ℕ} (k : Fin (n + 2)) {m : ℕ}
    (f : Fin m ↪o Fin (n + 2)) (hk : k ∉ Set.range f) (x : Fin m) :
    Fin.succAbove k (predAboveOrderEmb k f hk x) = f x :=
  succAbove_unsuccAbove k (f x) (fun h ↦ hk ⟨x, h⟩)

private noncomputable def omittedFin {n : ℕ} {m : ℕ} (f : Fin m ↪o Fin (n + 1)) (hm : m ≤ n) :
    {k : Fin (n + 1) // k ∉ Set.range f} := by
  classical
  have hne : (Finset.univ \ Finset.univ.image f).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (n + 1))) ⊆ Finset.univ.image f :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have himg : (Finset.univ.image f).card ≤ m := by
      calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
    omega
  refine ⟨(Finset.univ \ Finset.univ.image f).min' hne, ?_⟩
  have hmem := Finset.min'_mem (Finset.univ \ Finset.univ.image f) hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
  rintro ⟨x, hx⟩
  exact hmem (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)

private lemma orderEmbedding_fin_self_eq_refl {m : ℕ} (f : Fin m ↪o Fin m) :
    f = RelEmbedding.refl (· ≤ ·) := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
  have hle : ∀ (k : ℕ) (hk : k < m), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hlt : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val :=
        f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih := ih hk'
      omega
  have hsum : ∑ x : Fin m, (f x).val = ∑ x : Fin m, x.val :=
    Fintype.sum_bijective f hbij _ _ (fun _ ↦ rfl)
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun x _ ↦ hle x.val x.isLt)).mp hsum.symm
  ext x
  exact (heq x (Finset.mem_univ x)).symm

private def pureSubgroupCast {m n : ℕ} (h : m = n) : pureSubgroup n →* pureSubgroup m := by
  subst h
  exact MonoidHom.id _

private lemma pureSubgroupCast_rfl (n : ℕ) :
    pureSubgroupCast (rfl : n = n) = MonoidHom.id (pureSubgroup n) :=
  rfl

/-- Functorial strand-forgetting homomorphism `pureSubgroup n →* pureSubgroup m` induced by an
order-preserving strand selection `f : Fin m ↪o Fin n`. -/
noncomputable def forgetStrandsHom :
    {m n : ℕ} → (Fin m ↪o Fin n) → (pureSubgroup n →* pureSubgroup m)
  | _, 0, _ => 1
  | m, 1, _ =>
    if h : m = 1 then
      pureSubgroupCast h
    else
      1
  | m, n + 2, f =>
    if h : m = n + 2 then
      pureSubgroupCast h
    else
      let hm : m ≤ n + 1 := by
        have hcard := Fintype.card_le_of_embedding f.toEmbedding
        simp only [Fintype.card_fin] at hcard
        omega
      let k := omittedFin f hm
      (forgetStrandsHom (predAboveOrderEmb k.val f k.property)).comp (deleteStrandHom k.val)

/-- `forgetStrandsHom` maps a Markov–Artin generator `pureBraidGen i j hij` (`i < j`) to
`pureBraidGen a b hab` when `f a = i` and `f b = j`, and to `1` when `i` or `j` lies outside
`Set.range f`. -/
theorem forgetStrandsHom_pureBraidGen :
    ∀ {m n : ℕ} (f : Fin m ↪o Fin n) {i j : Fin n} (hij : i < j),
      (∀ (a b : Fin m) (hab : a < b), f a = i → f b = j →
        forgetStrandsHom f ⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ =
          ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩) ∧
      (i ∉ Set.range f ∨ j ∉ Set.range f →
        forgetStrandsHom f ⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ = 1)
  | _, 0, _, i, _, _ => i.elim0
  | _, 1, _, i, j, hij =>
    absurd hij (by fin_cases i; fin_cases j; decide)
  | m, n + 2, f, i, j, hij => by
    unfold forgetStrandsHom
    split_ifs with h
    · subst h
      rw [pureSubgroupCast_rfl, MonoidHom.id_apply]
      have hf : f = RelEmbedding.refl (· ≤ ·) := orderEmbedding_fin_self_eq_refl f
      subst hf
      refine ⟨fun a b hab ha hb ↦ ?_, fun hor ↦ ?_⟩
      · simp only [RelEmbedding.refl_apply] at ha hb
        subst ha hb
        rfl
      · rcases hor with hi | hj
        · exact absurd ⟨i, rfl⟩ hi
        · exact absurd ⟨j, rfl⟩ hj
    · set hm : m ≤ n + 1 := by
        have hcard := Fintype.card_le_of_embedding f.toEmbedding
        simp only [Fintype.card_fin] at hcard
        omega
      set k := omittedFin f hm
      set f' := predAboveOrderEmb k.val f k.property
      have ih := @forgetStrandsHom_pureBraidGen m (n + 1) f'
      refine ⟨fun a b hab ha hb ↦ ?_, fun hor ↦ ?_⟩
      · have hi_eq : Fin.succAbove k.val (f' a) = i :=
          (succAbove_predAboveOrderEmb k.val f k.property a).trans ha
        have hj_eq : Fin.succAbove k.val (f' b) = j :=
          (succAbove_predAboveOrderEmb k.val f k.property b).trans hb
        have hdel :
            deleteStrandHom k.val ⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ =
              ⟨pureBraidGen (f' a) (f' b) (f'.strictMono hab),
                pureBraidGen_mem_pureSubgroup _ _ _⟩ := by
          have hsub := deleteStrandHom_pureBraidGen_succAbove k.val (f'.strictMono hab)
          have heq :
              (⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ :
                pureSubgroup (n + 2)) =
                ⟨pureBraidGen (Fin.succAbove k.val (f' a)) (Fin.succAbove k.val (f' b))
                  (Fin.succAbove_lt_succAbove_iff.mpr (f'.strictMono hab)),
                  pureBraidGen_mem_pureSubgroup _ _ _⟩ := by
            ext
            simp [hi_eq, hj_eq]
          rw [heq]
          exact hsub
        rw [MonoidHom.comp_apply, hdel]
        exact (ih (f'.strictMono hab)).1 a b hab rfl rfl
      · by_cases hik : i = k.val ∨ j = k.val
        · rw [MonoidHom.comp_apply, deleteStrandHom_pureBraidGen_of_eq k.val hij hik, map_one]
        · push Not at hik
          obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin (n + 1), Fin.succAbove k.val a₀ = i :=
            ⟨unsuccAbove k.val i, succAbove_unsuccAbove k.val i hik.1⟩
          obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin (n + 1), Fin.succAbove k.val b₀ = j :=
            ⟨unsuccAbove k.val j, succAbove_unsuccAbove k.val j hik.2⟩
          have hab₀ : a₀ < b₀ :=
            Fin.succAbove_lt_succAbove_iff.mp (by rw [ha₀, hb₀]; exact hij)
          have hdel :
              deleteStrandHom k.val ⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ =
                ⟨pureBraidGen a₀ b₀ hab₀, pureBraidGen_mem_pureSubgroup a₀ b₀ hab₀⟩ := by
            have hsub := deleteStrandHom_pureBraidGen_succAbove k.val hab₀
            have heq :
                (⟨pureBraidGen i j hij, pureBraidGen_mem_pureSubgroup i j hij⟩ :
                  pureSubgroup (n + 2)) =
                  ⟨pureBraidGen (Fin.succAbove k.val a₀) (Fin.succAbove k.val b₀)
                    (Fin.succAbove_lt_succAbove_iff.mpr hab₀),
                    pureBraidGen_mem_pureSubgroup _ _ _⟩ := by
              ext
              simp [ha₀, hb₀]
            rw [heq]
            exact hsub
          rw [MonoidHom.comp_apply, hdel]
          refine (ih hab₀).2 ?_
          rcases hor with hi | hj
          · left
            rintro ⟨x, hx⟩
            apply hi
            refine ⟨x, ?_⟩
            rw [← ha₀, ← hx, succAbove_predAboveOrderEmb]
          · right
            rintro ⟨x, hx⟩
            apply hj
            refine ⟨x, ?_⟩
            rw [← hb₀, ← hx, succAbove_predAboveOrderEmb]

/-- `forgetStrandsHom` preserves the identity order embedding `RelEmbedding.refl (· ≤ ·)`. -/
@[simp, grind =]
theorem forgetStrandsHom_refl (n : ℕ) :
    forgetStrandsHom (RelEmbedding.refl (· ≤ ·) : Fin n ↪o Fin n) =
      MonoidHom.id (pureSubgroup n) := by
  ext ⟨b, hb⟩
  rw [pureSubgroup_eq_closure] at hb
  induction hb using Subgroup.closure_induction with
  | mem _ hgen =>
    rcases hgen with ⟨i, j, hij, rfl⟩
    exact congrArg Subtype.val
      ((forgetStrandsHom_pureBraidGen (RelEmbedding.refl (· ≤ ·)) hij).1 i j hij rfl rfl)
  | one =>
    rw [show (⟨1, hb⟩ : pureSubgroup n) = 1 from rfl, map_one, map_one]
  | mul x y hx hy ih1 ih2 =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hy' : y ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hy
    have hmul : (⟨x * y, Subgroup.mul_mem _ hx' hy'⟩ : pureSubgroup n) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [hmul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, ih1 hx', ih2 hy']
  | inv x hx ih =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hinv : (⟨x⁻¹, Subgroup.inv_mem _ hx'⟩ : pureSubgroup n) = ⟨x, hx'⟩⁻¹ := rfl
    rw [hinv, map_inv, map_inv, Subgroup.coe_inv, Subgroup.coe_inv, ih hx']

/-- `forgetStrandsHom` is contravariantly functorial under composition of order embeddings:
`forgetStrandsHom (f.trans g) = (forgetStrandsHom f).comp (forgetStrandsHom g)`. -/
theorem forgetStrandsHom_trans {k m n : ℕ} (f : Fin k ↪o Fin m) (g : Fin m ↪o Fin n) :
    forgetStrandsHom (f.trans g) = (forgetStrandsHom f).comp (forgetStrandsHom g) := by
  ext ⟨b, hb⟩
  rw [pureSubgroup_eq_closure] at hb
  induction hb using Subgroup.closure_induction with
  | mem _ hgen =>
    rcases hgen with ⟨i, j, hij, rfl⟩
    by_cases hrange : i ∈ Set.range (f.trans g) ∧ j ∈ Set.range (f.trans g)
    · obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := hrange
      have hac : a < c := (OrderEmbedding.lt_iff_lt (f.trans g)).mp (by rw [ha, hc]; exact hij)
      rw [MonoidHom.comp_apply,
        (forgetStrandsHom_pureBraidGen (f.trans g) hij).1 a c hac ha hc,
        (forgetStrandsHom_pureBraidGen g hij).1 (f a) (f c) (f.strictMono hac) ha hc,
        (forgetStrandsHom_pureBraidGen f (f.strictMono hac)).1 a c hac rfl rfl]
    · have hor : i ∉ Set.range (f.trans g) ∨ j ∉ Set.range (f.trans g) := by
        by_cases hi : i ∈ Set.range (f.trans g)
        · exact Or.inr fun hj ↦ hrange ⟨hi, hj⟩
        · exact Or.inl hi
      rw [MonoidHom.comp_apply, (forgetStrandsHom_pureBraidGen (f.trans g) hij).2 hor]
      by_cases hgr : i ∈ Set.range g ∧ j ∈ Set.range g
      · obtain ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ := hgr
        have hac' : a' < c' := (OrderEmbedding.lt_iff_lt g).mp (by rw [ha', hc']; exact hij)
        rw [(forgetStrandsHom_pureBraidGen g hij).1 a' c' hac' ha' hc']
        refine congrArg Subtype.val (((forgetStrandsHom_pureBraidGen f hac').2 ?_).symm)
        rcases hor with hi | hj
        · exact Or.inl fun ⟨a, ha⟩ ↦ hi ⟨a, by simp [ha, ha']⟩
        · exact Or.inr fun ⟨c, hc⟩ ↦ hj ⟨c, by simp [hc, hc']⟩
      · have hor_g : i ∉ Set.range g ∨ j ∉ Set.range g := by
          by_cases hi : i ∈ Set.range g
          · exact Or.inr fun hj ↦ hgr ⟨hi, hj⟩
          · exact Or.inl hi
        rw [(forgetStrandsHom_pureBraidGen g hij).2 hor_g, map_one]
  | one =>
    rw [show (⟨1, hb⟩ : pureSubgroup n) = 1 from rfl, map_one, map_one]
  | mul x y hx hy ih1 ih2 =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hy' : y ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hy
    have hmul : (⟨x * y, Subgroup.mul_mem _ hx' hy'⟩ : pureSubgroup n) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [hmul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, ih1 hx', ih2 hy']
  | inv x hx ih =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hinv : (⟨x⁻¹, Subgroup.inv_mem _ hx'⟩ : pureSubgroup n) = ⟨x, hx'⟩⁻¹ := rfl
    rw [hinv, map_inv, map_inv, Subgroup.coe_inv, Subgroup.coe_inv, ih hx']

end StrandForgetting

/-! ### 2. Pairwise Linking Numbers and Unlinked Pure Braids -/

section LinkingNumber

/-- The unique order-preserving embedding `Fin 2 ↪o Fin n` selecting strands `i < j`. -/
def pairOrderEmb {n : ℕ} (i j : Fin n) (hij : i < j) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun x ↦ if x = 0 then i else j) fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all

@[simp, grind =]
theorem pairOrderEmb_zero {n : ℕ} (i j : Fin n) (hij : i < j) : pairOrderEmb i j hij 0 = i :=
  (rfl)

@[simp, grind =]
theorem pairOrderEmb_one {n : ℕ} (i j : Fin n) (hij : i < j) : pairOrderEmb i j hij 1 = j :=
  (rfl)

private lemma even_exponentSum_pureSubgroup_two (q : pureSubgroup 2) :
    Even (ArtinGroup.exponentSum (CoxeterMatrix.A 1) q.val).toAdd := by
  obtain ⟨b, hb⟩ := q
  rw [pureSubgroup_eq_closure] at hb
  induction hb using Subgroup.closure_induction with
  | mem _ hgen =>
    rcases hgen with ⟨a, c, hac, rfl⟩
    rw [exponentSum_pureBraidGen (n := 2)]
    exact even_two
  | one => simp
  | mul x y hx hy ih1 ih2 =>
    have hx' : x ∈ pureSubgroup 2 := by rw [pureSubgroup_eq_closure]; exact hx
    have hy' : y ∈ pureSubgroup 2 := by rw [pureSubgroup_eq_closure]; exact hy
    rw [map_mul, toAdd_mul]
    exact (ih1 hx').add (ih2 hy')
  | inv x hx ih =>
    have hx' : x ∈ pureSubgroup 2 := by rw [pureSubgroup_eq_closure]; exact hx
    rw [map_inv, toAdd_inv]
    exact (ih hx').neg

/-- The pairwise linking number of strands `i < j` in a pure braid `p : pureSubgroup n`, defined as
half the Artin exponent sum of the 2-strand subbraid `forgetStrandsHom (pairOrderEmb i j hij) p`. -/
noncomputable def linkingNumber {n : ℕ} (p : pureSubgroup n) (i j : Fin n) (hij : i < j) : ℤ :=
  (ArtinGroup.exponentSum (CoxeterMatrix.A 1)
    (forgetStrandsHom (pairOrderEmb i j hij) p).val).toAdd / 2

/-- Twice the linking number equals the Artin exponent sum of the 2-strand subbraid. -/
theorem two_mul_linkingNumber_eq_exponentSum {n : ℕ} (p : pureSubgroup n) (i j : Fin n)
    (hij : i < j) :
    2 * linkingNumber p i j hij =
      (ArtinGroup.exponentSum (CoxeterMatrix.A 1)
        (forgetStrandsHom (pairOrderEmb i j hij) p).val).toAdd := by
  rw [linkingNumber]
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_exponentSum_pureSubgroup_two _))

/-- Linking number of the identity pure braid vanishes on every pair of strands. -/
@[simp, grind =]
theorem linkingNumber_one {n : ℕ} (i j : Fin n) (hij : i < j) :
    linkingNumber (1 : pureSubgroup n) i j hij = 0 := by
  simp [linkingNumber]

/-- Linking number is additive under pure braid multiplication. -/
@[simp, grind =]
theorem linkingNumber_mul {n : ℕ} (p q : pureSubgroup n) (i j : Fin n) (hij : i < j) :
    linkingNumber (p * q) i j hij = linkingNumber p i j hij + linkingNumber q i j hij := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, two_mul_linkingNumber_eq_exponentSum, two_mul_linkingNumber_eq_exponentSum,
    two_mul_linkingNumber_eq_exponentSum, map_mul, Subgroup.coe_mul, map_mul, toAdd_mul]

/-- Linking number negates under pure braid inversion. -/
@[simp, grind =]
theorem linkingNumber_inv {n : ℕ} (p : pureSubgroup n) (i j : Fin n) (hij : i < j) :
    linkingNumber p⁻¹ i j hij = -linkingNumber p i j hij := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_neg, two_mul_linkingNumber_eq_exponentSum, two_mul_linkingNumber_eq_exponentSum,
    map_inv, Subgroup.coe_inv, map_inv, toAdd_inv]

/-- Linking number of the Markov–Artin generator `pureBraidGen a b hab` (`a < b`) on strands
`i < j` equals `1` if `(a, b) = (i, j)` and `0` otherwise. -/
@[simp, grind =]
theorem linkingNumber_pureBraidGen {n : ℕ} {a b i j : Fin n} (hab : a < b) (hij : i < j) :
    linkingNumber ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ i j hij =
      if a = i ∧ b = j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [linkingNumber,
      (forgetStrandsHom_pureBraidGen (pairOrderEmb a b hab) hab).1 0 1 (by decide) rfl rfl,
      exponentSum_pureBraidGen (n := 2)]
    rfl
  · have hor : a ∉ Set.range (pairOrderEmb i j hij) ∨ b ∉ Set.range (pairOrderEmb i j hij) := by
      by_cases ha : a ∈ Set.range (pairOrderEmb i j hij)
      · right
        rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := ha
        fin_cases x <;> fin_cases y
        · change i = a at hx; change i = b at hy
          exact absurd (hx ▸ hy ▸ hab) (lt_irrefl _)
        · change i = a at hx; change j = b at hy
          exact h ⟨hx.symm, hy.symm⟩
        · change j = a at hx; change i = b at hy
          exact absurd (lt_trans hij (hx ▸ hy ▸ hab)) (lt_irrefl _)
        · change j = a at hx; change j = b at hy
          exact absurd (hx ▸ hy ▸ hab) (lt_irrefl _)
      · exact Or.inl ha
    rw [linkingNumber, (forgetStrandsHom_pureBraidGen (pairOrderEmb i j hij) hab).2 hor]
    simp

/-- Linking number of a full twist `sigma r ^ 2` on strands `i < j` equals `1` when `{i, j}` are
the two strands `{r, r + 1}` and `0` otherwise. -/
theorem linkingNumber_sigma_sq {n : ℕ} (r : Fin (n - 1)) {i j : Fin n} (hij : i < j) :
    linkingNumber ⟨sigma r ^ 2, sigma_sq_mem_pureSubgroup r⟩ i j hij =
      if i = strand r ∧ j = strandSucc r then 1 else 0 := by
  have hstrand : strand r < strandSucc r := by
    rw [Fin.lt_def, val_strand, val_strandSucc]
    exact Nat.lt_succ_self r.val
  have hidx : (⟨(strand r).val, by have := (strand r).isLt; omega⟩ : Fin (n - 1)) = r :=
    Fin.ext (val_strand r)
  have hp : (⟨sigma r ^ 2, sigma_sq_mem_pureSubgroup r⟩ : pureSubgroup n) =
      ⟨pureBraidGen (strand r) (strandSucc r) hstrand,
        pureBraidGen_mem_pureSubgroup _ _ _⟩ := by
    ext
    dsimp only
    rw [pureBraidGen_of_succ hstrand (by rw [val_strand, val_strandSucc]), hidx]
  rw [hp, linkingNumber_pureBraidGen]
  simp only [eq_comm]

/-- A pure braid `p : pureSubgroup n` is *unlinked* if all pairwise linking numbers vanish. -/
@[expose] def IsUnlinked {n : ℕ} (p : pureSubgroup n) : Prop :=
  ∀ (i j : Fin n) (hij : i < j), linkingNumber p i j hij = 0

/-- The identity pure braid is unlinked. -/
theorem isUnlinked_one (n : ℕ) : IsUnlinked (1 : pureSubgroup n) := fun _ _ _ ↦ by simp

/-- The product of two unlinked pure braids is unlinked. -/
theorem IsUnlinked.mul {n : ℕ} {p q : pureSubgroup n} (hp : IsUnlinked p) (hq : IsUnlinked q) :
    IsUnlinked (p * q) := fun i j hij ↦ by
  simp [hp i j hij, hq i j hij]

/-- The inverse of an unlinked pure braid is unlinked. -/
theorem IsUnlinked.inv {n : ℕ} {p : pureSubgroup n} (hp : IsUnlinked p) :
    IsUnlinked p⁻¹ := fun i j hij ↦ by
  simp [hp i j hij]

/-- Passing to any sub-collection of strands preserves `IsUnlinked`. -/
theorem IsUnlinked.forgetStrandsHom {m n : ℕ} (f : Fin m ↪o Fin n) {p : pureSubgroup n}
    (hp : IsUnlinked p) : IsUnlinked (forgetStrandsHom f p) := fun a b hab ↦ by
  rw [linkingNumber, ← MonoidHom.comp_apply, ← forgetStrandsHom_trans]
  have heq : (pairOrderEmb a b hab).trans f =
      pairOrderEmb (f a) (f b) (f.strictMono hab) := by
    ext x
    fin_cases x <;> rfl
  rw [heq]
  exact hp (f a) (f b) (f.strictMono hab)

end LinkingNumber

end TauCeti.BraidGroup
