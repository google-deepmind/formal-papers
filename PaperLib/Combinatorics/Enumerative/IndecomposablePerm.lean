module

public import PaperLib.Dynamics.Surface.KeaneMinimality
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Prefix Stabilization Cuts and Indecomposable Permutations

This module develops minimal prefix-stabilized cuts (`Equiv.Perm.prefixMinCut`,
`Equiv.Perm.prefixStabilizedSize`) for permutations in `Equiv.Perm (Fin n)`, bridges them to
`Dynamics.IsIrreduciblePerm` (`PaperLib.Dynamics.Surface.KeaneMinimality`), defines the finset
`Combinatorics.indecomposablePerms` of indecomposable permutations, and proves King's 2006
enumerative recurrence `|I_n| = n! - ∑_{i=1}^{n-1} |I_i| (n - i)!`.

## Main declarations

- `Equiv.Perm.prefixMinCut`, `Equiv.Perm.prefixStabilizedSize`, `Equiv.Perm.prefixMinCut_spec`,
  `Equiv.Perm.image_Iic_eq_iff_forall_le`, `Equiv.Perm.image_Iic_prefixMinCut`,
  `Equiv.Perm.prefixMinCut_eq_iff`, `Equiv.Perm.apply_zero_le_prefixMinCut`,
  `Equiv.Perm.prefixMinCut_eq_zero_iff`: minimal closed stabilized prefix cut and rank.
- `Equiv.Perm.isIrreduciblePerm_iff_forall_le`,
  `Equiv.Perm.isIrreduciblePerm_iff_prefixMinCut_add_one`,
  `Equiv.Perm.isIrreduciblePerm_iff_prefixStabilizedSize`,
  `Equiv.Perm.isIrreduciblePerm_of_apply_last_eq_zero`: equivalence bridges connecting prefix cuts
  with `Dynamics.IsIrreduciblePerm`.
- `Combinatorics.indecomposablePerms`, `Combinatorics.mem_indecomposablePerms`,
  `Combinatorics.sum_card_indecomposablePerms_mul_factorial`,
  `Combinatorics.card_indecomposablePerms_eq_factorial_sub`: finset of indecomposable permutations
  and King's 2006 decomposition recurrence.

## References

* Jonathan Parlett, *Fixed Point Homing Shuffles*, arXiv:2410.22548 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Equiv Finset

namespace Equiv.Perm

/-- `prefixMinCut w` is the smallest `k : Fin n` such that `w` maps `[0, k]` into `[0, k]`. -/
@[expose] def prefixMinCut {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Fin n :=
  (Finset.univ.filter (fun k : Fin n ↦ ∀ x ≤ k, w x ≤ k)).min'
    ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x _
      exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (w x).isLt)⟩

/-- Definitional unfolding of `prefixMinCut`. -/
theorem prefixMinCut_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w.prefixMinCut =
      (Finset.univ.filter (fun k : Fin n ↦ ∀ x ≤ k, w x ≤ k)).min'
        ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro x _
          exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (w x).isLt)⟩ := rfl

/-- Every index `x ≤ w.prefixMinCut` satisfies `w x ≤ w.prefixMinCut`. -/
theorem prefixMinCut_spec {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    ∀ x ≤ w.prefixMinCut, w x ≤ w.prefixMinCut := by
  intro x hx
  rw [prefixMinCut_def] at hx ⊢
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun k : Fin n ↦ ∀ y ≤ k, w y ≤ k)) _)).2 x hx

/-- A permutation preserves `[0, k]` pointwise iff `(Iic k).image w = Iic k`. -/
theorem image_Iic_eq_iff_forall_le {n : ℕ} (w : Perm (Fin n)) (k : Fin n) :
    (Finset.Iic k).image w = Finset.Iic k ↔ ∀ x ≤ k, w x ≤ k := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hmem : w x ∈ Finset.Iic k := h ▸ Finset.mem_image_of_mem w (Finset.mem_Iic.mpr hx)
    exact Finset.mem_Iic.mp hmem
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Iic.mpr (h x (Finset.mem_Iic.mp hx))
    · rw [Finset.card_image_of_injective _ w.injective]

/-- The image of `[0, w.prefixMinCut]` under `w` is `[0, w.prefixMinCut]`. -/
theorem image_Iic_prefixMinCut {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    (Finset.Iic w.prefixMinCut).image w = Finset.Iic w.prefixMinCut :=
  (image_Iic_eq_iff_forall_le w w.prefixMinCut).mpr (prefixMinCut_spec w)

/-- If `w` preserves `[0, k]`, then `w.prefixMinCut ≤ k`. -/
theorem prefixMinCut_le_of_forall {n : ℕ} [NeZero n] {w : Perm (Fin n)} {k : Fin n}
    (hk : ∀ x ≤ k, w x ≤ k) : w.prefixMinCut ≤ k :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

/-- Characterization of `w.prefixMinCut = k`. -/
theorem prefixMinCut_eq_iff {n : ℕ} [NeZero n] (w : Perm (Fin n)) (k : Fin n) :
    w.prefixMinCut = k ↔ (∀ x ≤ k, w x ≤ k) ∧ ∀ j < k, ¬ ∀ x ≤ j, w x ≤ j := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hmin⟩ ↦ ?_⟩
  · subst h
    refine ⟨prefixMinCut_spec w, fun j hj hforall ↦ ?_⟩
    exact hj.not_ge (prefixMinCut_le_of_forall hforall)
  · refine le_antisymm (prefixMinCut_le_of_forall hk) ?_
    by_contra hlt
    exact hmin w.prefixMinCut (not_le.mp hlt) (prefixMinCut_spec w)

/-- The image of `0` always satisfies `w 0 ≤ w.prefixMinCut`. -/
theorem apply_zero_le_prefixMinCut {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w 0 ≤ w.prefixMinCut :=
  prefixMinCut_spec w 0 (Fin.zero_le _)

/-- `w.prefixMinCut = 0` if and only if `w 0 = 0`. -/
theorem prefixMinCut_eq_zero_iff {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w.prefixMinCut = 0 ↔ w 0 = 0 := by
  refine ⟨fun h ↦ Fin.ext (Nat.le_zero.mp (Fin.le_iff_val_le_val.mp
    (h ▸ apply_zero_le_prefixMinCut w))), fun h ↦ ?_⟩
  refine Fin.ext (Nat.le_zero.mp (Fin.le_iff_val_le_val.mp
    (prefixMinCut_le_of_forall (k := 0) fun x hx ↦ ?_)))
  have hx0 : x = 0 := Fin.ext (Nat.le_zero.mp (Fin.le_iff_val_le_val.mp hx))
  rw [hx0, h]

/-- The identity permutation has `prefixMinCut = 0`. -/
@[simp] theorem prefixMinCut_one {n : ℕ} [NeZero n] : (1 : Perm (Fin n)).prefixMinCut = 0 :=
  (prefixMinCut_eq_zero_iff 1).mpr rfl

/-- `prefixStabilizedSize w` is the 1-indexed prefix stabilization threshold
`(w.prefixMinCut : ℕ) + 1 ∈ {1, ..., n}`. -/
@[expose] def prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) : ℕ :=
  (w.prefixMinCut : ℕ) + 1

/-- Definitional unfolding of `prefixStabilizedSize`. -/
theorem prefixStabilizedSize_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w.prefixStabilizedSize = (w.prefixMinCut : ℕ) + 1 := rfl

/-- For `n ≥ 1`, `1 ≤ w.prefixStabilizedSize`. -/
theorem one_le_prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    1 ≤ w.prefixStabilizedSize :=
  Nat.succ_pos _

/-- For `n ≥ 1`, `w.prefixStabilizedSize ≤ n`. -/
theorem prefixStabilizedSize_le {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w.prefixStabilizedSize ≤ n :=
  w.prefixMinCut.isLt

/-- The identity permutation has `prefixStabilizedSize = 1`. -/
@[simp] theorem prefixStabilizedSize_one {n : ℕ} [NeZero n] :
    (1 : Perm (Fin n)).prefixStabilizedSize = 1 := by
  simp [prefixStabilizedSize]

private lemma set_lt_succ_eq_coe_Iic {n : ℕ} (k : Fin n) :
    {i : Fin n | i.val < k.val + 1} = (Finset.Iic k : Set (Fin n)) := by
  ext i
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Iic, Fin.le_iff_val_le_val]
  omega

/-- Pointwise order characterization of `Dynamics.IsIrreduciblePerm` valid for all `n : ℕ`. -/
theorem isIrreduciblePerm_iff_forall_le {n : ℕ} (w : Perm (Fin n)) :
    Dynamics.IsIrreduciblePerm w ↔ ∀ k : Fin n, (∀ x ≤ k, w x ≤ k) → k.val + 1 = n := by
  rw [Dynamics.isIrreduciblePerm_iff]
  constructor
  · intro h k hk
    by_contra hne
    have hkn : k.val + 1 < n := Nat.lt_of_le_of_ne k.isLt hne
    have himg : (Finset.Iic k).image w = Finset.Iic k := (image_Iic_eq_iff_forall_le w k).mpr hk
    have hset : w '' {i : Fin n | i.val < k.val + 1} = {i : Fin n | i.val < k.val + 1} := by
      rw [set_lt_succ_eq_coe_Iic k, ← Finset.coe_image, himg]
    exact h (k.val + 1) (Nat.succ_pos _) hkn hset
  · intro h m hm1 hmn heq
    let k : Fin n := ⟨m - 1, by omega⟩
    have hsucc : k.val + 1 = m := by dsimp [k]; omega
    have hset : ((Finset.Iic k).image w : Set (Fin n)) = (Finset.Iic k : Set (Fin n)) := by
      rw [Finset.coe_image, ← set_lt_succ_eq_coe_Iic k, hsucc, heq]
    have himg : (Finset.Iic k).image w = Finset.Iic k := Finset.coe_inj.mp hset
    have hk_eq := h k ((image_Iic_eq_iff_forall_le w k).mp himg)
    omega

/-- For `n ≥ 1`, `Dynamics.IsIrreduciblePerm w` holds iff `w.prefixMinCut` is `n - 1`. -/
theorem isIrreduciblePerm_iff_prefixMinCut_add_one {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    Dynamics.IsIrreduciblePerm w ↔ w.prefixMinCut.val + 1 = n := by
  rw [isIrreduciblePerm_iff_forall_le]
  refine ⟨fun h ↦ h w.prefixMinCut (prefixMinCut_spec w), fun h k hk ↦ ?_⟩
  have hle : w.prefixMinCut.val ≤ k.val := Fin.le_iff_val_le_val.mp (prefixMinCut_le_of_forall hk)
  omega

/-- For `n ≥ 1`, `Dynamics.IsIrreduciblePerm w` holds iff `w.prefixStabilizedSize = n`. -/
theorem isIrreduciblePerm_iff_prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    Dynamics.IsIrreduciblePerm w ↔ w.prefixStabilizedSize = n :=
  isIrreduciblePerm_iff_prefixMinCut_add_one w

/-- Any permutation `w : Perm (Fin n)` (`n ≥ 1`) sending the last element `n - 1` to `0` satisfies
`Dynamics.IsIrreduciblePerm w`. -/
theorem isIrreduciblePerm_of_apply_last_eq_zero {n : ℕ} [NeZero n] (w : Perm (Fin n))
    (hw : w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0) :
    Dynamics.IsIrreduciblePerm w := by
  rw [isIrreduciblePerm_iff_forall_le]
  intro k hk
  have himg : (Finset.Iic k).image w = Finset.Iic k := (image_Iic_eq_iff_forall_le w k).mpr hk
  have h0 : (0 : Fin n) ∈ (Finset.Iic k).image w := by
    rw [himg, Finset.mem_Iic]
    exact Fin.zero_le k
  obtain ⟨x, hxk, hwx⟩ := Finset.mem_image.mp h0
  have hx_eq : x = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
    w.injective (hwx.trans hw.symm)
  have hle : n - 1 ≤ k.val := Fin.le_iff_val_le_val.mp (hx_eq ▸ Finset.mem_Iic.mp hxk)
  have hlt : k.val < n := k.isLt
  omega

end Equiv.Perm

namespace Combinatorics

open Equiv.Perm

/-- The finset of indecomposable (prefix-irreducible) permutations in `Equiv.Perm (Fin n)` for
`0 < n` (`∅` for `n = 0`). -/
@[expose] def indecomposablePerms (n : ℕ) : Finset (Perm (Fin n)) :=
  if 0 < n then Finset.univ.filter fun w : Perm (Fin n) ↦ ∀ k : Fin n, (∀ x ≤ k, w x ≤ k) →
    k.val + 1 = n
  else ∅

/-- Definitional unfolding of `indecomposablePerms`. -/
theorem indecomposablePerms_def (n : ℕ) :
    indecomposablePerms n =
      if 0 < n then
        Finset.univ.filter fun w : Perm (Fin n) ↦ ∀ k : Fin n, (∀ x ≤ k, w x ≤ k) → k.val + 1 = n
      else ∅ := rfl

/-- Membership in `indecomposablePerms n` is equivalent to
`0 < n ∧ Dynamics.IsIrreduciblePerm w`. -/
@[simp] theorem mem_indecomposablePerms {n : ℕ} {w : Perm (Fin n)} :
    w ∈ indecomposablePerms n ↔ 0 < n ∧ Dynamics.IsIrreduciblePerm w := by
  by_cases hn : 0 < n
  · rw [isIrreduciblePerm_iff_forall_le]
    simp [indecomposablePerms, hn]
  · simp [indecomposablePerms, hn]

/-- There are no indecomposable permutations of length `0`. -/
@[simp] theorem indecomposablePerms_zero : indecomposablePerms 0 = ∅ := by
  ext w
  simp

/-- The unique indecomposable permutation of length `1` is the identity `1`. -/
@[simp] theorem indecomposablePerms_one : indecomposablePerms 1 = {1} := by
  ext w
  rw [mem_indecomposablePerms, Finset.mem_singleton]
  have hsub : w = 1 := Subsingleton.elim w 1
  refine ⟨fun _ ↦ hsub, fun _ ↦ ⟨Nat.one_pos, (isIrreduciblePerm_iff_forall_le w).mpr ?_⟩⟩
  intro k _
  omega

private def prefixGlue {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k)) (v : Perm (Fin (n - k))) :
    Perm (Fin n) :=
  Equiv.permCongr (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))) (Equiv.sumCongr u v)

private lemma prefixGlue_apply_of_lt {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k))
    (v : Perm (Fin (n - k))) {x : Fin n} (hx : x.val < k) :
    prefixGlue hk u v x = ⟨(u ⟨x.val, hx⟩).val, lt_of_lt_of_le (u _).isLt hk⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have h0 : prefixGlue hk u v x = prefixGlue hk u v (e (Sum.inl ⟨x.val, hx⟩)) :=
    congrArg (prefixGlue hk u v) (Fin.ext rfl)
  refine h0.trans ?_
  simp only [prefixGlue, permCongr_apply]
  change e (Equiv.sumCongr u v (e.symm (e (Sum.inl ⟨x.val, hx⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma prefixGlue_apply_of_le {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k))
    (v : Perm (Fin (n - k))) {x : Fin n} (hx : k ≤ x.val) :
    prefixGlue hk u v x =
      ⟨k + (v ⟨x.val - k, by have := x.isLt; omega⟩).val,
        by have := (v ⟨x.val - k, by have := x.isLt; omega⟩).isLt; omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hx_eq : x = e (Sum.inr ⟨x.val - k, by have := x.isLt; omega⟩) := by
    ext
    change x.val = k + (x.val - k)
    omega
  refine (congrArg (prefixGlue hk u v) hx_eq).trans ?_
  simp only [prefixGlue, permCongr_apply]
  change e (Equiv.sumCongr u v (e.symm (e (Sum.inr ⟨x.val - k, by have := x.isLt; omega⟩)))) = _
  rw [Equiv.symm_apply_apply]
  ext
  rfl

private lemma prefixMinCut_prefixGlue {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hk : k ≤ n)
    {u : Perm (Fin k)} (hu : Dynamics.IsIrreduciblePerm u) (v : Perm (Fin (n - k))) :
    (prefixGlue hk u v).prefixMinCut = ⟨k - 1, by omega⟩ := by
  have hu' := (isIrreduciblePerm_iff_forall_le u).mp hu
  rw [prefixMinCut_eq_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj hforall ↦ ?_⟩
  · have hx' : x.val < k := by
      have := Fin.le_iff_val_le_val.mp hx
      dsimp at this
      omega
    rw [prefixGlue_apply_of_lt hk u v hx']
    exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (u _).isLt)
  · have hj' : j.val < k - 1 := Fin.lt_def.mp hj
    let j' : Fin k := ⟨j.val, by omega⟩
    have hj'_ne : j'.val + 1 ≠ k := by
      dsimp [j']
      omega
    have hex : ¬ ∀ y ≤ j', u y ≤ j' := fun hall ↦ hj'_ne (hu' j' hall)
    push Not at hex
    obtain ⟨y, hyj, hjy⟩ := hex
    let x : Fin n := ⟨y.val, lt_of_lt_of_le y.isLt hk⟩
    have hx_le : x ≤ j := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hyj)
    have hgx := hforall x hx_le
    rw [prefixGlue_apply_of_lt hk u v
      (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hyj) (by omega))] at hgx
    have hlt := Fin.lt_def.mp hjy
    have hle := Fin.le_iff_val_le_val.mp hgx
    dsimp [x, j'] at hlt hle
    omega

private lemma prefixGlue_inj {n k : ℕ} (hk : k ≤ n) {u₁ u₂ : Perm (Fin k)}
    {v₁ v₂ : Perm (Fin (n - k))} (h : prefixGlue hk u₁ v₁ = prefixGlue hk u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq := (Equiv.permCongr _).injective h
  refine ⟨?_, ?_⟩
  · ext i
    exact congrArg Fin.val (Sum.inl.inj (congrArg (fun f ↦ f (Sum.inl i)) heq))
  · ext j
    exact congrArg Fin.val (Sum.inr.inj (congrArg (fun f ↦ f (Sum.inr j)) heq))

private lemma prefixSplit_of_prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    ∃ (u : Perm (Fin w.prefixStabilizedSize))
      (v : Perm (Fin (n - w.prefixStabilizedSize))),
      u ∈ indecomposablePerms w.prefixStabilizedSize ∧
        prefixGlue (prefixStabilizedSize_le w) u v = w := by
  set k : ℕ := w.prefixStabilizedSize
  have hk1 : 1 ≤ k := one_le_prefixStabilizedSize w
  have hk : k ≤ n := prefixStabilizedSize_le w
  have hw_lt : ∀ x : Fin n, x.val < k → (w x).val < k := by
    intro x hx
    change x.val < w.prefixMinCut.val + 1 at hx
    have hle := Fin.le_iff_val_le_val.mp
      (prefixMinCut_spec w x (Fin.le_iff_val_le_val.mpr (by omega)))
    change (w x).val < w.prefixMinCut.val + 1; omega
  have hwinv_lt : ∀ y : Fin n, y.val < k → (w.symm y).val < k := by
    intro y hy
    change y.val < w.prefixMinCut.val + 1 at hy
    have hy_mem : y ∈ (Finset.Iic w.prefixMinCut).image w := by
      rw [image_Iic_prefixMinCut w, Finset.mem_Iic]; exact Fin.le_iff_val_le_val.mpr (by omega)
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy_mem
    have hxeq : w.symm y = x := hxy ▸ w.symm_apply_apply x
    have hx' := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hx)
    rw [hxeq]; change x.val < w.prefixMinCut.val + 1; omega
  have hw_ge : ∀ x : Fin n, k ≤ x.val → k ≤ (w x).val := fun x hx ↦ by
    by_contra hlt; have hinv := hwinv_lt (w x) (not_le.mp hlt); rw [w.symm_apply_apply] at hinv
    omega
  have hwinv_ge : ∀ y : Fin n, k ≤ y.val → k ≤ (w.symm y).val := fun y hy ↦ by
    by_contra hlt; have hfw := hw_lt (w.symm y) (not_le.mp hlt); rw [w.apply_symm_apply] at hfw
    omega
  let u : Perm (Fin k) :=
    { toFun := fun i ↦ ⟨(w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val, hw_lt _ i.isLt⟩
      invFun := fun i ↦ ⟨(w.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val, hwinv_lt _ i.isLt⟩
      left_inv := fun i ↦ Fin.ext (by
        change (w.symm (w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).val = i.val; rw [w.symm_apply_apply])
      right_inv := fun i ↦ Fin.ext (by
        change (w (w.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).val =
            i.val; rw [w.apply_symm_apply]) }
  have mk_eq : ∀ (σ : Perm (Fin n)) (hσ : ∀ z : Fin n, k ≤ z.val → k ≤ (σ z).val)
      (j : Fin (n - k)) (hp₁ hp₂),
      (⟨k + ((σ ⟨k + j.val, hp₁⟩).val - k), hp₂⟩ : Fin n) = σ ⟨k + j.val, hp₁⟩ :=
    fun σ hσ j hp₁ _ ↦ Fin.ext (by
      have := hσ ⟨k + j.val, hp₁⟩ (Nat.le_add_right _ _); dsimp; omega)
  let v : Perm (Fin (n - k)) :=
    { toFun := fun j ↦ ⟨(w ⟨k + j.val, by omega⟩).val - k, by
        have hlt := (w ⟨k + j.val, by omega⟩).isLt
        have hge := hw_ge ⟨k + j.val, by omega⟩ (Nat.le_add_right _ _); omega⟩
      invFun := fun j ↦ ⟨(w.symm ⟨k + j.val, by omega⟩).val - k, by
        have hlt := (w.symm ⟨k + j.val, by omega⟩).isLt
        have hge := hwinv_ge ⟨k + j.val, by omega⟩ (Nat.le_add_right _ _); omega⟩
      left_inv := fun j ↦ Fin.ext (by
        change (w.symm _).val - k =
            j.val; rw [mk_eq w hw_ge j _ _, w.symm_apply_apply]; dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by
        change (w _).val - k = j.val; rw [mk_eq w.symm hwinv_ge j _ _, w.apply_symm_apply]
        dsimp; omega) }
  have hu : Dynamics.IsIrreduciblePerm u := by
    rw [isIrreduciblePerm_iff_forall_le]
    intro j hj
    by_contra hjne
    have hj_lt : j.val < w.prefixMinCut.val := by change j.val < k - 1; omega
    have hnot : ¬ ∀ x ≤ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        w x ≤ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := fun hall ↦
      hj_lt.not_ge (Fin.le_iff_val_le_val.mp (prefixMinCut_le_of_forall hall))
    push Not at hnot
    obtain ⟨x, hxj, hjx⟩ := hnot
    have hxk : x.val < k := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hxj) j.isLt
    have hle := Fin.le_iff_val_le_val.mp
      (hj ⟨x.val, hxk⟩ (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hxj)))
    change (w ⟨x.val, lt_of_lt_of_le hxk hk⟩).val ≤ j.val at hle
    rw [(Fin.ext rfl : (⟨x.val, lt_of_lt_of_le hxk hk⟩ : Fin n) = x)] at hle
    have hlt := Fin.lt_def.mp hjx; dsimp at hlt; omega
  refine ⟨u, v, mem_indecomposablePerms.mpr ⟨hk1, hu⟩, ?_⟩
  ext x
  by_cases hx : x.val < k
  · rw [prefixGlue_apply_of_lt hk u v hx]; rfl
  · have hx' : k ≤ x.val := not_lt.mp hx
    rw [prefixGlue_apply_of_le hk u v hx']
    have hge := hw_ge x hx'
    change k + ((w ⟨k + (x.val - k), by have := x.isLt; omega⟩).val - k) = (w x).val
    rw [(Fin.ext (by dsimp; omega) : (⟨k + (x.val - k), by have := x.isLt; omega⟩ : Fin n) = x)]
    omega

private lemma prefixGlue_k_eq {n k₁ k₂ : ℕ} [NeZero n]
    (hk₁1 : 1 ≤ k₁) (hk₁ : k₁ ≤ n) (hk₂1 : 1 ≤ k₂) (hk₂ : k₂ ≤ n)
    {u₁ : Perm (Fin k₁)} (hu₁ : Dynamics.IsIrreduciblePerm u₁)
    {u₂ : Perm (Fin k₂)} (hu₂ : Dynamics.IsIrreduciblePerm u₂)
    {v₁ : Perm (Fin (n - k₁))} {v₂ : Perm (Fin (n - k₂))}
    (heq : prefixGlue hk₁ u₁ v₁ = prefixGlue hk₂ u₂ v₂) : k₁ = k₂ := by
  have hcut := congrArg (fun g : Perm (Fin n) ↦ g.prefixMinCut.val) heq
  rw [prefixMinCut_prefixGlue hk₁1 hk₁ hu₁ v₁, prefixMinCut_prefixGlue hk₂1 hk₂ hu₂ v₂] at hcut
  dsimp at hcut
  omega

/-- King's decomposition identity partitioning `Perm (Fin n)` (`n ≥ 1`) by
`prefixStabilizedSize`: `∑ i ∈ Icc 1 n, (indecomposablePerms i).card * (n - i)! = n!`. -/
theorem sum_card_indecomposablePerms_mul_factorial {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.Icc 1 n, (indecomposablePerms i).card * (n - i).factorial = n.factorial := by
  have : NeZero n := .of_pos hn
  let T := (Finset.Icc 1 n).sigma fun k ↦
    indecomposablePerms k ×ˢ (Finset.univ : Finset (Perm (Fin (n - k))))
  have hT : T.card =
      ∑ k ∈ Finset.Icc 1 n, (indecomposablePerms k).card * (n - k).factorial := by
    simp [T, Finset.card_sigma, Finset.card_product, Fintype.card_perm]
  have hcard : (Finset.univ : Finset (Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hT, ← hcard]
  refine Finset.card_bij
    (fun p hp ↦ prefixGlue (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2 p.2.1 p.2.2)
    (fun _ _ ↦ Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w _ ↦ ?_)
  · obtain ⟨hk₁, hk₁n⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
    obtain ⟨hk₂, hk₂n⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
    have hu₁ :=
      (mem_indecomposablePerms.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).1).2
    have hu₂ :=
      (mem_indecomposablePerms.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).1).2
    have hk_eq := prefixGlue_k_eq hk₁ hk₁n hk₂ hk₂n hu₁ hu₂ heq
    rcases p₁ with ⟨k₁, u₁, v₁⟩
    rcases p₂ with ⟨k₂, u₂, v₂⟩
    dsimp at hk_eq
    subst hk_eq
    obtain ⟨rfl, rfl⟩ := prefixGlue_inj hk₁n heq
    rfl
  · obtain ⟨u, v, hu, hw_eq⟩ := prefixSplit_of_prefixStabilizedSize w
    exact ⟨⟨_, u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
      ⟨one_le_prefixStabilizedSize _, prefixStabilizedSize_le _⟩,
      Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩⟩, hw_eq⟩

/-- King's exact recurrence for the number of indecomposable permutations of length `n ≥ 1`:
`|I_n| = n! - ∑_{i=1}^{n-1} |I_i| * (n - i)!`. -/
theorem card_indecomposablePerms_eq_factorial_sub {n : ℕ} (hn : 0 < n) :
    (indecomposablePerms n).card =
      n.factorial -
        ∑ i ∈ Finset.Ico 1 n, (indecomposablePerms i).card * (n - i).factorial := by
  have hsum := sum_card_indecomposablePerms_mul_factorial hn
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (fun h ↦ (Finset.mem_Ico.mp h).2.ne rfl),
    Nat.sub_self, Nat.factorial_zero, mul_one] at hsum
  exact Nat.eq_sub_of_add_eq hsum

end Combinatorics
