/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernFrame
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

/-!
# Exterior Derivative of Chern's Transgression Form

This module proves Chern's fundamental transgression identity:
$$d(\eta) = -e_{\mathrm{CGB}} \cdot \mathrm{vol}_g$$
pointwise at every `x ∈ U` where the unit vector field `s` is smooth
(`TauCeti.mextDeriv_chernTransgressionForm`).

Building on the normal-frame structure equations in `ChernFrame`, a finite permutation reindexing
yields the telescoping recurrence
`d Φ_k(p) = Ψ_k(p) - ((2r - 2k - 1) / (2(k + 1))) Ψ_{k+1}(p)`,
which collapses `∑_k c_k d Φ_k(p)` to `-chernGaussBonnetDensity p • riemannianVolumeForm o p`.
-/

public section

open Bundle CovariantDerivative FiberBundle Metric Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

/-! ### Section 1: Wedge Prepending & Cast Helpers -/

section WedgeHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Prepending a 1-form to `wedgeOneList a α` gives `wedgeOneList (a + 1) (Fin.cons α₀ α)`. -/
private theorem one_wedge_wedgeOneList (a : ℕ) (α₀ : RoughForm I M ℝ 1)
    (α : Fin a → RoughForm I M ℝ 1) (x : M) (v : Fin (a + 1) → TangentSpace I x) :
    (α₀.wedge (wedgeOneList a α)) x (v ∘ Fin.cast (by omega : 1 + a = a + 1)) =
      wedgeOneList (a + 1) (Fin.cons α₀ α) x v := by
  induction a with
  | zero =>
    rw [wedgeOneList_zero, wedgeOneList_succ, wedgeOneList_zero, RoughForm.wedge_ofFunction,
      RoughForm.ofFunction_wedge_apply]
    simp only [one_smul, one_mul]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, Fin.cons_zero]
    congr 1
  | succ a ih =>
    rw [wedgeOneList_succ, wedgeOneList_succ]
    have hassoc := RoughForm.wedge_assoc α₀ (wedgeOneList a (fun i ↦ α i.castSucc))
      (α (Fin.last a)) x (v ∘ Fin.cast (by omega : 1 + a + 1 = a + 1 + 1))
    have h1 : (α₀.wedge ((wedgeOneList a (fun i ↦ α i.castSucc)).wedge (α (Fin.last a)))) x
        (v ∘ Fin.cast (by omega : 1 + (a + 1) = a + 1 + 1)) =
        ((α₀.wedge (wedgeOneList a (fun i ↦ α i.castSucc))).wedge (α (Fin.last a))) x
          (v ∘ Fin.cast (by omega : 1 + a + 1 = a + 1 + 1)) := by
      rw [hassoc]
      congr 1
    rw [h1]
    have hfun :
        (fun i : Fin (a + 1) ↦
          (Fin.cons α₀ α : Fin (a + 2) → RoughForm I M ℝ 1) i.castSucc) =
        (Fin.cons α₀ (fun i : Fin a ↦ α i.castSucc) :
          Fin (a + 1) → RoughForm I M ℝ 1) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [hfun, Fin.cons_last]
    rw [RoughForm.wedge_apply, RoughForm.wedge_apply]
    have hfac : ((1 + a).factorial : ℝ) = ((a + 1).factorial : ℝ) :=
      congrArg (fun n : ℕ ↦ (n.factorial : ℝ)) (by omega)
    rw [hfac]
    congr 1
    let eperm := Equiv.permCongr (finCongr (by omega : a + 1 + 1 = 1 + a + 1))
    refine (Equiv.sum_comp eperm _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
    have hih := ih (fun i ↦ α i.castSucc) (fun j ↦ v (σ (Fin.castAdd 1 j)))
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hih]; congr 1
    · congr 1; funext j
      simp only [Function.comp_apply, eperm, Equiv.permCongr_apply]
      congr 1; apply Fin.ext
      simp only [Fin.val_cast, finCongr_apply]
      exact congrArg Fin.val (congrArg σ (Fin.ext (by
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)))

omit [FiniteDimensional ℝ E] in
/-- Prepending a 2-form to `wedgeTwoList b β` gives `wedgeTwoList (b + 1) (Fin.cons β₀ β)`. -/
private theorem two_wedge_wedgeTwoList (b : ℕ) (β₀ : RoughForm I M ℝ 2)
    (β : Fin b → RoughForm I M ℝ 2) (x : M) (v : Fin (2 * (b + 1)) → TangentSpace I x) :
    (β₀.wedge (wedgeTwoList b β)) x (v ∘ Fin.cast (by omega : 2 + 2 * b = 2 * (b + 1))) =
      wedgeTwoList (b + 1) (Fin.cons β₀ β) x v := by
  induction b with
  | zero =>
    rw [wedgeTwoList_zero, wedgeTwoList_succ, wedgeTwoList_zero, RoughForm.wedge_ofFunction,
      RoughForm.ofFunction_wedge_apply]
    simp only [one_smul, one_mul]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, Fin.cons_zero]
    congr 1
  | succ b ih =>
    rw [wedgeTwoList_succ, wedgeTwoList_succ]
    have hassoc := RoughForm.wedge_assoc β₀ (wedgeTwoList b (fun i ↦ β i.castSucc))
      (β (Fin.last b)) x (v ∘ Fin.cast (by omega : 2 + 2 * b + 2 = 2 * (b + 1 + 1)))
    have h1 : (β₀.wedge ((wedgeTwoList b (fun i ↦ β i.castSucc)).wedge (β (Fin.last b)))) x
        (v ∘ Fin.cast (by omega : 2 + 2 * (b + 1) = 2 * (b + 1 + 1))) =
        ((β₀.wedge (wedgeTwoList b (fun i ↦ β i.castSucc))).wedge (β (Fin.last b))) x
          (v ∘ Fin.cast (by omega : 2 + 2 * b + 2 = 2 * (b + 1 + 1))) := by
      rw [hassoc]
      congr 1
    rw [h1]
    have hfun :
        (fun i : Fin (b + 1) ↦
          (Fin.cons β₀ β : Fin (b + 2) → RoughForm I M ℝ 2) i.castSucc) =
        (Fin.cons β₀ (fun i : Fin b ↦ β i.castSucc) :
          Fin (b + 1) → RoughForm I M ℝ 2) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [hfun, Fin.cons_last]
    rw [RoughForm.wedge_apply, RoughForm.wedge_apply]
    have hfac : ((2 + 2 * b).factorial : ℝ) = ((2 * (b + 1)).factorial : ℝ) :=
      congrArg (fun n : ℕ ↦ (n.factorial : ℝ)) (by omega)
    rw [hfac]
    congr 1
    let eperm := Equiv.permCongr (finCongr (by omega : 2 * (b + 1) + 2 = 2 + 2 * b + 2))
    refine (Equiv.sum_comp eperm _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 1
    have hih := ih (fun i ↦ β i.castSucc) (fun j ↦ v (σ (Fin.castAdd 2 j)))
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hih]; congr 1
    · congr 1; funext j
      simp only [Function.comp_apply, eperm, Equiv.permCongr_apply]
      congr 1; apply Fin.ext
      simp only [Fin.val_cast, finCongr_apply]
      exact congrArg Fin.val (congrArg σ (Fin.ext (by
        simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)))

omit [FiniteDimensional ℝ E] in
/-- Reindexing the right factor of a wedge product via `castForm`. -/
private theorem wedge_castForm_right {k l l' : ℕ} (h : l = l') (α : RoughForm I M ℝ k)
    (β : RoughForm I M ℝ l) (x : M) (v : Fin (k + l') → TangentSpace I x) :
    (α.wedge (castForm h β)) x v =
      (α.wedge β) x (v ∘ Fin.cast (by omega : k + l = k + l')) := by
  subst h
  have hc : castForm rfl β = β := funext fun y ↦ ContinuousAlternatingMap.ext fun u ↦ by
    simp [castForm_apply]
  rw [hc]
  simp

omit [FiniteDimensional ℝ E] in
/-- Casting the length of `wedgeOneList` agrees with `castForm`. -/
private theorem wedgeOneList_eq_castForm {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (α₁ : Fin m₁ → RoughForm I M ℝ 1) (α₂ : Fin m₂ → RoughForm I M ℝ 1)
    (hα : ∀ (j : Fin m₁), α₁ j = α₂ (Fin.cast h j)) :
    wedgeOneList m₁ α₁ = castForm h.symm (wedgeOneList m₂ α₂) := by
  subst h
  ext x v
  rw [castForm_apply]
  have hfun : α₁ = α₂ := funext fun j ↦ by simpa using hα j
  rw [hfun]
  rfl

end WedgeHelpers

/-! ### Section 2: Finite Permutations for the Transgression Recurrence -/

section PermHelpers

/-- Cyclic shift on `{0, ..., n}` in `Fin m`: `j < n ↦ j + 1`, `n ↦ 0`, `j > n ↦ j`. -/
private def cyclePerm {m : ℕ} : ∀ (n : ℕ), n < m → Equiv.Perm (Fin m)
  | 0, _ => 1
  | n + 1, hn => cyclePerm n (by omega) * Equiv.swap ⟨n, by omega⟩ ⟨n + 1, hn⟩

private theorem sign_cyclePerm {m : ℕ} : ∀ (n : ℕ) (hn : n < m),
    Equiv.Perm.sign (cyclePerm n hn) = (-1 : ℤˣ) ^ n
  | 0, _ => by simp [cyclePerm]
  | n + 1, hn => by
    rw [cyclePerm, map_mul, sign_cyclePerm n (by omega), Equiv.Perm.sign_swap]
    · rw [pow_succ]
    · intro h; have := congrArg Fin.val h; simp at this

private theorem cyclePerm_apply {m : ℕ} : ∀ (n : ℕ) (hn : n < m) (x : Fin m),
    (cyclePerm n hn x).val = if x.val < n then x.val + 1 else if x.val = n then 0 else x.val
  | 0, _, x => by
    have : ¬ x.val < 0 := Nat.not_lt_zero _
    simp [cyclePerm, this]
  | n + 1, hn, x => by
    rw [cyclePerm, Equiv.Perm.mul_apply]
    by_cases hx : x.val = n
    · have hxeq : x = ⟨n, by omega⟩ := Fin.ext hx
      rw [hxeq, Equiv.swap_apply_left, cyclePerm_apply n (by omega)]
      simp
    · by_cases hx1 : x.val = n + 1
      · have hxeq : x = ⟨n + 1, hn⟩ := Fin.ext hx1
        rw [hxeq, Equiv.swap_apply_right, cyclePerm_apply n (by omega)]
        simp
      · have hne1 : x ≠ ⟨n, by omega⟩ := fun h ↦ hx (congrArg Fin.val h)
        have hne2 : x ≠ ⟨n + 1, hn⟩ := fun h ↦ hx1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, cyclePerm_apply n (by omega)]
        split_ifs <;> omega

/-- Successively swaps output values `(b - t)` and `(b - t + 1)` starting from `cyclePerm b`. -/
private def downSwap {m : ℕ} (b : ℕ) (hb : b + 1 < m) :
    ∀ (d : ℕ), d ≤ b → Equiv.Perm (Fin m)
  | 0, _ => cyclePerm b (by omega)
  | d + 1, hd =>
    Equiv.swap ⟨b - d, by omega⟩ ⟨b - d + 1, by omega⟩ * downSwap b hb d (by omega)

private theorem sign_downSwap {m : ℕ} (b : ℕ) (hb : b + 1 < m) :
    ∀ (d : ℕ) (hd : d ≤ b),
      Equiv.Perm.sign (downSwap b hb d hd) = (-1 : ℤˣ) ^ (b + d)
  | 0, _ => by simpa [downSwap] using sign_cyclePerm b (by omega)
  | d + 1, hd => by
    rw [downSwap, map_mul, sign_downSwap b hb d (by omega), Equiv.Perm.sign_swap]
    · rw [← add_assoc, pow_succ, mul_comm]
    · intro h; have := congrArg Fin.val h; simp at this

private theorem downSwap_apply {m : ℕ} (b : ℕ) (hb : b + 1 < m) :
    ∀ (d : ℕ) (hd : d ≤ b) (x : Fin m),
      (downSwap b hb d hd x).val =
        if x.val < b - d then x.val + 1
        else if x.val < b then x.val + 2
        else if x.val = b then 0
        else if x.val = b + 1 then b - d + 1
        else x.val
  | 0, _, x => by
    rw [downSwap, cyclePerm_apply]
    simp only [Nat.sub_zero]
    split_ifs <;> omega
  | d + 1, hd, x => by
    rw [downSwap, Equiv.Perm.mul_apply]
    set y := downSwap b hb d (by omega) x
    have hy := downSwap_apply b hb d (by omega) x
    by_cases h1 : y.val = b - d
    · have hyeq : y = ⟨b - d, by omega⟩ := Fin.ext h1
      rw [hyeq, Equiv.swap_apply_left]
      simp only
      split_ifs at hy ⊢ <;> omega
    · by_cases h2 : y.val = b - d + 1
      · have hyeq : y = ⟨b - d + 1, by omega⟩ := Fin.ext h2
        rw [hyeq, Equiv.swap_apply_right]
        simp only
        split_ifs at hy ⊢ <;> omega
      · have hne1 : y ≠ ⟨b - d, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have hne2 : y ≠ ⟨b - d + 1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        split_ifs at hy ⊢ <;> omega

/-- Permutation reindexing the `i`-th term of `d(W_1(σ)) ∧ W_2(σ)` into `Ψ_{k+1}`. -/
private def shiftPerm {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1)) : Equiv.Perm (Fin m) :=
  downSwap b hb (b - i.val) (by omega)

private theorem sign_shiftPerm {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1)) :
    Equiv.Perm.sign (shiftPerm b hb i) = (-1 : ℤˣ) ^ i.val := by
  rw [shiftPerm, sign_downSwap]
  have hi := i.isLt
  have h1 : b + (b - i.val) + i.val = 2 * b := by omega
  have heven : (-1 : ℤˣ) ^ (b + (b - i.val)) * (-1 : ℤˣ) ^ i.val = 1 := by
    rw [← pow_add, h1, pow_mul]
    simp
  have hsq : (-1 : ℤˣ) ^ i.val * (-1 : ℤˣ) ^ i.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc (-1 : ℤˣ) ^ (b + (b - i.val))
      = (-1 : ℤˣ) ^ (b + (b - i.val)) * ((-1 : ℤˣ) ^ i.val * (-1 : ℤˣ) ^ i.val) := by
          rw [hsq, mul_one]
    _ = ((-1 : ℤˣ) ^ (b + (b - i.val)) * (-1 : ℤˣ) ^ i.val) * (-1 : ℤˣ) ^ i.val := by
          rw [mul_assoc]
    _ = (-1 : ℤˣ) ^ i.val := by rw [heven, one_mul]

private theorem shiftPerm_apply_lt {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1))
    (j : Fin b) :
    shiftPerm b hb i ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨(i.succAbove j).val + 1, by have := (i.succAbove j).isLt; omega⟩ := by
  apply Fin.ext
  rw [shiftPerm, downSwap_apply]
  have hi := i.isLt
  have hj := j.isLt
  have hsub : b - (b - i.val) = i.val := by omega
  simp only [hsub]
  by_cases hji : j.val < i.val
  · have hlt : j.castSucc < i := Fin.lt_def.mpr hji
    rw [Fin.succAbove_of_castSucc_lt i j hlt]
    simp only [Fin.val_castSucc]
    split_ifs; omega
  · have hle : i ≤ j.castSucc :=
      Fin.le_def.mpr (by simpa [Fin.val_castSucc] using Nat.le_of_not_lt hji)
    rw [Fin.succAbove_of_le_castSucc i j hle]
    simp only [Fin.val_succ]
    split_ifs; omega

private lemma shiftPerm_val {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1)) (x : Fin m) :
    (shiftPerm b hb i x).val =
      if x.val < i.val then x.val + 1
      else if x.val < b then x.val + 2
      else if x.val = b then 0
      else if x.val = b + 1 then i.val + 1
      else x.val := by
  rw [shiftPerm, downSwap_apply]
  have hi := i.isLt
  have hsub : b - (b - i.val) = i.val := by omega
  simp only [hsub]

private theorem shiftPerm_apply_b {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1)) :
    shiftPerm b hb i ⟨b, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext; rw [shiftPerm_val]; simp only; have := i.isLt; split_ifs <;> omega

private theorem shiftPerm_apply_b_succ {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1)) :
    shiftPerm b hb i ⟨b + 1, hb⟩ = ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  apply Fin.ext; rw [shiftPerm_val]; simp only; have := i.isLt; split_ifs <;> omega

private theorem shiftPerm_apply_ge {m : ℕ} (b : ℕ) (hb : b + 1 < m) (i : Fin (b + 1))
    (x : Fin m) (hx : b + 2 ≤ x.val) :
    shiftPerm b hb i x = x := by
  apply Fin.ext; rw [shiftPerm_val]; have := i.isLt; split_ifs <;> omega

/-- Even permutation swapping the `0`-th pair `(b, b + 1)` with the `c`-th pair
`(b + 2c, b + 2c + 1)`. -/
private def swapPair {m : ℕ} (b : ℕ) {k : ℕ} (hk : b + 2 * (k + 1) = m) (c : Fin (k + 1)) :
    Equiv.Perm (Fin m) :=
  if c.val = 0 then 1
  else
    Equiv.swap ⟨b, by omega⟩ ⟨b + 2 * c.val, by have := c.isLt; omega⟩ *
      Equiv.swap ⟨b + 1, by omega⟩ ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩

private theorem sign_swapPair {m : ℕ} (b : ℕ) {k : ℕ} (hk : b + 2 * (k + 1) = m)
    (c : Fin (k + 1)) : Equiv.Perm.sign (swapPair b hk c) = 1 := by
  unfold swapPair
  split_ifs with hc
  · simp
  · rw [map_mul, Equiv.Perm.sign_swap, Equiv.Perm.sign_swap]
    · decide
    · intro h; simp only [Fin.ext_iff] at h; omega
    · intro h; simp only [Fin.ext_iff] at h; omega

private theorem swapPair_apply_lt {m : ℕ} (b : ℕ) {k : ℕ} (hk : b + 2 * (k + 1) = m)
    (c : Fin (k + 1)) (j : Fin b) :
    swapPair b hk c ⟨j.val, by have := j.isLt; omega⟩ = ⟨j.val, by have := j.isLt; omega⟩ := by
  unfold swapPair
  split_ifs with hc
  · rfl
  · have hj := j.isLt
    have hinner :
        Equiv.swap (⟨b + 1, by omega⟩ : Fin m)
          ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩ ⟨j.val, by omega⟩ =
          ⟨j.val, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (by intro h; simp only [Fin.ext_iff] at h; omega)
        (by intro h; simp only [Fin.ext_iff] at h; omega)
    rw [Equiv.Perm.mul_apply, hinner]
    exact Equiv.swap_apply_of_ne_of_ne
      (by intro h; simp only [Fin.ext_iff] at h; omega)
      (by intro h; simp only [Fin.ext_iff] at h; omega)

private theorem swapPair_apply_pairEven {m : ℕ} (b : ℕ) {k : ℕ} (hk : b + 2 * (k + 1) = m)
    (c d : Fin (k + 1)) :
    swapPair b hk c ⟨b + 2 * d.val, by have := d.isLt; omega⟩ =
      ⟨b + 2 * (Equiv.swap (0 : Fin (k + 1)) c d).val, by
        have := (Equiv.swap (0 : Fin (k + 1)) c d).isLt; omega⟩ := by
  unfold swapPair
  split_ifs with hc
  · have hc0 : c = 0 := Fin.ext hc
    subst hc0; simp
  · have hinner :
        Equiv.swap (⟨b + 1, by omega⟩ : Fin m)
          ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩
          ⟨b + 2 * d.val, by have := d.isLt; omega⟩ =
        ⟨b + 2 * d.val, by have := d.isLt; omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (by intro h; simp only [Fin.ext_iff] at h; omega)
        (by intro h; simp only [Fin.ext_iff] at h; omega)
    rw [Equiv.Perm.mul_apply, hinner]
    by_cases hd0 : d = 0
    · subst hd0
      have harg : (⟨b + 2 * (0 : Fin (k + 1)).val, by omega⟩ : Fin m) = ⟨b, by omega⟩ :=
        Fin.ext (by simp)
      rw [harg, Equiv.swap_apply_left]
      apply Fin.ext; simp
    · by_cases hdc : d = c
      · subst hdc
        rw [Equiv.swap_apply_right]
        apply Fin.ext; simp
      · rw [Equiv.swap_apply_of_ne_of_ne]
        · apply Fin.ext; simp [Equiv.swap_apply_of_ne_of_ne hd0 hdc]
        · intro h; simp only [Fin.ext_iff] at h
          exact hd0 (Fin.ext (by simp only [Fin.val_zero]; omega))
        · intro h; simp only [Fin.ext_iff] at h; exact hdc (Fin.ext (by omega))

private theorem swapPair_apply_pairOdd {m : ℕ} (b : ℕ) {k : ℕ} (hk : b + 2 * (k + 1) = m)
    (c d : Fin (k + 1)) :
    swapPair b hk c ⟨b + 2 * d.val + 1, by have := d.isLt; omega⟩ =
      ⟨b + 2 * (Equiv.swap (0 : Fin (k + 1)) c d).val + 1, by
        have := (Equiv.swap (0 : Fin (k + 1)) c d).isLt; omega⟩ := by
  unfold swapPair
  split_ifs with hc
  · have hc0 : c = 0 := Fin.ext hc
    subst hc0; simp
  · rw [Equiv.Perm.mul_apply]
    have hinner :
        Equiv.swap (⟨b + 1, by omega⟩ : Fin m)
          ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩
          ⟨b + 2 * d.val + 1, by have := d.isLt; omega⟩ =
        ⟨b + 2 * (Equiv.swap (0 : Fin (k + 1)) c d).val + 1, by
          have := (Equiv.swap (0 : Fin (k + 1)) c d).isLt; omega⟩ := by
      by_cases hd0 : d = 0
      · subst hd0
        have harg : (⟨b + 2 * (0 : Fin (k + 1)).val + 1, by omega⟩ : Fin m) =
            ⟨b + 1, by omega⟩ := Fin.ext (by simp)
        rw [harg, Equiv.swap_apply_left]
        apply Fin.ext; simp
      · by_cases hdc : d = c
        · subst hdc
          rw [Equiv.swap_apply_right]
          apply Fin.ext; simp
        · rw [Equiv.swap_apply_of_ne_of_ne]
          · apply Fin.ext; simp [Equiv.swap_apply_of_ne_of_ne hd0 hdc]
          · intro h; simp only [Fin.ext_iff] at h
            exact hd0 (Fin.ext (by simp only [Fin.val_zero]; omega))
          · intro h; simp only [Fin.ext_iff] at h; exact hdc (Fin.ext (by omega))
    rw [hinner]
    exact Equiv.swap_apply_of_ne_of_ne
      (by intro h; simp only [Fin.ext_iff] at h; omega)
      (by intro h; simp only [Fin.ext_iff] at h; omega)

end PermHelpers

/-! ### Section 3: Telescoping Identity and Chern's Transgression Theorem -/

section TransgressionProof

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M] [T2Space M]
  [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

/-- The auxiliary top-degree alternating form `Ψ_k(p)` (`0 ≤ k ≤ r`) in the telescoping
computation of `d Φ_k(p)`. -/
private def chernPsiAt (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (k : Fin (r + 1)) (p : M) :
    TangentSpace (𝓡 (2 * r)) p [⋀^Fin (2 * r)]→L[ℝ] ℝ :=
  let b := 2 * (r - k.val)
  have hb : b + 2 * k.val = 2 * r := by have := k.isLt; omega
  ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) •
    castForm hb
      ((wedgeOneList b (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩))).wedge
        (wedgeTwoList k.val (fun c ↦
          chernOmega e (σ ⟨b + 2 * c.val, by have := c.isLt; omega⟩)
            (σ ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p

/-- `Ψ_0(p) = 0` when `θ_0(p) = 0`. -/
private theorem chernPsiAt_zero (hr : 1 ≤ r)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (p : M)
    (hth0 : chernTheta s e ⟨0, by omega⟩ p = 0) :
    chernPsiAt e s ⟨0, by omega⟩ p = 0 := by
  ext v
  simp only [chernPsiAt, sum_apply, smul_apply,
    smul_eq_mul, castForm_apply, wedgeOneList_wedge_wedgeTwoList_apply,
    FunLike.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h : ∑ τ : Equiv.Perm (Fin (2 * (r - 0) + 2 * 0)), (Equiv.Perm.sign τ : ℝ) *
      ((∏ i : Fin (2 * (r - 0)), chernTheta s e (σ ⟨i.val, by have := i.isLt; omega⟩) p
        ![(v ∘ Fin.cast (by omega : 2 * (r - 0) + 2 * 0 = 2 * r))
          (τ (Fin.castAdd (2 * 0) i))]) * _) = 0 by
    rw [h, mul_zero, mul_zero]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hprod : ∏ i : Fin (2 * (r - 0)), chernTheta s e (σ ⟨i.val, by have := i.isLt; omega⟩) p
      ![(v ∘ Fin.cast (by omega : 2 * (r - 0) + 2 * 0 = 2 * r))
        (τ (Fin.castAdd (2 * 0) i))] = 0 := by
    let j0 : Fin (2 * (r - 0)) := ⟨(σ.symm ⟨0, by omega⟩).val, by
      have := (σ.symm ⟨0, by omega⟩).isLt; omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    have hidx : σ ⟨j0.val, by have := j0.isLt; omega⟩ = ⟨0, by omega⟩ := by
      simp [j0]
    rw [hidx, hth0]
    rfl
  rw [hprod, zero_mul, mul_zero]

/-- Evaluating the top form `Ψ_r(p)` on an orthonormal basis `b` matching `e · p` gives
`2^(2r) * π^r * r! * chernGaussBonnetDensity`. -/
private theorem chernPsiAt_last_apply
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (p : M)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (he : ∀ i, e i p = b i) :
    chernPsiAt e s ⟨r, Nat.lt_succ_self r⟩ p b =
      (2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ) *
        chernGaussBonnetDensity (𝓡 (2 * r)) M r finrank_euclideanSpace_fin p := by
  rw [chernGaussBonnetDensity_eq_of_orthonormalBasis (𝓡 (2 * r)) M r
    finrank_euclideanSpace_fin p b]
  simp only [chernPsiAt, sum_apply, smul_apply,
    smul_eq_mul, castForm_apply, wedgeOneList_wedge_wedgeTwoList_apply, chernOmega_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, he]
  have hcast_eq :
      (∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
        ((1 / (2 : ℝ) ^ r) *
          ∑ τ : Equiv.Perm (Fin (2 * (r - r) + 2 * r)), (Equiv.Perm.sign τ : ℝ) *
            ((∏ j : Fin (2 * (r - r)), chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) p
                ![(⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
                  (τ (Fin.castAdd (2 * r) j))]) *
              ∏ c : Fin r, ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor p
                ((⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
                  (τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val, by have := c.isLt; omega⟩)))
                ((⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
                  (τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
                (b (σ ⟨2 * (r - r) + 2 * c.val + 1, by have := c.isLt; omega⟩)),
                b (σ ⟨2 * (r - r) + 2 * c.val, by have := c.isLt; omega⟩)⟫_ℝ))) =
      (1 / (2 : ℝ) ^ r) *
        ∑ σ : Equiv.Perm (Fin (2 * r)), ∑ τ : Equiv.Perm (Fin (2 * r)),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            ∏ c : Fin r, ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor p
              (b (τ ⟨2 * c.val, by have := c.isLt; omega⟩))
              (b (τ ⟨2 * c.val + 1, by have := c.isLt; omega⟩))
              (b (σ ⟨2 * c.val + 1, by have := c.isLt; omega⟩)),
              b (σ ⟨2 * c.val, by have := c.isLt; omega⟩)⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_assoc, mul_comm (Equiv.Perm.sign σ : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    let ePerm : Equiv.Perm (Fin (2 * r)) ≃ Equiv.Perm (Fin (2 * (r - r) + 2 * r)) :=
      (Equiv.permCongr (finCongr (by omega : 2 * (r - r) + 2 * r = 2 * r))).symm
    refine (Equiv.sum_comp ePerm (fun τ ↦ (Equiv.Perm.sign σ : ℝ) *
      ((Equiv.Perm.sign τ : ℝ) *
      ((∏ j : Fin (2 * (r - r)), chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) p
          ![(⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
            (τ (Fin.castAdd (2 * r) j))]) *
        ∏ c : Fin r, ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor p
          ((⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
            (τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val, by have := c.isLt; omega⟩)))
          ((⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
            (τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val + 1, by have := c.isLt; omega⟩)))
          (b (σ ⟨2 * (r - r) + 2 * c.val + 1, by have := c.isLt; omega⟩)),
          b (σ ⟨2 * (r - r) + 2 * c.val, by have := c.isLt; omega⟩)⟫_ℝ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod1 : (∏ j : Fin (2 * (r - r)),
        chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) p
        ![(⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
          (ePerm τ (Fin.castAdd (2 * r) j))]) = 1 :=
      Finset.prod_eq_one fun j _ ↦ absurd j.isLt (by omega)
    have hsign_e : Equiv.Perm.sign (ePerm τ) = Equiv.Perm.sign τ := by
      simp [ePerm]
    rw [hprod1, one_mul, hsign_e, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have h1 : (⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
        (ePerm τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val, by have := c.isLt; omega⟩)) =
        b (τ ⟨2 * c.val, by have := c.isLt; omega⟩) := by
      simp only [Function.comp_apply]; congr 1
      dsimp [ePerm, Equiv.permCongr_apply]
      apply Fin.ext; simp
    have h2 : (⇑b ∘ Fin.cast (by omega : 2 * (r - r) + 2 * r = 2 * r))
        (ePerm τ (Fin.natAdd (2 * (r - r)) ⟨2 * c.val + 1, by have := c.isLt; omega⟩)) =
        b (τ ⟨2 * c.val + 1, by have := c.isLt; omega⟩) := by
      simp only [Function.comp_apply]; congr 1
      dsimp [ePerm, Equiv.permCongr_apply]
      apply Fin.ext; simp
    have h3 : σ ⟨2 * (r - r) + 2 * c.val + 1, by have := c.isLt; omega⟩ =
        σ ⟨2 * c.val + 1, by have := c.isLt; omega⟩ := by
      congr 1; apply Fin.ext; simp
    have h4 : σ ⟨2 * (r - r) + 2 * c.val, by have := c.isLt; omega⟩ =
        σ ⟨2 * c.val, by have := c.isLt; omega⟩ := by
      congr 1; apply Fin.ext; simp
    let R := (leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor p
    refine congrArg₂ (inner ℝ) ?_ (congrArg b h4)
    refine (congrArg (fun x ↦ R x _ _) h1).trans ?_
    refine (congrArg (fun y ↦ R _ y _) h2).trans ?_
    exact congrArg (fun z ↦ R _ _ z) (congrArg b h3)
  rw [hcast_eq]
  have hpi : Real.pi ^ r ≠ 0 := pow_ne_zero r Real.pi_ne_zero
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  have h3r : (2 : ℝ) ^ (3 * r) = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r := by
    rw [← pow_add]; congr 1; omega
  rw [h3r]
  field_simp

/-- Partitioning `Ψ_{k+1}(p)` by the preimage `σ⁻¹(0)`: all `2*(k + 1)` curvature slots give
equal sums and all `b_{k+1}` one-form slots vanish, so
`Ψ_{k+1}(p) = (2 * (k + 1)) • ∑_{σ : σ(b_{k+1}) = 0} (sign σ) • term_{k+1}(σ)`. -/
private theorem chernPsiAt_succ_eq_smul_slice (hr : 1 ≤ r)
    (e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y) (p : M) (k : Fin r)
    (hth0 : chernTheta s e ⟨0, by omega⟩ p = 0) :
    let b := 2 * (r - (k.val + 1))
    let hb : b + 2 * (k.val + 1) = 2 * r := by have := k.isLt; omega
    chernPsiAt e s ⟨k.val + 1, by have := k.isLt; omega⟩ p =
      ((2 * (k.val + 1) : ℕ) : ℝ) •
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * r)) ↦
            σ ⟨b, by have := k.isLt; omega⟩ = ⟨0, by omega⟩),
          (Equiv.Perm.sign σ : ℝ) •
            castForm hb
              ((wedgeOneList b
                  (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩))).wedge
                (wedgeTwoList (k.val + 1) (fun c ↦
                  chernOmega e (σ ⟨b + 2 * c.val, by have := c.isLt; omega⟩)
                    (σ ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p := by
  intro b hb
  let term (σ : Equiv.Perm (Fin (2 * r))) :
      TangentSpace (𝓡 (2 * r)) p [⋀^Fin (2 * r)]→L[ℝ] ℝ :=
    (Equiv.Perm.sign σ : ℝ) •
      castForm hb
        ((wedgeOneList b (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩))).wedge
          (wedgeTwoList (k.val + 1) (fun c ↦
            chernOmega e (σ ⟨b + 2 * c.val, by have := c.isLt; omega⟩)
              (σ ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p
  change ∑ σ : Equiv.Perm (Fin (2 * r)), term σ =
    ((2 * (k.val + 1) : ℕ) : ℝ) •
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * r)) ↦
          σ ⟨b, by have := k.isLt; omega⟩ = ⟨0, by omega⟩), term σ
  let slice (m : Fin (2 * r)) : Finset (Equiv.Perm (Fin (2 * r))) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * r)) ↦ σ m = ⟨0, by omega⟩)
  -- Partition `Perm (Fin (2 * r))` by `m = σ.symm 0`.
  have hpart : ∑ σ : Equiv.Perm (Fin (2 * r)), term σ =
      ∑ m : Fin (2 * r), ∑ σ ∈ slice m, term σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (2 * r)) ↦
        σ.symm ⟨0, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext σ
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.symm_apply_eq, eq_comm]
  rw [hpart]
  -- Slices with `m < b` vanish because `θ_0(p) = 0`.
  have hlt_zero (m : Fin (2 * r)) (hm : m.val < b) : ∑ σ ∈ slice m, term σ = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hσm : σ m = ⟨0, by omega⟩ := (Finset.mem_filter.mp hσ).2
    ext v
    simp only [term, smul_apply, smul_eq_mul, castForm_apply,
      wedgeOneList_wedge_wedgeTwoList_apply, FunLike.coe_zero, Pi.zero_apply]
    suffices h : ∑ τ : Equiv.Perm (Fin (b + 2 * (k.val + 1))), (Equiv.Perm.sign τ : ℝ) *
        ((∏ j : Fin b, chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) p
          ![(v ∘ Fin.cast hb) (τ (Fin.castAdd (2 * (k.val + 1)) j))]) * _) = 0 by
      rw [h, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hprod : ∏ j : Fin b, chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) p
        ![(v ∘ Fin.cast hb) (τ (Fin.castAdd (2 * (k.val + 1)) j))] = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨m.val, hm⟩ : Fin b)) ?_
      have heq : (⟨m.val, by omega⟩ : Fin (2 * r)) = m := Fin.ext rfl
      rw [heq, hσm, hth0]; rfl
    rw [hprod, zero_mul, mul_zero]
  -- `term` is invariant under right-multiplication by `swapPair b hb c`.
  have hterm_swapPair (c : Fin (k.val + 1)) (σ : Equiv.Perm (Fin (2 * r))) :
      term (σ * swapPair b hb c) = term σ := by
    ext v
    simp only [term, smul_apply, smul_eq_mul, castForm_apply,
      wedgeOneList_wedge_wedgeTwoList_apply, map_mul, sign_swapPair, mul_one,
      Equiv.Perm.mul_apply, swapPair_apply_lt, swapPair_apply_pairEven, swapPair_apply_pairOdd]
    congr 2
    let q : Equiv.Perm (Fin (b + 2 * (k.val + 1))) := swapPair b rfl c
    refine (Equiv.sum_comp (Equiv.mulRight q) _).symm.trans ?_
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsign_q : Equiv.Perm.sign q = 1 := sign_swapPair b rfl c
    simp only [Equiv.coe_mulRight, map_mul, hsign_q, mul_one]
    congr 1
    refine congrArg₂ (fun x y : ℝ ↦ x * y) ?_ ?_
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; funext _; congr 2
      rw [Equiv.Perm.mul_apply]
      have hq := swapPair_apply_lt b rfl c j
      exact congrArg τ hq
    · refine (Equiv.prod_comp (Equiv.swap (0 : Fin (k.val + 1)) c) _).symm.trans ?_
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      let d' := Equiv.swap (0 : Fin (k.val + 1)) c d
      have hd' : Equiv.swap (0 : Fin (k.val + 1)) c d' = d := by
        dsimp [d']
        rw [← Equiv.symm_swap]
        exact Equiv.symm_apply_apply _ d
      have hev' : q (Fin.natAdd b ⟨2 * d'.val, by have := d'.isLt; omega⟩) =
          Fin.natAdd b ⟨2 * d.val, by have := d.isLt; omega⟩ := by
        apply Fin.ext
        simpa [q, Fin.natAdd, hd'] using congrArg Fin.val (swapPair_apply_pairEven b rfl c d')
      have hodd' : q (Fin.natAdd b ⟨2 * d'.val + 1, by have := d'.isLt; omega⟩) =
          Fin.natAdd b ⟨2 * d.val + 1, by have := d.isLt; omega⟩ := by
        apply Fin.ext
        simpa [q, Fin.natAdd, hd', Nat.add_assoc] using
          congrArg Fin.val (swapPair_apply_pairOdd b rfl c d')
      have hσ1 : σ ⟨b + 2 * (Equiv.swap (0 : Fin (k.val + 1)) c d').val,
          by have := (Equiv.swap (0 : Fin (k.val + 1)) c d').isLt; omega⟩ =
          σ ⟨b + 2 * d.val, by have := d.isLt; omega⟩ := by
        congr 1; apply Fin.ext; simp [hd']
      have hσ2 : σ ⟨b + 2 * (Equiv.swap (0 : Fin (k.val + 1)) c d').val + 1,
          by have := (Equiv.swap (0 : Fin (k.val + 1)) c d').isLt; omega⟩ =
          σ ⟨b + 2 * d.val + 1, by have := d.isLt; omega⟩ := by
        congr 1; apply Fin.ext; simp [hd']
      simp only [d'] at hσ1 hσ2 hev' hodd'
      rw [hσ1, hσ2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hev', hodd']
  -- `term` is also invariant under right-multiplication by `swap b (b + 1)`.
  let sw0 : Equiv.Perm (Fin (2 * r)) :=
    Equiv.swap ⟨b, by have := k.isLt; omega⟩ ⟨b + 1, by have := k.isLt; omega⟩
  have hterm_sw0 (σ : Equiv.Perm (Fin (2 * r))) : term (σ * sw0) = term σ := by
    ext v
    have hsign_sw0 : Equiv.Perm.sign sw0 = -1 := Equiv.Perm.sign_swap (by
      intro h; have := congrArg Fin.val h; simp at this)
    simp only [term, smul_apply, smul_eq_mul, castForm_apply,
      wedgeOneList_wedge_wedgeTwoList_apply, map_mul, hsign_sw0, Units.val_neg, Int.cast_neg,
      mul_neg_one, Equiv.Perm.mul_apply]
    have hlt (j : Fin b) :
        sw0 ⟨j.val, by have := j.isLt; omega⟩ = ⟨j.val, by have := j.isLt; omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp at this; have := j.isLt; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; have := j.isLt; omega)
    have hprod_neg (τ : Equiv.Perm (Fin (b + 2 * (k.val + 1)))) :
        (∏ c : Fin (k.val + 1),
          chernOmega e (σ (sw0 ⟨b + 2 * c.val, by have := c.isLt; omega⟩))
            (σ (sw0 ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩)) p
            ![(v ∘ Fin.cast hb) (τ (Fin.natAdd b ⟨2 * c.val, by have := c.isLt; omega⟩)),
              (v ∘ Fin.cast hb)
                (τ (Fin.natAdd b ⟨2 * c.val + 1, by have := c.isLt; omega⟩))]) =
        -(∏ c : Fin (k.val + 1),
          chernOmega e (σ ⟨b + 2 * c.val, by have := c.isLt; omega⟩)
            (σ ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩) p
            ![(v ∘ Fin.cast hb) (τ (Fin.natAdd b ⟨2 * c.val, by have := c.isLt; omega⟩)),
              (v ∘ Fin.cast hb)
                (τ (Fin.natAdd b ⟨2 * c.val + 1, by have := c.isLt; omega⟩))]) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← neg_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · have h0 : sw0 ⟨b + 2 * 0, by have := k.isLt; omega⟩ =
            ⟨b + 1, by have := k.isLt; omega⟩ := by
          simp [sw0]
        have h1 : sw0 ⟨b + 2 * 0 + 1, by have := k.isLt; omega⟩ =
            ⟨b, by have := k.isLt; omega⟩ := by
          simp [sw0]
        simp only [Fin.val_zero, h0, h1]
        exact chernOmega_swap e (σ ⟨b, by have := k.isLt; omega⟩)
          (σ ⟨b + 1, by have := k.isLt; omega⟩) p _
      · refine Finset.prod_congr rfl fun c _ ↦ ?_
        have hce : sw0 ⟨b + 2 * c.succ.val, by have := c.succ.isLt; omega⟩ =
            ⟨b + 2 * c.succ.val, by have := c.succ.isLt; omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have h1 := congrArg Fin.val h; dsimp only [Fin.val_succ] at h1; omega)
            (by intro h; have h1 := congrArg Fin.val h; dsimp only [Fin.val_succ] at h1; omega)
        have hco : sw0 ⟨b + 2 * c.succ.val + 1, by have := c.succ.isLt; omega⟩ =
            ⟨b + 2 * c.succ.val + 1, by have := c.succ.isLt; omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have h1 := congrArg Fin.val h; dsimp only [Fin.val_succ] at h1; omega)
            (by intro h; have h1 := congrArg Fin.val h; dsimp only [Fin.val_succ] at h1; omega)
        rw [hce, hco]
    simp_rw [hlt, hprod_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  -- Every curvature slot `m ≥ b` has the same slice sum as `m = b`.
  have hinv (g : Equiv.Perm (Fin (2 * r))) (x : Fin (2 * r)) : g⁻¹ (g x) = x := by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hge_eq (m : Fin (2 * r)) (hm : b ≤ m.val) :
      ∑ σ ∈ slice m, term σ =
        ∑ σ ∈ slice ⟨b, by have := k.isLt; omega⟩, term σ := by
    let c : Fin (k.val + 1) := ⟨(m.val - b) / 2, by have := m.isLt; omega⟩
    by_cases hpar : (m.val - b) % 2 = 0
    · have hm_eq : m = ⟨b + 2 * c.val, by have := c.isLt; omega⟩ := Fin.ext (by dsimp [c]; omega)
      have hsp : swapPair b hb c ⟨b, by have := k.isLt; omega⟩ =
          ⟨b + 2 * c.val, by have := c.isLt; omega⟩ := by
        simpa [Fin.val_zero, mul_zero, add_zero, Equiv.swap_apply_left] using
          swapPair_apply_pairEven b hb c (0 : Fin (k.val + 1))
      refine Finset.sum_bij (fun σ _ ↦ σ * swapPair b hb c) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [Equiv.Perm.mul_apply, hsp, ← hm_eq, hσ]
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro ρ hρ
        refine ⟨ρ * (swapPair b hb c)⁻¹, ?_, by simp⟩
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        rw [Equiv.Perm.mul_apply, hm_eq, ← hsp, hinv, hρ]
      · intro σ _; exact (hterm_swapPair c σ).symm
    · have hm_eq : m = ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩ :=
        Fin.ext (by dsimp [c]; omega)
      have hsw : sw0 ⟨b, by have := k.isLt; omega⟩ = ⟨b + 1, by have := k.isLt; omega⟩ :=
        Equiv.swap_apply_left _ _
      have hsp : swapPair b hb c ⟨b + 1, by have := k.isLt; omega⟩ =
          ⟨b + 2 * c.val + 1, by have := c.isLt; omega⟩ := by
        simpa [Fin.val_zero, mul_zero, add_zero, Equiv.swap_apply_left] using
          swapPair_apply_pairOdd b hb c (0 : Fin (k.val + 1))
      refine Finset.sum_bij (fun σ _ ↦ σ * swapPair b hb c * sw0) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsw, hsp, ← hm_eq, hσ]
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel (mul_right_cancel h)
      · intro ρ hρ
        refine ⟨ρ * sw0⁻¹ * (swapPair b hb c)⁻¹, ?_, by simp [mul_assoc]⟩
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hm_eq, ← hsp, hinv, ← hsw, hinv, hρ]
      · intro σ _; rw [hterm_sw0, hterm_swapPair]
  -- Sum over `m : Fin (2 * r)`: `b` terms are zero and `2 * (k + 1)` terms equal the slice.
  set S := ∑ σ ∈ slice ⟨b, by have := k.isLt; omega⟩, term σ
  have hsum_eq : (∑ m : Fin (2 * r), ∑ σ ∈ slice m, term σ) =
      ∑ m : Fin (2 * r), if b ≤ m.val then S else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · exact hge_eq m hm
    · exact hlt_zero m (by omega)
  rw [hsum_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  have hcard : (Finset.univ.filter (fun m : Fin (2 * r) ↦ b ≤ m.val)).card = 2 * (k.val + 1) := by
    have hbij : (Finset.univ.filter (fun m : Fin (2 * r) ↦ b ≤ m.val)).card =
        (Finset.univ : Finset (Fin (2 * (k.val + 1)))).card := by
      refine Finset.card_bij (fun m _ ↦ ⟨m.val - b, by have := m.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 : b ≤ m₁.val := (Finset.mem_filter.mp hm₁).2
        have h2 : b ≤ m₂.val := (Finset.mem_filter.mp hm₂).2
        have hval := congrArg Fin.val h
        exact Fin.ext (by dsimp at hval; omega)
      · intro d _
        refine ⟨⟨b + d.val, by have := d.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
        simp
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- **Telescoping recurrence for `d Φ_k` at the center `p`**:
`d Φ_k(p) = Ψ_k(p) - ((2r - 2k - 1) / (2(k + 1))) • Ψ_{k+1}(p)`. -/
private theorem mextDeriv_chernPhiFrame_at_center (hr : 1 ≤ r) {p : M} {R : ℝ} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R))
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (hunit : ∀ y ∈ U, ‖s y‖ = 1) (hb0 : b ⟨0, by omega⟩ = s p) (k : Fin r) :
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b
    castForm (by omega : 2 * r - 1 + 1 = 2 * r)
      (mextDeriv (chernPhiFrame hr s e k)) p =
      chernPsiAt e s ⟨k.val, by have := k.isLt; omega⟩ p -
        (((2 * r - 2 * k.val - 1 : ℕ) : ℝ) / ((2 * (k.val + 1) : ℕ) : ℝ)) •
          chernPsiAt e s ⟨k.val + 1, by have := k.isLt; omega⟩ p := by
  intro e
  set V := riemannianExp (𝓡 (2 * r)) M p '' ball 0 R
  have hV : IsOpen V := hN.isOpen_image
  have hpV : p ∈ V := hN.self_mem_image
  have he_at (i : Fin (2 * r)) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
        (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e i y)) p :=
    (hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt (hV.mem_nhds hpV)
  have hth0 : chernTheta s e ⟨0, by omega⟩ p = 0 :=
    chernTheta_zero_center (hr := hr) hU hpU b hN hs hunit hb0
  have hdu_eq (i : Fin (2 * r)) :
      mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i)) p = chernTheta s e i p := by
    have hth := chernTheta_eq_du_add_sum hU b hN hs i ⟨hpV, hpU⟩
    dsimp only at hth
    have hsum0 : (∑ j : Fin (2 * r), chernU s e j p • chernTheta (e j) e i p) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : chernTheta (e j) e i p = 0 := by
        ext w; simp [e, chernTheta_apply, hN.leviCivitaConnection_normalOrthonormalFrame_self b j]
      rw [h0, smul_zero]
    rw [hsum0, add_zero] at hth
    exact hth.symm
  have hu_at (i : Fin (2 * r)) :
      chernU s e i p = if i = ⟨0, by omega⟩ then 1 else 0 := by
    simp only [chernU_apply, e, hN.normalOrthonormalFrame_self, ← hb0]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : i = ⟨0, by omega⟩ <;> simp [h, eq_comm]
  set a := 2 * (r - 1 - k.val) + 1
  set b' := 2 * (r - (k.val + 1))
  have ha_eq : a = b' + 1 := by have := k.isLt; omega
  have ha : a + 2 * k.val = 2 * r - 1 := by have := k.isLt; omega
  have hb' : b' + 2 * (k.val + 1) = 2 * r := by have := k.isLt; omega
  have hbk : 2 * (r - k.val) = a + 1 := by have := k.isLt; omega
  let W1 (σ : Equiv.Perm (Fin (2 * r))) : RoughForm (𝓡 (2 * r)) M ℝ a :=
    wedgeOneList a (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))
  let W2 (σ : Equiv.Perm (Fin (2 * r))) : RoughForm (𝓡 (2 * r)) M ℝ (2 * k.val) :=
    wedgeTwoList k.val (fun c ↦
      chernOmega e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩)
        (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩))
  have hW1_sm (σ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin a]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin a]→L[ℝ] ℝ) y
          (W1 σ y)) p :=
    contMDiffAt_wedgeOneList a _ fun j ↦ contMDiffAt_chernTheta hU hpU _ hs (he_at _)
  have hW2_sm (σ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * k.val)]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * k.val)]→L[ℝ] ℝ) y (W2 σ y)) p :=
    contMDiffAt_wedgeTwoList k.val _ fun c ↦ contMDiffAt_chernOmega _ _ (he_at _) (he_at _)
  have hW12_sm (σ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
          (castForm ha ((W1 σ).wedge (W2 σ)) y)) p :=
    contMDiffAt_castForm ha (by
      simpa only [RoughForm.wedge_def] using
        (hW1_sm σ).wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) (hW2_sm σ))
  have hu_sm (σ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞ (chernU s e (σ ⟨0, by omega⟩)) p :=
    contMDiffAt_chernU _ (hs.contMDiffAt (hU.mem_nhds hpU)) (he_at _)
  -- Differentiate the sum defining `chernPhiFrame`.
  have hdPhi : mextDeriv (chernPhiFrame hr s e k) p =
      ∑ σ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) •
        mextDeriv (fun y ↦ chernU s e (σ ⟨0, by omega⟩) y •
          castForm ha ((W1 σ).wedge (W2 σ)) y) p := by
    rw [chernPhiFrame_def]
    let fσ (σ : Equiv.Perm (Fin (2 * r))) : RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
      (Equiv.Perm.sign σ : ℝ) • fun y ↦ chernU s e (σ ⟨0, by omega⟩) y •
        castForm ha ((W1 σ).wedge (W2 σ)) y
    have hfσ (σ : Equiv.Perm (Fin (2 * r))) : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y (fσ σ y)) p :=
      (contMDiffAt_const.smul_section ((hu_sm σ).smul_section (hW12_sm σ))).of_le (by simp)
    change mextDeriv (∑ σ : Equiv.Perm (Fin (2 * r)), fσ σ) p = _
    rw [mextDeriv_sum_at Finset.univ fσ p (fun σ _ ↦ hfσ σ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change mextDeriv ((Equiv.Perm.sign σ : ℝ) • fun y ↦
      chernU s e (σ ⟨0, by omega⟩) y •
      castForm ha ((W1 σ).wedge (W2 σ)) y) p = _
    rw [mextDeriv_smul]; rfl
  -- Split each summand via `mextDeriv_fun_smul` into Term A (`du ∧ W1 ∧ W2`) and
  -- Term B (`u • d(W1 ∧ W2)`).
  let termA (σ : Equiv.Perm (Fin (2 * r))) :
      TangentSpace (𝓡 (2 * r)) p [⋀^Fin (2 * r)]→L[ℝ] ℝ :=
    (Equiv.Perm.sign σ : ℝ) •
      castForm (by omega : 2 * (r - k.val) + 2 * k.val = 2 * r)
        ((wedgeOneList (2 * (r - k.val))
            (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩))).wedge
          (wedgeTwoList k.val (fun c ↦
            chernOmega e (σ ⟨2 * (r - k.val) + 2 * c.val, by have := c.isLt; omega⟩)
              (σ ⟨2 * (r - k.val) + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p
  let termB (σ : Equiv.Perm (Fin (2 * r))) :
      TangentSpace (𝓡 (2 * r)) p [⋀^Fin (2 * r)]→L[ℝ] ℝ :=
    (Equiv.Perm.sign σ : ℝ) • (chernU s e (σ ⟨0, by omega⟩) p •
      castForm (by omega : a + 2 * k.val + 1 = 2 * r)
        (mextDeriv ((W1 σ).wedge (W2 σ))) p)
  have hsplit : castForm (by omega : 2 * r - 1 + 1 = 2 * r)
      (mextDeriv (chernPhiFrame hr s e k)) p =
      (∑ σ : Equiv.Perm (Fin (2 * r)), termA σ) +
        (∑ σ : Equiv.Perm (Fin (2 * r)), termB σ) := by
    ext v
    rw [castForm_apply, hdPhi]
    simp only [add_apply, sum_apply,
      smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mextDeriv_fun_smul ((hu_sm σ).mdifferentiableAt (by simp))
      ((hW12_sm σ).mdifferentiableAt (by simp)), mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Term A: `du_{σ 0} ∧ (W1 ∧ W2)` equals `termA σ`.
      congr 1
      have h1 : ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r))
          (chernU s e (σ ⟨0, by omega⟩)))).wedge (castForm ha ((W1 σ).wedge (W2 σ)))) p
          ((v ∘ Fin.cast (by omega : 2 * r - 1 + 1 = 2 * r)) ∘
            Fin.cast (by omega : 0 + 1 + (2 * r - 1) = 2 * r - 1 + 1)) =
          ((chernTheta s e (σ ⟨0, by omega⟩)).wedge ((W1 σ).wedge (W2 σ))) p
            (v ∘ Fin.cast (by omega : 1 + (a + 2 * k.val) = 2 * r)) := by
        rw [wedge_castForm_right ha]
        simp only [RoughForm.wedge_apply, hdu_eq, Function.comp_def, Fin.cast_cast]
      rw [h1]
      have hassoc := RoughForm.wedge_assoc (chernTheta s e (σ ⟨0, by omega⟩)) (W1 σ) (W2 σ) p
        (v ∘ Fin.cast (by omega : 1 + a + 2 * k.val = 2 * r))
      have h2 : ((chernTheta s e (σ ⟨0, by omega⟩)).wedge ((W1 σ).wedge (W2 σ))) p
          (v ∘ Fin.cast (by omega : 1 + (a + 2 * k.val) = 2 * r)) =
          (((chernTheta s e (σ ⟨0, by omega⟩)).wedge (W1 σ)).wedge (W2 σ)) p
            (v ∘ Fin.cast (by omega : 1 + a + 2 * k.val = 2 * r)) := by
        simpa [Function.comp_def] using hassoc.symm
      rw [h2]
      change _ = castForm _ _ p v
      rw [castForm_apply]
      have hcons : Fin.cons (chernTheta s e (σ ⟨0, by omega⟩))
          (fun j : Fin a ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩)) =
          fun j : Fin (a + 1) ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩) := by
        funext j; refine Fin.cases ?_ ?_ j <;> simp
      have hW2_eq : W2 σ = wedgeTwoList k.val (fun c ↦
          chernOmega e (σ ⟨2 * (r - k.val) + 2 * c.val, by have := c.isLt; omega⟩)
            (σ ⟨2 * (r - k.val) + 2 * c.val + 1, by have := c.isLt; omega⟩)) := by
        dsimp [W2]; congr 1; funext c; congr 2 <;> (ext; simp; omega)
      rw [hW2_eq]
      have hW1_rhs :
          wedgeOneList (2 * (r - k.val))
            (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩)) =
          castForm hbk.symm
            (wedgeOneList (a + 1)
              (fun j ↦ chernTheta s e (σ ⟨j.val, by have := j.isLt; omega⟩))) :=
        wedgeOneList_eq_castForm hbk _ _ (fun _ ↦ rfl)
      rw [hW1_rhs, RoughForm.wedge_apply, RoughForm.wedge_apply]
      have hfac0 : ((1 + a).factorial : ℝ) = ((2 * (r - k.val)).factorial : ℝ) :=
        congrArg (fun n ↦ (n.factorial : ℝ)) (by omega : 1 + a = 2 * (r - k.val))
      rw [hfac0]
      congr 1
      let eperm := Equiv.permCongr
        (finCongr (by omega : 2 * (r - k.val) + 2 * k.val = 1 + a + 2 * k.val))
      refine (Equiv.sum_comp eperm _).symm.trans ?_
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      congr 1
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [castForm_apply]
        have hone := one_wedge_wedgeOneList a (chernTheta s e (σ ⟨0, by omega⟩))
          (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩)) p
          ((fun i ↦ (v ∘ Fin.cast (by omega : 2 * (r - k.val) + 2 * k.val = 2 * r))
              (τ (Fin.castAdd (2 * k.val) i))) ∘ Fin.cast hbk.symm)
        rw [hcons] at hone
        rw [← hone]
        congr 1
      · congr 1; funext j
        simp only [Function.comp_apply, eperm, Equiv.permCongr_apply]
        congr 1; apply Fin.ext
        simp only [Fin.val_cast, finCongr_apply]
        exact congrArg Fin.val (congrArg τ (Fin.ext (by
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)))
    · -- Term B: `u_{σ 0} * d(castForm ha (W1 ∧ W2))`.
      simp only [termB, smul_apply, smul_eq_mul, castForm_apply]
      rw [mextDeriv_castForm ha]
      simp only [Function.comp_def, Fin.cast_cast]
  -- Evaluate `∑ σ, termB σ` in terms of the slice sum for `Ψ_{k+1}`.
  let sliceTerm (ρ : Equiv.Perm (Fin (2 * r))) :
      TangentSpace (𝓡 (2 * r)) p [⋀^Fin (2 * r)]→L[ℝ] ℝ :=
    (Equiv.Perm.sign ρ : ℝ) •
      castForm hb'
        ((wedgeOneList b' (fun j ↦ chernTheta s e (ρ ⟨j.val, by have := j.isLt; omega⟩))).wedge
          (wedgeTwoList (k.val + 1) (fun c ↦
            chernOmega e (ρ ⟨b' + 2 * c.val, by have := c.isLt; omega⟩)
              (ρ ⟨b' + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p
  have hB_eq : (∑ σ : Equiv.Perm (Fin (2 * r)), termB σ) =
      -((a : ℝ) • ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
          ρ ⟨b', by have := k.isLt; omega⟩ = ⟨0, by omega⟩), sliceTerm ρ) := by
    have hB_filt : (∑ σ : Equiv.Perm (Fin (2 * r)), termB σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * r)) ↦
            σ ⟨0, by omega⟩ = ⟨0, by omega⟩), termB σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : σ ⟨0, by omega⟩ = ⟨0, by omega⟩
      · simp [hσ]
      · simp only [hσ, ↓reduceIte, termB]
        rw [hu_at]
        simp [hσ]
    rw [hB_filt]
    have htermB_val (σ : Equiv.Perm (Fin (2 * r)))
        (hσ : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) :
        termB σ =
          -∑ i : Fin (b' + 1), sliceTerm (σ * shiftPerm b' (by have := k.isLt; omega) i) := by
      ext v
      simp only [termB, hu_at, hσ, ↓reduceIte, one_smul, smul_apply,
        smul_eq_mul, castForm_apply, neg_apply,
        sum_apply]
      rw [mextDeriv_wedge ((hW1_sm σ).mdifferentiableAt (by simp))
        ((hW2_sm σ).mdifferentiableAt (by simp))]
      have hdW2 : mextDeriv (W2 σ) p = 0 :=
        mextDeriv_wedgeTwoList_eq_zero k.val _
          (fun c ↦ (contMDiffAt_chernOmega _ _ (he_at _) (he_at _)).of_le (by simp))
          (fun c ↦ mextDeriv_chernOmega_center b hN _ _)
      have hsecond0 : ((W1 σ).wedge (mextDeriv (W2 σ))) p
          ((v ∘ Fin.cast (by omega : a + 2 * k.val + 1 = 2 * r)) ∘
            Fin.cast (by omega : a + (2 * k.val + 1) = a + 2 * k.val + 1)) = 0 := by
        simp [RoughForm.wedge_apply, hdW2]
      rw [hsecond0, smul_zero, add_zero]
      have hW1_eq : W1 σ =
          castForm ha_eq.symm
            (wedgeOneList (b' + 1) (fun j ↦
              chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))) :=
        wedgeOneList_eq_castForm ha_eq _ _ (fun _ ↦ rfl)
      have hdW1_val (u : Fin (a + 1) → TangentSpace (𝓡 (2 * r)) p) :
          mextDeriv (W1 σ) p u =
            ∑ i : Fin (b' + 1), (-1 : ℝ) ^ i.val *
              ((wedgeOneList b' (fun j ↦
                  chernTheta s e (σ ⟨(i.succAbove j).val + 1,
                    by have := (i.succAbove j).isLt; omega⟩))).wedge
                (mextDeriv (chernTheta s e (σ ⟨i.val + 1, by have := i.isLt; omega⟩)))) p
                (u ∘ Fin.cast (by omega : b' + 2 = a + 1)) := by
        rw [hW1_eq, mextDeriv_castForm ha_eq.symm,
          mextDeriv_wedgeOneList_succ b' _ (fun j ↦
            (contMDiffAt_chernTheta hU hpU _ hs (he_at _)).of_le (by simp))]
      have hwedge_sum :
          ((mextDeriv (W1 σ)).wedge (W2 σ)) p
            ((v ∘ Fin.cast (by omega : a + 2 * k.val + 1 = 2 * r)) ∘
              Fin.cast (by omega : a + 1 + 2 * k.val = a + 2 * k.val + 1)) =
            ∑ i : Fin (b' + 1), (-1 : ℝ) ^ i.val *
              ((((wedgeOneList b' (fun j ↦
                    chernTheta s e (σ ⟨(i.succAbove j).val + 1,
                      by have := (i.succAbove j).isLt; omega⟩))).wedge
                  (mextDeriv (chernTheta s e (σ ⟨i.val + 1, by have := i.isLt; omega⟩)))).wedge
                (W2 σ)) p (v ∘ Fin.cast (by omega : b' + 2 + 2 * k.val = 2 * r))) := by
        rw [RoughForm.wedge_apply, smul_eq_mul]
        simp_rw [Units.smul_def, zsmul_eq_mul, hdW1_val, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RoughForm.wedge_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        let eperm := Equiv.permCongr
          (finCongr (by omega : b' + 2 + 2 * k.val = a + 1 + 2 * k.val))
        refine (Equiv.sum_comp eperm _).symm.trans ?_
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]
        simp only [Units.smul_def, zsmul_eq_mul, Function.comp_apply, eperm,
          Equiv.permCongr_apply]
        have hfac1 : ((a + 1).factorial : ℝ) = ((b' + (1 + 1)).factorial : ℝ) :=
          congrArg (fun n ↦ (n.factorial : ℝ)) (by omega : a + 1 = b' + (1 + 1))
        rw [hfac1]
        have hcomm (c s t x y : ℝ) : c * (s * (t * x * y)) = t * (c * (s * (x * y))) := by ring
        rw [hcomm]
        refine congrArg _ (congrArg _ (congrArg _ (congrArg₂ (· * ·) ?_ ?_)))
        · congr 1
        · congr 1; funext x; congr 1; apply Fin.ext
          simp only [Fin.val_cast, finCongr_apply]
          exact congrArg Fin.val (congrArg τ (Fin.ext (by
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)))
      rw [hwedge_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      -- Rewrite each `i`-summand via `d θ = -Ω_{0, ·}`, `two_wedge_wedgeTwoList`, `shiftPerm`.
      let pPerm : Equiv.Perm (Fin (2 * r)) := shiftPerm (m := 2 * r) b' (by have := k.isLt; omega) i
      have hsignP : (Equiv.Perm.sign (σ * pPerm) : ℝ) =
          (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ i.val := by
        rw [map_mul, sign_shiftPerm]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hdth : mextDeriv (chernTheta s e (σ ⟨i.val + 1, by have := i.isLt; omega⟩)) p =
          -chernOmega e ((σ * pPerm) ⟨b', by have := k.isLt; omega⟩)
            ((σ * pPerm) ⟨b' + 1, by have := k.isLt; omega⟩) p := by
        rw [mextDeriv_chernTheta_center (hr := hr) hU hpU b hN hs hb0, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, shiftPerm_apply_b, shiftPerm_apply_b_succ, hσ]
      have hinner :
          ((((wedgeOneList b' (fun j ↦
                chernTheta s e (σ ⟨(i.succAbove j).val + 1,
                  by have := (i.succAbove j).isLt; omega⟩))).wedge
              (mextDeriv (chernTheta s e (σ ⟨i.val + 1, by have := i.isLt; omega⟩)))).wedge
            (W2 σ)) p (v ∘ Fin.cast (by omega : b' + 2 + 2 * k.val = 2 * r))) =
          -(((wedgeOneList b' (fun j ↦
                chernTheta s e ((σ * pPerm) ⟨j.val, by have := j.isLt; omega⟩))).wedge
              (wedgeTwoList (k.val + 1) (fun c ↦
                chernOmega e ((σ * pPerm) ⟨b' + 2 * c.val, by have := c.isLt; omega⟩)
                  ((σ * pPerm) ⟨b' + 2 * c.val + 1, by have := c.isLt; omega⟩)))) p
              (v ∘ Fin.cast hb')) := by
        have hneg_pull :
            ((((wedgeOneList b' (fun j ↦
                  chernTheta s e (σ ⟨(i.succAbove j).val + 1,
                    by have := (i.succAbove j).isLt; omega⟩))).wedge
                (mextDeriv (chernTheta s e (σ ⟨i.val + 1, by have := i.isLt; omega⟩)))).wedge
              (W2 σ)) p (v ∘ Fin.cast (by omega : b' + 2 + 2 * k.val = 2 * r))) =
            -((((wedgeOneList b' (fun j ↦
                  chernTheta s e ((σ * pPerm) ⟨j.val, by have := j.isLt; omega⟩))).wedge
                (chernOmega e ((σ * pPerm) ⟨b', by have := k.isLt; omega⟩)
                  ((σ * pPerm) ⟨b' + 1, by have := k.isLt; omega⟩))).wedge
              (W2 σ)) p (v ∘ Fin.cast (by omega : b' + 2 + 2 * k.val = 2 * r))) := by
          have hw1_eq : (fun j : Fin b' ↦ chernTheta s e (σ ⟨(i.succAbove j).val + 1,
              by have := (i.succAbove j).isLt; omega⟩)) =
              fun j : Fin b' ↦
                chernTheta s e ((σ * pPerm) ⟨j.val, by have := j.isLt; omega⟩) := by
            funext j; rw [Equiv.Perm.mul_apply, shiftPerm_apply_lt]
          rw [hw1_eq]
          simp only [RoughForm.wedge_apply, hdth, neg_apply,
            mul_neg, neg_mul, Finset.sum_neg_distrib, smul_neg]
        rw [hneg_pull]
        congr 1
        rw [RoughForm.wedge_assoc]
        have hcons2 : Fin.cons
            (chernOmega e ((σ * pPerm) ⟨b', by have := k.isLt; omega⟩)
              ((σ * pPerm) ⟨b' + 1, by have := k.isLt; omega⟩))
            (fun c : Fin k.val ↦
              chernOmega e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩)
                (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩)) =
            fun c : Fin (k.val + 1) ↦
              chernOmega e ((σ * pPerm) ⟨b' + 2 * c.val, by have := c.isLt; omega⟩)
                ((σ * pPerm) ⟨b' + 2 * c.val + 1, by have := c.isLt; omega⟩) := by
          funext c
          refine Fin.cases ?_ ?_ c
          · simp
          · intro c'
            simp only [Fin.cons_succ, Fin.val_succ, Equiv.Perm.mul_apply]
            have h1 : pPerm ⟨b' + 2 * (c'.val + 1), by have := c'.isLt; omega⟩ =
                ⟨a + 1 + 2 * c'.val, by have := c'.isLt; omega⟩ := by
              rw [shiftPerm_apply_ge _ _ _ _ (by change b' + 2 ≤ b' + 2 * (c'.val + 1); omega)]
              ext; dsimp; omega
            have h2 : pPerm ⟨b' + 2 * (c'.val + 1) + 1, by have := c'.isLt; omega⟩ =
                ⟨a + 1 + 2 * c'.val + 1, by have := c'.isLt; omega⟩ := by
              rw [shiftPerm_apply_ge _ _ _ _ (by change b' + 2 ≤ b' + 2 * (c'.val + 1) + 1; omega)]
              ext; dsimp; omega
            rw [h1, h2]
        rw [RoughForm.wedge_apply, RoughForm.wedge_apply]
        have hfac2 : ((2 + 2 * k.val).factorial : ℝ) = ((2 * (k.val + 1)).factorial : ℝ) :=
          congrArg (fun n : ℕ ↦ (n.factorial : ℝ)) (by omega)
        rw [hfac2]
        congr 1
        let eperm := Equiv.permCongr
          (finCongr (by omega : b' + 2 * (k.val + 1) = b' + (2 + 2 * k.val)))
        refine (Equiv.sum_comp eperm _).symm.trans ?_
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]
        congr 1
        refine congrArg₂ (· * ·) ?_ ?_
        · congr 1
        · have htwo := two_wedge_wedgeTwoList k.val
            (chernOmega e ((σ * pPerm) ⟨b', by have := k.isLt; omega⟩)
              ((σ * pPerm) ⟨b' + 1, by have := k.isLt; omega⟩))
            (fun c ↦ chernOmega e (σ ⟨a + 1 + 2 * c.val, by have := c.isLt; omega⟩)
              (σ ⟨a + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩)) p
            (fun j ↦ (v ∘ Fin.cast hb') (τ (Fin.natAdd b' j)))
          rw [hcons2] at htwo
          rw [← htwo]
          congr 1
      rw [hinner]
      change _ = -(sliceTerm (σ * pPerm) v)
      simp only [sliceTerm, smul_apply, smul_eq_mul, castForm_apply,
        hsignP]
      ring
    rw [Finset.sum_congr rfl fun σ hσ ↦ htermB_val σ (Finset.mem_filter.mp hσ).2,
      Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    have hinner_eq (i : Fin (b' + 1)) :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * r)) ↦
            σ ⟨0, by omega⟩ = ⟨0, by omega⟩),
          sliceTerm (σ * shiftPerm b' (by have := k.isLt; omega) i) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm (Fin (2 * r)) ↦
            ρ ⟨b', by have := k.isLt; omega⟩ = ⟨0, by omega⟩), sliceTerm ρ := by
      let pPerm : Equiv.Perm (Fin (2 * r)) := shiftPerm (m := 2 * r) b' (by have := k.isLt; omega) i
      have hinv (g : Equiv.Perm (Fin (2 * r))) (x : Fin (2 * r)) : g⁻¹ (g x) = x := by
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      refine Finset.sum_bij (fun σ _ ↦ σ * pPerm) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [Equiv.Perm.mul_apply, shiftPerm_apply_b, hσ]
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro ρ hρ
        refine ⟨ρ * pPerm⁻¹, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        have hsb : pPerm ⟨b', by have := k.isLt; omega⟩ = ⟨0, by omega⟩ :=
          shiftPerm_apply_b b' (by have := k.isLt; omega) i
        rw [Equiv.Perm.mul_apply, ← hsb, hinv, hρ, hsb]
    simp_rw [hinner_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ha_eq]
  -- Combine Term A (`= Ψ_k`) and Term B (`= -(a / (2 * (k + 1))) • Ψ_{k+1}`).
  rw [hsplit, hB_eq, chernPsiAt_succ_eq_smul_slice hr e s p k hth0, smul_smul]
  have hk_ne : ((2 * (k.val + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (((2 * r - 2 * k.val - 1 : ℕ) : ℝ) / ((2 * (k.val + 1) : ℕ) : ℝ)) *
      ((2 * (k.val + 1) : ℕ) : ℝ) = (a : ℝ) := by
    rw [div_mul_cancel₀ _ hk_ne]
    congr 1; have := k.isLt; omega
  rw [hcoeff, sub_eq_add_neg]
  rfl

/-- Algebraic recurrence relating consecutive Chern coefficients `c_k` and `c_{k+1}`. -/
private theorem chernCoeff_mul_ratio (k : Fin r) (hk : k.val + 1 < r) :
    chernCoeff r k * (((2 * r - 2 * k.val - 1 : ℕ) : ℝ) / ((2 * (k.val + 1) : ℕ) : ℝ)) =
      chernCoeff r ⟨k.val + 1, hk⟩ := by
  simp only [chernCoeff_def]
  have hm1 : r - 1 - k.val = (r - 1 - (k.val + 1)) + 1 := by omega
  have hm2 : 2 * r - 2 * k.val - 1 = (2 * r - 2 * (k.val + 1) - 1) + 2 := by omega
  have hfac1 : ((r - 1 - k.val).factorial : ℝ) =
      ((r - 1 - (k.val + 1) + 1 : ℕ) : ℝ) * ((r - 1 - (k.val + 1)).factorial : ℝ) := by
    rw [hm1, Nat.factorial_succ, Nat.cast_mul]
  have hfac2 : ((2 * r - 2 * k.val - 1).factorial : ℝ) =
      ((2 * r - 2 * (k.val + 1) - 1 + 2 : ℕ) : ℝ) *
        ((2 * r - 2 * (k.val + 1) - 1 + 1 : ℕ) : ℝ) *
        ((2 * r - 2 * (k.val + 1) - 1).factorial : ℝ) := by
    rw [hm2, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  have hfack : ((k.val + 1).factorial : ℝ) = ((k.val + 1 : ℕ) : ℝ) * (k.val.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hpow : (2 : ℝ) ^ (2 * (k.val + 1) + 1) = (2 : ℝ) ^ (2 * k.val + 1) * 4 := by
    rw [show 2 * (k.val + 1) + 1 = (2 * k.val + 1) + 2 by omega, pow_add]; norm_num
  have h2k : ((2 * (k.val + 1) : ℕ) : ℝ) = 2 * ((k.val + 1 : ℕ) : ℝ) := by push_cast; ring
  have heq_odd : ((2 * r - 2 * k.val - 1 : ℕ) : ℝ) =
      ((2 * r - 2 * (k.val + 1) - 1 + 2 : ℕ) : ℝ) := by congr 1
  have heq_even : ((2 * r - 2 * (k.val + 1) - 1 + 1 : ℕ) : ℝ) =
      2 * ((r - 1 - (k.val + 1) + 1 : ℕ) : ℝ) := by
    have : 2 * r - 2 * (k.val + 1) - 1 + 1 = 2 * (r - 1 - (k.val + 1) + 1) := by omega
    rw [this]; push_cast; ring
  rw [hfac1, hfac2, hfack, hpow, h2k, heq_odd, heq_even]
  have hne1 : (2 : ℝ) ^ (2 * k.val + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne2 : Real.pi ^ r ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hne3 : (k.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : ((2 * r - 2 * (k.val + 1) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne5 : ((k.val + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne6 : ((r - 1 - (k.val + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne7 : ((2 * r - 2 * (k.val + 1) - 1 + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  norm_num

/-- Last-step coefficient identity: `c_{r-1} * (1 / (2r)) = 1 / (2^(2r) * π^r * r!)`. -/
private theorem chernCoeff_last_mul_ratio (hr : 1 ≤ r) :
    chernCoeff r ⟨r - 1, by omega⟩ *
      (((2 * r - 2 * (r - 1) - 1 : ℕ) : ℝ) / ((2 * (r - 1 + 1) : ℕ) : ℝ)) =
      1 / ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) := by
  simp only [chernCoeff_def]
  have hsub1 : r - 1 - (r - 1) = 0 := by omega
  have hsub2 : 2 * r - 2 * (r - 1) - 1 = 1 := by omega
  have hr1 : r - 1 + 1 = r := by omega
  have hpow : (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ (2 * (r - 1) + 1) * 2 := by
    rw [show 2 * r = (2 * (r - 1) + 1) + 1 by omega, pow_succ]
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    conv_lhs => rw [← hr1]
    rw [Nat.factorial_succ, Nat.cast_mul, hr1]
  rw [hsub1, hsub2, hr1, hpow, hfac]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_mul,
    Nat.cast_ofNat]
  have hne1 : (2 : ℝ) ^ (2 * (r - 1) + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne2 : Real.pi ^ r ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hne3 : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **Chern's Fundamental Transgression Identity**: on an open set `U` where the unit vector
field `s` is smooth, the exterior derivative of Chern's transgression `(2r - 1)`-form equals
minus the Chern–Gauss–Bonnet Euler density times the Riemannian volume form. -/
theorem mextDeriv_chernTransgressionForm
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (hunit : ∀ y ∈ U, ‖s y‖ = 1) :
    castForm (by omega : 2 * r - 1 + 1 = 2 * r)
      (mextDeriv (chernTransgressionForm o hr s)) x =
      -(chernGaussBonnetDensity (𝓡 (2 * r)) M r finrank_euclideanSpace_fin x) •
        riemannianVolumeForm o x := by
  obtain ⟨b, hb, hb0⟩ := exists_orthonormalBasis_orientation_zero o hr x (hunit x hx)
  obtain ⟨R, _, hN⟩ := exists_isNormalDomain_ball (I := 𝓡 (2 * r)) x
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M x (ball 0 R) b
  have hth0 : chernTheta s e ⟨0, by omega⟩ x = 0 :=
    chernTheta_zero_center (hr := hr) hU hx b hN hs hunit hb0
  -- Replace `chernPhi` with `chernPhiFrame` near `x` and differentiate the finite sum.
  have hd_eq : castForm (by omega : 2 * r - 1 + 1 = 2 * r)
      (mextDeriv (chernTransgressionForm o hr s)) x =
      ∑ k : Fin r, chernCoeff r k •
        castForm (by omega : 2 * r - 1 + 1 = 2 * r) (mextDeriv (chernPhiFrame hr s e k)) x := by
    have hdsum : mextDeriv (chernTransgressionForm o hr s) x =
        ∑ k : Fin r, chernCoeff r k • mextDeriv (chernPhiFrame hr s e k) x := by
      rw [chernTransgressionForm_def]
      let fk (k : Fin r) : RoughForm (𝓡 (2 * r)) M ℝ (2 * r - 1) :=
        chernCoeff r k • chernPhi o hr s k
      have hfk (k : Fin r) : ContMDiffAt (𝓡 (2 * r))
          ((𝓡 (2 * r)).prod
            𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) 1
          (fun y ↦ TotalSpace.mk'
            ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y (fk k y)) x :=
        (contMDiffAt_const.smul_section (contMDiffAt_chernPhi o hr hU hx k hs)).of_le (by simp)
      change mextDeriv (∑ k : Fin r, fk k) x = _
      rw [mextDeriv_sum_at Finset.univ fk x (fun k _ ↦ hfk k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change mextDeriv (chernCoeff r k • chernPhi o hr s k) x = _
      rw [mextDeriv_smul, Pi.smul_apply,
        mextDeriv_congr_of_eventuallyEq (chernPhi_eventuallyEq_normalFrame o hr x s b hb hN k)]
    ext v
    rw [castForm_apply, hdsum]
    simp [castForm_apply]
  rw [hd_eq]
  have hrec (k : Fin r) :
      chernCoeff r k •
        castForm (by omega : 2 * r - 1 + 1 = 2 * r) (mextDeriv (chernPhiFrame hr s e k)) x =
      chernCoeff r k • chernPsiAt e s ⟨k.val, by have := k.isLt; omega⟩ x -
        (chernCoeff r k *
          (((2 * r - 2 * k.val - 1 : ℕ) : ℝ) / ((2 * (k.val + 1) : ℕ) : ℝ))) •
          chernPsiAt e s ⟨k.val + 1, by have := k.isLt; omega⟩ x := by
    rw [mextDeriv_chernPhiFrame_at_center hr hU hx b hN hs hunit hb0 k, smul_sub, smul_smul]
  simp_rw [hrec]
  let F : Fin (r + 1) → TangentSpace (𝓡 (2 * r)) x [⋀^Fin (2 * r)]→L[ℝ] ℝ := fun j ↦
    if hj : j.val < r then chernCoeff r ⟨j.val, hj⟩ • chernPsiAt e s j x
    else (1 / ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ))) • chernPsiAt e s j x
  have hstep (k : Fin r) :
      chernCoeff r k • chernPsiAt e s ⟨k.val, by have := k.isLt; omega⟩ x -
        (chernCoeff r k *
          (((2 * r - 2 * k.val - 1 : ℕ) : ℝ) / ((2 * (k.val + 1) : ℕ) : ℝ))) •
          chernPsiAt e s ⟨k.val + 1, by have := k.isLt; omega⟩ x =
      F k.castSucc - F k.succ := by
    have hklt : k.val < r := k.isLt
    simp only [F, Fin.val_castSucc, Fin.val_succ, hklt, ↓reduceDIte]
    congr 1
    by_cases hk1 : k.val + 1 < r
    · simp only [hk1, ↓reduceDIte, chernCoeff_mul_ratio k hk1]
      rfl
    · simp only [hk1, ↓reduceDIte]
      have hkr : k.val = r - 1 := by omega
      have hkeq : k = ⟨r - 1, by omega⟩ := Fin.ext hkr
      rw [hkeq, chernCoeff_last_mul_ratio hr]
      rfl
  simp_rw [hstep]
  have htelesc : (∑ k : Fin r, (F k.castSucc - F k.succ)) =
      F ⟨0, by omega⟩ - F ⟨r, Nat.lt_succ_self r⟩ := by
    have hgen : ∀ (n : ℕ)
        (G : Fin (n + 1) → TangentSpace (𝓡 (2 * r)) x [⋀^Fin (2 * r)]→L[ℝ] ℝ),
        (∑ k : Fin n, (G k.castSucc - G k.succ)) = G 0 - G (Fin.last n) := by
      intro n
      induction n with
      | zero => intro G; simp
      | succ n ih =>
        intro G
        rw [Fin.sum_univ_castSucc]
        have hcs (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        simp_rw [hcs]
        rw [ih (fun j ↦ G j.castSucc)]
        have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
        have hlast2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [h0, hlast2]
        abel
    exact hgen r F
  rw [htelesc]
  have hF0 : F ⟨0, by omega⟩ = 0 := by
    have hr0 : 0 < r := by omega
    simp only [F, hr0, ↓reduceDIte, chernPsiAt_zero hr e s x hth0, smul_zero]
  rw [hF0, zero_sub]
  have hval : (-F ⟨r, Nat.lt_succ_self r⟩) b =
      -(chernGaussBonnetDensity (𝓡 (2 * r)) M r finrank_euclideanSpace_fin x) := by
    simp only [F, lt_irrefl, ↓reduceDIte, neg_apply,
      smul_apply, smul_eq_mul]
    rw [chernPsiAt_last_apply e s x b (fun i ↦ hN.normalOrthonormalFrame_self b i)]
    have hne : (2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ Real.pi_ne_zero))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    field_simp
  ext v
  let ωtop := -F ⟨r, Nat.lt_succ_self r⟩
  let evalV (f : (TangentSpace (𝓡 (2 * r)) x) [⋀^Fin (2 * r)]→ₗ[ℝ] ℝ) : ℝ := f v
  have h1 := congrArg evalV (ωtop.toAlternatingMap.eq_smul_basis_det b.toBasis)
  have h2 := congrArg evalV
    ((riemannianVolumeForm o x).toAlternatingMap.eq_smul_basis_det b.toBasis)
  have hvolb : riemannianVolumeForm o x b = 1 :=
    riemannianVolumeForm_apply_orthonormal o x b hb
  change ωtop v = ωtop b * b.toBasis.det v at h1
  change riemannianVolumeForm o x v = riemannianVolumeForm o x b * b.toBasis.det v at h2
  rw [hvolb, one_mul] at h2
  change ωtop v = _
  rw [h1, hval, ← h2]
  simp

end TransgressionProof

end TauCeti
