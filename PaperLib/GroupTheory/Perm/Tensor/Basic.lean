/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tensor Products and Shifted Embeddings of Tuple Permutations

This module develops the tensor product `u ⊗ v` of permutations `u : Equiv.Perm (Fin t → α)` and
`v : Equiv.Perm (Fin r → α)` acting on concatenated `Fin`-indexed tuples `Fin (t + r) → α`,
following Brenti–Conti (`Adv. Math.` 381, 2021, 107590), together with shifted factor embeddings
`1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k - l)}` inside `Equiv.Perm (Fin (t + k) → α)` and commutativity
of shifted factors acting on disjoint coordinate blocks.

## Main declarations

* `Equiv.Perm.tensor`, `Equiv.Perm.tensor_def`, `Equiv.Perm.tensor_append`,
  `Equiv.Perm.tensor_apply_castAdd`, `Equiv.Perm.tensor_apply_natAdd`: tensor product
  `u.tensor v : Equiv.Perm (Fin (t + r) → α)` of tuple permutations (defined via Mathlib's
  `Fin.appendEquiv`) and its coordinate evaluation formulas.
* `Equiv.Perm.tensorHom`, `Equiv.Perm.tensor_one_one`, `Equiv.Perm.tensor_mul`,
  `Equiv.Perm.tensor_inv`, `Equiv.Perm.tensor_pow`: group homomorphism structure and algebraic
  identities of `Equiv.Perm.tensor`.
* `Equiv.Perm.tensor_assoc`: associativity of `Equiv.Perm.tensor` along
  `Equiv.piCongrLeft' (fun _ ↦ α) (finCongr (Nat.add_assoc t r s))`.
* `Equiv.Perm.tensorAt`, `Equiv.Perm.tensorAt_apply_of_lt`, `Equiv.Perm.tensorAt_apply_of_ge`,
  `Equiv.Perm.tensorAt_apply_block`: shifted factor embedding
  `1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k - l)}` acting on coordinates `[l, l + t)` of
  `Fin (t + k) → α`.
* `Equiv.Perm.tensorAt_one`, `Equiv.Perm.tensorAt_mul`, `Equiv.Perm.tensorAt_inv`,
  `Equiv.Perm.tensorAt_zero_eq_tensor_one`, `Equiv.Perm.tensorAt_one_one_eq_one_tensor`,
  `Equiv.Perm.tensorAt_tensor_one`, `Equiv.Perm.tensorAt_tensor_one_many`,
  `Equiv.Perm.one_tensor_tensorAt`: functoriality, boundary, and shift laws for
  `Equiv.Perm.tensorAt`.
* `Equiv.Perm.commute_tensorAt_of_disjoint`: shifted factors acting on disjoint coordinate
  intervals commute.

## References

* Junyao Pan, *A note on the Cuntz algebra automorphisms*, arXiv:2412.20318 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace Equiv

namespace Perm

/-! ### Tensor product of tuple permutations -/

section Tensor

variable {t r s : ℕ} {α : Type*}

/-- The tensor product `u ⊗ v : Equiv.Perm (Fin (t + r) → α)` of tuple permutations
`u : Equiv.Perm (Fin t → α)` and `v : Equiv.Perm (Fin r → α)`, acting independently on the first
`t` coordinates via `u` and on the last `r` coordinates via `v`:
`(u.tensor v) (Fin.append x y) = Fin.append (u x) (v y)`. -/
def tensor (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) : Perm (Fin (t + r) → α) :=
  (Fin.appendEquiv t r).permCongr (Equiv.prodCongr u v)

/-- Definitional unfolding of `Equiv.Perm.tensor`. -/
theorem tensor_def (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) :
    u.tensor v = (Fin.appendEquiv t r).permCongr (Equiv.prodCongr u v) := by
  rfl

/-- Evaluating `u.tensor v` on a concatenated tuple `Fin.append x y` applies `u` to `x` and `v`
to `y`. -/
@[simp, grind =]
theorem tensor_append (u : Perm (Fin t → α)) (v : Perm (Fin r → α))
    (x : Fin t → α) (y : Fin r → α) :
    u.tensor v (Fin.append x y) = Fin.append (u x) (v y) := by
  change Fin.appendEquiv t r
      (Equiv.prodCongr u v ((Fin.appendEquiv t r).symm (Fin.appendEquiv t r (x, y)))) =
    Fin.append (u x) (v y)
  rw [Equiv.symm_apply_apply]
  rfl

/-- Explicit pointwise formula for `u.tensor v` on any `(t + r)`-tuple `w`. -/
theorem tensor_apply (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) (w : Fin (t + r) → α) :
    u.tensor v w =
      Fin.append (u fun i ↦ w (Fin.castAdd r i)) (v fun j ↦ w (Fin.natAdd t j)) := by
  rfl

/-- On a left coordinate `Fin.castAdd r i`, `u.tensor v` agrees with `u` applied to the `t`-prefix
of `w`. -/
@[simp, grind =]
theorem tensor_apply_castAdd (u : Perm (Fin t → α)) (v : Perm (Fin r → α))
    (w : Fin (t + r) → α) (i : Fin t) :
    u.tensor v w (Fin.castAdd r i) = u (fun a ↦ w (Fin.castAdd r a)) i :=
  Fin.append_left _ _ i

/-- On a right coordinate `Fin.natAdd t j`, `u.tensor v` agrees with `v` applied to the `r`-suffix
of `w`. -/
@[simp, grind =]
theorem tensor_apply_natAdd (u : Perm (Fin t → α)) (v : Perm (Fin r → α))
    (w : Fin (t + r) → α) (j : Fin r) :
    u.tensor v w (Fin.natAdd t j) = v (fun b ↦ w (Fin.natAdd t b)) j :=
  Fin.append_right _ _ j

@[simp, grind =]
theorem tensor_one_one :
    (1 : Perm (Fin t → α)).tensor (1 : Perm (Fin r → α)) = (1 : Perm (Fin (t + r) → α)) := by
  ext w i
  change Fin.append (fun a ↦ w (Fin.castAdd r a)) (fun b ↦ w (Fin.natAdd t b)) i = w i
  rw [Fin.append_castAdd_natAdd]

/-- Componentwise multiplication law `(u₁ * u₂) ⊗ (v₁ * v₂) = (u₁ ⊗ v₁) * (u₂ ⊗ v₂)`. -/
@[simp, grind =]
theorem tensor_mul (u₁ u₂ : Perm (Fin t → α)) (v₁ v₂ : Perm (Fin r → α)) :
    (u₁ * u₂).tensor (v₁ * v₂) = u₁.tensor v₁ * u₂.tensor v₂ := by
  ext w i
  have hw : w = Fin.append (fun a ↦ w (Fin.castAdd r a)) (fun b ↦ w (Fin.natAdd t b)) :=
    Fin.append_castAdd_natAdd.symm
  rw [hw, Perm.mul_apply, tensor_append, tensor_append, tensor_append]
  rfl

/-- Inversion law `(u ⊗ v)⁻¹ = u⁻¹ ⊗ v⁻¹`. -/
@[simp, grind =]
theorem tensor_inv (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) :
    (u.tensor v)⁻¹ = u⁻¹.tensor v⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← tensor_mul, mul_inv_cancel, mul_inv_cancel, tensor_one_one]

/-- Symmetry equivalence of `u.tensor v` agrees with `u⁻¹.tensor v⁻¹`. -/
@[simp]
theorem tensor_symm (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) :
    (u.tensor v).symm = tensor u.symm v.symm :=
  tensor_inv u v

/-- Power law `(u ⊗ v) ^ n = u ^ n ⊗ v ^ n`. -/
@[simp]
theorem tensor_pow (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) (n : ℕ) :
    (u.tensor v) ^ n = (u ^ n).tensor (v ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, tensor_mul]

/-- Integer power law `(u ⊗ v) ^ z = u ^ z ⊗ v ^ z`. -/
@[simp]
theorem tensor_zpow (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) (z : ℤ) :
    (u.tensor v) ^ z = (u ^ z).tensor (v ^ z) := by
  cases z with
  | ofNat n => simp [tensor_pow]
  | negSucc n => simp [tensor_pow, tensor_inv]

/-- Left and right tensor factors `u ⊗ 1` and `1 ⊗ v` commute in `Perm (Fin (t + r) → α)`. -/
theorem commute_tensor_one_one_tensor (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) :
    Commute (u.tensor (1 : Perm (Fin r → α))) ((1 : Perm (Fin t → α)).tensor v) := by
  change u.tensor 1 * (1 : Perm (Fin t → α)).tensor v =
    (1 : Perm (Fin t → α)).tensor v * u.tensor 1
  rw [← tensor_mul, ← tensor_mul, mul_one, one_mul, one_mul, mul_one]

/-- Bundled group homomorphism `(u, v) ↦ u.tensor v` from
`Perm (Fin t → α) × Perm (Fin r → α)` to `Perm (Fin (t + r) → α)`. -/
def tensorHom (t r : ℕ) (α : Type*) :
    Perm (Fin t → α) × Perm (Fin r → α) →* Perm (Fin (t + r) → α) where
  toFun p := p.1.tensor p.2
  map_one' := tensor_one_one
  map_mul' p q := tensor_mul p.1 q.1 p.2 q.2

@[simp, grind =]
theorem tensorHom_apply (p : Perm (Fin t → α) × Perm (Fin r → α)) :
    tensorHom t r α p = p.1.tensor p.2 := by
  rfl

/-- Associativity reindexing equivalence `(Fin ((t + r) + s) → α) ≃ (Fin (t + (r + s)) → α)`. -/
def finAssocTupleEquiv (t r s : ℕ) (α : Type*) :
    (Fin (t + r + s) → α) ≃ (Fin (t + (r + s)) → α) :=
  Equiv.piCongrLeft' (fun _ ↦ α) (finCongr (Nat.add_assoc t r s))

@[simp, grind =]
theorem finAssocTupleEquiv_apply (w : Fin (t + r + s) → α) (i : Fin (t + (r + s))) :
    finAssocTupleEquiv t r s α w i = w (Fin.cast (Nat.add_assoc t r s).symm i) := by
  rfl

@[simp, grind =]
theorem finAssocTupleEquiv_symm_apply (w : Fin (t + (r + s)) → α) (i : Fin (t + r + s)) :
    (finAssocTupleEquiv t r s α).symm w i = w (Fin.cast (Nat.add_assoc t r s) i) := by
  rfl

/-- Associativity of the permutation tensor product: transporting `(u.tensor v).tensor w` along
`finAssocTupleEquiv t r s α` yields `u.tensor (v.tensor w)`. -/
theorem tensor_assoc (u : Perm (Fin t → α)) (v : Perm (Fin r → α)) (w : Perm (Fin s → α)) :
    (finAssocTupleEquiv t r s α).permCongr ((u.tensor v).tensor w) =
      u.tensor (v.tensor w) := by
  ext f i
  rw [Equiv.permCongr_apply, finAssocTupleEquiv_apply]
  obtain ⟨k, hk⟩ := i
  by_cases hkt : k < t
  · have hcast_lhs : Fin.cast (Nat.add_assoc t r s).symm ⟨k, hk⟩ =
        Fin.castAdd s (Fin.castAdd r ⟨k, hkt⟩) := rfl
    have hi_rhs : (⟨k, hk⟩ : Fin (t + (r + s))) = Fin.castAdd (r + s) ⟨k, hkt⟩ := rfl
    rw [hcast_lhs, tensor_apply_castAdd, tensor_apply_castAdd, hi_rhs, tensor_apply_castAdd]
    rfl
  · push Not at hkt
    by_cases hktr : k < t + r
    · let j : Fin r := ⟨k - t, by omega⟩
      have hcast_lhs : Fin.cast (Nat.add_assoc t r s).symm ⟨k, hk⟩ =
          Fin.castAdd s (Fin.natAdd t j) := by
        ext; dsimp [j]; omega
      have hi_rhs : (⟨k, hk⟩ : Fin (t + (r + s))) =
          Fin.natAdd t (Fin.castAdd s j) := by
        ext; dsimp [j]; omega
      rw [hcast_lhs, tensor_apply_castAdd, tensor_apply_natAdd,
        hi_rhs, tensor_apply_natAdd, tensor_apply_castAdd]
      rfl
    · push Not at hktr
      let j : Fin s := ⟨k - (t + r), by omega⟩
      have hcast_lhs : Fin.cast (Nat.add_assoc t r s).symm ⟨k, hk⟩ =
          Fin.natAdd (t + r) j := by
        ext; dsimp [j]; omega
      have hi_rhs : (⟨k, hk⟩ : Fin (t + (r + s))) =
          Fin.natAdd t (Fin.natAdd r j) := by
        ext; dsimp [j]; omega
      rw [hcast_lhs, tensor_apply_natAdd, hi_rhs, tensor_apply_natAdd, tensor_apply_natAdd]
      have harg :
          (fun b : Fin s ↦ (finAssocTupleEquiv t r s α).symm f (Fin.natAdd (t + r) b)) =
          (fun b : Fin s ↦ f (Fin.natAdd t (Fin.natAdd r b))) := by
        funext b
        change f (Fin.cast (Nat.add_assoc t r s) (Fin.natAdd (t + r) b)) =
          f (Fin.natAdd t (Fin.natAdd r b))
        congr 1
        ext
        dsimp
        omega
      rw [harg]

/-- Tensoring on the right with `1 : Perm (Fin 0 → α)` acts trivially on `Perm (Fin t → α)`. -/
@[simp]
theorem tensor_fin_zero_right (u : Perm (Fin t → α)) :
    u.tensor (1 : Perm (Fin 0 → α)) = u := by
  ext w i
  have hi : i = Fin.castAdd 0 i := rfl
  rw [hi, tensor_apply_castAdd]
  rfl

/-- Concrete evaluation of `tensor` on an explicit transposition of `Fin 1 → Fin 2`, yielding a
non-identity permutation of `Fin 2 → Fin 2`. -/
theorem tensor_swap_fin_one_ne_one :
    (Equiv.swap (![(0 : Fin 2)] : Fin 1 → Fin 2) ![(1 : Fin 2)]).tensor
      (1 : Perm (Fin 1 → Fin 2)) ≠ 1 := by
  intro h
  have hval := congrArg (fun σ : Perm (Fin 2 → Fin 2) ↦ σ ![(0 : Fin 2), 0] ⟨0, by decide⟩) h
  have hlhs :
      (Equiv.swap (![(0 : Fin 2)] : Fin 1 → Fin 2) ![(1 : Fin 2)]).tensor
        (1 : Perm (Fin 1 → Fin 2)) ![(0 : Fin 2), 0] (Fin.castAdd 1 ⟨0, by decide⟩) = 1 := by
    rw [tensor_apply_castAdd]
    have hfun : (fun a : Fin 1 ↦ (![(0 : Fin 2), 0] : Fin 2 → Fin 2) (Fin.castAdd 1 a)) =
        ![(0 : Fin 2)] := by
      funext a
      rcases a with ⟨a, ha⟩
      have ha0 : a = 0 := by omega
      subst ha0
      rfl
    rw [hfun, Equiv.swap_apply_left]
    rfl
  change (Equiv.swap (![(0 : Fin 2)] : Fin 1 → Fin 2) ![(1 : Fin 2)]).tensor
      (1 : Perm (Fin 1 → Fin 2)) ![(0 : Fin 2), 0] (Fin.castAdd 1 ⟨0, by decide⟩) = 0 at hval
  rw [hlhs] at hval
  exact absurd hval (by decide)

end Tensor

/-! ### Shifted factor embeddings `1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k - l)}` -/

section TensorAt

variable {t : ℕ} {α : Type*}

private lemma windowMap_block_eval {k l : ℕ} (hl : l ≤ k) (u : (Fin t → α) → (Fin t → α))
    (w : Fin (t + k) → α) (j : Fin t) :
    (let i : Fin (t + k) := ⟨l + j.val, by omega⟩
    if _ : l ≤ i.val then
      if h2 : i.val < l + t then
        u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) ⟨i.val - l, by omega⟩
      else w i
    else w i) = u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) j := by
  have h1 : l ≤ l + j.val := Nat.le_add_right l j.val
  have h2 : l + j.val < l + t := Nat.add_lt_add_left j.isLt l
  dsimp only
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  ext
  dsimp
  omega

/-- The shifted tensor factor
`tensorAt k l hl u = 1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k - l)} : Perm (Fin (t + k) → α)` for
`l ≤ k`, acting as `u` on the coordinate block `[l, l + t)` and fixing all coordinates `< l` and
`≥ l + t`. -/
def tensorAt (k l : ℕ) (hl : l ≤ k) (u : Perm (Fin t → α)) : Perm (Fin (t + k) → α) where
  toFun w i :=
    if _ : l ≤ i.val then
      if h2 : i.val < l + t then
        u (fun j : Fin t ↦ w ⟨l + j.val, by omega⟩) ⟨i.val - l, by omega⟩
      else w i
    else w i
  invFun w i :=
    if _ : l ≤ i.val then
      if h2 : i.val < l + t then
        u.symm (fun j : Fin t ↦ w ⟨l + j.val, by omega⟩) ⟨i.val - l, by omega⟩
      else w i
    else w i
  left_inv w := by
    funext i
    by_cases h1 : l ≤ i.val
    · by_cases h2 : i.val < l + t
      · simp only [h1, h2, ↓reduceDIte]
        have hblk :
            (fun j : Fin t ↦
              let idx : Fin (t + k) := ⟨l + j.val, by omega⟩
              if _ : l ≤ idx.val then
                if h2' : idx.val < l + t then
                  u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) ⟨idx.val - l, by omega⟩
                else w idx
              else w idx) =
            u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) :=
          funext fun j ↦ windowMap_block_eval hl u w j
        rw [hblk, u.symm_apply_apply]
        congr 1; ext; dsimp; omega
      · simp [h1, h2]
    · simp [h1]
  right_inv w := by
    funext i
    by_cases h1 : l ≤ i.val
    · by_cases h2 : i.val < l + t
      · simp only [h1, h2, ↓reduceDIte]
        have hblk :
            (fun j : Fin t ↦
              let idx : Fin (t + k) := ⟨l + j.val, by omega⟩
              if _ : l ≤ idx.val then
                if h2' : idx.val < l + t then
                  u.symm (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) ⟨idx.val - l, by omega⟩
                else w idx
              else w idx) =
            u.symm (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) :=
          funext fun j ↦ windowMap_block_eval hl u.symm w j
        rw [hblk, u.apply_symm_apply]
        congr 1; ext; dsimp; omega
      · simp [h1, h2]
    · simp [h1]

/-- Explicit pointwise formula for `Equiv.Perm.tensorAt`. -/
theorem tensorAt_def (k l : ℕ) (hl : l ≤ k) (u : Perm (Fin t → α))
    (w : Fin (t + k) → α) (i : Fin (t + k)) :
    tensorAt k l hl u w i =
      if _ : l ≤ i.val then
        if h2 : i.val < l + t then
          u (fun j : Fin t ↦ w ⟨l + j.val, by omega⟩) ⟨i.val - l, by omega⟩
        else w i
      else w i := by
  rfl

/-- Coordinates strictly to the left of `l` are unchanged by `tensorAt k l hl u`. -/
theorem tensorAt_apply_of_lt {k l : ℕ} (hl : l ≤ k) (u : Perm (Fin t → α))
    (w : Fin (t + k) → α) {i : Fin (t + k)} (hi : i.val < l) :
    tensorAt k l hl u w i = w i := by
  have h1 : ¬ l ≤ i.val := by omega
  simp [tensorAt_def, h1]

/-- Coordinates at or to the right of `l + t` are unchanged by `tensorAt k l hl u`. -/
theorem tensorAt_apply_of_ge {k l : ℕ} (hl : l ≤ k) (u : Perm (Fin t → α))
    (w : Fin (t + k) → α) {i : Fin (t + k)} (hi : l + t ≤ i.val) :
    tensorAt k l hl u w i = w i := by
  by_cases h1 : l ≤ i.val
  · have h2 : ¬ i.val < l + t := by omega
    simp [tensorAt_def, h1, h2]
  · simp [tensorAt_def, h1]

/-- On the coordinate block `⟨l + j.1, _⟩` (`j : Fin t`), `tensorAt k l hl u` applies `u` to the
extracted `t`-block `fun m ↦ w ⟨l + m.1, _⟩`. -/
@[simp, grind =]
theorem tensorAt_apply_block {k l : ℕ} (hl : l ≤ k) (u : Perm (Fin t → α))
    (w : Fin (t + k) → α) (j : Fin t) :
    tensorAt k l hl u w ⟨l + j.val, by omega⟩ =
      u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) j :=
  windowMap_block_eval hl u w j

@[simp, grind =]
theorem tensorAt_one (k l : ℕ) (hl : l ≤ k) :
    tensorAt k l hl (1 : Perm (Fin t → α)) = 1 := by
  ext w i
  by_cases hlt : i.val < l
  · exact tensorAt_apply_of_lt hl 1 w hlt
  · by_cases hge : l + t ≤ i.val
    · exact tensorAt_apply_of_ge hl 1 w hge
    · let j : Fin t := ⟨i.val - l, by omega⟩
      have hi : i = ⟨l + j.val, by omega⟩ := by ext; dsimp [j]; omega
      rw [hi, tensorAt_apply_block]
      rfl

@[simp, grind =]
theorem tensorAt_mul (k l : ℕ) (hl : l ≤ k) (u v : Perm (Fin t → α)) :
    tensorAt k l hl (u * v) = tensorAt k l hl u * tensorAt k l hl v := by
  ext w i
  simp only [Perm.mul_apply]
  by_cases hlt : i.val < l
  · rw [tensorAt_apply_of_lt hl (u * v) w hlt,
      tensorAt_apply_of_lt hl u _ hlt,
      tensorAt_apply_of_lt hl v w hlt]
  · by_cases hge : l + t ≤ i.val
    · rw [tensorAt_apply_of_ge hl (u * v) w hge,
        tensorAt_apply_of_ge hl u _ hge,
        tensorAt_apply_of_ge hl v w hge]
    · have hjlt : i.val - l < t := by omega
      let j : Fin t := ⟨i.val - l, hjlt⟩
      have hlj : l + j.val < t + k := by dsimp [j]; omega
      have hi : i = ⟨l + j.val, hlj⟩ := by ext; dsimp [j]; omega
      have hblk :
          (fun m : Fin t ↦ tensorAt k l hl v w ⟨l + m.val, by omega⟩) =
          v (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) :=
        funext fun m ↦ tensorAt_apply_block hl v w m
      rw [hi, tensorAt_apply_block, tensorAt_apply_block, hblk]
      rfl

@[simp, grind =]
theorem tensorAt_inv (k l : ℕ) (hl : l ≤ k) (u : Perm (Fin t → α)) :
    (tensorAt k l hl u)⁻¹ = tensorAt k l hl u⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← tensorAt_mul, mul_inv_cancel, tensorAt_one]

/-- At `l = 0`, `tensorAt k 0 _ u` is literally `u ⊗ 1_{Fin k → α}`. -/
@[simp]
theorem tensorAt_zero_eq_tensor_one (k : ℕ) (u : Perm (Fin t → α)) :
    tensorAt k 0 (Nat.zero_le k) u = u.tensor (1 : Perm (Fin k → α)) := by
  ext w ⟨i, hi_tk⟩
  by_cases hi : i < t
  · let j : Fin t := ⟨i, hi⟩
    have hlhs : tensorAt k 0 (Nat.zero_le k) u w ⟨0 + j.val, by omega⟩ =
        u (fun m : Fin t ↦ w ⟨0 + m.val, by omega⟩) j :=
      tensorAt_apply_block (Nat.zero_le k) u w j
    have hrhs : u.tensor (1 : Perm (Fin k → α)) w (Fin.castAdd k j) =
        u (fun m : Fin t ↦ w (Fin.castAdd k m)) j :=
      tensor_apply_castAdd u 1 w j
    have hidx1 : (⟨i, hi_tk⟩ : Fin (t + k)) = ⟨0 + j.val, by omega⟩ := by ext; dsimp [j]; omega
    have hidx2 : (⟨i, hi_tk⟩ : Fin (t + k)) = Fin.castAdd k j := rfl
    have harg : (fun m : Fin t ↦ w ⟨0 + m.val, by omega⟩) =
        (fun m : Fin t ↦ w (Fin.castAdd k m)) := by
      funext m; congr 1; ext; dsimp; omega
    calc
      tensorAt k 0 (Nat.zero_le k) u w ⟨i, hi_tk⟩
          = tensorAt k 0 (Nat.zero_le k) u w ⟨0 + j.val, by omega⟩ := by rw [← hidx1]
      _ = u (fun m : Fin t ↦ w ⟨0 + m.val, by omega⟩) j := hlhs
      _ = u (fun m : Fin t ↦ w (Fin.castAdd k m)) j := by rw [harg]
      _ = u.tensor (1 : Perm (Fin k → α)) w (Fin.castAdd k j) := hrhs.symm
      _ = u.tensor (1 : Perm (Fin k → α)) w ⟨i, hi_tk⟩ := by rw [← hidx2]
  · have hge : 0 + t ≤ (⟨i, hi_tk⟩ : Fin (t + k)).val := by dsimp; omega
    let j : Fin k := ⟨i - t, by omega⟩
    have hij_nat : (⟨i, hi_tk⟩ : Fin (t + k)) = Fin.natAdd t j := by ext; dsimp [j]; omega
    rw [tensorAt_apply_of_ge (Nat.zero_le k) u w hge, hij_nat, tensor_apply_natAdd]
    rfl

/-- At `k = 1, l = 1` for `t = 2`, `tensorAt 1 1 le_rfl v` coincides with
`(1 : Perm (Fin 1 → α)).tensor v` in `Perm (Fin 3 → α)` (`2 + 1 = 1 + 2 = 3`). -/
theorem tensorAt_one_one_eq_one_tensor (v : Perm (Fin 2 → α)) :
    tensorAt 1 1 le_rfl v = (1 : Perm (Fin 1 → α)).tensor v := by
  ext w ⟨i, hi⟩
  match i with
  | 0 =>
    have hlt : (⟨0, hi⟩ : Fin 3).val < 1 := Nat.zero_lt_one
    have hcast : (⟨0, hi⟩ : Fin 3) = Fin.castAdd 2 (0 : Fin 1) := rfl
    calc
      tensorAt 1 1 le_rfl v w ⟨0, hi⟩ = w ⟨0, hi⟩ := tensorAt_apply_of_lt le_rfl v w hlt
      _ = (1 : Perm (Fin 1 → α)).tensor v w (Fin.castAdd 2 (0 : Fin 1)) := by
          rw [tensor_apply_castAdd]; rfl
      _ = (1 : Perm (Fin 1 → α)).tensor v w ⟨0, hi⟩ := rfl
  | 1 =>
    calc
      tensorAt 1 1 le_rfl v w ⟨1, hi⟩
          = tensorAt 1 1 le_rfl v w ⟨1 + (0 : Fin 2).val, by omega⟩ := rfl
      _ = v (fun m : Fin 2 ↦ w ⟨1 + m.val, by omega⟩) 0 := tensorAt_apply_block le_rfl v w 0
      _ = (1 : Perm (Fin 1 → α)).tensor v w (Fin.natAdd 1 (0 : Fin 2)) := by
          rw [tensor_apply_natAdd]; rfl
      _ = (1 : Perm (Fin 1 → α)).tensor v w ⟨1, hi⟩ := rfl
  | 2 =>
    calc
      tensorAt 1 1 le_rfl v w ⟨2, hi⟩
          = tensorAt 1 1 le_rfl v w ⟨1 + (1 : Fin 2).val, by omega⟩ := rfl
      _ = v (fun m : Fin 2 ↦ w ⟨1 + m.val, by omega⟩) 1 := tensorAt_apply_block le_rfl v w 1
      _ = (1 : Perm (Fin 1 → α)).tensor v w (Fin.natAdd 1 (1 : Fin 2)) := by
          rw [tensor_apply_natAdd]; rfl
      _ = (1 : Perm (Fin 1 → α)).tensor v w ⟨2, hi⟩ := rfl
  | n + 3 => omega

/-- Appending one trivial tensor factor on the right shifts `tensorAt k l hl u` to
`tensorAt (k + 1) l _ u` (`(1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k - l)}) ⊗ 1 =
1^{\otimes l} ⊗ u ⊗ 1^{\otimes (k + 1 - l)}`). -/
theorem tensorAt_tensor_one {k l : ℕ} (hl : l ≤ k) (u : Perm (Fin t → α)) :
    (tensorAt k l hl u).tensor (1 : Perm (Fin 1 → α)) =
      tensorAt (k + 1) l (Nat.le_succ_of_le hl) u := by
  ext w ⟨i, hi_tk1⟩
  by_cases hlast : i < t + k
  · let i₀ : Fin (t + k) := ⟨i, hlast⟩
    have hi_cast : (⟨i, hi_tk1⟩ : Fin (t + k + 1)) = Fin.castAdd 1 i₀ := rfl
    rw [hi_cast, tensor_apply_castAdd]
    by_cases hlt : i < l
    · have hlt0 : i₀.val < l := hlt
      have hlt1 : (Fin.castAdd 1 i₀).val < l := hlt
      rw [tensorAt_apply_of_lt hl u _ hlt0,
        tensorAt_apply_of_lt (Nat.le_succ_of_le hl) u w hlt1]
    · by_cases hge : l + t ≤ i
      · have hge0 : l + t ≤ i₀.val := hge
        have hge1 : l + t ≤ (Fin.castAdd 1 i₀).val := hge
        rw [tensorAt_apply_of_ge hl u _ hge0,
          tensorAt_apply_of_ge (Nat.le_succ_of_le hl) u w hge1]
      · have hjlt : i - l < t := by omega
        let j : Fin t := ⟨i - l, hjlt⟩
        have hlj : l + j.val < t + k := by dsimp [j]; omega
        have hlj1 : l + j.val < t + (k + 1) := by dsimp [j]; omega
        have hi₀ : i₀ = ⟨l + j.val, hlj⟩ := by ext; dsimp [i₀, j]; omega
        have hic : (Fin.castAdd 1 i₀ : Fin (t + (k + 1))) = ⟨l + j.val, hlj1⟩ := by
          ext; dsimp [i₀, j]; omega
        calc
          tensorAt k l hl u (fun a ↦ w (Fin.castAdd 1 a)) i₀
              = tensorAt k l hl u (fun a ↦ w (Fin.castAdd 1 a)) ⟨l + j.val, hlj⟩ := by
                rw [← hi₀]
          _ = u (fun m : Fin t ↦ w (Fin.castAdd 1 ⟨l + m.val, by omega⟩)) j :=
                tensorAt_apply_block hl u _ j
          _ = u (fun m : Fin t ↦ w ⟨l + m.val, by omega⟩) j := rfl
          _ = tensorAt (k + 1) l (Nat.le_succ_of_le hl) u w ⟨l + j.val, hlj1⟩ :=
                (tensorAt_apply_block (Nat.le_succ_of_le hl) u w j).symm
          _ = tensorAt (k + 1) l (Nat.le_succ_of_le hl) u w (Fin.castAdd 1 i₀) := by
                rw [← hic]
  · let j : Fin 1 := ⟨i - (t + k), by omega⟩
    have hi_nat : (⟨i, hi_tk1⟩ : Fin (t + k + 1)) = Fin.natAdd (t + k) j := by
      ext; dsimp [j]; omega
    have hge : l + t ≤ (⟨i, hi_tk1⟩ : Fin (t + (k + 1))).val := by dsimp; omega
    rw [tensorAt_apply_of_ge (Nat.le_succ_of_le hl) u w hge, hi_nat, tensor_apply_natAdd]
    rfl

/-- Appending `m` trivial tensor factors on the right extends `tensorAt k l hl u` to
`tensorAt (k + m) l _ u` along `Fin.cast (Nat.add_assoc t k m)`. -/
theorem tensorAt_tensor_one_many {k l : ℕ} (m : ℕ) (hl : l ≤ k) (u : Perm (Fin t → α)) :
    (Equiv.piCongrLeft' (fun _ ↦ α) (finCongr (Nat.add_assoc t k m))).permCongr
      ((tensorAt k l hl u).tensor (1 : Perm (Fin m → α))) =
      tensorAt (k + m) l (Nat.le_add_right_of_le hl) u := by
  ext w ⟨i, hi_tkm⟩
  rw [Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
  change ((tensorAt k l hl u).tensor (1 : Perm (Fin m → α)))
      (fun a ↦ w (Fin.cast (Nat.add_assoc t k m) a))
      (Fin.cast (Nat.add_assoc t k m).symm ⟨i, hi_tkm⟩) =
    tensorAt (k + m) l (Nat.le_add_right_of_le hl) u w ⟨i, hi_tkm⟩
  by_cases htk : i < t + k
  · let i₀ : Fin (t + k) := ⟨i, htk⟩
    have hcast : Fin.cast (Nat.add_assoc t k m).symm ⟨i, hi_tkm⟩ = Fin.castAdd m i₀ := rfl
    rw [hcast, tensor_apply_castAdd]
    by_cases hlt : i < l
    · rw [tensorAt_apply_of_lt hl u _ hlt,
        tensorAt_apply_of_lt (Nat.le_add_right_of_le hl) u w hlt]
      rfl
    · by_cases hge : l + t ≤ i
      · rw [tensorAt_apply_of_ge hl u _ hge,
          tensorAt_apply_of_ge (Nat.le_add_right_of_le hl) u w hge]
        rfl
      · have hjlt : i - l < t := by omega
        let j : Fin t := ⟨i - l, hjlt⟩
        have hlj : l + j.val < t + k := by dsimp [j]; omega
        have hljm : l + j.val < t + (k + m) := by dsimp [j]; omega
        have hi₀ : i₀ = ⟨l + j.val, hlj⟩ := by ext; dsimp [i₀, j]; omega
        have hi_blk : (⟨i, hi_tkm⟩ : Fin (t + (k + m))) = ⟨l + j.val, hljm⟩ := by
          ext; dsimp [j]; omega
        calc
          tensorAt k l hl u (fun a ↦ w (Fin.cast (Nat.add_assoc t k m) (Fin.castAdd m a))) i₀
              = tensorAt k l hl u (fun a ↦ w (Fin.cast (Nat.add_assoc t k m) (Fin.castAdd m a)))
                  ⟨l + j.val, hlj⟩ := by rw [← hi₀]
          _ = u (fun b : Fin t ↦ w (Fin.cast (Nat.add_assoc t k m)
                (Fin.castAdd m ⟨l + b.val, by omega⟩))) j := tensorAt_apply_block hl u _ j
          _ = u (fun b : Fin t ↦ w ⟨l + b.val, by omega⟩) j := rfl
          _ = tensorAt (k + m) l (Nat.le_add_right_of_le hl) u w ⟨l + j.val, hljm⟩ :=
                (tensorAt_apply_block (Nat.le_add_right_of_le hl) u w j).symm
          _ = tensorAt (k + m) l (Nat.le_add_right_of_le hl) u w ⟨i, hi_tkm⟩ := by
                rw [← hi_blk]
  · let j : Fin m := ⟨i - (t + k), by omega⟩
    have hcast : Fin.cast (Nat.add_assoc t k m).symm ⟨i, hi_tkm⟩ = Fin.natAdd (t + k) j := by
      ext; dsimp [j]; omega
    have hge : l + t ≤ (⟨i, hi_tkm⟩ : Fin (t + (k + m))).val := by dsimp; omega
    rw [hcast, tensor_apply_natAdd,
      tensorAt_apply_of_ge (Nat.le_add_right_of_le hl) u w hge]
    change w (Fin.cast (Nat.add_assoc t k m) (Fin.natAdd (t + k) j)) = w ⟨i, hi_tkm⟩
    congr 1
    ext
    dsimp [j]
    omega

/-- Prepending `m` trivial tensor factors on the left shifts `tensorAt k l hl u` to
`tensorAt (m + k) (m + l) _ u` along the coordinate identification `m + (t + k) = t + (m + k)`. -/
theorem one_tensor_tensorAt {k l : ℕ} (m : ℕ) (hl : l ≤ k) (u : Perm (Fin t → α)) :
    (Equiv.piCongrLeft' (fun _ ↦ α) (finCongr (by omega : m + (t + k) = t + (m + k)))).permCongr
      ((1 : Perm (Fin m → α)).tensor (tensorAt k l hl u)) =
      tensorAt (m + k) (m + l) (Nat.add_le_add_left hl m) u := by
  ext w ⟨i, hi_tmk⟩
  rw [Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
  have hEq : m + (t + k) = t + (m + k) := by omega
  change ((1 : Perm (Fin m → α)).tensor (tensorAt k l hl u))
      (fun a ↦ w (Fin.cast hEq a)) (Fin.cast hEq.symm ⟨i, hi_tmk⟩) =
    tensorAt (m + k) (m + l) (Nat.add_le_add_left hl m) u w ⟨i, hi_tmk⟩
  by_cases hm : i < m
  · let j : Fin m := ⟨i, hm⟩
    have hcast : Fin.cast hEq.symm ⟨i, hi_tmk⟩ = Fin.castAdd (t + k) j := rfl
    have hlt : (⟨i, hi_tmk⟩ : Fin (t + (m + k))).val < m + l := by dsimp; omega
    rw [hcast, tensor_apply_castAdd,
      tensorAt_apply_of_lt (Nat.add_le_add_left hl m) u w hlt]
    rfl
  · have hi_sub_lt : i - m < t + k := by omega
    let i₀ : Fin (t + k) := ⟨i - m, hi_sub_lt⟩
    have hcast : Fin.cast hEq.symm ⟨i, hi_tmk⟩ = Fin.natAdd m i₀ := by ext; dsimp [i₀]; omega
    rw [hcast, tensor_apply_natAdd]
    by_cases hlt : i - m < l
    · have hlt0 : i₀.val < l := hlt
      have hlt' : (⟨i, hi_tmk⟩ : Fin (t + (m + k))).val < m + l := by dsimp; omega
      rw [tensorAt_apply_of_lt hl u _ hlt0,
        tensorAt_apply_of_lt (Nat.add_le_add_left hl m) u w hlt']
      change w (Fin.cast hEq (Fin.natAdd m i₀)) = w ⟨i, hi_tmk⟩
      congr 1; ext; dsimp [i₀]; omega
    · by_cases hge : l + t ≤ i - m
      · have hge0 : l + t ≤ i₀.val := hge
        have hge' : m + l + t ≤ (⟨i, hi_tmk⟩ : Fin (t + (m + k))).val := by dsimp; omega
        rw [tensorAt_apply_of_ge hl u _ hge0,
          tensorAt_apply_of_ge (Nat.add_le_add_left hl m) u w hge']
        change w (Fin.cast hEq (Fin.natAdd m i₀)) = w ⟨i, hi_tmk⟩
        congr 1; ext; dsimp [i₀]; omega
      · have hjlt : i - m - l < t := by omega
        let j : Fin t := ⟨i - m - l, hjlt⟩
        have hlj : l + j.val < t + k := by dsimp [j]; omega
        have hmlj : (m + l) + j.val < t + (m + k) := by dsimp [j]; omega
        have hi₀ : i₀ = ⟨l + j.val, hlj⟩ := by ext; dsimp [i₀, j]; omega
        have hi_blk : (⟨i, hi_tmk⟩ : Fin (t + (m + k))) = ⟨(m + l) + j.val, hmlj⟩ := by
          ext; dsimp [j]; omega
        have harg :
            (fun b : Fin t ↦ w (Fin.cast hEq (Fin.natAdd m ⟨l + b.val, by omega⟩))) =
            (fun b : Fin t ↦ w ⟨(m + l) + b.val, by omega⟩) := by
          funext b; congr 1; ext; dsimp; omega
        calc
          tensorAt k l hl u (fun b ↦ w (Fin.cast hEq (Fin.natAdd m b))) i₀
              = tensorAt k l hl u (fun b ↦ w (Fin.cast hEq (Fin.natAdd m b)))
                  ⟨l + j.val, hlj⟩ := by rw [← hi₀]
          _ = u (fun b : Fin t ↦ w (Fin.cast hEq (Fin.natAdd m ⟨l + b.val, by omega⟩))) j :=
                tensorAt_apply_block hl u _ j
          _ = u (fun b : Fin t ↦ w ⟨(m + l) + b.val, by omega⟩) j := by rw [harg]
          _ = tensorAt (m + k) (m + l) (Nat.add_le_add_left hl m) u w
                ⟨(m + l) + j.val, hmlj⟩ :=
                (tensorAt_apply_block (Nat.add_le_add_left hl m) u w j).symm
          _ = tensorAt (m + k) (m + l) (Nat.add_le_add_left hl m) u w ⟨i, hi_tmk⟩ := by
                rw [← hi_blk]

/-- Shifted tensor factors acting on disjoint coordinate windows (`l₁ + t ≤ l₂`) commute. -/
theorem commute_tensorAt_of_disjoint {k l₁ l₂ : ℕ}
    (hl₁ : l₁ ≤ k) (hl₂ : l₂ ≤ k) (hdisj : l₁ + t ≤ l₂)
    (u v : Perm (Fin t → α)) :
    Commute (tensorAt k l₁ hl₁ u) (tensorAt k l₂ hl₂ v) := by
  change tensorAt k l₁ hl₁ u * tensorAt k l₂ hl₂ v =
    tensorAt k l₂ hl₂ v * tensorAt k l₁ hl₁ u
  ext w i
  simp only [Perm.mul_apply]
  by_cases h1 : i.val < l₁
  · rw [tensorAt_apply_of_lt hl₁ u _ h1,
      tensorAt_apply_of_lt hl₂ v w (by omega),
      tensorAt_apply_of_lt hl₂ v _ (by omega),
      tensorAt_apply_of_lt hl₁ u w h1]
  · by_cases h2 : i.val < l₁ + t
    · have hjlt : i.val - l₁ < t := by omega
      let j : Fin t := ⟨i.val - l₁, hjlt⟩
      have hlj : l₁ + j.val < t + k := by dsimp [j]; omega
      have hi : i = ⟨l₁ + j.val, hlj⟩ := by ext; dsimp [j]; omega
      have harg :
          (fun m : Fin t ↦ tensorAt k l₂ hl₂ v w ⟨l₁ + m.val, by omega⟩) =
          (fun m : Fin t ↦ w ⟨l₁ + m.val, by omega⟩) := by
        funext m
        exact tensorAt_apply_of_lt hl₂ v w (by dsimp; omega)
      rw [hi, tensorAt_apply_block, tensorAt_apply_of_lt hl₂ v _ (by dsimp [j]; omega),
        tensorAt_apply_block, harg]
    · by_cases h3 : i.val < l₂
      · rw [tensorAt_apply_of_ge hl₁ u _ (by omega),
          tensorAt_apply_of_lt hl₂ v w h3,
          tensorAt_apply_of_lt hl₂ v _ h3,
          tensorAt_apply_of_ge hl₁ u w (by omega)]
      · by_cases h4 : i.val < l₂ + t
        · have hjlt : i.val - l₂ < t := by omega
          let j : Fin t := ⟨i.val - l₂, hjlt⟩
          have hlj : l₂ + j.val < t + k := by dsimp [j]; omega
          have hi : i = ⟨l₂ + j.val, hlj⟩ := by ext; dsimp [j]; omega
          have harg :
              (fun m : Fin t ↦ tensorAt k l₁ hl₁ u w ⟨l₂ + m.val, by omega⟩) =
              (fun m : Fin t ↦ w ⟨l₂ + m.val, by omega⟩) := by
            funext m
            exact tensorAt_apply_of_ge hl₁ u w (by dsimp; omega)
          rw [hi, tensorAt_apply_of_ge hl₁ u _ (by dsimp [j]; omega),
            tensorAt_apply_block, tensorAt_apply_block, harg]
        · rw [tensorAt_apply_of_ge hl₁ u _ (by omega),
            tensorAt_apply_of_ge hl₂ v w (by omega),
            tensorAt_apply_of_ge hl₂ v _ (by omega),
            tensorAt_apply_of_ge hl₁ u w (by omega)]

end TensorAt

end Perm

end Equiv
