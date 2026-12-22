module

public import PaperLib.Combinatorics.AlternatingPerm.Basic

import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities

/-!
# Circular Alternating Permutations and Kreweras's Theorem

This module develops circular down-up permutations on `Fin n`, proves Kreweras's enumeration
theorem `(circularDownUpPerms (2 * m)).card = m * Nat.eulerZigzag (2 * m - 1)` for `1 ≤ m` via
an explicit cyclic-shift bijection from `(Finset.univ : Finset (Fin m)) ×ˢ upDownPerms (2 * m - 1)`,
evaluates the fifth and sixth Euler zigzag numbers $E_5 = 16$ and $E_6 = 61$ from André's
recurrence, and records concrete examples on `Perm (Fin 4)` and emptiness on `Perm (Fin 1)`.

## Main declarations

* `Equiv.Perm.IsCircularDownUp`, `Equiv.Perm.isCircularDownUp_iff`,
  `Equiv.Perm.instDecidablePredIsCircularDownUp`, `Equiv.Perm.circularDownUpPerms`,
  `Equiv.Perm.circularDownUpPerms_def`, `Equiv.Perm.mem_circularDownUpPerms_iff`,
  `Equiv.Perm.IsCircularDownUp.isDownUp`: circular down-up permutations on `Fin n`, computable
  decidability, and the finset `circularDownUpPerms n`.
* `Equiv.Perm.card_circularDownUpPerms_two_mul`: Kreweras's theorem equating
  `(circularDownUpPerms (2 * m)).card` with `m * Nat.eulerZigzag (2 * m - 1)` for `1 ≤ m`.
* `Nat.eulerZigzag_five`, `Nat.eulerZigzag_six`: exact evaluations $E_5 = 16$ and $E_6 = 61$.
* `Equiv.Perm.exists_isCircularDownUp`, `Equiv.Perm.exists_not_isCircularDownUp`,
  `Equiv.Perm.not_isCircularDownUp_fin_one`, `Equiv.Perm.circularDownUpPerms_one`: concrete
  examples on `Perm (Fin 4)` and emptiness on `Perm (Fin 1)`.

## References

* Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, *Euler numbers and diametral paths in Fibonacci
  cubes, Lucas cubes and Alternate Lucas cubes*, arXiv:2210.13849 (2022) (source licensed under
  CC BY 4.0).
-/

namespace Equiv.Perm

section CircularDownUp

/-- A permutation `σ : Perm (Fin n)` is *circular down-up* if it is down-up (`σ.IsDownUp`) and,
whenever `0 < n`, its last value is strictly less than its first value: `σ (n - 1) < σ 0`.
For even `n = 2 * m`, this captures cyclic down-up alternation on `Fin (2 * m)`. -/
@[expose] public def IsCircularDownUp {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  σ.IsDownUp ∧ ∀ (hn : 0 < n), σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < σ ⟨0, hn⟩

/-- Definitional characterization of `IsCircularDownUp`. -/
public theorem isCircularDownUp_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsCircularDownUp ↔
      σ.IsDownUp ∧ ∀ (hn : 0 < n), σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < σ ⟨0, hn⟩ :=
  Iff.rfl

/-- Extract the underlying `IsDownUp` property from `IsCircularDownUp`. -/
public theorem IsCircularDownUp.isDownUp {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsCircularDownUp) :
    σ.IsDownUp :=
  h.1

/-- Computable decidability of `IsCircularDownUp` on `Perm (Fin n)`. -/
@[expose, instance_reducible]
public def instDecidablePredIsCircularDownUp (n : ℕ) :
    DecidablePred (@IsCircularDownUp n) := fun σ ↦
  let _ := instDecidablePredIsDownUp n
  if hn : 0 < n then
    decidable_of_iff (σ.IsDownUp ∧ σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < σ ⟨0, hn⟩)
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hn⟩⟩
  else
    decidable_of_iff σ.IsDownUp
      ⟨fun h1 ↦ ⟨h1, fun hn' ↦ absurd hn' hn⟩, fun ⟨h1, _⟩ ↦ h1⟩

attribute [local instance] instDecidablePredIsCircularDownUp

/-- The finset of all circular down-up permutations in `Perm (Fin n)`. -/
@[expose] public def circularDownUpPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsCircularDownUp n
  Finset.univ.filter IsCircularDownUp

/-- Filtering representation of `circularDownUpPerms`. -/
public theorem circularDownUpPerms_def (n : ℕ) :
    circularDownUpPerms n = Finset.univ.filter IsCircularDownUp := rfl

/-- Membership in `circularDownUpPerms n` is equivalent to `IsCircularDownUp`. -/
@[simp, grind =] public theorem mem_circularDownUpPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ circularDownUpPerms n ↔ σ.IsCircularDownUp := by
  simp [circularDownUpPerms_def]

end CircularDownUp

section Kreweras

private lemma isCircularDownUp_iff_mod {m : ℕ} (hm : 1 ≤ m) (σ : Perm (Fin (2 * m))) :
    σ.IsCircularDownUp ↔
      ∀ j : Fin (2 * m),
        if Even j.val then
          σ ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ < σ j
        else
          σ j < σ ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
  rw [isCircularDownUp_iff, isDownUp_iff]
  constructor
  · rintro ⟨hdu, hwrap⟩ j
    by_cases hj : j.val + 1 < 2 * m
    · have hmod : (⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨j.val + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hmod]
      exact hdu j.val hj
    · have hlast : j.val = 2 * m - 1 := by omega
      have hmod : (⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨0, by omega⟩ := Fin.ext (by simp [hlast, show 2 * m - 1 + 1 = 2 * m by omega])
      have hodd : ¬ Even j.val := by
        rw [hlast]
        exact Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
      have hjfin : j = ⟨2 * m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext hlast
      rw [ite_eq_right hodd, hmod, hjfin]
      exact hwrap (by omega)
  · intro h
    refine ⟨fun j hj ↦ ?_, fun hn ↦ ?_⟩
    · have hmod : (⟨(j + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      have hj' := h ⟨j, by omega⟩
      dsimp only at hj'
      rwa [hmod] at hj'
    · have hj' := h ⟨2 * m - 1, Nat.sub_lt hn Nat.one_pos⟩
      dsimp only at hj'
      have hodd : ¬ Even (2 * m - 1) := Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
      have hmod : (⟨(2 * m - 1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨0, hn⟩ := Fin.ext (by simp [show 2 * m - 1 + 1 = 2 * m by omega])
      rwa [ite_eq_right hodd, hmod] at hj'

private def evenShift {m : ℕ} (hm : 1 ≤ m) (d : ℕ) : Perm (Fin (2 * m)) where
  toFun j := ⟨(j.val + 2 * d) % (2 * m), Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.val + (2 * m - (2 * d) % (2 * m))) % (2 * m), Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod (2 * d) (2 * m)
    have hlt := Nat.mod_lt (2 * d) (by omega : 0 < 2 * m)
    have heq : j.val + 2 * d + (2 * m - (2 * d) % (2 * m)) =
        j.val + 2 * m * ((2 * d) / (2 * m) + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod (2 * d) (2 * m)
    have hlt := Nat.mod_lt (2 * d) (by omega : 0 < 2 * m)
    have heq : j.val + (2 * m - (2 * d) % (2 * m)) + 2 * d =
        j.val + 2 * m * ((2 * d) / (2 * m) + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private lemma evenShift_apply {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (j : Fin (2 * m)) :
    evenShift hm d j = ⟨(j.val + 2 * d) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
  rfl

private lemma even_mod_two_mul {m : ℕ} (a : ℕ) : Even (a % (2 * m)) ↔ Even a := by
  simp only [Nat.even_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]

private lemma isCircularDownUp_mul_evenShift {m : ℕ} (hm : 1 ≤ m) (ρ : Perm (Fin (2 * m)))
    (d : ℕ) : (ρ * evenShift hm d).IsCircularDownUp ↔ ρ.IsCircularDownUp := by
  rw [isCircularDownUp_iff_mod hm, isCircularDownUp_iff_mod hm]
  conv_rhs => rw [(evenShift hm d).surjective.forall]
  refine forall_congr' fun j ↦ ?_
  simp only [Perm.mul_apply, evenShift_apply]
  have hsucc : (⟨((j.val + 1) % (2 * m) + 2 * d) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * m)) =
      ⟨((j.val + 2 * d) % (2 * m) + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  have hev : Even ((j.val + 2 * d) % (2 * m)) ↔ Even j.val := by
    rw [even_mod_two_mul, Nat.even_add]
    simp
  simp only [hsucc, hev]

private noncomputable def prependMax {m : ℕ} (hm : 1 ≤ m) (τ : Perm (Fin (2 * m - 1))) :
    Perm (Fin (2 * m)) :=
  Equiv.ofBijective
    (fun i : Fin (2 * m) ↦
      if hi : i.val = 0 then ⟨2 * m - 1, by omega⟩
      else ⟨(τ ⟨i.val - 1, by omega⟩).val, by omega⟩) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ?_, rfl⟩
    dsimp only at hij
    split_ifs at hij with hi hj hj'
    · exact Fin.ext (by omega)
    · have hv := congrArg Fin.val hij
      dsimp only at hv
      have hlt := (τ ⟨j.val - 1, by omega⟩).isLt
      omega
    · have hv := congrArg Fin.val hij
      dsimp only at hv
      have hlt := (τ ⟨i.val - 1, by omega⟩).isLt
      omega
    · have hv := congrArg Fin.val hij
      dsimp only at hv
      have hinj := congrArg Fin.val (τ.injective (Fin.ext hv))
      dsimp only at hinj
      exact Fin.ext (by omega)

private lemma prependMax_zero {m : ℕ} (hm : 1 ≤ m) (τ : Perm (Fin (2 * m - 1))) :
    prependMax hm τ ⟨0, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
  rw [prependMax, Equiv.ofBijective_apply]
  simp

private lemma prependMax_succ {m : ℕ} (hm : 1 ≤ m) (τ : Perm (Fin (2 * m - 1)))
    (r : Fin (2 * m - 1)) :
    prependMax hm τ ⟨r.val + 1, by omega⟩ = ⟨(τ r).val, by omega⟩ := by
  rw [prependMax, Equiv.ofBijective_apply]
  simp

private lemma prependMax_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (@prependMax m hm) := by
  intro τ₁ τ₂ h
  ext r
  have h1 := congrArg (fun σ : Perm (Fin (2 * m)) ↦ σ ⟨r.val + 1, by omega⟩) h
  rw [prependMax_succ, prependMax_succ] at h1
  exact congrArg (Fin.val : Fin (2 * m) → ℕ) h1

private lemma exists_prependMax {m : ℕ} (hm : 1 ≤ m) (ρ : Perm (Fin (2 * m)))
    (h0 : ρ ⟨0, by omega⟩ = ⟨2 * m - 1, by omega⟩) :
    ∃ τ : Perm (Fin (2 * m - 1)), prependMax hm τ = ρ := by
  have hlt : ∀ r : Fin (2 * m - 1), (ρ ⟨r.val + 1, by omega⟩).val < 2 * m - 1 := by
    intro r
    have hne : (⟨r.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    have hne' : ρ ⟨r.val + 1, by omega⟩ ≠ ⟨2 * m - 1, by omega⟩ :=
      fun heq ↦ hne (ρ.injective (heq.trans h0.symm))
    have hne_val : (ρ ⟨r.val + 1, by omega⟩).val ≠ 2 * m - 1 := fun hv ↦ hne' (Fin.ext hv)
    have hlt' := (ρ ⟨r.val + 1, by omega⟩).isLt
    omega
  let f : Fin (2 * m - 1) → Fin (2 * m - 1) :=
    fun r ↦ ⟨(ρ ⟨r.val + 1, by omega⟩).val, hlt r⟩
  have hbij : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun r₁ r₂ hr ↦ ?_, rfl⟩
    have hval : (f r₁).val = (f r₂).val := congrArg Fin.val hr
    dsimp only [f] at hval
    have hinj := congrArg Fin.val (ρ.injective (Fin.ext hval))
    dsimp only at hinj
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  ext i
  have hi_lt := i.isLt
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi, prependMax_zero, h0]
  · have hr : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
    have hi_eq := prependMax_succ hm (Equiv.ofBijective f hbij) ⟨i.val - 1, by omega⟩
    rw [hr] at hi_eq
    rw [hi_eq]
    change (Equiv.ofBijective f hbij ⟨i.val - 1, by omega⟩).val = (ρ i).val
    rw [Equiv.ofBijective_apply]
    dsimp only [f]
    exact congrArg (fun x : Fin (2 * m) ↦ (ρ x).val) hr

private lemma isCircularDownUp_prependMax_iff {m : ℕ} (hm : 1 ≤ m)
    (τ : Perm (Fin (2 * m - 1))) :
    (prependMax hm τ).IsCircularDownUp ↔ τ.IsUpDown := by
  rw [isCircularDownUp_iff, isDownUp_iff, isUpDown_iff]
  constructor
  · rintro ⟨hdu, _⟩ j hj
    have h1 := hdu (j + 1) (by omega)
    have hleft : (⟨j + 1, by omega⟩ : Fin (2 * m)) =
        ⟨(⟨j, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp only; omega⟩ := rfl
    have hright : (⟨j + 1 + 1, by omega⟩ : Fin (2 * m)) =
        ⟨(⟨j + 1, hj⟩ : Fin (2 * m - 1)).val + 1, by dsimp only; omega⟩ := rfl
    rw [hleft, hright, prependMax_succ, prependMax_succ] at h1
    by_cases hev : Even j
    · have hnot : ¬ Even (j + 1) := by simp [Nat.even_add_one, hev]
      rw [ite_eq_right hnot] at h1
      rw [ite_eq_left hev]
      exact h1
    · have hev1 : Even (j + 1) := by simp [Nat.even_add_one, hev]
      rw [ite_eq_left hev1] at h1
      rw [ite_eq_right hev]
      exact h1
  · intro hud
    refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj0
      · have hfin1 : (⟨0 + 1, hj⟩ : Fin (2 * m)) =
            ⟨(⟨0, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp only; omega⟩ := rfl
        have hfin0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := rfl
        rw [ite_eq_left Even.zero, hfin1, prependMax_succ, hfin0, prependMax_zero]
        exact (τ ⟨0, by omega⟩).isLt
      · have h1 := hud (j - 1) (by omega)
        have hfin : (⟨j - 1 + 1, by omega⟩ : Fin (2 * m - 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at h1
        have hleft : (⟨j, by omega⟩ : Fin (2 * m)) =
            ⟨(⟨j - 1, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp only; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hright : (⟨j + 1, hj⟩ : Fin (2 * m)) =
            ⟨(⟨j, by omega⟩ : Fin (2 * m - 1)).val + 1, by dsimp only; omega⟩ := rfl
        rw [hleft, hright, prependMax_succ, prependMax_succ]
        by_cases hev : Even j
        · have hnot : ¬ Even (j - 1) := by
            obtain ⟨q, hq⟩ := hev
            exact Nat.not_even_iff_odd.mpr ⟨q - 1, by omega⟩
          rw [ite_eq_right hnot] at h1
          rw [ite_eq_left hev]
          exact h1
        · have hev1 : Even (j - 1) := by
            obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev
            exact ⟨q, by omega⟩
          rw [ite_eq_left hev1] at h1
          rw [ite_eq_right hev]
          exact h1
    · have hlast : (⟨2 * m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (2 * m)) =
          ⟨(⟨2 * m - 2, by omega⟩ : Fin (2 * m - 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hlast, prependMax_succ, prependMax_zero]
      exact (τ ⟨2 * m - 2, by omega⟩).isLt

/-- **Kreweras's theorem**: for every `m ≥ 1`, the number of circular down-up permutations of
`Fin (2 * m)` equals `m * Nat.eulerZigzag (2 * m - 1)`. -/
public theorem card_circularDownUpPerms_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (circularDownUpPerms (2 * m)).card = m * Nat.eulerZigzag (2 * m - 1) := by
  rw [Nat.eulerZigzag_def]
  have hcard : ((Finset.univ : Finset (Fin m)) ×ˢ upDownPerms (2 * m - 1)).card =
      m * (upDownPerms (2 * m - 1)).card := by
    rw [Finset.card_product, Finset.card_fin]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun (x : Fin m × Perm (Fin (2 * m - 1))) _ ↦
      prependMax hm x.2 * (evenShift hm x.1.val)⁻¹) ?_ ?_ ?_
  · intro ⟨k, τ⟩ hx
    rw [Finset.mem_product] at hx
    rw [mem_circularDownUpPerms_iff]
    have heq : (prependMax hm τ * (evenShift hm k.val)⁻¹) * evenShift hm k.val =
        prependMax hm τ := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [← isCircularDownUp_mul_evenShift hm _ k.val, heq, isCircularDownUp_prependMax_iff]
    exact mem_upDownPerms_iff.mp hx.2
  · intro ⟨k₁, τ₁⟩ _ ⟨k₂, τ₂⟩ _ heq
    have hmax : ∀ (k : Fin m) (τ : Perm (Fin (2 * m - 1))),
        (prependMax hm τ * (evenShift hm k.val)⁻¹).symm ⟨2 * m - 1, by omega⟩ =
          ⟨2 * k.val, by omega⟩ := fun k τ ↦ by
      rw [Equiv.symm_apply_eq, Perm.mul_apply]
      have hsh : evenShift hm k.val ⟨0, by omega⟩ = ⟨2 * k.val, by omega⟩ := by
        rw [evenShift_apply]
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (by omega : 2 * k.val < 2 * m)]
      rw [← hsh, Perm.inv_def, Equiv.symm_apply_apply, prependMax_zero]
    have hk_fin := (hmax k₁ τ₁).symm.trans ((congrArg (fun σ : Perm (Fin (2 * m)) ↦
      σ.symm ⟨2 * m - 1, by omega⟩) heq).trans (hmax k₂ τ₂))
    have hk_val := congrArg Fin.val hk_fin
    dsimp only at hk_val
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hk
    have hprep : prependMax hm τ₁ = prependMax hm τ₂ := mul_right_cancel heq
    exact Prod.ext rfl (prependMax_injective hm hprep)
  · intro σ hσ
    rw [mem_circularDownUpPerms_iff] at hσ
    set p : Fin (2 * m) := σ.symm ⟨2 * m - 1, by omega⟩
    have hp_even : Even p.val := by
      by_contra hp_odd
      have hp_pos : 0 < p.val := by
        by_contra hp0
        have h0 : p.val = 0 := by omega
        exact hp_odd (h0 ▸ Even.zero)
      have hprev_even : Even (p.val - 1) := by
        obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hp_odd
        exact ⟨q, by omega⟩
      have hlt := hσ.isDownUp (p.val - 1) (by omega)
      rw [ite_eq_left hprev_even] at hlt
      have hp_eq : (⟨p.val - 1 + 1, by omega⟩ : Fin (2 * m)) = p :=
        Fin.ext (by dsimp only; omega)
      have hσp : σ p = ⟨2 * m - 1, by omega⟩ := Equiv.apply_symm_apply σ _
      rw [hp_eq, hσp] at hlt
      have hle := (σ ⟨p.val - 1, by omega⟩).isLt
      exact absurd hlt (not_lt_of_ge (Nat.le_pred_of_lt hle))
    have hp_lt := p.isLt
    obtain ⟨k0, hk0⟩ := hp_even
    let k : Fin m := ⟨k0, by omega⟩
    have hk_eq : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = p :=
      Fin.ext (by dsimp only [k]; omega)
    let ρ : Perm (Fin (2 * m)) := σ * evenShift hm k.val
    have hρ0 : ρ ⟨0, by omega⟩ = ⟨2 * m - 1, by omega⟩ := by
      dsimp only [ρ]
      rw [Perm.mul_apply]
      have hsh : evenShift hm k.val ⟨0, by omega⟩ = p := by
        rw [evenShift_apply, ← hk_eq]
        apply Fin.ext
        simp [Nat.mod_eq_of_lt (by omega : 2 * k.val < 2 * m)]
      rw [hsh]
      exact Equiv.apply_symm_apply σ _
    obtain ⟨τ, hτ⟩ := exists_prependMax hm ρ hρ0
    have hτ_ud : τ ∈ upDownPerms (2 * m - 1) := by
      rw [mem_upDownPerms_iff, ← isCircularDownUp_prependMax_iff hm, hτ]
      exact (isCircularDownUp_mul_evenShift hm σ k.val).mpr hσ
    refine ⟨(k, τ), Finset.mem_product.mpr ⟨Finset.mem_univ k, hτ_ud⟩, ?_⟩
    dsimp only
    rw [hτ]
    dsimp only [ρ]
    rw [mul_assoc, mul_inv_cancel, mul_one]

end Kreweras

end Equiv.Perm

namespace Nat

/-- Exact evaluation $E_5 = 16$. -/
@[simp, grind =] public theorem eulerZigzag_five : eulerZigzag 5 = 16 := by
  have h := PaperLib.Nat.two_mul_eulerZigzag_succ (n := 4) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.reduceSub, eulerZigzag_zero, eulerZigzag_one, eulerZigzag_two, eulerZigzag_three,
    eulerZigzag_four] at h
  have hval : Nat.choose 4 0 * 1 * 5 + Nat.choose 4 1 * 1 * 2 + Nat.choose 4 2 * 1 * 1 +
      Nat.choose 4 3 * 2 * 1 + Nat.choose 4 4 * 5 * 1 = 32 := by decide
  rw [hval, show 4 + 1 = 5 from rfl] at h
  clear hval
  omega

/-- Exact evaluation $E_6 = 61$. -/
@[simp, grind =] public theorem eulerZigzag_six : eulerZigzag 6 = 61 := by
  have h := PaperLib.Nat.two_mul_eulerZigzag_succ (n := 5) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.reduceSub, eulerZigzag_zero, eulerZigzag_one, eulerZigzag_two, eulerZigzag_three,
    eulerZigzag_four, eulerZigzag_five] at h
  have hval : Nat.choose 5 0 * 1 * 16 + Nat.choose 5 1 * 1 * 5 + Nat.choose 5 2 * 1 * 2 +
      Nat.choose 5 3 * 2 * 1 + Nat.choose 5 4 * 5 * 1 + Nat.choose 5 5 * 16 * 1 = 122 := by decide
  rw [hval, show 5 + 1 = 6 from rfl] at h
  clear hval
  omega

end Nat

namespace Equiv.Perm

section CircularWitnesses

/-- Non-vacuity witness for `IsCircularDownUp` on the nontrivial carrier `Perm (Fin 4)`. -/
theorem exists_isCircularDownUp : ∃ σ : Perm (Fin 4), σ.IsCircularDownUp :=
  ⟨Equiv.swap 0 3, by let _ := instDecidablePredIsCircularDownUp 4; decide⟩

/-- Non-tautology witness for `IsCircularDownUp` on the nontrivial carrier `Perm (Fin 4)`:
`Equiv.swap 0 1 * Equiv.swap 2 3` is `IsDownUp` yet fails `IsCircularDownUp`. -/
theorem exists_not_isCircularDownUp : ∃ σ : Perm (Fin 4), σ.IsDownUp ∧ ¬ σ.IsCircularDownUp :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
    ⟨by let _ := instDecidablePredIsDownUp 4; decide,
      fun h ↦ absurd (h.2 (by omega)) (by decide)⟩⟩

/-- No permutation of `Fin 1` is circular down-up, since the wraparound condition requires
`σ 0 < σ 0`. -/
theorem not_isCircularDownUp_fin_one (σ : Perm (Fin 1)) : ¬ σ.IsCircularDownUp :=
  fun h ↦ lt_irrefl (σ ⟨0, by omega⟩) (h.2 (by omega))

/-- Consequently, `circularDownUpPerms 1` is empty. -/
theorem circularDownUpPerms_one : circularDownUpPerms 1 = ∅ := by
  ext σ
  simp only [mem_circularDownUpPerms_iff, Finset.notMem_empty, iff_false]
  exact not_isCircularDownUp_fin_one σ

end CircularWitnesses

end Equiv.Perm
