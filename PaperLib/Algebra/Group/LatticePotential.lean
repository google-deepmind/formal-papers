/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Lattice Shifts, Multiplicative Poincaré Lemma, and $\tau$-Functions

This module develops discrete forward and backward unit shift operators on $\mathbb{Z}^N$
(`Fin N → ℤ`), the multiplicative discrete Poincaré lemma (existence and uniqueness up to a global
constant factor for potentials of closed discrete $1$-forms valued in a commutative group or
field), and the symmetric discrete $2$-cocycle $\tau$-function theorem, together with non-vacuity
and sharpness witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `LatticePotential.latticeShift`, `LatticePotential.latticeBack`: forward and backward unit
  coordinate shifts on `Fin N → ℤ`.
* `LatticePotential.latticeShiftEquiv`: the forward shift as an equivalence
  `(Fin N → ℤ) ≃ (Fin N → ℤ)` with inverse `latticeBack`.
* `LatticePotential.witnessFormFin2`, `LatticePotential.nonclosedFormFin2`,
  `LatticePotential.witnessCocycleFin3`, `LatticePotential.asymmetricCocycleFin2`,
  `LatticePotential.noncocycleFin3`: explicit rational discrete $1$-forms and $2$-cocycles on
  $\mathbb{Z}^2$ and $\mathbb{Z}^3$ providing non-vacuity and sharpness witnesses.

## Main results

* `LatticePotential.latticeShift_comm`, `LatticePotential.latticeBack_comm`,
  `LatticePotential.latticeBack_latticeShift`, `LatticePotential.latticeShift_latticeBack`,
  `LatticePotential.latticeShift_latticeBack_comm`: commutation and inversion laws for lattice
  shifts.
* `LatticePotential.exists_lattice_potential_iff_closed`,
  `LatticePotential.existsUnique_lattice_potential_of_closed`,
  `LatticePotential.lattice_potential_unique_up_to_const`,
  `LatticePotential.existsUnique_nonzero_lattice_potential_of_closed`: multiplicative discrete
  Poincaré lemma over an arbitrary commutative group `G` and over a field `K`.
* `LatticePotential.exists_tau_iff_symmetric_cocycle`,
  `LatticePotential.exists_nonzero_tau_iff_symmetric_cocycle`: existence of a Hirota
  $\tau$-potential for symmetric discrete $2$-cocycles satisfying the $3$-index compatibility
  condition.
* `LatticePotential.exists_lattice_potential_witness_fin2`,
  `LatticePotential.not_exists_lattice_potential_nonclosed_fin2`,
  `LatticePotential.exists_tau_witness_fin3`, `LatticePotential.not_exists_tau_asymmetric_fin2`,
  `LatticePotential.not_exists_tau_noncocycle_fin3`: positive non-vacuity and sharpness witnesses.

## References

* R. Hirota, *The Direct Method in Soliton Theory*, Cambridge Tracts in Mathematics 155,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511543043.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
* Adam Doliwa, *Bäcklund transformations as integrable discretization. The geometric approach*,
  arXiv:2308.15959 (2023) (source licensed under CC BY 4.0).

## Tags

lattice shift, discrete Poincaré lemma, multiplicative cocycle, tau-function, Hirota bilinear
equation
-/

public section

namespace LatticePotential

section Shifts

/-- Forward unit lattice shift on `Fin N → ℤ` in coordinate `i`. -/
@[expose]
def latticeShift {N : ℕ} (n : Fin N → ℤ) (i : Fin N) : Fin N → ℤ :=
  Function.update n i (n i + 1)

/-- Backward unit lattice shift on `Fin N → ℤ` in coordinate `i`. -/
@[expose]
def latticeBack {N : ℕ} (n : Fin N → ℤ) (i : Fin N) : Fin N → ℤ :=
  Function.update n i (n i - 1)

/-- Definitional expansion of `latticeShift`. -/
theorem latticeShift_def {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeShift n i = Function.update n i (n i + 1) := rfl

/-- Definitional expansion of `latticeBack`. -/
theorem latticeBack_def {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeBack n i = Function.update n i (n i - 1) := rfl

/-- Evaluation of `latticeShift n i` at the shifted coordinate `i`. -/
@[simp, grind =]
theorem latticeShift_self {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeShift n i i = n i + 1 :=
  Function.update_self _ _ _

/-- Evaluation of `latticeShift n i` at any coordinate `j ≠ i`. -/
@[simp, grind =]
theorem latticeShift_of_ne {N : ℕ} (n : Fin N → ℤ) {i j : Fin N} (h : j ≠ i) :
    latticeShift n i j = n j :=
  Function.update_of_ne h _ _

/-- Evaluation of `latticeBack n i` at the shifted coordinate `i`. -/
@[simp, grind =]
theorem latticeBack_self {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeBack n i i = n i - 1 :=
  Function.update_self _ _ _

/-- Evaluation of `latticeBack n i` at any coordinate `j ≠ i`. -/
@[simp, grind =]
theorem latticeBack_of_ne {N : ℕ} (n : Fin N → ℤ) {i j : Fin N} (h : j ≠ i) :
    latticeBack n i j = n j :=
  Function.update_of_ne h _ _

/-- Forward lattice shifts in arbitrary directions commute. -/
theorem latticeShift_comm {N : ℕ} (n : Fin N → ℤ) (i j : Fin N) :
    latticeShift (latticeShift n i) j = latticeShift (latticeShift n j) i := by
  ext k; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- Backward lattice shifts in arbitrary directions commute. -/
theorem latticeBack_comm {N : ℕ} (n : Fin N → ℤ) (i j : Fin N) :
    latticeBack (latticeBack n i) j = latticeBack (latticeBack n j) i := by
  ext k; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- Backward shift cancels forward shift in the same coordinate. -/
@[simp, grind =]
theorem latticeBack_latticeShift {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeBack (latticeShift n i) i = n := by
  ext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]

/-- Forward shift cancels backward shift in the same coordinate. -/
@[simp, grind =]
theorem latticeShift_latticeBack {N : ℕ} (n : Fin N → ℤ) (i : Fin N) :
    latticeShift (latticeBack n i) i = n := by
  ext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]

/-- Forward and backward lattice shifts commute in arbitrary directions. -/
theorem latticeShift_latticeBack_comm {N : ℕ} (n : Fin N → ℤ) (i j : Fin N) :
    latticeShift (latticeBack n i) j = latticeBack (latticeShift n j) i := by
  ext k; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- Forward coordinate shift on `Fin N → ℤ` as an equivalence with inverse `latticeBack`. -/
@[expose]
def latticeShiftEquiv {N : ℕ} (i : Fin N) : (Fin N → ℤ) ≃ (Fin N → ℤ) where
  toFun n := latticeShift n i
  invFun n := latticeBack n i
  left_inv n := latticeBack_latticeShift n i
  right_inv n := latticeShift_latticeBack n i

/-- Evaluation of `latticeShiftEquiv`. -/
@[simp, grind =]
theorem latticeShiftEquiv_apply {N : ℕ} (i : Fin N) (n : Fin N → ℤ) :
    latticeShiftEquiv i n = latticeShift n i := rfl

/-- Evaluation of `(latticeShiftEquiv i).symm`. -/
@[simp, grind =]
theorem latticeShiftEquiv_symm_apply {N : ℕ} (i : Fin N) (n : Fin N → ℤ) :
    (latticeShiftEquiv i).symm n = latticeBack n i := rfl

private lemma update_latticeShift_self {N : ℕ} (n : Fin N → ℤ) (i : Fin N) (z : ℤ) :
    Function.update (latticeShift n i) i z = Function.update n i z := by
  ext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]

private lemma update_latticeShift_of_ne {N : ℕ} (n : Fin N → ℤ) {i j : Fin N}
    (h : j ≠ i) (z : ℤ) :
    Function.update (latticeShift n j) i z = latticeShift (Function.update n i z) j := by
  ext k; rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne k j with rfl | hkj
  · exact absurd rfl h
  · simp [h.symm]
  · simp [h]
  · simp [hki, hkj]

end Shifts

section OneDimAntidifference

private def natProd {G : Type*} [CommGroup G] (w : ℤ → G) : ℕ → G
  | 0 => 1
  | m + 1 => w m * natProd w m

private def zProd {G : Type*} [CommGroup G] (w : ℤ → G) : ℤ → G
  | Int.ofNat m => natProd w m
  | Int.negSucc m => (natProd (fun k ↦ w (-1 - k)) (m + 1))⁻¹

private lemma zProd_zero {G : Type*} [CommGroup G] (w : ℤ → G) :
    zProd w 0 = 1 := rfl

private lemma zProd_add_one {G : Type*} [CommGroup G] (w : ℤ → G) (k : ℤ) :
    zProd w (k + 1) = w k * zProd w k := by
  cases k with
  | ofNat m => rfl
  | negSucc m =>
    cases m with
    | zero =>
      change (1 : G) = w (-1) * (w (-1 - (0 : ℕ)) * 1)⁻¹
      simp
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have hneg : Int.negSucc (m + 1) = (-1 - ((m + 1 : ℕ) : ℤ)) := by omega
      rw [hsucc]
      change (natProd (fun j ↦ w (-1 - j)) (m + 1))⁻¹ =
        w (Int.negSucc (m + 1)) * (w (-1 - ((m + 1 : ℕ) : ℤ)) *
          natProd (fun j ↦ w (-1 - j)) (m + 1))⁻¹
      rw [← hneg, mul_inv, mul_inv_cancel_left]

private lemma zProd_eq_of_rec {G : Type*} [CommGroup G] {w f : ℤ → G}
    (h0 : f 0 = 1) (hrec : ∀ k : ℤ, f (k + 1) = w k * f k) (k : ℤ) :
    f k = zProd w k := by
  have hpos : ∀ m : ℕ, f (m : ℤ) = natProd w m := by
    intro m; induction m with
    | zero => exact h0
    | succ m ih => rw [Nat.cast_add, Nat.cast_one, hrec, ih]; rfl
  have hneg : ∀ m : ℕ, (f (-(m : ℤ)))⁻¹ = natProd (fun j ↦ w (-1 - j)) m := by
    intro m; induction m with
    | zero => simp [h0, natProd]
    | succ m ih =>
      have hk : (-1 - (m : ℤ)) + 1 = -(m : ℤ) := by omega
      have hstep := hrec (-1 - (m : ℤ))
      rw [hk] at hstep
      have hcast : (-((m + 1 : ℕ) : ℤ)) = -1 - (m : ℤ) := by omega
      rw [hcast]
      change (f (-1 - (m : ℤ)))⁻¹ = w (-1 - (m : ℤ)) * natProd (fun j ↦ w (-1 - j)) m
      rw [← ih, hstep, mul_inv, mul_inv_cancel_left]
  cases k with
  | ofNat m => exact hpos m
  | negSucc m =>
    have hcast : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    change f (-((m + 1 : ℕ) : ℤ)) = (natProd (fun j ↦ w (-1 - j)) (m + 1))⁻¹
    rw [← hneg (m + 1), inv_inv]

private lemma zProd_div {G : Type*} [CommGroup G] (w₁ w₂ : ℤ → G) (k : ℤ) :
    zProd (fun j ↦ w₁ j * (w₂ j)⁻¹) k = zProd w₁ k * (zProd w₂ k)⁻¹ := by
  symm
  refine zProd_eq_of_rec (f := fun j ↦ zProd w₁ j * (zProd w₂ j)⁻¹)
    (by rw [zProd_zero, zProd_zero, mul_inv_cancel])
    (fun j ↦ by rw [zProd_add_one, zProd_add_one, mul_inv]; ac_rfl) k

private lemma zProd_telescope {G : Type*} [CommGroup G] (g : ℤ → G) (k : ℤ) :
    zProd (fun j ↦ g (j + 1) * (g j)⁻¹) k = g k * (g 0)⁻¹ := by
  symm
  refine zProd_eq_of_rec (f := fun j ↦ g j * (g 0)⁻¹) (mul_inv_cancel (g 0))
    (fun j ↦ by rw [mul_assoc, inv_mul_cancel_left]) k

private lemma const_on_Z_of_add_one_eq {α : Type*} (f : ℤ → α)
    (h : ∀ k : ℤ, f (k + 1) = f k) (k : ℤ) : f k = f 0 := by
  have hpos : ∀ m : ℕ, f (m : ℤ) = f 0 := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [Nat.cast_add, Nat.cast_one, h, ih]
  have hneg : ∀ m : ℕ, f (-(m : ℤ)) = f 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by omega
      rw [← ih, ← hk, h]
  cases k with
  | ofNat m => exact hpos m
  | negSucc m =>
    have hk : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hk]; exact hneg (m + 1)

end OneDimAntidifference

section Poincare

/-- Any discrete $1$-form on `Fin N → ℤ` admitting a multiplicative potential satisfies the
discrete closedness condition. -/
theorem closed_of_exists_lattice_potential {G : Type*} [CommGroup G] {N : ℕ}
    {u : Fin N → (Fin N → ℤ) → G}
    (h : ∃ φ : (Fin N → ℤ) → G, ∀ i n, φ (latticeShift n i) * (φ n)⁻¹ = u i n) :
    ∀ i j n, u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹ := by
  rcases h with ⟨φ, hφ⟩
  intro i j n
  rw [← hφ i (latticeShift n j), ← hφ i n, ← hφ j (latticeShift n i), ← hφ j n]
  rw [latticeShift_comm n j i]
  simp only [mul_inv, inv_inv]
  ac_rfl

private lemma snoc_latticeShift_castSucc {N : ℕ} (m : Fin N → ℤ) (z : ℤ) (k : Fin N) :
    Fin.snoc (latticeShift m k) z = latticeShift (Fin.snoc m z) k.castSucc := by
  simp [latticeShift_def, Fin.snoc_castSucc]

private lemma snoc_latticeShift_last {N : ℕ} (m : Fin N → ℤ) (z : ℤ) :
    Fin.snoc m (z + 1) = latticeShift (Fin.snoc m z) (Fin.last N) := by
  ext r; refine Fin.lastCases (by simp) (fun s ↦ by simp [Fin.castSucc_ne_last s]) r

private lemma init_latticeShift_castSucc {N : ℕ} (n : Fin (N + 1) → ℤ) (k : Fin N) :
    Fin.init (latticeShift n k.castSucc) = latticeShift (Fin.init n) k := by
  ext r; rcases eq_or_ne r k with rfl | hr <;> simp [Fin.init, *]

private lemma init_latticeShift_last {N : ℕ} (n : Fin (N + 1) → ℤ) :
    Fin.init (latticeShift n (Fin.last N)) = Fin.init n := by
  ext r; simp [Fin.init]

private lemma exists_lattice_potential_aux {G : Type*} [CommGroup G] :
    ∀ (N : ℕ) (u : Fin N → (Fin N → ℤ) → G),
      (∀ i j n, u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹) →
      ∃ φ : (Fin N → ℤ) → G, φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) * (φ n)⁻¹ = u i n
  | 0, _, _ => ⟨fun _ ↦ 1, rfl, fun i ↦ Fin.elim0 i⟩
  | N + 1, u, hclosed => by
    -- Step 1: restrict `u` to the hyperplane `n (Fin.last N) = 0` and apply induction.
    let u' : Fin N → (Fin N → ℤ) → G := fun i m ↦ u i.castSucc (Fin.snoc m 0)
    have hclosed' : ∀ i j m,
        u' i (latticeShift m j) * (u' i m)⁻¹ = u' j (latticeShift m i) * (u' j m)⁻¹ := by
      intro i j m
      simp only [u', snoc_latticeShift_castSucc]
      exact hclosed i.castSucc j.castSucc (Fin.snoc m 0)
    obtain ⟨ψ, hψ0, hψ⟩ := exists_lattice_potential_aux N u' hclosed'
    -- Step 2: integrate along the last coordinate via the bidirectional cumulative product.
    let φ : (Fin (N + 1) → ℤ) → G := fun n ↦
      ψ (Fin.init n) * zProd (fun k ↦ u (Fin.last N) (Fin.snoc (Fin.init n) k)) (n (Fin.last N))
    refine ⟨φ, ?_, ?_⟩
    · have hinit0 : Fin.init (0 : Fin (N + 1) → ℤ) = 0 := rfl
      simp [φ, hinit0, hψ0, zProd_zero]
    · intro i n
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [φ]
        rw [init_latticeShift_last, latticeShift_self, zProd_add_one, Fin.snoc_init_self]
        rw [mul_left_comm, mul_inv_cancel_right]
      · intro i'
        -- Step 3: telescope the ratio of cumulative products using closedness in `(last N, i')`.
        let m := Fin.init n
        have hlast : latticeShift n i'.castSucc (Fin.last N) = n (Fin.last N) :=
          latticeShift_of_ne n (Fin.castSucc_ne_last i').symm
        dsimp only [φ]
        rw [init_latticeShift_castSucc, hlast]
        have hdiv :
            zProd (fun k ↦ u (Fin.last N) (Fin.snoc (latticeShift m i') k)) (n (Fin.last N)) *
              (zProd (fun k ↦ u (Fin.last N) (Fin.snoc m k)) (n (Fin.last N)))⁻¹ =
            u i'.castSucc n * (u i'.castSucc (Fin.snoc m 0))⁻¹ := by
          rw [← zProd_div]
          have hterm : ∀ k : ℤ,
              u (Fin.last N) (Fin.snoc (latticeShift m i') k) *
                (u (Fin.last N) (Fin.snoc m k))⁻¹ =
              u i'.castSucc (Fin.snoc m (k + 1)) * (u i'.castSucc (Fin.snoc m k))⁻¹ := by
            intro k; rw [snoc_latticeShift_castSucc, snoc_latticeShift_last]
            exact hclosed (Fin.last N) i'.castSucc (Fin.snoc m k)
          simp_rw [hterm]
          rw [zProd_telescope (fun k ↦ u i'.castSucc (Fin.snoc m k)), Fin.snoc_init_self]
        calc
          (ψ (latticeShift m i') *
              zProd (fun k ↦ u (Fin.last N) (Fin.snoc (latticeShift m i') k)) (n (Fin.last N))) *
            (ψ m * zProd (fun k ↦ u (Fin.last N) (Fin.snoc m k)) (n (Fin.last N)))⁻¹
            = (ψ (latticeShift m i') * (ψ m)⁻¹) *
                (zProd (fun k ↦ u (Fin.last N) (Fin.snoc (latticeShift m i') k)) (n (Fin.last N)) *
                (zProd (fun k ↦ u (Fin.last N) (Fin.snoc m k)) (n (Fin.last N)))⁻¹) := by
              rw [mul_inv]; ac_rfl
          _ = u' i' m * (u i'.castSucc n * (u i'.castSucc (Fin.snoc m 0))⁻¹) := by
              rw [hψ i' m, hdiv]
          _ = u i'.castSucc n := by dsimp only [u']; rw [mul_left_comm, mul_inv_cancel, mul_one]

/-- Multiplicative discrete Poincaré lemma on `Fin N → ℤ`: every closed discrete $1$-form valued
in a commutative group `G` admits a potential `φ` with `φ 0 = 1`. -/
theorem exists_lattice_potential_of_closed {G : Type*} [CommGroup G] {N : ℕ}
    (u : Fin N → (Fin N → ℤ) → G)
    (hclosed : ∀ i j n,
      u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹) :
    ∃ φ : (Fin N → ℤ) → G,
      φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) * (φ n)⁻¹ = u i n :=
  exists_lattice_potential_aux N u hclosed

private def zeroPrefix {N : ℕ} (n : Fin N → ℤ) (k : ℕ) : Fin N → ℤ :=
  fun i ↦ if (i : ℕ) < k then 0 else n i

private lemma eq_zero_of_latticeShift_eq {α : Type*} {N : ℕ} (ψ : (Fin N → ℤ) → α)
    (hshift : ∀ i n, ψ (latticeShift n i) = ψ n) (n : Fin N → ℤ) :
    ψ n = ψ 0 := by
  have hpref : ∀ k : ℕ, ψ (zeroPrefix n k) = ψ n := by
    intro k; induction k with
    | zero =>
      have h0 : zeroPrefix n 0 = n := by ext i; simp [zeroPrefix]
      rw [h0]
    | succ k ih =>
      by_cases hk : k < N
      · let i : Fin N := ⟨k, hk⟩
        let base := zeroPrefix n k
        have hline : ∀ z : ℤ, ψ (Function.update base i z) = ψ (Function.update base i 0) := by
          intro z
          refine const_on_Z_of_add_one_eq (fun w ↦ ψ (Function.update base i w)) (fun w ↦ ?_) z
          have hu : Function.update base i (w + 1) =
              latticeShift (Function.update base i w) i := by
            ext r; rcases eq_or_ne r i with rfl | hr <;> simp [*]
          rw [hu]; exact hshift i (Function.update base i w)
        have h1 : zeroPrefix n (k + 1) = Function.update base i 0 := by
          ext r; rcases eq_or_ne r i with rfl | hr
          · simp [zeroPrefix, base, i]
          · have hne : (r : ℕ) ≠ k := fun h ↦ hr (Fin.ext h)
            have hlt : ((r : ℕ) < k + 1) ↔ ((r : ℕ) < k) := by omega
            simp [zeroPrefix, base, hr, hlt]
        have h2 : base = Function.update base i (n i) := by
          ext r; rcases eq_or_ne r i with rfl | hr <;> simp [base, zeroPrefix, i, *]
        rw [h1, ← hline (n i), ← h2, ih]
      · have h1 : zeroPrefix n (k + 1) = zeroPrefix n k := by
          ext r; have hr1 : (r : ℕ) < k + 1 := by omega
          have hr2 : (r : ℕ) < k := by omega
          simp [zeroPrefix, hr1, hr2]
        rw [h1, ih]
  have hN : zeroPrefix n N = 0 := by ext i; simp [zeroPrefix, i.isLt]
  rw [← hpref N, hN]

/-- Any two multiplicative potentials of the same discrete $1$-form on `Fin N → ℤ` differ by a
global constant factor. -/
theorem lattice_potential_unique_up_to_const {G : Type*} [CommGroup G] {N : ℕ}
    {φ₁ φ₂ : (Fin N → ℤ) → G}
    (h : ∀ i n,
      φ₁ (latticeShift n i) * (φ₁ n)⁻¹ = φ₂ (latticeShift n i) * (φ₂ n)⁻¹) :
    ∃ c : G, ∀ n, φ₁ n = c * φ₂ n := by
  let ψ : (Fin N → ℤ) → G := fun n ↦ φ₁ n * (φ₂ n)⁻¹
  have hshift : ∀ i n, ψ (latticeShift n i) = ψ n := by
    intro i n
    refine eq_of_mul_inv_eq_one ?_
    calc
      (φ₁ (latticeShift n i) * (φ₂ (latticeShift n i))⁻¹) * (φ₁ n * (φ₂ n)⁻¹)⁻¹
        = (φ₁ (latticeShift n i) * (φ₁ n)⁻¹) * (φ₂ (latticeShift n i) * (φ₂ n)⁻¹)⁻¹ := by
          rw [mul_inv, mul_inv, inv_inv]; ac_rfl
      _ = 1 := by rw [h i n, mul_inv_cancel]
  refine ⟨ψ 0, fun n ↦ ?_⟩
  have hn : ψ n = ψ 0 := eq_zero_of_latticeShift_eq ψ hshift n
  dsimp only [ψ] at hn
  calc
    φ₁ n = (φ₁ n * (φ₂ n)⁻¹) * φ₂ n := (inv_mul_cancel_right (φ₁ n) (φ₂ n)).symm
    _ = (φ₁ 0 * (φ₂ 0)⁻¹) * φ₂ n := by rw [hn]

/-- Two multiplicative potentials of the same discrete $1$-form on `Fin N → ℤ` agreeing at `0` are
equal everywhere. -/
theorem lattice_potential_eq_of_zero {G : Type*} [CommGroup G] {N : ℕ}
    {φ₁ φ₂ : (Fin N → ℤ) → G}
    (h : ∀ i n,
      φ₁ (latticeShift n i) * (φ₁ n)⁻¹ = φ₂ (latticeShift n i) * (φ₂ n)⁻¹)
    (h0 : φ₁ 0 = φ₂ 0) :
    φ₁ = φ₂ := by
  obtain ⟨c, hc⟩ := lattice_potential_unique_up_to_const h
  have hc0 := hc 0
  rw [h0] at hc0
  have hc1 : c = 1 := by
    calc
      c = (c * φ₂ 0) * (φ₂ 0)⁻¹ := by rw [mul_inv_cancel_right]
      _ = φ₂ 0 * (φ₂ 0)⁻¹ := by rw [← hc0]
      _ = 1 := mul_inv_cancel (φ₂ 0)
  ext n; rw [hc n, hc1, one_mul]

/-- Unique existence of a normalized multiplicative potential (`φ 0 = 1`) for a closed discrete
$1$-form on `Fin N → ℤ`. -/
theorem existsUnique_lattice_potential_of_closed {G : Type*} [CommGroup G] {N : ℕ}
    (u : Fin N → (Fin N → ℤ) → G)
    (hclosed : ∀ i j n,
      u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹) :
    ∃! φ : (Fin N → ℤ) → G,
      φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) * (φ n)⁻¹ = u i n := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_lattice_potential_of_closed u hclosed
  refine ⟨φ, ⟨hφ0, hφ⟩, fun ψ ⟨hψ0, hψ⟩ ↦ ?_⟩
  exact lattice_potential_eq_of_zero (fun i n ↦ by rw [hψ i n, hφ i n]) (hψ0.trans hφ0.symm)

/-- Equivalence between admitting a normalized multiplicative potential and discrete closedness on
`Fin N → ℤ`. -/
theorem exists_lattice_potential_iff_closed {G : Type*} [CommGroup G] {N : ℕ}
    (u : Fin N → (Fin N → ℤ) → G) :
    (∃ φ : (Fin N → ℤ) → G,
      φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) * (φ n)⁻¹ = u i n) ↔
      ∀ i j n,
        u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹ :=
  ⟨fun ⟨φ, _, hφ⟩ ↦ closed_of_exists_lattice_potential ⟨φ, hφ⟩,
   exists_lattice_potential_of_closed u⟩

/-- Field specialization of the multiplicative discrete Poincaré lemma on `Fin N → ℤ`: every
nonzero closed discrete $1$-form admits an everywhere-nonzero potential `φ` with `φ 0 = 1`. -/
theorem exists_nonzero_lattice_potential_of_closed {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → (Fin N → ℤ) → K) (hne : ∀ i n, u i n ≠ 0)
    (hclosed : ∀ i j n,
      u i (latticeShift n j) / u i n = u j (latticeShift n i) / u j n) :
    ∃ φ : (Fin N → ℤ) → K,
      (∀ n, φ n ≠ 0) ∧ φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) / φ n = u i n := by
  let uUnit : Fin N → (Fin N → ℤ) → Kˣ := fun i n ↦ Units.mk0 (u i n) (hne i n)
  have hclosedUnit : ∀ i j n,
      uUnit i (latticeShift n j) * (uUnit i n)⁻¹ =
        uUnit j (latticeShift n i) * (uUnit j n)⁻¹ := by
    intro i j n; ext; simpa [uUnit, div_eq_mul_inv] using hclosed i j n
  obtain ⟨φUnit, hφ0, hφ⟩ := exists_lattice_potential_of_closed uUnit hclosedUnit
  refine ⟨fun n ↦ (φUnit n : K), fun n ↦ (φUnit n).ne_zero, ?_, fun i n ↦ ?_⟩
  · simp [hφ0]
  · simpa [uUnit, div_eq_mul_inv] using congrArg (fun x : Kˣ ↦ (x : K)) (hφ i n)

/-- Any two everywhere-nonzero potentials of the same discrete $1$-form over a field `K` differ by
a nonzero global scalar factor. -/
theorem nonzero_lattice_potential_unique_up_to_const {K : Type*} [Field K] {N : ℕ}
    {φ₁ φ₂ : (Fin N → ℤ) → K}
    (h1 : ∀ n, φ₁ n ≠ 0) (h2 : ∀ n, φ₂ n ≠ 0)
    (h : ∀ i n, φ₁ (latticeShift n i) / φ₁ n = φ₂ (latticeShift n i) / φ₂ n) :
    ∃ c : K, c ≠ 0 ∧ ∀ n, φ₁ n = c * φ₂ n := by
  let φ₁Unit : (Fin N → ℤ) → Kˣ := fun n ↦ Units.mk0 (φ₁ n) (h1 n)
  let φ₂Unit : (Fin N → ℤ) → Kˣ := fun n ↦ Units.mk0 (φ₂ n) (h2 n)
  have hUnit : ∀ i n,
      φ₁Unit (latticeShift n i) * (φ₁Unit n)⁻¹ = φ₂Unit (latticeShift n i) * (φ₂Unit n)⁻¹ := by
    intro i n; ext; simpa [φ₁Unit, φ₂Unit, div_eq_mul_inv] using h i n
  obtain ⟨cUnit, hcUnit⟩ := lattice_potential_unique_up_to_const hUnit
  refine ⟨(cUnit : K), cUnit.ne_zero, fun n ↦ ?_⟩
  simpa [φ₁Unit, φ₂Unit] using congrArg (fun x : Kˣ ↦ (x : K)) (hcUnit n)

/-- Two everywhere-nonzero potentials of the same discrete $1$-form over a field `K` agreeing at
`0` are equal everywhere. -/
theorem nonzero_lattice_potential_eq_of_zero {K : Type*} [Field K] {N : ℕ}
    {φ₁ φ₂ : (Fin N → ℤ) → K}
    (h1 : ∀ n, φ₁ n ≠ 0) (h2 : ∀ n, φ₂ n ≠ 0)
    (h : ∀ i n, φ₁ (latticeShift n i) / φ₁ n = φ₂ (latticeShift n i) / φ₂ n)
    (h0 : φ₁ 0 = φ₂ 0) :
    φ₁ = φ₂ := by
  obtain ⟨c, _, hc⟩ := nonzero_lattice_potential_unique_up_to_const h1 h2 h
  have hc1 : c = 1 := by
    have hc0 := hc 0
    rw [h0] at hc0
    exact (mul_left_eq_self₀.mp hc0.symm).resolve_right (h2 0)
  ext n; rw [hc n, hc1, one_mul]

/-- Unique existence of a normalized everywhere-nonzero potential (`φ 0 = 1`) for a nonzero closed
discrete $1$-form over a field `K`. -/
theorem existsUnique_nonzero_lattice_potential_of_closed {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → (Fin N → ℤ) → K) (hne : ∀ i n, u i n ≠ 0)
    (hclosed : ∀ i j n,
      u i (latticeShift n j) / u i n = u j (latticeShift n i) / u j n) :
    ∃! φ : (Fin N → ℤ) → K,
      (∀ n, φ n ≠ 0) ∧ φ 0 = 1 ∧ ∀ i n, φ (latticeShift n i) / φ n = u i n := by
  obtain ⟨φ, hφne, hφ0, hφ⟩ := exists_nonzero_lattice_potential_of_closed u hne hclosed
  exact ⟨φ, ⟨hφne, hφ0, hφ⟩, fun ψ ⟨hψne, hψ0, hψ⟩ ↦
    nonzero_lattice_potential_eq_of_zero hψne hφne
      (fun i n ↦ by rw [hψ i n, hφ i n]) (hψ0.trans hφ0.symm)⟩

end Poincare

section TauFunction

private lemma latticeShift_comm3 {N : ℕ} (n : Fin N → ℤ) (i j k : Fin N) :
    latticeShift (latticeShift (latticeShift n k) i) j =
      latticeShift (latticeShift (latticeShift n j) i) k := by
  rw [latticeShift_comm (latticeShift n k) i j, latticeShift_comm n k j,
    ← latticeShift_comm (latticeShift n j) i k]

private lemma tau_cocycle_cancel {G : Type*} [CommGroup G] (a b c d e f g h : G) :
    (a * b) * (c * d)⁻¹ * ((c * e) * (f * b)⁻¹) =
      (a * h) * (g * d)⁻¹ * ((g * e) * (f * h)⁻¹) := by
  have h1 : ∀ x y z w u v : G,
      (x * y) * (z * w)⁻¹ * ((z * u) * (v * y)⁻¹) = x * u * (w * v)⁻¹ := by
    intro x y z w u v
    calc
      (x * y) * (z * w)⁻¹ * ((z * u) * (v * y)⁻¹)
        = (x * u) * (w⁻¹ * v⁻¹) * (y * y⁻¹) * (z * z⁻¹) := by simp only [mul_inv]; ac_rfl
      _ = x * u * (w * v)⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, mul_inv]
  rw [h1 a b c d e f, h1 a h g d e f]

private lemma mul_inv_eq_mul_inv_of_mul_eq {G : Type*} [CommGroup G] {a b c d : G}
    (h : a * d = c * b) : a * b⁻¹ = c * d⁻¹ := by
  rw [← mul_one (a * b⁻¹), ← mul_inv_cancel d]
  calc
    (a * b⁻¹) * (d * d⁻¹) = (a * d) * b⁻¹ * d⁻¹ := by ac_rfl
    _ = (c * b) * b⁻¹ * d⁻¹ := by rw [h]
    _ = c * d⁻¹ := by rw [mul_inv_cancel_right]

/-- Necessity of symmetry and the $3$-index cocycle identity for a discrete $2$-form admitting a
Hirota $\tau$-potential. -/
theorem symmetric_cocycle_of_exists_tau {G : Type*} [CommGroup G] {N : ℕ}
    {g : Fin N → Fin N → (Fin N → ℤ) → G}
    (h : ∃ τ : (Fin N → ℤ) → G, ∀ i j n, i ≠ j →
      g i j n = (τ (latticeShift (latticeShift n i) j) * τ n) *
        (τ (latticeShift n i) * τ (latticeShift n j))⁻¹) :
    (∀ i j n, i ≠ j → g i j n = g j i n) ∧
      ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
        g i j (latticeShift n k) * g i k n = g i k (latticeShift n j) * g i j n := by
  rcases h with ⟨τ, hτ⟩
  refine ⟨?_, ?_⟩
  · intro i j n hij
    rw [hτ i j n hij, hτ j i n hij.symm, latticeShift_comm n i j]
    rw [mul_comm (τ (latticeShift n i)) (τ (latticeShift n j))]
  · intro i j k n hij hjk hik
    rw [hτ i j (latticeShift n k) hij, hτ i k n hik]
    rw [hτ i k (latticeShift n j) hik, hτ i j n hij]
    rw [latticeShift_comm3 n i j k, latticeShift_comm n k j, latticeShift_comm n k i]
    rw [latticeShift_comm n j i]
    exact tau_cocycle_cancel (G := G) _ _ _ _ _ _ _ _

/-- Symmetric discrete $2$-cocycle $\tau$-function theorem: every symmetric $2$-cocycle $g_{ij}(n)$
satisfying the $3$-index compatibility condition admits a $\tau$-potential with $\tau(0) = 1$. -/
theorem exists_tau_of_symmetric_cocycle {G : Type*} [CommGroup G] {N : ℕ}
    (g : Fin N → Fin N → (Fin N → ℤ) → G)
    (hsymm : ∀ i j n, i ≠ j → g i j n = g j i n)
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      g i j (latticeShift n k) * g i k n = g i k (latticeShift n j) * g i j n) :
    ∃ τ : (Fin N → ℤ) → G,
      τ 0 = 1 ∧
        ∀ i j n, i ≠ j →
          g i j n = (τ (latticeShift (latticeShift n i) j) * τ n) *
            (τ (latticeShift n i) * τ (latticeShift n j))⁻¹ := by
  classical
  -- Step 1: for each slice `(i, z)`, integrate the closed 1-form `j ↦ g i j (update n i z)`.
  have hslice : ∀ (i : Fin N) (z : ℤ), ∃ ψ : (Fin N → ℤ) → G,
      ∀ j n, ψ (latticeShift n j) * (ψ n)⁻¹ =
        if j = i then 1 else g i j (Function.update n i z) := by
    intro i z
    let w : Fin N → (Fin N → ℤ) → G :=
      fun j n ↦ if j = i then 1 else g i j (Function.update n i z)
    have hw : ∀ j k n,
        w j (latticeShift n k) * (w j n)⁻¹ = w k (latticeShift n j) * (w k n)⁻¹ := by
      intro j k n
      by_cases hji : j = i <;> by_cases hki : k = i
      · simp [w, hji, hki]
      · simp [w, hji, hki, update_latticeShift_self]
      · simp [w, hji, hki, update_latticeShift_self]
      · by_cases hjk : j = k
        · subst hjk; rfl
        · simp only [w, hji, hki, ↓reduceIte]
          rw [update_latticeShift_of_ne n hki z, update_latticeShift_of_ne n hji z]
          exact mul_inv_eq_mul_inv_of_mul_eq
            (hcocycle i j k (Function.update n i z) (Ne.symm hji) hjk (Ne.symm hki))
    obtain ⟨ψ, _, hψ⟩ := exists_lattice_potential_of_closed w hw
    exact ⟨ψ, hψ⟩
  choose ψ hψ using hslice
  -- Step 2: assemble `u i n := ψ i (n i) n`, verify closedness from `hsymm`, and integrate `u`.
  let u : Fin N → (Fin N → ℤ) → G := fun i n ↦ ψ i (n i) n
  have hu_step : ∀ i j n, i ≠ j → u i (latticeShift n j) * (u i n)⁻¹ = g i j n := by
    intro i j n hij
    have hcoord : latticeShift n j i = n i := latticeShift_of_ne n hij
    dsimp only [u]; rw [hcoord, hψ i (n i) j n]; simp [Ne.symm hij]
  have hu_closed : ∀ i j n,
      u i (latticeShift n j) * (u i n)⁻¹ = u j (latticeShift n i) * (u j n)⁻¹ := by
    intro i j n
    by_cases hij : i = j
    · subst hij; rfl
    · rw [hu_step i j n hij, hu_step j i n (Ne.symm hij), hsymm i j n hij]
  obtain ⟨τ, hτ0, hτ⟩ := exists_lattice_potential_of_closed u hu_closed
  refine ⟨τ, hτ0, fun i j n hij ↦ ?_⟩
  rw [← hu_step i j n hij, ← hτ i (latticeShift n j), ← hτ i n]
  rw [latticeShift_comm n j i, mul_inv, mul_inv, inv_inv]; ac_rfl

/-- Equivalence between admitting a Hirota $\tau$-potential and satisfying symmetry and the
$3$-index cocycle identity on `Fin N → ℤ`. -/
theorem exists_tau_iff_symmetric_cocycle {G : Type*} [CommGroup G] {N : ℕ}
    (g : Fin N → Fin N → (Fin N → ℤ) → G) :
    (∃ τ : (Fin N → ℤ) → G,
      τ 0 = 1 ∧
        ∀ i j n, i ≠ j →
          g i j n = (τ (latticeShift (latticeShift n i) j) * τ n) *
            (τ (latticeShift n i) * τ (latticeShift n j))⁻¹) ↔
      (∀ i j n, i ≠ j → g i j n = g j i n) ∧
        ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
          g i j (latticeShift n k) * g i k n = g i k (latticeShift n j) * g i j n :=
  ⟨fun ⟨τ, _, hτ⟩ ↦ symmetric_cocycle_of_exists_tau ⟨τ, hτ⟩,
   fun ⟨hsymm, hcocycle⟩ ↦ exists_tau_of_symmetric_cocycle g hsymm hcocycle⟩

/-- Field specialization of the symmetric discrete $2$-cocycle $\tau$-function theorem: every
nonzero symmetric $2$-cocycle $g_{ij}(n)$ satisfying the $3$-index compatibility condition admits
an everywhere-nonzero $\tau$-potential with $\tau(0) = 1$. -/
theorem exists_nonzero_tau_of_symmetric_cocycle {K : Type*} [Field K] {N : ℕ}
    (g : Fin N → Fin N → (Fin N → ℤ) → K)
    (hne : ∀ i j n, i ≠ j → g i j n ≠ 0)
    (hsymm : ∀ i j n, i ≠ j → g i j n = g j i n)
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      g i j (latticeShift n k) * g i k n = g i k (latticeShift n j) * g i j n) :
    ∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        ∀ i j n, i ≠ j →
          g i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
            (τ (latticeShift n i) * τ (latticeShift n j)) := by
  classical
  let gUnit : Fin N → Fin N → (Fin N → ℤ) → Kˣ :=
    fun i j n ↦ if h : i ≠ j then Units.mk0 (g i j n) (hne i j n h) else 1
  have hsymmUnit : ∀ i j n, i ≠ j → gUnit i j n = gUnit j i n := by
    intro i j n hij; ext; simp [gUnit, hij, hij.symm, hsymm i j n hij]
  have hcocycleUnit : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      gUnit i j (latticeShift n k) * gUnit i k n =
        gUnit i k (latticeShift n j) * gUnit i j n := by
    intro i j k n hij hjk hik; ext; simp [gUnit, hij, hik, hcocycle i j k n hij hjk hik]
  obtain ⟨τUnit, hτ0, hτ⟩ := exists_tau_of_symmetric_cocycle gUnit hsymmUnit hcocycleUnit
  refine ⟨fun n ↦ (τUnit n : K), fun n ↦ (τUnit n).ne_zero, ?_, fun i j n hij ↦ ?_⟩
  · simp [hτ0]
  · simpa [gUnit, hij, div_eq_mul_inv] using congrArg (fun x : Kˣ ↦ (x : K)) (hτ i j n hij)

/-- Equivalence between admitting an everywhere-nonzero Hirota $\tau$-potential over a field `K`
and satisfying nonvanishing, symmetry, and the $3$-index cocycle identity on `Fin N → ℤ`. -/
theorem exists_nonzero_tau_iff_symmetric_cocycle {K : Type*} [Field K] {N : ℕ}
    (g : Fin N → Fin N → (Fin N → ℤ) → K) :
    (∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        ∀ i j n, i ≠ j →
          g i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
            (τ (latticeShift n i) * τ (latticeShift n j))) ↔
      (∀ i j n, i ≠ j → g i j n ≠ 0) ∧
        (∀ i j n, i ≠ j → g i j n = g j i n) ∧
        ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
          g i j (latticeShift n k) * g i k n = g i k (latticeShift n j) * g i j n := by
  refine ⟨?_, fun ⟨hne, hsymm, hcocycle⟩ ↦
    exists_nonzero_tau_of_symmetric_cocycle g hne hsymm hcocycle⟩
  rintro ⟨τ, hτne, _, hτ⟩
  refine ⟨fun i j n hij ↦ ?_, fun i j n hij ↦ ?_, fun i j k n hij hjk hik ↦ ?_⟩
  · rw [hτ i j n hij]
    exact div_ne_zero (mul_ne_zero (hτne _) (hτne _)) (mul_ne_zero (hτne _) (hτne _))
  · rw [hτ i j n hij, hτ j i n hij.symm, latticeShift_comm n i j]
    rw [mul_comm (τ (latticeShift n i)) (τ (latticeShift n j))]
  · rw [hτ i j (latticeShift n k) hij, hτ i k n hik, hτ i k (latticeShift n j) hik, hτ i j n hij]
    rw [latticeShift_comm3 n i j k, latticeShift_comm n k j, latticeShift_comm n k i,
      latticeShift_comm n j i]
    field_simp [hτne _]

end TauFunction

section Witnesses

/-- Non-constant closed discrete $1$-form on `Fin 2 → ℤ` over `ℚ`:
`u 0 n = 2 * 3 ^ (n 1)` and `u 1 n = 5 * 3 ^ (n 0)`. -/
@[expose]
def witnessFormFin2 (i : Fin 2) (n : Fin 2 → ℤ) : ℚ :=
  if (i : ℕ) = 0 then 2 * (3 : ℚ) ^ n 1 else 5 * (3 : ℚ) ^ n 0

/-- Positive non-vacuity witness on `Fin 2 → ℤ`: `witnessFormFin2` satisfies the hypotheses of
`exists_nonzero_lattice_potential_of_closed` and admits the explicit potential
`φ n = 2 ^ (n 0) * 5 ^ (n 1) * 3 ^ (n 0 * n 1)`. -/
theorem exists_lattice_potential_witness_fin2 :
    (∀ i n, witnessFormFin2 i n ≠ 0) ∧
      (∀ i j n,
        witnessFormFin2 i (latticeShift n j) / witnessFormFin2 i n =
          witnessFormFin2 j (latticeShift n i) / witnessFormFin2 j n) ∧
      ∃ φ : (Fin 2 → ℤ) → ℚ,
        (∀ n, φ n ≠ 0) ∧ φ 0 = 1 ∧
          ∀ i n, φ (latticeShift n i) / φ n = witnessFormFin2 i n := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have h5 : (5 : ℚ) ≠ 0 := by norm_num
  have hp3 : ∀ k : ℤ, (3 : ℚ) ^ k ≠ 0 := fun k ↦ zpow_ne_zero k h3
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun i n ↦ by fin_cases i <;> simp [witnessFormFin2, hp3],
    fun i j n ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · simp only [witnessFormFin2, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          one_ne_zero, latticeShift_self, zpow_add_one₀ h3]
        field_simp [hp3]
      · simp only [witnessFormFin2, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          one_ne_zero, latticeShift_self, zpow_add_one₀ h3]
        field_simp [hp3]
      · rfl,
    fun n ↦ (2 : ℚ) ^ n 0 * (5 : ℚ) ^ n 1 * (3 : ℚ) ^ (n 0 * n 1),
    fun n ↦ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ h5)) (hp3 _),
    by simp, fun i n ↦ ?_⟩
  fin_cases i <;> dsimp [witnessFormFin2]
  · have hmul : (n 0 + 1) * n 1 = n 0 * n 1 + n 1 := by ring
    rw [latticeShift_self, latticeShift_of_ne n h01, hmul, zpow_add_one₀ h2, zpow_add₀ h3]
    field_simp [zpow_ne_zero _ h2, zpow_ne_zero _ h5, hp3]
  · have hmul : n 0 * (n 1 + 1) = n 0 * n 1 + n 0 := by ring
    rw [latticeShift_self, latticeShift_of_ne n h01.symm, hmul, zpow_add_one₀ h5, zpow_add₀ h3]
    field_simp [zpow_ne_zero _ h2, zpow_ne_zero _ h5, hp3]

/-- Non-closed discrete $1$-form on `Fin 2 → ℤ` over `ℚ`:
`u 0 n = 1` and `u 1 n = if n 0 = 0 then 1 else 2`. -/
@[expose]
def nonclosedFormFin2 (i : Fin 2) (n : Fin 2 → ℤ) : ℚ :=
  if (i : ℕ) = 0 then 1 else if n 0 = 0 then 1 else 2

/-- Sharpness witness for the discrete Poincaré lemma: `nonclosedFormFin2` is everywhere nonzero
yet admits no potential `φ` (even without normalization `φ 0 = 1`). -/
theorem not_exists_lattice_potential_nonclosed_fin2 :
    (∀ i n, nonclosedFormFin2 i n ≠ 0) ∧
      ¬ ∃ φ : (Fin 2 → ℤ) → ℚ, ∀ i n, φ (latticeShift n i) / φ n = nonclosedFormFin2 i n := by
  refine ⟨fun i n ↦ by
    dsimp only [nonclosedFormFin2]; split_ifs <;> norm_num, ?_⟩
  rintro ⟨φ, hφ⟩
  have hne0 : φ 0 ≠ 0 := fun h0 ↦ by have h := hφ 0 0; simp [nonclosedFormFin2, h0] at h
  have hne1 : φ (latticeShift 0 1) ≠ 0 := fun h0 ↦ by
    have h := hφ 0 (latticeShift 0 1); simp [nonclosedFormFin2, h0] at h
  have h10 : φ (latticeShift 0 0) = φ 0 :=
    (div_eq_one_iff_eq hne0).mp (by simpa [nonclosedFormFin2] using hφ 0 0)
  have h01 : φ (latticeShift 0 1) = φ 0 :=
    (div_eq_one_iff_eq hne0).mp (by simpa [nonclosedFormFin2] using hφ 1 0)
  have h11a : φ (latticeShift (latticeShift 0 1) 0) = φ (latticeShift 0 1) :=
    (div_eq_one_iff_eq hne1).mp (by simpa [nonclosedFormFin2] using hφ 0 (latticeShift 0 1))
  have h11b : φ (latticeShift (latticeShift 0 0) 1) / φ (latticeShift 0 0) = 2 := by
    simpa [nonclosedFormFin2, latticeShift_self] using hφ 1 (latticeShift 0 0)
  rw [latticeShift_comm 0 0 1, h11a, h01, h10, div_self hne0] at h11b
  norm_num at h11b

/-- Non-constant symmetric discrete $2$-cocycle on `Fin 3 → ℤ` over `ℚ`:
`g 0 1 n = 2 ^ (n 2)`, `g 1 2 n = 2 ^ (n 0)`, and `g 0 2 n = 2 ^ (n 1)`. -/
@[expose]
def witnessCocycleFin3 (i j : Fin 3) (n : Fin 3 → ℤ) : ℚ :=
  if (i : ℕ) = (j : ℕ) then 1
  else if (i : ℕ) + (j : ℕ) = 1 then (2 : ℚ) ^ n 2
  else if (i : ℕ) + (j : ℕ) = 3 then (2 : ℚ) ^ n 0
  else (2 : ℚ) ^ n 1

private lemma two_zpow_cross_ratio {a b c d e : ℤ} (h : a + b = c + d + e) :
    ((2 : ℚ) ^ a * (2 : ℚ) ^ b) / ((2 : ℚ) ^ c * (2 : ℚ) ^ d) = (2 : ℚ) ^ e := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h2, ← zpow_add₀ h2, h, zpow_add₀ h2,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ h2)]

/-- Positive non-vacuity witness on `Fin 3 → ℤ`: `witnessCocycleFin3` satisfies all hypotheses of
`exists_nonzero_tau_of_symmetric_cocycle` and admits `τ n = 2 ^ (n 0 * n 1 * n 2)`. -/
theorem exists_tau_witness_fin3 :
    (∀ i j n, i ≠ j → witnessCocycleFin3 i j n ≠ 0) ∧
      (∀ i j n, i ≠ j → witnessCocycleFin3 i j n = witnessCocycleFin3 j i n) ∧
      (∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
        witnessCocycleFin3 i j (latticeShift n k) * witnessCocycleFin3 i k n =
          witnessCocycleFin3 i k (latticeShift n j) * witnessCocycleFin3 i j n) ∧
      ∃ τ : (Fin 3 → ℤ) → ℚ,
        (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
          ∀ i j n, i ≠ j →
            witnessCocycleFin3 i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
              (τ (latticeShift n i) * τ (latticeShift n j)) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hp2 : ∀ k : ℤ, (2 : ℚ) ^ k ≠ 0 := fun k ↦ zpow_ne_zero k h2
  refine ⟨fun i j n _ ↦ by fin_cases i <;> fin_cases j <;> simp [witnessCocycleFin3, hp2],
    fun i j n _ ↦ by fin_cases i <;> fin_cases j <;> simp [witnessCocycleFin3],
    fun i j k n hij hjk hik ↦ ?_,
    fun n ↦ (2 : ℚ) ^ (n 0 * n 1 * n 2), fun n ↦ hp2 _, by simp, fun i j n hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik
      | (simp [witnessCocycleFin3, zpow_add_one₀ h2]; ring)
  · let a : Fin 3 := ⟨0, by decide⟩
    let b : Fin 3 := ⟨1, by decide⟩
    let c : Fin 3 := ⟨2, by decide⟩
    have h01 : witnessCocycleFin3 a b n = (2 : ℚ) ^ n 2 := by simp [witnessCocycleFin3, a, b]
    have h10 : witnessCocycleFin3 b a n = (2 : ℚ) ^ n 2 := by simp [witnessCocycleFin3, a, b]
    have h12 : witnessCocycleFin3 b c n = (2 : ℚ) ^ n 0 := by simp [witnessCocycleFin3, b, c]
    have h21 : witnessCocycleFin3 c b n = (2 : ℚ) ^ n 0 := by simp [witnessCocycleFin3, b, c]
    have h02 : witnessCocycleFin3 a c n = (2 : ℚ) ^ n 1 := by simp [witnessCocycleFin3, a, c]
    have h20 : witnessCocycleFin3 c a n = (2 : ℚ) ^ n 1 := by simp [witnessCocycleFin3, a, c]
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd rfl hij
    · rw [h01]; exact (two_zpow_cross_ratio (by grind)).symm
    · rw [h02]; exact (two_zpow_cross_ratio (by grind)).symm
    · rw [h10]; exact (two_zpow_cross_ratio (by grind)).symm
    · exact absurd rfl hij
    · rw [h12]; exact (two_zpow_cross_ratio (by grind)).symm
    · rw [h20]; exact (two_zpow_cross_ratio (by grind)).symm
    · rw [h21]; exact (two_zpow_cross_ratio (by grind)).symm
    · exact absurd rfl hij

/-- Asymmetric $2$-form on `Fin 2 → ℤ` over `ℚ`: `g 0 1 n = 1` and `g 1 0 n = 2`. -/
@[expose]
def asymmetricCocycleFin2 (i j : Fin 2) (_ : Fin 2 → ℤ) : ℚ :=
  if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 2

/-- Sharpness witness showing symmetry cannot be omitted for $\tau$-functions:
on `Fin 2 → ℤ`, `asymmetricCocycleFin2` satisfies the $3$-index cocycle condition vacuously yet
admits no $\tau$-function. -/
theorem not_exists_tau_asymmetric_fin2 :
    (∀ i j n, i ≠ j → asymmetricCocycleFin2 i j n ≠ 0) ∧
      (∀ (i j k : Fin 2) (n : Fin 2 → ℤ), i ≠ j → j ≠ k → i ≠ k →
        asymmetricCocycleFin2 i j (latticeShift n k) * asymmetricCocycleFin2 i k n =
          asymmetricCocycleFin2 i k (latticeShift n j) * asymmetricCocycleFin2 i j n) ∧
      ¬ ∃ τ : (Fin 2 → ℤ) → ℚ, (∀ n, τ n ≠ 0) ∧ ∀ i j n, i ≠ j →
        asymmetricCocycleFin2 i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
          (τ (latticeShift n i) * τ (latticeShift n j)) := by
  refine ⟨fun i j n _ ↦ by dsimp only [asymmetricCocycleFin2]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro i j k _ hij hjk hik; omega
  · rintro ⟨τ, _, hτ⟩
    have h01 := hτ 0 1 0 (by decide)
    have h10 := hτ 1 0 0 (by decide)
    simp only [asymmetricCocycleFin2, Fin.val_zero, Fin.val_one, and_self, ↓reduceIte] at h01 h10
    rw [latticeShift_comm 0 0 1, mul_comm (τ (latticeShift 0 0)) (τ (latticeShift 0 1))] at h01
    rw [← h01] at h10; norm_num at h10

/-- Symmetric $2$-form on `Fin 3 → ℤ` over `ℚ` violating the $3$-index cocycle identity:
`g 0 1 n = g 1 0 n = if n 2 = 0 then 1 else 2` and `1` on all other pairs. -/
@[expose]
def noncocycleFin3 (i j : Fin 3) (n : Fin 3 → ℤ) : ℚ :=
  if (i : ℕ) + (j : ℕ) = 1 then (if n 2 = 0 then 1 else 2) else 1

/-- Sharpness witness showing the $3$-index cocycle identity cannot be omitted in
`exists_nonzero_tau_of_symmetric_cocycle`: on `Fin 3 → ℤ`, `noncocycleFin3` is everywhere nonzero
and symmetric, yet admits no everywhere-nonzero $\tau$-function. -/
theorem not_exists_tau_noncocycle_fin3 :
    (∀ i j n, i ≠ j → noncocycleFin3 i j n ≠ 0) ∧
      (∀ i j n, i ≠ j → noncocycleFin3 i j n = noncocycleFin3 j i n) ∧
      ¬ ∃ τ : (Fin 3 → ℤ) → ℚ, (∀ n, τ n ≠ 0) ∧ ∀ i j n, i ≠ j →
        noncocycleFin3 i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
          (τ (latticeShift n i) * τ (latticeShift n j)) := by
  refine ⟨fun i j n _ ↦ by dsimp only [noncocycleFin3]; split_ifs <;> norm_num,
    fun i j n _ ↦ by simp [noncocycleFin3, add_comm], ?_⟩
  rintro ⟨τ, hτne, hτ⟩
  let τ' : (Fin 3 → ℤ) → ℚ := fun n ↦ τ n / τ 0
  have hτ'ne : ∀ n, τ' n ≠ 0 := fun n ↦ div_ne_zero (hτne n) (hτne 0)
  have hτ'0 : τ' 0 = 1 := div_self (hτne 0)
  have hτ' : ∀ i j n, i ≠ j →
      noncocycleFin3 i j n = (τ' (latticeShift (latticeShift n i) j) * τ' n) /
        (τ' (latticeShift n i) * τ' (latticeShift n j)) := by
    intro i j n hij; rw [hτ i j n hij]; dsimp only [τ']; field_simp [hτne 0, hτne _]
  have hcocycle := ((exists_nonzero_tau_iff_symmetric_cocycle noncocycleFin3).mp
    ⟨τ', hτ'ne, hτ'0, hτ'⟩).2.2 0 1 2 0 (by decide) (by decide) (by decide)
  simp [noncocycleFin3] at hcocycle

end Witnesses

end LatticePotential
