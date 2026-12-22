/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.GroupTheory.TriangleGroup.Basic

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.GroupTheory.TriangleGroup.Euclidean
import TauCeti.GroupTheory.TriangleGroup.Hyperbolic
import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Short Alternating Words in `(2, k, g)` Triangle Groups

This module classifies short alternating words
`x * y ^ a₀ * x * y ^ a₁ * ⋯ * x * y ^ a_{L - 1} = 1` of length `1 ≤ L ≤ g` with
`1 ≤ aᵢ < k` in `Δ(2, k, g)` for `k ≥ 3` and `g ≥ 6`: necessarily `L = g` and either all
`aᵢ = 1` or all `aᵢ = k - 1`, corresponding to the two facial `g`-cycles sharing the base edge.

The proof uses standard Lean axioms only: for `(k, g) = (3, 6)` via `affineRep` on the
Eisenstein lattice `ℤ[η]`, and for `(k, g) ≠ (3, 6)` via `pslRep` and Fermi-coordinate
monotonicity on `SL(2, ℝ)`.

## Main results

- `PaperLib.TriangleGroup.short_alternating_word_eq_one_iff`: classifies trivial alternating
  words of length `1 ≤ L ≤ g` with `1 ≤ aᵢ < k` in `Δ(2, k, g)` (`k ≥ 3`, `g ≥ 6`).
- `PaperLib.TriangleGroup.x_mul_y_pow_ne_one`: `x * y ^ a ≠ 1` in `Δ(2, k, g)` (`k ≥ 3`, `g ≥ 6`).
- `PaperLib.TriangleGroup.facial_word_one_prod`: `(x * y ^ 1) ^ g = 1` as a `List.ofFn` product.
- `PaperLib.TriangleGroup.facial_word_pred_prod`: `(x * y ^ (k - 1)) ^ g = 1` for `1 ≤ k`.

## References

- H. S. M. Coxeter and W. O. J. Moser, *Generators and Relations for Discrete Groups*,
  4th ed., Springer, 1980.
-/

public section

namespace PaperLib.TriangleGroup

open TauCeti.TriangleGroup

open scoped MatrixGroups Real
open Matrix.SpecialLinearGroup

/-! ### Facial words and elementary group identities -/

/-- The alternating word of length `g` with all exponents equal to `1` is trivial in
`Δ(2, k, g)`. -/
theorem facial_word_one_prod {k g : ℕ} :
    (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ 1).prod = 1 := by
  rw [show (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ 1) =
    List.replicate g (x 2 k g * y 2 k g) by simp [List.ofFn_const], List.prod_replicate]
  have hconj : x 2 k g * y 2 k g = x 2 k g * (y 2 k g * x 2 k g) * (x 2 k g)⁻¹ := by group
  rw [hconj, conj_pow, y_mul_x_pow, mul_one, mul_inv_cancel]

/-- The alternating word of length `g` with all exponents equal to `k - 1` is trivial in
`Δ(2, k, g)` for `1 ≤ k`. -/
theorem facial_word_pred_prod {k g : ℕ} (hk : 1 ≤ k) :
    (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ (k - 1)).prod = 1 := by
  rw [show (List.ofFn fun _ : Fin g ↦ x 2 k g * y 2 k g ^ (k - 1)) =
    List.replicate g (x 2 k g * y 2 k g ^ (k - 1)) by simp [List.ofFn_const], List.prod_replicate]
  have hxinv : x 2 k g = (x 2 k g)⁻¹ := eq_inv_of_mul_eq_one_left
    (by simpa [pow_two] using x_pow (a := 2) (b := k) (c := g))
  have hyinv : y 2 k g ^ (k - 1) = (y 2 k g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, Nat.sub_add_cancel hk, y_pow]
  rw [hxinv, hyinv, ← mul_inv_rev, inv_pow, y_mul_x_pow, inv_one]

private lemma list_prod_conj_xy {G : Type*} [Group G] (u : G) (l : List G) :
    (l.map fun v ↦ u * v).prod = u * (l.map fun v ↦ v * u).prod * u⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; group

private lemma prod_ofFn_xy_eq_one_iff_yx {k g L : ℕ} (a : Fin L → ℕ) :
    (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ a i).prod = 1 ↔
      (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i * x 2 k g).prod = 1 := by
  have hconj : ∀ u v : TauCeti.TriangleGroup 2 k g, u * v * u⁻¹ = 1 ↔ v = 1 := fun u v ↦
    ⟨fun h ↦ by have h' := congrArg (fun w ↦ u⁻¹ * w * u) h; group at h'; exact h',
      fun h ↦ by simp [h]⟩
  rw [show (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ a i) =
      (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i).map (fun v ↦ x 2 k g * v) by
      simp [List.map_ofFn, Function.comp_def],
    show (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i * x 2 k g) =
      (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i).map (fun v ↦ v * x 2 k g) by
      simp [List.map_ofFn, Function.comp_def], list_prod_conj_xy, hconj]

private lemma list_prod_rotate_eq_one {G : Type*} [Group G] :
    ∀ (s : ℕ) (l : List G), l.prod = 1 → (l.rotate s).prod = 1
  | 0, _, hl => by simpa using hl
  | s + 1, l, hl => by
    rw [Nat.add_comm, ← List.rotate_rotate]; apply list_prod_rotate_eq_one s
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.prod_cons] at hl
      rw [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_singleton]
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hl)

private lemma prod_ofFn_cyclic_shift {G : Type*} [Group G] {L : ℕ} (hL : 0 < L)
    (f : Fin L → G) (hf : (List.ofFn f).prod = 1) (s : ℕ) :
    (List.ofFn fun i : Fin L ↦ f ⟨(i.val + s) % L, Nat.mod_lt _ hL⟩).prod = 1 := by
  rw [show (List.ofFn fun i : Fin L ↦ f ⟨(i.val + s) % L, Nat.mod_lt _ hL⟩) =
      (List.ofFn f).rotate s from List.ext_getElem (by simp) fun i h1 _ ↦ by
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn, List.getElem_rotate]; simp [List.getElem_ofFn]]
  exact list_prod_rotate_eq_one s _ hf

private lemma x_mul_x {k g : ℕ} : x 2 k g * x 2 k g = 1 := by
  simpa [pow_two] using x_pow (a := 2) (b := k) (c := g)

private lemma inv_prod_list_yx {k g : ℕ} : ∀ (l : List ℕ), (∀ b ∈ l, b ≤ k) →
    (l.map fun b ↦ y 2 k g ^ b * x 2 k g).prod⁻¹ =
      x 2 k g * (l.reverse.map fun b ↦ y 2 k g ^ (k - b) * x 2 k g).prod * x 2 k g
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, inv_one, List.reverse_nil, mul_one]; exact x_mul_x.symm
  | b :: bs, hb => by
    have hb0 : b ≤ k := hb b (List.mem_cons_self ..)
    have hbs : ∀ c ∈ bs, c ≤ k := fun c hc ↦ hb c (List.mem_cons_of_mem _ hc)
    have hxinv : (x 2 k g)⁻¹ = x 2 k g := (eq_inv_of_mul_eq_one_left x_mul_x).symm
    have hyinv : (y 2 k g ^ b)⁻¹ = y 2 k g ^ (k - b) := by
      apply inv_eq_of_mul_eq_one_right; rw [← pow_add, Nat.add_sub_of_le hb0, y_pow]
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [inv_prod_list_yx bs hbs, hxinv, hyinv]
    have hP : ∀ P : TauCeti.TriangleGroup 2 k g,
        x 2 k g * P * x 2 k g * (x 2 k g * y 2 k g ^ (k - b)) =
          x 2 k g * (P * (y 2 k g ^ (k - b) * x 2 k g)) * x 2 k g := fun P ↦ by
      rw [show x 2 k g * P * x 2 k g * (x 2 k g * y 2 k g ^ (k - b)) =
          x 2 k g * P * (x 2 k g * x 2 k g) * y 2 k g ^ (k - b) by group,
        show x 2 k g * (P * (y 2 k g ^ (k - b) * x 2 k g)) * x 2 k g =
          x 2 k g * P * y 2 k g ^ (k - b) * (x 2 k g * x 2 k g) by group, x_mul_x, mul_one, mul_one]
    exact hP _

private lemma wordYX_split_eq {k g L m : ℕ} (hm : m < L) (a : Fin L → ℕ) (ha : ∀ i, a i ≤ k)
    (hw : (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i * x 2 k g).prod = 1) :
    (List.ofFn fun i : Fin m ↦ y 2 k g ^ a ⟨i.val, by omega⟩ * x 2 k g).prod =
      x 2 k g * (List.ofFn fun j : Fin (L - 1 - m) ↦
          y 2 k g ^ (k - a ⟨L - 1 - j.val, by omega⟩) * x 2 k g).prod *
        y 2 k g ^ (k - a ⟨m, hm⟩) := by
  let la := List.ofFn a
  have htake : la.take m = List.ofFn fun i : Fin m ↦ a ⟨i.val, by omega⟩ :=
    List.ext_getElem (by simp [la]; omega) (fun i _ _ ↦ by simp [la])
  have hdrop : la.drop m = a ⟨m, hm⟩ :: la.drop (m + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [la, hm])]; simp [la]
  have hrev : (la.drop (m + 1)).reverse =
      List.ofFn fun j : Fin (L - 1 - m) ↦ a ⟨L - 1 - j.val, by omega⟩ := by
    refine List.ext_getElem (by simp [la]; omega) fun i _ h2 ↦ ?_
    simp only [List.length_ofFn] at h2
    rw [List.getElem_reverse, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    congr 1; ext; simp only [la, List.length_drop, List.length_ofFn]; omega
  rw [show (List.ofFn fun i : Fin L ↦ y 2 k g ^ a i * x 2 k g) =
      la.map (fun b ↦ y 2 k g ^ b * x 2 k g) by simp [la, List.map_ofFn, Function.comp_def],
    ← List.take_append_drop m la, List.map_append, List.prod_append] at hw
  have hfront := eq_inv_of_mul_eq_one_left hw
  have hle_drop : ∀ b ∈ la.drop m, b ≤ k := fun b hb ↦ by
    rcases List.mem_ofFn.mp (List.mem_of_mem_drop hb) with ⟨i, rfl⟩; exact ha i
  rw [inv_prod_list_yx _ hle_drop, hdrop, List.reverse_cons, hrev, htake] at hfront
  rw [show (List.ofFn fun i : Fin m ↦ y 2 k g ^ a ⟨i.val, by omega⟩ * x 2 k g).prod =
      ((List.ofFn fun i : Fin m ↦ a ⟨i.val, by omega⟩).map fun b ↦ y 2 k g ^ b * x 2 k g).prod by
      simp [List.map_ofFn, Function.comp_def], hfront]
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.map_ofFn, Function.comp_def]
  have hre : ∀ P : TauCeti.TriangleGroup 2 k g,
      x 2 k g * (P * (y 2 k g ^ (k - a ⟨m, hm⟩) * x 2 k g)) * x 2 k g =
        x 2 k g * P * y 2 k g ^ (k - a ⟨m, hm⟩) := fun P ↦ by
    rw [show x 2 k g * (P * (y 2 k g ^ (k - a ⟨m, hm⟩) * x 2 k g)) * x 2 k g =
        x 2 k g * P * y 2 k g ^ (k - a ⟨m, hm⟩) * (x 2 k g * x 2 k g) by group, x_mul_x, mul_one]
  exact hre _

/-! ### Case 1: The Euclidean triangle group `Δ(2, 3, 6)` -/

private noncomputable def eta3 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

private lemma eta3_sq : eta3 ^ 2 = -1 - eta3 := by
  unfold eta3
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf; rw [Complex.I_sq, h3]; ring

private lemma eta3_cube : eta3 ^ 3 = 1 := by linear_combination (eta3 - 1) * eta3_sq

private noncomputable def eta3Unit : ℂˣ :=
  ⟨eta3, eta3 ^ 2, by rw [← pow_succ', eta3_cube], by rw [← pow_succ, eta3_cube]⟩

private noncomputable def hexRep : TauCeti.TriangleGroup 2 3 6 →* ℂ ≃ᵃ[ℂ] ℂ :=
  affineRep (-1 : ℂˣ) eta3Unit (by ext; simp) (by ext; simpa [eta3Unit] using eta3_cube)
    (by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one, eta3Unit]
      rw [show (-1 * eta3) ^ 6 = (eta3 ^ 3) ^ 2 by ring, eta3_cube, one_pow])
    (fun h ↦ by
      have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
      simp only [Units.val_neg, Units.val_one, neg_one_mul, Complex.neg_im, Complex.one_im,
        eta3Unit, eta3] at him; simp at him)

private lemma x_two_three_six_ne_one : x 2 3 6 ≠ 1 := fun hx ↦ by
  have h := congrArg (fun e : ℂ ≃ᵃ[ℂ] ℂ ↦ e (1 : ℂ)) (congrArg hexRep hx)
  simp only [hexRep, affineRep_x, map_one, AffineEquiv.coe_one, id_eq,
    AffineEquiv.homothetyUnitsMulHom_apply_ring, Units.val_neg, Units.val_one] at h
  norm_num at h

private noncomputable def evalZ (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * eta3

private lemma evalZ_injective : Function.Injective evalZ := fun p q h ↦ by
  have him := congrArg Complex.im h
  have heta : eta3.im = Real.sqrt 3 / 2 := by simp [eta3]
  simp only [evalZ, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add, heta] at him
  have hsq : Real.sqrt 3 / 2 ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); positivity
  have hq : p.2 = q.2 := by exact_mod_cast mul_right_cancel₀ hsq him
  have hp : p.1 = q.1 := by simp only [evalZ, hq] at h; exact_mod_cast add_right_cancel h
  exact Prod.ext hp hq

private def stepHex (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if b then (p.2 - 1, p.2 - p.1 + 1) else (p.1 - p.2 - 2, p.1 - 1)

private lemma hexRep_step_evalZ (b : Bool) (p : ℤ × ℤ) :
    hexRep (x 2 3 6 * y 2 3 6 ^ (if b then 1 else 2)) (evalZ p) = evalZ (stepHex b p) := by
  have hx : ∀ z : ℂ, hexRep (x 2 3 6) z = -z := fun z ↦ by
    simp [hexRep, affineRep_x, AffineEquiv.homothetyUnitsMulHom_apply_ring]
  have hy : ∀ z : ℂ, hexRep (y 2 3 6) z = 1 + eta3 * (z - 1) := fun z ↦ by
    simp [hexRep, affineRep_y, AffineEquiv.homothetyUnitsMulHom_apply_ring, eta3Unit]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, pow_two, AffineEquiv.coe_mul,
      Function.comp_apply, hx, hy, evalZ, stepHex, Int.cast_sub, Int.cast_ofNat, Int.cast_one]
    linear_combination (1 - (p.1 : ℂ)) * eta3_sq - (p.2 : ℂ) * eta3_cube
  · simp only [↓reduceIte, pow_one, map_mul, AffineEquiv.coe_mul, Function.comp_apply, hx, hy,
      evalZ, stepHex, Int.cast_sub, Int.cast_add, Int.cast_one]
    linear_combination -(p.2 : ℂ) * eta3_sq

private lemma hexRep_prod_evalZ (l : List Bool) (p : ℤ × ℤ) :
    hexRep (l.map fun b ↦ x 2 3 6 * y 2 3 6 ^ (if b then 1 else 2)).prod (evalZ p) =
      evalZ (l.foldr stepHex p) := by
  induction l with
  | nil => simp [AffineEquiv.coe_one]
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, AffineEquiv.coe_mul, Function.comp_apply,
      ih, List.foldr_cons, hexRep_step_evalZ]

private theorem short_alternating_word_two_three_six {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6)
    (a : Fin L → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i < 3)
    (hw : (List.ofFn fun i : Fin L ↦ x 2 3 6 * y 2 3 6 ^ a i).prod = 1) :
    L = 6 ∧ ((∀ i, a i = 1) ∨ (∀ i, a i = 2)) := by
  let b : Fin L → Bool := fun i ↦ decide (a i = 1)
  have hab : ∀ i, a i = if b i then 1 else 2 := fun i ↦ by
    have := ha i; by_cases h1 : a i = 1; · simp [b, h1]
    · have h2 : a i = 2 := (by omega); simp [b, h2]
  have hw' : ((List.ofFn b).map fun c ↦ x 2 3 6 * y 2 3 6 ^ (if c then 1 else 2)).prod = 1 := by
    rw [List.map_ofFn]
    exact (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by dsimp; rw [← hab i]))).trans hw
  have hfix : ∀ p : ℤ × ℤ, (List.ofFn b).foldr stepHex p = p := fun p ↦
    evalZ_injective (by rw [← hexRep_prod_evalZ, hw', map_one, AffineEquiv.coe_one, id_eq])
  have hdec : ∀ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 6) (c : Fin n → Bool),
      (List.ofFn c).foldr stepHex (0, 0) = (0, 0) → (List.ofFn c).foldr stepHex (1, 0) = (1, 0) →
      n = 6 ∧ ((∀ i, c i = true) ∨ (∀ i, c i = false)) := by
    intro n hn1 hn6; interval_cases n <;> decide
  rcases hdec L hL1 hL6 b (hfix (0, 0)) (hfix (1, 0)) with ⟨rfl, ht | hf⟩
  · exact ⟨rfl, Or.inl fun i ↦ by rw [hab i, ht i]; rfl⟩
  · exact ⟨rfl, Or.inr fun i ↦ by rw [hab i, hf i]; rfl⟩

/-! ### Case 2: Fermi coordinates and hyperbolic monotonicity -/

private noncomputable def diagSL (s : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))], by simp [Matrix.det_fin_two, ← Real.exp_add]⟩

private lemma coe_diagSL (s : ℝ) :
    (diagSL s : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))] := rfl

private lemma diagSL_add (s₁ s₂ : ℝ) : diagSL (s₁ + s₂) = diagSL s₁ * diagSL s₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_diagSL, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring_nf

private lemma diagSL_neg (s : ℝ) : diagSL (-s) = (diagSL s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← diagSL_add, neg_add_cancel]
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_diagSL]

private lemma conjRotation_eq_diagSL (θ t : ℝ) :
    conjRotation θ t = diagSL t * rotation θ * diagSL (-t) := by
  have h1 : ∀ a : ℝ, Real.exp (t / 2) * a * Real.exp (-t / 2) = a := fun a ↦ by
    rw [mul_right_comm, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, one_mul]
  have h2 : ∀ a : ℝ, Real.exp (t / 2) * a * Real.exp (-(-t / 2)) = Real.exp t * a := fun a ↦ by
    rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have h3 : ∀ a : ℝ, -(Real.exp (-(t / 2)) * a) * Real.exp (-t / 2) = -(Real.exp (-t) * a) :=
    fun a ↦ by rw [neg_mul, mul_right_comm, ← Real.exp_add]; congr 3; ring
  have h4 : ∀ a : ℝ, Real.exp (-(t / 2)) * a * Real.exp (-(-t / 2)) = a := fun a ↦ by
    rw [mul_right_comm, ← Real.exp_add, show -(t / 2) + -(-t / 2) = 0 by ring, Real.exp_zero,
      one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_conjRotation, coe_diagSL, coe_rotation, Matrix.mul_apply, Fin.sum_univ_two,
      h1, h2, h3, h4]

private lemma conjRotation_pow (θ t : ℝ) (n : ℕ) :
    conjRotation θ t ^ n = conjRotation (n * θ) t := by
  have hrot : rotation θ ^ n = rotation (n * θ) := by
    induction n with
    | zero => simp [rotation_zero]
    | succ n ih => rw [pow_succ, ih, ← rotation_add]; congr 1; push_cast; ring
  rw [conjRotation_eq_diagSL, diagSL_neg, conj_pow, hrot, ← diagSL_neg, ← conjRotation_eq_diagSL]

private lemma conjRotation_mul_diagSL (θ t : ℝ) :
    conjRotation θ t * diagSL t = diagSL t * rotation θ := by
  rw [conjRotation_eq_diagSL, diagSL_neg, mul_assoc, inv_mul_cancel, mul_one]

private lemma step_mul_diagSL (M : SL(2, ℝ)) (φ t : ℝ) :
    M * (conjRotation φ t * rotation (π / 2)) * diagSL t =
      (M * diagSL t) * rotation (φ + π / 2) * diagSL (2 * t) := by
  have hswap : diagSL (-t) * rotation (π / 2) * diagSL t = rotation (π / 2) * diagSL (2 * t) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coe_diagSL, coe_rotation, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;>
      ring_nf
  calc
    M * (conjRotation φ t * rotation (π / 2)) * diagSL t
      = M * diagSL t * rotation φ * (diagSL (-t) * rotation (π / 2) * diagSL t) := by
          rw [conjRotation_eq_diagSL]; group
    _ = (M * diagSL t) * rotation (φ + π / 2) * diagSL (2 * t) := by
          rw [hswap, rotation_add]; group

private noncomputable def fermiS (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((M 0 0) ^ 2 + (M 0 1) ^ 2 - (M 1 0) ^ 2 - (M 1 1) ^ 2) / 2

private noncomputable def fermiU (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((M 0 0) ^ 2 - (M 0 1) ^ 2 - (M 1 0) ^ 2 + (M 1 1) ^ 2) / 2

private def fermiV (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 * M 0 1 - M 1 0 * M 1 1

private lemma fermi_sq_identity_sl (M : SL(2, ℝ)) :
    fermiU (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 + fermiV (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      1 + fermiS (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := M.prop
  rw [Matrix.det_fin_two] at hdet
  simp only [fermiS, fermiU, fermiV]
  linear_combination
    ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 + 1) * hdet

private lemma fermiS_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : fermiS (-M) = fermiS M := by
  simp only [fermiS, Matrix.neg_apply]; ring

private lemma fermiS_rot_pi_div_two_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    fermiS ((rotation (π / 2) : Matrix (Fin 2) (Fin 2) ℝ) * M) = -fermiS M := by
  simp only [fermiS, coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

private lemma fermi_mul_diagSL (M : Matrix (Fin 2) (Fin 2) ℝ) (ℓ : ℝ) :
    fermiS (M * (diagSL ℓ : Matrix (Fin 2) (Fin 2) ℝ)) =
      fermiS M * Real.cosh ℓ + fermiU M * Real.sinh ℓ ∧
    fermiU (M * (diagSL ℓ : Matrix (Fin 2) (Fin 2) ℝ)) =
      fermiS M * Real.sinh ℓ + fermiU M * Real.cosh ℓ ∧
    fermiV (M * (diagSL ℓ : Matrix (Fin 2) (Fin 2) ℝ)) = fermiV M := by
  have h1 : Real.exp (ℓ / 2) ^ 2 = Real.exp ℓ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : Real.exp (-(ℓ / 2)) ^ 2 = Real.exp (-ℓ) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) = 1 := by rw [← Real.exp_add]; simp
  refine ⟨by simp only [fermiS, fermiU, coe_diagSL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.cosh_eq, Real.sinh_eq, mul_zero, add_zero, zero_add,
      mul_pow, h1, h2]; ring,
    by simp only [fermiS, fermiU, coe_diagSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cosh_eq, Real.sinh_eq, mul_zero, add_zero, zero_add, mul_pow, h1, h2]; ring,
    by simp only [fermiV, coe_diagSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add]
       linear_combination (M 0 0 * M 0 1 - M 1 0 * M 1 1) * h3⟩

private lemma fermi_diagSL (t : ℝ) :
    fermiS (diagSL t : Matrix (Fin 2) (Fin 2) ℝ) = Real.sinh t ∧
    fermiU (diagSL t : Matrix (Fin 2) (Fin 2) ℝ) = Real.cosh t ∧
    fermiV (diagSL t : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simpa [fermiS, fermiU, fermiV] using fermi_mul_diagSL 1 t

private lemma fermiS_mul_rotation (M : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    fermiS (M * (rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) = fermiS M := by
  simp only [fermiS, coe_rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination ((M 0 0 ^ 2 + M 0 1 ^ 2 - M 1 0 ^ 2 - M 1 1 ^ 2) / 2) *
    Real.cos_sq_add_sin_sq θ

private lemma fermiUV_mul_rot_add_pi_div_two (M : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    fermiU (M * (rotation (φ + π / 2) : Matrix (Fin 2) (Fin 2) ℝ)) =
      -fermiU M * Real.cos (2 * φ) + fermiV M * Real.sin (2 * φ) ∧
    fermiV (M * (rotation (φ + π / 2) : Matrix (Fin 2) (Fin 2) ℝ)) =
      -fermiU M * Real.sin (2 * φ) - fermiV M * Real.cos (2 * φ) := by
  have h2 : 2 * (φ + π / 2) = 2 * φ + π := by ring
  have hc : Real.cos (φ + π / 2) ^ 2 - Real.sin (φ + π / 2) ^ 2 = -Real.cos (2 * φ) := by
    rw [← Real.cos_two_mul', h2, Real.cos_add_pi]
  have hs : 2 * Real.sin (φ + π / 2) * Real.cos (φ + π / 2) = -Real.sin (2 * φ) := by
    rw [← Real.sin_two_mul, h2, Real.sin_add_pi]
  constructor <;>
    simp only [fermiU, fermiV, coe_rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination ((M 0 0 ^ 2 - M 0 1 ^ 2 - M 1 0 ^ 2 + M 1 1 ^ 2) / 2) * hc -
      (M 0 0 * M 0 1 - M 1 0 * M 1 1) * hs
  · linear_combination ((M 0 0 ^ 2 - M 0 1 ^ 2 - M 1 0 ^ 2 + M 1 1 ^ 2) / 2) * hs +
      (M 0 0 * M 0 1 - M 1 0 * M 1 1) * hc

/-! #### Angle coordinate `ψ` and two-variable monotonicity -/

private noncomputable def fermiPsiOf (S U : ℝ) : ℝ := Real.arccos (U / Real.sqrt (1 + S ^ 2))

private lemma cos_fermiPsiOf {S U V : ℝ} (h : U ^ 2 + V ^ 2 = 1 + S ^ 2) :
    Real.cos (fermiPsiOf S U) = U / Real.sqrt (1 + S ^ 2) := by
  have hpos : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |U| ≤ Real.sqrt (1 + S ^ 2) :=
    abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg V]) hpos.le
  exact Real.cos_arccos (by rw [le_div_iff₀ hpos]; linarith [neg_abs_le U])
    (by rw [div_le_iff₀ hpos]; linarith [le_abs_self U])

private lemma sin_fermiPsiOf {S U V : ℝ} (h : U ^ 2 + V ^ 2 = 1 + S ^ 2) :
    Real.sin (fermiPsiOf S U) = |V| / Real.sqrt (1 + S ^ 2) := by
  have hpos : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsin_nn : 0 ≤ Real.sin (fermiPsiOf S U) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsq : Real.sin (fermiPsiOf S U) ^ 2 = (|V| / Real.sqrt (1 + S ^ 2)) ^ 2 := by
    rw [Real.sin_sq, cos_fermiPsiOf h, div_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have hne : (1 + S ^ 2 : ℝ) ≠ 0 := (by positivity); field_simp; linarith
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq hsin_nn, Real.sqrt_sq (by positivity)] at h1

private lemma fermiPsi_rotation_bound {S U V φ δ : ℝ} (hsq : U ^ 2 + V ^ 2 = 1 + S ^ 2)
    (hδ : |2 * φ - π| ≤ δ) (hpi : fermiPsiOf S U + δ ≤ π) :
    fermiPsiOf S (-U * Real.cos (2 * φ) + V * Real.sin (2 * φ)) =
      |fermiPsiOf S U + (if 0 ≤ V then (1 : ℝ) else -1) * (2 * φ - π)| ∧
    fermiPsiOf S (-U * Real.cos (2 * φ) + V * Real.sin (2 * φ)) ≤ fermiPsiOf S U + δ := by
  set ψ := fermiPsiOf S U; set s : ℝ := if 0 ≤ V then 1 else -1
  have hcos := cos_fermiPsiOf hsq; have hsin := sin_fermiPsiOf hsq
  have hV : V / Real.sqrt (1 + S ^ 2) = s * Real.sin ψ := by
    rw [hsin]; by_cases hV0 : 0 ≤ V
    · simp [s, hV0, abs_of_nonneg hV0]
    · simp [s, hV0, abs_of_neg (lt_of_not_ge hV0), neg_div]
  have hU' : (-U * Real.cos (2 * φ) + V * Real.sin (2 * φ)) / Real.sqrt (1 + S ^ 2) =
      Real.cos (ψ + s * (2 * φ - π)) := by
    rw [show (-U * Real.cos (2 * φ) + V * Real.sin (2 * φ)) / Real.sqrt (1 + S ^ 2) =
      -(U / Real.sqrt (1 + S ^ 2)) * Real.cos (2 * φ) +
        (V / Real.sqrt (1 + S ^ 2)) * Real.sin (2 * φ) by ring, ← hcos, hV]
    by_cases hV0 : 0 ≤ V
    · simp only [s, hV0, ↓reduceIte, one_mul, Real.cos_add, Real.cos_sub_pi, Real.sin_sub_pi]; ring
    · simp only [s, hV0, ↓reduceIte, neg_one_mul, Real.cos_add, Real.cos_neg, Real.sin_neg,
        Real.cos_sub_pi, Real.sin_sub_pi]; ring
  have hψ_nn : 0 ≤ ψ := Real.arccos_nonneg _
  have habs_le : |ψ + s * (2 * φ - π)| ≤ ψ + δ := by
    have hs : |s| = 1 := by by_cases hV0 : 0 ≤ V <;> simp [s, hV0]
    have hγ : |s * (2 * φ - π)| ≤ δ := by rw [abs_mul, hs, one_mul]; exact hδ
    rw [abs_le] at hγ ⊢; constructor <;> linarith
  have heq : fermiPsiOf S (-U * Real.cos (2 * φ) + V * Real.sin (2 * φ)) =
      |ψ + s * (2 * φ - π)| := by
    rw [fermiPsiOf, hU', ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (habs_le.trans hpi)]
  exact ⟨heq, heq ▸ habs_le⟩

private lemma stepS_mono_h {ℓ h₁ h₂ φ : ℝ} (hℓ : 0 < ℓ) (hh : h₂ < h₁) (hh2 : 0 ≤ h₂) :
    Real.sinh h₂ * Real.cosh ℓ + Real.cosh h₂ * Real.sinh ℓ * Real.cos φ <
      Real.sinh h₁ * Real.cosh ℓ + Real.cosh h₁ * Real.sinh ℓ * Real.cos φ := by
  have hdiff_cosh : 0 ≤ Real.cosh h₁ - Real.cosh h₂ := by
    have : |h₂| < |h₁| := by rw [abs_of_nonneg hh2, abs_of_nonneg (by linarith)]; exact hh
    linarith [Real.cosh_lt_cosh.mpr this]
  have hdiff_lt : Real.cosh h₁ - Real.cosh h₂ < Real.sinh h₁ - Real.sinh h₂ := by
    have := Real.exp_lt_exp.mpr (by linarith : -h₁ < -h₂)
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]; linarith
  have hℓ_lt : Real.sinh ℓ < Real.cosh ℓ := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-ℓ)]
  have hprod_nn := mul_nonneg hdiff_cosh (Real.sinh_pos_iff.mpr hℓ).le
  have h1 : -(Real.cosh h₁ - Real.cosh h₂) * Real.sinh ℓ ≤
      (Real.cosh h₁ - Real.cosh h₂) * Real.sinh ℓ * Real.cos φ := by
    nlinarith [Real.neg_one_le_cos φ]
  have h2 : 0 < (Real.sinh h₁ - Real.sinh h₂) * Real.cosh ℓ -
      (Real.cosh h₁ - Real.cosh h₂) * Real.sinh ℓ := by nlinarith [Real.cosh_pos ℓ]
  linarith

private lemma stepS_mono_phi {ℓ h φ₁ φ₂ : ℝ} (hℓ : 0 < ℓ)
    (h1 : 0 ≤ φ₁) (h12 : φ₁ < φ₂) (h2 : φ₂ ≤ π) :
    Real.sinh h * Real.cosh ℓ + Real.cosh h * Real.sinh ℓ * Real.cos φ₂ <
      Real.sinh h * Real.cosh ℓ + Real.cosh h * Real.sinh ℓ * Real.cos φ₁ := by
  have := Real.strictAntiOn_cos ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ h12
  have := mul_pos (Real.cosh_pos h) (Real.sinh_pos_iff.mpr hℓ); nlinarith

private lemma step_sq_identity (ℓ h φ : ℝ) :
    (Real.sinh h * Real.sinh ℓ + Real.cosh h * Real.cosh ℓ * Real.cos φ) ^ 2 +
      (Real.cosh h * Real.sin φ) ^ 2 =
    1 + (Real.sinh h * Real.cosh ℓ + Real.cosh h * Real.sinh ℓ * Real.cos φ) ^ 2 := by
  rw [mul_pow, Real.sin_sq]
  linear_combination Real.cosh_sq_sub_sinh_sq h +
    (Real.cosh h ^ 2 * Real.cos φ ^ 2 - Real.sinh h ^ 2) * Real.cosh_sq_sub_sinh_sq ℓ

private lemma fermiPsi_lt_of_cross {S₁ U₁ W₁ S₂ U₂ W₂ : ℝ}
    (hsq1 : U₁ ^ 2 + W₁ ^ 2 = 1 + S₁ ^ 2) (hsq2 : U₂ ^ 2 + W₂ ^ 2 = 1 + S₂ ^ 2)
    (hW1 : 0 ≤ W₁) (hW2 : 0 ≤ W₂) (hnum : 0 < W₂ * U₁ - U₂ * W₁) :
    fermiPsiOf S₁ U₁ < fermiPsiOf S₂ U₂ := by
  have hsin : 0 < Real.sin (fermiPsiOf S₂ U₂ - fermiPsiOf S₁ U₁) := by
    rw [Real.sin_sub, cos_fermiPsiOf hsq1, cos_fermiPsiOf hsq2,
      sin_fermiPsiOf hsq1, sin_fermiPsiOf hsq2, abs_of_nonneg hW1, abs_of_nonneg hW2,
      show W₂ / Real.sqrt (1 + S₂ ^ 2) * (U₁ / Real.sqrt (1 + S₁ ^ 2)) -
        U₂ / Real.sqrt (1 + S₂ ^ 2) * (W₁ / Real.sqrt (1 + S₁ ^ 2)) =
        (W₂ * U₁ - U₂ * W₁) / (Real.sqrt (1 + S₂ ^ 2) * Real.sqrt (1 + S₁ ^ 2)) by ring]
    have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + S₁ ^ 2)
    have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + S₂ ^ 2); positivity
  by_contra hle; push Not at hle
  have h1' : fermiPsiOf S₁ U₁ ≤ π := Real.arccos_le_pi _
  have h2 : 0 ≤ fermiPsiOf S₂ U₂ := Real.arccos_nonneg _
  have : 0 ≤ Real.sin (-(fermiPsiOf S₂ U₂ - fermiPsiOf S₁ U₁)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_neg] at this; linarith

private lemma stepPsi_mono_h {ℓ h₁ h₂ φ : ℝ} (hℓ : 0 < ℓ) (hh : h₂ < h₁)
    (hφ0 : 0 < φ) (hφpi : φ < π) :
    fermiPsiOf (Real.sinh h₁ * Real.cosh ℓ + Real.cosh h₁ * Real.sinh ℓ * Real.cos φ)
        (Real.sinh h₁ * Real.sinh ℓ + Real.cosh h₁ * Real.cosh ℓ * Real.cos φ) <
      fermiPsiOf (Real.sinh h₂ * Real.cosh ℓ + Real.cosh h₂ * Real.sinh ℓ * Real.cos φ)
        (Real.sinh h₂ * Real.sinh ℓ + Real.cosh h₂ * Real.cosh ℓ * Real.cos φ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  refine fermiPsi_lt_of_cross (step_sq_identity ℓ h₁ φ) (step_sq_identity ℓ h₂ φ)
    (mul_nonneg (Real.cosh_pos _).le hsin.le) (mul_nonneg (Real.cosh_pos _).le hsin.le) ?_
  rw [show Real.cosh h₂ * Real.sin φ *
        (Real.sinh h₁ * Real.sinh ℓ + Real.cosh h₁ * Real.cosh ℓ * Real.cos φ) -
      (Real.sinh h₂ * Real.sinh ℓ + Real.cosh h₂ * Real.cosh ℓ * Real.cos φ) *
        (Real.cosh h₁ * Real.sin φ) = Real.sinh (h₁ - h₂) * Real.sinh ℓ * Real.sin φ by
      rw [Real.sinh_sub]; ring]
  have := Real.sinh_pos_iff.mpr (by linarith : 0 < h₁ - h₂)
  have := Real.sinh_pos_iff.mpr hℓ; positivity

private lemma stepPsi_mono_phi {ℓ h φ₁ φ₂ : ℝ} (hℓ : 0 < ℓ)
    (h1 : 0 ≤ φ₁) (h12 : φ₁ < φ₂) (h2 : φ₂ < π) :
    fermiPsiOf (Real.sinh h * Real.cosh ℓ + Real.cosh h * Real.sinh ℓ * Real.cos φ₁)
        (Real.sinh h * Real.sinh ℓ + Real.cosh h * Real.cosh ℓ * Real.cos φ₁) <
      fermiPsiOf (Real.sinh h * Real.cosh ℓ + Real.cosh h * Real.sinh ℓ * Real.cos φ₂)
        (Real.sinh h * Real.sinh ℓ + Real.cosh h * Real.cosh ℓ * Real.cos φ₂) := by
  refine fermiPsi_lt_of_cross (step_sq_identity ℓ h φ₁) (step_sq_identity ℓ h φ₂)
    (mul_nonneg (Real.cosh_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)))
    (mul_nonneg (Real.cosh_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2.le)) ?_
  set u := (φ₂ - φ₁) / 2; set v := (φ₁ + φ₂) / 2
  have heq : Real.cosh h * Real.sin φ₂ *
        (Real.sinh h * Real.sinh ℓ + Real.cosh h * Real.cosh ℓ * Real.cos φ₁) -
      (Real.sinh h * Real.sinh ℓ + Real.cosh h * Real.cosh ℓ * Real.cos φ₂) *
        (Real.cosh h * Real.sin φ₁) =
      2 * Real.cosh h * Real.sin u *
        (Real.sinh h * Real.sinh ℓ * Real.cos v + Real.cosh h * Real.cosh ℓ * Real.cos u) := by
    have hsd : Real.sin φ₂ - Real.sin φ₁ = 2 * Real.sin u * Real.cos v := by
      have h' := Real.sin_sub_sin φ₂ φ₁
      rw [show (φ₂ + φ₁) / 2 = v by simp only [v]; ring] at h'; linarith
    have hss : Real.sin φ₂ * Real.cos φ₁ - Real.cos φ₂ * Real.sin φ₁ =
        2 * Real.sin u * Real.cos u := by
      rw [← Real.sin_sub, show φ₂ - φ₁ = 2 * u by simp only [u]; ring, Real.sin_two_mul]
    linear_combination Real.cosh h * Real.sinh h * Real.sinh ℓ * hsd +
      Real.cosh h ^ 2 * Real.cosh ℓ * hss
  rw [heq]
  have hu0 : 0 < u := by simp only [u]; linarith
  have hupi : u < π / 2 := by simp only [u]; linarith
  have hsin_u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hcos_u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hupi⟩
  have hv_lo : u ≤ v := by simp only [u, v]; linarith
  have hv_hi : v ≤ π - u := by simp only [u, v]; linarith
  have habs_cos : |Real.cos v| ≤ Real.cos u := abs_le.mpr ⟨by
      have := Real.strictAntiOn_cos.antitoneOn (⟨by linarith, by linarith⟩ : v ∈ Set.Icc 0 π)
        (⟨by linarith, by linarith⟩ : π - u ∈ Set.Icc 0 π) hv_hi
      rwa [Real.cos_pi_sub] at this,
    Real.strictAntiOn_cos.antitoneOn (⟨by linarith, by linarith⟩ : u ∈ Set.Icc 0 π)
      (⟨by linarith, by linarith⟩ : v ∈ Set.Icc 0 π) hv_lo⟩
  have hch := Real.cosh_pos h
  have hsh_lt : |Real.sinh h| < Real.cosh h := by
    have hsq := Real.cosh_sq_sub_sinh_sq h; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hshℓ_pos := Real.sinh_pos_iff.mpr hℓ
  have hshℓ_lt : Real.sinh ℓ < Real.cosh ℓ := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-ℓ)]
  have hprod_lt : |Real.sinh h * Real.sinh ℓ| < Real.cosh h * Real.cosh ℓ := by
    rw [abs_mul, abs_of_pos hshℓ_pos]; nlinarith [abs_nonneg (Real.sinh h)]
  have hbr : 0 < Real.sinh h * Real.sinh ℓ * Real.cos v +
      Real.cosh h * Real.cosh ℓ * Real.cos u := by
    have hle : -(Real.sinh h * Real.sinh ℓ * Real.cos v) ≤
        |Real.sinh h * Real.sinh ℓ| * Real.cos u := by
      refine (neg_le_abs _).trans ?_; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left habs_cos (abs_nonneg _)
    nlinarith
  positivity

/-! #### Hyperbolic parameters and exact face sequence -/

private lemma sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (π / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
    (by linarith [div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 2) hn',
      Real.pi_pos])

private lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (π / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < π / (n : ℝ) := div_pos Real.pi_pos (by positivity)
  have h2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3) hn'
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma hyp_param_exists {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) (hkg : ¬(k = 3 ∧ g = 6)) :
    ∃ t : ℝ, 0 < t ∧ Real.cosh t = Real.cos (π / g) / Real.sin (π / k) ∧
      Real.cosh t * (Real.sin (π / (2 : ℕ)) * Real.sin (π / k)) =
        Real.cos (π / (2 : ℕ)) * Real.cos (π / k) + Real.cos (π / g) := by
  have hpi := Real.pi_pos
  have hpk : 0 < π / (k : ℝ) := div_pos hpi (by positivity)
  have hpg : 0 < π / (g : ℝ) := div_pos hpi (by positivity)
  have hrat : (1 : ℝ) / k + 1 / g < 1 / 2 := by
    have hg6 : (6 : ℝ) ≤ g := by exact_mod_cast hg
    by_cases hk4 : 4 ≤ k
    · have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hk4',
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) hg6]
    · have hk3 : k = 3 := by omega
      subst hk3
      have hg7 : (7 : ℝ) ≤ g := by exact_mod_cast (show 7 ≤ g by omega)
      have hnum : (1 : ℝ) / (3 : ℕ) + 1 / 7 < 1 / 2 := by norm_num
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) hg7]
  have hsum : π / (k : ℝ) + π / (g : ℝ) < π / 2 := by
    have := mul_lt_mul_of_pos_left hrat hpi; ring_nf at this ⊢; linarith
  have hsin_k_pos := sin_pi_div_pos (n := k) (by omega)
  have hcos_gt : Real.sin (π / k) < Real.cos (π / g) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.strictAntiOn_cos ⟨hpg.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hgt1 : 1 < Real.cos (π / g) / Real.sin (π / k) := (one_lt_div hsin_k_pos).mpr hcos_gt
  refine ⟨Real.arcosh (Real.cos (π / g) / Real.sin (π / k)), Real.arcosh_pos hgt1,
    Real.cosh_arcosh hgt1.le, ?_⟩
  rw [Real.cosh_arcosh hgt1.le, Nat.cast_ofNat, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_mul, zero_add, one_mul, div_mul_cancel₀ _ hsin_k_pos.ne']

private noncomputable def faceArg (g m : ℕ) : ℝ := (2 * m + 1 : ℝ) * π / g

private noncomputable def faceS (g : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  (Real.sinh t / Real.sin (π / g)) * Real.sin (faceArg g m)

private noncomputable def faceU (k g : ℕ) (m : ℕ) : ℝ :=
  (Real.cos (π / k) * Real.cos (π / g) / (Real.sin (π / k) * Real.sin (π / g))) *
      Real.sin (faceArg g m) * Real.cos (π / k) +
    Real.cos (faceArg g m) * Real.sin (π / k)

private noncomputable def faceV (k g : ℕ) (m : ℕ) : ℝ :=
  -(Real.cos (π / k) * Real.cos (π / g) / (Real.sin (π / k) * Real.sin (π / g))) *
      Real.sin (faceArg g m) * Real.sin (π / k) +
    Real.cos (faceArg g m) * Real.cos (π / k)

private lemma faceV_eq_neg_sin {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) (m : ℕ) :
    faceV k g m = -(Real.cos (π / k) * Real.sin (2 * m * π / g) / Real.sin (π / g)) := by
  have hsk : Real.sin (π / k) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hsg : Real.sin (π / g) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hsin : Real.sin (2 * m * π / g) =
      Real.sin (faceArg g m) * Real.cos (π / g) - Real.cos (faceArg g m) * Real.sin (π / g) := by
    rw [← Real.sin_sub]; congr 1; unfold faceArg; ring
  unfold faceV
  set sα := Real.sin (π / k); set cα := Real.cos (π / k)
  set sβ := Real.sin (π / g); set cβ := Real.cos (π / g)
  set sθ := Real.sin (faceArg g m); set cθ := Real.cos (faceArg g m)
  field_simp; linear_combination cα * hsin

private lemma face_zero {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) :
    faceS g t 0 = Real.sinh t ∧ faceU k g 0 = Real.cosh t ∧ faceV k g 0 = 0 := by
  have hsk : Real.sin (π / k) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hsg : Real.sin (π / g) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have harg : faceArg g 0 = π / g := by unfold faceArg; simp
  refine ⟨by unfold faceS; rw [harg]; field_simp, ?_, by rw [faceV_eq_neg_sin hk hg 0]; simp⟩
  unfold faceU; rw [harg, ht]; field_simp
  linear_combination Real.cos (π / g) * Real.cos_sq_add_sin_sq (π / k)

private lemma face_sq_identity {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) (m : ℕ) :
    faceU k g m ^ 2 + faceV k g m ^ 2 = 1 + faceS g t m ^ 2 := by
  have hsk : Real.sin (π / k) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hsg : Real.sin (π / g) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  set sα := Real.sin (π / k); set cα := Real.cos (π / k)
  set sβ := Real.sin (π / g); set cβ := Real.cos (π / g)
  set sθ := Real.sin (faceArg g m); set cθ := Real.cos (faceArg g m)
  have hsh : Real.sinh t ^ 2 * sα ^ 2 = cβ ^ 2 - sα ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq t; rw [ht] at h1
    have h2 : Real.sinh t ^ 2 = (cβ / sα) ^ 2 - 1 := by linarith
    rw [h2]; field_simp
  have hck : cα ^ 2 + sα ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcg : cβ ^ 2 + sβ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hct : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  unfold faceS faceU faceV
  change ((cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα) ^ 2 +
      (-(cα * cβ / (sα * sβ)) * sθ * sα + cθ * cα) ^ 2 =
    1 + ((Real.sinh t / sβ) * sθ) ^ 2
  field_simp
  linear_combination
    (cα ^ 2 + 1) * cβ ^ 2 * sθ ^ 2 * hck + sα ^ 2 * sβ ^ 2 * cθ ^ 2 * hck +
      sα ^ 2 * sβ ^ 2 * hct - sα ^ 2 * sθ ^ 2 * hcg - sθ ^ 2 * hsh

private lemma faceS_pos {g : ℕ} (hg : 6 ≤ g) {t : ℝ} (ht_pos : 0 < t) {m : ℕ}
    (hm : 2 * m + 1 < g) : 0 < faceS g t m := by
  unfold faceS faceArg
  have hsh := Real.sinh_pos_iff.mpr ht_pos; have hsg := sin_pi_div_pos (n := g) (by omega)
  have hm' : (2 * m + 1 : ℝ) < g := by exact_mod_cast hm
  have hlt : (2 * m + 1 : ℝ) * π / g < π :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < g)).mpr (by nlinarith [Real.pi_pos])
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt; positivity

private lemma faceS_nonneg {g : ℕ} (hg : 6 ≤ g) {t : ℝ} (ht_pos : 0 < t) {m : ℕ}
    (hm : 2 * m + 1 ≤ g) : 0 ≤ faceS g t m := by
  rcases eq_or_lt_of_le hm with heq | hlt
  · unfold faceS faceArg
    have hcast : (2 * m + 1 : ℝ) = g := by exact_mod_cast heq
    rw [hcast, mul_div_cancel_left₀ π (by positivity : (g : ℝ) ≠ 0), Real.sin_pi, mul_zero]
  · exact (faceS_pos hg ht_pos hlt).le

private lemma faceV_neg {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {m : ℕ}
    (hm1 : 1 ≤ m) (hmg : 2 * m < g) : faceV k g m < 0 := by
  rw [faceV_eq_neg_sin hk hg m]
  have hck := cos_pi_div_pos hk; have hsg := sin_pi_div_pos (n := g) (by omega)
  have hm' : (2 * m : ℝ) < g := by exact_mod_cast hmg
  have hlt : 2 * (m : ℝ) * π / g < π :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < g)).mpr (by nlinarith [Real.pi_pos])
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  linarith [show 0 < Real.cos (π / k) * Real.sin (2 * m * π / g) / Real.sin (π / g) by positivity]

private lemma faceV_nonpos {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {m : ℕ}
    (hmg : 2 * m ≤ g) : faceV k g m ≤ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [faceV_eq_neg_sin hk hg 0]; simp
  · rcases eq_or_lt_of_le hmg with heq | hlt
    · rw [faceV_eq_neg_sin hk hg m,
        show (2 : ℝ) * m * π / g = π by
          rw [show (2 : ℝ) * m = g by exact_mod_cast heq,
            mul_div_cancel_left₀ π (by positivity : (g : ℝ) ≠ 0)],
        Real.sin_pi, mul_zero, zero_div, neg_zero]
    · exact (faceV_neg hk hg hm1 hlt).le

private lemma faceS_add_compl {g m n : ℕ} (t : ℝ) (hmn : m + n = g - 1) (hg : 1 ≤ g) :
    faceS g t m + faceS g t n = 0 := by
  unfold faceS
  have hsum : faceArg g m + faceArg g n = 2 * π := by
    unfold faceArg
    have hmn' : (m : ℝ) + n + 1 = g := by exact_mod_cast (show m + n + 1 = g by omega)
    rw [← add_div, div_eq_iff (by positivity : (g : ℝ) ≠ 0)]; linear_combination 2 * π * hmn'
  rw [show faceArg g n = 2 * π - faceArg g m by linarith, Real.sin_two_pi_sub]; ring

private lemma face_step_one {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) (m : ℕ) :
    let U' := -faceU k g m * Real.cos (2 * (π / k)) + faceV k g m * Real.sin (2 * (π / k))
    let V' := -faceU k g m * Real.sin (2 * (π / k)) - faceV k g m * Real.cos (2 * (π / k))
    faceS g t m * Real.cosh (2 * t) + U' * Real.sinh (2 * t) = faceS g t (m + 1) ∧
    faceS g t m * Real.sinh (2 * t) + U' * Real.cosh (2 * t) = faceU k g (m + 1) ∧
    V' = faceV k g (m + 1) := by
  intro U' V'
  have hsk : Real.sin (π / k) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  have hsg : Real.sin (π / g) ≠ 0 := (sin_pi_div_pos (by omega)).ne'
  set sα := Real.sin (π / k); set cα := Real.cos (π / k)
  set sβ := Real.sin (π / g); set cβ := Real.cos (π / g)
  set sθ := Real.sin (faceArg g m); set cθ := Real.cos (faceArg g m)
  have harg1 : faceArg g (m + 1) = faceArg g m + 2 * (π / g) := by
    unfold faceArg; push_cast; ring
  have hcsα : cα ^ 2 = 1 - sα ^ 2 := by linarith [Real.cos_sq_add_sin_sq (π / k)]
  have hcα3 : cα ^ 3 = cα * (1 - sα ^ 2) := by rw [pow_succ', hcsα]
  have hcα4 : cα ^ 4 = (1 - sα ^ 2) ^ 2 := by rw [show cα ^ 4 = (cα ^ 2) ^ 2 by ring, hcsα]
  have hcsβ : sβ ^ 2 = 1 - cβ ^ 2 := by linarith [Real.cos_sq_add_sin_sq (π / g)]
  have hc2α : Real.cos (2 * (π / k)) = cα ^ 2 - sα ^ 2 := Real.cos_two_mul' (π / k)
  have hs2α : Real.sin (2 * (π / k)) = 2 * sα * cα := Real.sin_two_mul (π / k)
  have hU' : U' = -(cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα := by
    change -((cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα) * Real.cos (2 * (π / k)) +
        (-(cα * cβ / (sα * sβ)) * sθ * sα + cθ * cα) * Real.sin (2 * (π / k)) = _
    rw [hc2α, hs2α]; field_simp; ring_nf; rw [hcα4, hcsα]; ring
  have hV' : V' = -(cα * cβ / sβ) * sθ - cθ * cα := by
    change -((cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα) * Real.sin (2 * (π / k)) -
        (-(cα * cβ / (sα * sβ)) * sθ * sα + cθ * cα) * Real.cos (2 * (π / k)) = _
    rw [hc2α, hs2α]; field_simp; ring_nf; rw [hcα3]; ring
  have hc2t : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  have hs2t := Real.sinh_two_mul t
  have hsh2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  have hs1 : Real.sin (faceArg g (m + 1)) = sθ * (2 * cβ ^ 2 - 1) + cθ * (2 * sβ * cβ) := by
    rw [harg1, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  have hc1 : Real.cos (faceArg g (m + 1)) = cθ * (2 * cβ ^ 2 - 1) - sθ * (2 * sβ * cβ) := by
    rw [harg1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU', hc2t, hs2t]; unfold faceS; rw [hs1, ht]
    change (Real.sinh t / sβ) * sθ * (2 * (cβ / sα) ^ 2 - 1) +
        (-(cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα) * (2 * Real.sinh t * (cβ / sα)) =
      (Real.sinh t / sβ) * (sθ * (2 * cβ ^ 2 - 1) + cθ * (2 * sβ * cβ))
    field_simp; ring_nf; rw [hcsα]; ring
  · rw [hU', hc2t, hs2t]; unfold faceS faceU; rw [hs1, hc1]
    have hmul : (Real.sinh t / sβ) * sθ * (2 * Real.sinh t * Real.cosh t) =
        2 * (Real.cosh t ^ 2 - 1) * Real.cosh t * sθ / sβ := by rw [← hsh2]; ring
    change (Real.sinh t / sβ) * sθ * (2 * Real.sinh t * Real.cosh t) +
        (-(cα * cβ / (sα * sβ)) * sθ * cα + cθ * sα) * (2 * Real.cosh t ^ 2 - 1) =
      (cα * cβ / (sα * sβ)) * (sθ * (2 * cβ ^ 2 - 1) + cθ * (2 * sβ * cβ)) * cα +
        (cθ * (2 * cβ ^ 2 - 1) - sθ * (2 * sβ * cβ)) * sα
    rw [hmul, ht]; field_simp; ring_nf; rw [hcsα, hcsβ]; ring
  · rw [hV']; unfold faceV; rw [hs1, hc1]
    change -(cα * cβ / sβ) * sθ - cθ * cα =
      -(cα * cβ / (sα * sβ)) * (sθ * (2 * cβ ^ 2 - 1) + cθ * (2 * sβ * cβ)) * sα +
        (cθ * (2 * cβ ^ 2 - 1) - sθ * (2 * sβ * cβ)) * cα
    field_simp; ring_nf; rw [hcsβ]; ring

private lemma face_step_pred {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) (m : ℕ) :
    let φ := ((k - 1 : ℕ) : ℝ) * π / k
    let U' := -faceU k g m * Real.cos (2 * φ) + (-faceV k g m) * Real.sin (2 * φ)
    let V' := -faceU k g m * Real.sin (2 * φ) - (-faceV k g m) * Real.cos (2 * φ)
    faceS g t m * Real.cosh (2 * t) + U' * Real.sinh (2 * t) = faceS g t (m + 1) ∧
    faceS g t m * Real.sinh (2 * t) + U' * Real.cosh (2 * t) = faceU k g (m + 1) ∧
    V' = -faceV k g (m + 1) := by
  intro φ U' V'
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have h2φ : 2 * φ = 2 * π - 2 * (π / k) := by
    simp only [φ]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp
  have h1 := face_step_one hk hg ht m
  rw [show U' = -faceU k g m * Real.cos (2 * (π / k)) + faceV k g m * Real.sin (2 * (π / k)) by
      simp only [U', h2φ, Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring,
    show V' = -(-faceU k g m * Real.sin (2 * (π / k)) - faceV k g m * Real.cos (2 * (π / k))) by
      simp only [V', h2φ, Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring]
  exact ⟨h1.1, h1.2.1, congrArg Neg.neg h1.2.2⟩

private lemma facePsi_add_delta_bounds {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) {m : ℕ} (hm : 2 * (m + 1) ≤ g) :
    fermiPsiOf (faceS g t m) (faceU k g m) + (π - 2 * (π / k)) ≤ π ∧
    fermiPsiOf (faceS g t m)
        (-faceU k g m * Real.cos (2 * (π / k)) + faceV k g m * Real.sin (2 * (π / k))) =
      fermiPsiOf (faceS g t m) (faceU k g m) + (π - 2 * (π / k)) ∧
    (2 * (m + 1) < g → fermiPsiOf (faceS g t m) (faceU k g m) + (π - 2 * (π / k)) < π) := by
  set δ := π - 2 * (π / k)
  set S := faceS g t m; set U := faceU k g m; set V := faceV k g m; set ψ := fermiPsiOf S U
  have hsq := face_sq_identity hk hg ht m
  have hR : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hψ_nn : 0 ≤ ψ := Real.arccos_nonneg _; have hψ_le : ψ ≤ π := Real.arccos_le_pi _
  have hcos := cos_fermiPsiOf hsq
  have hsin : Real.sin ψ = -V / Real.sqrt (1 + S ^ 2) := by
    rw [sin_fermiPsiOf hsq, abs_of_nonpos (faceV_nonpos hk hg (by omega))]
  have hsin_sum : Real.sin (ψ + δ) = -faceV k g (m + 1) / Real.sqrt (1 + S ^ 2) := by
    rw [← (face_step_one hk hg ht m).2.2, Real.sin_add, hcos, hsin]
    simp only [δ, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  have hcos_sum : Real.cos (ψ + δ) =
      (-U * Real.cos (2 * (π / k)) + V * Real.sin (2 * (π / k))) / Real.sqrt (1 + S ^ 2) := by
    rw [Real.cos_add, hcos, hsin]; simp only [δ, Real.sin_pi_sub, Real.cos_pi_sub]; ring
  have hδ_pos : 0 < δ := by
    have := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3)
      (by exact_mod_cast hk : (3 : ℝ) ≤ k)
    simp only [δ]; linarith [Real.pi_pos]
  have hδ_lt : δ < π := by
    have : 0 < π / (k : ℝ) := div_pos Real.pi_pos (by positivity); simp only [δ]; linarith
  have hsum_nn : 0 ≤ Real.sin (ψ + δ) := by
    rw [hsin_sum]; exact div_nonneg (by linarith [faceV_nonpos hk hg hm]) hR.le
  have hsum_le_pi : ψ + δ ≤ π := by
    by_contra hgt; push Not at hgt
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (ψ + δ) - π) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith
  refine ⟨hsum_le_pi, by rw [fermiPsiOf, ← hcos_sum, Real.arccos_cos (by linarith) hsum_le_pi],
    fun hlt ↦ ?_⟩
  have hsin_pos : 0 < Real.sin (ψ + δ) := by
    rw [hsin_sum]; exact div_pos (by linarith [faceV_neg hk hg (by omega) hlt]) hR
  by_contra hge
  have heq : ψ + δ = π := by linarith
  rw [heq, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos

/-! #### Inductive comparison along alternating products -/

private noncomputable def liftYX (k : ℕ) (t : ℝ) {m : ℕ} (c : Fin m → ℕ) : SL(2, ℝ) :=
  (List.ofFn fun i : Fin m ↦ conjRotation (c i * π / k) t * rotation (π / 2)).prod

private lemma liftYX_succ (k : ℕ) (t : ℝ) {m : ℕ} (c : Fin (m + 1) → ℕ) :
    liftYX k t c = liftYX k t (fun i : Fin m ↦ c i.castSucc) *
        (conjRotation (c (Fin.last m) * π / k) t * rotation (π / 2)) := by
  simp only [liftYX, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

private lemma two_phi_sub_pi_bounds {k c : ℕ} (hk : 3 ≤ k) (hc1 : 1 ≤ c) (hck : c < k) :
    let φ := (c : ℝ) * π / k
    let δ := π - 2 * (π / k)
    |2 * φ - π| ≤ δ ∧ (c ≠ 1 → -(2 * φ - π) < δ) ∧ (c ≠ k - 1 → 2 * φ - π < δ) := by
  intro φ δ
  have hkpos : (0 : ℝ) < k := by positivity
  have hstep : 0 < 2 * (π / k) := by positivity
  have hmul : 2 * φ = (c : ℝ) * (2 * (π / k)) := by simp only [φ]; ring
  have h2pi : 2 * π - 2 * (π / k) = ((k : ℝ) - 1) * (2 * (π / k)) := by field_simp
  have hc_lo : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc_hi : (c : ℝ) ≤ (k : ℝ) - 1 := by
    have : (c : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show c ≤ k - 1 by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
  refine ⟨by rw [abs_le]; simp only [δ]; constructor <;> nlinarith, fun hne1 ↦ ?_, fun hnep ↦ ?_⟩
  · have h2 : (2 : ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
    simp only [δ]; nlinarith
  · have hhi2 : (c : ℝ) ≤ (k : ℝ) - 2 := by
      have : (c : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show c ≤ k - 2 by omega)
      rwa [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at this
    simp only [δ]; nlinarith

private lemma psi_pos_of_V_ne_zero {S U V : ℝ} (hsq : U ^ 2 + V ^ 2 = 1 + S ^ 2) (hV : V ≠ 0) :
    0 < fermiPsiOf S U := by
  by_contra h
  have hs := sin_fermiPsiOf hsq
  rw [le_antisymm (not_lt.mp h) (Real.arccos_nonneg _), Real.sin_zero] at hs
  exact hV (abs_eq_zero.mp ((div_eq_zero_iff.mp hs.symm).resolve_right
    (Real.sqrt_pos.mpr (by positivity)).ne'))

private lemma cosh_arsinh_mul_cos_psi {S U V : ℝ} (hsq : U ^ 2 + V ^ 2 = 1 + S ^ 2) :
    Real.cosh (Real.arsinh S) * Real.cos (fermiPsiOf S U) = U := by
  rw [Real.cosh_arsinh, cos_fermiPsiOf hsq]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma liftYX_fermi_bounds {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht_pos : 0 < t) (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k)) :
    ∀ (m : ℕ) (_ : 2 * m ≤ g) (c : Fin m → ℕ), (∀ i, 1 ≤ c i ∧ c i < k) →
      let N : Matrix (Fin 2) (Fin 2) ℝ := ((liftYX k t c * diagSL t : SL(2, ℝ)) : Matrix _ _ _)
      ((∀ i, c i = 1) →
        fermiS N = faceS g t m ∧ fermiU N = faceU k g m ∧ fermiV N = faceV k g m) ∧
      ((∀ i, c i = k - 1) →
        fermiS N = faceS g t m ∧ fermiU N = faceU k g m ∧ fermiV N = -faceV k g m) ∧
      (¬((∀ i, c i = 1) ∨ (∀ i, c i = k - 1)) →
        faceS g t m < fermiS N ∧
          (2 * m < g → fermiPsiOf (fermiS N) (fermiU N) <
            fermiPsiOf (faceS g t m) (faceU k g m))) := by
  intro m; induction m with
  | zero =>
    intro _ c _
    have hN : ((liftYX k t c * diagSL t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        (diagSL t : Matrix (Fin 2) (Fin 2) ℝ) := by simp [liftYX]
    have hfd := fermi_diagSL t; have hfz := face_zero hk hg ht
    exact ⟨fun _ ↦ by
        rw [hN, hfd.1, hfd.2.1, hfd.2.2, hfz.1, hfz.2.1, hfz.2.2]; exact ⟨rfl, rfl, rfl⟩,
      fun _ ↦ by rw [hN, hfd.1, hfd.2.1, hfd.2.2, hfz.1, hfz.2.1, hfz.2.2]; simp,
      fun hne ↦ absurd (Or.inl fun i ↦ Fin.elim0 i) hne⟩
  | succ m ih =>
    intro hmg c hc
    let c' : Fin m → ℕ := fun i ↦ c i.castSucc; let cLast : ℕ := c (Fin.last m)
    have hcLast := hc (Fin.last m); have hm_lt : 2 * m < g := by omega
    have ih_m := ih (by omega) c' (fun i ↦ hc i.castSucc)
    set N₀_sl : SL(2, ℝ) := liftYX k t c' * diagSL t
    set N₀ : Matrix (Fin 2) (Fin 2) ℝ := (N₀_sl : Matrix (Fin 2) (Fin 2) ℝ)
    set φ : ℝ := (cLast : ℝ) * π / k
    set N₁_sl : SL(2, ℝ) := liftYX k t c * diagSL t
    set N₁ : Matrix (Fin 2) (Fin 2) ℝ := (N₁_sl : Matrix (Fin 2) (Fin 2) ℝ)
    have hN₁_eq : N₁_sl = N₀_sl * rotation (φ + π / 2) * diagSL (2 * t) := by
      simp only [N₁_sl, N₀_sl, φ, cLast, c', liftYX_succ]; exact step_mul_diagSL _ _ _
    set U₀' : ℝ := -fermiU N₀ * Real.cos (2 * φ) + fermiV N₀ * Real.sin (2 * φ)
    set V₀' : ℝ := -fermiU N₀ * Real.sin (2 * φ) - fermiV N₀ * Real.cos (2 * φ)
    have hstepN : fermiS N₁ = fermiS N₀ * Real.cosh (2 * t) + U₀' * Real.sinh (2 * t) ∧
        fermiU N₁ = fermiS N₀ * Real.sinh (2 * t) + U₀' * Real.cosh (2 * t) ∧ fermiV N₁ = V₀' := by
      change fermiS (N₁_sl : Matrix _ _ _) = _ ∧ fermiU (N₁_sl : Matrix _ _ _) = _ ∧
        fermiV (N₁_sl : Matrix _ _ _) = _
      rw [hN₁_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      have hd := fermi_mul_diagSL
        ((N₀_sl : Matrix _ _ _) * (rotation (φ + π / 2) : Matrix _ _ _)) (2 * t)
      have hr := fermiUV_mul_rot_add_pi_div_two (N₀_sl : Matrix _ _ _) φ
      exact ⟨by rw [hd.1, fermiS_mul_rotation, hr.1], by rw [hd.2.1, fermiS_mul_rotation, hr.1],
        by rw [hd.2.2, hr.2]⟩
    refine ⟨fun hall ↦ ?_, fun hall ↦ ?_, fun hne ↦ ?_⟩
    · have h0 := ih_m.1 (fun i ↦ hall i.castSucc)
      have hφ1 : φ = π / k := by simp [φ, cLast, hall (Fin.last m)]
      rw [hstepN.1, hstepN.2.1, hstepN.2.2]; simp only [U₀', V₀', h0.1, h0.2.1, h0.2.2, hφ1]
      exact face_step_one hk hg ht m
    · have h0 := ih_m.2.1 (fun i ↦ hall i.castSucc)
      have hφp : φ = ((k - 1 : ℕ) : ℝ) * π / k := by simp [φ, cLast, hall (Fin.last m)]
      rw [hstepN.1, hstepN.2.1, hstepN.2.2]; simp only [U₀', V₀', h0.1, h0.2.1, h0.2.2, hφp]
      exact face_step_pred hk hg ht m
    · set δ : ℝ := π - 2 * (π / k)
      set h₁ := Real.arsinh (fermiS N₀); set h₂ := Real.arsinh (faceS g t m)
      set ψ₁ := fermiPsiOf (fermiS N₀) (fermiU N₀)
      set ψ₂ := fermiPsiOf (faceS g t m) (faceU k g m)
      set φ₁ := fermiPsiOf (fermiS N₀) U₀'; set φ₂ := ψ₂ + δ
      have hfb := facePsi_add_delta_bounds hk hg ht hmg
      have hsq0 := fermi_sq_identity_sl N₀_sl
      have hsq0' : U₀' ^ 2 + V₀' ^ 2 = 1 + fermiS N₀ ^ 2 := by
        simp only [U₀', V₀']
        linear_combination (fermiU N₀ ^ 2 + fermiV N₀ ^ 2) * Real.cos_sq_add_sin_sq (2 * φ) + hsq0
      have hsqf' : (-faceU k g m * Real.cos (2 * (π / k)) +
            faceV k g m * Real.sin (2 * (π / k))) ^ 2 +
          (-faceU k g m * Real.sin (2 * (π / k)) - faceV k g m * Real.cos (2 * (π / k))) ^ 2 =
          1 + faceS g t m ^ 2 := by
        linear_combination (faceU k g m ^ 2 + faceV k g m ^ 2) *
          Real.cos_sq_add_sin_sq (2 * (π / k)) + face_sq_identity hk hg ht m
      have h2φ := two_phi_sub_pi_bounds hk hcLast.1 hcLast.2
      have hC1 : Real.cosh h₁ * Real.cos φ₁ = U₀' := cosh_arsinh_mul_cos_psi hsq0'
      have hC2 : Real.cosh h₂ * Real.cos φ₂ =
          -faceU k g m * Real.cos (2 * (π / k)) + faceV k g m * Real.sin (2 * (π / k)) := by
        rw [show φ₂ = _ from hfb.2.1.symm]; exact cosh_arsinh_mul_cos_psi hsqf'
      have hcomp : h₂ ≤ h₁ ∧ φ₁ < φ₂ := by
        by_cases h1' : ∀ i, c' i = 1
        · have h0 := ih_m.1 h1'
          have hψ_eq : ψ₁ = ψ₂ := by simp only [ψ₁, ψ₂, h0.1, h0.2.1]
          have hrot := fermiPsi_rotation_bound hsq0 h2φ.1
            (show fermiPsiOf (fermiS N₀) (fermiU N₀) + δ ≤ π by
              change ψ₁ + δ ≤ π; rw [hψ_eq]; exact hfb.1)
          have hcl_ne1 : cLast ≠ 1 := fun h1 ↦ hne (Or.inl (Fin.lastCases h1 h1'))
          refine ⟨by simp [h₁, h₂, h0.1], ?_⟩
          change fermiPsiOf (fermiS N₀) U₀' < ψ₂ + δ; rw [hrot.1, ← hψ_eq]
          change |ψ₁ + (if 0 ≤ fermiV N₀ then (1 : ℝ) else -1) * (2 * φ - π)| < ψ₁ + δ
          by_cases hm0 : m = 0
          · subst hm0
            have hcl_nep : cLast ≠ k - 1 :=
              fun hp ↦ hne (Or.inr (Fin.lastCases hp fun j ↦ Fin.elim0 j))
            have hψ0 : ψ₁ = 0 := by
              rw [hψ_eq]; simp only [ψ₂, fermiPsiOf, (face_zero hk hg ht).1,
                (face_zero hk hg ht).2.1]
              rw [show 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 by
                  linarith [Real.cosh_sq_sub_sinh_sq t],
                Real.sqrt_sq (Real.cosh_pos t).le, div_self (Real.cosh_pos t).ne', Real.arccos_one]
            have hlt : |2 * φ - π| < δ :=
              abs_lt.mpr ⟨by linarith [h2φ.2.1 hcl_ne1], h2φ.2.2 hcl_nep⟩
            rw [hψ0, zero_add, zero_add, abs_mul]
            by_cases hV0 : 0 ≤ fermiV N₀ <;> simpa [hV0] using hlt
          · have hV_neg : fermiV N₀ < 0 := by rw [h0.2.2]; exact faceV_neg hk hg (by omega) hm_lt
            have hψ_pos := psi_pos_of_V_ne_zero hsq0 hV_neg.ne
            simp only [not_le.mpr hV_neg, ↓reduceIte, neg_one_mul]
            exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2φ.1).2], by linarith [h2φ.2.1 hcl_ne1]⟩
        · by_cases h2' : ∀ i, c' i = k - 1
          · have h0 := ih_m.2.1 h2'
            have hψ_eq : ψ₁ = ψ₂ := by simp only [ψ₁, ψ₂, h0.1, h0.2.1]
            have hrot := fermiPsi_rotation_bound hsq0 h2φ.1
              (show fermiPsiOf (fermiS N₀) (fermiU N₀) + δ ≤ π by
                change ψ₁ + δ ≤ π; rw [hψ_eq]; exact hfb.1)
            have hcl_nep : cLast ≠ k - 1 := fun hp ↦ hne (Or.inr (Fin.lastCases hp h2'))
            have hm1 : 1 ≤ m :=
              Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact h1' (fun i ↦ Fin.elim0 i)
            have hV_pos : 0 < fermiV N₀ := by rw [h0.2.2]; linarith [faceV_neg hk hg hm1 hm_lt]
            have hψ_pos := psi_pos_of_V_ne_zero hsq0 hV_pos.ne'
            refine ⟨by simp [h₁, h₂, h0.1], ?_⟩
            change fermiPsiOf (fermiS N₀) U₀' < ψ₂ + δ; rw [hrot.1, ← hψ_eq]
            change |ψ₁ + (if 0 ≤ fermiV N₀ then (1 : ℝ) else -1) * (2 * φ - π)| < ψ₁ + δ
            simp only [hV_pos.le, ↓reduceIte, one_mul]
            exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2φ.1).1], by linarith [h2φ.2.2 hcl_nep]⟩
          · have h0 := ih_m.2.2 (by tauto); have hψ_lt := h0.2 hm_lt
            have hrot := fermiPsi_rotation_bound hsq0 h2φ.1 (by linarith [hfb.1])
            exact ⟨(Real.arsinh_lt_arsinh.mpr h0.1).le, lt_of_le_of_lt hrot.2 (by linarith)⟩
      have h2t : 0 < 2 * t := (by linarith); have hφ₁_nn : 0 ≤ φ₁ := Real.arccos_nonneg _
      have hh₂_nn : 0 ≤ h₂ :=
        Real.arsinh_zero ▸ Real.arsinh_le_arsinh.mpr (faceS_pos hg ht_pos (by omega)).le
      have hS₁c : fermiS N₁ = Real.sinh h₁ * Real.cosh (2 * t) +
          Real.cosh h₁ * Real.sinh (2 * t) * Real.cos φ₁ := by
        rw [hstepN.1, Real.sinh_arsinh, mul_right_comm, hC1]
      have hS₂c : faceS g t (m + 1) = Real.sinh h₂ * Real.cosh (2 * t) +
          Real.cosh h₂ * Real.sinh (2 * t) * Real.cos φ₂ := by
        rw [← (face_step_one hk hg ht m).1, Real.sinh_arsinh, mul_right_comm, hC2]
      refine ⟨?_, fun hlt_g ↦ ?_⟩
      · rw [hS₁c, hS₂c]
        rcases eq_or_lt_of_le hcomp.1 with hh_eq | hh_lt
        · rw [← hh_eq]; exact stepS_mono_phi h2t hφ₁_nn hcomp.2 hfb.1
        · exact (stepS_mono_h h2t hh_lt hh₂_nn).trans (stepS_mono_phi h2t hφ₁_nn hcomp.2 hfb.1)
      · have hφ₂_lt := hfb.2.2 hlt_g; have hφ₂_pos : 0 < φ₂ := lt_of_le_of_lt hφ₁_nn hcomp.2
        rw [hS₁c, hS₂c,
          show fermiU N₁ = Real.sinh h₁ * Real.sinh (2 * t) +
            Real.cosh h₁ * Real.cosh (2 * t) * Real.cos φ₁ by
            rw [hstepN.2.1, Real.sinh_arsinh, mul_right_comm, hC1],
          show faceU k g (m + 1) = Real.sinh h₂ * Real.sinh (2 * t) +
            Real.cosh h₂ * Real.cosh (2 * t) * Real.cos φ₂ by
            rw [← (face_step_one hk hg ht m).2.1, Real.sinh_arsinh, mul_right_comm, hC2]]
        rcases eq_or_lt_of_le hcomp.1 with hh_eq | hh_lt
        · rw [← hh_eq]; exact stepPsi_mono_phi h2t hφ₁_nn hcomp.2 hφ₂_lt
        · exact (stepPsi_mono_phi h2t hφ₁_nn hcomp.2 hφ₂_lt).trans
            (stepPsi_mono_h h2t hh_lt hφ₂_pos hφ₂_lt)

private lemma liftYX_fermiS_ge {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht_pos : 0 < t) (ht : Real.cosh t = Real.cos (π / g) / Real.sin (π / k))
    {m : ℕ} (hmg : 2 * m ≤ g) (c : Fin m → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i < k) :
    faceS g t m ≤ fermiS ((liftYX k t c * diagSL t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hb := liftYX_fermi_bounds hk hg ht_pos ht m hmg c hc
  by_cases h1 : ∀ i, c i = 1; · exact (hb.1 h1).1.ge
  · by_cases h2 : ∀ i, c i = k - 1; · exact (hb.2.1 h2).1.ge
    · exact (hb.2.2 (by tauto)).1.le

private lemma pslRep_wordYX {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) {t : ℝ}
    (ht : Real.cosh t * (Real.sin (π / (2 : ℕ)) * Real.sin (π / k)) =
      Real.cos (π / (2 : ℕ)) * Real.cos (π / k) + Real.cos (π / g)) {m : ℕ} (c : Fin m → ℕ) :
    pslRep (a := 2) (b := k) (c := g) t le_rfl (by omega) (by omega) ht
        (List.ofFn fun i : Fin m ↦ y 2 k g ^ c i * x 2 k g).prod = (liftYX k t c : PSL(2, ℝ)) := by
  have hterm : ∀ b : ℕ,
      pslRep (a := 2) (b := k) (c := g) t le_rfl (by omega) (by omega) ht (y 2 k g ^ b * x 2 k g) =
      ((conjRotation (b * π / k) t * rotation (π / 2) : SL(2, ℝ)) : PSL(2, ℝ)) := fun b ↦ by
    rw [map_mul, map_pow, pslRep_y, pslRep_x, conjRotation_zero_right, Nat.cast_ofNat,
      ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, conjRotation_pow]; congr 3; ring
  have hlist : ∀ l : List (SL(2, ℝ)), (l.map fun A : SL(2, ℝ) ↦ (A : PSL(2, ℝ))).prod =
      (l.prod : PSL(2, ℝ)) := fun l ↦ by
    induction l with | nil => rfl | cons A As ih => simp [ih, QuotientGroup.mk_mul]
  rw [map_list_prod, List.map_ofFn, liftYX, ← hlist, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ hterm (c i)))

private lemma x_hyperbolic_ne_one {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hkg : ¬(k = 3 ∧ g = 6)) : x 2 k g ≠ 1 := fun hx ↦ by
  rcases hyp_param_exists hk hg hkg with ⟨t, _, _, ht⟩
  have h := congrArg (pslRep (a := 2) (b := k) (c := g) t le_rfl (by omega) (by omega) ht) hx
  rw [pslRep_x, conjRotation_zero_right, map_one, show (1 : PSL(2, ℝ)) = ((1 : SL(2, ℝ)) :
      PSL(2, ℝ)) from rfl, Nat.cast_ofNat, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
  rcases h with h' | h' <;>
    exact absurd (congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h')
      (by simp [coe_rotation])

private theorem short_alternating_word_hyperbolic {k g L : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hkg : ¬(k = 3 ∧ g = 6)) (hL1 : 1 ≤ L) (hLg : L ≤ g) (a : Fin L → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i < k)
    (hw : (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ a i).prod = 1) :
    L = g ∧ ((∀ i, a i = 1) ∨ (∀ i, a i = k - 1)) := by
  rcases hyp_param_exists hk hg hkg with ⟨t, ht_pos, ht_cosh, ht_eq⟩
  let ρ := pslRep (a := 2) (b := k) (c := g) t le_rfl (by omega) (by omega) ht_eq
  have hfb : ∀ (b : Fin L → ℕ), (∀ i, 1 ≤ b i ∧ b i < k) →
      (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ b i).prod = 1 → ∀ (m : ℕ) (_ : m < L),
        fermiS ((liftYX k t (fun i : Fin m ↦ b ⟨i.val, by omega⟩) * diagSL t : SL(2, ℝ)) :
            Matrix _ _ _) +
          fermiS ((liftYX k t (fun j : Fin (L - 1 - m) ↦ k - b ⟨L - 1 - j.val, by omega⟩) *
              diagSL t : SL(2, ℝ)) : Matrix _ _ _) = 0 := fun b hb hwb m hm ↦ by
    have hρ := congrArg ρ (wordYX_split_eq hm b (fun i ↦ (hb i).2.le)
      ((prod_ofFn_xy_eq_one_iff_yx b).mp hwb))
    rw [pslRep_wordYX hk hg ht_eq, map_mul, map_mul, pslRep_x, conjRotation_zero_right,
      Nat.cast_ofNat, pslRep_wordYX hk hg ht_eq, map_pow, pslRep_y, ← QuotientGroup.mk_pow,
      conjRotation_pow] at hρ
    have hρ' := congrArg (· * (diagSL t : PSL(2, ℝ))) hρ
    simp only [← QuotientGroup.mk_mul] at hρ'
    set R := liftYX k t (fun j : Fin (L - 1 - m) ↦ k - b ⟨L - 1 - j.val, by omega⟩)
    set θ := ((k - b ⟨m, hm⟩ : ℕ) : ℝ) * (π / k)
    have hrhs : rotation (π / 2) * R * conjRotation θ t * diagSL t =
        rotation (π / 2) * (R * diagSL t) * rotation θ := by
      rw [mul_assoc _ (conjRotation _ _), conjRotation_mul_diagSL]; group
    rw [hrhs, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at hρ'
    have hfermiB : fermiS ((rotation (π / 2) * (R * diagSL t) * rotation θ : SL(2, ℝ)) :
        Matrix _ _ _) = -fermiS ((R * diagSL t : SL(2, ℝ)) : Matrix _ _ _) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        fermiS_mul_rotation, fermiS_rot_pi_div_two_mul]
    rcases hρ' with h | h <;> have hS := congrArg (fun M : SL(2, ℝ) ↦ fermiS (M : Matrix _ _ _)) h
    · rw [hfermiB] at hS; linarith
    · rw [hfermiB, Matrix.SpecialLinearGroup.coe_neg, fermiS_neg] at hS; linarith
  have hLg_eq : L = g := by
    by_contra hne; set m : ℕ := (L - 1) / 2
    have := hfb a ha hw m (by omega)
    have := liftYX_fermiS_ge hk hg ht_pos ht_cosh (m := m) (by omega)
      (fun i : Fin m ↦ a ⟨i.val, by omega⟩) (fun i ↦ ha _)
    have := liftYX_fermiS_ge hk hg ht_pos ht_cosh (m := L - 1 - m) (by omega)
      (fun j : Fin (L - 1 - m) ↦ k - a ⟨L - 1 - j.val, by omega⟩)
      (fun j ↦ by have := ha ⟨L - 1 - j.val, by omega⟩; omega)
    linarith [faceS_pos hg ht_pos (m := m) (by omega),
      faceS_nonneg hg ht_pos (m := L - 1 - m) (by omega)]
  subst hLg_eq; refine ⟨rfl, ?_⟩
  let idx : ℕ → Fin L := fun n ↦ ⟨n % L, Nat.mod_lt _ (by omega)⟩
  have hprefix : ∀ (b : Fin L → ℕ), (∀ i, 1 ≤ b i ∧ b i < k) →
      (List.ofFn fun i : Fin L ↦ x 2 k L * y 2 k L ^ b i).prod = 1 →
      (∀ i : Fin (L / 2), b ⟨i.val, by omega⟩ = 1) ∨
        (∀ i : Fin (L / 2), b ⟨i.val, by omega⟩ = k - 1) := fun b hb hwb ↦ by
    set m : ℕ := L / 2; have := hfb b hb hwb m (by omega)
    have hb1 := liftYX_fermi_bounds hk hg ht_pos ht_cosh m (by omega)
      (fun i : Fin m ↦ b ⟨i.val, by omega⟩) (fun i ↦ hb _)
    have := liftYX_fermiS_ge hk hg ht_pos ht_cosh (m := L - 1 - m) (by omega)
      (fun j : Fin (L - 1 - m) ↦ k - b ⟨L - 1 - j.val, by omega⟩)
      (fun j ↦ by have := hb ⟨L - 1 - j.val, by omega⟩; omega)
    have := faceS_add_compl (g := L) (m := m) (n := L - 1 - m) t (by omega) (by omega)
    by_contra hne; linarith [(hb1.2.2 hne).1]
  have hadj : ∀ s : ℕ, (a (idx s) = 1 ∨ a (idx s) = k - 1) ∧ a (idx s) = a (idx (s + 1)) :=
    fun s ↦ by
      let b : Fin L → ℕ := fun i ↦ a (idx (i.val + s))
      have hwb := prod_ofFn_cyclic_shift (by omega) (fun i : Fin L ↦ x 2 k L * y 2 k L ^ a i) hw s
      have hp : ∀ v : ℕ, (∀ i : Fin (L / 2), b ⟨i.val, by omega⟩ = v) →
          a (idx s) = v ∧ a (idx s) = a (idx (s + 1)) := fun v hv ↦ by
        have h0 := hv ⟨0, by omega⟩; have h1' := hv ⟨1, by omega⟩
        simp only [b, zero_add] at h0; simp only [b, Nat.add_comm 1 s] at h1'
        exact ⟨h0, h0.trans h1'.symm⟩
      rcases hprefix b (fun i ↦ ha _) hwb with h1 | h2
      · exact ⟨Or.inl (hp 1 h1).1, (hp 1 h1).2⟩
      · exact ⟨Or.inr (hp (k - 1) h2).1, (hp (k - 1) h2).2⟩
  have hconst : ∀ n : ℕ, a (idx n) = a (idx 0) := fun n ↦ by
    induction n with | zero => rfl | succ n ih => exact (hadj n).2.symm.trans ih
  have ha_eq : ∀ i : Fin L, a i = a (idx 0) := fun i ↦ by
    simpa [idx, Nat.mod_eq_of_lt i.isLt] using hconst i.val
  rcases (hadj 0).1 with h | h
  · exact Or.inl fun i ↦ (ha_eq i).trans h
  · exact Or.inr fun i ↦ (ha_eq i).trans h

/-! ### Main public theorems -/

/-- In the triangle group `Δ(2, k, g)` with `k ≥ 3` and `g ≥ 6`, an alternating product
`x * y ^ a₀ * x * y ^ a₁ * ⋯ * x * y ^ a_{L - 1}` of length `1 ≤ L ≤ g` with `1 ≤ aᵢ < k` equals
`1` if and only if `L = g` and either all `aᵢ = 1` or all `aᵢ = k - 1` (corresponding to the two
facial `g`-cycles sharing the base edge). -/
theorem short_alternating_word_eq_one_iff {k g L : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g)
    (hL1 : 1 ≤ L) (hLg : L ≤ g) (a : Fin L → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i < k) :
    (List.ofFn fun i : Fin L ↦ x 2 k g * y 2 k g ^ a i).prod = 1 ↔
      L = g ∧ ((∀ i, a i = 1) ∨ (∀ i, a i = k - 1)) := by
  constructor
  · intro hw
    by_cases hkg : k = 3 ∧ g = 6
    · rcases hkg with ⟨rfl, rfl⟩; exact short_alternating_word_two_three_six hL1 hLg a ha hw
    · exact short_alternating_word_hyperbolic hk hg hkg hL1 hLg a ha hw
  · rintro ⟨rfl, h1 | hk1⟩
    · simp only [h1]; exact facial_word_one_prod
    · simp only [hk1]; exact facial_word_pred_prod (by omega)

/-- In the triangle group `Δ(2, k, g)` with `k ≥ 3` and `g ≥ 6`, no element of the form
`x * y ^ a` is trivial. -/
theorem x_mul_y_pow_ne_one {k g : ℕ} (hk : 3 ≤ k) (hg : 6 ≤ g) (a : ℕ) :
    x 2 k g * y 2 k g ^ a ≠ 1 := fun h ↦ by
  rw [show y 2 k g ^ a = y 2 k g ^ (a % k) by
    conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul, y_pow, one_pow, one_mul]] at h
  by_cases hr : a % k = 0
  · rw [hr, pow_zero, mul_one] at h
    by_cases hkg : k = 3 ∧ g = 6
    · rcases hkg with ⟨rfl, rfl⟩; exact x_two_three_six_ne_one h
    · exact x_hyperbolic_ne_one hk hg hkg h
  · have := (short_alternating_word_eq_one_iff hk hg (le_refl 1) (by omega)
      (fun _ : Fin 1 ↦ a % k) (fun _ ↦ ⟨by omega, Nat.mod_lt a (by omega)⟩)).mp (by simpa using h)
    omega

end PaperLib.TriangleGroup
