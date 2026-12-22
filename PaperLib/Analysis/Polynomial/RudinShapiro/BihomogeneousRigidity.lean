module

public import PaperLib.Analysis.Polynomial.RudinShapiro.HomogeneousRigidity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Bihomogeneous Functional Equation Rigidity and Contraction Iterate Convergence

This module establishes the skew-diagonal kernel factorization and spectral rigidity of the
bihomogeneous Rudin–Shapiro functional equation together with iterate convergence for linear
contractions on finite-dimensional complex inner product spaces:

1. **Bihomogeneous forms and canonical invariant vector**: defines `Polynomial.evalBihomog` and
   `Polynomial.bihomogInvVec` representing `(u * u' + v * v') ^ a`, with linearity and
   coefficient-uniqueness lemmas (`Polynomial.evalBihomog_eq_zero_iff`).
2. **Skew-diagonal kernel and bihomogeneous rigidity**: proves boundary vanishing
   (`Polynomial.evalBihomog_zero_left_eq_zero_of_diag_eq_zero`,
   `Polynomial.evalBihomog_zero_right_eq_zero_of_diag_eq_zero`), alternating diagonal
   factorization through `u * u' + v * v'` (`Polynomial.exists_bihomog_factor_of_diag_eq_zero`),
   off-diagonal vanishing (`Polynomial.bihomog_functionalEq_eq_zero_of_ne`), diagonal rigidity
   (`Polynomial.bihomog_functionalEq_diag`), and invariance of `Polynomial.bihomogInvVec`
   (`Polynomial.bihomogInvVec_satisfies_functionalEq`) under standard Lean axioms.
3. **Finite-dimensional Hilbert contraction convergence**: proves
   `LinearMap.tendsto_iterate_contraction_zero` for universe-polymorphic finite-dimensional
   complex inner product spaces without unimodular eigenvalues, accompanied by positive and
   negative sharpness witnesses (`LinearMap.tendsto_iterate_half_id_zero`,
   `LinearMap.not_tendsto_iterate_id_zero`).

## Main declarations

- `Polynomial.evalBihomog`, `Polynomial.evalBihomog_def`, `Polynomial.evalBihomog_zero`,
  `Polynomial.evalBihomog_add`, `Polynomial.evalBihomog_sub`, `Polynomial.evalBihomog_smul`,
  `Polynomial.evalBihomog_eq_zero_iff`.
- `Polynomial.bihomogInvVec`, `Polynomial.bihomogInvVec_def`, `Polynomial.bihomogInvVec_apply`,
  `Polynomial.evalBihomog_bihomogInvVec`.
- `Polynomial.evalBihomog_zero_left_eq_zero_of_diag_eq_zero`,
  `Polynomial.evalBihomog_zero_right_eq_zero_of_diag_eq_zero`,
  `Polynomial.exists_bihomog_factor_of_diag_eq_zero`.
- `Polynomial.bihomog_functionalEq_eq_zero_of_ne`, `Polynomial.bihomog_functionalEq_diag`,
  `Polynomial.bihomogInvVec_satisfies_functionalEq`.
- `LinearMap.tendsto_iterate_contraction_zero`, `LinearMap.tendsto_iterate_half_id_zero`,
  `LinearMap.not_tendsto_iterate_id_zero`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

/-! ### Bihomogeneous diagonal kernel and functional equation rigidity -/

namespace Polynomial

/-- Evaluates the bihomogeneous polynomial of bidegree `(a, b)` with coefficient table
`H : Fin (a + 1) × Fin (b + 1) → ℂ` at `(u, v, u', v')`, namely
`∑ i, ∑ j, H (i, j) * u ^ i.1 * v ^ (a - i.1) * u' ^ j.1 * v' ^ (b - j.1)`. -/
def evalBihomog (a b : ℕ) (H : Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) : ℂ :=
  ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
    H (i, j) * u ^ i.val * v ^ (a - i.val) * u' ^ j.val * v' ^ (b - j.val)

/-- Definitional expansion of `Polynomial.evalBihomog`. -/
theorem evalBihomog_def (a b : ℕ) (H : Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) :
    evalBihomog a b H u v u' v' =
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
        H (i, j) * u ^ i.val * v ^ (a - i.val) * u' ^ j.val * v' ^ (b - j.val) := by rfl

@[simp, grind =]
theorem evalBihomog_zero (a b : ℕ) (u v u' v' : ℂ) : evalBihomog a b 0 u v u' v' = 0 := by
  simp [evalBihomog_def]

@[simp, grind =]
theorem evalBihomog_add (a b : ℕ) (H K : Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) :
    evalBihomog a b (H + K) u v u' v' =
      evalBihomog a b H u v u' v' + evalBihomog a b K u v u' v' := by
  simp only [evalBihomog_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem evalBihomog_sub (a b : ℕ) (H K : Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) :
    evalBihomog a b (H - K) u v u' v' =
      evalBihomog a b H u v u' v' - evalBihomog a b K u v u' v' := by
  simp only [evalBihomog_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem evalBihomog_smul (a b : ℕ) (c : ℂ) (H : Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) :
    evalBihomog a b (c • H) u v u' v' = c * evalBihomog a b H u v u' v' := by
  simp only [evalBihomog_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma evalBihomog_scale_right (a b : ℕ) (H : Fin (a + 1) × Fin (b + 1) → ℂ)
    (c u v u' v' : ℂ) :
    evalBihomog a b H u v (c * u') (c * v') = c ^ b * evalBihomog a b H u v u' v' := by
  rw [evalBihomog_def, evalBihomog_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, mul_pow, show c ^ b = c ^ j.val * c ^ (b - j.val) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)]]; ring

private lemma neg_one_zpow_shift {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) (k : ℤ) :
    (-1 : ℂ) ^ n * ζ ^ (2 * (n : ℤ)) * (ζ ^ k * ((-ζ⁻¹) ^ n)) = ζ ^ (k + (n : ℤ)) := by
  rw [neg_eq_neg_one_mul ζ⁻¹, mul_pow, inv_pow, ← zpow_natCast ζ, ← zpow_neg]
  calc (-1 : ℂ) ^ n * ζ ^ (2 * (n : ℤ)) * (ζ ^ k * ((-1 : ℂ) ^ n * ζ ^ (-(n : ℤ))))
      = ((-1 : ℂ) * (-1 : ℂ)) ^ n * (ζ ^ (2 * (n : ℤ)) * ζ ^ k * ζ ^ (-(n : ℤ))) := by
        rw [mul_pow]; ring
    _ = ζ ^ (k + (n : ℤ)) := by
        rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]; norm_num; congr 1; omega

/-- A bihomogeneous polynomial of bidegree `(a, b)` over `ℂ` vanishes identically if and only if
its coefficient table is zero. -/
theorem evalBihomog_eq_zero_iff {a b : ℕ} {H : Fin (a + 1) × Fin (b + 1) → ℂ} :
    (∀ u v u' v' : ℂ, evalBihomog a b H u v u' v' = 0) ↔ H = 0 := by
  refine ⟨fun h ↦ ?_, fun h u v u' v' ↦ by rw [h, evalBihomog_zero]⟩
  have houter : ∀ u' v' : ℂ,
      (fun i : Fin (a + 1) ↦ evalHomog b (fun j ↦ H (i, j)) v' u') = 0 := fun u' v' ↦
    evalHomog_eq_zero_iff.mp fun v u ↦ by
      rw [← h u v u' v', evalHomog_def, evalBihomog_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalHomog_def, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  ext ⟨i, j⟩
  exact congrFun (evalHomog_eq_zero_iff.mp fun v' u' ↦ congrFun (houter u' v') i) j

/-- The canonical invariant bihomogeneous coefficient vector of bidegree `(a, a)`, representing
the polynomial `(u * u' + v * v') ^ a`. -/
def bihomogInvVec (a : ℕ) : Fin (a + 1) × Fin (a + 1) → ℂ :=
  fun p ↦ if p.1 = p.2 then (a.choose p.1.val : ℂ) else 0

/-- Definitional expansion of `Polynomial.bihomogInvVec`. -/
theorem bihomogInvVec_def (a : ℕ) :
    bihomogInvVec a = fun p ↦ if p.1 = p.2 then (a.choose p.1.val : ℂ) else 0 := by rfl

@[simp, grind =]
theorem bihomogInvVec_apply (a : ℕ) (p : Fin (a + 1) × Fin (a + 1)) :
    bihomogInvVec a p = if p.1 = p.2 then (a.choose p.1.val : ℂ) else 0 := by rfl

/-- Evaluating `Polynomial.bihomogInvVec a` yields `(u * u' + v * v') ^ a`. -/
@[simp, grind =]
theorem evalBihomog_bihomogInvVec (a : ℕ) (u v u' v' : ℂ) :
    evalBihomog a a (bihomogInvVec a) u v u' v' = (u * u' + v * v') ^ a := by
  rw [evalBihomog_def, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp only [bihomogInvVec_apply, ↓reduceIte, mul_pow]; ring

private def bihomogDiagVec (a b : ℕ) (H : Fin (a + 1) × Fin (b + 1) → ℂ) :
    Fin (a + b + 1) → ℂ :=
  fun r ↦ ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
    if a - i.val + j.val = r.val then (-1 : ℂ) ^ j.val * H (i, j) else 0

private lemma evalHomog_bihomogDiagVec (a b : ℕ) (H : Fin (a + 1) × Fin (b + 1) → ℂ) (x y : ℂ) :
    evalHomog (a + b) (bihomogDiagVec a b H) x y = evalBihomog a b H x y (-y) x := by
  rw [evalHomog_def, evalBihomog_def]
  simp only [bihomogDiagVec, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : i.val ≤ a := Nat.lt_succ_iff.mp i.isLt; have hj : j.val ≤ b := Nat.lt_succ_iff.mp j.isLt
  let r₀ : Fin (a + b + 1) := ⟨a - i.val + j.val, by omega⟩
  rw [Finset.sum_eq_single r₀
    (fun r _ hne ↦ by simp [show a - i.val + j.val ≠ r.val from fun heq ↦ hne (Fin.ext heq.symm)])
    (fun hr₀ ↦ (hr₀ (Finset.mem_univ r₀)).elim)]
  simp only [r₀, ↓reduceIte]
  rw [show a + b - (a - i.val + j.val) = i.val + (b - j.val) by omega,
    pow_add, pow_add, neg_eq_neg_one_mul, mul_pow]; ring

/-- A bihomogeneous polynomial of bidegree `(0, b)` vanishing along `(x, y, -y, x)` is zero. -/
theorem evalBihomog_zero_left_eq_zero_of_diag_eq_zero {b : ℕ} {H : Fin 1 × Fin (b + 1) → ℂ}
    (hdiag : ∀ x y : ℂ, evalBihomog 0 b H x y (-y) x = 0) : H = 0 := by
  have hhom : (fun j : Fin (b + 1) ↦ (-1 : ℂ) ^ j.val * H (0, j)) = 0 :=
    evalHomog_eq_zero_iff.mp fun x y ↦ by
      rw [← hdiag x y, evalHomog_def, evalBihomog_def, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]; ring
  ext ⟨i, j⟩; rw [Fin.eq_zero i]
  exact (mul_eq_zero.mp (congrFun hhom j)).resolve_left (pow_ne_zero j.val (by norm_num))

/-- A bihomogeneous polynomial of bidegree `(a, 0)` vanishing along `(x, y, -y, x)` is zero. -/
theorem evalBihomog_zero_right_eq_zero_of_diag_eq_zero {a : ℕ} {H : Fin (a + 1) × Fin 1 → ℂ}
    (hdiag : ∀ x y : ℂ, evalBihomog a 0 H x y (-y) x = 0) : H = 0 := by
  have hhom : (fun i : Fin (a + 1) ↦ H (i, 0)) = 0 :=
    evalHomog_eq_zero_iff.mp fun y x ↦ by
      rw [← hdiag x y, evalHomog_def, evalBihomog_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_one]; simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]; ring
  ext ⟨i, j⟩; rw [Fin.eq_zero j]; exact congrFun hhom i

private def bihomogDiagSum {a b : ℕ} (H : Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ)
    (I : Fin (a + 1 + 1)) (J : Fin (b + 1 + 1)) : ℂ :=
  ∑ t ∈ Finset.range (min I.val J.val + 1),
    (-1 : ℂ) ^ t * H (⟨I.val - t, by omega⟩, ⟨J.val - t, by omega⟩)

private lemma bihomogDiagSum_succ_succ {a b : ℕ} (H : Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ)
    (i : Fin (a + 1)) (j : Fin (b + 1)) :
    bihomogDiagSum H i.succ j.succ + bihomogDiagSum H i.castSucc j.castSucc =
      H (i.succ, j.succ) := by
  simp only [bihomogDiagSum, Fin.val_succ, Fin.val_castSucc]
  rw [show min (i.val + 1) (j.val + 1) = min i.val j.val + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul]
  have hshift : ∑ k ∈ Finset.range (min i.val j.val + 1),
      (-1 : ℂ) ^ (k + 1) * H (⟨i.val + 1 - (k + 1), by omega⟩, ⟨j.val + 1 - (k + 1), by omega⟩) =
      -(∑ k ∈ Finset.range (min i.val j.val + 1),
        (-1 : ℂ) ^ k * H (⟨i.val - k, by omega⟩, ⟨j.val - k, by omega⟩)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [pow_succ, Nat.add_sub_add_right]; ring
  have hhead : H (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩) = H (i.succ, j.succ) := by congr 1
  rw [hshift, hhead]; ring

private lemma bihomogDiagSum_eq_zero_of_edge {a b : ℕ}
    {H : Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ}
    (hdiag : ∀ x y : ℂ, evalBihomog (a + 1) (b + 1) H x y (-y) x = 0)
    (I : Fin (a + 1 + 1)) (J : Fin (b + 1 + 1)) (hedge : I.val = a + 1 ∨ J.val = b + 1) :
    bihomogDiagSum H I J = 0 := by
  have hvec : bihomogDiagVec (a + 1) (b + 1) H = 0 :=
    evalHomog_eq_zero_iff.mp fun x y ↦ by rw [evalHomog_bihomogDiagVec]; exact hdiag x y
  let r : Fin (a + 1 + (b + 1) + 1) := ⟨a + 1 - I.val + J.val, by omega⟩
  have hr0 : bihomogDiagVec (a + 1) (b + 1) H r = 0 := congrFun hvec r
  have hmul : (-1 : ℂ) ^ J.val * bihomogDiagSum H I J = 0 := by
    rw [← hr0]; simp only [bihomogDiagVec, bihomogDiagSum, Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun t ↦ (⟨I.val - t, by omega⟩, ⟨J.val - t, by omega⟩))
      (fun p ↦ I.val - p.1.val)
      (fun t ht ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Finset.mem_range] at ht; simp only [r]; omega⟩)
      (fun p hp ↦ by
        have hpeq : a + 1 - p.1.val + p.2.val = a + 1 - I.val + J.val := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; dsimp only; omega)
      (fun p hp ↦ by
        have hpeq : a + 1 - p.1.val + p.2.val = a + 1 - I.val + J.val := (Finset.mem_filter.mp hp).2
        ext <;> simp <;> omega)
      (fun t ht ↦ by
        rw [Finset.mem_range] at ht; rw [← mul_assoc]
        rw [show (-1 : ℂ) ^ J.val * (-1 : ℂ) ^ t = (-1 : ℂ) ^ (J.val - t) by
          rw [show J.val = J.val - t + t by omega, pow_add, mul_assoc, ← mul_pow]; norm_num])
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero J.val (by norm_num))

private lemma evalBihomog_eq_quad_mul_bihomogDiagSum {a b : ℕ}
    {H : Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ}
    (hdiag : ∀ x y : ℂ, evalBihomog (a + 1) (b + 1) H x y (-y) x = 0) (u v u' v' : ℂ) :
    evalBihomog (a + 1) (b + 1) H u v u' v' =
      (u * u' + v * v') *
        evalBihomog a b (fun p ↦ bihomogDiagSum H p.1.castSucc p.2.castSucc) u v u' v' := by
  let Q : Fin (a + 1) × Fin (b + 1) → ℂ := fun p ↦ bihomogDiagSum H p.1.castSucc p.2.castSucc
  let mono : Fin (a + 1 + 1) → Fin (b + 1 + 1) → ℂ := fun I J ↦
    u ^ I.val * v ^ (a + 1 - I.val) * u' ^ J.val * v' ^ (b + 1 - J.val)
  let prev : Fin (a + 1 + 1) → Fin (b + 1 + 1) → ℂ := fun I J ↦
    if 0 < I.val ∧ 0 < J.val then
      bihomogDiagSum H ⟨I.val - 1, by omega⟩ ⟨J.val - 1, by omega⟩ * mono I J else 0
  have hsplit : ∀ I J, H (I, J) * mono I J = bihomogDiagSum H I J * mono I J + prev I J := by
    intro I J
    refine Fin.cases (by simp [prev, bihomogDiagSum]) (fun i ↦ ?_) I
    refine Fin.cases ?_ (fun j ↦ ?_) J
    · have hisucc : (⟨i.val + 1, by omega⟩ : Fin (a + 1 + 1)) = i.succ := rfl
      simp [prev, bihomogDiagSum, hisucc]
    · simp only [prev, Fin.val_succ, Nat.succ_pos, and_self, ↓reduceIte]
      rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1 + 1)) = i.castSucc by ext; simp,
        show (⟨j.val + 1 - 1, by omega⟩ : Fin (b + 1 + 1)) = j.castSucc by ext; simp,
        ← bihomogDiagSum_succ_succ H i j]; ring
  have hS1 : (∑ I, ∑ J, bihomogDiagSum H I J * mono I J) =
      v * v' * evalBihomog a b Q u v u' v' := by
    rw [Fin.sum_univ_castSucc]
    have hIlast : ∑ J, bihomogDiagSum H (Fin.last (a + 1)) J * mono (Fin.last (a + 1)) J = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [bihomogDiagSum_eq_zero_of_edge hdiag _ _ (Or.inl rfl), zero_mul]
    rw [hIlast, add_zero, evalBihomog_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, bihomogDiagSum_eq_zero_of_edge hdiag _ _ (Or.inr rfl), zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Q, mono, Fin.val_castSucc, show a + 1 - i.val = a - i.val + 1 by omega,
      show b + 1 - j.val = b - j.val + 1 by omega, pow_succ]; ring
  have hS2 : (∑ I, ∑ J, prev I J) = u * u' * evalBihomog a b Q u v u' v' := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun _ _ ↦ by simp [prev]), zero_add,
      evalBihomog_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ, show prev i.succ 0 = 0 by simp [prev], zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [prev, Fin.val_succ, Nat.succ_pos, and_self, ↓reduceIte]
    rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin (a + 1 + 1)) = i.castSucc by ext; simp,
      show (⟨j.val + 1 - 1, by omega⟩ : Fin (b + 1 + 1)) = j.castSucc by ext; simp]
    simp only [Q, mono, Fin.val_succ, Nat.add_sub_add_right, pow_succ]; ring
  calc evalBihomog (a + 1) (b + 1) H u v u' v'
      = ∑ I, ∑ J, H (I, J) * mono I J := by
        rw [evalBihomog_def]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by simp only [mono]; ring
    _ = (∑ I, ∑ J, bihomogDiagSum H I J * mono I J) + ∑ I, ∑ J, prev I J := by
        simp_rw [hsplit, Finset.sum_add_distrib]
    _ = (u * u' + v * v') * evalBihomog a b Q u v u' v' := by rw [hS1, hS2]; ring

/-- Diagonal kernel factorization: any bihomogeneous polynomial of bidegree `(a + 1, b + 1)`
vanishing along the skew-diagonal `(u, v, u', v') = (x, y, -y, x)` factors through
`u * u' + v * v'`. -/
theorem exists_bihomog_factor_of_diag_eq_zero {a b : ℕ}
    {H : Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ}
    (hdiag : ∀ x y : ℂ, evalBihomog (a + 1) (b + 1) H x y (-y) x = 0) :
    ∃ Q : Fin (a + 1) × Fin (b + 1) → ℂ, ∀ u v u' v' : ℂ,
      evalBihomog (a + 1) (b + 1) H u v u' v' =
        (u * u' + v * v') * evalBihomog a b Q u v u' v' := by
  exact ⟨fun p ↦ bihomogDiagSum H p.1.castSucc p.2.castSucc,
    evalBihomog_eq_quad_mul_bihomogDiagSum hdiag⟩

private lemma bihomog_diag_eq_zero_of_functionalEq {a b : ℕ} (hab : 1 ≤ a + b)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {s : Finset ℤ}
    {Ψ : ℤ → Fin (a + 1) × Fin (b + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
      lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Ψ ℓ) u v u' v' =
        ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Ψ ℓ)
          ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
          ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) :
    ∀ ℓ ∈ s, ∀ x y : ℂ, evalBihomog a b (Ψ ℓ) x y (-y) x = 0 := by
  let s' : Finset ℤ := s.image (fun ℓ ↦ ℓ + (b : ℤ))
  let f : ℤ → Fin (a + b + 1) → ℂ := fun m ↦ bihomogDiagVec a b (Ψ (m - (b : ℤ)))
  let μ : ℂ := (-1 : ℂ) ^ b * lam
  have hfe_homog : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (x y : ℂ),
      μ * ∑ m ∈ s', ζ ^ (2 * m) * evalHomog (a + b) (f m) x y =
        ∑ m ∈ s', ζ ^ m * evalHomog (a + b) (f m)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ))) := fun ζ hζ x y ↦ by
    let u₀ : ℂ := (x + y) / (√2 : ℂ); let v₀ : ℂ := ζ * ((x - y) / (√2 : ℂ))
    have hmul := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ b * ζ ^ (2 * (b : ℤ)) * z)
      (hfe ζ hζ x y (-y) x)
    have hLHS : (-1 : ℂ) ^ b * ζ ^ (2 * (b : ℤ)) *
          (lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Ψ ℓ) x y (-y) x) =
        μ * ∑ m ∈ s', ζ ^ (2 * m) * evalHomog (a + b) (f m) x y := by
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ by omega)]
      simp only [f, add_sub_cancel_right, evalHomog_bihomogDiagVec]
      rw [show (-1 : ℂ) ^ b * ζ ^ (2 * (b : ℤ)) * (lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) *
            evalBihomog a b (Ψ ℓ) x y (-y) x) = μ * (ζ ^ (2 * (b : ℤ)) *
            ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Ψ ℓ) x y (-y) x) by simp only [μ]; ring,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← mul_assoc, ← zpow_add₀ hζ]; congr 2; ring
    have hRHS : (-1 : ℂ) ^ b * ζ ^ (2 * (b : ℤ)) *
          (∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Ψ ℓ) u₀ v₀
            ((-y + x) / (√2 : ℂ)) (ζ⁻¹ * ((-y - x) / (√2 : ℂ)))) =
        ∑ m ∈ s', ζ ^ m * evalHomog (a + b) (f m) u₀ v₀ := by
      rw [Finset.sum_image (fun _ _ _ _ heq ↦ by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [f, add_sub_cancel_right, evalHomog_bihomogDiagVec]
      have h1 : (-y + x) / (√2 : ℂ) = (-ζ⁻¹) * (-v₀) := by
        simp only [v₀]; field_simp [hζ]; ring
      have h2 : ζ⁻¹ * ((-y - x) / (√2 : ℂ)) = (-ζ⁻¹) * u₀ := by
        simp only [u₀]; field_simp [hζ]; ring
      rw [h1, h2, evalBihomog_scale_right]
      linear_combination evalBihomog a b (Ψ ℓ) u₀ v₀ (-v₀) u₀ * neg_one_zpow_shift hζ b ℓ
    rw [hLHS, hRHS] at hmul; exact hmul
  have hf0 := eq_zero_of_homogFunctionalEq hab (by simp [μ, hlam]) hfe_homog
  intro ℓ hℓ x y
  have hzero : evalHomog (a + b) (f (ℓ + (b : ℤ))) x y = 0 := by
    rw [hf0 _ (Finset.mem_image_of_mem _ hℓ), evalHomog_zero]
  simpa [f, evalHomog_bihomogDiagVec] using hzero

private lemma quad_form_rs_invariant {ζ : ℂ} (hζ : ζ ≠ 0) (u v u' v' : ℂ) :
    ((u + v) / (√2 : ℂ)) * ((u' + v') / (√2 : ℂ)) +
      (ζ * ((u - v) / (√2 : ℂ))) * (ζ⁻¹ * ((u' - v') / (√2 : ℂ))) =
    u * u' + v * v' := by
  have hsq : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (√2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc ((u + v) / (√2 : ℂ)) * ((u' + v') / (√2 : ℂ)) +
        (ζ * ((u - v) / (√2 : ℂ))) * (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))
      = ((u + v) * (u' + v') + (ζ * ζ⁻¹) * ((u - v) * (u' - v'))) /
          ((√2 : ℂ) * (√2 : ℂ)) := by field_simp [hsqrt_ne]
    _ = ((u + v) * (u' + v') + (u - v) * (u' - v')) / 2 := by
          rw [mul_inv_cancel₀ hζ, one_mul, hsq]
    _ = u * u' + v * v' := by ring

private lemma bihomog_functionalEq_step {a b : ℕ} {lam : ℂ} (hlam : ‖lam‖ = 1)
    {s : Finset ℤ} {Ψ : ℤ → Fin (a + 1 + 1) × Fin (b + 1 + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
      lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog (a + 1) (b + 1) (Ψ ℓ) u v u' v' =
        ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog (a + 1) (b + 1) (Ψ ℓ)
          ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
          ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) :
    ∃ Q : ℤ → Fin (a + 1) × Fin (b + 1) → ℂ,
      (∀ ℓ ∈ s, ∀ u v u' v' : ℂ,
        evalBihomog (a + 1) (b + 1) (Ψ ℓ) u v u' v' =
          (u * u' + v * v') * evalBihomog a b (Q ℓ) u v u' v') ∧
      (∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
        lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Q ℓ) u v u' v' =
          ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Q ℓ)
            ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
            ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) := by
  have hdiag := bihomog_diag_eq_zero_of_functionalEq (by omega) hlam hfe
  let Q : ℤ → Fin (a + 1) × Fin (b + 1) → ℂ :=
    fun ℓ p ↦ bihomogDiagSum (Ψ ℓ) p.1.castSucc p.2.castSucc
  have hfact : ∀ ℓ ∈ s, ∀ u v u' v' : ℂ,
      evalBihomog (a + 1) (b + 1) (Ψ ℓ) u v u' v' =
        (u * u' + v * v') * evalBihomog a b (Q ℓ) u v u' v' :=
    fun ℓ hℓ ↦ evalBihomog_eq_quad_mul_bihomogDiagSum (hdiag ℓ hℓ)
  refine ⟨Q, hfact, fun ζ hζ u v u' v' ↦ ?_⟩
  let D : ℂ → ℂ → ℂ → ℂ → ℂ := fun x y x' y' ↦
    lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Q ℓ) x y x' y' -
      ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Q ℓ)
        ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))
        ((x' + y') / (√2 : ℂ)) (ζ⁻¹ * ((x' - y') / (√2 : ℂ)))
  have hprod : ∀ x y x' y' : ℂ, (x * x' + y * y') * D x y x' y' = 0 := fun x y x' y' ↦ by
    have hL : lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog (a + 1) (b + 1) (Ψ ℓ) x y x' y' =
        (x * x' + y * y') * (lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Q ℓ) x y x' y') := by
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hfact ℓ hℓ]; ring
    have hR : ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog (a + 1) (b + 1) (Ψ ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))
          ((x' + y') / (√2 : ℂ)) (ζ⁻¹ * ((x' - y') / (√2 : ℂ))) =
        (x * x' + y * y') * ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Q ℓ)
          ((x + y) / (√2 : ℂ)) (ζ * ((x - y) / (√2 : ℂ)))
          ((x' + y') / (√2 : ℂ)) (ζ⁻¹ * ((x' - y') / (√2 : ℂ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [hfact ℓ hℓ, quad_form_rs_invariant hζ]; ring
    simp only [D, mul_sub, ← hL, ← hR, hfe ζ hζ x y x' y', sub_self]
  suffices hD0 : D u v u' v' = 0 from sub_eq_zero.mp hD0
  by_cases hquad : u * u' + v * v' = 0
  · let g : ℂ → ℂ := fun t ↦ D (u + t) v (u' + t) v'
    have hce : ∀ H (f₁ f₂ f₃ f₄ : ℂ → ℂ), Continuous f₁ → Continuous f₂ → Continuous f₃ →
        Continuous f₄ → Continuous fun t ↦ evalBihomog a b H (f₁ t) (f₂ t) (f₃ t) (f₄ t) :=
      fun _ _ _ _ _ _ _ _ _ ↦ by
        simp_rw [evalBihomog_def]
        exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by fun_prop
    have hcont : Continuous g := Continuous.sub
      (continuous_const.mul (continuous_finsetSum s fun ℓ _ ↦ continuous_const.mul
        (hce (Q ℓ) _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
      (continuous_finsetSum s fun ℓ _ ↦ continuous_const.mul
        (hce (Q ℓ) _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
    have hne_sum : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, t + (u + u') ≠ 0 := by
      by_cases huu' : u + u' = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [huu'] using ht
      · exact nhdsWithin_le_nhds
          ((continuous_id.add continuous_const).continuousAt.eventually_ne (by simpa using huu'))
    have hev : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, g t = 0 := by
      filter_upwards [self_mem_nhdsWithin, hne_sum] with t ht htsum
      have hfac : (u + t) * (u' + t) + v * v' ≠ 0 := by
        rw [show (u + t) * (u' + t) + v * v' = t * (t + (u + u')) by linear_combination hquad]
        exact mul_ne_zero ht htsum
      exact (mul_eq_zero.mp (hprod (u + t) v (u' + t) v')).resolve_left hfac
    simpa [g] using tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm))
  · exact (mul_eq_zero.mp (hprod u v u' v')).resolve_left hquad

/-- Off-diagonal bihomogeneous rigidity: if `a ≠ b` and `‖lam‖ = 1`, then any finite Laurent
polynomial of bidegree `(a, b)` satisfying the Rudin–Shapiro bihomogeneous functional equation
vanishes identically (`Ψ ℓ = 0` for all `ℓ ∈ s`). -/
theorem bihomog_functionalEq_eq_zero_of_ne {a b : ℕ} (hab : a ≠ b) {lam : ℂ}
    (hlam : ‖lam‖ = 1) {s : Finset ℤ} {Ψ : ℤ → Fin (a + 1) × Fin (b + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
      lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a b (Ψ ℓ) u v u' v' =
        ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a b (Ψ ℓ)
          ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
          ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) :
    ∀ ℓ ∈ s, Ψ ℓ = 0 := by
  induction a generalizing b lam s with
  | zero =>
    have hdiag := bihomog_diag_eq_zero_of_functionalEq (by omega) hlam hfe
    exact fun ℓ hℓ ↦ evalBihomog_zero_left_eq_zero_of_diag_eq_zero (hdiag ℓ hℓ)
  | succ a ih =>
    cases b with
    | zero =>
      have hdiag := bihomog_diag_eq_zero_of_functionalEq (by omega) hlam hfe
      exact fun ℓ hℓ ↦ evalBihomog_zero_right_eq_zero_of_diag_eq_zero (hdiag ℓ hℓ)
    | succ b =>
      obtain ⟨Q, hfact, hfeQ⟩ := bihomog_functionalEq_step hlam hfe
      have hQ0 := ih (by omega) hlam hfeQ
      exact fun ℓ hℓ ↦ evalBihomog_eq_zero_iff.mp fun u v u' v' ↦ by
        rw [hfact ℓ hℓ, hQ0 ℓ hℓ, evalBihomog_zero, mul_zero]

/-- Diagonal bihomogeneous rigidity: if `‖lam‖ = 1`, then any finite Laurent polynomial of
bidegree `(a, a)` satisfying the Rudin–Shapiro bihomogeneous functional equation is supported
at `ℓ = 0`, where `Ψ 0` is a scalar multiple `c • bihomogInvVec a` (with `lam = 1` whenever
`c ≠ 0`). -/
theorem bihomog_functionalEq_diag {a : ℕ} {lam : ℂ} (hlam : ‖lam‖ = 1)
    {s : Finset ℤ} {Ψ : ℤ → Fin (a + 1) × Fin (a + 1) → ℂ}
    (hfe : ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
      lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * evalBihomog a a (Ψ ℓ) u v u' v' =
        ∑ ℓ ∈ s, ζ ^ ℓ * evalBihomog a a (Ψ ℓ)
          ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
          ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) :
    ∃ c : ℂ, (∀ ℓ ∈ s, ℓ ≠ 0 → Ψ ℓ = 0) ∧
      (0 ∈ s → Ψ 0 = c • bihomogInvVec a) ∧
      (0 ∉ s → c = 0) ∧
      (c ≠ 0 → lam = 1) := by
  classical
  induction a generalizing lam s with
  | zero =>
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; norm_num at hlam
    have hcoeff : ∀ ℓ₀ ∈ s,
        lam * Ψ ℓ₀ (0, 0) = if 2 * ℓ₀ ∈ s then Ψ (2 * ℓ₀) (0, 0) else 0 := fun ℓ₀ hℓ₀s ↦ by
      let U : Finset ℤ := s.image (fun ℓ ↦ 2 * ℓ) ∪ s
      let g : ℤ → ℂ := fun k ↦
        (∑ ℓ ∈ s, if 2 * ℓ = k then lam * Ψ ℓ (0, 0) else 0) -
          (if k ∈ s then Ψ k (0, 0) else 0)
      have hsum : ∀ ζ : ℂ, ζ ≠ 0 → ∑ k ∈ U, g k * ζ ^ k = 0 := fun ζ hζ ↦ by
        have hUL : ∑ k ∈ U, (∑ ℓ ∈ s, if 2 * ℓ = k then lam * Ψ ℓ (0, 0) else 0) * ζ ^ k =
            lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * Ψ ℓ (0, 0) := by
          simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [Finset.sum_eq_single (2 * ℓ) (fun _ _ hk ↦ by simp [hk.symm])
            (fun hn ↦ (hn (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ))).elim)]
          simp only [↓reduceIte]; ring
        have hUR : ∑ k ∈ U, (if k ∈ s then Ψ k (0, 0) else 0) * ζ ^ k =
            ∑ ℓ ∈ s, ζ ^ ℓ * Ψ ℓ (0, 0) := by
          rw [show ∑ k ∈ U, (if k ∈ s then Ψ k (0, 0) else 0) * ζ ^ k =
              ∑ k ∈ U.filter (· ∈ s), Ψ k (0, 0) * ζ ^ k by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
            show U.filter (· ∈ s) = s from Finset.ext fun k ↦
              ⟨fun hk ↦ (Finset.mem_filter.mp hk).2,
                fun hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hk, hk⟩⟩]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hfe0 : lam * ∑ ℓ ∈ s, ζ ^ (2 * ℓ) * Ψ ℓ (0, 0) =
            ∑ ℓ ∈ s, ζ ^ ℓ * Ψ ℓ (0, 0) := by
          simpa [evalBihomog_def] using hfe ζ hζ 0 0 0 0
        simp only [g, sub_mul, Finset.sum_sub_distrib, hUL, hUR, hfe0, sub_self]
      have hg0 := sub_eq_zero.mp (eq_zero_of_sum_zpow_eq_zero hsum (2 * ℓ₀)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ₀s)))
      rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ by simp [show 2 * ℓ ≠ 2 * ℓ₀ by omega])
        (fun hn ↦ (hn hℓ₀s).elim)] at hg0
      simpa using hg0
    have hne0 : ∀ ℓ ∈ s, ℓ ≠ 0 → Ψ ℓ = 0 := by
      by_contra hnot; push Not at hnot
      let t : Finset ℤ := s.filter (fun ℓ ↦ ℓ ≠ 0 ∧ Ψ ℓ (0, 0) ≠ 0)
      have ht : t.Nonempty := by
        rcases hnot with ⟨ℓ, hℓs, hℓ0, hΨne⟩
        exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓs, hℓ0, fun h0 ↦ hΨne <| by
          ext ⟨i, j⟩; rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0⟩⟩
      obtain ⟨ℓ₀, hℓ₀t, hmax⟩ := Finset.exists_max_image t Int.natAbs ht
      have ⟨hℓ₀_mem, hℓ₀_ne, hℓ₀_val⟩ := Finset.mem_filter.mp hℓ₀t
      have hR : (if 2 * ℓ₀ ∈ s then Ψ (2 * ℓ₀) (0, 0) else 0) = 0 := by
        split_ifs with h2mem
        · by_contra h2val
          have hle := hmax (2 * ℓ₀) (Finset.mem_filter.mpr ⟨h2mem, by omega, h2val⟩)
          have hpos : 0 < ℓ₀.natAbs := Int.natAbs_pos.mpr hℓ₀_ne
          have hdouble : (2 * ℓ₀).natAbs = 2 * ℓ₀.natAbs := by rw [Int.natAbs_mul]; rfl
          omega
        · rfl
      exact mul_ne_zero hlam_ne hℓ₀_val ((hcoeff ℓ₀ hℓ₀_mem).trans hR)
    by_cases h0s : (0 : ℤ) ∈ s
    · refine ⟨Ψ 0 (0, 0), hne0, fun _ ↦ ?_, fun h ↦ (h h0s).elim, fun hc ↦ ?_⟩
      · ext ⟨i, j⟩; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      · exact mul_right_cancel₀ hc (by simpa [h0s] using hcoeff 0 h0s)
    · exact ⟨0, hne0, fun h ↦ (h0s h).elim, fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩
  | succ a ih =>
    obtain ⟨Q, hfact, hfeQ⟩ := bihomog_functionalEq_step hlam hfe
    obtain ⟨c, hQne0, hQ0, hQnot0, hQlam⟩ := ih hlam hfeQ
    refine ⟨c, fun ℓ hℓ hℓ0 ↦ evalBihomog_eq_zero_iff.mp fun u v u' v' ↦ by
        rw [hfact ℓ hℓ, hQne0 ℓ hℓ hℓ0, evalBihomog_zero, mul_zero],
      fun h0s ↦ sub_eq_zero.mp (evalBihomog_eq_zero_iff.mp fun u v u' v' ↦ by
        rw [evalBihomog_sub, hfact 0 h0s, hQ0 h0s, evalBihomog_smul, evalBihomog_smul,
          evalBihomog_bihomogInvVec, evalBihomog_bihomogInvVec, pow_succ']; ring),
      hQnot0, hQlam⟩

/-- Positive witness for `Polynomial.bihomog_functionalEq_diag`: for every `a : ℕ` and `c : ℂ`,
the invariant polynomial `c • bihomogInvVec a` at frequency `0` satisfies the bihomogeneous
functional equation with `lam = 1`. -/
theorem bihomogInvVec_satisfies_functionalEq (a : ℕ) (c : ℂ) :
    ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
      (1 : ℂ) * ∑ ℓ ∈ ({0} : Finset ℤ), ζ ^ (2 * ℓ) *
          evalBihomog a a (c • bihomogInvVec a) u v u' v' =
        ∑ ℓ ∈ ({0} : Finset ℤ), ζ ^ ℓ *
          evalBihomog a a (c • bihomogInvVec a)
            ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
            ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ))) := by
  intro _ hζ _ _ _ _
  simp [quad_form_rs_invariant hζ]

end Polynomial

/-! ### Finite-dimensional Hilbert contraction iterate convergence -/

namespace LinearMap

private lemma norm_pow_le_of_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ[ℂ] E) (hT : ∀ w : E, ‖T w‖ ≤ ‖w‖) :
    ∀ (m : ℕ) (w : E), ‖(T ^ m) w‖ ≤ ‖w‖ := fun m ↦ by
  induction m with
  | zero => intro w; simp
  | succ m ih => intro w; rw [pow_succ', mul_apply_eq_comp]; exact (hT _).trans (ih w)

private lemma norm_add_eq_of_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : E →ₗ[ℂ] E) (hS : ∀ w : E, ‖S w‖ ≤ ‖w‖)
    {x y : E} (hx : ‖S x‖ = ‖x‖) (hy : ‖S y‖ = ‖y‖) : ‖S (x + y)‖ = ‖x + y‖ := by
  have h1 := hS (x + y); have h2 := hS (x - y)
  have hp1 := parallelogram_law_with_norm ℂ (S x) (S y)
  have hp2 := parallelogram_law_with_norm ℂ x y
  rw [← map_add, ← map_sub, hx, hy] at hp1
  have hsq : ‖S (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by
    have : ‖S (x + y)‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
      nlinarith [norm_nonneg (S (x + y)), norm_nonneg (x + y)]
    have : ‖S (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      nlinarith [norm_nonneg (S (x - y)), norm_nonneg (x - y)]
    nlinarith
  nlinarith [norm_nonneg (S (x + y)), norm_nonneg (x + y)]

/-- Finite-dimensional Hilbert contraction convergence: if `T` is a linear contraction on a
finite-dimensional complex inner product space with no eigenvalue of modulus `1`, then
`(T ^ k) w → 0` as `k → ∞` for every vector `w`. -/
theorem tendsto_iterate_contraction_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (hT : ∀ w : E, ‖T w‖ ≤ ‖w‖)
    (heig : ∀ (lam : ℂ), ‖lam‖ = 1 → ∀ w : E, w ≠ 0 → T w ≠ lam • w)
    (w : E) : Filter.Tendsto (fun k ↦ (T ^ k) w) Filter.atTop (nhds 0) := by
  have hTm := norm_pow_le_of_contraction T hT
  let W₀ : Submodule ℂ E :=
    { carrier := {y : E | ∀ m : ℕ, ‖(T ^ m) y‖ = ‖y‖}
      zero_mem' := fun m ↦ by simp
      add_mem' := fun {x y} hx hy m ↦ norm_add_eq_of_contraction (T ^ m) (hTm m) (hx m) (hy m)
      smul_mem' := fun c {x} hx m ↦ by rw [map_smul, norm_smul, hx m, norm_smul] }
  have hW₀_inv : ∀ y ∈ W₀, T y ∈ W₀ := fun y hy m ↦ by
    rw [show (T ^ m) (T y) = (T ^ (m + 1)) y by rw [pow_succ, mul_apply_eq_comp], hy (m + 1),
      show T y = (T ^ 1) y by simp, hy 1]
  have hW₀_bot : ∀ y ∈ W₀, y = 0 := fun y hy ↦ by
    by_contra hy_ne
    have hnt : Nontrivial W₀ := ⟨⟨⟨y, hy⟩, 0, fun h ↦ hy_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨lam, hlam_eig⟩ := Module.End.exists_eigenvalue (T.restrict hW₀_inv)
    obtain ⟨v, hv⟩ := hlam_eig.exists_hasEigenvector
    have hv_ne : (v : E) ≠ 0 := fun h0 ↦ hv.2 (Subtype.ext h0)
    have hTv : T v = lam • (v : E) := congrArg Subtype.val hv.apply_eq_smul
    have hnorm_eq : ‖T v‖ = ‖(v : E)‖ := by rw [show T v = (T ^ 1) v by simp, v.property 1]
    have hlam_norm : ‖lam‖ = 1 := by
      rw [hTv, norm_smul] at hnorm_eq
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv_ne) (by simpa using hnorm_eq)
    exact heig lam hlam_norm v hv_ne hTv
  let a : ℕ → ℝ := fun k ↦ ‖(T ^ k) w‖
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    simp only [a, pow_succ', mul_apply_eq_comp]; exact hT _
  let L : ℝ := ⨅ k, a k
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  have hproper : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨y, _, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_closedBall (0 : E) ‖w‖).tendsto_subseq
    (x := fun k ↦ (T ^ k) w)
    (fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hTm k w)
  have hy_norm : ‖y‖ = L :=
    tendsto_nhds_unique hφ_tendsto.norm (ha_tendsto.comp hφ_mono.tendsto_atTop)
  have hy_mem : y ∈ W₀ := fun m ↦ by
    have h1 := ((LinearMap.continuous_of_finiteDimensional (T ^ m)).continuousAt.tendsto.comp
      hφ_tendsto).norm
    have h2 : Filter.Tendsto (fun n ↦ ‖(T ^ m) ((T ^ (φ n)) w)‖) Filter.atTop (nhds L) := by
      have hshift : Filter.Tendsto (fun n ↦ m + φ n) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop b
          ⟨N, fun n hn ↦ le_trans (hN n hn) (Nat.le_add_left _ _)⟩
      refine (ha_tendsto.comp hshift).congr fun n ↦ ?_
      simp only [a, Function.comp_apply, pow_add, mul_apply_eq_comp]
    rw [tendsto_nhds_unique h1 h2, hy_norm]
  rw [show L = 0 by rw [← hy_norm, hW₀_bot y hy_mem, norm_zero]] at ha_tendsto
  exact tendsto_zero_iff_norm_tendsto_zero.mpr ha_tendsto

/-- Positive witness for `LinearMap.tendsto_iterate_contraction_zero`: the scaling contraction
`(1 / 2 : ℂ) • LinearMap.id` on `ℂ` drives every vector to `0`. -/
theorem tendsto_iterate_half_id_zero (w : ℂ) :
    Filter.Tendsto (fun k ↦ (((1 / 2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ^ k) w)
      Filter.atTop (nhds 0) := by
  apply tendsto_iterate_contraction_zero
  · intro x; simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, norm_mul]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [norm_nonneg x]
  · intro lam hlam x hx heq
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at heq
    rw [← mul_right_cancel₀ hx heq] at hlam; norm_num at hlam

/-- Negative sharpness witness for `LinearMap.tendsto_iterate_contraction_zero`: the identity
contraction `LinearMap.id` on `ℂ` has unit-modulus eigenvalue `1`, and its iterates at `1` do not
converge to `0`. -/
theorem not_tendsto_iterate_id_zero :
    ¬ Filter.Tendsto (fun k ↦ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ) ^ k) (1 : ℂ))
      Filter.atTop (nhds 0) := by
  intro h
  refine one_ne_zero (tendsto_nhds_unique ?_ h)
  rw [show (fun k ↦ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ) ^ k) (1 : ℂ)) = fun _ ↦ (1 : ℂ) by
    funext k; simp]
  exact tendsto_const_nhds

end LinearMap
