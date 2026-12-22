module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer

import PaperLib.Combinatorics.SpectralGraph.AverageQuantumState
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous-Time Quantum Walks and Perfect State Transfer on Hypercube Graphs

This module computes the exact transition matrix entries of the continuous-time quantum walk on the
$n$-dimensional hypercube graph `SimpleGraph.hypercubeGraph n` ($Q_n$) and establishes antipodal
perfect state transfer (PST) at time $\pi / 2$ for all $n \ge 1$ as well as global graph
periodicity at period $\pi$ for all $n \ge 0$.

Using the Cartesian box-product decomposition $Q_{n + 1} \simeq_g Q_n \mathbin{\square} Q_1$
(`SimpleGraph.hypercubeGraphAddIsoBoxProd`) together with the base isomorphism
$Q_1 \simeq_g P_2$ (`SimpleGraph.hypercubeGraphOneIsoPathGraphTwo`) and the explicit walk entries on
`pathGraph 2`, induction on `n` yields the closed-form transition amplitude
\[
  U_{Q_n}(t)_{x, y} = (\cos t)^{n - d_H(x, y)} (i \sin t)^{d_H(x, y)},
\]
where $d_H(x, y) = \mathrm{hammingDist}\ x\ y$. Evaluating at $t = \pi / 2$ and $y_i = \neg x_i$
gives $|U_{Q_n}(\pi / 2)_{x, \bar{x}}| = 1$ whenever $n \ge 1$, while evaluating at $t = \pi$ and
$y = x$ gives $|U_{Q_n}(\pi)_{x, x}| = 1$ for every $n \ge 0$ and $x$.

## Main declarations

- `SimpleGraph.hypercubeGraphOneIsoPathGraphTwo`,
  `SimpleGraph.hypercubeGraphOneIsoPathGraphTwo_apply`,
  `SimpleGraph.hypercubeGraphOneIsoPathGraphTwo_symm_apply`: canonical graph isomorphism
  `hypercubeGraph 1 ≃g pathGraph 2`.
- `SimpleGraph.hypercubeGraph_zero_quantumWalk_apply`,
  `SimpleGraph.hypercubeGraph_quantumWalk_apply`: closed-form transition amplitudes of the
  continuous-time quantum walk on `hypercubeGraph n`.
- `SimpleGraph.hypercubeGraph_hasPerfectStateTransferAt_half_pi`,
  `SimpleGraph.hypercubeGraph_hasPerfectStateTransfer`: antipodal PST on `hypercubeGraph n` at time
  `Real.pi / 2` for `1 ≤ n`.
- `SimpleGraph.hypercubeGraph_isPeriodicAt_pi`, `SimpleGraph.hypercubeGraph_isPeriodicGraph`:
  vertex and graph periodicity of `hypercubeGraph n` with period `Real.pi` for all `n : ℕ`.
- `SimpleGraph.hypercubeGraph_pst_witness_three`: concrete witness of antipodal PST at `Real.pi / 2`
  and graph periodicity on `hypercubeGraph 3`.

## References

* Ce Wang, *Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and
  Perfect State Transfer*, arXiv:2212.00020 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- Canonical graph isomorphism `hypercubeGraph 1 ≃g pathGraph 2` sending `x : Fin 1 → Bool` to
`1` if `x 0 = true` and `0` if `x 0 = false`. -/
@[expose] def hypercubeGraphOneIsoPathGraphTwo : hypercubeGraph 1 ≃g pathGraph 2 where
  toEquiv :=
    { toFun := fun x ↦ if x 0 then (1 : Fin 2) else 0
      invFun := fun i _ ↦ decide (i = 1)
      left_inv := fun x ↦ by
        ext j
        fin_cases j
        cases hx : x 0 <;> simp [hx]
      right_inv := fun i ↦ by
        fin_cases i <;> rfl }
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, pathGraph_adj, hypercubeGraph_adj]
    constructor
    · intro h
      refine ⟨0, ?_, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    · rintro ⟨i, hne, _⟩
      fin_cases i
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all

/-- Forward evaluation of `SimpleGraph.hypercubeGraphOneIsoPathGraphTwo`. -/
@[simp]
theorem hypercubeGraphOneIsoPathGraphTwo_apply (x : Fin 1 → Bool) :
    hypercubeGraphOneIsoPathGraphTwo x = if x 0 then (1 : Fin 2) else 0 := rfl

/-- Inverse evaluation of `SimpleGraph.hypercubeGraphOneIsoPathGraphTwo`. -/
@[simp]
theorem hypercubeGraphOneIsoPathGraphTwo_symm_apply (i : Fin 2) :
    hypercubeGraphOneIsoPathGraphTwo.symm i = fun _ ↦ decide (i = 1) := rfl

private def pathGraphTwoSwap : pathGraph 2 ≃g pathGraph 2 where
  toEquiv := Equiv.swap (0 : Fin 2) 1
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

private lemma hypercubeGraph_one_quantumWalk_apply (t : ℝ) (u v : Fin 1 → Bool) :
    (hypercubeGraph 1).quantumWalk t u v =
      if u 0 = v 0 then Complex.cos t else Complex.I * Complex.sin t := by
  rw [← hypercubeGraphOneIsoPathGraphTwo.quantumWalk_apply t u v]
  cases hu : u 0 <;> cases hv : v 0
  · simp [hu, hv, quantumWalk_pathGraph_two_zero_zero]
  · simp [hu, hv, quantumWalk_pathGraph_two_zero_one]
  · simp only [hypercubeGraphOneIsoPathGraphTwo_apply, hu, hv, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true]
    rw [(pathGraph 2).quantumWalk_apply_comm t 1 0, quantumWalk_pathGraph_two_zero_one]
  · simp only [hypercubeGraphOneIsoPathGraphTwo_apply, hu, hv, ↓reduceIte]
    have hswap := pathGraphTwoSwap.quantumWalk_apply t 0 0
    have h0 : pathGraphTwoSwap (0 : Fin 2) = 1 := by simp [pathGraphTwoSwap]
    rw [h0] at hswap
    rw [hswap, quantumWalk_pathGraph_two_zero_zero]

private lemma hammingDist_succ (n : ℕ) (x y : Fin (n + 1) → Bool) :
    hammingDist x y =
      hammingDist (fun i : Fin n ↦ x (Fin.castAdd 1 i))
        (fun i : Fin n ↦ y (Fin.castAdd 1 i)) +
        (if x (Fin.natAdd n 0) = y (Fin.natAdd n 0) then 0 else 1) := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  have hlast : Fin.natAdd n 0 = Fin.last n := by
    ext
    simp
  rw [hlast]
  by_cases h : x (Fin.last n) = y (Fin.last n)
  · simp [h]
  · simp [h]

private lemma hammingDist_le_card_fin (n : ℕ) (x y : Fin n → Bool) : hammingDist x y ≤ n := by
  simpa [hammingDist] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠
    y i))

/-- On the $0$-dimensional hypercube `hypercubeGraph 0`, the continuous-time quantum walk
transition matrix has every entry equal to `1`. -/
theorem hypercubeGraph_zero_quantumWalk_apply (t : ℝ) (x y : Fin 0 → Bool) :
    (hypercubeGraph 0).quantumWalk t x y = 1 := by
  obtain rfl : x = y := Subsingleton.elim x y
  have hadj : (hypercubeGraph 0).adjMatrix ℂ = 0 := by
    ext u v
    simp [adjMatrix_apply]
  rw [quantumWalk_def, hadj, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_eq]

/-- Closed-form transition amplitude of the continuous-time quantum walk on `hypercubeGraph n`:
`(hypercubeGraph n).quantumWalk t x y =`
`cos t ^ (n - hammingDist x y) * (I * sin t) ^ hammingDist x y`. -/
theorem hypercubeGraph_quantumWalk_apply (n : ℕ) (t : ℝ) (x y : Fin n → Bool) :
    (hypercubeGraph n).quantumWalk t x y =
      Complex.cos t ^ (n - hammingDist x y) * (Complex.I * Complex.sin t) ^ hammingDist x y := by
  induction n with
  | zero =>
    obtain rfl : x = y := Subsingleton.elim x y
    simp [hypercubeGraph_zero_quantumWalk_apply]
  | succ n ih =>
    let x' : Fin n → Bool := fun i ↦ x (Fin.castAdd 1 i)
    let y' : Fin n → Bool := fun i ↦ y (Fin.castAdd 1 i)
    have hiso := (hypercubeGraphAddIsoBoxProd n 1).quantumWalk_apply t x y
    simp only [hypercubeGraphAddIsoBoxProd_apply] at hiso
    rw [← hiso, quantumWalk_boxProd_apply, ih x' y', hypercubeGraph_one_quantumWalk_apply,
      hammingDist_succ n x y]
    change (Complex.cos t ^ (n - hammingDist x' y') *
        (Complex.I * Complex.sin t) ^ hammingDist x' y') *
        (if x (Fin.natAdd n 0) = y (Fin.natAdd n 0) then Complex.cos t
         else Complex.I * Complex.sin t) =
      Complex.cos t ^ (n + 1 - (hammingDist x' y' +
          if x (Fin.natAdd n 0) = y (Fin.natAdd n 0) then 0 else 1)) *
        (Complex.I * Complex.sin t) ^ (hammingDist x' y' +
          if x (Fin.natAdd n 0) = y (Fin.natAdd n 0) then 0 else 1)
    have hd : hammingDist x' y' ≤ n := hammingDist_le_card_fin n x' y'
    by_cases hlast : x (Fin.natAdd n 0) = y (Fin.natAdd n 0)
    · have hsub : n + 1 - hammingDist x' y' = n - hammingDist x' y' + 1 := by omega
      simp only [hlast, ↓reduceIte, add_zero, hsub, pow_succ]
      ring
    · have hsub : n + 1 - (hammingDist x' y' + 1) = n - hammingDist x' y' := by omega
      simp only [hlast, ↓reduceIte, hsub, pow_succ]
      ring

/-- For `1 ≤ n`, `hypercubeGraph n` exhibits perfect state transfer from any vertex `x` to its
antipodal complement `fun i ↦ !x i` at time `Real.pi / 2`. -/
theorem hypercubeGraph_hasPerfectStateTransferAt_half_pi {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → Bool) :
    (hypercubeGraph n).HasPerfectStateTransferAt x (fun i ↦ !x i) (Real.pi / 2) := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨fun h ↦ ?_, by positivity, ?_⟩
  · have h0 := congrFun h ⟨0, hn⟩
    exact (Bool.not_ne_self (x ⟨0, hn⟩)).symm h0
  · have hdist : hammingDist x (fun i ↦ !x i) = n := by
      have hsum := hammingDist_add_hammingDist_not x (fun i ↦ !x i)
      simpa using hsum
    rw [hypercubeGraph_quantumWalk_apply, hdist, Nat.sub_self, pow_zero, one_mul,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, mul_one, norm_pow,
      Complex.norm_I, one_pow]

/-- For `1 ≤ n`, `hypercubeGraph n` exhibits perfect state transfer between every vertex `x` and
its antipodal complement `fun i ↦ !x i`. -/
theorem hypercubeGraph_hasPerfectStateTransfer {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    (hypercubeGraph n).HasPerfectStateTransfer x (fun i ↦ !x i) :=
  (hasPerfectStateTransfer_def _ _ _).mpr
    ⟨Real.pi / 2, hypercubeGraph_hasPerfectStateTransferAt_half_pi hn x⟩

/-- Every vertex `x` of `hypercubeGraph n` is periodic with period `Real.pi`. -/
theorem hypercubeGraph_isPeriodicAt_pi (n : ℕ) (x : Fin n → Bool) :
    (hypercubeGraph n).IsPeriodicAt x Real.pi := by
  rw [isPeriodicAt_iff_norm_eq_one]
  refine ⟨Real.pi_pos, ?_⟩
  rw [hypercubeGraph_quantumWalk_apply, hammingDist_self, Nat.sub_zero, pow_zero, mul_one,
    ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one, norm_pow,
    norm_neg, norm_one, one_pow]

/-- For every `n : ℕ`, `hypercubeGraph n` is a periodic graph (with common period `Real.pi`). -/
theorem hypercubeGraph_isPeriodicGraph (n : ℕ) : (hypercubeGraph n).IsPeriodicGraph :=
  (isPeriodicGraph_def _).mpr ⟨Real.pi, hypercubeGraph_isPeriodicAt_pi n⟩

/-- Concrete witness on `hypercubeGraph 3`: antipodal perfect state transfer between `false` and
`true` at time `Real.pi / 2`, together with global graph periodicity. -/
theorem hypercubeGraph_pst_witness_three :
    (hypercubeGraph 3).HasPerfectStateTransferAt (fun _ ↦ false) (fun _ ↦ true) (Real.pi / 2) ∧
      (hypercubeGraph 3).IsPeriodicGraph :=
  ⟨hypercubeGraph_hasPerfectStateTransferAt_half_pi (by decide) (fun _ ↦ false),
    hypercubeGraph_isPeriodicGraph 3⟩

end SimpleGraph
