module

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# State-Space Companion Linearization and Delay Equilibrium Stability

This module lifts autonomous $(m+1)$-step higher-order (delay) difference equations
$y_{n+m+1} = F(y_n, \dots, y_{n+m})$ to their first-order state-space shift maps
$\Phi_F : X^{m+1} \to X^{m+1}$ sending
$(u_0, \dots, u_m) \mapsto (u_1, \dots, u_m, F(u_0, \dots, u_m))$, computes the characteristic
polynomial of row Frobenius companion matrices over arbitrary commutative rings, establishes
orbit and periodicity correspondences between scalar delay trajectories and $\Phi_F$, and proves
a characteristic-root criterion for discrete-time local asymptotic stability of delay equilibria.

## Main declarations

- `Matrix.rowCompanion`, `Matrix.charpoly_rowCompanion`: `(m + 1) × (m + 1)` row Frobenius
  companion matrix and its characteristic polynomial over any `CommRing R`.
- `Dynamics.delayStep`, `Dynamics.IsDelaySolution.iterate_delayStep`,
  `Dynamics.iterate_delayStep_eq_delayOrbit`, `Dynamics.isFixedPt_delayStep_iff`,
  `Dynamics.isFixedPt_delayStep_const_iff`, `Dynamics.IsDelaySolution.isPeriodicPt_delayStep_iff`,
  `Dynamics.IsDelaySolution.minimalPeriod_delayStep_dvd_iff`,
  `Dynamics.IsDelaySolution.minimalPeriod_delayStep_eq_iff`.
- `Dynamics.delayStepLinear`, `HasFDerivAt.delayStep`, `Dynamics.toMatrix'_delayStepLinear`,
  `Dynamics.charpoly_toMatrix'_delayStepLinear`.
- `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStep_of_charpoly_roots_lt_one`.

## References

* Mensah Folly-Gbetoula, Kwassi Anani, *Method of Lie Symmetry for analytical solutions,
  periodicity and attractivity of a family of tenth-order difference equations*,
  arXiv:2409.19244 (2024) (source licensed under CC0 1.0).
-/

public section

/-! ### 1. Row Frobenius companion matrices, characteristic polynomial, and complex spectrum -/

namespace Matrix

section RowCompanionDefs

variable {R S : Type*} [Zero R] [One R] [Zero S] [One S] {m : ℕ}

/-- The `(m + 1) × (m + 1)` **row Frobenius companion matrix** attached to `c : Fin (m + 1) → R`,
having `1` on the superdiagonal (`(j : ℕ) = (i : ℕ) + 1` for `(i : ℕ) < m`), `0` elsewhere in the
first `m` rows, and bottom row `c`. -/
@[expose] def rowCompanion (c : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ if (i : ℕ) < m then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else c j

/-- Definitional unfolding of `Matrix.rowCompanion`. -/
theorem rowCompanion_def (c : Fin (m + 1) → R) :
    rowCompanion c = Matrix.of fun (i j : Fin (m + 1)) ↦
      if (i : ℕ) < m then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else c j := rfl

@[simp, grind =] theorem rowCompanion_apply (c : Fin (m + 1) → R) (i j : Fin (m + 1)) :
    rowCompanion c i j = if (i : ℕ) < m then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else c j :=
  rfl

/-- In any non-final row `i.castSucc` (`i : Fin m`), `rowCompanion c` has `1` at `j = i.succ` and
`0` elsewhere. -/
@[simp high, grind =] theorem rowCompanion_castSucc_apply (c : Fin (m + 1) → R) (i : Fin m)
    (j : Fin (m + 1)) : rowCompanion c i.castSucc j = if j = i.succ then 1 else 0 := by
  rw [rowCompanion_apply, Fin.val_castSucc, ite_eq_left i.isLt]
  simp only [Fin.ext_iff, Fin.val_succ]

/-- In the bottom row `Fin.last m`, `rowCompanion c` equals `c j` at column `j`. -/
@[simp high, grind =] theorem rowCompanion_last_apply (c : Fin (m + 1) → R) (j : Fin (m + 1)) :
    rowCompanion c (Fin.last m) j = c j := by
  rw [rowCompanion_apply, Fin.val_last, ite_eq_right (Nat.lt_irrefl m)]

/-- Entrywise application of any zero- and one-preserving map `f : R → S` commutes with
`Matrix.rowCompanion`. -/
theorem rowCompanion_map (c : Fin (m + 1) → R) (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (rowCompanion c).map f = rowCompanion (f ∘ c) := by
  ext i j; simp only [map_apply, rowCompanion_apply, Function.comp_apply]
  split_ifs
  · exact hf1
  · exact hf0
  · rfl

end RowCompanionDefs

section CharpolyRowCompanion

private def companionPencil {S : Type*} [CommRing S] (m : ℕ) (μ : S) (a : Fin (m + 1) → S) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.of fun i j ↦
    if (i : ℕ) < m then if j = i then μ else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0
    else (if j = Fin.last m then μ else 0) - a j

private lemma submatrix_succ_companionPencil {S : Type*} [CommRing S] (m : ℕ) (μ : S)
    (a : Fin (m + 2) → S) :
    (companionPencil (m + 1) μ a).submatrix Fin.succ Fin.succ =
      companionPencil m μ (a ∘ Fin.succ) := by
  ext i j
  simp only [submatrix_apply, companionPencil, of_apply, Fin.val_succ, Function.comp_apply,
    Nat.add_lt_add_iff_right, Fin.succ_inj, Nat.add_right_cancel_iff]
  have hlast : (j.succ = Fin.last (m + 1)) ↔ j = Fin.last m := by
    rw [← Fin.succ_last m, Fin.succ_inj]
  simp only [hlast]

private lemma det_submatrix_castSucc_succ_companionPencil {S : Type*} [CommRing S] (m : ℕ) (μ : S)
    (a : Fin (m + 2) → S) :
    ((companionPencil (m + 1) μ a).submatrix Fin.castSucc Fin.succ).det = (-1 : S) ^ (m + 1) := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
    (companionPencil (m + 1) μ a).submatrix Fin.castSucc Fin.succ
  have hlow : L.IsLowerTriangular := fun i j hij ↦ by
    have hij_val : (i : ℕ) < (j : ℕ) := hij
    have hi_lt : (i.castSucc : ℕ) < m + 1 := by simp [i.isLt]
    have hne1 : j.succ ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    have hne2 : (j.succ : ℕ) ≠ (i.castSucc : ℕ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    dsimp only [L, submatrix_apply, companionPencil, of_apply]
    rw [ite_eq_left hi_lt, ite_eq_right hne1, ite_eq_right hne2]
  rw [det_of_isLowerTriangular L hlow]
  have hdiag : ∀ i : Fin (m + 1), L i i = -1 := fun i ↦ by
    have hi_lt : (i.castSucc : ℕ) < m + 1 := by simp [i.isLt]
    have hne1 : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne.symm
    dsimp only [L, submatrix_apply, companionPencil, of_apply]
    rw [ite_eq_left hi_lt, ite_eq_right hne1, Fin.val_succ, Fin.val_castSucc, ite_eq_left rfl]
  simp [hdiag]

private lemma det_companionPencil {S : Type*} [CommRing S] (m : ℕ) (μ : S) (a : Fin (m + 1) → S) :
    (companionPencil m μ a).det = μ ^ (m + 1) - ∑ j : Fin (m + 1), a j * μ ^ (j : ℕ) := by
  induction m with
  | zero => rw [det_fin_one]; simp [companionPencil]
  | succ m ih =>
    rw [det_succ_column_zero, Fin.sum_univ_castSucc]
    have hfirst :
        ∑ i : Fin (m + 1),
          (-1 : S) ^ (i.castSucc : ℕ) * companionPencil (m + 1) μ a i.castSucc 0 *
            ((companionPencil (m + 1) μ a).submatrix i.castSucc.succAbove Fin.succ).det =
          μ * (companionPencil m μ (a ∘ Fin.succ)).det := by
      rw [Fin.sum_univ_succ]
      have hmid :
          ∑ k : Fin m,
            (-1 : S) ^ (k.succ.castSucc : ℕ) * companionPencil (m + 1) μ a k.succ.castSucc 0 *
              ((companionPencil (m + 1) μ a).submatrix k.succ.castSucc.succAbove Fin.succ).det =
            0 := Finset.sum_eq_zero fun k _ ↦ by
        have hk_lt : (k.succ.castSucc : ℕ) < m + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        have hne1 : (0 : Fin (m + 2)) ≠ k.succ.castSucc := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        have hne2 : ((0 : Fin (m + 2)) : ℕ) ≠ (k.succ.castSucc : ℕ) + 1 := by simp
        have hzero : companionPencil (m + 1) μ a k.succ.castSucc 0 = 0 := by
          dsimp only [companionPencil, of_apply]
          rw [ite_eq_left hk_lt, ite_eq_right hne1, ite_eq_right hne2]
        rw [hzero, mul_zero, zero_mul]
      rw [hmid, add_zero]
      have hc0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      have h00 : companionPencil (m + 1) μ a 0 0 = μ := by simp [companionPencil]
      rw [hc0, Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero,
        submatrix_succ_companionPencil]
    have hlast :
        (-1 : S) ^ (Fin.last (m + 1) : ℕ) * companionPencil (m + 1) μ a (Fin.last (m + 1)) 0 *
          ((companionPencil (m + 1) μ a).submatrix (Fin.last (m + 1)).succAbove Fin.succ).det =
          -a 0 := by
      have hentry : companionPencil (m + 1) μ a (Fin.last (m + 1)) 0 = -a 0 := by
        simp [companionPencil, Fin.last_pos.ne]
      rw [Fin.val_last, hentry, Fin.succAbove_last, det_submatrix_castSucc_succ_companionPencil,
        mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hfirst, hlast, ih (a ∘ Fin.succ), mul_sub, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hpow : μ * μ ^ (m + 1) = μ ^ (m + 2) := by ring
    have hsum :
        (∑ j : Fin (m + 1), μ * ((a ∘ Fin.succ) j * μ ^ (j : ℕ))) =
          ∑ j : Fin (m + 1), a j.succ * μ ^ (j.succ : ℕ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply, Fin.val_succ]; ring
    rw [hpow, hsum, Fin.val_zero, pow_zero, mul_one]; ring

/-- Over any commutative ring `R`, the characteristic polynomial of `Matrix.rowCompanion c` is
`X ^ (m + 1) - ∑ j : Fin (m + 1), C (c j) * X ^ (j : ℕ)`. -/
theorem charpoly_rowCompanion {R : Type*} [CommRing R] {m : ℕ} (c : Fin (m + 1) → R) :
    (Matrix.rowCompanion c).charpoly =
      Polynomial.X ^ (m + 1) - ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) := by
  have hcm : (Matrix.rowCompanion c).charmatrix =
      companionPencil m Polynomial.X (fun j ↦ Polynomial.C (c j)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, companionPencil, of_apply, rowCompanion_apply]
      by_cases hi : (i : ℕ) < m
      · have hne : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
        rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left rfl, ite_eq_right hne, map_zero, sub_zero]
      · have hilast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hilast; simp
    · rw [charmatrix_apply_ne _ _ _ hij, companionPencil, of_apply, rowCompanion_apply]
      have hji : j ≠ i := Ne.symm hij
      by_cases hi : (i : ℕ) < m
      · by_cases hsucc : (j : ℕ) = (i : ℕ) + 1 <;> simp [hi, hji, hsucc]
      · have hilast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hilast; simp [hji]
  rw [Matrix.charpoly, hcm, det_companionPencil]

end CharpolyRowCompanion

section ComplexSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_spectrum_map_ofRealHom_iff_isRoot_charpoly {M : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔
      Polynomial.IsRoot (M.charpoly.map Complex.ofRealHom) μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]

private lemma mem_spectrum_map_ofRealHom_iff_aeval_charpoly {M : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ Polynomial.aeval μ M.charpoly = 0 := by
  rw [mem_spectrum_map_ofRealHom_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  have halg : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
  rw [halg, Polynomial.eval_map_algebraMap]

end ComplexSpectrum

end Matrix

/-! ### 2. Delay state-space shift map, orbits, fixed points, and periodicity -/

namespace Dynamics

section DelayStep

variable {α : Type*} {m : ℕ}

/-- The autonomous `(m + 1)`-step **delay state-space shift map** sending a state tuple
`u = (u₀, …, uₘ)` to `(u₁, …, uₘ, F u)`. -/
@[expose] def delayStep (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α) : Fin (m + 1) → α :=
  fun i ↦ if h : (i : ℕ) < m then u ⟨(i : ℕ) + 1, by omega⟩ else F u

/-- Definitional unfolding of `Dynamics.delayStep`. -/
theorem delayStep_def (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α) :
    delayStep F u = fun i : Fin (m + 1) ↦ if h : (i : ℕ) < m then u ⟨(i : ℕ) + 1, by omega⟩
      else F u := rfl

/-- Coordinatewise evaluation formula for `Dynamics.delayStep`. -/
theorem delayStep_apply (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α) (i : Fin (m + 1)) :
    delayStep F u i = if h : (i : ℕ) < m then u ⟨(i : ℕ) + 1, by omega⟩ else F u := rfl

@[simp, grind =] theorem delayStep_castSucc (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α)
    (i : Fin m) : delayStep F u i.castSucc = u i.succ := by
  rw [delayStep_apply]; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl

@[simp, grind =] theorem delayStep_last (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α) :
    delayStep F u (Fin.last m) = F u := by rw [delayStep_apply]; simp

/-- Along any solution `y : ℕ → α` of the `(m + 1)`-step delay equation `IsDelaySolution F y`,
the `n`-th iterate of `delayStep F` on the initial state `(y 0, …, y m)` equals the shifted block
`(y n, …, y (n + m))`. -/
theorem IsDelaySolution.iterate_delayStep {F : (Fin (m + 1) → α) → α} {y : ℕ → α}
    (hy : IsDelaySolution F y) (n : ℕ) :
    (delayStep F)^[n] (fun i : Fin (m + 1) ↦ y i) = fun i : Fin (m + 1) ↦ y (n + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [delayStep_last, ← hy n, Fin.val_last]; congr 1; omega
    · rw [delayStep_castSucc, Fin.val_succ, Fin.val_castSucc]; congr 1; omega

/-- For any initial state `u : Fin (m + 1) → α` and step `n : ℕ`, iterating `delayStep F`
recovers the length-`(m + 1)` window `i ↦ delayOrbit F u (n + i)` of the canonical delay orbit. -/
theorem iterate_delayStep_eq_delayOrbit (F : (Fin (m + 1) → α) → α) (u : Fin (m + 1) → α)
    (n : ℕ) : (delayStep F)^[n] u = fun i : Fin (m + 1) ↦ delayOrbit F u (n + i) := by
  have hu : u = fun i : Fin (m + 1) ↦ delayOrbit F u i := funext fun i ↦ (delayOrbit_coe F u i).symm
  conv_lhs => rw [hu]
  exact (isDelaySolution_delayOrbit F u).iterate_delayStep n

/-- Fixed points of `delayStep F` are precisely the constant tuples `fun _ ↦ c` at diagonal
equilibria `F (fun _ ↦ c) = c`. -/
theorem isFixedPt_delayStep_iff {F : (Fin (m + 1) → α) → α} {u : Fin (m + 1) → α} :
    Function.IsFixedPt (delayStep F) u ↔ ∃ c, u = (fun _ ↦ c) ∧ F (fun _ ↦ c) = c := by
  constructor
  · intro hfix
    have hconst : ∀ (k : ℕ) (hk : k < m + 1), u ⟨k, hk⟩ = u 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        let j : Fin m := ⟨k, by omega⟩
        have hstep : u j.succ = u j.castSucc := by
          simpa only [delayStep_castSucc] using congr_fun hfix j.castSucc
        have hsucc : u ⟨k + 1, hk⟩ = u j.succ := rfl
        rw [hsucc, hstep]; exact ih (by omega)
    have hu : u = fun _ ↦ u 0 := funext fun i ↦ hconst i.val i.isLt
    have hlast : F u = u (Fin.last m) := by
      simpa only [delayStep_last] using congr_fun hfix (Fin.last m)
    refine ⟨u 0, hu, ?_⟩
    calc F (fun _ ↦ u 0) = F u := by rw [← hu]
      _ = u (Fin.last m) := hlast
      _ = u 0 := hconst m (Nat.lt_succ_self m)
  · rintro ⟨c, rfl, hF⟩; ext i; refine Fin.lastCases (by simp [hF]) (fun _ ↦ by simp) i

@[simp] theorem isFixedPt_delayStep_const_iff {F : (Fin (m + 1) → α) → α} {c : α} :
    Function.IsFixedPt (delayStep F) (fun _ ↦ c) ↔ F (fun _ ↦ c) = c := by
  rw [isFixedPt_delayStep_iff]
  refine ⟨fun ⟨c', hc', hFc'⟩ ↦ ?_, fun hF ↦ ⟨c, rfl, hF⟩⟩
  have hcc' : c = c' := congr_fun hc' 0; subst hcc'; exact hFc'

/-- For any delay solution `hy : IsDelaySolution F y` and `p : ℕ`, the initial state vector
`fun i ↦ y i` is `p`-periodic under `delayStep F` if and only if `y` is `p`-periodic. -/
theorem IsDelaySolution.isPeriodicPt_delayStep_iff {F : (Fin (m + 1) → α) → α} {y : ℕ → α}
    (hy : IsDelaySolution F y) {p : ℕ} :
    Function.IsPeriodicPt (delayStep F) p (fun i ↦ y i) ↔ Function.Periodic y p := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, hy.iterate_delayStep]
  refine ⟨fun hinit n ↦ ?_, fun hper ↦ funext fun i ↦ by rw [Nat.add_comm]; exact hper i⟩
  have hshift : (fun k ↦ y (p + k)) = y :=
    calc (fun k ↦ y (p + k))
        = delayOrbit F (fun i : Fin (m + 1) ↦ y (p + i)) :=
          eq_delayOrbit_of_isDelaySolution (hy.shift p)
      _ = delayOrbit F (fun i : Fin (m + 1) ↦ y i) := by rw [hinit]
      _ = y := (eq_delayOrbit_of_isDelaySolution hy).symm
  rw [Nat.add_comm]; exact congr_fun hshift n

/-- For any delay solution `hy : IsDelaySolution F y` and `p : ℕ`, the minimal period of
`fun i ↦ y i` under `delayStep F` divides `p` if and only if `y` is `p`-periodic. -/
theorem IsDelaySolution.minimalPeriod_delayStep_dvd_iff {F : (Fin (m + 1) → α) → α} {y : ℕ → α}
    (hy : IsDelaySolution F y) {p : ℕ} :
    Function.minimalPeriod (delayStep F) (fun i ↦ y i) ∣ p ↔ Function.Periodic y p := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, hy.isPeriodicPt_delayStep_iff]

/-- For any delay solution `hy : IsDelaySolution F y` and positive integer `hp : 0 < p`, the
minimal period of `fun i ↦ y i` under `delayStep F` equals `p` if and only if `y` is `p`-periodic
and not `d`-periodic for any `0 < d < p`. -/
theorem IsDelaySolution.minimalPeriod_delayStep_eq_iff {F : (Fin (m + 1) → α) → α} {y : ℕ → α}
    (hy : IsDelaySolution F y) {p : ℕ} (hp : 0 < p) :
    Function.minimalPeriod (delayStep F) (fun i ↦ y i) = p ↔
      Function.Periodic y p ∧ ∀ d, 0 < d → d < p → ¬ Function.Periodic y d := by
  constructor
  · intro heq
    refine ⟨hy.minimalPeriod_delayStep_dvd_iff.mp (heq ▸ dvd_rfl), fun d hd0 hdp hd_per ↦ ?_⟩
    have hdvd := hy.minimalPeriod_delayStep_dvd_iff.mpr hd_per
    rw [heq] at hdvd; exact (Nat.le_of_dvd hd0 hdvd).not_gt hdp
  · rintro ⟨hper, hmin⟩
    have hper_pt := hy.isPeriodicPt_delayStep_iff.mpr hper
    have hmp_pos := hper_pt.minimalPeriod_pos hp
    rcases lt_or_eq_of_le (hper_pt.minimalPeriod_le hp) with hlt | heq
    · exact (hmin _ hmp_pos hlt (hy.minimalPeriod_delayStep_dvd_iff.mp dvd_rfl)).elim
    · exact heq

end DelayStep

/-! ### 3. Linearized delay shift, Fréchet derivative, and companion matrix representation -/

section DelayStepLinear

/-- Continuous `ℝ`-linear delay shift operator `(v₀, …, vₘ) ↦ (v₁, …, vₘ, L v)` associated to a
continuous linear functional `L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ`. -/
@[expose] def delayStepLinear {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (m + 1) ↦
    if h : (i : ℕ) < m then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) ⟨(i : ℕ) + 1, by omega⟩
    else L

/-- Definitional unfolding of `Dynamics.delayStepLinear`. -/
theorem delayStepLinear_def {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) :
    delayStepLinear L = ContinuousLinearMap.pi fun i : Fin (m + 1) ↦
      if h : (i : ℕ) < m then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) ⟨(i : ℕ) + 1, by omega⟩
      else L := rfl

/-- Coercing `delayStepLinear L` to a function coincides with `delayStep L`. -/
theorem coe_delayStepLinear {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) :
    ⇑(delayStepLinear L) = delayStep L := by
  ext v i; rw [delayStepLinear_def, ContinuousLinearMap.pi_apply, delayStep_apply]
  split_ifs <;> rfl

/-- Coordinatewise evaluation formula for `Dynamics.delayStepLinear`. -/
theorem delayStepLinear_apply {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) (v : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    delayStepLinear L v i = if h : (i : ℕ) < m then v ⟨(i : ℕ) + 1, by omega⟩ else L v := by
  rw [coe_delayStepLinear, delayStep_apply]

@[simp, grind =] theorem delayStepLinear_castSucc {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
    (v : Fin (m + 1) → ℝ) (i : Fin m) : delayStepLinear L v i.castSucc = v i.succ := by
  rw [coe_delayStepLinear, delayStep_castSucc]

@[simp, grind =] theorem delayStepLinear_last {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
    (v : Fin (m + 1) → ℝ) : delayStepLinear L v (Fin.last m) = L v := by
  rw [coe_delayStepLinear, delayStep_last]

end DelayStepLinear

end Dynamics

namespace HasFDerivAt

/-- If `F : (Fin (m + 1) → ℝ) → ℝ` has Fréchet derivative `L` at `u`, then `Dynamics.delayStep F`
has Fréchet derivative `Dynamics.delayStepLinear L` at `u`. -/
theorem delayStep {m : ℕ} {F : (Fin (m + 1) → ℝ) → ℝ}
    {L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ} {u : Fin (m + 1) → ℝ} (hF : HasFDerivAt F L u) :
    HasFDerivAt (Dynamics.delayStep F) (Dynamics.delayStepLinear L) u := by
  rw [Dynamics.delayStepLinear_def]
  change HasFDerivAt (fun x i ↦ Dynamics.delayStep F x i) _ u
  rw [hasFDerivAt_pi]; intro i
  by_cases hi : (i : ℕ) < m
  · simp only [hi, ↓reduceDIte]
    have hfun : (fun x : Fin (m + 1) → ℝ ↦ Dynamics.delayStep F x i) =
        fun x ↦ x ⟨(i : ℕ) + 1, by omega⟩ := funext fun x ↦ by simp [Dynamics.delayStep_apply, hi]
    rw [hfun]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
      ⟨(i : ℕ) + 1, by omega⟩).hasFDerivAt
  · simp only [hi, ↓reduceDIte]
    have hfun : (fun x : Fin (m + 1) → ℝ ↦ Dynamics.delayStep F x i) = F :=
      funext fun x ↦ by simp [Dynamics.delayStep_apply, hi]
    rw [hfun]; exact hF

end HasFDerivAt

namespace Dynamics

section DelayStepLinear

/-- In the standard basis of `Fin (m + 1) → ℝ`, the matrix of `delayStepLinear L` is the row
Frobenius companion matrix `Matrix.rowCompanion (fun j ↦ L (Pi.single j 1))`. -/
theorem toMatrix'_delayStepLinear {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) :
    LinearMap.toMatrix' (delayStepLinear L).toLinearMap =
      Matrix.rowCompanion (fun j ↦ L (Pi.single j 1)) := by
  ext i j; rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [delayStepLinear_last, Matrix.rowCompanion_last_apply]
  · rw [delayStepLinear_castSucc, Matrix.rowCompanion_castSucc_apply, Pi.single_apply]
    by_cases hjk : j = k.succ <;> simp [hjk, eq_comm]

/-- The characteristic polynomial of the standard-basis matrix of `delayStepLinear L` is
`X ^ (m + 1) - ∑ j : Fin (m + 1), C (L (Pi.single j 1)) * X ^ (j : ℕ)`. -/
theorem charpoly_toMatrix'_delayStepLinear {m : ℕ} (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) :
    (LinearMap.toMatrix' (delayStepLinear L).toLinearMap).charpoly =
      Polynomial.X ^ (m + 1) -
        ∑ j : Fin (m + 1), Polynomial.C (L (Pi.single j 1)) * Polynomial.X ^ (j : ℕ) := by
  rw [toMatrix'_delayStepLinear, Matrix.charpoly_rowCompanion]

end DelayStepLinear

/-! ### 4. Characteristic-root stability criterion for delay equilibria -/

section DelayLinearizationCriteria

variable {m : ℕ} {F : (Fin (m + 1) → ℝ) → ℝ} {xstar : ℝ} {L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ}

/-- **Delay characteristic-root stability theorem**: if `F (fun _ ↦ xstar) = xstar`,
`HasFDerivAt F L (fun _ ↦ xstar)`, and every complex root `μ : ℂ` of
`X ^ (m + 1) - ∑ j, C (L (Pi.single j 1)) * X ^ (j : ℕ)` satisfies `‖μ‖ < 1`, then
`fun _ ↦ xstar` is discrete-time locally asymptotically stable under `delayStep F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayStep_of_charpoly_roots_lt_one
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hroots : ∀ μ : ℂ,
      Polynomial.aeval μ
        (Polynomial.X ^ (m + 1) -
          ∑ j : Fin (m + 1), Polynomial.C (L (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)) = 0 →
      ‖μ‖ < 1) :
    IsDiscreteLocallyAsymptoticallyStable (delayStep F) (fun _ ↦ xstar) := by
  have hstep_fix : delayStep F (fun _ ↦ xstar) = fun _ ↦ xstar :=
    isFixedPt_delayStep_const_iff.mpr hfix
  have hschur : (LinearMap.toMatrix' (delayStepLinear L).toLinearMap).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; intro μ hμ
    rw [Matrix.mem_spectrum_map_ofRealHom_iff_aeval_charpoly,
      charpoly_toMatrix'_delayStepLinear] at hμ
    exact hroots μ hμ
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix' hstep_fix hF.delayStep
    hschur

end DelayLinearizationCriteria

end Dynamics
