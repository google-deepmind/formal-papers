module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import PaperLib.Combinatorics.BooleanFunction.FriedgutJunta
import PaperLib.Combinatorics.BooleanFunction.Poincare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Uniform ($p = 1/2$) KKL Coordinate-Influence Inequality

Fourier-analytic proof under standard Lean axioms of the Kahn–Kalai–Linial (KKL) theorem at
$p = 1/2$: combining $(2, 4)$ hypercontractivity (`pBiasedLocalExpect_noise_sq_sq_le` at noise
parameter $\rho = 1/4$) with high-frequency Fourier tail bounds and the discrete Poincaré inequality
yields
$$I_{1/2}(\mathcal{F}) \ge \frac{1}{4}\,\mathrm{Var}_{1/2}(\mathcal{F})\,\log(1 / J)$$
whenever every coordinate influence satisfies $\mathrm{Inf}_x^{(1/2)}(\mathcal{F}) \le J$ ($J > 0$),
together with an 8-bit disjunction sharpness witness showing that no constant $C \ge 4$ can hold
universally.

## Main declarations

- `BooleanFunction.pBiasedTotalInf_ge_kkl_half`: KKL inequality at $p = 1/2$ with constant $1/4$.
- `BooleanFunction.exists_kkl_sharpness_constant_lt_four`: sharpness witness on `Fin 8`.

## References

* Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, *A min-max random game on a graph that is not
  a tree*, arXiv:2409.02660 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

private lemma pBiasedPos_half : pBiasedPos (1 / 2 : ℝ) = 1 := by
  rw [pBiasedPos_def]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

private lemma pBiasedNeg_half : pBiasedNeg (1 / 2 : ℝ) = -1 := by
  rw [pBiasedNeg_def]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

private lemma pBiasedCoordDeriv_char_half {X : Type*} [DecidableEq X]
    (x : X) (S A : Finset X) :
    pBiasedCoordDeriv (1 / 2 : ℝ) x (pBiasedChar (1 / 2 : ℝ) S) A =
      if x ∈ S then pBiasedChar (1 / 2 : ℝ) (S.erase x) A else 0 := by
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pBiasedCoordDeriv_def, hsq]
  by_cases hxS : x ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxS h)]
    have hxEr : x ∉ S.erase x := Finset.notMem_erase x S
    have hIns : pBiasedChar (1 / 2 : ℝ) S (insert x A) =
        pBiasedChar (1 / 2 : ℝ) (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert (1 / 2) hxEr, pBiasedChar_insert_notMem (1 / 2) hxEr]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self x A) h), pBiasedPos_half,
        one_mul]
    have hEr : pBiasedChar (1 / 2 : ℝ) S (A.erase x) =
        -pBiasedChar (1 / 2 : ℝ) (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert (1 / 2) hxEr, pBiasedChar_erase_notMem (1 / 2) hxEr]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_erase x A)), pBiasedNeg_half]
      ring
    rw [hIns, hEr]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxS),
      pBiasedChar_insert_notMem (1 / 2) hxS, pBiasedChar_erase_notMem (1 / 2) hxS,
      sub_self, mul_zero]

private lemma sum_filter_mem_eq_sum_filter_notMem_local {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (G : Finset X → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·), G S =
      ∑ T ∈ (Finset.univ : Finset (Finset X)).filter (x ∉ ·), G (insert x T) := by
  symm
  refine Finset.sum_bij (fun T _ ↦ insert x T) (fun T _ ↦ by simp) ?_ ?_ (fun _ _ ↦ rfl)
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using
      congrArg (fun S : Finset X ↦ S.erase x) hEq
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase x, by simp, Finset.insert_erase hS⟩

private lemma pBiasedFourier_coordDeriv_half {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (f : Finset X → ℝ) (T : Finset X) :
    pBiasedFourier (1 / 2 : ℝ) Finset.univ (pBiasedCoordDeriv (1 / 2 : ℝ) x f) T =
      if x ∈ T then 0 else pBiasedFourier (1 / 2 : ℝ) Finset.univ f (insert x T) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hFun : pBiasedCoordDeriv (1 / 2 : ℝ) x f = fun A ↦
      ∑ S ∈ (Finset.univ : Finset X).powerset,
        (if x ∈ S then (0 : ℝ)
          else pBiasedFourier (1 / 2 : ℝ) Finset.univ f (insert x S)) *
          pBiasedChar (1 / 2 : ℝ) S A := by
    funext A
    have hf1 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (insert x A))
    have hf0 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (A.erase x))
    rw [pBiasedCoordDeriv_def, ← hf1, ← hf0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : (∑ S ∈ (Finset.univ : Finset X).powerset,
        Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) *
          (pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedChar (1 / 2 : ℝ) S (insert x A) -
            pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedChar (1 / 2 : ℝ) S (A.erase x))) =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedChar (1 / 2 : ℝ) (S.erase x) A := by
      rw [Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hStep : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) *
          (pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedChar (1 / 2 : ℝ) S (insert x A) -
            pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedChar (1 / 2 : ℝ) S (A.erase x)) =
          pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
            pBiasedCoordDeriv (1 / 2 : ℝ) x (pBiasedChar (1 / 2 : ℝ) S) A := by
        rw [pBiasedCoordDeriv_def]; ring
      rw [hStep, pBiasedCoordDeriv_char_half x S A]
      split_ifs <;> ring
    rw [h1, sum_filter_mem_eq_sum_filter_notMem_local x
      (fun S ↦ pBiasedFourier (1 / 2 : ℝ) Finset.univ f S *
        pBiasedChar (1 / 2 : ℝ) (S.erase x) A),
      Finset.powerset_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, Finset.erase_insert hxS]
  rw [hFun]
  exact pBiasedFourier_sum_char hp0 hp1 Finset.univ _ (Finset.subset_univ T)

private lemma pBiasedLocalExpect_noise_coordDeriv_sq_half {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : ℝ) (x : X) (f : Finset X → ℝ) :
    pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ
      (fun A ↦ pBiasedNoise (1 / 2 : ℝ) ρ Finset.univ (pBiasedCoordDeriv (1 / 2 : ℝ) x f) A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        ρ ^ (2 * (S.card - 1)) * pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [pBiasedLocalExpect_noise_sq hp0 hp1, Finset.powerset_univ,
    sum_filter_mem_eq_sum_filter_notMem_local x
      (fun S ↦ ρ ^ (2 * (S.card - 1)) * pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [pBiasedFourier_coordDeriv_half x f T]
  by_cases hxT : x ∈ T
  · simp [hxT]
  · simp [hxT, Finset.card_insert_of_notMem hxT]

private lemma sum_fourier_sq_mem_eq_coordInf_half {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier (1 / 2 : ℝ) Finset.univ
          (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      (1 / 4 : ℝ) * pBiasedCoordInf (1 / 2 : ℝ) x ℱ := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hLHS : pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ
      (fun A ↦ pBiasedCoordDeriv (1 / 2 : ℝ) x f A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 := by
    rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1, Finset.powerset_univ,
      sum_filter_mem_eq_sum_filter_notMem_local x
        (fun S ↦ pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [pBiasedFourier_coordDeriv_half x f T]
    by_cases hxT : x ∈ T <;> simp [hxT]
  rw [← hLHS, pBiasedCoordInf_def, ← pBiasedLocalExpect_univ_indicator,
    ← pBiasedLocalExpect_const_mul]
  refine pBiasedLocalExpect_congr fun A _ ↦ ?_
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pBiasedCoordDeriv_def, hsq]
  by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;> simp [f, h1, h2] <;> norm_num

private lemma sum_card_mul_fourier_sq_eq_totalInf_half {X : Type*} [Fintype X] [DecidableEq X]
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S : Finset X, (S.card : ℝ) *
        pBiasedFourier (1 / 2 : ℝ) Finset.univ
          (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      (1 / 4 : ℝ) * pBiasedTotalInf (1 / 2 : ℝ) ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  rw [pBiasedTotalInf_def, Finset.mul_sum]
  calc ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2
      = ∑ S : Finset X, ∑ x : X,
          if x ∈ S then pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
    _ = ∑ x : X, (1 / 4 : ℝ) * pBiasedCoordInf (1 / 2 : ℝ) x ℱ :=
        Finset.sum_congr rfl fun x _ ↦ sum_fourier_sq_mem_eq_coordInf_half x ℱ

private lemma variance_eq_sum_erase_empty_half {X : Type*} [Fintype X] [DecidableEq X]
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedMeasure (1 / 2 : ℝ) ℱ * (1 - pBiasedMeasure (1 / 2 : ℝ) ℱ) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).erase ∅,
        pBiasedFourier (1 / 2 : ℝ) Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hExp : pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ f = pBiasedMeasure (1 / 2 : ℝ) ℱ :=
    pBiasedLocalExpect_univ_indicator (1 / 2 : ℝ) ℱ
  have hSq : pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ (fun A ↦ f A ^ 2) =
      pBiasedMeasure (1 / 2 : ℝ) ℱ := by
    rw [← hExp]
    exact pBiasedLocalExpect_congr fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [f, hA]
  have hF0 : pBiasedFourier (1 / 2 : ℝ) Finset.univ f ∅ = pBiasedMeasure (1 / 2 : ℝ) ℱ := by
    rw [pBiasedFourier_empty, hExp]
  have hP := pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1 Finset.univ f
  rw [hSq, Finset.powerset_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hF0] at hP
  linarith

private lemma poincare_half {X : Type*} [Fintype X] (ℱ : Set (Finset X)) :
    pBiasedMeasure (1 / 2 : ℝ) ℱ * (1 - pBiasedMeasure (1 / 2 : ℝ) ℱ) ≤
      (1 / 4 : ℝ) * pBiasedTotalInf (1 / 2 : ℝ) ℱ := by
  classical
  rw [variance_eq_sum_erase_empty_half ℱ, ← sum_card_mul_fourier_sq_eq_totalInf_half ℱ]
  have hSub : (Finset.univ : Finset (Finset X)).erase ∅ ⊆ Finset.univ := Finset.erase_subset _ _
  refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ by positivity)
  have hNe : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  have hCard : (1 : ℝ) ≤ (S.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.ne_empty_iff_nonempty.mp hNe).card_pos
  nlinarith [sq_nonneg (pBiasedFourier (1 / 2 : ℝ) Finset.univ
    (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S)]

private lemma low_degree_coord_half {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (hM : 1 ≤ M) (x : X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    {J : ℝ} (hJ : 0 ≤ J) (hInf : pBiasedCoordInf (1 / 2 : ℝ) x ℱ ≤ J) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier (1 / 2 : ℝ) Finset.univ
          (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 ≤
      (16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J * pBiasedCoordInf (1 / 2 : ℝ) x ℱ := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set ρ : ℝ := 1 / 4
  have hρ : ρ ^ 2 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) / 4 := by norm_num [ρ]
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set g : Finset X → ℝ := pBiasedCoordDeriv (1 / 2 : ℝ) x f
  set P : Set (Finset X) := {A | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)}
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgSq : ∀ A ∈ (Finset.univ : Finset X).powerset,
      g A ^ 2 = if A ∈ P then (1 / 2 : ℝ) ^ 2 else 0 := fun A _ ↦ by
    dsimp only [g]
    rw [pBiasedCoordDeriv_def, hsq]
    by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;> simp [f, P, h1, h2]
  have hDual := pBiasedLocalExpect_noise_sq_sq_le hp0 hp1 hρ Finset.univ P g hgSq
  rw [pBiasedLocalExpect_univ_indicator, ← pBiasedCoordInf_def] at hDual
  set E2 := pBiasedLocalExpect (1 / 2 : ℝ) Finset.univ
    (fun A ↦ pBiasedNoise (1 / 2 : ℝ) ρ Finset.univ g A ^ 2)
  set Ix := pBiasedCoordInf (1 / 2 : ℝ) x ℱ
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hE2Le : E2 ≤ (1 / 4 : ℝ) * Real.sqrt J * Ix := by
    have hSqLe : E2 ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt J * Ix) ^ 2 := by
      calc E2 ^ 2 ≤ (1 / 2 : ℝ) ^ 4 * Ix ^ 3 := hDual
        _ = (1 / 16 : ℝ) * Ix ^ 2 * Ix := by ring
        _ ≤ (1 / 16 : ℝ) * Ix ^ 2 * J := mul_le_mul_of_nonneg_left hInf (by positivity)
        _ = ((1 / 4 : ℝ) * Real.sqrt J * Ix) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hJ]; ring
    have hE2nn : 0 ≤ E2 := pBiasedLocalExpect_nonneg hpIcc Finset.univ fun _ _ ↦ sq_nonneg _
    have hIxnn : 0 ≤ Ix := pBiasedCoordInf_nonneg hpIcc x ℱ
    have hRnn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt J * Ix :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg J)) hIxnn
    nlinarith
  have hE2Eq : E2 = ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
      ρ ^ (2 * (S.card - 1)) * pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 :=
    pBiasedLocalExpect_noise_coordDeriv_sq_half ρ x f
  have hLow : ρ ^ (2 * (M - 1)) *
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 ≤ E2 := by
    rw [hE2Eq, Finset.mul_sum]
    have hSub : (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M) ⊆
        (Finset.univ : Finset (Finset X)).filter (x ∈ ·) := fun S hS ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ by positivity)
    have hSM : S.card ≤ M := (Finset.mem_filter.mp hS).2.2
    have hPow : ρ ^ (2 * (M - 1)) ≤ ρ ^ (2 * (S.card - 1)) :=
      pow_le_pow_of_le_one (by norm_num [ρ]) (by norm_num [ρ]) (by omega)
    exact mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
  have hInv : (ρ ^ (2 * (M - 1)))⁻¹ = (16 : ℝ) ^ (M - 1) := by
    rw [pow_mul, show ρ ^ 2 = (16 : ℝ)⁻¹ by norm_num [ρ], inv_pow, inv_inv]
  calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
          pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2
      = (ρ ^ (2 * (M - 1)))⁻¹ * (ρ ^ (2 * (M - 1)) *
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
            pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num [ρ])), one_mul]
    _ ≤ (16 : ℝ) ^ (M - 1) * E2 := by
        rw [hInv]; exact mul_le_mul_of_nonneg_left hLow (by positivity)
    _ ≤ (16 : ℝ) ^ (M - 1) * ((1 / 4 : ℝ) * Real.sqrt J * Ix) :=
        mul_le_mul_of_nonneg_left hE2Le (by positivity)
    _ = (16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J * Ix := by ring

private lemma natCast_add_one_mul_third_pow_le (M : ℕ) :
    ((M + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ M ≤ 4 / 3 := by
  induction M with
  | zero => norm_num
  | succ k ih =>
    have h3k : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
    have hstep : ((k + 2 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k := by
      rw [pow_succ']
      push_cast
      nlinarith
    exact hstep.trans ih

/-- **KKL inequality at $p = 1/2$**: for any set family $\mathcal{F} \subseteq \mathcal{P}(X)$ on
a finite type $X$ and any upper bound $J > 0$ on every coordinate influence
$\mathrm{Inf}_x^{(1/2)}(\mathcal{F})$,
$$\frac{1}{4}\,\mathrm{Var}_{1/2}(\mathcal{F})\,\log(1 / J) \le I_{1/2}(\mathcal{F}).$$ -/
theorem pBiasedTotalInf_ge_kkl_half {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    {J : ℝ} (hJ : 0 < J) (hInf : ∀ x : X, pBiasedCoordInf (1 / 2) x ℱ ≤ J) :
    (1 / 4 : ℝ) * (pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ)) *
        Real.log (1 / J) ≤
      pBiasedTotalInf (1 / 2) ℱ := by
  classical
  have hpIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hVarNN : 0 ≤ pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ) :=
    mul_nonneg (pBiasedMeasure_nonneg hpIcc ℱ) (sub_nonneg.mpr (pBiasedMeasure_le_one hpIcc ℱ))
  have hPoincare := poincare_half ℱ
  by_cases hBigJ : Real.log (1 / J) ≤ 16
  · have hMul : (1 / 4 : ℝ) * (pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ)) *
        Real.log (1 / J) ≤
        4 * (pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ)) := by
      nlinarith
    linarith
  · push Not at hBigJ
    set L := Real.log (1 / J)
    set M := Nat.floor (L / 8)
    have hMLt : (1 : ℝ) < L / 8 := by linarith
    have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hMLt.le)
    have hMReal : (M : ℝ) ≤ L / 8 := Nat.floor_le (by positivity)
    have hMGt : L / 8 < (M + 1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (L / 8)
    set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
    have hSplit :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).erase ∅,
            pBiasedFourier (1 / 2) Finset.univ f S ^ 2 =
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2 +
            ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ M < S.card),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2 := by
      rw [← Finset.sum_union]
      · congr 1
        ext S
        simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        constructor
        · intro hNe
          have hPos : 1 ≤ S.card := (Finset.ne_empty_iff_nonempty.mp hNe).card_pos
          by_cases hLe : S.card ≤ M
          · exact Or.inl ⟨hPos, hLe⟩
          · exact Or.inr (Nat.lt_of_not_le hLe)
        · rintro (⟨hPos, _⟩ | hGt)
          · exact (Finset.card_ne_zero.mp (Nat.ne_of_gt hPos)).ne_empty
          · have hS : 0 < S.card := lt_of_le_of_lt (Nat.zero_le M) hGt
            exact (Finset.card_ne_zero.mp (Nat.ne_of_gt hS)).ne_empty
      · refine Finset.disjoint_left.mpr fun S h1 h2 ↦ ?_
        have hLe := (Finset.mem_filter.mp h1).2.2
        have hGt := (Finset.mem_filter.mp h2).2
        omega
    have hHigh :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ M < S.card),
            pBiasedFourier (1 / 2) Finset.univ f S ^ 2 ≤
          1 / (4 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ := by
      have hMulM : ((M + 1 : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ M < S.card),
            pBiasedFourier (1 / 2) Finset.univ f S ^ 2 ≤
          (1 / 4 : ℝ) * pBiasedTotalInf (1 / 2) ℱ := by
        rw [Finset.mul_sum]
        calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ M < S.card),
                ((M + 1 : ℕ) : ℝ) * pBiasedFourier (1 / 2) Finset.univ f S ^ 2
            ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ M < S.card),
                (S.card : ℝ) * pBiasedFourier (1 / 2) Finset.univ f S ^ 2 := by
              refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact Nat.cast_le.mpr (Finset.mem_filter.mp hS).2
          _ ≤ ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier (1 / 2) Finset.univ f S ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
          _ = (1 / 4 : ℝ) * pBiasedTotalInf (1 / 2) ℱ :=
              sum_card_mul_fourier_sq_eq_totalInf_half ℱ
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by positivity)]
      linarith
    have hSqrtJ : Real.sqrt J ≤ Real.exp (-4 * (M : ℝ)) := by
      have h8M : 8 * (M : ℝ) ≤ L := by linarith
      have hExp : Real.exp (8 * (M : ℝ)) ≤ 1 / J := by
        calc Real.exp (8 * (M : ℝ)) ≤ Real.exp L := Real.exp_le_exp.mpr h8M
          _ = 1 / J := Real.exp_log (one_div_pos.mpr hJ)
      have hJLe : J ≤ Real.exp (-8 * (M : ℝ)) := by
        have h1 := one_div_le_one_div_of_le (Real.exp_pos _) hExp
        simpa [one_div_one_div, Real.exp_neg] using h1
      calc Real.sqrt J ≤ Real.sqrt (Real.exp (-8 * (M : ℝ))) := Real.sqrt_le_sqrt hJLe
        _ = Real.exp (-4 * (M : ℝ)) := by
            rw [show (-8 : ℝ) * (M : ℝ) = 2 * (-4 * (M : ℝ)) by ring,
              Real.sqrt_eq_rpow, ← Real.exp_mul]
            ring_nf
    have hExp4 : 48 < Real.exp 4 := by
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h4
      linarith [show (48 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    have hCoeff : (16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J ≤ 1 / (4 * ((M + 1 : ℕ) : ℝ)) := by
      have h16Exp : (16 : ℝ) ^ M * Real.exp (-4 * (M : ℝ)) ≤ (1 / 3 : ℝ) ^ M := by
        have hBase : (16 : ℝ) * Real.exp (-4) ≤ 1 / 3 := by
          rw [Real.exp_neg]
          have hInv : (Real.exp 4)⁻¹ ≤ (48 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hExp4.le
          linarith [show (16 : ℝ) * (48 : ℝ)⁻¹ = 1 / 3 by norm_num]
        calc (16 : ℝ) ^ M * Real.exp (-4 * (M : ℝ))
            = (16 : ℝ) ^ M * (Real.exp (-4)) ^ M := by
              rw [← Real.exp_natCast_mul, mul_comm (M : ℝ) (-4)]
          _ = (16 * Real.exp (-4)) ^ M := (mul_pow _ _ _).symm
          _ ≤ (1 / 3 : ℝ) ^ M := by gcongr
      have hProd : ((M + 1 : ℕ) : ℝ) * ((16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J) ≤ 1 / 4 := by
        have hPowEq : (16 : ℝ) ^ M = 16 * (16 : ℝ) ^ (M - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hM1, pow_succ']
        calc ((M + 1 : ℕ) : ℝ) * ((16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J)
            ≤ ((M + 1 : ℕ) : ℝ) * ((16 : ℝ) ^ (M - 1) / 4 * Real.exp (-4 * (M : ℝ))) := by
              gcongr
          _ = (1 / 64 : ℝ) * (((M + 1 : ℕ) : ℝ) * ((16 : ℝ) ^ M * Real.exp (-4 * (M : ℝ)))) := by
              rw [hPowEq]; ring
          _ ≤ (1 / 64 : ℝ) * (((M + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ M) := by gcongr
          _ ≤ (1 / 64 : ℝ) * (4 / 3 : ℝ) := by gcongr; exact natCast_add_one_mul_third_pow_le M
          _ ≤ 1 / 4 := by norm_num
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hLow :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
            pBiasedFourier (1 / 2) Finset.univ f S ^ 2 ≤
          1 / (4 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ := by
      have hCover :
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2 ≤
            ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter
                (fun S ↦ x ∈ S ∧ S.card ≤ M),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2 := by
        calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
                pBiasedFourier (1 / 2) Finset.univ f S ^ 2
            ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
                ∑ x : X, if x ∈ S then pBiasedFourier (1 / 2) Finset.univ f S ^ 2 else 0 := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hPos : 0 < S.card := (Finset.mem_filter.mp hS).2.1
              obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.mp hPos
              let gX : X → ℝ := fun x ↦
                if x ∈ S then pBiasedFourier (1 / 2 : ℝ) Finset.univ f S ^ 2 else 0
              calc pBiasedFourier (1 / 2) Finset.univ f S ^ 2
                  = gX x₀ := by simp [gX, hx₀S]
                _ ≤ ∑ x : X, gX x :=
                    Finset.single_le_sum (fun x _ ↦ by dsimp [gX]; split_ifs <;> positivity)
                      (Finset.mem_univ x₀)
          _ = ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter
                  (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
                if x ∈ S then pBiasedFourier (1 / 2) Finset.univ f S ^ 2 else 0 := Finset.sum_comm
          _ ≤ ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter
                  (fun S ↦ x ∈ S ∧ S.card ≤ M),
                pBiasedFourier (1 / 2) Finset.univ f S ^ 2 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
              intro S hS
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
              exact ⟨hS.2, hS.1.2⟩
      calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2
          ≤ ∑ x : X, ((16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J *
              pBiasedCoordInf (1 / 2 : ℝ) x ℱ) :=
            hCover.trans (Finset.sum_le_sum fun x _ ↦
              low_degree_coord_half hM1 x ℱ hJ.le (hInf x))
        _ = (16 : ℝ) ^ (M - 1) / 4 * Real.sqrt J * pBiasedTotalInf (1 / 2) ℱ := by
            rw [← Finset.mul_sum, ← pBiasedTotalInf_def]
        _ ≤ 1 / (4 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ :=
            mul_le_mul_of_nonneg_right hCoeff (pBiasedTotalInf_nonneg hpIcc ℱ)
    have hTotal : pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ) ≤
        1 / (2 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ := by
      rw [variance_eq_sum_erase_empty_half ℱ, hSplit]
      calc (∑ S ∈ Finset.univ.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ M),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2) +
            ∑ S ∈ Finset.univ.filter (fun S ↦ M < S.card),
              pBiasedFourier (1 / 2) Finset.univ f S ^ 2
          ≤ 1 / (4 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ +
            1 / (4 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ :=
            add_le_add hLow hHigh
        _ = 1 / (2 * ((M + 1 : ℕ) : ℝ)) * pBiasedTotalInf (1 / 2) ℱ := by ring
    have hInvBound : 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤ 4 / L := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    have hVarLe : pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ) ≤
        (4 / L) * pBiasedTotalInf (1 / 2) ℱ :=
      hTotal.trans (mul_le_mul_of_nonneg_right hInvBound (pBiasedTotalInf_nonneg hpIcc ℱ))
    have hStep : (pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ)) * L ≤
        (4 / L * pBiasedTotalInf (1 / 2) ℱ) * L :=
      mul_le_mul_of_nonneg_right hVarLe (by linarith)
    rw [mul_assoc (4 / L), mul_comm (pBiasedTotalInf (1 / 2) ℱ) L, ← mul_assoc (4 / L),
      div_mul_cancel₀ _ (by linarith)] at hStep
    linarith

/-- Sharpness witness for the $p = 1/2$ KKL inequality: on `Fin 8`, the 8-bit disjunction family
`hittingFamily Finset.univ` shows that no constant $C \ge 4$ can hold universally in place of
$1/4$ in `BooleanFunction.pBiasedTotalInf_ge_kkl_half`. -/
theorem exists_kkl_sharpness_constant_lt_four :
    ∃ (ℱ : Set (Finset (Fin 8))) (J : ℝ),
      0 < J ∧ (∀ x : Fin 8, pBiasedCoordInf (1 / 2) x ℱ ≤ J) ∧
      pBiasedTotalInf (1 / 2) ℱ <
        4 * (pBiasedMeasure (1 / 2) ℱ * (1 - pBiasedMeasure (1 / 2) ℱ)) * Real.log (1 / J) := by
  let ℱ : Set (Finset (Fin 8)) := hittingFamily Finset.univ
  let J : ℝ := 1 / 128
  have hMeas : pBiasedMeasure (1 / 2) ℱ = 255 / 256 := by
    rw [pBiasedMeasure_hittingFamily, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hTot : pBiasedTotalInf (1 / 2) ℱ = 1 / 16 := by
    rw [pBiasedTotalInf_hittingFamily, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hCoord : ∀ x : Fin 8, pBiasedCoordInf (1 / 2) x ℱ ≤ J := fun x ↦ by
    rw [pBiasedCoordInf_upperSet_eq (isUpperSet_hittingFamily Finset.univ)]
    have hSet : {B : Finset (Fin 8) |
        insert x B ∈ hittingFamily (Finset.univ : Finset (Fin 8)) ∧
          B.erase x ∉ hittingFamily (Finset.univ : Finset (Fin 8))} =
        {B : Finset (Fin 8) | Disjoint B (Finset.univ.erase x)} := by
      ext B
      simp only [Set.mem_ofPred_eq, mem_hittingFamily_iff, Finset.mem_univ, true_and,
        Finset.disjoint_right, Finset.mem_erase]
      refine ⟨fun ⟨_, hNo⟩ j ⟨hjx, _⟩ hB ↦ hNo ⟨j, hjx, hB⟩,
        fun hDisj ↦ ⟨⟨x, Finset.mem_insert_self x B⟩,
          fun ⟨j, hjx, hjB⟩ ↦ hDisj ⟨hjx, trivial⟩ hjB⟩⟩
    rw [hSet, pBiasedMeasure_disjoint_from,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    norm_num [J]
  have hLog : Real.log (1 / J) = 7 * Real.log 2 := by
    rw [show (1 : ℝ) / J = (2 : ℝ) ^ 7 by norm_num [J], Real.log_pow]
    norm_num
  have hLog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  refine ⟨ℱ, J, by norm_num [J], hCoord, ?_⟩
  rw [hMeas, hTot, hLog]
  nlinarith

end BooleanFunction
