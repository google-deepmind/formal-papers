/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Analysis.Convex.Deriv

/-!
# Griffiths–Hurst–Sherman Inequality and Magnetization Concavity for Ising Models

Finite-volume spin third cumulant (three-point Ursell function), the Griffiths–Hurst–Sherman
(GHS) inequality for ferromagnetic Ising models with nonnegative external magnetic fields,
external-field derivative identities for magnetization and pairwise susceptibility,
susceptibility antitonicity and magnetization concavity along nonnegative field rays, and
concrete `Fin 2` witnesses for strict negativity and sharpness of the nonnegative
external-field hypothesis.

## Main definitions

* `ProbabilityTheory.isingSpinThirdCumulant`: three-point spin cumulant (Ursell function)
  $u_3(\beta, J, h; i, j, k)$.

## Main results

* `ProbabilityTheory.isingSpinThirdCumulant_def`,
  `ProbabilityTheory.isingSpinThirdCumulant_comm_left`,
  `ProbabilityTheory.isingSpinThirdCumulant_comm_right`,
  `ProbabilityTheory.isingSpinThirdCumulant_eq_centered`,
  `ProbabilityTheory.isingSpinThirdCumulant_neg_field`,
  `ProbabilityTheory.isingSpinThirdCumulant_zero_field`: unfolding, site symmetry,
  centered-moment representation, oddness under external-field reversal, and vanishing at zero
  external field.
* `ProbabilityTheory.ghs_inequality`: the Griffiths–Hurst–Sherman inequality
  $u_3(\beta, J, h; i, j, k) \le 0$ for $\beta \ge 0$, ferromagnetic couplings $J$, and
  nonnegative external magnetic fields $h \ge 0$.
* `ProbabilityTheory.hasDerivAt_isingMagnetization_line`,
  `ProbabilityTheory.hasDerivAt_isingMagnetization_update`,
  `ProbabilityTheory.hasDerivAt_isingMagnetization_update_zero`,
  `ProbabilityTheory.hasDerivAt_isingSpinCov_line`,
  `ProbabilityTheory.hasDerivAt_deriv_isingMagnetization_line`,
  `ProbabilityTheory.deriv_deriv_isingMagnetization_eq`: first- and second-order external-field
  derivative identities for magnetization and pairwise susceptibility.
* `ProbabilityTheory.deriv_deriv_isingMagnetization_nonpos`,
  `ProbabilityTheory.antitoneOn_isingSpinCov_line`,
  `ProbabilityTheory.concaveOn_isingMagnetization_line`: nonpositivity of mixed second partials,
  susceptibility antitonicity, and magnetization concavity along nonnegative external-field rays.
* `ProbabilityTheory.exists_nontrivial_ghs_strict_neg`,
  `ProbabilityTheory.exists_nontrivial_ghs_pos_of_neg_field`: nontrivial `Fin 2` witnesses for
  strict negativity and sharpness of the $h \ge 0$ hypothesis.

## References

* R. B. Griffiths, C. A. Hurst, and S. Sherman, "Concavity of magnetization of an Ising
  ferromagnet in a positive external field", *J. Math. Phys.* **11** (1970), 790–795,
  doi:10.1063/1.1665211.
* J. Ginibre, "General formulation of Griffiths' inequalities", *Comm. Math. Phys.* **16**
  (1970), 310–328, doi:10.1007/BF01646537.
* J. L. Lebowitz, "GHS and other inequalities", *Comm. Math. Phys.* **35** (1974), 87–92,
  doi:10.1007/BF01646608.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, doi:10.1017/9781316882603.
* B. Simon, *The Statistical Mechanics of Lattice Gases, Volume I*, Princeton University
  Press, 1993, doi:10.1515/9781400863433.
* Diego Alberici, Pierluigi Contucci, Emanuele Mingione, Filippo Zimmaro, *Ferromagnetic Ising
  Model on multiregular random graphs*, arXiv:2403.14307 (2024) (source licensed under CC BY
  4.0).

## Tags

Ising model, GHS inequality, Ursell function, third cumulant, concavity, statistical mechanics
-/

public section

namespace ProbabilityTheory

open Finset Filter Matrix MeasureTheory

section ThirdCumulant

variable {V : Type*} [Fintype V]

/-- Three-point spin cumulant (Ursell function) of a finite-volume Ising model:
$u_3(i, j, k) = \langle \sigma_i \sigma_j \sigma_k \rangle +
2 \langle \sigma_i \rangle \langle \sigma_j \rangle \langle \sigma_k \rangle -
\langle \sigma_i \rangle \langle \sigma_j \sigma_k \rangle -
\langle \sigma_j \rangle \langle \sigma_i \sigma_k \rangle -
\langle \sigma_k \rangle \langle \sigma_i \sigma_j \rangle$. -/
@[expose]
noncomputable def isingSpinThirdCumulant (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) : ℝ :=
  isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) +
    2 * isingExpect β J h (fun ω ↦ isingSpin (ω i)) * isingExpect β J h (fun ω ↦ isingSpin (ω j)) *
      isingExpect β J h (fun ω ↦ isingSpin (ω k)) -
    isingExpect β J h (fun ω ↦ isingSpin (ω i)) *
      isingExpect β J h (fun ω ↦ isingSpin (ω j) * isingSpin (ω k)) -
    isingExpect β J h (fun ω ↦ isingSpin (ω j)) *
      isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω k)) -
    isingExpect β J h (fun ω ↦ isingSpin (ω k)) *
      isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j))

/-- Definitional unfolding of `isingSpinThirdCumulant`. -/
theorem isingSpinThirdCumulant_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    isingSpinThirdCumulant β J h i j k =
      isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) +
        2 * isingExpect β J h (fun ω ↦ isingSpin (ω i)) *
          isingExpect β J h (fun ω ↦ isingSpin (ω j)) *
          isingExpect β J h (fun ω ↦ isingSpin (ω k)) -
        isingExpect β J h (fun ω ↦ isingSpin (ω i)) *
          isingExpect β J h (fun ω ↦ isingSpin (ω j) * isingSpin (ω k)) -
        isingExpect β J h (fun ω ↦ isingSpin (ω j)) *
          isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω k)) -
        isingExpect β J h (fun ω ↦ isingSpin (ω k)) *
          isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j)) := rfl

/-- The spin third cumulant is symmetric in its first two site arguments. -/
theorem isingSpinThirdCumulant_comm_left (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    isingSpinThirdCumulant β J h i j k = isingSpinThirdCumulant β J h j i k := by
  simp only [isingSpinThirdCumulant_def]
  rw [show (fun ω : V → Bool ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) =
      fun ω ↦ isingSpin (ω j) * isingSpin (ω i) * isingSpin (ω k) from funext fun _ ↦ by ring,
    show (fun ω : V → Bool ↦ isingSpin (ω i) * isingSpin (ω j)) =
      fun ω ↦ isingSpin (ω j) * isingSpin (ω i) from funext fun _ ↦ by ring]; ring

/-- The spin third cumulant is symmetric in its last two site arguments. -/
theorem isingSpinThirdCumulant_comm_right (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    isingSpinThirdCumulant β J h i j k = isingSpinThirdCumulant β J h i k j := by
  simp only [isingSpinThirdCumulant_def]
  rw [show (fun ω : V → Bool ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) =
      fun ω ↦ isingSpin (ω i) * isingSpin (ω k) * isingSpin (ω j) from funext fun _ ↦ by ring,
    show (fun ω : V → Bool ↦ isingSpin (ω j) * isingSpin (ω k)) =
      fun ω ↦ isingSpin (ω k) * isingSpin (ω j) from funext fun _ ↦ by ring]; ring

/-- Centered-moment representation of the third spin cumulant:
$u_3(i, j, k) = \langle (\sigma_i - \langle \sigma_i \rangle)(\sigma_j - \langle \sigma_j \rangle)
(\sigma_k - \langle \sigma_k \rangle) \rangle$. -/
theorem isingSpinThirdCumulant_eq_centered (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    isingSpinThirdCumulant β J h i j k =
      isingExpect β J h (fun ω ↦
        (isingSpin (ω i) - isingExpect β J h (fun η ↦ isingSpin (η i))) *
        (isingSpin (ω j) - isingExpect β J h (fun η ↦ isingSpin (η j))) *
        (isingSpin (ω k) - isingExpect β J h (fun η ↦ isingSpin (η k)))) := by
  set mi := isingExpect β J h (fun η ↦ isingSpin (η i))
  set mj := isingExpect β J h (fun η ↦ isingSpin (η j))
  set mk := isingExpect β J h (fun η ↦ isingSpin (η k))
  rw [show (fun ω : V → Bool ↦ (isingSpin (ω i) - mi) * (isingSpin (ω j) - mj) *
        (isingSpin (ω k) - mk)) = fun ω ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k) -
      mi * (isingSpin (ω j) * isingSpin (ω k)) - mj * (isingSpin (ω i) * isingSpin (ω k)) -
      mk * (isingSpin (ω i) * isingSpin (ω j)) + (mi * mj) * isingSpin (ω k) +
      (mi * mk) * isingSpin (ω j) + (mj * mk) * isingSpin (ω i) - mi * mj * mk from
    funext fun _ ↦ by ring, isingExpect_def]
  simp only [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const, probReal_univ, one_smul, ← isingExpect_def]
  rw [isingSpinThirdCumulant_def]; ring

private lemma isingExpect_neg_field (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    isingExpect β J (-h) f = isingExpect β J h (fun ω ↦ f (flipConfig ω)) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hsum : ∀ g : (V → Bool) → ℝ, (∑ ω : V → Bool, isingBoltzmannWeight β J (-h) ω * g ω) =
      ∑ ω : V → Bool, isingBoltzmannWeight β J h ω * g (flipConfig ω) := fun g ↦ by
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]; congr 1
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Pi.neg_apply, isingSpin_flipConfig]
    congr 1; congr 1; congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingPartition_def, isingPartition_def]
  have hZ := hsum (fun _ ↦ 1); simp only [mul_one] at hZ; rw [hsum f, hZ]

/-- Under external-field reversal $h \mapsto -h$, the spin third cumulant changes sign:
$u_3(\beta, J, -h; i, j, k) = -u_3(\beta, J, h; i, j, k)$. -/
theorem isingSpinThirdCumulant_neg_field (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    isingSpinThirdCumulant β J (-h) i j k = -isingSpinThirdCumulant β J h i j k := by
  have hneg : ∀ f : (V → Bool) → ℝ, isingExpect β J h (fun ω ↦ -f ω) = -isingExpect β J h f :=
    fun _ ↦ by rw [isingExpect_def, integral_neg, ← isingExpect_def]
  have h1 : ∀ a, isingExpect β J (-h) (fun ω ↦ isingSpin (ω a)) =
      -isingExpect β J h (fun ω ↦ isingSpin (ω a)) := fun _ ↦ by
    rw [isingExpect_neg_field]; simp_rw [isingSpin_flipConfig]; exact hneg _
  have h2 : ∀ a b, isingExpect β J (-h) (fun ω ↦ isingSpin (ω a) * isingSpin (ω b)) =
      isingExpect β J h (fun ω ↦ isingSpin (ω a) * isingSpin (ω b)) := fun _ _ ↦ by
    rw [isingExpect_neg_field]; simp_rw [isingSpin_flipConfig, neg_mul_neg]
  have h3 : isingExpect β J (-h) (fun ω ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) =
      -isingExpect β J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j) * isingSpin (ω k)) := by
    rw [isingExpect_neg_field]
    simp_rw [isingSpin_flipConfig, neg_mul_neg, mul_neg]; exact hneg _
  simp only [isingSpinThirdCumulant_def, h1, h2, h3]; ring

/-- At zero external field $h = 0$, the spin third cumulant vanishes identically for all
inverse temperatures $\beta$ and coupling matrices $J$. -/
theorem isingSpinThirdCumulant_zero_field (β : ℝ) (J : Matrix V V ℝ) (i j k : V) :
    isingSpinThirdCumulant β J 0 i j k = 0 := by
  have h := isingSpinThirdCumulant_neg_field β J 0 i j k; rw [neg_zero] at h; linarith

end ThirdCumulant

section GHSFourReplica

private abbrev QuadBool := Bool × Bool × Bool × Bool

private noncomputable def repCoord : Fin 4 → QuadBool → ℝ
  | 0, s => (isingSpin s.1 + isingSpin s.2.1 + isingSpin s.2.2.1 + isingSpin s.2.2.2) / 2
  | 1, s => (-isingSpin s.1 - isingSpin s.2.1 + isingSpin s.2.2.1 + isingSpin s.2.2.2) / 2
  | 2, s => (isingSpin s.1 - isingSpin s.2.1 + isingSpin s.2.2.1 - isingSpin s.2.2.2) / 2
  | 3, s => (isingSpin s.1 - isingSpin s.2.1 - isingSpin s.2.2.1 + isingSpin s.2.2.2) / 2

private lemma sum_rep_pow_nonneg (a : Fin 4 → ℕ) :
    0 ≤ ∑ s : QuadBool, ∏ k : Fin 4, repCoord k s ^ a k := by
  have h16 : (∑ s : QuadBool, ∏ k : Fin 4, repCoord k s ^ a k) =
      2 ^ a 0 * (1 + (-1 : ℝ) ^ a 0) * (0 : ℝ) ^ a 1 * (0 : ℝ) ^ a 2 * (0 : ℝ) ^ a 3 +
      (0 : ℝ) ^ a 0 * (2 ^ a 1 * (1 + (-1 : ℝ) ^ a 1)) * (0 : ℝ) ^ a 2 * (0 : ℝ) ^ a 3 +
      (0 : ℝ) ^ a 0 * (0 : ℝ) ^ a 1 * (2 ^ a 2 * (1 + (-1 : ℝ) ^ a 2)) * (0 : ℝ) ^ a 3 +
      (0 : ℝ) ^ a 0 * (0 : ℝ) ^ a 1 * (0 : ℝ) ^ a 2 * (2 ^ a 3 * (1 + (-1 : ℝ) ^ a 3)) +
      (1 + (-1 : ℝ) ^ (a 0 + a 3)) * (1 + (-1 : ℝ) ^ (a 1 + a 3)) *
        (1 + (-1 : ℝ) ^ (a 2 + a 3)) := by
    simp only [Fin.prod_univ_four, Fintype.sum_prod_type, Fintype.sum_bool, repCoord,
      isingSpin_true, isingSpin_false]; norm_num
    have h2 : ∀ n : ℕ, (-2 : ℝ) ^ n = (-1 : ℝ) ^ n * 2 ^ n := fun _ ↦ by
      rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
    rcases neg_one_pow_eq_or ℝ (a 3) with hd1 | hd1 <;> simp only [h2, pow_add, hd1] <;> ring
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ 1 + (-1 : ℝ) ^ n := fun n ↦ by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> linarith
  rw [h16]
  have ha0 := hnn (a 0)
  have ha1 := hnn (a 1)
  have ha2 := hnn (a 2)
  have ha3 := hnn (a 3)
  have ha03 := hnn (a 0 + a 3)
  have ha13 := hnn (a 1 + a 3)
  have ha23 := hnn (a 2 + a 3)
  positivity

variable {V : Type*} [Fintype V]

private noncomputable def replicaMono (a : V → Fin 4 → ℕ) (ω : V → QuadBool) : ℝ :=
  ∏ x : V, ∏ k : Fin 4, repCoord k (ω x) ^ a x k

private inductive IsReplicaNonneg : ((V → QuadBool) → ℝ) → Prop
  | mono (a : V → Fin 4 → ℕ) : IsReplicaNonneg (replicaMono a)
  | zero : IsReplicaNonneg (fun _ ↦ 0)
  | add {f g} : IsReplicaNonneg f → IsReplicaNonneg g → IsReplicaNonneg (fun ω ↦ f ω + g ω)
  | smul {r : ℝ} {f} : 0 ≤ r → IsReplicaNonneg f → IsReplicaNonneg (fun ω ↦ r * f ω)

private lemma IsReplicaNonneg.mul {f g : (V → QuadBool) → ℝ}
    (hf : IsReplicaNonneg f) (hg : IsReplicaNonneg g) : IsReplicaNonneg (fun ω ↦ f ω * g ω) := by
  induction hf with
  | mono a₁ =>
    induction hg with
    | mono a₂ =>
      rw [show (fun ω ↦ replicaMono a₁ ω * replicaMono a₂ ω) = replicaMono (a₁ + a₂) from
        funext fun _ ↦ by simp only [replicaMono, ← Finset.prod_mul_distrib, Pi.add_apply, pow_add]]
      exact IsReplicaNonneg.mono _
    | zero => simpa only [mul_zero] using IsReplicaNonneg.zero
    | add _ _ ih1 ih2 => simpa only [mul_add] using IsReplicaNonneg.add ih1 ih2
    | @smul r g' hr _ ih =>
      rw [show (fun ω ↦ replicaMono a₁ ω * (r * g' ω)) = fun ω ↦ r * (replicaMono a₁ ω * g' ω) from
        funext fun _ ↦ by ring]
      exact IsReplicaNonneg.smul hr ih
  | zero => simpa only [zero_mul] using IsReplicaNonneg.zero
  | add _ _ ih1 ih2 => simpa only [add_mul] using IsReplicaNonneg.add ih1 ih2
  | smul hr _ ih => simpa only [mul_assoc] using IsReplicaNonneg.smul hr ih

private lemma IsReplicaNonneg.sum {ι : Type*} (s : Finset ι) {f : ι → (V → QuadBool) → ℝ}
    (hf : ∀ i ∈ s, IsReplicaNonneg (f i)) : IsReplicaNonneg (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsReplicaNonneg.zero
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using IsReplicaNonneg.add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma IsReplicaNonneg.pow {f : (V → QuadBool) → ℝ} (hf : IsReplicaNonneg f) :
    ∀ n : ℕ, IsReplicaNonneg (fun ω ↦ f ω ^ n)
  | 0 => by
    have h0 : (fun ω : V → QuadBool ↦ f ω ^ 0) = replicaMono 0 := funext fun _ ↦ by
      simp [replicaMono]
    rw [h0]; exact IsReplicaNonneg.mono 0
  | n + 1 => by simpa only [pow_succ] using (IsReplicaNonneg.pow hf n).mul hf

private lemma IsReplicaNonneg.rep_at (x : V) (k : Fin 4) :
    IsReplicaNonneg (fun ω : V → QuadBool ↦ repCoord k (ω x)) := by
  classical
  let a : V → Fin 4 → ℕ := Pi.single x (Pi.single k 1)
  suffices h : (fun ω : V → QuadBool ↦ repCoord k (ω x)) = replicaMono a by
    rw [h]; exact IsReplicaNonneg.mono a
  ext ω; simp only [replicaMono, a]
  rw [Finset.prod_eq_single x (fun _ _ hy ↦ by simp [Pi.single_eq_of_ne hy]) (by simp),
    Finset.prod_eq_single k (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

private lemma IsReplicaNonneg.sum_nonneg [DecidableEq V] {f : (V → QuadBool) → ℝ}
    (hf : IsReplicaNonneg f) : 0 ≤ ∑ ω : V → QuadBool, f ω := by
  induction hf with
  | mono a =>
    simp only [replicaMono]
    rw [← Fintype.prod_sum (fun x s ↦ ∏ k : Fin 4, repCoord k s ^ a x k)]
    exact Finset.prod_nonneg fun x _ ↦ sum_rep_pow_nonneg (a x)
  | zero => simp
  | add _ _ ih1 ih2 => rw [Finset.sum_add_distrib]; exact add_nonneg ih1 ih2
  | smul hr _ ih => rw [← Finset.mul_sum]; exact mul_nonneg hr ih

private lemma sum_mul_exp_nonneg_of_isReplicaNonneg [DecidableEq V] {f g : (V → QuadBool) → ℝ}
    (hf : IsReplicaNonneg f) (hg : IsReplicaNonneg g) :
    0 ≤ ∑ ω : V → QuadBool, f ω * Real.exp (g ω) := by
  have hpart : ∀ N : ℕ,
      0 ≤ ∑ ω : V → QuadBool, f ω * ∑ n ∈ Finset.range N, g ω ^ n / (n.factorial : ℝ) := fun N ↦
    (hf.mul (IsReplicaNonneg.sum (Finset.range N) fun n _ ↦ by
      have hinv : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
      simpa only [div_eq_inv_mul] using (hg.pow n).smul hinv)).sum_nonneg
  have htend : Tendsto (fun N : ℕ ↦
      ∑ ω : V → QuadBool, f ω * ∑ n ∈ Finset.range N, g ω ^ n / (n.factorial : ℝ))
      atTop (nhds (∑ ω : V → QuadBool, f ω * Real.exp (g ω))) :=
    tendsto_finsetSum Finset.univ fun ω _ ↦ by
      have hexp : HasSum (fun n : ℕ ↦ g ω ^ n / (n.factorial : ℝ)) (Real.exp (g ω)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (g ω)
      exact hexp.tendsto_sum_nat.const_mul (f ω)
  exact ge_of_tendsto htend (Eventually.of_forall hpart)

private noncomputable def quadWeight (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → QuadBool) : ℝ :=
  isingBoltzmannWeight β J h (fun x ↦ (ω x).1) * isingBoltzmannWeight β J h (fun x ↦ (ω x).2.1) *
    isingBoltzmannWeight β J h (fun x ↦ (ω x).2.2.1) *
    isingBoltzmannWeight β J h (fun x ↦ (ω x).2.2.2)

private lemma sum_quad_factor [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f₁ f₂ f₃ f₄ : (V → Bool) → ℝ) :
    (∑ ω : V → QuadBool, f₁ (fun x ↦ (ω x).1) * f₂ (fun x ↦ (ω x).2.1) *
      f₃ (fun x ↦ (ω x).2.2.1) * f₄ (fun x ↦ (ω x).2.2.2) * quadWeight β J h ω) =
      isingPartition β J h ^ 4 * (isingExpect β J h f₁ * isingExpect β J h f₂ *
        isingExpect β J h f₃ * isingExpect β J h f₄) := by
  let e : (V → QuadBool) ≃ (V → Bool) × (V → Bool) × (V → Bool) × (V → Bool) :=
    ⟨fun ω ↦ (fun x ↦ (ω x).1, fun x ↦ (ω x).2.1, fun x ↦ (ω x).2.2.1, fun x ↦ (ω x).2.2.2),
      fun p x ↦ (p.1 x, p.2.1 x, p.2.2.1 x, p.2.2.2 x), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hW : ∀ f, (∑ σ : V → Bool, isingBoltzmannWeight β J h σ * f σ) =
      isingPartition β J h * isingExpect β J h f := fun _ ↦ by
    rw [isingExpect_eq_tsum, tsum_fintype, mul_div_cancel₀ _ (isingPartition_pos β J h).ne']
  rw [← Equiv.sum_comp e.symm]; simp only [Fintype.sum_prod_type, quadWeight, e,
    Equiv.coe_fn_symm_mk]
  simp_rw [show ∀ σ₁ σ₂ σ₃ σ₄ : V → Bool, f₁ σ₁ * f₂ σ₂ * f₃ σ₃ * f₄ σ₄ *
      (isingBoltzmannWeight β J h σ₁ * isingBoltzmannWeight β J h σ₂ *
        isingBoltzmannWeight β J h σ₃ * isingBoltzmannWeight β J h σ₄) =
      (isingBoltzmannWeight β J h σ₁ * f₁ σ₁) * (isingBoltzmannWeight β J h σ₂ * f₂ σ₂) *
        (isingBoltzmannWeight β J h σ₃ * f₃ σ₃) * (isingBoltzmannWeight β J h σ₄ * f₄ σ₄) from
    fun _ _ _ _ ↦ by ring]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hW]; ring

private lemma two_mul_partition_pow_four_mul_thirdCumulant [DecidableEq V] (β : ℝ)
    (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V) :
    2 * isingPartition β J h ^ 4 * isingSpinThirdCumulant β J h i j k =
      ∑ ω : V → QuadBool,
        (isingSpin (ω i).1 - isingSpin (ω i).2.1) * (isingSpin (ω j).1 - isingSpin (ω j).2.1) *
        (isingSpin (ω k).1 + isingSpin (ω k).2.1 - isingSpin (ω k).2.2.1 - isingSpin (ω k).2.2.2) *
        quadWeight β J h ω := by
  let q (f₁ f₂ f₃ f₄ : (V → Bool) → ℝ) (ω : V → QuadBool) := f₁ (fun x ↦ (ω x).1) *
    f₂ (fun x ↦ (ω x).2.1) * f₃ (fun x ↦ (ω x).2.2.1) * f₄ (fun x ↦ (ω x).2.2.2) *
    quadWeight β J h ω
  let s (a : V) (σ : V → Bool) := isingSpin (σ a)
  let s₂ (a b : V) (σ : V → Bool) := isingSpin (σ a) * isingSpin (σ b)
  let s₃ (σ : V → Bool) := isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k)
  let o (_ : V → Bool) : ℝ := 1
  have ho : isingExpect β J h o = 1 := by rw [isingExpect_def, integral_const, probReal_univ]; simp
  have hqf := sum_quad_factor β J h
  have hexp : ∀ ω : V → QuadBool, (isingSpin (ω i).1 - isingSpin (ω i).2.1) *
      (isingSpin (ω j).1 - isingSpin (ω j).2.1) *
      (isingSpin (ω k).1 + isingSpin (ω k).2.1 - isingSpin (ω k).2.2.1 - isingSpin (ω k).2.2.2) *
      quadWeight β J h ω =
      q s₃ o o o ω + q (s₂ i j) (s k) o o ω - q (s₂ i j) o (s k) o ω - q (s₂ i j) o o (s k) ω -
      q (s₂ i k) (s j) o o ω - q (s i) (s₂ j k) o o ω + q (s i) (s j) (s k) o ω +
      q (s i) (s j) o (s k) ω - q (s₂ j k) (s i) o o ω - q (s j) (s₂ i k) o o ω +
      q (s j) (s i) (s k) o ω + q (s j) (s i) o (s k) ω + q (s k) (s₂ i j) o o ω +
      q o s₃ o o ω - q o (s₂ i j) (s k) o ω - q o (s₂ i j) o (s k) ω := fun _ ↦ by
    dsimp only [q, s, s₂, s₃, o]; ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, q, hqf, ho]
  dsimp only [s, s₂, s₃]; rw [isingSpinThirdCumulant_def]; ring

private lemma four_boltzmann_factor [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → QuadBool) :
    quadWeight β J h ω = Real.exp (2 * β * ∑ x : V, J x x) *
      Real.exp ((β / 2) * (∑ x : V, ∑ y : V,
        if x = y then 0 else J x y * ∑ r : Fin 4, repCoord r (ω x) * repCoord r (ω y)) +
        β * ∑ x : V, h x * (2 * repCoord 0 (ω x))) := by
  simp only [quadWeight, isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add]; congr 1
  have hquad :
      (∑ x : V, ∑ y : V, J x y * isingSpin (ω x).1 * isingSpin (ω y).1) +
        (∑ x : V, ∑ y : V, J x y * isingSpin (ω x).2.1 * isingSpin (ω y).2.1) +
        (∑ x : V, ∑ y : V, J x y * isingSpin (ω x).2.2.1 * isingSpin (ω y).2.2.1) +
        (∑ x : V, ∑ y : V, J x y * isingSpin (ω x).2.2.2 * isingSpin (ω y).2.2.2) =
        4 * (∑ x : V, J x x) + ∑ x : V, ∑ y : V,
          if x = y then 0 else J x y * ∑ r : Fin 4, repCoord r (ω x) * repCoord r (ω y) := by
    simp_rw [← Finset.sum_add_distrib]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← show (∑ y : V, if x = y then 4 * J x x else 0) = 4 * J x x by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      have hsq : ∀ b : Bool, isingSpin b * isingSpin b = 1 := fun b ↦ by cases b <;> norm_num
      simp only [↓reduceIte, add_zero, mul_assoc, hsq]; ring
    · simp only [hxy, ↓reduceIte, zero_add, Fin.sum_univ_four, repCoord]; ring
  have hlin : (∑ x : V, h x * isingSpin (ω x).1) + (∑ x : V, h x * isingSpin (ω x).2.1) +
        (∑ x : V, h x * isingSpin (ω x).2.2.1) + (∑ x : V, h x * isingSpin (ω x).2.2.2) =
        ∑ x : V, h x * (2 * repCoord 0 (ω x)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [repCoord]; ring
  linear_combination (β / 2) * hquad + β * hlin

/-- **Griffiths–Hurst–Sherman (GHS) inequality**: in a finite-volume ferromagnetic Ising model
with inverse temperature $\beta \ge 0$, ferromagnetic couplings $J$ ($J_{x, y} \ge 0$ for
$x \ne y$), and nonnegative external magnetic field $h_x \ge 0$, the spin third cumulant
$u_3(i, j, k)$ is nonpositive for all sites $i, j, k \in V$. -/
theorem ghs_inequality {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j k : V) :
    isingSpinThirdCumulant β J h i j k ≤ 0 := by
  classical
  -- Step 1: Express the four-replica energy `E` and observable `F` in the replica-cone basis.
  let E : (V → QuadBool) → ℝ := fun ω ↦
    (β / 2) * (∑ x : V, ∑ y : V,
      if x = y then 0 else J x y * ∑ r : Fin 4, repCoord r (ω x) * repCoord r (ω y)) +
      β * ∑ x : V, h x * (2 * repCoord 0 (ω x))
  let F : (V → QuadBool) → ℝ := fun ω ↦
    (repCoord 2 (ω i) + repCoord 3 (ω i)) * (repCoord 2 (ω j) + repCoord 3 (ω j)) *
      repCoord 1 (ω k)
  -- Step 2: Verify membership in the nonnegatively summing replica cone and apply `exp` expansion.
  have hE : IsReplicaNonneg E :=
    IsReplicaNonneg.add
      ((IsReplicaNonneg.sum Finset.univ fun x _ ↦ IsReplicaNonneg.sum Finset.univ fun y _ ↦ by
          by_cases hxy : x = y
          · simpa only [hxy, ↓reduceIte] using IsReplicaNonneg.zero (V := V)
          · simp only [hxy, ↓reduceIte]
            exact (IsReplicaNonneg.sum Finset.univ fun r _ ↦
              (IsReplicaNonneg.rep_at x r).mul (IsReplicaNonneg.rep_at y r)).smul (hJ x y hxy)).smul
        (by linarith))
      ((IsReplicaNonneg.sum Finset.univ fun x _ ↦
        ((IsReplicaNonneg.rep_at x 0).smul (by norm_num : (0 : ℝ) ≤ 2)).smul (hh x)).smul hβ)
  have hF : IsReplicaNonneg F :=
    (((IsReplicaNonneg.rep_at i 2).add (IsReplicaNonneg.rep_at i 3)).mul
      ((IsReplicaNonneg.rep_at j 2).add (IsReplicaNonneg.rep_at j 3))).mul
      (IsReplicaNonneg.rep_at k 1)
  have hsum_nonneg := sum_mul_exp_nonneg_of_isReplicaNonneg hF hE
  -- Step 3: Relate `2 * Z ^ 4 * u_3` to `-2 * exp C * ∑ F * exp E` and conclude `u_3 ≤ 0`.
  have hmain : 2 * isingPartition β J h ^ 4 * isingSpinThirdCumulant β J h i j k =
      -2 * Real.exp (2 * β * ∑ x : V, J x x) * ∑ ω : V → QuadBool, F ω * Real.exp (E ω) := by
    rw [two_mul_partition_pow_four_mul_thirdCumulant, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [four_boltzmann_factor]; dsimp only [E, F, repCoord]; ring
  have hZ_pos : 0 < 2 * isingPartition β J h ^ 4 := by
    have hpart_pos := isingPartition_pos β J h
    positivity
  have hexp_nonneg : 0 ≤ Real.exp (2 * β * ∑ x : V, J x x) :=
    (Real.exp_pos (2 * β * ∑ x : V, J x x)).le
  exact nonpos_of_mul_nonpos_right (by rw [hmain]; nlinarith) hZ_pos

end GHSFourReplica

section DerivativesAndConcavity

variable {V : Type*} [Fintype V]

private lemma hasDerivAt_isingExpect_line (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ)
    (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (h + s • v) f)
      (β * (isingExpect β J (h + t • v) (fun ω ↦ f ω * ∑ x : V, v x * isingSpin (ω x)) -
        isingExpect β J (h + t • v) f *
          isingExpect β J (h + t • v) (fun ω ↦ ∑ x : V, v x * isingSpin (ω x)))) t := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hline : ∀ s ω, isingBoltzmannWeight β J (h + s • v) ω =
      isingBoltzmannWeight β J h ω * Real.exp (s * (β * ∑ x : V, v x * isingSpin (ω x))) := by
    intro s ω; simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← Real.exp_add]
    congr 1; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have hd_w : ∀ ω, HasDerivAt (fun s : ℝ ↦ isingBoltzmannWeight β J (h + s • v) ω)
      (isingBoltzmannWeight β J (h + t • v) ω * (β * ∑ x : V, v x * isingSpin (ω x))) t := by
    intro ω; rw [funext fun s ↦ hline s ω]
    refine (((hasDerivAt_id t).mul_const _).exp.const_mul _).congr_deriv ?_
    rw [hline]; simp only [id_eq, one_mul]; ring
  rw [funext fun s ↦ isingExpect_eq_sum β J (h + s • v) f]
  have hd_num := HasDerivAt.fun_sum (u := Finset.univ) fun ω _ ↦ (hd_w ω).mul_const (f ω)
  have hd_den : HasDerivAt (fun s : ℝ ↦ isingPartition β J (h + s • v)) _ t :=
    HasDerivAt.fun_sum fun ω _ ↦ hd_w ω
  have hZpos := isingPartition_pos β J (h + t • v)
  refine (hd_num.div hd_den hZpos.ne').congr_deriv ?_
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum]
  have hm : ∀ g : (V → Bool) → ℝ, (∑ ω : V → Bool, isingBoltzmannWeight β J (h + t • v) ω *
        (β * ∑ x : V, v x * isingSpin (ω x)) * g ω) = β * ∑ ω : V → Bool,
      isingBoltzmannWeight β J (h + t • v) ω * (g ω * ∑ x : V, v x * isingSpin (ω x)) := fun _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 := hm (fun _ ↦ 1); simp only [mul_one, one_mul] at h2
  rw [hm f, h2]; field_simp [hZpos.ne']

private lemma isingExpect_sum_mul (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ)
    (g : V → (V → Bool) → ℝ) :
    isingExpect β J h (fun ω ↦ ∑ x : V, v x * g x ω) = ∑ x : V, v x * isingExpect β J h (g x) := by
  simp only [isingExpect_def, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma sum_pi_single_mul [DecidableEq V] (j : V) (g : V → ℝ) :
    (∑ x : V, (Pi.single j (1 : ℝ) : V → ℝ) x * g x) = g j :=
  Finset.sum_eq_single j (fun _ _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim) |>.trans (by simp)

/-- First directional derivative of single-site magnetization along an external-field line
$s \mapsto h + s v$:
$\frac{\mathrm{d}}{\mathrm{d}s}\langle \sigma_i \rangle_{\beta, J, h + s v} =
\beta \sum_{j \in V} v_j\,\mathrm{Cov}_{\beta, J, h + s v}(\{i\}, \{j\})$. -/
theorem hasDerivAt_isingMagnetization_line (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (i : V)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (h + s • v) (isingSpinProd {i}))
      (β * ∑ j : V, v j * isingSpinCov β J (h + t • v) {i} {j}) t := by
  refine (hasDerivAt_isingExpect_line β J h v (isingSpinProd {i}) t).congr_deriv ?_
  have h1 : (fun ω : V → Bool ↦ isingSpinProd {i} ω * ∑ j : V, v j * isingSpin (ω j)) =
      fun ω ↦ ∑ j : V, v j * (isingSpinProd {i} ω * isingSpinProd {j} ω) := funext fun _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinProd_singleton]; ring
  have h2 : (fun ω : V → Bool ↦ ∑ j : V, v j * isingSpin (ω j)) =
      fun ω ↦ ∑ j : V, v j * isingSpinProd {j} ω := funext fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by simp only [isingSpinProd_singleton]
  rw [h1, h2, isingExpect_sum_mul, isingExpect_sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [isingSpinCov_def]; ring

/-- Single-site external-field derivative of magnetization:
$\frac{\partial}{\partial t}\langle \sigma_i \rangle_{\beta, J, h + t e_j} =
\beta\,\mathrm{Cov}_{\beta, J, h + t e_j}(\{i\}, \{j\})$. -/
theorem hasDerivAt_isingMagnetization_update [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (i j : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (Function.update h j (h j + s)) (isingSpinProd {i}))
      (β * isingSpinCov β J (Function.update h j (h j + t)) {i} {j}) t := by
  have hupd : ∀ s : ℝ, Function.update h j (h j + s) = h + s • Pi.single j (1 : ℝ) := fun s ↦ by
    ext x; by_cases hx : x = j
    · subst hx; simp
    · simp [Function.update_of_ne hx, Pi.single_eq_of_ne hx]
  simp_rw [hupd]
  refine (hasDerivAt_isingMagnetization_line β J h (Pi.single j 1) i t).congr_deriv ?_
  rw [sum_pi_single_mul]

/-- Single-site external-field derivative of magnetization at $t = 0$. -/
theorem hasDerivAt_isingMagnetization_update_zero [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (i j : V) :
    HasDerivAt (fun s : ℝ ↦ isingExpect β J (Function.update h j (h j + s)) (isingSpinProd {i}))
      (β * isingSpinCov β J h {i} {j}) 0 := by
  simpa only [add_zero, Function.update_eq_self] using
    hasDerivAt_isingMagnetization_update β J h i j 0

/-- First directional derivative of pairwise spin covariance along an external-field line
$s \mapsto h + s v$:
$\frac{\mathrm{d}}{\mathrm{d}s}\mathrm{Cov}_{\beta, J, h + s v}(\{i\}, \{j\}) =
\beta \sum_{k \in V} v_k\, u_3(\beta, J, h + s v; i, j, k)$. -/
theorem hasDerivAt_isingSpinCov_line (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (i j : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ isingSpinCov β J (h + s • v) {i} {j})
      (β * ∑ k : V, v k * isingSpinThirdCumulant β J (h + t • v) i j k) t := by
  have hsing : ∀ a : V, isingSpinProd ({a} : Finset V) = fun ω ↦ isingSpin (ω a) :=
    fun a ↦ funext fun _ ↦ isingSpinProd_singleton a _
  rw [show (fun s : ℝ ↦ isingSpinCov β J (h + s • v) {i} {j}) =
      fun s ↦ isingExpect β J (h + s • v) (fun ω ↦ isingSpin (ω i) * isingSpin (ω j)) -
        isingExpect β J (h + s • v) (fun ω ↦ isingSpin (ω i)) *
        isingExpect β J (h + s • v) (fun ω ↦ isingSpin (ω j)) from
    funext fun _ ↦ by simp only [isingSpinCov_def, hsing]]
  refine ((hasDerivAt_isingExpect_line β J h v (fun ω ↦ isingSpin (ω i) * isingSpin (ω j)) t).sub
    ((hasDerivAt_isingExpect_line β J h v (fun ω ↦ isingSpin (ω i)) t).mul
      (hasDerivAt_isingExpect_line β J h v (fun ω ↦ isingSpin (ω j)) t))).congr_deriv ?_
  have hmul : ∀ g : (V → Bool) → ℝ, (fun ω ↦ g ω * ∑ k : V, v k * isingSpin (ω k)) =
      fun ω ↦ ∑ k : V, v k * (g ω * isingSpin (ω k)) := fun _ ↦ funext fun _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, hmul, hmul, isingExpect_sum_mul, isingExpect_sum_mul, isingExpect_sum_mul,
    isingExpect_sum_mul]
  let E := isingExpect β J (h + t • v)
  let s : V → (V → Bool) → ℝ := fun a ω ↦ isingSpin (ω a)
  rw [show (∑ k : V, v k * isingSpinThirdCumulant β J (h + t • v) i j k) =
      (∑ k : V, v k * E (fun ω ↦ s i ω * s j ω * s k ω)) +
      2 * E (s i) * E (s j) * (∑ k : V, v k * E (s k)) -
      E (s i) * (∑ k : V, v k * E (fun ω ↦ s j ω * s k ω)) -
      E (s j) * (∑ k : V, v k * E (fun ω ↦ s i ω * s k ω)) -
      E (fun ω ↦ s i ω * s j ω) * (∑ k : V, v k * E (s k)) by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [isingSpinThirdCumulant_def]; ring]
  dsimp only [E, s]; ring

/-- Second directional derivative of single-site magnetization along an external-field line
$s \mapsto h + s v$:
$\frac{\mathrm{d}^2}{\mathrm{d}s^2}\langle \sigma_i \rangle_{\beta, J, h + s v} =
\beta^2 \sum_{j, k \in V} v_j v_k\, u_3(\beta, J, h + s v; i, j, k)$. -/
theorem hasDerivAt_deriv_isingMagnetization_line (β : ℝ) (J : Matrix V V ℝ) (h v : V → ℝ) (i : V)
    (t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ isingExpect β J (h + s • v) (isingSpinProd {i}))
      (β ^ 2 * ∑ j : V, ∑ k : V, v j * v k * isingSpinThirdCumulant β J (h + t • v) i j k) t := by
  rw [funext fun s ↦ (hasDerivAt_isingMagnetization_line β J h v i s).deriv]
  refine ((HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_isingSpinCov_line β J h v i j t).const_mul (v j)).const_mul β).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mixed second partial derivative of magnetization with respect to external fields at sites
$j$ and $k$ equals $\beta^2 u_3(\beta, J, h; i, j, k)$ (uniformly for $j = k$ and $j \ne k$). -/
theorem deriv_deriv_isingMagnetization_eq [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (i j k : V) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        isingExpect β J (h + t • Pi.single j 1 + s • Pi.single k 1) (isingSpinProd {i})) 0) 0 =
      β ^ 2 * isingSpinThirdCumulant β J h i j k := by
  have hinner : ∀ s : ℝ, deriv (fun t : ℝ ↦ isingExpect β J
      (h + t • Pi.single j 1 + s • Pi.single k 1) (isingSpinProd {i})) 0 =
      β * isingSpinCov β J (h + s • Pi.single k 1) {i} {j} := fun s ↦ by
    rw [show (fun t : ℝ ↦ isingExpect β J (h + t • Pi.single j 1 + s • Pi.single k 1)
          (isingSpinProd {i})) = fun t ↦ isingExpect β J
          ((h + s • Pi.single k 1) + t • Pi.single j 1) (isingSpinProd {i}) from
        funext fun _ ↦ by rw [add_right_comm],
      (hasDerivAt_isingMagnetization_line β J (h + s • Pi.single k 1)
        (Pi.single j 1) i 0).deriv, zero_smul, add_zero, sum_pi_single_mul]
  simp_rw [hinner]
  rw [((hasDerivAt_isingSpinCov_line β J h (Pi.single k 1) i j 0).const_mul β).deriv,
    zero_smul, add_zero, sum_pi_single_mul]; ring

/-- Nonpositivity of the mixed second partial derivative of magnetization in a ferromagnetic Ising
model with $\beta \ge 0$ and nonnegative external field $h \ge 0$. -/
theorem deriv_deriv_isingMagnetization_nonpos [DecidableEq V] {β : ℝ} (hβ : 0 ≤ β)
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (i j k : V) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        isingExpect β J (h + t • Pi.single j 1 + s • Pi.single k 1) (isingSpinProd {i})) 0)
      0 ≤ 0 := by
  rw [deriv_deriv_isingMagnetization_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) (ghs_inequality hβ hJ hh i j k)

/-- **Susceptibility antitonicity along nonnegative field rays**: for $\beta \ge 0$, ferromagnetic
$J$, $h \ge 0$, and $v \ge 0$, the pairwise spin covariance
$t \mapsto \mathrm{Cov}_{\beta, J, h + t v}(\{i\}, \{j\})$ is nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_isingSpinCov_line {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ}
    (hJ : IsFerromagnetic J) {h v : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hv : ∀ x, 0 ≤ v x) (i j : V) :
    AntitoneOn (fun t : ℝ ↦ isingSpinCov β J (h + t • v) {i} {j}) (Set.Ici (0 : ℝ)) := by
  have hd : Differentiable ℝ (fun t : ℝ ↦ isingSpinCov β J (h + t • v) {i} {j}) :=
    fun t ↦ (hasDerivAt_isingSpinCov_line β J h v i j t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
    fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hasDerivAt_isingSpinCov_line β J h v i j t).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos hβ (Finset.sum_nonpos fun k _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hv k)
      (ghs_inequality hβ hJ (fun x ↦ add_nonneg (hh x) (mul_nonneg ht.le (hv x))) i j k))

/-- **Magnetization concavity along nonnegative field rays**: for $\beta \ge 0$, ferromagnetic $J$,
$h \ge 0$, and $v \ge 0$, the single-site magnetization
$t \mapsto \langle \sigma_i \rangle_{\beta, J, h + t v}$ is concave on $[0, \infty)$. -/
theorem concaveOn_isingMagnetization_line {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ}
    (hJ : IsFerromagnetic J) {h v : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hv : ∀ x, 0 ≤ v x) (i : V) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun t : ℝ ↦ isingExpect β J (h + t • v) (isingSpinProd {i})) := by
  have hd1 : Differentiable ℝ (fun t : ℝ ↦ isingExpect β J (h + t • v) (isingSpinProd {i})) :=
    fun t ↦ (hasDerivAt_isingMagnetization_line β J h v i t).differentiableAt
  have hd2 : Differentiable ℝ (deriv fun t ↦ isingExpect β J (h + t • v) (isingSpinProd {i})) :=
    fun t ↦ (hasDerivAt_deriv_isingMagnetization_line β J h v i t).differentiableAt
  refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hd1.continuous.continuousOn
    hd1.differentiableOn hd2.differentiableOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  change deriv (deriv fun s : ℝ ↦ isingExpect β J (h + s • v) (isingSpinProd {i})) t ≤ 0
  rw [(hasDerivAt_deriv_isingMagnetization_line β J h v i t).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β)
    (Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hv j) (hv k))
        (ghs_inequality hβ hJ (fun x ↦ add_nonneg (hh x) (mul_nonneg ht.le (hv x))) i j k))

end DerivativesAndConcavity

section Witnesses

private lemma isingSpinThirdCumulant_fin2_unit_neg :
    isingSpinThirdCumulant 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)
      (fun _ ↦ 1) 0 0 1 < 0 := by
  -- Step 1: Express the partition function and expectations over `Fin 2 → Bool` via `a, b`.
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let h : Fin 2 → ℝ := fun _ ↦ 1
  have hsum2 : ∀ g : Bool → Bool → ℝ, (∑ ω : Fin 2 → Bool, g (ω 0) (ω 1)) =
      g true true + g true false + g false true + g false false := fun g ↦ by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun ω ↦ (ω 0, ω 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun ω ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm]; simp [e, Fintype.sum_prod_type, add_assoc]
  have hW : ∀ ω : Fin 2 → Bool, isingBoltzmannWeight 1 J h ω =
      Real.exp (isingSpin (ω 0) * isingSpin (ω 1) + isingSpin (ω 0) + isingSpin (ω 1)) := fun ω ↦ by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]; congr 1
    simp only [J, h, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, zero_mul, one_mul, add_zero,
      zero_add, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; ring
  set a : ℝ := Real.exp 3
  set b : ℝ := Real.exp (-1)
  set m : ℝ := (a - b) / (a + 3 * b)
  have hZ : isingPartition 1 J h = a + 3 * b := by
    rw [isingPartition_eq_tsum, tsum_fintype, Finset.sum_congr rfl fun ω _ ↦ hW ω,
      hsum2 (fun x y ↦ Real.exp (isingSpin x * isingSpin y + isingSpin x + isingSpin y))]
    simp only [isingSpin_true, isingSpin_false, a, b]; norm_num; ring
  have hexp : ∀ f : Bool → Bool → ℝ, isingExpect 1 J h (fun ω ↦ f (ω 0) (ω 1)) =
      (a * f true true + b * f true false + b * f false true + b * f false false) /
        (a + 3 * b) := fun f ↦ by
    rw [isingExpect_eq_tsum, tsum_fintype, hZ, Finset.sum_congr rfl fun ω _ ↦ by rw [hW ω],
      hsum2 (fun x y ↦ Real.exp (isingSpin x * isingSpin y + isingSpin x + isingSpin y) * f x y)]
    simp only [isingSpin_true, isingSpin_false, a, b]; norm_num
  -- Step 2: Evaluate single-site, pair, and triple spin expectations in terms of `m`.
  have hm0 : isingExpect 1 J h (fun ω ↦ isingSpin (ω 0)) = m := by
    rw [hexp (fun x _ ↦ isingSpin x)]; simp only [isingSpin_true, isingSpin_false, m]; ring
  have hm1 : isingExpect 1 J h (fun ω ↦ isingSpin (ω 1)) = m := by
    rw [hexp (fun _ y ↦ isingSpin y)]; simp only [isingSpin_true, isingSpin_false, m]; ring
  have hm01 : isingExpect 1 J h (fun ω ↦ isingSpin (ω 0) * isingSpin (ω 1)) = m := by
    rw [hexp (fun x y ↦ isingSpin x * isingSpin y)]; simp only [isingSpin_true, isingSpin_false, m]
    ring
  have hsq0 : ∀ ω : Fin 2 → Bool, isingSpin (ω 0) * isingSpin (ω 0) = 1 :=
    fun ω ↦ by rw [← sq, isingSpin_sq]
  have hm00 : isingExpect 1 J h (fun ω ↦ isingSpin (ω 0) * isingSpin (ω 0)) = 1 := by
    simp only [hsq0, isingExpect_def, integral_const, probReal_univ, one_smul]
  have hm001 :
      isingExpect 1 J h (fun ω ↦ isingSpin (ω 0) * isingSpin (ω 0) * isingSpin (ω 1)) = m := by
    simpa only [hsq0, one_mul] using hm1
  -- Step 3: Conclude `u_3 = 2 m ^ 2 * (m - 1) < 0` from `0 < m < 1`.
  have hbpos := Real.exp_pos (-1)
  have hba : b < a := Real.exp_lt_exp.mpr (by norm_num)
  have hZpos : 0 < a + 3 * b := by linarith
  have hm_pos : 0 < m := div_pos (sub_pos.mpr hba) hZpos
  rw [show isingSpinThirdCumulant 1 J h 0 0 1 = 2 * m ^ 2 * (m - 1) by
    rw [isingSpinThirdCumulant_def, hm001, hm0, hm1, hm01, hm00]; ring]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos hm_pos))
    (sub_neg.mpr ((div_lt_one hZpos).mpr (by linarith)))

/-- Nontrivial `Fin 2` witness establishing strict negativity in the GHS inequality for a genuinely
coupled ferromagnetic Ising model with positive external magnetic field. -/
theorem exists_nontrivial_ghs_strict_neg :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V)
      (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V),
      0 < β ∧ IsFerromagnetic J ∧ (∃ x y, x ≠ y ∧ 0 < J x y) ∧ (∀ x, 0 ≤ h x) ∧
        isingSpinThirdCumulant β J h i j k < 0 :=
  ⟨Fin 2, inferInstance, inferInstance, 1, Matrix.of fun i j ↦ if i = j then 0 else 1,
    fun _ ↦ 1, 0, 0, 1, zero_lt_one, fun i j hij ↦ by simp [hij],
    ⟨0, 1, by decide, by simp⟩, fun _ ↦ zero_le_one, isingSpinThirdCumulant_fin2_unit_neg⟩

/-- Nontrivial `Fin 2` sharpness witness showing that the GHS inequality fails (the spin third
cumulant becomes strictly positive) when the nonnegative external-field hypothesis $h \ge 0$ is
violated. -/
theorem exists_nontrivial_ghs_pos_of_neg_field :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V)
      (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (i j k : V),
      0 < β ∧ IsFerromagnetic J ∧ (∃ x y, x ≠ y ∧ 0 < J x y) ∧ (¬ ∀ x, 0 ≤ h x) ∧
        0 < isingSpinThirdCumulant β J h i j k := by
  refine ⟨Fin 2, inferInstance, inferInstance, 1, Matrix.of fun i j ↦ if i = j then 0 else 1,
    -(fun _ : Fin 2 ↦ (1 : ℝ)), 0, 0, 1, zero_lt_one, fun i j hij ↦ by simp [hij],
    ⟨0, 1, by decide, by simp⟩, fun hh ↦ by have h0 := hh 0; simp at h0; norm_num at h0, ?_⟩
  rw [isingSpinThirdCumulant_neg_field]; exact neg_pos.mpr isingSpinThirdCumulant_fin2_unit_neg

end Witnesses

end ProbabilityTheory
