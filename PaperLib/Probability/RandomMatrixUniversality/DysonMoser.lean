module

public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.LinearAlgebra.Matrix.OfReal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Deterministic Analytical Pillars for Discrete-Time Dyson Brownian Motion
1. **Universal edge Nash inequality**: `dysonDirichletForm`, `finLpSum`,
   `ball_truncation_sq_diff_le`, `universal_edge_nash_inequality`,
   `universal_edge_nash_inequality_general`.
2. **Stroock--Varopoulos inequality**: `stroock_varopoulos_scalar`, `stroock_varopoulos_graph`,
   `dysonMomentPow`, `dysonDrift_stroock_varopoulos`, `dysonMomentPow_drift_dissipation`,
   `hasDerivAt_dysonMomentPow_le`.
3. **Moser iteration & Riccati decay**: `discrete_riccati_decay`, `moser_dyadic_iteration`,
   `moser_five_step_iteration`.
4. **Rayleigh--Schrödinger perturbation**: `rsSecond`, `rsThird`,
   `isHermitian_map_ofReal_eigenvalues₀_eq`, `eigenvalues₀_diagonal_of_antitone`,
   `existsUnique_eigenvalue_of_gap`, `schur_complement_eigenvalue_eq`, `abs_rsSecond_le`,
   `abs_rsThird_le`, `rayleigh_schrodinger_perturbation_bound`,
   `rayleigh_schrodinger_eigenvalues₀_bound`.
-/

public section
noncomputable section

open Finset Function Real Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Pillar 1: Universal Edge Nash Inequality -/

/-- Discrete Dyson Dirichlet form on `Fin N → ℝ` associated with configurations `lam, mu`. -/
def dysonDirichletForm (N : ℕ) (lam mu u : Fin N → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    (u i - u j) ^ 2 / ((lam i - lam j) * (mu i - mu j))
/-- Definitional expansion of `dysonDirichletForm`. -/
theorem dysonDirichletForm_def (N : ℕ) (lam mu u : Fin N → ℝ) :
    dysonDirichletForm N lam mu u = (1 / (2 * (N : ℝ))) * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, (u i - u j) ^ 2 / ((lam i - lam j) * (mu i - mu j)) := (rfl)
/-- The discrete Dyson Dirichlet form vanishes on the zero vector. -/
@[simp] theorem dysonDirichletForm_zero_right (N : ℕ) (lam mu : Fin N → ℝ) :
    dysonDirichletForm N lam mu 0 = 0 := by simp [dysonDirichletForm_def]
/-- Subtracting a constant from `u` leaves `dysonDirichletForm` unchanged. -/
theorem dysonDirichletForm_sub_const (N : ℕ) (lam mu u : Fin N → ℝ) (c : ℝ) :
    dysonDirichletForm N lam mu (fun i ↦ u i - c) = dysonDirichletForm N lam mu u := by
  rw [dysonDirichletForm_def, dysonDirichletForm_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [show u i - c - (u j - c) = u i - u j by ring]
/-- Discrete `ℓ^p` sum `∑ i : Fin N, |u i| ^ p`. -/
def finLpSum {N : ℕ} (p : ℕ) (u : Fin N → ℝ) : ℝ := ∑ i : Fin N, |u i| ^ p
/-- Definitional expansion of `finLpSum`. -/
theorem finLpSum_def {N : ℕ} (p : ℕ) (u : Fin N → ℝ) :
    finLpSum p u = ∑ i : Fin N, |u i| ^ p := (rfl)
/-- `finLpSum 1 u` is the discrete `ℓ¹` norm `∑ i, |u i|`. -/
@[simp] theorem finLpSum_one {N : ℕ} (u : Fin N → ℝ) :
    finLpSum 1 u = ∑ i : Fin N, |u i| := by simp [finLpSum_def]
/-- `finLpSum 2 u` is the squared discrete `ℓ²` norm `∑ i, u i ^ 2`. -/
@[simp] theorem finLpSum_two {N : ℕ} (u : Fin N → ℝ) :
    finLpSum 2 u = ∑ i : Fin N, u i ^ 2 := by simp [finLpSum_def, sq_abs]
private lemma mul_sub_pos_of_same_order {N : ℕ} {lam mu : Fin N → ℝ}
    (hord : (StrictMono lam ∧ StrictMono mu) ∨ (StrictAnti lam ∧ StrictAnti mu))
    {i j : Fin N} (hij : i ≠ j) : 0 < (lam i - lam j) * (mu i - mu j) := by
  rcases hord with ⟨hl, hm⟩ | ⟨hl, hm⟩ <;> rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hl hlt)) (sub_neg.mpr (hm hlt))
  · exact mul_pos (sub_pos.mpr (hl hgt)) (sub_pos.mpr (hm hgt))
  · exact mul_pos (sub_pos.mpr (hl hlt)) (sub_pos.mpr (hm hlt))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hl hgt)) (sub_neg.mpr (hm hgt))
private lemma dysonDirichletForm_nonneg_of_pos_denom {N : ℕ} {lam mu : Fin N → ℝ}
    (hpos : ∀ i j : Fin N, i ≠ j → 0 < (lam i - lam j) * (mu i - mu j)) (u : Fin N → ℝ) :
    0 ≤ dysonDirichletForm N lam mu u := by
  rw [dysonDirichletForm_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    div_nonneg (sq_nonneg _) (hpos i j (Finset.ne_of_mem_erase hj).symm).le)
/-- Nonnegativity of `dysonDirichletForm` on `dysonWeylChamber N`. -/
theorem dysonDirichletForm_nonneg {N : ℕ} {lam mu : Fin N → ℝ}
    (hlam : lam ∈ dysonWeylChamber N) (hmu : mu ∈ dysonWeylChamber N) (u : Fin N → ℝ) :
    0 ≤ dysonDirichletForm N lam mu u :=
  dysonDirichletForm_nonneg_of_pos_denom (fun _ _ hij ↦ mul_sub_pos_of_same_order
    (.inl ⟨mem_dysonWeylChamber_iff.mp hlam, mem_dysonWeylChamber_iff.mp hmu⟩) hij) u
private lemma sum_sq_diff_expand {N : ℕ} (S : Fin N → Finset (Fin N)) (u : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ S i, (u i - u j) ^ 2) =
      (∑ i : Fin N, ∑ _j ∈ S i, u i ^ 2) + (∑ i : Fin N, ∑ j ∈ S i, u j ^ 2) -
        2 * ∑ i : Fin N, ∑ j ∈ S i, u i * u j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma card_ball_ge {N R : ℕ} (hR : R ≤ N - 1) (i : Fin N) :
    R + 1 ≤ (Finset.univ.filter
      (fun j : Fin N ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ R)).card := by
  let a : ℕ := min i.val (N - 1 - R)
  let f : Fin (R + 1) → Fin N := fun k ↦ ⟨a + k.val, by omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    Fin.ext (by have : a + k₁.val = a + k₂.val := congrArg Fin.val h; omega)
  calc R + 1 = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]; omega
/-- **Ball-truncation lower bound**: restricting the squared-difference sum to pairs at index
distance `≤ R` (for `R ≤ N - 1`) yields at least `2(R + 1) ∑ u_i² - 2 (∑ |u_i|)²`. -/
theorem ball_truncation_sq_diff_le {N R : ℕ} (_hN : 2 ≤ N) (hR : R ≤ N - 1)
    (u : Fin N → ℝ) :
    2 * ((R : ℝ) + 1) * (∑ i : Fin N, u i ^ 2) - 2 * (∑ i : Fin N, |u i|) ^ 2 ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter
        (fun j : Fin N ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ R), (u i - u j) ^ 2 := by
  let B : Fin N → Finset (Fin N) :=
    fun i ↦ Finset.univ.filter (fun j : Fin N ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ R)
  have hexpand := sum_sq_diff_expand B u
  have hsymm : (∑ i, ∑ j ∈ B i, u j ^ 2) = ∑ i, ∑ _j ∈ B i, u i ^ 2 := by
    simp only [B, sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rw [show Int.natAbs ((j : ℤ) - (i : ℤ)) = Int.natAbs ((i : ℤ) - (j : ℤ)) by
        rw [← Int.natAbs_neg, neg_sub]]
  have hdiag : ((R : ℝ) + 1) * (∑ i, u i ^ 2) ≤ ∑ i, ∑ _j ∈ B i, u i ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_; rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [B]; exact_mod_cast card_ball_ge hR i)
      (sq_nonneg _)
  have hcross : (∑ i : Fin N, ∑ j ∈ B i, u i * u j) ≤ (∑ i : Fin N, |u i|) ^ 2 :=
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact le_abs_self _).trans
      ((sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans_eq (by
          rw [sq, sum_mul]; exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm))
  linarith
/-- Explicit positive constant in the universal edge Nash inequality depending only on `C`. -/
def edgeNashConst (C : ℝ) : ℝ := (100 * max (C ^ 2) (C ^ ((3 : ℝ) / 2)))⁻¹
/-- Definitional expansion of `edgeNashConst`. -/
theorem edgeNashConst_def (C : ℝ) :
    edgeNashConst C = (100 * max (C ^ 2) (C ^ ((3 : ℝ) / 2)))⁻¹ := (rfl)
/-- Positivity of `edgeNashConst C` for `0 < C`. -/
theorem edgeNashConst_pos {C : ℝ} (hC : 0 < C) : 0 < edgeNashConst C := by
  rw [edgeNashConst_def]
  have hmax : 0 < max (C ^ 2) (C ^ ((3 : ℝ) / 2)) := lt_max_of_lt_left (sq_pos_of_pos hC)
  positivity
private lemma sum_sq_le_sq_sum_abs {N : ℕ} (u : Fin N → ℝ) :
    ∑ i : Fin N, u i ^ 2 ≤ (∑ i : Fin N, |u i|) ^ 2 :=
  calc ∑ i : Fin N, u i ^ 2
      = ∑ i : Fin N, |u i| * |u i| := Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ i : Fin N, |u i| * (∑ j : Fin N, |u j|) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin N, |u i|) ^ 2 := by rw [← Finset.sum_mul, sq]
private lemma sum_abs_pos_of_sum_sq_pos {N : ℕ} {u : Fin N → ℝ}
    (hu : 0 < ∑ i : Fin N, u i ^ 2) : 0 < ∑ i : Fin N, |u i| := by
  by_contra hle; push Not at hle; have hsq := sum_sq_le_sq_sum_abs u
  rw [le_antisymm hle (sum_nonneg fun _ _ ↦ abs_nonneg _), zero_pow two_ne_zero] at hsq; linarith
private lemma sum_sq_diff_of_sum_zero {N : ℕ} {u : Fin N → ℝ}
    (hsum : ∑ i : Fin N, u i = 0) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (u i - u j) ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, u i ^ 2 := by
  have herase : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (u i - u j) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, (u i - u j) ^ 2 := sum_congr rfl fun i _ ↦ by
    rw [← add_sum_erase univ _ (mem_univ i), sub_self, zero_pow two_ne_zero, zero_add]
  have hexp := sum_sq_diff_expand (fun _ : Fin N ↦ univ) u
  have h1 : (∑ i : Fin N, ∑ _j : Fin N, u i ^ 2) = (N : ℝ) * ∑ i : Fin N, u i ^ 2 := by
    simp [sum_const, nsmul_eq_mul, mul_sum]
  have h2 : (∑ _i : Fin N, ∑ j : Fin N, u j ^ 2) = (N : ℝ) * ∑ i : Fin N, u i ^ 2 := by
    simp [sum_const, nsmul_eq_mul]
  have h3 : (∑ i : Fin N, ∑ j : Fin N, u i * u j) = 0 := by
    rw [show (∑ i : Fin N, ∑ j : Fin N, u i * u j) = (∑ i, u i) * ∑ j, u j by
      rw [sum_mul]; exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm, hsum, zero_mul]
  linarith
private lemma mul_le_sq_of_abs_le {x y D : ℝ} (hD : 0 ≤ D) (hx : |x| ≤ D) (hy : |y| ≤ D) :
    x * y ≤ D ^ 2 :=
  ((by rw [← abs_mul]; exact le_abs_self _) : x * y ≤ |x| * |y|).trans
    ((mul_le_mul hx hy (abs_nonneg _) hD).trans_eq (sq D).symm)
private lemma dysonDirichletForm_ge_of_uniform_denom {N : ℕ} {lam mu : Fin N → ℝ}
    (u : Fin N → ℝ) {D : ℝ}
    (hpos : ∀ i j : Fin N, i ≠ j → 0 < (lam i - lam j) * (mu i - mu j))
    (hS : Fin N → Finset (Fin N)) (hsub : ∀ i, hS i ⊆ Finset.univ.erase i)
    (hbd : ∀ i, ∀ j ∈ hS i, (lam i - lam j) * (mu i - mu j) ≤ D ^ 2) :
    (1 / (2 * (N : ℝ))) * (∑ i : Fin N, ∑ j ∈ hS i, (u i - u j) ^ 2) / D ^ 2 ≤
      dysonDirichletForm N lam mu u := by
  rw [dysonDirichletForm_def, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_div]
  exact (Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (sq_nonneg _)
    (hpos i j (Finset.ne_of_mem_erase (hsub i hj)).symm) (hbd i j hj)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (hsub i) fun j hj _ ↦
      div_nonneg (sq_nonneg _) (hpos i j (Finset.ne_of_mem_erase hj).symm).le)
private lemma nash_term2_rewrite {N : ℕ} (hN : 0 < N) {L1 L2sq : ℝ}
    (hL1 : 0 < L1) (hL2 : 0 < L2sq) :
    ((N : ℝ) / (L1 ^ 2 / L2sq)) ^ ((1 : ℝ) / 3) * L2sq =
      (N : ℝ) ^ ((1 : ℝ) / 3) * L2sq ^ ((4 : ℝ) / 3) / L1 ^ ((2 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_div_eq_mul_div, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hNpos.le hL2.le,
    show (L1 ^ 2) ^ ((1 : ℝ) / 3) = L1 ^ ((2 : ℝ) / 3) by
      rw [show L1 ^ 2 = L1 ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hL1.le]; norm_num,
    div_mul_eq_mul_div, mul_assoc,
    show L2sq ^ ((1 : ℝ) / 3) * L2sq = L2sq ^ ((4 : ℝ) / 3) by
      rw [mul_comm, ← Real.rpow_one_add' hL2.le (by norm_num)]; norm_num]
private lemma rpow_le_two_of_le_eight {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    x ^ ((1 : ℝ) / 3) ≤ 2 :=
  (Real.rpow_le_rpow hx0 hx8 (by norm_num)).trans_eq (by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num)
private lemma two_rpow_two_thirds_le_two : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : ((2 : ℝ) / 3) ≤ 1)).trans_eq
    (Real.rpow_one 2)
private lemma edge_nash_const_le_inv_sq {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 < a)
    (ha100 : a ≤ 100) : edgeNashConst C ≤ (a * C ^ 2)⁻¹ :=
  inv_anti₀ (by positivity) (mul_le_mul ha100 (le_max_left _ _) (sq_nonneg C) (by positivity))
private lemma edge_nash_const_le_inv_rpow {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 < a)
    (ha100 : a ≤ 100) : edgeNashConst C ≤ (a * C ^ ((3 : ℝ) / 2))⁻¹ :=
  inv_anti₀ (by positivity)
    (mul_le_mul ha100 (le_max_right _ _) (Real.rpow_pos_of_pos hC _).le (by positivity))
/-- **Universal edge Nash inequality** (mean-zero form): under edge-scaling `2/3`-Hölder bounds
with additive scale `2 ρ` (`0 < ρ ≤ C`), `dysonDirichletForm N lam mu u` dominates the edge Nash
functional with explicit constant `edgeNashConst C`. -/
theorem universal_edge_nash_inequality {N : ℕ} (hN : 2 ≤ N) {C ρ : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (hρC : ρ ≤ C) {lam mu : Fin N → ℝ}
    (hord : (StrictMono lam ∧ StrictMono mu) ∨ (StrictAnti lam ∧ StrictAnti mu))
    (hlam : ∀ i j : Fin N, |lam i - lam j| ≤
      C * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ^ ((2 : ℝ) / 3) + 2 * ρ)
    (hmu : ∀ i j : Fin N, |mu i - mu j| ≤
      C * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ^ ((2 : ℝ) / 3) + 2 * ρ)
    {u : Fin N → ℝ} (hsum : ∑ i : Fin N, u i = 0) (hu : 0 < ∑ i : Fin N, u i ^ 2) :
    edgeNashConst C *
        min (ρ ^ (-(1 : ℝ) / 2) * (∑ i : Fin N, u i ^ 2))
          ((N : ℝ) ^ ((1 : ℝ) / 3) * (∑ i : Fin N, u i ^ 2) ^ ((4 : ℝ) / 3) /
            (∑ i : Fin N, |u i|) ^ ((2 : ℝ) / 3)) ≤
      dysonDirichletForm N lam mu u := by
  set L1 : ℝ := ∑ i : Fin N, |u i|; set L2sq : ℝ := ∑ i : Fin N, u i ^ 2
  set T1 : ℝ := ρ ^ (-(1 : ℝ) / 2) * L2sq
  set T2 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) * L2sq ^ ((4 : ℝ) / 3) / L1 ^ ((2 : ℝ) / 3)
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hL1_sq : L2sq ≤ L1 ^ 2 := sum_sq_le_sq_sum_abs u
  have hL1_pos : 0 < L1 := sum_abs_pos_of_sum_sq_pos hu
  set K : ℝ := L1 ^ 2 / L2sq; have hK_ge_one : 1 ≤ K := (one_le_div hu).mpr hL1_sq
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hT2_eq : ((N : ℝ) / K) ^ ((1 : ℝ) / 3) * L2sq = T2 :=
    nash_term2_rewrite (by omega : 0 < N) hL1_pos hu
  have hpos : ∀ i j : Fin N, i ≠ j → 0 < (lam i - lam j) * (mu i - mu j) :=
    fun _ _ hij ↦ mul_sub_pos_of_same_order hord hij
  by_cases hcase : N < 4 ∨ (N : ℝ) / 4 < K
  · have hNK_le : (N : ℝ) / K ≤ 4 := by
      rcases hcase with hN4 | hK4
      · have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
        exact ((div_le_div_of_nonneg_left hNreal.le zero_lt_one hK_ge_one).trans_eq
          (div_one _)).trans (by linarith)
      · exact (div_le_iff₀ hK_pos).mpr (by linarith)
    have hT2_le : T2 ≤ 2 * L2sq := by
      rw [← hT2_eq]
      exact mul_le_mul_of_nonneg_right (rpow_le_two_of_le_eight (by positivity) (by linarith)) hu.le
    have hfull : L2sq / (9 * C ^ 2) ≤ dysonDirichletForm N lam mu u := by
      have hbd := dysonDirichletForm_ge_of_uniform_denom u (D := 3 * C) hpos
        (fun i ↦ Finset.univ.erase i) (fun _ ↦ Finset.Subset.rfl) fun i j _ ↦ by
        have hnat : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) ≤ N := by
          exact_mod_cast (show Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ N by omega)
        have hrp := rpow_le_one (by positivity :
          0 ≤ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ((div_le_one hNreal).mpr hnat)
          (by norm_num : (0 : ℝ) ≤ 2 / 3)
        exact mul_le_sq_of_abs_le (by positivity) ((hlam i j).trans (by nlinarith))
          ((hmu i j).trans (by nlinarith))
      rw [sum_sq_diff_of_sum_zero hsum] at hbd
      linarith [show (1 / (2 * (N : ℝ))) * (2 * (N : ℝ) * L2sq) / (3 * C) ^ 2 =
        L2sq / (9 * C ^ 2) by field_simp [hNreal.ne', hC.ne']; ring]
    exact (mul_le_mul (edge_nash_const_le_inv_sq hC (a := 18) (by norm_num) (by norm_num))
      (min_le_right T1 T2) (by positivity) (by positivity)).trans
      (((mul_le_mul_of_nonneg_left hT2_le (by positivity)).trans_eq
        (by field_simp [hC.ne']; ring)).trans hfull)
  · push Not at hcase; obtain ⟨hN4, hK_le⟩ := hcase
    let R₁ : ℕ := Nat.ceil (2 * K)
    let R₂ : ℕ := min (N - 1) (Nat.floor ((N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2)))
    let R : ℕ := max R₁ R₂
    have hR₁_ge : 2 * K ≤ (R₁ : ℝ) := Nat.le_ceil (2 * K)
    have hR₁_sub : R₁ ≤ N - 2 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith)
    have hR₁_3K : (R₁ : ℝ) ≤ 3 * K := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * K by positivity)]
    have hR_le : R ≤ N - 1 := max_le (by omega) (min_le_left _ _)
    have hR_ge2 : 2 ≤ R :=
      le_trans (by exact_mod_cast (show (2 : ℝ) ≤ (R₁ : ℝ) by linarith)) (le_max_left _ _)
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    let D : ℝ := C * ((R : ℝ) / N) ^ ((2 : ℝ) / 3) + 2 * ρ
    have hD_pos : 0 < D := by positivity
    have hball_dir :
        ((R : ℝ) / (2 * (N : ℝ) * D ^ 2)) * L2sq ≤ dysonDirichletForm N lam mu u := by
      let B : Fin N → Finset (Fin N) :=
        fun i ↦ Finset.univ.filter (fun j : Fin N ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ R)
      have hbd := dysonDirichletForm_ge_of_uniform_denom u (D := D) hpos
        (fun i ↦ (B i).erase i) (fun i ↦ Finset.erase_subset_erase i (Finset.filter_subset _ _))
        fun i j hj ↦ by
          have hrp : ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ^ ((2 : ℝ) / 3) ≤
              ((R : ℝ) / N) ^ ((2 : ℝ) / 3) :=
            rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2) hNreal.le)
              (by norm_num)
          exact mul_le_sq_of_abs_le hD_pos.le ((hlam i j).trans (by dsimp [D]; nlinarith))
            ((hmu i j).trans (by dsimp [D]; nlinarith))
      have hstep : (R : ℝ) * L2sq ≤
          ∑ i : Fin N, ∑ j ∈ (B i).erase i, (u i - u j) ^ 2 := by
        rw [show (∑ i : Fin N, ∑ j ∈ (B i).erase i, (u i - u j) ^ 2) =
            ∑ i : Fin N, ∑ j ∈ B i, (u i - u j) ^ 2 from Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.add_sum_erase (B i) _ (a := i) (by simp [B]), sub_self,
            zero_pow two_ne_zero, zero_add]]
        have hL1_eq : L1 ^ 2 = K * L2sq := by simp only [K]; field_simp [hu.ne']
        have hR2K : 2 * K ≤ (R : ℝ) := hR₁_ge.trans (by exact_mod_cast le_max_left R₁ R₂)
        exact (by rw [hL1_eq]; nlinarith :
          (R : ℝ) * L2sq ≤ 2 * ((R : ℝ) + 1) * L2sq - 2 * L1 ^ 2).trans
          (ball_truncation_sq_diff_le hN hR_le u)
      exact ((le_of_eq (by field_simp [hNreal.ne', hD_pos.ne'] :
        ((R : ℝ) / (2 * (N : ℝ) * D ^ 2)) * L2sq =
          (1 / (2 * (N : ℝ))) * ((R : ℝ) * L2sq) / D ^ 2)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
          (sq_nonneg D))).trans hbd
    by_cases hR12 : R₂ ≤ R₁
    · have h2R : (N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2) ≤ 2 * (R : ℝ) := by
        have hR₂_eq : R₂ = Nat.floor ((N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2)) := by
          have hlt : R₂ < N - 1 := by omega
          dsimp only [R₂] at hlt ⊢; exact min_eq_right (by omega)
        have hfl := Nat.lt_floor_add_one ((N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2))
        rw [← hR₂_eq] at hfl
        have hR2R : (R₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_right R₁ R₂
        have h2leR : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
        linarith
      have h2ρ_le : 2 * ρ ≤ 2 * C * ((R : ℝ) / N) ^ ((2 : ℝ) / 3) := by
        have hdiv : (2 * ρ / C) ^ ((3 : ℝ) / 2) ≤ 2 * ((R : ℝ) / N) := by
          rw [mul_div_assoc']; exact (le_div_iff₀' hNreal).mpr h2R
        have hp := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul (by positivity),
          show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
          Real.mul_rpow (by norm_num) (by positivity)] at hp
        linarith [(div_le_iff₀ hC).mp
          (hp.trans (mul_le_mul_of_nonneg_right two_rpow_two_thirds_le_two (by positivity)))]
      have hD_sq : D ^ 2 ≤ 9 * C ^ 2 * ((R : ℝ) / N) ^ ((4 : ℝ) / 3) := by
        have hD_le : D ≤ 3 * C * ((R : ℝ) / N) ^ ((2 : ℝ) / 3) := by dsimp [D]; linarith
        exact (sq_le_sq' (by linarith) hD_le).trans_eq (by
          rw [mul_pow, mul_pow, show (((R : ℝ) / N) ^ ((2 : ℝ) / 3)) ^ 2 =
            (((R : ℝ) / N) ^ ((2 : ℝ) / 3)) ^ (2 : ℝ) by norm_cast,
            ← rpow_mul (by positivity)]; norm_num)
      have hcoeff : (1 / (18 * C ^ 2)) * ((N : ℝ) / R) ^ ((1 : ℝ) / 3) ≤
          (R : ℝ) / (2 * (N : ℝ) * D ^ 2) := by
        refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hR_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hD_sq (by positivity)))
        have hRN_pos : 0 < (R : ℝ) / N := div_pos hR_pos hNreal
        have hpow : ((R : ℝ) / N) ^ ((4 : ℝ) / 3) =
            ((R : ℝ) / N) * ((R : ℝ) / N) ^ ((1 : ℝ) / 3) := by
          rw [← rpow_one_add' hRN_pos.le (by norm_num)]; norm_num
        have hne1 : ((R : ℝ) / N) ^ ((1 : ℝ) / 3) ≠ 0 := (rpow_pos_of_pos hRN_pos _).ne'
        have hinv : ((N : ℝ) / R) ^ ((1 : ℝ) / 3) =
            (((R : ℝ) / N) ^ ((1 : ℝ) / 3))⁻¹ := by rw [← inv_rpow hRN_pos.le, inv_div]
        rw [hpow, hinv]; field_simp [hNreal.ne', hR_pos.ne', hC.ne', hne1]; ring
      have hNR_ge : (1 / 2 : ℝ) * ((N : ℝ) / K) ^ ((1 : ℝ) / 3) ≤
          ((N : ℝ) / R) ^ ((1 : ℝ) / 3) := by
        have hR3K : (R : ℝ) ≤ 3 * K := (show R = R₁ from max_eq_left hR12) ▸ hR₁_3K
        have hrp := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hNreal.le hR_pos hR3K) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [show (N : ℝ) / (3 * K) = (3 : ℝ)⁻¹ * ((N : ℝ) / K) by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num)] at hrp
        have h3inv : (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity)
            (rpow_le_two_of_le_eight (by norm_num) (by norm_num))
        exact (mul_le_mul_of_nonneg_right h3inv (by positivity)).trans hrp
      calc edgeNashConst C * min T1 T2
          ≤ (36 * C ^ 2)⁻¹ * T2 := mul_le_mul (edge_nash_const_le_inv_sq hC (by norm_num)
              (by norm_num)) (min_le_right _ _) (by positivity) (by positivity)
        _ = (1 / (18 * C ^ 2)) * ((1 / 2 : ℝ) * ((N : ℝ) / K) ^ ((1 : ℝ) / 3)) * L2sq := by
            rw [← hT2_eq]; ring
        _ ≤ (1 / (18 * C ^ 2)) * ((N : ℝ) / R) ^ ((1 : ℝ) / 3) * L2sq := by gcongr
        _ ≤ ((R : ℝ) / (2 * (N : ℝ) * D ^ 2)) * L2sq :=
            mul_le_mul_of_nonneg_right hcoeff hu.le
        _ ≤ dysonDirichletForm N lam mu u := hball_dir
    · push Not at hR12; have hR_eq : R = R₂ := max_eq_right hR12.le
      have hD_sq : D ^ 2 ≤ 16 * ρ ^ 2 := by
        have hR_fl : (R : ℝ) ≤ (N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2) :=
          (Nat.cast_le.mpr (hR_eq ▸ min_le_right _ _)).trans (Nat.floor_le (by positivity))
        have hp := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hNreal).mpr hR_fl)
          (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul (by positivity),
          show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hp
        have hmul := mul_le_mul_of_nonneg_left hp hC.le; rw [mul_div_cancel₀ _ hC.ne'] at hmul
        have hD_le : D ≤ 4 * ρ := by dsimp [D]; linarith
        exact (sq_le_sq' (by linarith) hD_le).trans_eq (by ring)
      have hstep :
          ((R : ℝ) / (32 * (N : ℝ) * ρ ^ 2)) * L2sq ≤ dysonDirichletForm N lam mu u :=
        (mul_le_mul_of_nonneg_right (by
          rw [show 32 * (N : ℝ) * ρ ^ 2 = 2 * (N : ℝ) * (16 * ρ ^ 2) by ring]
          exact div_le_div_of_nonneg_left hR_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hD_sq (by positivity))) hu.le).trans hball_dir
      have hρ_id : ρ ^ (-(1 : ℝ) / 2) = ρ ^ ((3 : ℝ) / 2) / ρ ^ 2 := by
        rw [show ρ ^ 2 = ρ ^ (2 : ℝ) by norm_cast, ← rpow_sub hρ]; norm_num
      have hρ_split :
          ρ ^ (-(1 : ℝ) / 2) / C ^ ((3 : ℝ) / 2) ≤ (R : ℝ) / ((N : ℝ) * ρ ^ 2) * 2 := by
        by_cases hcap : N - 1 ≤ Nat.floor ((N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2))
        · have hN_half : (N : ℝ) / 2 ≤ (R : ℝ) := by
            rw [show R = N - 1 by rw [hR_eq]; exact min_eq_left hcap,
              Nat.cast_sub (by omega : 1 ≤ N)]; push_cast
            have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
            linarith
          have hρ32 := rpow_le_rpow hρ.le hρC (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have h1 : ρ ^ (-(1 : ℝ) / 2) / C ^ ((3 : ℝ) / 2) ≤ 1 / ρ ^ 2 := by
            rw [hρ_id, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact h1.trans (by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
        · push Not at hcap
          have hlt : (N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2) < (R : ℝ) + 1 := by
            rw [show R = Nat.floor ((N : ℝ) * (2 * ρ / C) ^ ((3 : ℝ) / 2)) by
              rw [hR_eq]; exact min_eq_right hcap.le]; exact Nat.lt_floor_add_one _
          have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
          have hRN_ge : (2 * ρ / C) ^ ((3 : ℝ) / 2) ≤ (R : ℝ) / (N : ℝ) * 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hNreal]; linarith
          rw [mul_div_assoc, mul_rpow (by norm_num) (by positivity),
            div_rpow hρ.le hC.le] at hRN_ge
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := (one_rpow _).symm.trans_le
            (rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
          have hlow : ρ ^ ((3 : ℝ) / 2) / C ^ ((3 : ℝ) / 2) ≤ (R : ℝ) / (N : ℝ) * 2 := by
            nlinarith [mul_le_mul_of_nonneg_right h12
              (by positivity : 0 ≤ ρ ^ ((3 : ℝ) / 2) / C ^ ((3 : ℝ) / 2))]
          rw [hρ_id, div_right_comm]
          exact (div_le_div_of_nonneg_right hlow (sq_nonneg ρ)).trans_eq (by ring)
      have hC32_ne : C ^ ((3 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hC _).ne'
      have h1 : edgeNashConst C * min T1 T2 ≤
          (1 / 64 : ℝ) * (ρ ^ (-(1 : ℝ) / 2) / C ^ ((3 : ℝ) / 2)) * L2sq :=
        (mul_le_mul (edge_nash_const_le_inv_rpow hC (a := 64) (by norm_num) (by norm_num))
          (min_le_left _ _) (by positivity) (by positivity)).trans_eq
          (by dsimp [T1]; field_simp [hC32_ne])
      exact h1.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ_split (by norm_num : (0 : ℝ) ≤ 1 / 64)) hu.le).trans_eq
        (by ring)).trans hstep)
/-- **Universal edge Nash inequality** (general form): subtracting the mean controls
`X = max 0 (∑ u_i² - (∑ |u_i|)² / N)`. -/
theorem universal_edge_nash_inequality_general {N : ℕ} (hN : 2 ≤ N) {C ρ : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (hρC : ρ ≤ C) {lam mu : Fin N → ℝ}
    (hord : (StrictMono lam ∧ StrictMono mu) ∨ (StrictAnti lam ∧ StrictAnti mu))
    (hlam : ∀ i j : Fin N, |lam i - lam j| ≤
      C * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ^ ((2 : ℝ) / 3) + 2 * ρ)
    (hmu : ∀ i j : Fin N, |mu i - mu j| ≤
      C * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / N) ^ ((2 : ℝ) / 3) + 2 * ρ)
    (u : Fin N → ℝ) :
    let X := max 0 ((∑ i : Fin N, u i ^ 2) - (∑ i : Fin N, |u i|) ^ 2 / (N : ℝ))
    (edgeNashConst C / 2) * min (ρ ^ (-(1 : ℝ) / 2) * X)
        ((N : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((4 : ℝ) / 3) /
          (∑ i : Fin N, |u i|) ^ ((2 : ℝ) / 3)) ≤
      dysonDirichletForm N lam mu u := by
  intro X; have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hX : X ≤ 0
  · rw [le_antisymm hX (le_max_left _ _), mul_zero, Real.zero_rpow (by norm_num), mul_zero,
      zero_div, min_self, mul_zero]
    exact dysonDirichletForm_nonneg_of_pos_denom
      (fun _ _ hij ↦ mul_sub_pos_of_same_order hord hij) u
  · push Not at hX
    let m : ℝ := (∑ j : Fin N, u j) / (N : ℝ); let v : Fin N → ℝ := fun i ↦ u i - m
    have hv_sum : ∑ i, v i = 0 := by
      simp only [v, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, m]
      field_simp [hNreal.ne']; ring
    have hv_sq : ∑ i, v i ^ 2 = (∑ i, u i ^ 2) - (∑ i, u i) ^ 2 / (N : ℝ) := by
      simp_rw [v, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show (∑ i, 2 * u i * m) = 2 * m * ∑ i, u i by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring]
      dsimp [m]; field_simp [hNreal.ne']; ring
    have hX_le_vsq : X ≤ ∑ i, v i ^ 2 := max_le (sum_nonneg fun _ _ ↦ sq_nonneg _) (by
      have h1 := abs_sum_le_sum_abs u Finset.univ
      have habs : (∑ i, u i) ^ 2 ≤ (∑ i, |u i|) ^ 2 := by
        rw [← sq_abs (∑ i, u i)]
        exact sq_le_sq' (by linarith [abs_nonneg (∑ i, u i)]) h1
      rw [hv_sq]; linarith [div_le_div_of_nonneg_right habs hNreal.le])
    have hv_pos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le hX hX_le_vsq
    have hv_l1_le : ∑ i, |v i| ≤ 2 * ∑ i, |u i| :=
      (sum_le_sum fun i _ ↦ abs_sub (u i) m).trans ((by rw [sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] : _ = (∑ i, |u i|) + (N : ℝ) * |m|).trans_le (by
          rw [show (N : ℝ) * |m| = |∑ j, u j| by
            dsimp [m]; rw [abs_div, abs_of_pos hNreal]; field_simp [hNreal.ne']]
          linarith [abs_sum_le_sum_abs u Finset.univ]))
    have hv_l1_pos : 0 < ∑ i, |v i| := sum_abs_pos_of_sum_sq_pos hv_pos
    have hnash := universal_edge_nash_inequality hN hC hρ hρC hord hlam hmu hv_sum hv_pos
    rw [dysonDirichletForm_sub_const N lam mu u m] at hnash
    have hT1 : (1 / 2 : ℝ) * (ρ ^ (-(1 : ℝ) / 2) * X) ≤
        ρ ^ (-(1 : ℝ) / 2) * ∑ i, v i ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hX_le_vsq (by positivity : 0 ≤ ρ ^ (-(1 : ℝ) / 2)),
        show 0 ≤ ρ ^ (-(1 : ℝ) / 2) * X by positivity]
    have hT2 : (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((4 : ℝ) / 3) /
          (∑ i, |u i|) ^ ((2 : ℝ) / 3)) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) *
            (∑ i, v i ^ 2) ^ ((4 : ℝ) / 3) / (∑ i, |v i|) ^ ((2 : ℝ) / 3) := by
      have hden := ((rpow_le_rpow hv_l1_pos.le hv_l1_le (by norm_num)).trans_eq
        (mul_rpow (by norm_num) (by linarith))).trans
        (mul_le_mul_of_nonneg_right two_rpow_two_thirds_le_two (by positivity))
      rw [show (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((4 : ℝ) / 3) /
            (∑ i, |u i|) ^ ((2 : ℝ) / 3)) = (N : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((4 : ℝ) / 3) /
            (2 * (∑ i, |u i|) ^ ((2 : ℝ) / 3)) by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hX.le hX_le_vsq (by norm_num)) (by positivity))
        (rpow_pos_of_pos hv_l1_pos _) hden
    have hmin := (mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_le
      (min_le_min hT1 hT2)
    rw [show edgeNashConst C / 2 = edgeNashConst C * (1 / 2) by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hmin (edgeNashConst_pos hC).le).trans hnash
/-! ### Pillar 2: Stroock--Varopoulos Algebraic Inequality -/
private lemma stroock_varopoulos_scalar_of_le {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (hba : b ≤ a) :
    ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) * (a ^ q - b ^ q) ^ 2 ≤
      (a ^ (2 * q - 1) - b ^ (2 * q - 1)) * (a - b) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · set I₀ : ℝ := a - b; set I₁ : ℝ := (a ^ q - b ^ q) / (q : ℝ)
    set I₂ : ℝ := (a ^ (2 * q - 1) - b ^ (2 * q - 1)) / (2 * (q : ℝ) - 1)
    have hI₀ : 0 < I₀ := sub_pos.mpr hlt
    have h2q1 : (0 : ℝ) < 2 * (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hint1 : (∫ x in b..a, x ^ (q - 1)) = I₁ := by
      rw [integral_pow, show q - 1 + 1 = q by omega, Nat.cast_sub hq]; simp [I₁]
    have hint2 : (∫ x in b..a, x ^ (2 * q - 2)) = I₂ := by
      rw [integral_pow, show 2 * q - 2 + 1 = 2 * q - 1 by omega,
        Nat.cast_sub (by omega : 2 ≤ 2 * q)]; push_cast; simp only [I₂]; congr 1; ring
    have hnn : 0 ≤ ∫ x in b..a, (I₀ * x ^ (q - 1) - I₁) ^ 2 :=
      intervalIntegral.integral_nonneg hba (fun x _ ↦ sq_nonneg (I₀ * x ^ (q - 1) - I₁))
    have hc : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ n) MeasureTheory.volume b a :=
      fun n ↦ (continuous_pow n).intervalIntegrable b a
    have hexp : (∫ x in b..a, (I₀ * x ^ (q - 1) - I₁) ^ 2) =
        I₀ ^ 2 * I₂ - 2 * I₀ * I₁ ^ 2 + I₁ ^ 2 * I₀ := by
      have hfun : (fun x : ℝ ↦ (I₀ * x ^ (q - 1) - I₁) ^ 2) = fun x : ℝ ↦
          (I₀ ^ 2 * x ^ (2 * q - 2) - 2 * I₀ * I₁ * x ^ (q - 1)) + I₁ ^ 2 * 1 := by
        ext x
        have hp : (x ^ (q - 1)) ^ 2 = x ^ (2 * q - 2) := by
          rw [← pow_mul, show (q - 1) * 2 = 2 * q - 2 by omega]
        linear_combination I₀ ^ 2 * hp
      rw [hfun, intervalIntegral.integral_add (((hc _).const_mul _).sub ((hc _).const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub ((hc _).const_mul _) ((hc _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint2, hint1,
        show (∫ _x in b..a, (1 : ℝ)) = I₀ by simp [I₀]]; ring
    have hsq : I₁ ^ 2 ≤ I₀ * I₂ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (by simpa only [I₀, I₁, I₂, div_pow, mul_div_assoc] using hsq :
        (a ^ q - b ^ q) ^ 2 / (q : ℝ) ^ 2 ≤
          (a - b) * (a ^ (2 * q - 1) - b ^ (2 * q - 1)) / (2 * (q : ℝ) - 1)) h2q1.le
    rw [mul_div_cancel₀ _ h2q1.ne'] at hmul
    linarith [show ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) * (a ^ q - b ^ q) ^ 2 =
        (2 * (q : ℝ) - 1) * ((a ^ q - b ^ q) ^ 2 / (q : ℝ) ^ 2) by ring,
      show (a ^ (2 * q - 1) - b ^ (2 * q - 1)) * (a - b) =
        (a - b) * (a ^ (2 * q - 1) - b ^ (2 * q - 1)) by ring]
/-- **Scalar Stroock--Varopoulos inequality**: for `q ≥ 1` and `a, b : ℝ`,
`((2q - 1) / q²) (a^q - b^q)² ≤ (a^(2q - 1) - b^(2q - 1)) (a - b)`. -/
theorem stroock_varopoulos_scalar {q : ℕ} (hq : 1 ≤ q) (a b : ℝ) :
    ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) * (a ^ q - b ^ q) ^ 2 ≤
      (a ^ (2 * q - 1) - b ^ (2 * q - 1)) * (a - b) := by
  rcases le_total b a with hba | hab
  · exact stroock_varopoulos_scalar_of_le hq hba
  · linarith [stroock_varopoulos_scalar_of_le hq hab,
      show (b ^ q - a ^ q) ^ 2 = (a ^ q - b ^ q) ^ 2 by ring,
      show (b ^ (2 * q - 1) - a ^ (2 * q - 1)) * (b - a) =
        (a ^ (2 * q - 1) - b ^ (2 * q - 1)) * (a - b) by ring]
private lemma two_mul_sum_erase_symm {N : ℕ} (g : Fin N → Fin N → ℝ) :
    2 * (∑ i : Fin N, ∑ j ∈ univ.erase i, g i j) =
      ∑ i : Fin N, ∑ j ∈ univ.erase i, (g i j + g j i) := by
  have hexp (h : Fin N → Fin N → ℝ) : (∑ i, ∑ j ∈ univ.erase i, h i j) =
      ∑ i, ∑ j, if j ≠ i then h i j else 0 := sum_congr rfl fun i _ ↦ by
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl; ext j; simp
  rw [hexp g, hexp (fun i j ↦ g i j + g j i), two_mul]
  have hcomm : (∑ i, ∑ j, if j ≠ i then g i j else 0) =
      ∑ i, ∑ j, if j ≠ i then g j i else 0 := by
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j <;> simp [hij, Ne.symm]
  conv_lhs => arg 2; rw [hcomm]
  rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by split_ifs <;> ring
/-- **Weighted-graph Stroock--Varopoulos inequality** for symmetric nonnegative edge weights. -/
theorem stroock_varopoulos_graph {N q : ℕ} (hq : 1 ≤ q) {c : Fin N → Fin N → ℝ}
    (hc_symm : ∀ i j, c i j = c j i) (hc_nn : ∀ i j, 0 ≤ c i j) (w : Fin N → ℝ) :
    ((2 * (q : ℝ) - 1) / (2 * (q : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * (w i ^ q - w j ^ q) ^ 2 ≤
      ∑ i : Fin N, w i ^ (2 * q - 1) * ∑ j ∈ Finset.univ.erase i, c i j * (w i - w j) := by
  have hrhs : 2 * (∑ i : Fin N, w i ^ (2 * q - 1) *
        ∑ j ∈ Finset.univ.erase i, c i j * (w i - w j)) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        c i j * ((w i ^ (2 * q - 1) - w j ^ (2 * q - 1)) * (w i - w j)) := by
    rw [show (∑ i : Fin N, w i ^ (2 * q - 1) *
          ∑ j ∈ Finset.univ.erase i, c i j * (w i - w j)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i ^ (2 * q - 1) * (c i j * (w i - w j))
      from Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, two_mul_sum_erase_symm]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hc_symm j i]; ring
  have hbound : ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * (w i ^ q - w j ^ q) ^ 2 ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        c i j * ((w i ^ (2 * q - 1) - w j ^ (2 * q - 1)) * (w i - w j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [show ((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) * (c i j * (w i ^ q - w j ^ q) ^ 2) =
        c i j * (((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) * (w i ^ q - w j ^ q) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (stroock_varopoulos_scalar hq (w i) (w j)) (hc_nn i j)
  linarith [show ((2 * (q : ℝ) - 1) / (2 * (q : ℝ) ^ 2)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * (w i ^ q - w j ^ q) ^ 2 =
      (1 / 2 : ℝ) * (((2 * (q : ℝ) - 1) / (q : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * (w i ^ q - w j ^ q) ^ 2) by ring]
/-- Moment functional `Φ_{q, s}(w) = (∑ i, w_i^(2q))^s` used in Moser iteration. -/
def dysonMomentPow {N : ℕ} (q s : ℕ) (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i ^ (2 * q)) ^ s
/-- Definitional expansion of `dysonMomentPow`. -/
theorem dysonMomentPow_def {N : ℕ} (q s : ℕ) (w : Fin N → ℝ) :
    dysonMomentPow q s w = (∑ i : Fin N, w i ^ (2 * q)) ^ s := (rfl)
/-- **Dyson drift Stroock--Varopoulos dissipation** for co-ordered configurations `lam, mu`. -/
theorem dysonDrift_stroock_varopoulos {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {lam mu : Fin N → ℝ}
    (hord : (StrictMono lam ∧ StrictMono mu) ∨ (StrictAnti lam ∧ StrictAnti mu)) :
    ∑ i : Fin N,
        (lam i - mu i) ^ (2 * q - 1) * (dysonDrift β γ lam i - dysonDrift β γ mu i) ≤
      -(γ / 2) * (∑ i : Fin N, (lam i - mu i) ^ (2 * q)) -
        (β * (N : ℝ) * (2 * (q : ℝ) - 1) / (2 * (q : ℝ) ^ 2)) *
          dysonDirichletForm N lam mu (fun i ↦ (lam i - mu i) ^ q) := by
  let w : Fin N → ℝ := fun i ↦ lam i - mu i
  let c : Fin N → Fin N → ℝ := fun i j ↦ ((lam i - lam j) * (mu i - mu j))⁻¹
  have hc_symm : ∀ i j, c i j = c j i := fun i j ↦ by
    dsimp [c]; rw [show lam j - lam i = -(lam i - lam j) by ring,
      show mu j - mu i = -(mu i - mu j) by ring, neg_mul_neg]
  have hc_nn : ∀ i j, 0 ≤ c i j := fun i j ↦ by
    dsimp [c]; by_cases hij : i = j
    · subst hij; simp
    · exact inv_nonneg.mpr (mul_sub_pos_of_same_order hord hij).le
  have hsplit :
      (∑ i : Fin N, w i ^ (2 * q - 1) * (dysonDrift β γ lam i - dysonDrift β γ mu i)) =
        -(γ / 2) * (∑ i : Fin N, w i ^ (2 * q)) - (β / 2) * ∑ i : Fin N, w i ^ (2 * q - 1) *
          ∑ j ∈ Finset.univ.erase i, c i j * (w i - w j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [dysonDrift_apply, dysonDrift_apply]
    have hpow : w i ^ (2 * q - 1) * w i = w i ^ (2 * q) := by
      rw [← pow_succ, show 2 * q - 1 + 1 = 2 * q by omega]
    have hinv_diff : (∑ j ∈ Finset.univ.erase i, (lam i - lam j)⁻¹) -
          (∑ j ∈ Finset.univ.erase i, (mu i - mu j)⁻¹) =
        -∑ j ∈ Finset.univ.erase i, c i j * (w i - w j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpos := mul_sub_pos_of_same_order hord (Finset.ne_of_mem_erase hj).symm
      dsimp [c, w]; field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne']; ring
    linear_combination -(γ / 2) * hpow + (β / 2) * w i ^ (2 * q - 1) * hinv_diff
  have hsv := stroock_varopoulos_graph hq hc_symm hc_nn w
  have hdir_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, c i j * (w i ^ q - w j ^ q) ^ 2) =
      2 * (N : ℝ) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q) := by
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [dysonDirichletForm_def, ← mul_assoc,
      mul_one_div_cancel (by positivity : 2 * (N : ℝ) ≠ 0), one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  rw [hdir_eq] at hsv; rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left hsv (by positivity : 0 ≤ β / 2)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  linarith [show (β / 2) * (((2 * (q : ℝ) - 1) / (2 * (q : ℝ) ^ 2)) *
        (2 * (N : ℝ) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q))) =
      (β * (N : ℝ) * (2 * (q : ℝ) - 1) / (2 * (q : ℝ) ^ 2)) *
        dysonDirichletForm N lam mu (fun i ↦ w i ^ q) by field_simp [hq_ne]]
/-- **Drift-dissipation inequality for `Φ_{q, s}(w) = (∑ i, w_i^(2q))^s`**. -/
theorem dysonMomentPow_drift_dissipation {N q s : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {lam mu : Fin N → ℝ}
    (hord : (StrictMono lam ∧ StrictMono mu) ∨ (StrictAnti lam ∧ StrictAnti mu)) :
    let w : Fin N → ℝ := fun i ↦ lam i - mu i
    2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
        ∑ i : Fin N, w i ^ (2 * q - 1) * (dysonDrift β γ lam i - dysonDrift β γ mu i) ≤
      -γ * (q : ℝ) * (s : ℝ) * dysonMomentPow q s w -
        (β * (N : ℝ) * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
          (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
          dysonDirichletForm N lam mu (fun i ↦ w i ^ q) := by
  intro w
  have hsum_nn : 0 ≤ ∑ i : Fin N, w i ^ (2 * q) := Finset.sum_nonneg fun i _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  have hbase := mul_le_mul_of_nonneg_left (dysonDrift_stroock_varopoulos hN hq hβ γ hord)
    (by positivity : 0 ≤ 2 * (q : ℝ) * (s : ℝ) * (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1))
  have hpow_s : (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) * (∑ i : Fin N, w i ^ (2 * q)) =
      dysonMomentPow q s w := by rw [dysonMomentPow_def, ← pow_succ, show s - 1 + 1 = s by omega]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hbase.trans_eq ?_; rw [mul_sub, ← hpow_s]; dsimp only [w]
  congr 1 <;> [ring; field_simp [hq_ne]]
/-- Differential form of `dysonMomentPow_drift_dissipation` along Dyson flow trajectories. -/
theorem hasDerivAt_dysonMomentPow_le {N q s : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    {β : ℝ} (hβ : 0 ≤ β) (γ t : ℝ) {lam mu : ℝ → Fin N → ℝ}
    (hord : (StrictMono (lam t) ∧ StrictMono (mu t)) ∨
      (StrictAnti (lam t) ∧ StrictAnti (mu t)))
    (hlam : ∀ i : Fin N, HasDerivAt (fun r ↦ lam r i) (dysonDrift β γ (lam t) i) t)
    (hmu : ∀ i : Fin N, HasDerivAt (fun r ↦ mu r i) (dysonDrift β γ (mu t) i) t) :
    ∃ D : ℝ,
      HasDerivAt (fun r ↦ dysonMomentPow q s (fun i ↦ lam r i - mu r i)) D t ∧
      D ≤ -γ * (q : ℝ) * (s : ℝ) * dysonMomentPow q s (fun i ↦ lam t i - mu t i) -
        (β * (N : ℝ) * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
          (∑ i : Fin N, (lam t i - mu t i) ^ (2 * q)) ^ (s - 1) *
          dysonDirichletForm N (lam t) (mu t) (fun i ↦ (lam t i - mu t i) ^ q) := by
  let w : ℝ → Fin N → ℝ := fun r i ↦ lam r i - mu r i
  have hsum_deriv : HasDerivAt (fun r ↦ ∑ i : Fin N, w r i ^ (2 * q))
      ((2 * (q : ℝ)) * ∑ i : Fin N, w t i ^ (2 * q - 1) *
        (dysonDrift β γ (lam t) i - dysonDrift β γ (mu t) i)) t := by
    refine (HasDerivAt.fun_sum fun i _ ↦
      ((hlam i).fun_sub (hmu i)).fun_pow (2 * q)).congr_deriv ?_
    symm; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [w]; push_cast; ring
  refine ⟨_, by simpa only [dysonMomentPow_def] using hsum_deriv.fun_pow s, ?_⟩
  have hbase := dysonMomentPow_drift_dissipation hN hq hs hβ γ hord
  dsimp only at hbase; linarith
/-! ### Pillar 3: Discrete-Time Moser Iteration and Nonlinear Riccati Decay -/
private lemma rpow_neg_sub_ge {α x y : ℝ} (hα : 0 < α) (hy : 0 < y) (hyx : y ≤ x) :
    α * x ^ (-α - 1) * (x - y) ≤ y ^ (-α) - x ^ (-α) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hderiv : ∀ t ∈ Set.Icc y x,
        HasDerivAt (fun r : ℝ ↦ r ^ (-α)) (-α * t ^ (-α - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hy ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ (-α))
      (fun t ↦ -α * t ^ (-α - 1)) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hc_pos : 0 < c := lt_trans hy hc.1
    have hpow_le : x ^ (-α - 1) ≤ c ^ (-α - 1) := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg (lt_trans hy hlt).le,
        Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
        (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
    rw [show y ^ (-α) - x ^ (-α) = α * c ^ (-α - 1) * (x - y) by
      linarith [(eq_div_iff (sub_pos.mpr hlt).ne').mp hslope]]; gcongr
private lemma riccati_crossover_ge {α γ κ x : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ)
    (hx : (κ / γ) ^ (1 / α) ≤ x) : κ * x ≤ γ * x ^ (1 + α) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hκ hγ) _) hx
  have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (div_pos hκ hγ) _).le hx hα.le
  rw [← Real.rpow_mul (div_pos hκ hγ).le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le; rw [mul_div_cancel₀ _ hγ.ne'] at h2
  rw [Real.rpow_add hx0, Real.rpow_one]; nlinarith
private lemma riccati_crossover_le {α γ κ x : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ)
    (hx0 : 0 < x) (hx : x ≤ (κ / γ) ^ (1 / α)) : γ * x ^ (1 + α) ≤ κ * x := by
  have h1 := Real.rpow_le_rpow hx0.le hx hα.le
  rw [← Real.rpow_mul (div_pos hκ hγ).le, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le; rw [mul_div_cancel₀ _ hγ.ne'] at h2
  rw [Real.rpow_add hx0, Real.rpow_one]; nlinarith
/-- **Discrete two-regime nonlinear Riccati decay lemma**: if `f : ℕ → ℝ` satisfies the
dissipative recurrence with crossover `min(κ g, γ g^(1+α))` and additive perturbation `h δ`,
then for `h κ ≤ 1` and `T₁ > 0`, `f M ≤ B + max (E + h δ) ((2 / (α γ T₁))^(1/α))`. -/
theorem discrete_riccati_decay {α γ κ B δ h : ℝ} {M : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hh : 0 < h) (hhκ : h * κ ≤ 1)
    {f : ℕ → ℝ}
    (hrec : ∀ k < M, f (k + 1) ≤ f k -
      h * min (κ * max 0 (f k - B)) (γ * (max 0 (f k - B)) ^ (1 + α)) + h * δ)
    (hT₁ : 0 < (M : ℝ) * h -
      (2 / κ) * Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α))) - h) :
    f M ≤ B + max (max ((2 * δ / γ) ^ (1 / (1 + α))) (2 * δ / κ) + h * δ)
      ((2 / (α * γ * ((M : ℝ) * h - (2 / κ) *
        Real.log (max 1 (max 0 (f 0 - B) / (κ / γ) ^ (1 / α))) - h))) ^ (1 / α)) := by
  classical
  let g : ℕ → ℝ := fun k ↦ max 0 (f k - B); let xstar : ℝ := (κ / γ) ^ (1 / α)
  let E : ℝ := max ((2 * δ / γ) ^ (1 / (1 + α))) (2 * δ / κ)
  let T₁ : ℝ := (M : ℝ) * h - (2 / κ) * Real.log (max 1 (g 0 / xstar)) - h
  have hE_nn : 0 ≤ E := le_trans (by positivity : 0 ≤ 2 * δ / κ) (le_max_right _ _)
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos (div_pos hκ hγ) _
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ le_max_left _ _
  have hmin_nn : ∀ k, 0 ≤ min (κ * g k) (γ * (g k) ^ (1 + α)) := fun k ↦
    le_min (mul_nonneg hκ.le (hg_nn k)) (mul_nonneg hγ.le (Real.rpow_nonneg (hg_nn k) _))
  have hg_rec : ∀ k < M,
      g (k + 1) ≤ g k - h * min (κ * g k) (γ * (g k) ^ (1 + α)) + h * δ := fun k hk ↦ by
    refine max_le ?_ ?_
    · have h1 : h * min (κ * g k) (γ * (g k) ^ (1 + α)) ≤ (h * κ) * g k := by
        nlinarith [min_le_left (κ * g k) (γ * (g k) ^ (1 + α))]
      nlinarith [mul_le_mul_of_nonneg_right hhκ (hg_nn k), mul_nonneg hh.le hδ]
    · have := hrec k hk; have hfk : f k - B ≤ g k := le_max_right _ _
      dsimp [g] at hfk ⊢; linarith
  have hdiss : ∀ x, E ≤ x → 2 * δ ≤ min (κ * x) (γ * x ^ (1 + α)) := fun x hx ↦
    le_min (by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hκ.le
      rwa [mul_div_cancel₀ _ hκ.ne'] at this) (by
      have h2 := rpow_le_rpow (by positivity) ((le_max_left _ _).trans hx)
        (by linarith : (0 : ℝ) ≤ 1 + α)
      rw [← rpow_mul (by positivity), one_div_mul_cancel (by linarith), rpow_one] at h2
      have := mul_le_mul_of_nonneg_left h2 hγ.le; rwa [mul_div_cancel₀ _ hγ.ne'] at this)
  have hinv : ∀ d k, k + d = M → g k ≤ E + h * δ → g M ≤ E + h * δ := by
    intro d; induction d with
    | zero => intro k hk hgk; simp only [add_zero] at hk; rwa [← hk]
    | succ d ih =>
      intro k hk hgk; refine ih (k + 1) (by omega) ?_
      by_cases hle : g k ≤ E
      · linarith [hg_rec k (by omega), mul_nonneg hh.le (hmin_nn k)]
      · push Not at hle; nlinarith [hdiss (g k) hle.le, hg_rec k (by omega)]
  suffices hgoal : g M ≤ max (E + h * δ) ((2 / (α * γ * T₁)) ^ (1 / α)) by
    linarith [le_max_right (0 : ℝ) (f M - B)]
  by_cases hsmall : g M ≤ E + h * δ
  · exact hsmall.trans (le_max_left _ _)
  · push Not at hsmall; refine le_trans ?_ (le_max_right _ _)
    have hgt : ∀ k ≤ M, E + h * δ < g k := fun k hk ↦ by
      by_contra hle; push Not at hle; exact hsmall.not_ge (hinv (M - k) k (by omega) hle)
    have hpos : ∀ k ≤ M, 0 < g k := fun k hk ↦ lt_of_le_of_lt (by positivity) (hgt k hk)
    have hstep : ∀ k < M, g (k + 1) ≤ g k - (h / 2) * min (κ * g k) (γ * (g k) ^ (1 + α)) :=
      fun k hk ↦ by
        have hd := hdiss (g k) (by linarith [hgt k hk.le, mul_nonneg hh.le hδ])
        linarith [hg_rec k hk, mul_le_mul_of_nonneg_left hd hh.le]
    have hanti_step : ∀ k < M, g (k + 1) ≤ g k := fun k hk ↦ by
      linarith [hstep k hk, mul_nonneg (by positivity : 0 ≤ h / 2) (hmin_nn k)]
    have hanti : ∀ i j, i ≤ j → j ≤ M → g j ≤ g i := fun i j ↦ by
      induction j with
      | zero => intro hij _; simp only [Nat.le_zero.mp hij, le_rfl]
      | succ j ih =>
        intro hij hjM; rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (hanti_step j (by omega)).trans (ih (by omega) (by omega))
    have hex : ∃ k, k ≤ M ∧ (k = M ∨ g k ≤ xstar) := ⟨M, le_rfl, Or.inl rfl⟩
    let m₁ : ℕ := Nat.find hex; have hm₁_spec := Nat.find_spec hex
    have hm₁_gt : ∀ k < m₁, xstar < g k := fun k hk ↦ by
      by_contra hle; push Not at hle; exact Nat.find_min hex hk ⟨by omega, Or.inr hle⟩
    have hm₁_bound : (m₁ : ℝ) * h ≤ (2 / κ) * Real.log (max 1 (g 0 / xstar)) + h := by
      rcases Nat.eq_zero_or_pos m₁ with hm0 | hmpos
      · rw [hm0, Nat.cast_zero, zero_mul]
        have hlog : 0 ≤ Real.log (max 1 (g 0 / xstar)) := Real.log_nonneg (le_max_left _ _)
        positivity
      · have hexp : ∀ j ≤ m₁ - 1, g j ≤ Real.exp (-(j : ℝ) * (h * κ / 2)) * g 0 := by
          intro j; induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj; have hlin : g (j + 1) ≤ (1 - h * κ / 2) * g j := by
              have hs := hstep j (by omega)
              rw [min_eq_left (riccati_crossover_ge hα hγ hκ (hm₁_gt j (by omega)).le)] at hs
              linarith
            have hex1 : 1 - h * κ / 2 ≤ exp (-(h * κ / 2)) := by
              linarith [add_one_le_exp (-(h * κ / 2))]
            exact (hlin.trans (mul_le_mul_of_nonneg_right hex1 (hg_nn j))).trans
              ((mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans_eq
                (by rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring))
        have h1 := lt_of_lt_of_le (hm₁_gt (m₁ - 1) (by omega)) (hexp (m₁ - 1) le_rfl)
        have hlt_r : exp (((m₁ - 1 : ℕ) : ℝ) * (h * κ / 2)) < max 1 (g 0 / xstar) := by
          have hm := mul_lt_mul_of_pos_left h1 (exp_pos (((m₁ - 1 : ℕ) : ℝ) * (h * κ / 2)))
          rw [← mul_assoc, ← exp_add, show ((m₁ - 1 : ℕ) : ℝ) * (h * κ / 2) +
            -((m₁ - 1 : ℕ) : ℝ) * (h * κ / 2) = 0 by ring, exp_zero, one_mul] at hm
          exact lt_of_lt_of_le ((lt_div_iff₀ hxstar_pos).mpr hm) (le_max_right _ _)
        have hmul_κ := mul_lt_mul_of_pos_left ((lt_log_iff_exp_lt
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr hlt_r) (div_pos two_pos hκ)
        rw [Nat.cast_sub hmpos, Nat.cast_one] at hmul_κ
        linarith [show (2 / κ) * (((m₁ : ℝ) - 1) * (h * κ / 2)) = ((m₁ : ℝ) - 1) * h by
          field_simp [hκ.ne']]
    have hT₁_le : T₁ ≤ ((M : ℝ) - (m₁ : ℝ)) * h := by dsimp [T₁]; linarith
    have hm₁_lt_M : m₁ < M := by
      exact_mod_cast (sub_pos.mp (by nlinarith : (0 : ℝ) < (M : ℝ) - (m₁ : ℝ)))
    have hgm₁_le : g m₁ ≤ xstar := hm₁_spec.2.resolve_left hm₁_lt_M.ne
    have htele : ∀ d, m₁ + d ≤ M →
        (g m₁) ^ (-α) + (d : ℝ) * (α * h * γ / 2) ≤ (g (m₁ + d)) ^ (-α) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd; let k := m₁ + d; have hkM : k < M := by omega
        have hdrop : (h * γ / 2) * (g k) ^ (1 + α) ≤ g k - g (k + 1) := by
          have hs := hstep k hkM
          rw [min_eq_right (riccati_crossover_le hα hγ hκ (hpos k hkM.le)
            ((hanti m₁ k (by omega) hkM.le).trans hgm₁_le))] at hs; linarith
        have hconv := rpow_neg_sub_ge hα (hpos (k + 1) hd) (hanti_step k hkM)
        have hcancel : (g k) ^ (-α - 1) * (g k) ^ (1 + α) = 1 := by
          rw [← rpow_add (hpos k hkM.le), show (-α - 1) + (1 + α) = 0 by ring, rpow_zero]
        have h1 := mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ α * (g k) ^ (-α - 1))
        have h2 : α * (g k) ^ (-α - 1) * ((h * γ / 2) * (g k) ^ (1 + α)) = α * h * γ / 2 := by
          linear_combination (α * h * γ / 2) * hcancel
        have hih := ih (by omega); rw [show m₁ + (d + 1) = k + 1 by omega]; push_cast; linarith
    have hfinal := htele (M - m₁) (by omega)
    rw [show m₁ + (M - m₁) = M by omega, Nat.cast_sub hm₁_lt_M.le] at hfinal
    have hlow : α * γ * T₁ / 2 ≤ (g M) ^ (-α) := by
      linarith [rpow_nonneg (hg_nn m₁) (-α),
        mul_le_mul_of_nonneg_right hT₁_le (by positivity : 0 ≤ α * γ / 2)]
    have hinv_le : (g M) ^ α ≤ 2 / (α * γ * T₁) := by
      rw [rpow_neg (hg_nn M)] at hlow
      have h1 := inv_anti₀ (by positivity : 0 < α * γ * T₁ / 2) hlow
      rwa [inv_inv, inv_div] at h1
    have hr := rpow_le_rpow (rpow_nonneg (hg_nn M) α) hinv_le (by positivity : 0 ≤ 1 / α)
    rwa [← rpow_mul (hg_nn M), mul_one_div_cancel hα.ne', rpow_one] at hr
/-- **General `K`-step dyadic Moser telescoping**: chaining `A (m + 1) ≤ q^(2^(K+1-m)) * A m`
for `m = 1, ..., K` with `q = C_step / (N * (T / K)³)` yields the `2^(K+2)`-th root estimate. -/
theorem moser_dyadic_iteration {K : ℕ} (hK : 1 ≤ K) {N T C_step : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hC : 0 < C_step) {A : Fin (K + 2) → ℝ} (hA : ∀ m, 0 ≤ A m)
    (hstep : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K),
      A ⟨m + 1, by omega⟩ ≤ (C_step / (N * (T / (K : ℝ)) ^ 3)) ^ (2 ^ (K + 1 - m)) *
        A ⟨m, by omega⟩) :
    (A ⟨K + 1, by omega⟩) ^ (1 / ((2 ^ (K + 2) : ℕ) : ℝ)) ≤
      ((K : ℝ) ^ 3 * C_step) ^ ((1 : ℝ) / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ)) *
        (N * T ^ 3) ^ (-((1 : ℝ) / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ))) *
        (A ⟨1, by omega⟩) ^ (1 / ((2 ^ (K + 2) : ℕ) : ℝ)) := by
  let q : ℝ := C_step / (N * (T / (K : ℝ)) ^ 3)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega); have hq_pos : 0 < q := by positivity
  have hchain : ∀ d : ℕ, (hd : d ≤ K) →
      A ⟨d + 1, by omega⟩ ≤ q ^ (2 ^ (K + 1) - 2 ^ (K + 1 - d)) * A ⟨1, by omega⟩ := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine (hstep (d + 1) (by omega) hd).trans ((mul_le_mul_of_nonneg_left (ih (by omega))
        (pow_nonneg hq_pos.le (2 ^ (K + 1 - (d + 1))))).trans_eq ?_)
      rw [← mul_assoc, ← pow_add]; congr 2
      have h1 : 2 ^ (K + 1 - d) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (K - d) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (K + 1 - d) = 2 ^ (K - d) + 2 ^ (K - d) := by
        rw [show K + 1 - d = (K - d) + 1 by omega, pow_succ]; omega
      rw [show K + 1 - (d + 1) = K - d by omega] at *; omega
  have hexp_eq : ((2 ^ (K + 1) - 2 ^ (K + 1 - K) : ℕ) : ℝ) * (1 / ((2 ^ (K + 2) : ℕ) : ℝ)) =
      (1 : ℝ) / 2 - 1 / ((2 ^ (K + 1) : ℕ) : ℝ) := by
    rw [show K + 1 - K = 1 by omega, pow_one, Nat.cast_sub (le_trans (by norm_num)
        (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ K + 1))),
      pow_succ (2 : ℕ) (K + 1)]; push_cast
    have hne : (2 : ℝ) ^ (K + 1) ≠ 0 := by positivity
    field_simp [hne]
  refine (Real.rpow_le_rpow (hA ⟨K + 1, by omega⟩) (hchain K le_rfl)
    (by positivity : 0 ≤ 1 / ((2 ^ (K + 2) : ℕ) : ℝ))).trans_eq ?_
  rw [Real.mul_rpow (pow_nonneg hq_pos.le _) (hA ⟨1, by omega⟩), ← Real.rpow_natCast q,
    ← Real.rpow_mul hq_pos.le, hexp_eq, show q = ((K : ℝ) ^ 3 * C_step) / (N * T ^ 3) by
      dsimp [q]; field_simp [hN.ne', hT.ne', hKpos.ne'],
    Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
/-- **5-step Moser iteration combining lemma**: telescopes `m = 1..5` with `s_m = 2^(6 - m)`. -/
theorem moser_five_step_iteration {N T C_step : ℝ} (hN : 0 < N) (hT : 0 < T) (hC : 0 < C_step)
    {A : Fin 7 → ℝ} (hA : ∀ m, 0 ≤ A m)
    (hstep : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm5 : m ≤ 5),
      A ⟨m + 1, by omega⟩ ≤ (C_step / (N * (T / 5) ^ 3)) ^ (2 ^ (6 - m)) *
        A ⟨m, by omega⟩) :
    (A 6) ^ ((1 : ℝ) / 128) ≤
      (125 * C_step) ^ ((31 : ℝ) / 64) * N ^ (-(1 : ℝ) / 2 + 1 / 64) *
        T ^ (-(3 : ℝ) / 2 + 3 / 64) * (A 1) ^ ((1 : ℝ) / 128) := by
  have hgen := moser_dyadic_iteration (K := 5) (by norm_num) hN hT hC hA
    (fun m hm1 hm5 ↦ by simpa using hstep m hm1 hm5)
  change (A 6) ^ _ ≤ _ * (A 1) ^ _ at hgen; refine hgen.trans_eq ?_
  rw [show (1 / ((2 ^ (5 + 2) : ℕ) : ℝ)) = (1 : ℝ) / 128 by norm_num,
    show ((1 : ℝ) / 2 - 1 / ((2 ^ (5 + 1) : ℕ) : ℝ)) = (31 : ℝ) / 64 by norm_num,
    show (((5 : ℕ) : ℝ) ^ 3 * C_step) = 125 * C_step by norm_num,
    Real.mul_rpow hN.le (pow_nonneg hT.le 3),
    show (T ^ 3) ^ (-((31 : ℝ) / 64)) = T ^ (-(3 : ℝ) / 2 + 3 / 64) by
      rw [show T ^ 3 = T ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hT.le]; norm_num,
    show -((31 : ℝ) / 64) = -(1 : ℝ) / 2 + 1 / 64 by norm_num]; ring

/-! ### Pillar 4: Rayleigh--Schrödinger 2nd-Order Perturbation Theorem -/
/-- Explicit second-order Rayleigh--Schrödinger perturbation coefficient. -/
def rsSecond {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2 / (lam i - lam j)
/-- Definitional expansion of `rsSecond`. -/
theorem rsSecond_def {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rsSecond lam A i = ∑ j ∈ Finset.univ.erase i, (A i j) ^ 2 / (lam i - lam j) := (rfl)
/-- Explicit third-order Rayleigh--Schrödinger perturbation coefficient. -/
def rsThird {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
    A i j * (A j k - (if j = k then A i i else 0)) * A k i /
      ((lam i - lam j) * (lam i - lam k))
/-- Definitional expansion of `rsThird`. -/
theorem rsThird_def {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rsThird lam A i = ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      A i j * (A j k - (if j = k then A i i else 0)) * A k i /
        ((lam i - lam j) * (lam i - lam k)) := (rfl)
/-- **Oddness of `rsThird`**: `rsThird lam (-A) i = -rsThird lam A i`. -/
@[simp] theorem rsThird_neg {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) : rsThird lam (-A) i = -rsThird lam A i := by
  rw [rsThird_def, rsThird_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Matrix.neg_apply]; split_ifs <;> ring
/-- Adding a real scalar multiple of a real symmetric matrix to a real diagonal matrix is
Hermitian. -/
theorem isHermitian_diagonal_add_smul {N : ℕ} (lam : Fin N → ℝ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (ε : ℝ) :
    (Matrix.diagonal lam + ε • A).IsHermitian := by
  ext i j
  have hAj : A j i = A i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm, hAj]
/-- A real symmetric matrix and `M.map Complex.ofReal` have identical sorted `eigenvalues₀`. -/
theorem isHermitian_map_ofReal_eigenvalues₀_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) : hM.map_ofReal.eigenvalues₀ = hM.eigenvalues₀ :=
  hM.eigenvalues₀_map_algebraMap hM.map_ofReal
private lemma roots_charpoly_diagonal_real {N : ℕ} (lam : Fin N → ℝ) :
    (Matrix.diagonal lam).charpoly.roots = Multiset.map lam Finset.univ.val := by
  rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show Multiset.map (fun i : Fin N ↦ Polynomial.X - Polynomial.C (lam i)) Finset.univ.val =
      Multiset.map (fun a : ℝ ↦ Polynomial.X - Polynomial.C a)
        (Multiset.map lam Finset.univ.val) by rw [Multiset.map_map]; rfl]
  exact Polynomial.roots_multiset_prod_X_sub_C _
/-- For antitone `lam : Fin N → ℝ`, `eigenvalues₀` of `Matrix.diagonal lam` equals `lam`. -/
theorem eigenvalues₀_diagonal_of_antitone {N : ℕ} {lam : Fin N → ℝ} (hanti : Antitone lam)
    (i : Fin N) :
    (Matrix.isHermitian_diagonal lam).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) =
      lam i := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
  have he_anti : Antitone (lam ∘ e) := fun a b hab ↦ hanti (by simpa [e] using hab)
  have hmap : Multiset.map (lam ∘ e) Finset.univ.val = Multiset.map lam Finset.univ.val := by
    rw [← Multiset.map_map]; congr 1; exact (Finset.map_univ_equiv e).symm ▸ rfl
  have hlist :
      List.ofFn (Matrix.isHermitian_diagonal lam).eigenvalues₀ = List.ofFn (lam ∘ e) := by
    rw [← (Matrix.isHermitian_diagonal lam).sort_roots_charpoly_eq_eigenvalues₀]
    change ((Matrix.diagonal lam).charpoly.roots.map id).sort (· ≥ ·) = List.ofFn (lam ∘ e)
    rw [Multiset.map_id, roots_charpoly_diagonal_real, ← hmap, Fin.univ_val_map,
      Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by simpa using he_anti.sortedGE_ofFn.pairwise)
  simpa [e] using congrFun (List.ofFn_inj.mp hlist) (Fin.cast (Fintype.card_fin N).symm i)
/-- **Uniqueness of perturbed eigenvalues under a spectral gap**: if `lam` has gap `δ > 0`,
`‖A‖ ≤ R`, `|ε| * R ≤ δ / 8`, then `diagonal lam + ε • A` has a unique eigenvalue `μ`
within `δ / 4` of `lam i` (in fact `|μ - lam i| ≤ |ε| * R`). -/
theorem existsUnique_eigenvalue_of_gap {N : ℕ} {lam : Fin N → ℝ} {δ R ε : ℝ}
    (hδ : 0 < δ) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R)
    (hεR : |ε| * R ≤ δ / 8) (i : Fin N) :
    let hM := isHermitian_diagonal_add_smul lam hA ε
    (∃! μ : ℝ, μ ∈ Set.range hM.eigenvalues₀ ∧ |μ - lam i| ≤ δ / 4) ∧
    (∀ μ ∈ Set.range hM.eigenvalues₀,
      |μ - lam i| ≤ δ / 4 → |μ - lam i| ≤ |ε| * R) ∧
    (Antitone lam →
      |hM.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) - lam i| ≤ |ε| * R) := by
  intro hM; let D := Matrix.diagonal lam; let hD := Matrix.isHermitian_diagonal lam
  have hmult : Multiset.map hD.eigenvalues₀ univ.val = Multiset.map lam univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues₀; rw [roots_charpoly_diagonal_real] at h1
    simpa [Function.comp_def] using h1.symm
  have hnodup : (Multiset.map hD.eigenvalues₀ univ.val).Nodup := by
    rw [hmult]; exact univ.nodup.map fun a b hab ↦ by
      by_contra hne; have h := hgap a b hne; rw [hab, sub_self, abs_zero] at h; linarith
  have hD_inj : Injective hD.eigenvalues₀ := fun k l hkl ↦
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
      k (Finset.mem_univ k) l (Finset.mem_univ l) hkl
  obtain ⟨k₀, _, hk₀⟩ := Multiset.mem_map.mp
    (show lam i ∈ Multiset.map hD.eigenvalues₀ Finset.univ.val by
      rw [hmult]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hweyl : ∀ l, |hM.eigenvalues₀ l - hD.eigenvalues₀ l| ≤ |ε| * R := fun l ↦ by
    have h1 := hM.abs_eigenvalues₀_sub_le_norm hD l
    rw [show (D + ε • A) - D = ε • A by abel, norm_smul, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hAR (abs_nonneg ε))
  have hclose : |hM.eigenvalues₀ k₀ - lam i| ≤ |ε| * R := by rw [← hk₀]; exact hweyl k₀
  have hfar : ∀ l, l ≠ k₀ → δ / 4 < |hM.eigenvalues₀ l - lam i| := fun l hl ↦ by
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp
      (hmult ▸ Multiset.mem_map.mpr ⟨l, Finset.mem_univ l, rfl⟩)
    have hg : δ ≤ |hD.eigenvalues₀ l - lam i| := by
      rw [← hj]; exact hgap j i fun h ↦ hl (hD_inj (by rw [← hj, h, hk₀]))
    have htri := abs_sub_abs_le_abs_sub (hD.eigenvalues₀ l - lam i)
      (hD.eigenvalues₀ l - hM.eigenvalues₀ l)
    rw [show (hD.eigenvalues₀ l - lam i) - (hD.eigenvalues₀ l - hM.eigenvalues₀ l) =
      hM.eigenvalues₀ l - lam i by ring, abs_sub_comm (hD.eigenvalues₀ l) (hM.eigenvalues₀ l)]
      at htri
    linarith [hweyl l]
  refine ⟨⟨hM.eigenvalues₀ k₀, ⟨⟨k₀, rfl⟩, hclose.trans (by linarith)⟩, ?_⟩, ?_,
    fun hanti ↦ by rw [← eigenvalues₀_diagonal_of_antitone hanti i]; exact hweyl _⟩
  · rintro _ ⟨⟨l, rfl⟩, hle⟩
    exact if hlk : l = k₀ then by rw [hlk] else False.elim ((hfar l hlk).not_ge hle)
  · rintro _ ⟨l, rfl⟩ hle
    exact if hlk : l = k₀ then by rwa [hlk] else False.elim ((hfar l hlk).not_ge hle)
private lemma sum_subtype_eq_sum_filter {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    ∑ j : {x : α // p x}, f j.val = ∑ j ∈ Finset.univ.filter p, f j :=
  (sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f).symm
private lemma sum_subtype_ne_eq_sum_erase {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid β] (i : α) (f : α → β) :
    ∑ j : {x : α // x ≠ i}, f j.val = ∑ j ∈ Finset.univ.erase i, f j :=
  (sum_subtype (Finset.univ.erase i) (fun _ ↦ by simp) f).symm
private lemma sum_dite_eq_subtype {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : {x : α // p x} → β) :
    (∑ k : α, if hk : p k then f ⟨k, hk⟩ else 0) = ∑ k : {x : α // p x}, f k := by
  rw [show (∑ k : α, if hk : p k then f ⟨k, hk⟩ else 0) =
      ∑ k ∈ Finset.univ.filter p, if hk : p k then f ⟨k, hk⟩ else 0 by
    rw [sum_filter]; exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp,
    ← sum_subtype_eq_sum_filter p (fun k ↦ if hk : p k then f ⟨k, hk⟩ else 0)]
  exact sum_congr rfl fun k _ ↦ by simp [k.property]
private lemma l2_opNorm_submatrix_subtype_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → Prop) [DecidablePred p] :
    ‖A.submatrix (Subtype.val : {j : Fin N // p j} → Fin N)
      (Subtype.val : {j : Fin N // p j} → Fin N)‖ ≤ ‖A‖ := by
  let B : Matrix {j : Fin N // p j} {j : Fin N // p j} ℝ := A.submatrix Subtype.val Subtype.val
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let xt : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun k ↦ if hk : p k then x ⟨k, hk⟩ else 0)
  have hxt_norm : ‖xt‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, xt]
    simpa only [apply_dite (· ^ 2), zero_pow two_ne_zero] using
      sum_dite_eq_subtype p (fun k ↦ x k ^ 2))
  have hmul : ∀ j : {k : Fin N // p k}, (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) j =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A xt) j.val := fun j ↦ by
    simp only [Matrix.toEuclideanCLM_apply_apply, B, Matrix.submatrix_apply, xt]; symm
    simpa only [mul_dite, mul_zero] using sum_dite_eq_subtype p (fun k ↦ A j.val k.val * x k)
  have hBx_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A xt‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hmul]
      rw [sum_subtype_eq_sum_filter p fun k ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) A xt k) ^ 2]
      exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  exact hBx_le.trans (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm xt).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM, hxt_norm]))
private lemma norm_offDiag_vec_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (i : Fin N) :
    ‖(WithLp.toLp 2 (fun j : {j : Fin N // j ≠ i} ↦ A i j.val) :
      EuclideanSpace ℝ {j : Fin N // j ≠ i})‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  have hAe : ∀ j : Fin N, (Matrix.toEuclideanCLM (𝕜 := ℝ) A e) j = A i j := fun j ↦ by
    simp only [Matrix.toEuclideanCLM_apply_apply, e, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA j) i).symm
  have hle : ‖(WithLp.toLp 2 (fun j : {j : Fin N // j ≠ i} ↦ A i j.val) :
      EuclideanSpace ℝ {j : Fin N // j ≠ i})‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hAe]
      rw [sum_subtype_ne_eq_sum_erase i fun k ↦ A i k ^ 2]
      exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  exact hle.trans (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm e).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM, show ‖e‖ = 1 by simp [e], mul_one]))
private lemma abs_diag_le_l2_opNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    |A i i| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A e) i‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e‖ := PiLp.norm_apply_le _ i
  rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) A e) i = A i i by simp [e, EuclideanSpace.single],
    Real.norm_eq_abs] at h1
  exact h1.trans (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm e).trans_eq
    (by rw [Matrix.l2_opNorm_toEuclideanCLM, show ‖e‖ = 1 by simp [e], mul_one]))
private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    |dotProduct u (M *ᵥ u)| ≤
      ‖M‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 := by
  have hinner : ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι),
      (WithLp.toLp 2 (M *ᵥ u) : EuclideanSpace ℝ ι)⟫_ℝ = dotProduct u (M *ᵥ u) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hmv : (WithLp.toLp 2 (M *ᵥ u) : EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 u) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hcs : |dotProduct u (M *ᵥ u)| ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ *
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 u)‖ := by
    rw [← hmv, ← hinner]; exact abs_real_inner_le_norm _ _
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 u)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 u)
  exact hcs.trans ((mul_le_mul_of_nonneg_left hop (norm_nonneg _)).trans_eq (by ring))
private lemma abs_quad_offDiag_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    {R : ℝ} (hAR : ‖A‖ ≤ R) (i : Fin N)
    (M : Matrix {j : Fin N // j ≠ i} {j : Fin N // j ≠ i} ℝ) :
    |dotProduct (fun j : {j // j ≠ i} ↦ A i j.val) (M *ᵥ (fun j ↦ A i j.val))| ≤
      ‖M‖ * R ^ 2 :=
  (abs_dotProduct_mulVec_le M _).trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg A) hAR)).mpr
      ((norm_offDiag_vec_le hA i).trans hAR)) (norm_nonneg M))
private lemma norm_mul₃_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y Z : Matrix ι ι ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
private lemma l2_opNorm_one_le_real {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
private lemma l2_opNorm_inv_gap_diagonal {N : ℕ} {lam : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|) (i : Fin N) :
    ‖(Matrix.diagonal (fun j : {j : Fin N // j ≠ i} ↦ (lam j.val - lam i)⁻¹) :
      Matrix {j : Fin N // j ≠ i} {j : Fin N // j ≠ i} ℝ)‖ ≤ 1 / δ := by
  rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_inv, one_div]
  exact inv_anti₀ hδ (by simpa [abs_sub_comm] using hgap i j.val j.property.symm)
private lemma l2_opNorm_submatrix_shift_le {N : ℕ} {R : ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hAR : ‖A‖ ≤ R) (i : Fin N) (α β : ℝ) :
    ‖α • A.submatrix (Subtype.val : {j : Fin N // j ≠ i} → Fin N)
        (Subtype.val : {j : Fin N // j ≠ i} → Fin N) - β • (1 : Matrix _ _ ℝ)‖ ≤
      |α| * R + |β| := by
  refine (norm_sub_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((l2_opNorm_submatrix_subtype_le A (· ≠ i)).trans hAR) (abs_nonneg α))
    ((mul_le_mul_of_nonneg_left l2_opNorm_one_le_real (abs_nonneg β)).trans_eq (mul_one _))
private lemma gap_diagonal_mul_inv {N : ℕ} {lam : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|) (i : Fin N) :
    let ι := {j : Fin N // j ≠ i}
    Matrix.diagonal (fun j : ι ↦ lam j.val - lam i) *
      Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹) = 1 ∧
    Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹) *
      Matrix.diagonal (fun j : ι ↦ lam j.val - lam i) = 1 := by
  intro ι; have hne : ∀ j : ι, lam j.val - lam i ≠ 0 := fun j h ↦ by
    have := hgap j.val i j.property; rw [h, abs_zero] at this; linarith
  constructor <;> (ext j k; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]; split_ifs with hjk)
  · subst hjk; exact mul_inv_cancel₀ (hne j)
  · rfl
  · subst hjk; exact inv_mul_cancel₀ (hne j)
  · rfl
private lemma isUnit_sub_and_inv_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : ‖B‖ < 1) :
    IsUnit (1 - B).det ∧ ‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹ := by
  have hlow : ∀ x : EuclideanSpace ℝ ι, (1 - ‖B‖) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B) x‖ := fun x ↦ by
    have htri : ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B) x‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ := by
      conv_lhs => rw [show x = Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) B x by simp [map_sub]]
      exact norm_add_le _ _
    have hBx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ ≤ ‖B‖ * ‖x‖ := by
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm x
    linarith
  have hinj : Function.Injective (1 - B).mulVec := fun u v huv ↦ by
    have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B) (WithLp.toLp 2 (u - v)) = 0 := by
      apply WithLp.ofLp_injective 2
      simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Matrix.mulVec_sub, huv, sub_self]
    have hle := hlow (WithLp.toLp 2 (u - v)); rw [hzero, norm_zero] at hle
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hB)) (norm_nonneg _))))
  have hdet : IsUnit (1 - B).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - B)).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨hdet, ?_⟩; rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hB).le) fun x ↦ ?_
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B)⁻¹ x
  have hxy : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - B) y = x := by
    apply WithLp.ofLp_injective 2
    simp only [y, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hle := hlow y; rw [hxy] at hle; rw [inv_mul_eq_div]
  exact (le_div_iff₀' (sub_pos.mpr hB)).mpr hle
private lemma schur_split_eq {N : ℕ} (lam : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (ε μ : ℝ) (i : Fin N) :
    let ι := {j : Fin N // j ≠ i}
    Matrix.diagonal (fun j : ι ↦ lam j.val) +
      ε • A.submatrix Subtype.val Subtype.val - μ • 1 =
      Matrix.diagonal (fun j : ι ↦ lam j.val - lam i) +
        (ε • A.submatrix Subtype.val Subtype.val - (μ - lam i) • 1) := by
  ext j k; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
private lemma schur_block_invertible_and_norm {N : ℕ} {lam : Fin N → ℝ} {δ R ε μ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hAR : ‖A‖ ≤ R) (hεR : |ε| * R ≤ δ / 8)
    (i : Fin N) (hμ : |μ - lam i| ≤ |ε| * R) :
    let ι := {j : Fin N // j ≠ i}
    let S : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ lam j.val) +
      ε • A.submatrix Subtype.val Subtype.val - μ • 1
    IsUnit S.det ∧ ‖S⁻¹‖ ≤ 2 / δ := by
  intro ι S
  let S₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ lam j.val - lam i)
  let R₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹)
  let Δ : Matrix ι ι ℝ := ε • A.submatrix Subtype.val Subtype.val - (μ - lam i) • 1
  have hSR : S₀ * R₀ = 1 := (gap_diagonal_mul_inv hδ hgap i).1
  have hR₀ := l2_opNorm_inv_gap_diagonal hδ hgap i
  have hΔ : ‖Δ‖ ≤ 2 * |ε| * R :=
    (l2_opNorm_submatrix_shift_le hAR i ε (μ - lam i)).trans (by linarith)
  let B : Matrix ι ι ℝ := -(R₀ * Δ)
  have hB : ‖B‖ ≤ 1 / 4 :=
    (norm_neg _).le.trans ((norm_mul_le _ _).trans ((mul_le_mul hR₀ hΔ (norm_nonneg _)
      (by positivity)).trans ((mul_le_mul_of_nonneg_left (by linarith : 2 * |ε| * R ≤ δ / 4)
      (by positivity)).trans_eq (by field_simp [hδ.ne']))))
  obtain ⟨h1B_det, h1B_norm⟩ := isUnit_sub_and_inv_norm_le (lt_of_le_of_lt hB (by norm_num))
  have hS_inv_right : S * ((1 - B)⁻¹ * R₀) = 1 := by
    rw [show S = S₀ * (1 - B) by
        dsimp only [S]; rw [schur_split_eq, mul_sub, Matrix.mul_one, show S₀ * B = -Δ by
          simp only [B, Matrix.mul_neg, ← Matrix.mul_assoc, hSR, Matrix.one_mul], sub_neg_eq_add],
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - B), Matrix.mul_nonsing_inv _ h1B_det,
      Matrix.one_mul, hSR]
  refine ⟨IsUnit.of_mul_eq_one _
    (by simpa [Matrix.det_mul] using congrArg Matrix.det hS_inv_right), ?_⟩
  rw [Matrix.inv_eq_right_inv hS_inv_right]
  have hinv_le : (1 - ‖B‖)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖B‖)
    simpa using h
  exact (norm_mul_le _ _).trans ((mul_le_mul (h1B_norm.trans hinv_le) hR₀ (norm_nonneg _)
    (by norm_num)).trans_eq (by ring))
private lemma mulVec_diag_add_smul_apply {N : ℕ} (lam : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) (v : Fin N → ℝ) (p : Fin N) :
    ((Matrix.diagonal lam + ε • A) *ᵥ v) p =
      lam p * v p + ε * ∑ l : Fin N, A p l * v l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; simp
/-- **Exact Schur-complement fixed-point equation** for any perturbed eigenvalue `μ` of
`M = diagonal lam + ε • A` satisfying `|μ - lam i| ≤ |ε| * R ≤ δ / 8`. -/
theorem schur_complement_eigenvalue_eq {N : ℕ} {lam : Fin N → ℝ} {δ R ε μ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R)
    (hεR : |ε| * R ≤ δ / 8) (i : Fin N)
    (hμ_eig : μ ∈ Set.range (isHermitian_diagonal_add_smul lam hA ε).eigenvalues₀)
    (hμ_close : |μ - lam i| ≤ |ε| * R) :
    let ι := {j : Fin N // j ≠ i}
    let a : ι → ℝ := fun j ↦ A i j.val
    let S : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ lam j.val) +
      ε • A.submatrix Subtype.val Subtype.val - μ • 1
    μ = lam i + ε * A i i - ε ^ 2 * dotProduct a (S⁻¹ *ᵥ a) := by
  intro ι a S; let hM := isHermitian_diagonal_add_smul lam hA ε; obtain ⟨k, rfl⟩ := hμ_eig
  let e_idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) k
  let v : Fin N → ℝ := (hM.eigenvectorBasis e_idx).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := hM.eigenvectorBasis.norm_eq_one e_idx
    rw [show hM.eigenvectorBasis e_idx = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    norm_num at hnorm
  have hv_eig : (Matrix.diagonal lam + ε • A) *ᵥ v = hM.eigenvalues₀ k • v := by
    simpa [hM.eigenvalues_apply_equivOfCardEq, e_idx, v] using hM.mulVec_eigenvectorBasis e_idx
  let vperp : ι → ℝ := fun j ↦ v j.val
  have hAsymm : ∀ p q, A p q = A q p := fun p q ↦ by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA p) q).symm
  have hsum_split (f : Fin N → ℝ) : (∑ l : Fin N, f l) = f i + ∑ l : ι, f l.val := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), sum_subtype_ne_eq_sum_erase i f]
  have hblock_eq : S *ᵥ vperp = -(ε * v i) • a := by
    ext j; have hrow := congrFun hv_eig j.val
    rw [mulVec_diag_add_smul_apply, hsum_split] at hrow; dsimp only [S]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, a,
      vperp]
    simp only [Pi.smul_apply, smul_eq_mul] at hrow; rw [hAsymm i j.val]; linarith
  obtain ⟨hS_det, _⟩ := schur_block_invertible_and_norm hδ hgap hAR hεR i hμ_close
  have hvperp_eq : vperp = -(ε * v i) • (S⁻¹ *ᵥ a) := by
    have := congrArg (S⁻¹ *ᵥ ·) hblock_eq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
  have hvi_ne : v i ≠ 0 := fun hvi0 ↦ hv_ne (funext fun l ↦ by
    by_cases hli : l = i
    · rwa [hli]
    · simpa [vperp, hvi0] using congrFun hvperp_eq ⟨l, hli⟩)
  have hrow_i := congrFun hv_eig i
  rw [mulVec_diag_add_smul_apply, hsum_split] at hrow_i
  simp only [Pi.smul_apply, smul_eq_mul] at hrow_i
  rw [show (∑ l : ι, A i l.val * v l.val) = dotProduct a vperp from rfl, hvperp_eq, dotProduct_smul,
    smul_eq_mul] at hrow_i
  exact mul_right_cancel₀ hvi_ne (by linarith :
    hM.eigenvalues₀ k * v i = (lam i + ε * A i i - ε ^ 2 * dotProduct a (S⁻¹ *ᵥ a)) * v i)
private lemma rsSecond_eq_neg_dotProduct {N : ℕ} (lam : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    let ι := {j : Fin N // j ≠ i}
    rsSecond lam A i = -dotProduct (fun j : ι ↦ A i j.val)
      (Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹) *ᵥ (fun j : ι ↦ A i j.val)) := by
  intro ι
  rw [rsSecond_def, ← sum_subtype_ne_eq_sum_erase i (fun j ↦ (A i j) ^ 2 / (lam i - lam j)),
    dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Matrix.mulVec_diagonal]
  rw [show lam j.val - lam i = -(lam i - lam j.val) by ring, inv_neg]; ring
private lemma rsThird_eq_dotProduct {N : ℕ} (lam : Fin N → ℝ) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) :
    let ι := {j : Fin N // j ≠ i}; let a : ι → ℝ := fun j ↦ A i j.val
    let R₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹)
    let M₁ : Matrix ι ι ℝ := A.submatrix Subtype.val Subtype.val - A i i • 1
    rsThird lam A i = dotProduct a ((R₀ * M₁ * R₀) *ᵥ a) := by
  intro ι a R₀ M₁
  have hAsymm : ∀ k : Fin N, A k i = A i k := fun k ↦ by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA k) i).symm
  rw [rsThird_def, ← sum_subtype_ne_eq_sum_erase i (fun j ↦ ∑ k ∈ Finset.univ.erase i,
    A i j * (A j k - (if j = k then A i i else 0)) * A k i /
      ((lam i - lam j) * (lam i - lam k)))]
  simp only [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_subtype_ne_eq_sum_erase i (fun k ↦ A i j.val *
    (A j.val k - (if j.val =
        k then A i i else 0)) * A k i / ((lam i - lam j.val) * (lam i - lam k)))]
  have hrow : ((R₀ * M₁ * R₀) *ᵥ a) j =
      ∑ k : ι, (lam j.val - lam i)⁻¹ * (A j.val k.val - (if j = k then A i i else 0)) *
        (lam k.val - lam i)⁻¹ * a k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, R₀, M₁, Matrix.diagonal_apply,
      Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hrow, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hite : (if j.val = k.val then A i i else 0) = if j = k then A i i else 0 := by
    by_cases h : j = k <;> simp [h, Subtype.coe_inj]
  rw [hAsymm k.val, hite, show (lam i - lam j.val) * (lam i - lam k.val) =
    (lam j.val - lam i) * (lam k.val - lam i) by ring, div_eq_mul_inv, mul_inv]; dsimp [a]; ring
/-- **Dimension-free bound on `rsSecond`**: `|rsSecond lam A i| ≤ R² / δ`. -/
theorem abs_rsSecond_le {N : ℕ} {lam : Fin N → ℝ} {δ R : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R) (i : Fin N) :
    |rsSecond lam A i| ≤ R ^ 2 / δ := by
  rw [rsSecond_eq_neg_dotProduct, abs_neg]
  exact (abs_quad_offDiag_le hA hAR i _).trans
    ((mul_le_mul_of_nonneg_right (l2_opNorm_inv_gap_diagonal hδ hgap i) (sq_nonneg R)).trans_eq
      (by ring))
/-- **Dimension-free bound on `rsThird`**: `|rsThird lam A i| ≤ 2 R³ / δ²`. -/
theorem abs_rsThird_le {N : ℕ} {lam : Fin N → ℝ} {δ R : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R) (i : Fin N) :
    |rsThird lam A i| ≤ 2 * R ^ 3 / δ ^ 2 := by
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg A) hAR
  have hR₀ := l2_opNorm_inv_gap_diagonal hδ hgap i
  have hM₁ : ‖A.submatrix (Subtype.val : {j : Fin N // j ≠ i} → Fin N) Subtype.val -
      A i i • (1 : Matrix {j : Fin N // j ≠ i} {j : Fin N // j ≠ i} ℝ)‖ ≤ 2 * R := by
    have h := l2_opNorm_submatrix_shift_le hAR i 1 (A i i)
    simp only [one_smul, abs_one, one_mul] at h
    exact h.trans (by linarith [abs_diag_le_l2_opNorm A i])
  have hprod := (norm_mul₃_le _ _ _).trans ((mul_le_mul (mul_le_mul hR₀ hM₁ (norm_nonneg _)
    (by positivity)) hR₀ (norm_nonneg _) (by positivity)).trans_eq
    (by ring : 1 / δ * (2 * R) * (1 / δ) = 2 * R / δ ^ 2))
  rw [rsThird_eq_dotProduct lam hA i]
  exact (abs_quad_offDiag_le hA hAR i _).trans
    ((mul_le_mul_of_nonneg_right hprod (sq_nonneg R)).trans_eq (by ring))
/-- **Rayleigh--Schrödinger second-order perturbation theorem** (`O(ε⁴ R⁴ / δ³)`): any
eigenvalue `μ` of `diagonal lam + ε • A` with `|μ - lam i| ≤ |ε| * R ≤ δ / 8` satisfies
the third-order expansion with remainder at most `10 * ε⁴ * R⁴ / δ³`. -/
theorem rayleigh_schrodinger_perturbation_bound {N : ℕ} {lam : Fin N → ℝ} {δ R ε μ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R)
    (hεR : |ε| * R ≤ δ / 8) (i : Fin N)
    (hμ_eig : μ ∈ Set.range (isHermitian_diagonal_add_smul lam hA ε).eigenvalues₀)
    (hμ_close : |μ - lam i| ≤ |ε| * R) :
    |μ - (lam i + ε * A i i + ε ^ 2 * rsSecond lam A i + ε ^ 3 * rsThird lam A i)| ≤
      10 * ε ^ 4 * R ^ 4 / δ ^ 3 := by
  let ι := {j : Fin N // j ≠ i}; let a : ι → ℝ := fun j ↦ A i j.val
  let S₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ lam j.val - lam i)
  let R₀ : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ (lam j.val - lam i)⁻¹)
  let M₁ : Matrix ι ι ℝ := A.submatrix Subtype.val Subtype.val - A i i • 1
  let Δ₁ : Matrix ι ι ℝ := ε • M₁
  let Δ₂ : Matrix ι ι ℝ := -(μ - lam i - ε * A i i) • 1
  let Δ : Matrix ι ι ℝ := ε • A.submatrix Subtype.val Subtype.val - (μ - lam i) • 1
  let S : Matrix ι ι ℝ := Matrix.diagonal (fun j : ι ↦ lam j.val) +
    ε • A.submatrix Subtype.val Subtype.val - μ • 1
  have hschur := schur_complement_eigenvalue_eq hδ hgap hA hAR hεR i hμ_eig hμ_close
  obtain ⟨hS_det, hS_inv_norm⟩ := schur_block_invertible_and_norm hδ hgap hAR hεR i hμ_close
  have hRS : R₀ * S₀ = 1 := (gap_diagonal_mul_inv hδ hgap i).2
  have hΔ_split : Δ = Δ₁ + Δ₂ := by
    ext j k; simp only [Δ, Δ₁, Δ₂, M₁, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg A) hAR
  have hres1 : S⁻¹ = R₀ - R₀ * Δ * S⁻¹ := by
    have h1 : R₀ * (S - Δ) * S⁻¹ = R₀ - R₀ * Δ * S⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc R₀ S S⁻¹,
        Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]
    exact (by dsimp only [S]; rw [schur_split_eq, add_sub_cancel_right, hRS, Matrix.one_mul] :
      R₀ * (S - Δ) * S⁻¹ = S⁻¹).symm.trans h1
  have hres2 : S⁻¹ = R₀ - (R₀ * Δ₁ * R₀ + R₀ * Δ₂ * R₀) +
      R₀ * Δ * R₀ * Δ * S⁻¹ := by
    calc S⁻¹ = R₀ - R₀ * Δ * S⁻¹ := hres1
      _ = R₀ - R₀ * Δ * (R₀ - R₀ * Δ * S⁻¹) := by conv_lhs => rw [hres1]
      _ = R₀ - R₀ * Δ * R₀ + R₀ * Δ * R₀ * Δ * S⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = _ := by rw [show R₀ * Δ * R₀ = R₀ * Δ₁ * R₀ + R₀ * Δ₂ * R₀ by
          rw [hΔ_split, Matrix.mul_add, Matrix.add_mul]]
  have hrem_eq : μ - (lam i + ε * A i i + ε ^ 2 * rsSecond lam A i + ε ^ 3 * rsThird lam A i) =
      ε ^ 2 * dotProduct a ((R₀ * Δ₂ * R₀) *ᵥ a) -
        ε ^ 2 * dotProduct a ((R₀ * Δ * R₀ * Δ * S⁻¹) *ᵥ a) := by
    rw [hschur, rsSecond_eq_neg_dotProduct, rsThird_eq_dotProduct lam hA i]
    have hexp : dotProduct a (S⁻¹ *ᵥ a) = dotProduct a (R₀ *ᵥ a) -
        dotProduct a ((R₀ * Δ₁ * R₀) *ᵥ a) - dotProduct a ((R₀ * Δ₂ * R₀) *ᵥ a) +
        dotProduct a ((R₀ * Δ * R₀ * Δ * S⁻¹) *ᵥ a) := by
      conv_lhs => rw [hres2]
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_add]; ring
    have hΔ1_pull : dotProduct a ((R₀ * Δ₁ * R₀) *ᵥ a) =
        ε * dotProduct a ((R₀ * M₁ * R₀) *ᵥ a) := by
      simp only [Δ₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [hexp, hΔ1_pull]; ring
  have hR₀ := l2_opNorm_inv_gap_diagonal hδ hgap i
  have hΔ : ‖Δ‖ ≤ 2 * |ε| * R :=
    (l2_opNorm_submatrix_shift_le hAR i ε (μ - lam i)).trans (by linarith)
  have hbound (M : Matrix ι ι ℝ) (c : ℝ) (hM : ‖M‖ ≤ c * ε ^ 2 * R ^ 2 / δ ^ 3) :
      |ε ^ 2 * dotProduct a (M *ᵥ a)| ≤ c * ε ^ 4 * R ^ 4 / δ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left ((abs_quad_offDiag_le hA hAR i M).trans
      (mul_le_mul_of_nonneg_right hM (sq_nonneg R))) (sq_nonneg ε)).trans_eq (by ring)
  have hΔ₂ : ‖Δ₂‖ ≤ 2 * ε ^ 2 * R ^ 2 / δ := by
    have hfirst : |μ - lam i - ε * A i i| ≤ 2 * ε ^ 2 * R ^ 2 / δ := by
      rw [show μ - lam i - ε * A i i = -(ε ^ 2 * dotProduct a (S⁻¹ *ᵥ a)) by linarith,
        abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left ((abs_quad_offDiag_le hA hAR i S⁻¹).trans
        (mul_le_mul_of_nonneg_right hS_inv_norm (sq_nonneg R))) (sq_nonneg ε)).trans_eq (by ring)
    rw [show ‖Δ₂‖ = |μ - lam i - ε * A i i| * ‖(1 : Matrix ι ι ℝ)‖ by
      simp [Δ₂, norm_smul, Real.norm_eq_abs]]
    exact (mul_le_mul hfirst l2_opNorm_one_le_real (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hterm1 := hbound (R₀ * Δ₂ * R₀) 2 ((norm_mul₃_le R₀ Δ₂ R₀).trans
    ((mul_le_mul (mul_le_mul hR₀ hΔ₂ (norm_nonneg _) (by positivity)) hR₀ (norm_nonneg _)
      (by positivity)).trans_eq (by ring)))
  have hterm2 := hbound (R₀ * Δ * R₀ * Δ * S⁻¹) 8 (by
    have hRΔ : ‖R₀ * Δ‖ ≤ 2 * |ε| * R / δ := (norm_mul_le _ _).trans
      ((mul_le_mul hR₀ hΔ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hassoc : R₀ * Δ * R₀ * Δ * S⁻¹ = (R₀ * Δ) * (R₀ * Δ) * S⁻¹ := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    exact (norm_mul₃_le _ _ _).trans ((mul_le_mul (mul_le_mul hRΔ hRΔ (norm_nonneg _)
      (by positivity)) hS_inv_norm (norm_nonneg _) (by positivity)).trans_eq
      (by rw [show (2 * |ε| * R / δ) * (2 * |ε| * R / δ) * (2 / δ) =
        8 * |ε| ^ 2 * R ^ 2 / δ ^ 3 by ring, sq_abs])))
  rw [hrem_eq]; exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
/-- Direct Rayleigh--Schrödinger expansion for the `i`-th sorted eigenvalue of the complex
Hermitian matrix `((Matrix.diagonal lam + ε • A).map Complex.ofReal)` when `Antitone lam`. -/
theorem rayleigh_schrodinger_eigenvalues₀_bound {N : ℕ} {lam : Fin N → ℝ} {δ R ε : ℝ}
    (hδ : 0 < δ) (hanti : Antitone lam)
    (hgap : ∀ i j : Fin N, i ≠ j → δ ≤ |lam i - lam j|)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAR : ‖A‖ ≤ R)
    (hεR : |ε| * R ≤ δ / 8) (i : Fin N) :
    let hM := isHermitian_diagonal_add_smul lam hA ε
    let hMℂ := hM.map_ofReal
    |hMℂ.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) -
        (lam i + ε * A i i + ε ^ 2 * rsSecond lam A i + ε ^ 3 * rsThird lam A i)| ≤
      10 * ε ^ 4 * R ^ 4 / δ ^ 3 := by
  intro hM hMℂ; rw [isHermitian_map_ofReal_eigenvalues₀_eq hM]
  exact rayleigh_schrodinger_perturbation_bound hδ hgap hA hAR hεR i
    ⟨Fin.cast (Fintype.card_fin N).symm i, rfl⟩
    ((existsUnique_eigenvalue_of_gap hδ hgap hA hAR hεR i).2.2 hanti)

end ProbabilityTheory
