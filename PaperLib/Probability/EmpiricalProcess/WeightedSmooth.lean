module
public import PaperLib.Analysis.Holder.SmoothCovering
public import PaperLib.Probability.EmpiricalProcess.OrliczChaining
public import PaperLib.Probability.Moments.EmpiricalSubgaussian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
/-!
# Weighted Smooth Function Classes and Subgaussian Empirical Processes
Polynomially weighted `C^s(ℝ^d)` classes `weightedSmoothClass d s C`, empirical `L^2` covering
number bounds via concentric shell cubes, and `O(|κ|⁻¹)` mean-squared empirical supremum bounds on
compact convex sets and unbounded subgaussian domains when `d < 2 * s`.
## Main declarations
- `weightedSmoothClass`, `weightedSmoothNorm`, `empiricalSubgaussianL`.
- `coveringNumber_weightedSmoothClass_empiricalL2_le`,
  `externalCoveringNumber_weightedSmoothClass_empiricalL2_le`.
- `integral_empiricalSupDiscrepancy_smoothBall_sq_le`,
  `integral_empiricalSupDiscrepancy_weightedSmoothClass_sq_le`.
## References
* Eustasio del Barrio et al., arXiv:2204.09105 (2023) (CC BY 4.0). -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal ProbabilityTheory
open scoped Topology
namespace ProbabilityTheory
/-! ### 1. Weighted Smooth Function Classes and Empirical Exponential Moment -/
/-- Polynomially weighted `C^s(ℝ^d)` class `𝒢^s(C)` consisting of `f ∈ C^s(ℝ^d, ℝ)` with
`|f(u)| ≤ C (1 + ‖u‖³)` and `|D^α f(u)| ≤ C (1 + ‖u‖^{s + 1})` for `1 ≤ |α| ≤ s`. -/
def weightedSmoothClass (d s : ℕ) (C : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) := {f | ContDiff ℝ s
  f ∧ (∀ u, |f u| ≤ C * (1 + ‖u‖ ^ 3)) ∧ ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ u,
  |Analysis.euclideanPartialDeriv α f u| ≤ C * (1 + ‖u‖ ^ (s + 1))}
/-- Definitional expansion of `weightedSmoothClass`. -/
theorem weightedSmoothClass_def (d s : ℕ) (C : ℝ) : weightedSmoothClass d s C = {f | ContDiff ℝ s f
    ∧ (∀ u, |f u| ≤ C * (1 + ‖u‖ ^ 3)) ∧ ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ u,
    |Analysis.euclideanPartialDeriv α f u| ≤ C * (1 + ‖u‖ ^ (s + 1))} := rfl
/-- Weighted smooth norm `‖f‖_{𝒢^s} = sup_u |f(u)| / (1 + ‖u‖³) +
∑_{1 ≤ |α| ≤ s} sup_u |D^α f(u)| / (1 + ‖u‖^{s + 1})`. -/
def weightedSmoothNorm {d : ℕ} (s : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := (⨆ u :
  EuclideanSpace ℝ (Fin d), |f u| / (1 + ‖u‖ ^ 3)) + ∑ k ∈ Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset
  fun _ : Fin d ↦ Finset.range (s + 1)).filter (fun α : Fin d → ℕ ↦ ∑ i, α i = k), (⨆ u :
  EuclideanSpace ℝ (Fin d), |Analysis.euclideanPartialDeriv α f u| / (1 + ‖u‖ ^ (s + 1)))
/-- Definitional expansion of `weightedSmoothNorm`. -/
theorem weightedSmoothNorm_def {d : ℕ} (s : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    weightedSmoothNorm s f = (⨆ u : EuclideanSpace ℝ (Fin d), |f u| / (1 + ‖u‖ ^ 3)) + ∑ k ∈
    Finset.Icc 1 s, ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).filter (fun α :
    Fin d → ℕ ↦ ∑ i, α i = k), (⨆ u : EuclideanSpace ℝ (Fin d), |Analysis.euclideanPartialDeriv α f
    u| / (1 + ‖u‖ ^ (s + 1))) := rfl
/-- Empirical quadratic-exponential moment `L(x, σ) = |κ|⁻¹ ∑_{i ∈ κ} exp (‖x_i‖² / (4 d σ²))`. -/
def empiricalSubgaussianL {d : ℕ} {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin d)) (σ :
  ℝ) : ℝ := ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, Real.exp (‖x i‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2))
/-- Definitional expansion of `empiricalSubgaussianL`. -/
theorem empiricalSubgaussianL_def {d : ℕ} {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ (Fin
    d)) (σ : ℝ) : empiricalSubgaussianL x σ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, Real.exp (‖x
    i‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) := rfl
private lemma iteratedFDeriv_eq_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : n = 0) (f : E → F) (x : E)
    (v : Fin n → E) : iteratedFDeriv ℝ n f x v = f x := by
  subst hn; exact iteratedFDeriv_zero_apply v
private lemma euclideanPartialDeriv_zero_fn {d : ℕ} (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d))
    : Analysis.euclideanPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → ℝ) u = 0 := by
  change Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) u = 0
  simp [Analysis.euclideanPartialDeriv_const]
private lemma one_le_empiricalSubgaussianL {d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → EuclideanSpace ℝ (Fin d)) (σ : ℝ) : 1 ≤ empiricalSubgaussianL x σ := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [empiricalSubgaussianL_def]
  calc (1 : ℝ) = ((Fintype.card κ : ℝ)⁻¹) * ∑ _ : κ, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']
    _ ≤ ((Fintype.card κ : ℝ)⁻¹) * ∑ i : κ, Real.exp (‖x i‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
          Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity))) (by positivity)
private lemma zero_mem_weightedSmoothClass {d s : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ weightedSmoothClass d s C := by
  refine ⟨contDiff_const, fun u ↦ ?_, fun α _ _ u ↦ ?_⟩
  · simp only [Pi.zero_apply, abs_zero]; exact mul_nonneg hC (by positivity)
  · rw [euclideanPartialDeriv_zero_fn, abs_zero]; exact mul_nonneg hC (by positivity)
/-! ### 2. Empirical `L^2` Covering Numbers via Concentric Shell Cubes -/
private lemma add_pow_le_two_pow_mul_one_add {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    (1 + σ) ^ n ≤ (2 : ℝ) ^ n * (1 + σ ^ n) := by
  have hbase : 1 + σ ≤ 2 * max 1 σ := by
    rcases max_choice 1 σ with h | h <;> linarith [le_max_left 1 σ, le_max_right 1 σ]
  have hmax_pow : (max 1 σ) ^ n ≤ 1 + σ ^ n := by
    rcases max_choice 1 σ with h | h <;> simp [h, pow_nonneg hσ n]
  exact (pow_le_pow_left₀ (by positivity) hbase n).trans <| by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmax_pow (by positivity)
private lemma sum_Icc_pow_sub_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, q ^ (m - 1)) ≤ (1 - q)⁻¹ := by
  have hbij : (∑ m ∈ Finset.Icc 1 M, q ^ (m - 1)) = ∑ j ∈ Finset.range M, q ^ j :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
      (fun _ hm₁ _ hm₂ _ ↦ by have := Finset.mem_Icc.1 hm₁; have := Finset.mem_Icc.1 hm₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos j, Finset.mem_range.1 hj⟩,
        Nat.add_sub_cancel j 1⟩) (fun _ _ ↦ rfl)
  rw [hbij, ← one_div, le_div_iff₀ (sub_pos.2 hq1)]; linarith [geom_sum_mul q M, pow_nonneg hq0 M]
private lemma nat_pow_mul_geom_sum_le {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ S : ℝ, 0 < S ∧ ∀ M : ℕ, (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ p) * r ^ (m - 1)) ≤ S := by
  by_cases hr_zero : r = 0
  · subst hr_zero; refine ⟨2, zero_lt_two, fun M ↦ ?_⟩
    by_cases hM : 1 ≤ M
    · have hsub : (∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ p) * (0 : ℝ) ^ (m - 1)) ≤ 1 := by
        rw [Finset.sum_eq_single 1 (fun m hm hm1 ↦ by
          have hm2 : m - 1 ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
          simp [zero_pow hm2]) (fun h1 ↦ (h1 (Finset.mem_Icc.2 ⟨le_rfl, hM⟩)).elim)]; simp
      linarith
    · simp [Finset.Icc_eq_empty (by omega : ¬1 ≤ M)]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero); let q : ℝ := (1 + r) / 2
    have hq_gt : r < q := by dsimp only [q]; linarith
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have hq_pos : 0 < q := hr_pos.trans hq_gt
    let t : ℝ := Real.log (q / r)
    have ht_pos : 0 < t := Real.log_pos ((one_lt_div hr_pos).2 hq_gt)
    have hrexp : r * Real.exp t = q := by
      dsimp only [t]; rw [Real.exp_log (div_pos hq_pos hr_pos), mul_div_cancel₀ _ hr_pos.ne']
    let C_pow : ℝ := (p.factorial : ℝ) * Real.exp (t * (p + 1)) / t ^ p
    have hC_pow_pos : 0 < C_pow := by dsimp only [C_pow]; positivity
    have hC_pow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ p ≤ C_pow * Real.exp (t * ((m - 1 : ℕ) : ℝ)) :=
      fun m hm1 ↦ by
      have hexp_pow : (t * (m : ℝ)) ^ p / (p.factorial : ℝ) ≤ Real.exp (t * m) :=
        (Finset.single_le_sum (f := fun k : ℕ ↦ (t * (m : ℝ)) ^ k / k.factorial)
          (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self p))).trans
          (Real.sum_le_exp_of_nonneg (by positivity) (p + 1))
      have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hm1).symm
      have hp_nn : 0 ≤ t * p := by positivity
      have hexp_split :
          Real.exp (t * m) ≤ Real.exp (t * (p + 1)) * Real.exp (t * ((m - 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add, hm_eq]; exact Real.exp_le_exp.2 (by linarith)
      have h1 : (m : ℝ) ^ p = ((p.factorial : ℝ) / t ^ p) * ((t * (m : ℝ)) ^ p / p.factorial) := by
        rw [mul_pow]; field_simp [ht_pos.ne', (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p))]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left (hexp_pow.trans hexp_split) (by positivity)).trans_eq
        (by dsimp only [C_pow]; ring)
    refine ⟨C_pow * (1 - q)⁻¹ + 1, by have : 0 < 1 - q := sub_pos.2 hq_lt1; positivity, fun M ↦ ?_⟩
    have hstep : ∀ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ p) * r ^ (m - 1) ≤ C_pow * q ^ (m - 1) :=
      fun m hm ↦ (mul_le_mul_of_nonneg_right (hC_pow m (Finset.mem_Icc.1 hm).1)
        (pow_nonneg hr0 _)).trans_eq (by
          rw [mul_assoc, mul_comm t, Real.exp_natCast_mul, ← mul_pow, mul_comm (Real.exp t), hrexp])
    exact ((Finset.sum_le_sum hstep).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_one_le hq_pos.le hq_lt1 M)
        hC_pow_pos.le).trans (by linarith))
/-- **Empirical `L²` internal covering number bound** for `weightedSmoothClass d s C`
(`d ≥ 1`, `s ≥ 1`, repaired Lemma `DonskerG`). -/
theorem coveringNumber_weightedSmoothClass_empiricalL2_le {d s : ℕ} [NeZero d] (hs : 1 ≤ s) : ∃
    C_sd : ℝ, 0 < C_sd ∧ ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → EuclideanSpace ℝ (Fin d))
    {σ C ε : ℝ}, 0 < σ → 0 < C → 0 < ε → Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x
    '' weightedSmoothClass d s C) ≠ ⊤ ∧ Real.log ((Metric.coveringNumber (Real.toNNReal ε)
    (toEmpiricalL2 x '' weightedSmoothClass d s C)).toNat : ℝ) ≤ C_sd * empiricalSubgaussianL x σ ^
    ((d : ℝ) / (2 * s)) * (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ d) * (1 + σ ^ max 3 (s + 1)) ^ ((d :
    ℝ) / s) := by
  classical
  have hd_pos : 0 < d := NeZero.pos d
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.2 hs; let ps : ℕ := max 3 (s + 1)
  have hps3 : 3 ≤ ps := le_max_left 3 (s + 1); have hps_s1 : s + 1 ≤ ps := le_max_right 3 (s + 1)
  obtain ⟨K_sd, hK_sd_pos, hKT⟩ := Analysis.coveringNumber_smoothBall_compact_convex_le (d := d) hs
  obtain ⟨r_exp, hr_exp⟩ :
      ∃ r : ℝ, r = Real.exp (-((d : ℝ) / (12 * (d : ℝ) * (s : ℝ)))) := ⟨_, rfl⟩
  have hr_pos : 0 < r_exp := by rw [hr_exp]; exact Real.exp_pos _
  have hr_lt1 : r_exp < 1 := by rw [hr_exp, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  obtain ⟨S_geom, hS_geom_pos, hS_geom⟩ :=
    nat_pow_mul_geom_sum_le (p := d + ps * d) hr_pos.le hr_lt1
  obtain ⟨c0, hc0_eq⟩ : ∃ c : ℝ, c = √(1 - Real.exp (-(1 / (12 * (d : ℝ))))) := ⟨_, rfl⟩
  have hexp_d_lt1 : Real.exp (-(1 / (12 * (d : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hc0_sq : c0 ^ 2 = 1 - Real.exp (-(1 / (12 * (d : ℝ)))) := by
    rw [hc0_eq, Real.sq_sqrt (sub_pos.2 hexp_d_lt1).le]
  have hc0_pos : 0 < c0 := by rw [hc0_eq]; exact Real.sqrt_pos.2 (sub_pos.2 hexp_d_lt1)
  obtain ⟨B_fac, hB_fac⟩ : ∃ b : ℝ, b = K_sd * ((1 + (4 : ℝ) ^ d) * (2 ^ (ps + 2) * (d : ℝ) ^ ps /
      c0) ^ ((d : ℝ) / s)) := ⟨_, rfl⟩
  have hB_fac_pos : 0 < B_fac := by rw [hB_fac]; positivity
  obtain ⟨C_sd, hC_sd⟩ : ∃ c : ℝ, c = B_fac * S_geom + 1 := ⟨_, rfl⟩
  have hC_sd_pos : 0 < C_sd := by rw [hC_sd]; positivity
  refine ⟨C_sd, hC_sd_pos, fun {κ} _ _ x {σ C ε} hσ hC hε ↦ ?_⟩
  let s1 : ℝ := 1 + σ; have hs1_pos : 0 < s1 := by positivity
  let shellIdx (u : EuclideanSpace ℝ (Fin d)) : ℕ := max 1 (Nat.ceil (‖u‖ ^ 2 / s1 ^ 2))
  have hshell_ge1 : ∀ u, 1 ≤ shellIdx u := fun _ ↦ le_max_left 1 _
  have hshell_upper : ∀ u, ‖u‖ ^ 2 ≤ (shellIdx u : ℝ) * s1 ^ 2 := fun u ↦
    (div_le_iff₀ (pow_pos hs1_pos 2)).1
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
  have hshell_lower : ∀ u, ((shellIdx u - 1 : ℕ) : ℝ) * σ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    by_cases hm2 : 2 ≤ shellIdx u
    · have hmax_eq : Nat.ceil (‖u‖ ^ 2 / s1 ^ 2) = shellIdx u := by
        rcases max_choice 1 (Nat.ceil (‖u‖ ^ 2 / s1 ^ 2)) with h1 | h2
        · dsimp only [shellIdx] at hm2; omega
        · exact h2.symm
      have hlt_div : ((shellIdx u - 1 : ℕ) : ℝ) < ‖u‖ ^ 2 / s1 ^ 2 :=
        Nat.lt_ceil.1 (by omega : shellIdx u - 1 < Nat.ceil (‖u‖ ^ 2 / s1 ^ 2))
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hσ.le (by dsimp only [s1]; linarith) 2)
        (Nat.cast_nonneg _)).trans (((lt_div_iff₀ (pow_pos hs1_pos 2)).1 hlt_div).le)
    · have hm1 : shellIdx u = 1 := by have := hshell_ge1 u; omega
      simp [hm1]
  have hL_pos : 0 < empiricalSubgaussianL x σ :=
    zero_lt_one.trans_le (one_le_empiricalSubgaussianL x σ)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let pWeight (m : ℕ) : ℝ :=
    ((Fintype.card κ : ℝ)⁻¹) * ((Finset.univ.filter fun i : κ ↦ shellIdx (x i) = m).card : ℝ)
  have hpWeight_le : ∀ m : ℕ, 1 ≤ m →
      pWeight m ≤ empiricalSubgaussianL x σ * Real.exp (-(((m - 1 : ℕ) : ℝ) / (4 * (d : ℝ)))) :=
    fun m _ ↦ by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : κ ↦ shellIdx (x i) = m),
        Real.exp (((m - 1 : ℕ) : ℝ) / (4 * (d : ℝ))) ≤
          Real.exp (‖x i‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) := fun i hi ↦ by
      refine Real.exp_le_exp.2 ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
      have hlow := hshell_lower (x i); rw [(Finset.mem_filter.1 hi).2] at hlow
      linarith [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 * d)]
    have hsum_le : ((Finset.univ.filter fun i : κ ↦ shellIdx (x i) = m).card : ℝ) * Real.exp (((m -
        1 : ℕ) : ℝ) / (4 * (d : ℝ))) ≤ ∑ i : κ, Real.exp (‖x i‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le)
    have hmul_inv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hcard_pos.le)
    rw [← mul_assoc] at hmul_inv; rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hmul_inv.trans_eq (empiricalSubgaussianL_def x σ).symm
  let activeShells : Finset ℕ := Finset.univ.image fun i : κ ↦ shellIdx (x i)
  have hact_ge1 : ∀ m ∈ activeShells, 1 ≤ m := fun m hm ↦ by
    rcases Finset.mem_image.1 hm with ⟨i, _, rfl⟩; exact hshell_ge1 (x i)
  let M_max : ℕ := activeShells.sup id
  have hact_sub : activeShells ⊆ Finset.Icc 1 M_max := fun m hm ↦
    Finset.mem_Icc.2 ⟨hact_ge1 m hm, Finset.le_sup (f := id) hm⟩
  let rCube (m : ℕ) : ℝ := √(m : ℝ) * s1
  let QCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ∀ j : Fin d, -rCube m ≤ u j ∧ u j ≤ rCube m}
  have hQ_norm_le : ∀ (m : ℕ) {u : EuclideanSpace ℝ (Fin d)}, u ∈ QCube m →
      ‖u‖ ≤ √(d : ℝ) * rCube m := fun m {u} hu ↦ by
    refine le_of_sq_le_sq ?_ (by dsimp only [rCube]; positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hd_rpos.le]
    calc ∑ j : Fin d, ‖u j‖ ^ 2
      _ ≤ ∑ _ : Fin d, (rCube m) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' (hu j).1 (hu j).2
      _ = (d : ℝ) * (rCube m) ^ 2 := by simp
  have hQ_mem_of_shell : ∀ u, u ∈ QCube (shellIdx u) := fun u j ↦ by
    have hnorm_le : ‖u‖ ≤ rCube (shellIdx u) := le_of_sq_le_sq
      (by dsimp only [rCube]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hshell_upper u)
      (by dsimp only [rCube]; positivity)
    have hj_abs : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    exact abs_le.1 (hj_abs.trans hnorm_le)
  have hQ_props : ∀ m : ℕ, 1 ≤ m →
      IsCompact (QCube m) ∧ Convex ℝ (QCube m) ∧ (QCube m).Nonempty ∧
      ∀ u ∈ QCube m, ∀ j : Fin d, (WithLp.toLp 2 (fun _ : Fin d ↦ -rCube m)) j ≤ u j ∧
          u j ≤ (WithLp.toLp 2 (fun _ : Fin d ↦ -rCube m)) j + 2 * rCube m := fun m hm1 ↦ by
    have hr_pos_m : 0 < rCube m := mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hm1)) hs1_pos
    have hclosed : IsClosed (QCube m) := by
      have heq : QCube m = ⋂ j : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) ⁻¹'
          Icc (-rCube m) (rCube m) := by ext u; simp [QCube]
      rw [heq]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
    have hbdd : Bornology.IsBounded (QCube m) := Metric.isBounded_iff_subset_closedBall 0 |>.2
        ⟨√(d : ℝ) * rCube m, fun u hu ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hQ_norm_le m hu⟩
    have hconv : Convex ℝ (QCube m) := fun u hu v hv a b ha hb hab j ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin1 : a * (-rCube m) + b * (-rCube m) = -rCube m := by rw [← add_mul, hab, one_mul]
      have hlin2 : a * rCube m + b * rCube m = rCube m := by rw [← add_mul, hab, one_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu j).1 ha,
        mul_le_mul_of_nonneg_left (hv j).1 hb],
        by linarith [mul_le_mul_of_nonneg_left (hu j).2 ha, mul_le_mul_of_nonneg_left (hv j).2 hb]⟩
    have hne : (QCube m).Nonempty := ⟨0, fun _ ↦ ⟨by simp [hr_pos_m.le], by simp [hr_pos_m.le]⟩⟩
    exact ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hconv, hne,
      fun u hu j ↦ ⟨(hu j).1, by linarith [(hu j).2]⟩⟩
  let M_scale (m : ℕ) : ℝ := C * (2 ^ (ps + 1) * (d : ℝ) ^ ps * (m : ℝ) ^ ps * (1 + σ ^ ps))
  let SBall (m : ℕ) : Set (QCube m →ᵇ ℝ) := {g : QCube m →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ s f ∧ (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ u ∈ QCube m,
    |Analysis.euclideanPartialDeriv α f u| ≤ M_scale m) ∧ ∀ u : QCube m, g u = f u.val}
  have hrestrict_mem : ∀ (m : ℕ), 1 ≤ m → ∀ f ∈ weightedSmoothClass d s C,
      ∃ g ∈ SBall m, ∀ u : QCube m, g u = f u.val := fun m hm1 f hf ↦ by
    have hcont : Continuous fun u : QCube m ↦ f u.val := hf.1.continuous.comp continuous_subtypeVal
    have hbd_deriv : ∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ u ∈ QCube m,
        |Analysis.euclideanPartialDeriv α f u| ≤ M_scale m := fun α hα u hu ↦ by
      have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
      have hd_le : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨hd_rpos.le, by
        rw [sq]; exact le_mul_of_one_le_left hd_rpos.le (Nat.one_le_cast.2 hd_pos)⟩
      have hm_le : √(m : ℝ) ≤ m := Real.sqrt_le_iff.2 ⟨hm_rpos.le, by
        rw [sq]; exact le_mul_of_one_le_left hm_rpos.le (Nat.one_le_cast.2 hm1)⟩
      have hnorm_u : ‖u‖ ≤ (d : ℝ) * (m : ℝ) * s1 :=
        ((hQ_norm_le m hu).trans (mul_le_mul hd_le (mul_le_mul_of_nonneg_right hm_le hs1_pos.le)
          (by positivity) hd_rpos.le)).trans_eq (mul_assoc _ _ _).symm
      have hdms_ge1 : 1 ≤ (d : ℝ) * (m : ℝ) * s1 := by
        simpa using mul_le_mul (mul_le_mul (Nat.one_le_cast.2 hd_pos) (Nat.one_le_cast.2 hm1)
          zero_le_one hd_rpos.le) (by dsimp only [s1]; linarith : 1 ≤ s1) zero_le_one
          (by positivity)
      have hpow_le : ∀ k : ℕ, k ≤ ps →
          1 + ‖u‖ ^ k ≤ 2 ^ (ps + 1) * (d : ℝ) ^ ps * (m : ℝ) ^ ps * (1 + σ ^ ps) :=
        fun k hk ↦ by
        have hk1 : ‖u‖ ^ k ≤ ((d : ℝ) * (m : ℝ) * s1) ^ ps :=
          (pow_le_pow_left₀ (norm_nonneg u) hnorm_u k).trans (pow_le_pow_right₀ hdms_ge1 hk)
        have h1_le : 1 ≤ ((d : ℝ) * (m : ℝ) * s1) ^ ps := one_le_pow₀ hdms_ge1
        calc 1 + ‖u‖ ^ k ≤ 2 * ((d : ℝ) * (m : ℝ) * s1) ^ ps := by linarith
          _ = 2 * (d : ℝ) ^ ps * (m : ℝ) ^ ps * s1 ^ ps := by rw [mul_pow, mul_pow]; ring
          _ ≤ 2 * (d : ℝ) ^ ps * (m : ℝ) ^ ps * (2 ^ ps * (1 + σ ^ ps)) :=
              mul_le_mul_of_nonneg_left (add_pow_le_two_pow_mul_one_add hσ.le ps) (by positivity)
          _ = 2 ^ (ps + 1) * (d : ℝ) ^ ps * (m : ℝ) ^ ps * (1 + σ ^ ps) := by rw [pow_succ]; ring
      rcases Nat.eq_zero_or_pos (∑ i, α i) with hα0 | hαpos
      · rw [Analysis.euclideanPartialDeriv_def, iteratedFDeriv_eq_of_eq_zero hα0 f u _]
        exact (hf.2.1 u).trans (mul_le_mul_of_nonneg_left (hpow_le 3 hps3) hC.le)
      · exact (hf.2.2 α hαpos hα u).trans
          (mul_le_mul_of_nonneg_left (hpow_le (s + 1) hps_s1) hC.le)
    let _ : CompactSpace (QCube m) := isCompact_iff_compactSpace.1 (hQ_props m hm1).1
    let g_bdd : QCube m →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun u ↦ f u.val, hcont⟩
    exact ⟨g_bdd, ⟨f, hf.1, hbd_deriv, fun _ ↦ BoundedContinuousFunction.mkOfCompact_apply _ _⟩,
      fun _ ↦ BoundedContinuousFunction.mkOfCompact_apply _ _⟩
  let epsShell (m : ℕ) : ℝ := c0 * ε * (empiricalSubgaussianL x σ) ^ (-((1 : ℝ) / 2)) * Real.exp
    (((m - 1 : ℕ) : ℝ) / (12 * (d : ℝ)))
  have hepsShell_pos : ∀ m : ℕ, 0 < epsShell m := fun m ↦ by dsimp only [epsShell]; positivity
  have hsum_peps : (∑ m ∈ activeShells, pWeight m * (epsShell m) ^ 2) ≤ ε ^ 2 := by
    have hterm : ∀ m ∈ activeShells, pWeight m * (epsShell m) ^ 2 ≤
        ε ^ 2 * c0 ^ 2 * Real.exp (-(1 / (12 * (d : ℝ)))) ^ (m - 1) := fun m hm ↦ by
      have hp_le := hpWeight_le m (hact_ge1 m hm)
      have hL_cancel : empiricalSubgaussianL x σ * ((empiricalSubgaussianL x σ) ^ (-((1 : ℝ) / 2)))
          ^ 2 = 1 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le,
          show -((1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        exact mul_inv_cancel₀ hL_pos.ne'
      have hexp_comb : Real.exp (-(((m - 1 : ℕ) : ℝ) / (4 * (d : ℝ)))) * (Real.exp (((m - 1 : ℕ) :
          ℝ) / (12 * (d : ℝ)))) ^ 2 = Real.exp (-(1 / (12 * (d : ℝ)))) ^ (m - 1) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast;
            ring
      exact (mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)).trans_eq <| by
        calc (empiricalSubgaussianL x σ * Real.exp (-(((m - 1 : ℕ) : ℝ) / (4 * (d : ℝ))))) *
              (epsShell m) ^ 2
          _ = ε ^ 2 * c0 ^ 2 * (empiricalSubgaussianL x σ * ((empiricalSubgaussianL x σ) ^ (-((1 :
                ℝ) / 2))) ^ 2) * (Real.exp (-(((m - 1 : ℕ) : ℝ) / (4 * (d : ℝ)))) * (Real.exp (((m
                - 1 : ℕ) : ℝ) / (12 * (d : ℝ)))) ^ 2) := by
              dsimp only [epsShell]; ring
          _ = ε ^ 2 * c0 ^ 2 * Real.exp (-(1 / (12 * (d : ℝ)))) ^ (m - 1) := by
              rw [hL_cancel, hexp_comb]; ring
    let q0 : ℝ := Real.exp (-(1 / (12 * (d : ℝ)))); have hq0_pos : 0 < q0 := Real.exp_pos _
    have hgeom_q0 : (∑ m ∈ Finset.Icc 1 M_max, q0 ^ (m - 1)) ≤ (c0 ^ 2)⁻¹ := by
      rw [hc0_sq]; exact sum_Icc_pow_sub_one_le hq0_pos.le hexp_d_lt1 M_max
    calc ∑ m ∈ activeShells, pWeight m * (epsShell m) ^ 2
      _ ≤ ∑ m ∈ Finset.Icc 1 M_max, ε ^ 2 * c0 ^ 2 * q0 ^ (m - 1) :=
          (Finset.sum_le_sum hterm).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ ↦ by positivity)
      _ = ε ^ 2 * c0 ^ 2 * ∑ m ∈ Finset.Icc 1 M_max, q0 ^ (m - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε ^ 2 * c0 ^ 2 * (c0 ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hgeom_q0 (by positivity)
      _ = ε ^ 2 := by field_simp [hc0_pos.ne']
  have hKT_m : ∀ m ∈ activeShells,
      Metric.coveringNumber (Real.toNNReal (epsShell m / 2)) (SBall m) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber (Real.toNNReal (epsShell m / 2)) (SBall m)).toNat : ℝ) ≤
        K_sd * (1 + (2 * rCube m) ^ d) * (M_scale m / (epsShell m / 2)) ^ ((d : ℝ) / s) :=
    fun m hm ↦ by
    have hm1 : 1 ≤ m := hact_ge1 m hm; obtain ⟨hcomp, hconv, hne, hbox⟩ := hQ_props m hm1
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    exact hKT (WithLp.toLp 2 (fun _ : Fin d ↦ -rCube m)) (by dsimp only [rCube]; positivity)
      hcomp hconv hne hbox (by dsimp only [M_scale]; positivity) (half_pos (hepsShell_pos m))
  let NetM (m : activeShells) : Finset (QCube m.val →ᵇ ℝ) :=
    (Metric.finite_minimalCover (ε := Real.toNNReal (epsShell m.val / 2)) (A :=
        SBall m.val)).toFinset
  have hNetM_card : ∀ m : activeShells, (NetM m).card =
      (Metric.coveringNumber (Real.toNNReal (epsShell m.val / 2)) (SBall m.val)).toNat := fun m ↦ by
    have henc := Metric.encard_minimalCover (hKT_m m.val m.property).1; dsimp only [NetM]
    rw [← (Metric.finite_minimalCover (ε := Real.toNNReal (epsShell m.val / 2))
      (A := SBall m.val)).coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast _).symm.trans (congrArg ENat.toNat henc)
  have hNetM_approx : ∀ (f : weightedSmoothClass d s C) (m : activeShells),
      ∃ c ∈ NetM m, ∀ u : QCube m.val, |f.val u.val - c u| ≤ epsShell m.val / 2 := fun f m ↦ by
    obtain ⟨g, hgS, hgf⟩ := hrestrict_mem m.val (hact_ge1 m.val m.property) f.val f.property
    rcases Set.mem_iUnion₂.1 ((Metric.isCover_minimalCover
      (hKT_m m.val m.property).1).subset_iUnion_closedBall hgS) with ⟨c, hc, hdist⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (half_pos (hepsShell_pos m.val)).le] at hdist
    refine ⟨c, (Metric.finite_minimalCover (ε := Real.toNNReal (epsShell m.val / 2))
      (A := SBall m.val)).mem_toFinset.2 hc, fun u ↦ ?_⟩
    have hu := (BoundedContinuousFunction.dist_le (half_pos (hepsShell_pos m.val)).le).1 hdist u
    rwa [Real.dist_eq, hgf u] at hu
  choose codeF hcodeF_mem hcodeF_dist using hNetM_approx
  let ProdBox : Finset ((m : activeShells) → (QCube m.val →ᵇ ℝ)) :=
    Fintype.piFinset fun m : activeShells ↦ NetM m
  let Occ : Finset ((m : activeShells) → (QCube m.val →ᵇ ℝ)) :=
    ProdBox.filter fun c ↦ ∃ f : weightedSmoothClass d s C, codeF f = c
  let repEmp (c : (m : activeShells) → (QCube m.val →ᵇ ℝ)) : EmpiricalL2 x := if hc : ∃ f :
    weightedSmoothClass d s C, codeF f = c then toEmpiricalL2 x hc.choose.val else toEmpiricalL2 x 0
  let EmpNet : Finset (EmpiricalL2 x) := Occ.image repEmp
  have hEmpNet_sub :
      (EmpNet : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' weightedSmoothClass d s C := by
    intro u hu; rcases Finset.mem_image.1 hu with ⟨c, hc, rfl⟩
    have hex : ∃ f : weightedSmoothClass d s C, codeF f = c := (Finset.mem_filter.1 hc).2
    simp only [repEmp, hex, ↓reduceDIte]; exact ⟨hex.choose.val, hex.choose.property, rfl⟩
  have hEmpNet_cover :
      Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' weightedSmoothClass d s C) EmpNet := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨f, hf, rfl⟩; let fS : weightedSmoothClass d s C := ⟨f, hf⟩
    have hc_occ : codeF fS ∈ Occ :=
      Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun m ↦ hcodeF_mem fS m, ⟨fS, rfl⟩⟩
    refine Set.mem_iUnion₂.2
      ⟨repEmp (codeF fS), Finset.mem_coe.2 (Finset.mem_image_of_mem repEmp hc_occ), ?_⟩
    have hex : ∃ f' : weightedSmoothClass d s C, codeF f' = codeF fS := ⟨fS, rfl⟩
    let f' : weightedSmoothClass d s C := hex.choose
    have hcode_eq : codeF f' = codeF fS := hex.choose_spec
    have hrep_eq : repEmp (codeF fS) = toEmpiricalL2 x f'.val := by
      simp only [repEmp, hex, ↓reduceDIte, f']
    rw [Metric.mem_closedBall, hrep_eq, Real.coe_toNNReal ε hε.le, dist_toEmpiricalL2]
    refine le_of_sq_le_sq ?_ hε.le
    rw [empiricalL2Dist_sq, empiricalExpectation_def]
    have hmaps : ∀ i ∈ (Finset.univ : Finset κ), shellIdx (x i) ∈ activeShells :=
      fun i hi ↦ Finset.mem_image_of_mem _ hi
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans hsum_peps
    let mS : activeShells := ⟨m, hm⟩
    have hpt : ∀ i ∈ Finset.univ.filter (fun i : κ ↦ shellIdx (x i) = m),
        (f (x i) - f'.val (x i)) ^ 2 ≤ (epsShell m) ^ 2 := fun i hi ↦ by
      let uQ : QCube m := ⟨x i, (Finset.mem_filter.1 hi).2 ▸ hQ_mem_of_shell (x i)⟩
      have hd1 := hcodeF_dist fS mS uQ; have hd2 := hcodeF_dist f' mS uQ
      rw [(congr_fun hcode_eq mS).symm] at hd1; rw [abs_le] at hd1 hd2
      exact sq_le_sq' (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε)
      (toEmpiricalL2 x '' weightedSmoothClass d s C) ≤ (EmpNet.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using
      hEmpNet_cover.coveringNumber_le_encard hEmpNet_sub
  have hcov_fin : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' weightedSmoothClass d
    s C) ≠ ⊤ := (hcov_le.trans_lt (ENat.natCast_lt_top EmpNet.card)).ne
  refine ⟨hcov_fin, ?_⟩
  have hcard_prod : EmpNet.card ≤ ∏ m : activeShells, (NetM m).card :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Fintype.card_piFinset _).le)
  have htonat_le : (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' weightedSmoothClass
    d s C)).toNat ≤ ∏ m : activeShells, (NetM m).card := (ENat.toNat_le_toNat hcov_le
    (ENat.natCast_ne_top EmpNet.card)).trans ((ENat.toNat_natCast _).le.trans hcard_prod)
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x ''
      weightedSmoothClass d s C)).toNat with h0 | hpos_N
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have hpos_prod : 0 < ∏ m : activeShells, (NetM m).card := lt_of_lt_of_le hpos_N htonat_le
    have hNetM_pos : ∀ m : activeShells, 0 < (NetM m).card := fun m ↦
      Nat.pos_of_ne_zero fun hzero ↦ hpos_prod.ne' (Finset.prod_eq_zero (Finset.mem_univ m) hzero)
    have hlog_sum : Real.log ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x ''
        weightedSmoothClass d s C)).toNat : ℝ) ≤ ∑ m ∈ activeShells, K_sd * (1 + (2 * rCube m) ^ d)
        * (M_scale m / (epsShell m / 2)) ^ ((d : ℝ) / s) := by
      calc Real.log ((Metric.coveringNumber (Real.toNNReal ε)
            (toEmpiricalL2 x '' weightedSmoothClass d s C)).toNat : ℝ)
        _ ≤ Real.log ((∏ m : activeShells, (NetM m).card : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.2 hpos_N) (Nat.cast_le.2 htonat_le)
        _ = ∑ m : activeShells, Real.log ((NetM m).card : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun m _ ↦ Nat.cast_ne_zero.2 (hNetM_pos m).ne']
        _ ≤ ∑ m : activeShells, K_sd * (1 + (2 * rCube m.val) ^ d) *
              (M_scale m.val / (epsShell m.val / 2)) ^ ((d : ℝ) / s) :=
            Finset.sum_le_sum fun m _ ↦ by rw [hNetM_card m]; exact (hKT_m m.val m.property).2
        _ = ∑ m ∈ activeShells, K_sd * (1 + (2 * rCube m) ^ d) * (M_scale m / (epsShell m / 2)) ^
            ((d : ℝ) / s) := Finset.sum_coe_sort activeShells (fun m ↦ K_sd * (1 + (2 * rCube m) ^
            d) * (M_scale m / (epsShell m / 2)) ^ ((d : ℝ) / s))
    have hshell_term : ∀ m ∈ activeShells,
        K_sd * (1 + (2 * rCube m) ^ d) * (M_scale m / (epsShell m / 2)) ^ ((d : ℝ) / s) ≤
          (B_fac * empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) *
            (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ d) * (1 + σ ^ ps) ^ ((d : ℝ) / s)) *
            (((m : ℝ) ^ (d + ps * d)) * r_exp ^ (m - 1)) := fun m hm ↦ by
      have hm1 : 1 ≤ m := hact_ge1 m hm; have hm_r1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm1
      have hm_rpos : (0 : ℝ) < m := zero_lt_one.trans_le hm_r1
      have h1_rcube : 1 + (2 * rCube m) ^ d ≤ (1 + (4 : ℝ) ^ d) * (m : ℝ) ^ d * (1 + σ ^ d) := by
        have hsqrt_m : √(m : ℝ) ≤ m :=
          Real.sqrt_le_iff.2 ⟨hm_rpos.le, by rw [sq]; exact le_mul_of_one_le_left hm_rpos.le hm_r1⟩
        have hr_le : 2 * rCube m ≤ 2 * (m : ℝ) * s1 := by
          dsimp only [rCube]; rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_m zero_le_two)
            hs1_pos.le
        have h2r : (2 * rCube m) ^ d ≤ (4 : ℝ) ^ d * (m : ℝ) ^ d * (1 + σ ^ d) := by
          calc (2 * rCube m) ^ d ≤ (2 * (m : ℝ) * s1) ^ d :=
                pow_le_pow_left₀ (by dsimp only [rCube]; positivity) hr_le d
            _ = (2 : ℝ) ^ d * (m : ℝ) ^ d * s1 ^ d := by rw [mul_pow, mul_pow]
            _ ≤ (2 : ℝ) ^ d * (m : ℝ) ^ d * ((2 : ℝ) ^ d * (1 + σ ^ d)) :=
                mul_le_mul_of_nonneg_left (add_pow_le_two_pow_mul_one_add hσ.le d) (by positivity)
            _ = ((2 : ℝ) ^ d * (2 : ℝ) ^ d) * (m : ℝ) ^ d * (1 + σ ^ d) := by ring
            _ = (4 : ℝ) ^ d * (m : ℝ) ^ d * (1 + σ ^ d) := by rw [← mul_pow]; norm_num
        have h1_le_md : 1 ≤ (m : ℝ) ^ d * (1 + σ ^ d) := by
          simpa using mul_le_mul (one_le_pow₀ hm_r1) (by linarith [pow_nonneg hσ.le d])
            zero_le_one (by positivity)
        linarith
      have hratio_eq : M_scale m / (epsShell m / 2) = (2 ^ (ps + 2) * (d : ℝ) ^ ps / c0) * (C / ε)
          * (1 + σ ^ ps) * (empiricalSubgaussianL x σ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ps * Real.exp
          (-(((m - 1 : ℕ) : ℝ) / (12 * (d : ℝ)))) := by
        dsimp only [M_scale, epsShell]
        rw [Real.rpow_neg hL_pos.le, Real.exp_neg, show ps + 2 = (ps + 1) + 1 from rfl, pow_succ]
        field_simp [hc0_pos.ne', hε.ne', (Real.rpow_pos_of_pos hL_pos _).ne', (Real.exp_pos _).ne']
        ring
      have hratio_rpow : (M_scale m / (epsShell m / 2)) ^ ((d : ℝ) / s) ≤ (2 ^ (ps + 2) * (d : ℝ) ^
          ps / c0) ^ ((d : ℝ) / s) * (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ ps) ^ ((d : ℝ) / s) *
          empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) * (m : ℝ) ^ (ps * d) * r_exp ^ (m - 1)
          := by
        rw [hratio_eq]; repeat rw [Real.mul_rpow (by positivity) (by positivity)]
        have hL_exp : (empiricalSubgaussianL x σ ^ ((1 : ℝ) / 2)) ^ ((d : ℝ) / s) =
            empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
        have hm_exp : ((m : ℝ) ^ ps) ^ ((d : ℝ) / s) ≤ (m : ℝ) ^ (ps * d) := by
          rw [← Real.rpow_natCast (m : ℝ) ps, ← Real.rpow_mul hm_rpos.le,
            ← Real.rpow_natCast (m : ℝ) (ps * d)]
          refine Real.rpow_le_rpow_of_exponent_le hm_r1 ?_
          push_cast
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hs_rpos).2 (le_mul_of_one_le_right
            hd_rpos.le (Nat.one_le_cast.2 hs))) (Nat.cast_nonneg ps)
        have hr_pow_eq : (Real.exp (-(((m - 1 : ℕ) : ℝ) / (12 * (d : ℝ))))) ^ ((d : ℝ) / s) = r_exp
            ^ (m - 1) := by
          rw [← Real.exp_mul, hr_exp, ← Real.exp_natCast_mul]; congr 1; ring
        rw [hL_exp, hr_pow_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_exp (by positivity)) (by positivity)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1_rcube hK_sd_pos.le) hratio_rpow
        (by positivity) (by positivity)).trans_eq (by rw [hB_fac, pow_add]; ring)
    set commonFac : ℝ := empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) *
      (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ d) * (1 + σ ^ ps) ^ ((d : ℝ) / s)
    have hcommon_nn : 0 ≤ commonFac := by dsimp only [commonFac]; positivity
    calc Real.log ((Metric.coveringNumber (Real.toNNReal ε)
          (toEmpiricalL2 x '' weightedSmoothClass d s C)).toNat : ℝ)
      _ ≤ ∑ m ∈ Finset.Icc 1 M_max, (B_fac * commonFac) *
            (((m : ℝ) ^ (d + ps * d)) * r_exp ^ (m - 1)) :=
          (hlog_sum.trans (Finset.sum_le_sum fun m hm ↦ by
            simpa only [commonFac, mul_assoc] using hshell_term m hm)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun _ _ _ ↦ by positivity)
      _ = (B_fac * commonFac) * ∑ m ∈ Finset.Icc 1 M_max, ((m : ℝ) ^ (d + ps * d)) * r_exp ^ (m -
          1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (B_fac * commonFac) * S_geom := mul_le_mul_of_nonneg_left (hS_geom M_max) (by positivity)
      _ ≤ C_sd * commonFac := by rw [hC_sd]; linarith [hcommon_nn]
      _ = C_sd * empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) * (C / ε) ^ ((d : ℝ) / s) *
            (1 + σ ^ d) * (1 + σ ^ ps) ^ ((d : ℝ) / s) := by dsimp only [commonFac]; ring
/-- **Empirical `L²` external covering number bound** for `weightedSmoothClass d s C`
(`d ≥ 1`, `s ≥ 1`). -/
theorem externalCoveringNumber_weightedSmoothClass_empiricalL2_le {d s : ℕ} [NeZero d] (hs : 1 ≤ s)
    : ∃ C_sd : ℝ, 0 < C_sd ∧ ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → EuclideanSpace ℝ (Fin
    d)) {σ C ε : ℝ}, 0 < σ → 0 < C → 0 < ε → Metric.externalCoveringNumber (Real.toNNReal ε)
    (toEmpiricalL2 x '' weightedSmoothClass d s C) ≠ ⊤ ∧ Real.log ((Metric.externalCoveringNumber
    (Real.toNNReal ε) (toEmpiricalL2 x '' weightedSmoothClass d s C)).toNat : ℝ) ≤ C_sd *
    empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) * (C / ε) ^ ((d : ℝ) / s) * (1 + σ ^ d) * (1 +
    σ ^ max 3 (s + 1)) ^ ((d : ℝ) / s) := by
  obtain ⟨C_sd, hC_pos, hcov⟩ := coveringNumber_weightedSmoothClass_empiricalL2_le (d := d) hs
  refine ⟨C_sd, hC_pos, fun {κ} _ _ x {σ C ε} hσ hC hε ↦ ?_⟩
  obtain ⟨hfin, hlog⟩ := hcov x hσ hC hε
  have hle := Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal ε)
    (toEmpiricalL2 x '' weightedSmoothClass d s C)
  refine ⟨(hle.trans_lt (lt_top_iff_ne_top.2 hfin)).ne, ?_⟩
  have htonat_le := ENat.toNat_le_toNat hle hfin
  have hL_pos : 0 < empiricalSubgaussianL x σ :=
    zero_lt_one.trans_le (one_le_empiricalSubgaussianL x σ)
  rcases Nat.eq_zero_or_pos (Metric.externalCoveringNumber (Real.toNNReal ε) (toEmpiricalL2 x ''
      weightedSmoothClass d s C)).toNat with h0 | hp
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · exact (Real.log_le_log (Nat.cast_pos.2 hp) (Nat.cast_le.2 htonat_le)).trans hlog
/-! ### 3. Mean-Squared Empirical Supremum Bounds for `d < 2 * s` -/
private lemma tendsto_eval_of_compactOpen {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter α} {F : α → C(X, Y)} {g : C(X, Y)} (h : Tendsto F l (𝓝 g)) (x : X) :
    Tendsto (fun a ↦ F a x) l (𝓝 (g x)) :=
  tendsto_nhds.2 fun U hU hgx ↦
    (ContinuousMap.tendsto_nhds_compactOpen.1 h) {x} isCompact_singleton U hU
      (by simp [MapsTo, hgx]) |>.mono fun _ ha ↦ ha (mem_singleton x)
private lemma tendsto_finset_sum_nhds {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma empiricalSupDiscrepancy_le_of_forall {α κ : Type*} [MeasurableSpace α] [Fintype κ] {P
  : Measure α} {ℱ : Set (α → ℝ)} {x : κ → α} {B : ℝ} (hB : 0 ≤ B) (h : ∀ f ∈ ℱ,
  |empiricalExpectation x f - ∫ a, f a ∂P| ≤ B) : empiricalSupDiscrepancy P ℱ x ≤ B :=
  (empiricalSupDiscrepancy_le_iff hB ⟨B, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩).2 h
private lemma bddAbove_empiricalDiscrepancy_of_dom {α κ : Type*} [MeasurableSpace α] [Fintype κ] (P
    : Measure α) {ℱ : Set (α → ℝ)} (x : κ → α) {dom : α → ℝ} (hdom_int : Integrable dom P)
    (hdom_emp : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ dom (x i)) (hdom_ae : ∀ f ∈ ℱ, ∀ᵐ u ∂P, |f u| ≤ dom
    u) : BddAbove ((fun f ↦ |empiricalExpectation x f - ∫ a, f a ∂P|) '' ℱ) := by
  refine ⟨empiricalExpectation x (fun u ↦ |dom u|) + ∫ u, ‖dom u‖ ∂P, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have h1 : |empiricalExpectation x f| ≤ empiricalExpectation x (fun u ↦ |dom u|) := by
    rw [empiricalExpectation_def, abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (hdom_emp f hf i).trans (le_abs_self _))) (by positivity)
  have h2 : |∫ a, f a ∂P| ≤ ∫ u, ‖dom u‖ ∂P := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hdom_int.norm
      ((hdom_ae f hf).mono fun u hu ↦ (Real.norm_eq_abs _).trans_le (hu.trans (le_abs_self _)))
  linarith [abs_sub (empiricalExpectation x f) (∫ a, f a ∂P)]
private lemma tendsto_abs_emp_sub_integral {α κ : Type*} [MeasurableSpace α] [Fintype κ] (P :
    Measure α) (x : κ → α) {dom : α → ℝ} (hdom_int : Integrable dom P) {seq : ℕ → α → ℝ} (hseq_meas
    : ∀ m, AEStronglyMeasurable (seq m) P) (hseq_dom : ∀ m, ∀ᵐ u ∂P, |seq m u| ≤ dom u) {f : α → ℝ}
    (hpt_emp : ∀ i : κ, Tendsto (fun m ↦ seq m (x i)) atTop (𝓝 (f (x i)))) (hpt_ae : ∀ᵐ u ∂P,
    Tendsto (fun m ↦ seq m u) atTop (𝓝 (f u))) : Tendsto (fun m ↦ |empiricalExpectation x (seq m) -
    ∫ u, seq m u ∂P|) atTop (𝓝 |empiricalExpectation x f - ∫ u, f u ∂P|) := by
  have hemp : Tendsto (fun m ↦ empiricalExpectation x (seq m)) atTop
      (𝓝 (empiricalExpectation x f)) := by
    simp only [empiricalExpectation_def]
    exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hpt_emp i).const_mul _
  have hint := tendsto_integral_of_dominated_convergence dom hseq_meas hdom_int
    (fun m ↦ (hseq_dom m).mono fun _ hy ↦ (Real.norm_eq_abs _).trans_le hy) hpt_ae
  exact (hemp.sub hint).abs
private def clampReal (M : ℝ) (t : ℝ) : ℝ := max (-M) (min M t)
private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampReal M t| ≤ M :=
  abs_le.2 ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M t)⟩
private lemma abs_clampReal_le_abs {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampReal M t| ≤ |t| := by
  dsimp only [clampReal]; by_cases h1 : t < -M
  · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_neg, abs_of_nonneg hM,
      abs_of_neg (by linarith)]; linarith
  · by_cases h2 : M < t
    · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_nonneg hM,
        abs_of_pos (by linarith)]; linarith
    · push Not at h1 h2; rw [min_eq_right h2, max_eq_right h1]
private lemma clampReal_eq_of_abs_le {M t : ℝ} (h : |t| ≤ M) : clampReal M t = t := by
  rcases abs_le.1 h with ⟨h1, h2⟩; dsimp only [clampReal]; rw [min_eq_right h2, max_eq_right h1]
private lemma abs_clampReal_sub_le (M a b : ℝ) : |clampReal M a - clampReal M b| ≤ |a - b| := by
  have h1 : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_le]
      exact ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
        by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
    · rw [min_eq_right hu, min_eq_left hv, abs_le]
      exact ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
        by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
    · simp [min_eq_right hu, min_eq_right hv]
  have h2 : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    have := h1 (-c) (-u) (-v)
    rwa [min_neg_neg, min_neg_neg, neg_sub_neg, abs_sub_comm, neg_sub_neg, abs_sub_comm v u] at this
  exact (h2 (-M) (min M a) (min M b)).trans (h1 M a b)
private lemma log_packingNumber_le_of_subset_contraction {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {φ : X → Y} (hφ : ∀ a b, dist (φ a) (φ b) ≤ dist a b) {S : Set Y} {B :
    Set X} (hsub : S ⊆ φ '' B) {ε : ℝ} (hε : 0 < ε) (hfin : Metric.externalCoveringNumber
    (Real.toNNReal (ε / 2)) B ≠ ⊤) : Real.log ((Metric.packingNumber (Real.toNNReal ε) S).toNat :
    ℝ) ≤ Real.log ((Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) B).toNat : ℝ) + Real.log
    2 := by
  have htwo : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := NNReal.eq <| by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal ε hε.le,
      Real.coe_toNNReal _ (half_pos hε).le]; ring
  have hmono_set : Metric.packingNumber (Real.toNNReal ε) S ≤
      Metric.packingNumber (Real.toNNReal ε) (φ '' B) := by
    simp only [Metric.packingNumber, iSup_le_iff]
    exact fun C hCS hsep ↦ hsep.encard_le_packingNumber (hCS.trans hsub)
  have hext_img : Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) (φ '' B) ≤
      Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) B := by
    simp only [Metric.externalCoveringNumber, le_iInf_iff]; intro N hcov
    have hcov_img : Metric.IsCover (Real.toNNReal (ε / 2)) (φ '' B) (φ '' N) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcov ⊢
      rintro _ ⟨a, ha, rfl⟩; rcases Set.mem_iUnion₂.1 (hcov ha) with ⟨c, hc, hac⟩
      rw [Metric.mem_closedBall] at hac
      exact Set.mem_iUnion₂.2 ⟨φ c, Set.mem_image_of_mem φ hc,
        Metric.mem_closedBall.2 ((hφ a c).trans hac)⟩
    exact hcov_img.externalCoveringNumber_le_encard.trans (Set.encard_image_le φ N)
  have hle_enat : Metric.packingNumber (Real.toNNReal ε) S ≤
      Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) B := by
    calc Metric.packingNumber (Real.toNNReal ε) S
      _ ≤ Metric.packingNumber (Real.toNNReal ε) (φ '' B) := hmono_set
      _ = Metric.packingNumber (2 * Real.toNNReal (ε / 2)) (φ '' B) := by rw [htwo]
      _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) (φ '' B) :=
          Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) B := hext_img
  have htonat := ENat.toNat_le_toNat hle_enat hfin
  rcases Nat.eq_zero_or_pos (Metric.packingNumber (Real.toNNReal ε) S).toNat with h0 | hp
  · rw [h0, Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos
        (Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) B).toNat with h0' | hp'
    · rw [h0', Nat.cast_zero, Real.log_zero]; linarith [Real.log_nonneg one_le_two]
    · linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ) |>.2 hp'), Real.log_nonneg one_le_two]
  · linarith [Real.log_le_log (Nat.cast_pos.2 hp) (Nat.cast_le.2 htonat),
      Real.log_nonneg one_le_two]
private lemma integrableOn_packingEntropyIntegrand_of_finite {T : Type*} [PseudoMetricSpace T] {S :
    Set T} (hS : S.Finite) (D : ℝ) : (∀ ε : ℝ, Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤) ∧
    IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat :
    ℝ)))) (Ioc 0 D) := by
  have hfin : ∀ ε : ℝ, Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤ := fun ε ↦
    ((Metric.packingNumber_le_encard_self (ε := Real.toNNReal ε) S).trans_lt
      (encard_lt_top_iff.2 hS)).ne
  have hanti : Antitone (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)))) :=
    fun a b hab ↦ Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by
      have h1 : Metric.packingNumber (Real.toNNReal b) S ≤
          Metric.packingNumber (Real.toNNReal a) S := by
        simp only [Metric.packingNumber, iSup_le_iff]; intro C hCS hsep
        have hsep' : Metric.IsSeparated (Real.toNNReal a) C := fun u hu v hv hne ↦
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hab)) (hsep hu hv hne)
        exact hsep'.encard_le_packingNumber hCS
      exact_mod_cast Nat.add_le_add_left (ENat.toNat_le_toNat h1 (hfin a)) 1))
  refine ⟨hfin, (integrableOn_const (C := √(Real.log (1 + (S.encard.toNat : ℝ))))
    (hs := measure_Ioc_lt_top.ne)).mono' hanti.measurable.aestronglyMeasurable
    (ae_of_all _ fun ε ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)))⟩
  have hle := ENat.toNat_le_toNat
    (Metric.packingNumber_le_encard_self (ε := Real.toNNReal ε) S) (encard_lt_top_iff.2 hS).ne
  exact_mod_cast Nat.add_le_add_left hle 1
private lemma packingEntropyIntegral_finite_le_of_power_bound {T : Type*} [PseudoMetricSpace T] {S
    : Set T} (hS : S.Finite) {D A p : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hp2 : p < 2) (hpack : ∀ ε : ℝ,
    0 < ε → ε ≤ D → Real.log ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ) ≤ Real.log 2 +
    A * ε ^ (-p)) : packingEntropyIntegral D S ≤ √(2 * Real.log 2) * D + (1 - p / 2)⁻¹ * √A * D ^
    (1 - p / 2) := by
  have h1mp_pos : 0 < 1 - p / 2 := by linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp [Real.zero_rpow h1mp_pos.ne']
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hemp : packingEntropyIntegral D (∅ : Set T) = 0 := by
      simp [packingEntropyIntegral_def, Metric.packingNumber]
    rw [hemp]; positivity
  obtain ⟨hfin, hint_lhs⟩ := integrableOn_packingEntropyIntegrand_of_finite hS D
  have hgt_neg1 : -1 < -(p / 2) := by linarith
  have hint_pow : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(p / 2))) (Ioc 0 D) :=
    (intervalIntegral.intervalIntegrable_rpow' hgt_neg1).1
  have hint_rhs : IntegrableOn (fun ε : ℝ ↦ √(2 * Real.log 2) + √A * ε ^ (-(p / 2))) (Ioc 0 D) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hint_pow.const_mul √A)
  have hpt : ∀ ε ∈ Ioc 0 D,
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))) ≤
        √(2 * Real.log 2) + √A * ε ^ (-(p / 2)) := fun ε hε ↦ by
    rcases mem_Ioc.1 hε with ⟨hε0, hεD⟩
    have hN_pos : 1 ≤ (Metric.packingNumber (Real.toNNReal ε) S).toNat :=
      ENat.toNat_pos (Metric.packingNumber_pos_iff.2 hS_ne).ne' (hfin ε)
    have h1_plus : 1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ) ≤
        2 * ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ) := by
      linarith [Nat.one_le_cast (α := ℝ) |>.2 hN_pos]
    have hlog_le : Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)) ≤
        2 * Real.log 2 + A * ε ^ (-p) := by
      have hmul := Real.log_mul two_ne_zero
        (Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by omega)).ne' :
          ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ) ≠ 0)
      linarith [Real.log_le_log (by positivity) h1_plus, hmul, hpack ε hε0 hεD]
    have hsqrt_sum : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv ↦
      Real.sqrt_le_iff.2 ⟨by positivity, by
        rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]⟩
    have hsqrt_pow : √(A * ε ^ (-p)) = √A * ε ^ (-(p / 2)) := by
      rw [Real.sqrt_mul hA, show -p = -(p / 2) * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul hε0.le, Real.rpow_natCast, Real.sqrt_sq (Real.rpow_nonneg hε0.le _)]
    exact (Real.sqrt_le_sqrt hlog_le).trans ((hsqrt_sum _ _ (by positivity)
      (mul_nonneg hA (Real.rpow_nonneg hε0.le _))).trans_eq (by rw [hsqrt_pow]))
  have hint_eval : (∫ ε in Ioc 0 D, (√(2 * Real.log 2) + √A * ε ^ (-(p / 2)))) =
      √(2 * Real.log 2) * D + (1 - p / 2)⁻¹ * √A * D ^ (1 - p / 2) := by
    rw [integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint_pow.const_mul √A),
      setIntegral_const, Real.volume_real_Ioc_of_le hD_pos.le, sub_zero, smul_eq_mul, mul_comm D,
      integral_const_mul, ← intervalIntegral.integral_of_le hD_pos.le,
      integral_rpow (Or.inl hgt_neg1), show -(p / 2) + 1 = 1 - p / 2 by ring,
      Real.zero_rpow h1mp_pos.ne', sub_zero]
    ring
  rw [packingEntropyIntegral_def]
  exact (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt).trans_eq hint_eval
private def rademacherEntropyConstSq : ℝ :=
  (2 ^ ((1 : ℝ) / 2) * √2 * orliczDudleyConst * Real.Gamma (2 / 2 + 1) ^ ((1 : ℝ) / 2)) ^ 2
private lemma rademacherEntropyConstSq_pos : 0 < rademacherEntropyConstSq := by
  dsimp only [rademacherEntropyConstSq]
  have hgam : 0 < Real.Gamma (2 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hod : 0 < orliczDudleyConst := orliczDudleyConst_pos; positivity
private lemma absEmpiricalRademacherMoment_two_finite_le {α κ : Type*} [Fintype κ] [Nonempty κ] (x
    : κ → α) {S : Set (α → ℝ)} (hS : S.Finite) (hS_ne : S.Nonempty) {w : α → ℝ} (hw : ∀ i, 0 ≤ w (x
    i)) {D A p : ℝ} (hD : 0 ≤ D) (hw_sq : 4 * empiricalExpectation x (fun u ↦ (w u) ^ 2) ≤ D ^ 2)
    (hA : 0 ≤ A) (hp2 : p < 2) (hbd : ∀ h ∈ S, ∀ i, |h (x i)| ≤ w (x i)) (hpack : ∀ ε : ℝ, 0 < ε →
    ε ≤ D → Real.log ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S)).toNat : ℝ) ≤
    Real.log 2 + A * ε ^ (-p)) : absEmpiricalRademacherMoment 2 S x ≤ (rademacherEntropyConstSq /
    (Fintype.card κ : ℝ)) * (4 * Real.log 2 * D ^ 2 + 2 * (1 - p / 2)⁻¹ ^ 2 * A * D ^ (2 - p))
    := by
  have hbd0 : ∀ h ∈ S, empiricalL2Dist x h 0 ≤ D := fun h hh ↦ by
    refine le_of_sq_le_sq ?_ hD; rw [empiricalL2Dist_sq]
    exact ((empiricalExpectation_mono (g := fun u ↦ 4 * (w u) ^ 2) fun i ↦ by
      rw [Pi.zero_apply, sub_zero]
      have h2 : |h (x i)| ≤ 2 * w (x i) := by linarith [hbd h hh i, hw i]
      exact (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2).trans_eq (by ring)).trans_eq
      (empiricalExpectation_const_mul x _ _)).trans hw_sq
  have hdiam : ∀ h₁ ∈ S, ∀ h₂ ∈ S, empiricalL2Dist x h₁ h₂ ≤ D := fun h₁ hh₁ h₂ hh₂ ↦ by
    refine le_of_sq_le_sq ?_ hD; rw [empiricalL2Dist_sq]
    exact ((empiricalExpectation_mono (g := fun u ↦ 4 * (w u) ^ 2) fun i ↦ by
      have habs : |h₁ (x i) - h₂ (x i)| ≤ 2 * w (x i) := by
        linarith [abs_sub (h₁ (x i)) (h₂ (x i)), hbd h₁ hh₁ i, hbd h₂ hh₂ i]
      exact (sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2).trans_eq (by ring)).trans_eq
      (empiricalExpectation_const_mul x _ _)).trans hw_sq
  have hS_fin : (toEmpiricalL2 x '' S).Finite := hS.image _
  obtain ⟨hfin_pack, hint_pack⟩ := integrableOn_packingEntropyIntegrand_of_finite hS_fin D
  have hch := rpow_absEmpiricalRademacherMoment_le_packingEntropyIntegral x
    (q := 2) (D := D) zero_lt_two hD hS_ne hbd0 hdiam (fun ε _ ↦ hfin_pack ε) hint_pack
  have hent := packingEntropyIntegral_finite_le_of_power_bound hS_fin hD hA hp2 hpack
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hc_nn : 0 ≤ (2 ^ ((1 : ℝ) / 2) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
      Real.Gamma (2 / 2 + 1) ^ ((1 : ℝ) / 2) := by
    have hgam : 0 < Real.Gamma (2 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.sqrt_nonneg 2)) orliczDudleyConst_pos.le) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hgam.le _)
  have hsq_le := pow_le_pow_left₀ (Real.rpow_nonneg (absEmpiricalRademacherMoment_nonneg 2 _ x) _)
    (hch.trans (mul_le_mul_of_nonneg_left hent hc_nn)) 2
  have hsq_lhs : ((absEmpiricalRademacherMoment 2 S x) ^ ((1 : ℝ) / 2)) ^ 2 =
      absEmpiricalRademacherMoment 2 S x := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (absEmpiricalRademacherMoment_nonneg 2 _ x)]
    norm_num
  have hc_sq_eq : ((2 ^ ((1 : ℝ) / 2) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
      Real.Gamma (2 / 2 + 1) ^ ((1 : ℝ) / 2)) ^ 2 =
      rademacherEntropyConstSq / (Fintype.card κ : ℝ) := by
    dsimp only [rademacherEntropyConstSq]
    rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hcard_pos.le]
  rw [hsq_lhs, mul_pow, hc_sq_eq] at hsq_le
  refine hsq_le.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg rademacherEntropyConstSq_pos.le hcard_pos.le))
  have h2ab : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
    linarith [sq_nonneg (u - v), add_sq u v, sub_sq u v]
  have h1 : (√(2 * Real.log 2) * D) ^ 2 = 2 * Real.log 2 * D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
  have h2 : ((1 - p / 2)⁻¹ * √A * D ^ (1 - p / 2)) ^ 2 = (1 - p / 2)⁻¹ ^ 2 * A * D ^ (2 - p) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, ← Real.rpow_natCast (D ^ (1 - p / 2)) 2,
      ← Real.rpow_mul hD, show (1 - p / 2) * (2 : ℕ) = 2 - p by push_cast; ring]
  exact (h2ab _ _).trans_eq (by rw [h1, h2]; ring)
private lemma weighted_am_gm_two {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    : a ^ θ * b ^ (1 - θ) ≤ θ * a + (1 - θ) * b := by
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ1; rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hθ0.ne', zero_mul]; positivity
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [Real.zero_rpow h1mθ.ne', mul_zero]; positivity
  let S : ℝ := θ * a + (1 - θ) * b; have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hcomb : θ * Real.log (a / S) + (1 - θ) * Real.log (b / S) ≤ 0 := by
    have hsum_one : θ * (a / S - 1) + (1 - θ) * (b / S - 1) = 0 := by
      dsimp only [S]; field_simp [hS_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha_pos hS_pos)) hθ0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb_pos hS_pos)) h1mθ.le]
  have hexp_le : (a / S) ^ θ * (b / S) ^ (1 - θ) ≤ 1 := by
    rw [Real.rpow_def_of_pos (div_pos ha_pos hS_pos), Real.rpow_def_of_pos (div_pos hb_pos hS_pos),
      ← Real.exp_add, mul_comm (Real.log (a / S)), mul_comm (Real.log (b / S))]
    exact Real.exp_le_one_iff.2 hcomb
  rwa [Real.div_rpow ha_pos.le hS_pos.le, Real.div_rpow hb_pos.le hS_pos.le, div_mul_div_comm, ←
    Real.rpow_add hS_pos, add_sub_cancel, Real.rpow_one, div_le_one hS_pos] at hexp_le
private lemma integral_empiricalSupDiscrepancy_sq_le_of_clamped {d : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {g_seq : ℕ →
    EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : ∀ k, Measurable (g_seq k)) {dom : EuclideanSpace ℝ
    (Fin d) → ℝ} (hdom_int : Integrable dom P) (hdom : ∀ k u, |g_seq k u| ≤ dom u) {R_bound : (κ →
    EuclideanSpace ℝ (Fin d)) → ℝ} (hR_int : Integrable R_bound (Measure.pi fun _ : κ ↦ P)) {Bound
    : ℝ} (hBound : 0 ≤ Bound) (hR_mean : 4 * (∫ x, R_bound x ∂Measure.pi fun _ : κ ↦ P) ≤ Bound)
    (hrad : ∀ N : ℕ, ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P), absEmpiricalRademacherMoment 2 ((fun k u ↦
    clampReal ((N + 1 : ℕ) : ℝ) (g_seq k u)) '' ↑(Finset.range (N + 1))) x ≤ R_bound x) : ∫ x,
    (empiricalSupDiscrepancy P (range g_seq) x) ^ 2 ∂Measure.pi (fun _ : κ ↦ P) ≤ Bound := by
  classical
  let μ : Measure (κ → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : κ ↦ P)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let h_clamp (N k : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
    clampReal ((N + 1 : ℕ) : ℝ) (g_seq k u)
  let H_set (N : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (h_clamp N) '' ↑(Finset.range (N + 1))
  have hH_cnt : ∀ N, (H_set N).Countable := fun N ↦
    ((Finset.range (N + 1)).finite_toSet.image (h_clamp N)).countable
  have hH_meas : ∀ N k, Measurable (h_clamp N k) := fun N k ↦
    measurable_const.max (measurable_const.min (hg_meas k))
  have hH_bdd : ∀ N k u, |h_clamp N k u| ≤ ((N + 1 : ℕ) : ℝ) := fun _ _ _ ↦
    abs_clampReal_le (Nat.cast_nonneg _) _
  have hH_dom : ∀ N k u, |h_clamp N k u| ≤ dom u := fun _ k u ↦
    (abs_clampReal_le_abs (Nat.cast_nonneg _) _).trans (hdom k u)
  have hH_mem_meas : ∀ N, ∀ f ∈ H_set N, Measurable f := fun N _ ⟨k, _, hEq⟩ ↦ hEq ▸ hH_meas N k
  have hH_mem_bdd : ∀ N, ∀ f ∈ H_set N, ∀ u, |f u| ≤ ((N + 1 : ℕ) : ℝ) :=
    fun N _ ⟨k, _, hEq⟩ u ↦ hEq ▸ hH_bdd N k u
  have hN_bound : ∀ N : ℕ,
      ∫ x, (empiricalSupDiscrepancy P (H_set N) x) ^ 2 ∂μ ≤ Bound := fun N ↦ by
    have hsym := integral_empiricalSupDiscrepancy_rpow_le (κ := κ) P (q := 2) (M := ((N + 1 : ℕ) :
      ℝ)) one_le_two (Nat.cast_nonneg _) (hH_cnt N) (hH_mem_meas N) (hH_mem_bdd N)
    simp only [Real.rpow_two] at hsym
    have hint_rad := integrable_absEmpiricalRademacherMoment_of_bdd (κ := κ) P zero_le_two
      (Nat.cast_nonneg _) (hH_cnt N) (hH_mem_meas N) (hH_mem_bdd N)
    have hint_le := integral_mono_ae hint_rad hR_int (hrad N); linarith [hsym, hR_mean]
  have hmeas_N : ∀ N : ℕ, Measurable (fun x ↦ ENNReal.ofReal ((empiricalSupDiscrepancy P (H_set N)
    x) ^ 2)) := fun N ↦ ((measurable_empiricalSupDiscrepancy (κ := κ) P (hH_cnt N) (hH_mem_meas
    N)).pow_const 2).ennreal_ofReal
  have hliminf_pt : ∀ x : κ → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((empiricalSupDiscrepancy P (range g_seq) x) ^ 2) ≤
        liminf (fun N : ℕ ↦
          ENNReal.ofReal ((empiricalSupDiscrepancy P (H_set N) x) ^ 2)) atTop := fun x ↦ by
    have hterm_le : ∀ k : ℕ,
        ENNReal.ofReal ((|empiricalExpectation x (g_seq k) - ∫ u, g_seq k u ∂P|) ^ 2) ≤ liminf (fun
          N : ℕ ↦ ENNReal.ofReal ((empiricalSupDiscrepancy P (H_set N) x) ^ 2)) atTop :=
      fun k ↦ by
      have hpt_conv : ∀ u, Tendsto (fun N : ℕ ↦ h_clamp N k u) atTop (𝓝 (g_seq k u)) := fun u ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |g_seq k u|)] with N hN
        exact (clampReal_eq_of_abs_le ((Nat.le_ceil _).trans
          (by exact_mod_cast Nat.le_succ_of_le hN))).symm
      have hsq_conv : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((|empiricalExpectation x (h_clamp N k) -
        ∫ u, h_clamp N k u ∂P|) ^ 2)) atTop (𝓝 (ENNReal.ofReal ((|empiricalExpectation x (g_seq k)
        - ∫ u, g_seq k u ∂P|) ^ 2))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_abs_emp_sub_integral P x hdom_int (fun N ↦ (hH_meas N k).aestronglyMeasurable)
        (fun N ↦ ae_of_all P (hH_dom N k)) (fun i ↦ hpt_conv (x i)) (ae_of_all P hpt_conv)).pow 2)
      rw [← hsq_conv.liminf_eq]; refine liminf_le_liminf ?_
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      have hmem : h_clamp N k ∈ H_set N :=
        ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hN)), rfl⟩
      have hbdd_N := bddAbove_empiricalDiscrepancy_of_dom P (ℱ := H_set N) x
        (integrable_const ((N + 1 : ℕ) : ℝ)) (fun f hf i ↦ hH_mem_bdd N f hf (x i))
        (fun f hf ↦ ae_of_all P (hH_mem_bdd N f hf))
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_le_empiricalSupDiscrepancy hbdd_N hmem) 2)
    set L_inf := liminf (fun N : ℕ ↦
      ENNReal.ofReal ((empiricalSupDiscrepancy P (H_set N) x) ^ 2)) atTop
    by_cases htop : L_inf = ⊤
    · rw [htop]; exact le_top
    · have hdisc_le : empiricalSupDiscrepancy P (range g_seq) x ≤ √L_inf.toReal := by
        refine empiricalSupDiscrepancy_le_of_forall (Real.sqrt_nonneg _) ?_
        rintro _ ⟨k, rfl⟩; have hk := ENNReal.toReal_mono htop (hterm_le k)
        rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hk
        exact le_of_sq_le_sq (hk.trans_eq (Real.sq_sqrt ENNReal.toReal_nonneg).symm)
          (Real.sqrt_nonneg _)
      exact (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (empiricalSupDiscrepancy_nonneg P _ x)
        hdisc_le 2).trans_eq (Real.sq_sqrt ENNReal.toReal_nonneg))).trans_eq
        (ENNReal.ofReal_toReal htop)
  have hlint_N : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal ((empiricalSupDiscrepancy P (H_set N) x) ^ 2) ∂μ ≤
        ENNReal.ofReal Bound := fun N ↦ by
    let MN : ℝ := ((N + 1 : ℕ) : ℝ)
    have hint_sq : Integrable (fun x ↦ (empiricalSupDiscrepancy P (H_set N) x) ^ 2) μ := by
      refine Integrable.of_bound ((measurable_empiricalSupDiscrepancy P (hH_cnt N)
        (hH_mem_meas N)).pow_const 2).aestronglyMeasurable ((2 * MN) ^ 2) (ae_of_all μ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (empiricalSupDiscrepancy_nonneg P _ x) ?_ 2
      refine empiricalSupDiscrepancy_le_of_forall (by dsimp only [MN]; positivity) fun f hf ↦ ?_
      have h1 : |empiricalExpectation x f| ≤ MN := by
        rw [empiricalExpectation_def, abs_mul, abs_of_pos (inv_pos.2 hcard_pos)]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hH_mem_bdd N f hf (x i))) (by positivity)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_pos.ne'])
      have h2 : |∫ u, f u ∂P| ≤ MN := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (ae_of_all P fun u ↦ by
          rw [Real.norm_eq_abs]; exact hH_mem_bdd N f hf u)).trans_eq
          (by dsimp only [MN]; rw [probReal_univ, mul_one])
      linarith [abs_sub (empiricalExpectation x f) (∫ u, f u ∂P)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all μ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hN_bound N)
  have hlint_lim : ∫⁻ x, ENNReal.ofReal ((empiricalSupDiscrepancy P (range g_seq) x) ^ 2) ∂μ ≤
    ENNReal.ofReal Bound := (lintegral_mono hliminf_pt).trans ((lintegral_liminf_le hmeas_N).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hlint_N)))
  have hmeas_G : Measurable (fun x : κ → EuclideanSpace ℝ (Fin d) ↦
      (empiricalSupDiscrepancy P (range g_seq) x) ^ 2) :=
    (measurable_empiricalSupDiscrepancy (κ := κ) P (countable_range g_seq) fun f hf ↦ by
      rcases hf with ⟨k, rfl⟩; exact hg_meas k).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hmeas_G.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_lim).trans_eq
    (ENNReal.toReal_ofReal hBound)
private lemma exists_countable_subset_empiricalSupDiscrepancy_eq {d : ℕ} {κ : Type*} [Fintype κ] (P
    : Measure (EuclideanSpace ℝ (Fin d))) {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hℱ_ne :
    ℱ.Nonempty) (hℱ_cont : ∀ f ∈ ℱ, Continuous f) {dom : EuclideanSpace ℝ (Fin d) → ℝ} (hdom_int :
    Integrable dom P) (hdom : ∀ f ∈ ℱ, ∀ u, |f u| ≤ dom u) : ∃ g_seq : ℕ → EuclideanSpace ℝ (Fin d)
    → ℝ, (∀ n, g_seq n ∈ ℱ) ∧ ∀ x : κ → EuclideanSpace ℝ (Fin d), empiricalSupDiscrepancy P ℱ x =
    empiricalSupDiscrepancy P (range g_seq) x := by
  let S_map : Set C(EuclideanSpace ℝ (Fin d), ℝ) := {φ | (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℱ}
  rcases hℱ_ne with ⟨f₀, hf₀⟩
  obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_map
  obtain ⟨seqS, hseqS⟩ := hD_count.exists_eq_range
    (hD_dense.nonempty_iff.2 ⟨⟨⟨f₀, hℱ_cont f₀ hf₀⟩, hf₀⟩⟩)
  let g_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (seqS n).val
  have hg_mem : ∀ n, g_seq n ∈ ℱ := fun n ↦ (seqS n).property; refine ⟨g_seq, hg_mem, fun x ↦ ?_⟩
  have hbdd_F := bddAbove_empiricalDiscrepancy_of_dom P (ℱ := ℱ) x hdom_int
    (fun f hf i ↦ hdom f hf (x i)) (fun f hf ↦ ae_of_all P (hdom f hf))
  have hbdd_g := bddAbove_empiricalDiscrepancy_of_dom P (ℱ := range g_seq) x hdom_int
    (fun _ ⟨n, hEq⟩ i ↦ hEq ▸ hdom _ (hg_mem n) (x i))
    (fun _ ⟨n, hEq⟩ ↦ ae_of_all P (hEq ▸ hdom _ (hg_mem n)))
  refine le_antisymm ?_ (empiricalSupDiscrepancy_mono (range_subset_iff.2 hg_mem) hbdd_F)
  refine empiricalSupDiscrepancy_le_of_forall (empiricalSupDiscrepancy_nonneg P (range g_seq) x)
    fun f hf ↦ ?_
  obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hD_dense ⟨⟨f, hℱ_cont f hf⟩, hf⟩)
  have hpt_tend : ∀ y, Tendsto (fun m ↦ ((u_seq m).val : C(EuclideanSpace ℝ (Fin d), ℝ)) y)
      atTop (𝓝 (f y)) := fun y ↦
    tendsto_eval_of_compactOpen (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend) y
  refine le_of_tendsto (tendsto_abs_emp_sub_integral P x hdom_int (fun m ↦ ((u_seq
    m).val.continuous).aestronglyMeasurable) (fun m ↦ ae_of_all P (hdom _ (u_seq m).property))
        (fun i ↦
    hpt_tend (x i)) (ae_of_all P hpt_tend)) (Eventually.of_forall fun m ↦ ?_)
  rcases (hseqS ▸ hu_mem m : u_seq m ∈ range seqS) with ⟨n, hn⟩
  exact abs_sub_le_empiricalSupDiscrepancy hbdd_g
    ⟨n, congrArg (fun z : S_map ↦ (z.val : EuclideanSpace ℝ (Fin d) → ℝ)) hn⟩
private lemma exists_countable_compact_empiricalSupDiscrepancy_eq {d : ℕ} {κ : Type*} [Fintype κ]
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] {K : Set (EuclideanSpace ℝ
    (Fin d))} (hK_comp : IsCompact K) (hPKc : P Kᶜ = 0) {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hℱ_ne : ℱ.Nonempty) (hℱ_cont : ∀ f ∈ ℱ, Continuous f) {C : ℝ} (hC : 0 ≤ C) (hℱ_bdd : ∀ f ∈ ℱ,
    ∀ u ∈ K, |f u| ≤ C) : ∃ f_rep : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ n, f_rep n ∈ ℱ) ∧ (∀ᵐ x
    ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ K) ∧ ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P),
    empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P (range fun n ↦ K.indicator (f_rep n))
    x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let S_K : Set C(K, ℝ) := {φ | ∃ f ∈ ℱ, ∀ u : K, φ u = f u.val}; rcases hℱ_ne with ⟨f₀, hf₀⟩
  obtain ⟨D_sub, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_K
  obtain ⟨seqS, hseqS⟩ := hD_count.exists_eq_range (hD_dense.nonempty_iff.2
    ⟨⟨⟨fun u ↦ f₀ u.val, (hℱ_cont f₀ hf₀).comp continuous_subtypeVal⟩, ⟨f₀, hf₀, fun _ ↦ rfl⟩⟩⟩)
  choose f_rep hf_rep_mem hf_rep_eq using fun n : ℕ ↦ (seqS n).property
  let h_seq (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (f_rep n)
  have hH_meas : ∀ n, Measurable (h_seq n) := fun n ↦
    (hℱ_cont _ (hf_rep_mem n)).measurable.indicator hK_comp.isClosed.measurableSet
  have hH_bdd : ∀ n u, |h_seq n u| ≤ C := fun n u ↦ by
    by_cases hu : u ∈ K
    · dsimp only [h_seq]; rw [Set.indicator_of_mem hu]; exact hℱ_bdd _ (hf_rep_mem n) u hu
    · simp [h_seq, Set.indicator_of_notMem hu, hC]
  have haeK : ∀ᵐ u ∂P, u ∈ K := by rw [ae_iff]; exact hPKc
  have hae_pi_K : ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ K := by
    rw [eventually_all]; intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ P) i).quasiMeasurePreserving.ae haeK
  refine ⟨f_rep, hf_rep_mem, hae_pi_K, hae_pi_K.mono fun x hxK ↦ ?_⟩
  have hbdd_h := bddAbove_empiricalDiscrepancy_of_dom P (ℱ := range h_seq) x (integrable_const C)
    (fun _ ⟨n, hEq⟩ i ↦ hEq ▸ hH_bdd n (x i)) (fun _ ⟨n, hEq⟩ ↦ ae_of_all P (hEq ▸ hH_bdd n))
  have hbdd_F := bddAbove_empiricalDiscrepancy_of_dom P (ℱ := ℱ) x (integrable_const C)
    (fun f hf i ↦ hℱ_bdd f hf (x i) (hxK i)) (fun f hf ↦ haeK.mono (hℱ_bdd f hf))
  refine le_antisymm ?_ ?_
  · refine empiricalSupDiscrepancy_le_of_forall
      (empiricalSupDiscrepancy_nonneg P (range h_seq) x) fun f hf ↦ ?_
    obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hD_dense
      ⟨⟨fun u ↦ f u.val, (hℱ_cont f hf).comp continuous_subtypeVal⟩, ⟨f, hf, fun _ ↦ rfl⟩⟩)
    choose idx_m hidx_m using fun m : ℕ ↦ (hseqS ▸ hu_mem m : u_seq m ∈ range seqS)
    have hpt_K : ∀ u : K, Tendsto (fun m ↦ h_seq (idx_m m) u.val) atTop (𝓝 (f u.val)) := fun u ↦ by
      have h1 : ∀ m, h_seq (idx_m m) u.val = ((u_seq m).val : C(K, ℝ)) u := fun m ↦ by
        dsimp only [h_seq]; rw [Set.indicator_of_mem u.property, ← hf_rep_eq (idx_m m) u]
        exact congrArg (fun z : S_K ↦ (z.val : C(K, ℝ)) u) (hidx_m m)
      simp_rw [h1]
      exact tendsto_eval_of_compactOpen
        (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend) u
    exact le_of_tendsto (tendsto_abs_emp_sub_integral P x (integrable_const C) (fun m ↦ (hH_meas
      (idx_m m)).aestronglyMeasurable) (fun m ↦ ae_of_all P (hH_bdd (idx_m m))) (fun i ↦ hpt_K ⟨x
      i, hxK i⟩) (haeK.mono fun y hy ↦ hpt_K ⟨y, hy⟩)) (Eventually.of_forall fun m ↦
      abs_sub_le_empiricalSupDiscrepancy hbdd_h ⟨idx_m m, rfl⟩)
  · refine empiricalSupDiscrepancy_le_of_forall (empiricalSupDiscrepancy_nonneg P ℱ x) ?_
    rintro _ ⟨n, rfl⟩
    have hemp : empiricalExpectation x (h_seq n) = empiricalExpectation x (f_rep n) := by
      simp only [empiricalExpectation_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hxK i) (f_rep n)
    have hint : (∫ u, h_seq n u ∂P) = ∫ u, f_rep n u ∂P :=
      integral_congr_ae (haeK.mono fun u hu ↦ Set.indicator_of_mem hu (f_rep n))
    rw [hemp, hint]; exact abs_sub_le_empiricalSupDiscrepancy hbdd_F (hf_rep_mem n)
/-- **Mean-squared empirical supremum bound on compact convex sets** (`d ≥ 1`, `d < 2 * s`). -/
theorem integral_empiricalSupDiscrepancy_smoothBall_sq_le {d s : ℕ} [NeZero d] (hds : d < 2 * s) :
    ∃ C_sd : ℝ, 0 < C_sd ∧ ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ}, 0 ≤ R → ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K → Convex ℝ K → K.Nonempty
    → (∀ u ∈ K, ∀ j : Fin d, x₀ j ≤ u j ∧ u j ≤ x₀ j + R) → ∀ {C : ℝ}, 0 < C → ∀ (P : Measure
    (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P], P Kᶜ = 0 → ∫ x : κ → EuclideanSpace ℝ
    (Fin d), (empiricalSupDiscrepancy P {f : EuclideanSpace ℝ (Fin d) → ℝ | ContDiff ℝ s f ∧ ∀ α :
    Fin d → ℕ, ∑ i, α i ≤ s → ∀ u ∈ K, |Analysis.euclideanPartialDeriv α f u| ≤ C} x) ^ 2
    ∂Measure.pi (fun _ : κ ↦ P) ≤ C_sd * (1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ) := by
  classical
  have hd_pos : 0 < d := NeZero.pos d
  have hs : 1 ≤ s := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.2 hs; let p : ℝ := (d : ℝ) / s
  have hp0 : 0 < p := div_pos hd_rpos hs_rpos
  have hp2 : p < 2 := (div_lt_iff₀ hs_rpos).2 (by exact_mod_cast hds)
  obtain ⟨K_sd, hK_pos, hKT⟩ := Analysis.externalCoveringNumber_smoothBall_compact_convex_le
    (d := d) hs
  obtain ⟨C_sd, hC_sd⟩ : ∃ c : ℝ, c = 4 * rademacherEntropyConstSq *
      (16 * Real.log 2 + 8 * (1 - p / 2)⁻¹ ^ 2 * K_sd) + 1 := ⟨_, rfl⟩
  have hC_sd_pos : 0 < C_sd := by
    rw [hC_sd]; have : 0 < 1 - p / 2 := by linarith
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have := rademacherEntropyConstSq_pos; positivity
  refine ⟨C_sd, hC_sd_pos,
    fun {κ} _ _ x₀ {R} hR {K} hK_comp hK_conv hK_ne hK_box {C} hC P _ hPKc ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := {f | ContDiff ℝ s f ∧ ∀ α : Fin d → ℕ, ∑ i, α i ≤ s
    → ∀ u ∈ K, |Analysis.euclideanPartialDeriv α f u| ≤ C}
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℱ :=
    ⟨contDiff_const, fun _ _ _ _ ↦ by simp [euclideanPartialDeriv_zero_fn, hC.le]⟩
  obtain ⟨f_rep, hf_rep_mem, hae_pi_K, hsup_eq_ae⟩ :=
    exists_countable_compact_empiricalSupDiscrepancy_eq (κ := κ) P hK_comp hPKc ⟨0, h0_mem⟩
      (fun _ hf ↦ hf.1.continuous) hC.le (fun f hf u hu ↦ by
        simpa [Analysis.euclideanPartialDeriv_zero] using hf.2 0 (by simp) u hu)
  let h_seq (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (f_rep n)
  have hH_meas : ∀ n, Measurable (h_seq n) := fun n ↦
    (hf_rep_mem n).1.continuous.measurable.indicator hK_comp.isClosed.measurableSet
  have hH_bdd : ∀ n u, |h_seq n u| ≤ C := fun n u ↦ by
    by_cases hu : u ∈ K
    · dsimp only [h_seq]; rw [Set.indicator_of_mem hu]
      simpa [Analysis.euclideanPartialDeriv_zero] using (hf_rep_mem n).2 0 (by simp) u hu
    · simp [h_seq, Set.indicator_of_notMem hu, hC.le]
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  rw [integral_congr_ae (hsup_eq_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
  obtain ⟨A_K, hA_K⟩ : ∃ a : ℝ, a = K_sd * (1 + R ^ d) * (2 * C) ^ p := ⟨_, rfl⟩
  have hA_K_nn : 0 ≤ A_K := by rw [hA_K]; positivity
  obtain ⟨R_const, hR_const⟩ : ∃ r : ℝ, r = (rademacherEntropyConstSq / (Fintype.card κ : ℝ)) *
      (4 * Real.log 2 * (2 * C) ^ 2 + 2 * (1 - p / 2)⁻¹ ^ 2 * A_K * (2 * C) ^ (2 - p)) := ⟨_, rfl⟩
  refine integral_empiricalSupDiscrepancy_sq_le_of_clamped P hH_meas (integrable_const C) hH_bdd
    (integrable_const R_const) (by positivity) ?_ (fun N ↦ ?_)
  · rw [integral_const, probReal_univ, one_smul]
    have hpow_merge : (2 * C) ^ p * (2 * C) ^ (2 - p) = 4 * C ^ 2 := by
      rw [← Real.rpow_add (by positivity), show p + (2 - p) = (2 : ℝ) by ring, Real.rpow_two]; ring
    have h1_le_R : 1 ≤ 1 + R ^ d := le_add_of_nonneg_right (pow_nonneg hR d)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hrad_p := rademacherEntropyConstSq_pos
    calc 4 * R_const
      _ = (4 * rademacherEntropyConstSq / (Fintype.card κ : ℝ)) * (16 * Real.log 2 * 1 * C ^ 2 + 2
            * (1 - p / 2)⁻¹ ^ 2 * K_sd * (1 + R ^ d) * ((2 * C) ^ p * (2 * C) ^ (2 - p))) := by
          rw [hR_const, hA_K]; ring
      _ ≤ (4 * rademacherEntropyConstSq / (Fintype.card κ : ℝ)) * (16 * Real.log 2 * (1 + R ^ d) *
            C ^ 2 + 2 * (1 - p / 2)⁻¹ ^ 2 * K_sd * (1 + R ^ d) * (4 * C ^ 2)) := by
          rw [hpow_merge]
          exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_R (by positivity)) (sq_nonneg C)) _) (by positivity)
      _ = (4 * rademacherEntropyConstSq *
            (16 * Real.log 2 + 8 * (1 - p / 2)⁻¹ ^ 2 * K_sd)) *
            ((1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ)) := by ring
      _ ≤ C_sd * (1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ) := by
          have hB_eq : C_sd * (1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ) =
              (4 * rademacherEntropyConstSq *
                (16 * Real.log 2 + 8 * (1 - p / 2)⁻¹ ^ 2 * K_sd) + 1) *
                ((1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ)) := by rw [hC_sd]; ring
          rw [hB_eq]; linarith [show 0 ≤ (1 + R ^ d) * C ^ 2 / (Fintype.card κ : ℝ) by positivity]
  · filter_upwards [hae_pi_K] with x hxK
    let h_cl (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ := clampReal ((N + 1 : ℕ) : ℝ) (h_seq k u)
    let H_N : Set (EuclideanSpace ℝ (Fin d) → ℝ) := h_cl '' ↑(Finset.range (N + 1))
    let SBallK : Set (K →ᵇ ℝ) := {g : K →ᵇ ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ s f ∧
      (∀ α : Fin d → ℕ, ∑ i, α i ≤ s → ∀ u ∈ K, |Analysis.euclideanPartialDeriv α f u| ≤ C) ∧ ∀ u :
      K, g u = f u.val}
    let embK (g : K →ᵇ ℝ) : EmpiricalL2 x :=
      toEmpiricalL2 x (fun u ↦ if hu : u ∈ K then clampReal ((N + 1 : ℕ) : ℝ) (g ⟨u, hu⟩) else 0)
    have hemb_lip : ∀ g₁ g₂ : K →ᵇ ℝ, dist (embK g₁) (embK g₂) ≤ dist g₁ g₂ := fun g₁ g₂ ↦ by
      rw [dist_toEmpiricalL2]; refine le_of_sq_le_sq ?_ dist_nonneg; rw [empiricalL2Dist_sq]
      refine (empiricalExpectation_mono (g := fun _ ↦ dist g₁ g₂ ^ 2) fun i ↦ ?_).trans_eq
        (empiricalExpectation_const x _)
      simp only [hxK i, ↓reduceDIte]
      have h1 : |clampReal ((N + 1 : ℕ) : ℝ) (g₁ ⟨x i, hxK i⟩) - clampReal ((N + 1 : ℕ) : ℝ) (g₂ ⟨x
        i, hxK i⟩)| ≤ dist g₁ g₂ := (abs_clampReal_sub_le _ _ _).trans ((Real.dist_eq _
        _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist (⟨x i, hxK i⟩ : K)))
      exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have hS_sub : toEmpiricalL2 x '' H_N ⊆ embK '' SBallK := by
      rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
      let gK : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun u : K ↦ f_rep k u.val, (hf_rep_mem k).1.continuous.comp continuous_subtypeVal⟩
      refine ⟨gK, ⟨f_rep k, (hf_rep_mem k).1, (hf_rep_mem k).2,
        fun _ ↦ BoundedContinuousFunction.mkOfCompact_apply _ _⟩, ?_⟩
      dsimp only [embK]; congr 1; ext u; by_cases hu : u ∈ K
      · simp [h_cl, h_seq, gK, hu, BoundedContinuousFunction.mkOfCompact_apply]
      · simp only [h_cl, h_seq, Set.indicator_of_notMem hu, hu, ↓reduceDIte]
        exact (clampReal_eq_of_abs_le (by simp only [abs_zero]; positivity)).symm
    rw [hR_const]
    exact absEmpiricalRademacherMoment_two_finite_le x
      ((Finset.range (N + 1)).finite_toSet.image h_cl)
      ((Finset.coe_nonempty.2 Finset.nonempty_range_add_one).image h_cl)
      (w := fun _ ↦ C) (D := 2 * C) (fun _ ↦ hC.le) (by positivity)
      (le_of_eq (by rw [empiricalExpectation_const x (C ^ 2)]; ring)) hA_K_nn hp2
      (fun _ ⟨k, _, hEq⟩ i ↦
        hEq ▸ (abs_clampReal_le_abs (Nat.cast_nonneg _) _).trans (hH_bdd k (x i)))
      fun ε hε0 _ ↦ by
        obtain ⟨hext_fin, hext_log⟩ := hKT x₀ hR hK_comp hK_conv hK_ne hK_box hC (half_pos hε0)
        have h1 := log_packingNumber_le_of_subset_contraction hemb_lip hS_sub hε0 hext_fin
        have hratio : (C / (ε / 2)) ^ p = (2 * C) ^ p * ε ^ (-p) := by
          rw [show C / (ε / 2) = (2 * C) * ε⁻¹ by field_simp [hε0.ne'],
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hε0.le,
            Real.rpow_neg hε0.le]
        rw [hratio] at hext_log
        have hA_eq : K_sd * (1 + R ^ d) * ((2 * C) ^ p * ε ^ (-p)) = A_K * ε ^ (-p) := by
          rw [hA_K]; ring
        linarith [h1, hext_log, hA_eq]
private lemma integrable_empiricalExpectation_pi {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {f : α → ℝ} (hf : Integrable f P) :
    Integrable (fun x : κ → α ↦ empiricalExpectation x f) (Measure.pi fun _ : κ ↦ P) :=
  integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hf
/-- **Mean-squared empirical supremum bound on unbounded subgaussian domains**
(`d ≥ 1`, `d < 2 * s`). -/
theorem integral_empiricalSupDiscrepancy_weightedSmoothClass_sq_le {d s : ℕ} [NeZero d] (hds : d <
    2 * s) : ∃ C_sd : ℝ, 0 < C_sd ∧ ∀ {κ : Type*} [Fintype κ] [Nonempty κ] {σ C : ℝ}, 0 < σ → 0 < C
    → ∀ (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P], IsEuclideanSubgaussian σ
    P → ∫ x : κ → EuclideanSpace ℝ (Fin d), (empiricalSupDiscrepancy P (weightedSmoothClass d s C)
    x) ^ 2 ∂Measure.pi (fun _ : κ ↦ P) ≤ C_sd * C ^ 2 * (1 + σ ^ d) * (1 + σ ^ (2 * max 3 (s + 1)))
    / (Fintype.card κ : ℝ) := by
  classical
  have hd_pos : 0 < d := NeZero.pos d; have hs : 1 ≤ s := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.2 hs; let ps : ℕ := max 3 (s + 1)
  let p : ℝ := (d : ℝ) / s; have hp0 : 0 < p := div_pos hd_rpos hs_rpos
  have hp2 : p < 2 := (div_lt_iff₀ hs_rpos).2 (by exact_mod_cast hds)
  have hθ0 : 0 < p / 2 := half_pos hp0; have hθ1 : p / 2 < 1 := by linarith
  obtain ⟨K_cov, hK_cov_pos, hcov_ext⟩ :=
    externalCoveringNumber_weightedSmoothClass_empiricalL2_le (d := d) hs
  obtain ⟨B_mom, hB_mom⟩ : ∃ b : ℝ, b = 8 + 432 * (d : ℝ) ^ 3 := ⟨_, rfl⟩
  have hB_mom_pos : 0 < B_mom := by rw [hB_mom]; positivity
  obtain ⟨C_sd, hC_sd⟩ : ∃ c : ℝ, c = 4 * rademacherEntropyConstSq * (8 * Real.log 2 * B_mom + 4 *
    (1 - p / 2)⁻¹ ^ 2 * K_cov * (2 : ℝ) ^ p * (2 + B_mom)) + 1 := ⟨_, rfl⟩
  have hC_sd_pos : 0 < C_sd := by
    rw [hC_sd]; have : 0 < 1 - p / 2 := by linarith
    have := Real.log_nonneg one_le_two; have := rademacherEntropyConstSq_pos; positivity
  refine ⟨C_sd, hC_sd_pos, fun {κ} _ _ {σ C} hσ hC P _ hsubG ↦ ?_⟩
  obtain ⟨_, hsubG_int, hsubG_le⟩ := (isEuclideanSubgaussian_def σ P).1 hsubG; have hcard_pos :
    (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hint_norm3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖u‖ ^ 3)) P :=
    ((integrable_const 1).add (hsubG.integrable_norm_pow 3)).const_mul C
  obtain ⟨g_seq, hg_mem, hg_sup⟩ := exists_countable_subset_empiricalSupDiscrepancy_eq (κ := κ) P
    (ℱ := weightedSmoothClass d s C) ⟨0, zero_mem_weightedSmoothClass hC.le⟩
    (fun _ hf ↦ hf.1.continuous) hint_norm3 (fun _ hf ↦ hf.2.1)
  rw [integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· ^ 2) (hg_sup x))]
  let μ : Measure (κ → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : κ ↦ P)
  have hint_exp4 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (‖u‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2))) P :=
    hsubG_int.mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      (ae_of_all P fun u ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith [mul_pos hd_rpos (pow_pos hσ 2)]))))
  have heq_L : (fun x : κ → EuclideanSpace ℝ (Fin d) ↦ empiricalSubgaussianL x σ) =
      fun x ↦ empiricalExpectation x (fun u ↦ Real.exp (‖u‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2))) := by
    funext x; rw [empiricalSubgaussianL_def, empiricalExpectation_def]
  have hint_L :
      Integrable (fun x : κ → EuclideanSpace ℝ (Fin d) ↦ empiricalSubgaussianL x σ) μ := by
    rw [heq_L]; exact integrable_empiricalExpectation_pi hint_exp4
  have hmean_L : (∫ x, empiricalSubgaussianL x σ ∂μ) ≤ 2 := by
    rw [heq_L, integral_empiricalExpectation_pi hint_exp4]
    exact (integral_mono hint_exp4 hsubG_int fun u ↦
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [mul_pos hd_rpos (pow_pos hσ 2)]))).trans hsubG_le
  have hint_u6 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ 3) ^ 2) P := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖ ^ 3) ^ 2) =
        fun u ↦ 1 + 2 * ‖u‖ ^ 3 + ‖u‖ ^ 6 := by ext u; ring
    rw [heq]
    exact ((integrable_const 1).add ((hsubG.integrable_norm_pow 3).const_mul 2)).add
      (hsubG.integrable_norm_pow 6)
  have hint_emp6 : Integrable (fun x : κ → EuclideanSpace ℝ (Fin d) ↦
      empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2)) μ :=
    integrable_empiricalExpectation_pi hint_u6
  have hmean_E6_div :
      (∫ x, 4 * empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) / (1 + σ ^ 6) ∂μ) ≤ B_mom := by
    rw [integral_div, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + σ ^ 6), integral_const_mul,
      integral_empiricalExpectation_pi hint_u6]
    have hpt6 : ∀ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ 3) ^ 2 ≤ 2 + 2 * ‖u‖ ^ 6 := fun u ↦ by
      linarith [sq_nonneg (1 - ‖u‖ ^ 3), add_sq (1 : ℝ) (‖u‖ ^ 3), sub_sq (1 : ℝ) (‖u‖ ^ 3),
        show (‖u‖ ^ 3) ^ 2 = ‖u‖ ^ 6 by ring]
    have hint_rhs6 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 2 + 2 * ‖u‖ ^ 6) P :=
      (integrable_const 2).add ((hsubG.integrable_norm_pow 6).const_mul 2)
    have h1 := integral_mono hint_u6 hint_rhs6 hpt6
    rw [integral_add (integrable_const 2) ((hsubG.integrable_norm_pow 6).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h1
    have hmom6 := hsubG.integral_norm_pow_six_le; rw [hB_mom]
    have hexp_b : (8 + 432 * (d : ℝ) ^ 3) * (1 + σ ^ 6) =
        8 + 8 * σ ^ 6 + 432 * (d : ℝ) ^ 3 + 432 * ((d : ℝ) ^ 3 * σ ^ 6) := by ring
    rw [hexp_b]; linarith [show (0 : ℝ) ≤ (d : ℝ) ^ 3 by positivity,
      show (0 : ℝ) ≤ σ ^ 6 by positivity, show (0 : ℝ) ≤ (d : ℝ) ^ 3 * σ ^ 6 by positivity]
  have hσ6_le_2ps : 1 + σ ^ 6 ≤ 2 * (1 + σ ^ (2 * ps)) := by
    rcases le_total σ 1 with hle1 | hge1
    · linarith [pow_le_one₀ (n := 6) hσ.le hle1, pow_nonneg hσ.le (2 * ps)]
    · linarith [pow_le_pow_right₀ hge1 (show 6 ≤ 2 * ps by dsimp only [ps]; omega),
        pow_nonneg hσ.le (2 * ps)]
  have hσ_comb : (1 + σ ^ ps) ^ p * (1 + σ ^ 6) ^ (1 - p / 2) ≤ 2 * (1 + σ ^ (2 * ps)) := by
    have hsq_ps : (1 + σ ^ ps) ^ 2 ≤ 2 * (1 + σ ^ (2 * ps)) := by
      linarith [sq_nonneg (1 - σ ^ ps), add_sq (1 : ℝ) (σ ^ ps), sub_sq (1 : ℝ) (σ ^ ps),
        show (σ ^ ps) ^ 2 = σ ^ (2 * ps) by rw [← pow_mul, mul_comm]]
    have h1 : (1 + σ ^ ps) ^ p = ((1 + σ ^ ps) ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [h1]
    exact (mul_le_mul (Real.rpow_le_rpow (by positivity) hsq_ps hθ0.le)
      (Real.rpow_le_rpow (by positivity) hσ6_le_2ps (sub_pos.2 hθ1).le)
      (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one])
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 8 * Real.log 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 4 * (1 - p / 2)⁻¹ ^ 2 * K_cov * (2 : ℝ) ^ p := ⟨_, rfl⟩
  obtain ⟨tail_v, htail_v⟩ : ∃ t : ℝ, t = C ^ 2 * (1 + σ ^ d) * (1 + σ ^ (2 * ps)) := ⟨_, rfl⟩
  have htail_nn : 0 ≤ tail_v := by rw [htail_v]; positivity
  obtain ⟨fac_out, hfac_out⟩ :
      ∃ f : ℝ, f = (rademacherEntropyConstSq / (Fintype.card κ : ℝ)) * tail_v := ⟨_, rfl⟩
  let E6_div (x : κ → EuclideanSpace ℝ (Fin d)) : ℝ :=
    4 * empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) / (1 + σ ^ 6)
  let R_bound (x : κ → EuclideanSpace ℝ (Fin d)) : ℝ :=
    fac_out * (c1 * E6_div x + c2 * (empiricalSubgaussianL x σ + E6_div x))
  have hint_E6_div : Integrable E6_div μ := (hint_emp6.const_mul 4).div_const (1 + σ ^ 6)
  have hint_LE6 : Integrable (fun x ↦ empiricalSubgaussianL x σ + E6_div x) μ :=
    hint_L.add hint_E6_div
  have hint_R : Integrable R_bound μ :=
    ((hint_E6_div.const_mul c1).add (hint_LE6.const_mul c2)).const_mul fac_out
  refine integral_empiricalSupDiscrepancy_sq_le_of_clamped P
    (fun k ↦ (hg_mem k).1.continuous.measurable) hint_norm3 (fun k ↦ (hg_mem k).2.1)
    hint_R (by positivity) ?_ (fun N ↦ ae_of_all μ fun x ↦ ?_)
  · change 4 * (∫ x, R_bound x ∂μ) ≤ _; dsimp only [R_bound]
    rw [integral_const_mul, integral_add (hint_E6_div.const_mul c1) (hint_LE6.const_mul c2),
      integral_const_mul, integral_const_mul, integral_add hint_L hint_E6_div]
    have hc1_nn : 0 ≤ c1 := by rw [hc1]; exact mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
    have hc2_nn : 0 ≤ c2 := by rw [hc2]; positivity
    have hfac_nn : 0 ≤ fac_out := by
      rw [hfac_out]; have := rademacherEntropyConstSq_pos; positivity
    have hsum_means : c1 * (∫ x, E6_div x ∂μ) + c2 * ((∫ x, empiricalSubgaussianL x σ ∂μ) + ∫ x,
      E6_div x ∂μ) ≤ c1 * B_mom + c2 * (2 + B_mom) := add_le_add (mul_le_mul_of_nonneg_left
      hmean_E6_div hc1_nn) (mul_le_mul_of_nonneg_left (add_le_add hmean_L hmean_E6_div) hc2_nn)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_means hfac_nn)
      (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    obtain ⟨M_sum, hM_sum⟩ : ∃ m : ℝ, m = c1 * B_mom + c2 * (2 + B_mom) := ⟨_, rfl⟩
    rw [← hM_sum]
    have hC_sd' : C_sd = 4 * rademacherEntropyConstSq * M_sum + 1 := by rw [hC_sd, hM_sum, hc1, hc2]
    have halg : 4 * (fac_out * M_sum) =
        (4 * rademacherEntropyConstSq * M_sum) * (tail_v / (Fintype.card κ : ℝ)) := by
      rw [hfac_out]; ring
    have hB_eq : C_sd * C ^ 2 * (1 + σ ^ d) * (1 + σ ^ (2 * ps)) / (Fintype.card κ : ℝ) =
        (4 * rademacherEntropyConstSq * M_sum + 1) * (tail_v / (Fintype.card κ : ℝ)) := by
      rw [hC_sd', show (4 * rademacherEntropyConstSq * M_sum + 1) * C ^ 2 * (1 + σ ^ d) *
        (1 + σ ^ (2 * ps)) = (4 * rademacherEntropyConstSq * M_sum + 1) * tail_v by
        rw [htail_v]; simp only [mul_assoc], mul_div_assoc]
    rw [halg, hB_eq]; linarith [div_nonneg htail_nn hcard_pos.le]
  · let h_cl (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ := clampReal ((N + 1 : ℕ) : ℝ) (g_seq k u)
    let H_N : Set (EuclideanSpace ℝ (Fin d) → ℝ) := h_cl '' ↑(Finset.range (N + 1))
    let w_fn (u : EuclideanSpace ℝ (Fin d)) : ℝ := C * (1 + ‖u‖ ^ 3)
    have hpos_e : 0 < empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) := by
      rw [empiricalExpectation_def]
      have hsum_pos : (0 : ℝ) < ∑ i : κ, (1 + ‖x i‖ ^ 3) ^ 2 :=
        lt_of_lt_of_le hcard_pos (by
          calc (Fintype.card κ : ℝ) = ∑ _ : κ, (1 : ℝ) := by simp
            _ ≤ ∑ i : κ, (1 + ‖x i‖ ^ 3) ^ 2 := Finset.sum_le_sum fun i _ ↦
                one_le_pow₀ (by linarith [pow_nonneg (norm_nonneg (x i)) 3]))
      positivity
    obtain ⟨D_rad, hD_eq_rad⟩ :
        ∃ d0 : ℝ, d0 = 2 * C * √(empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2)) := ⟨_, rfl⟩
    have hD_pos : 0 < D_rad := by rw [hD_eq_rad]; positivity
    have hD_sq : D_rad ^ 2 = 4 * C ^ 2 * empiricalExpectation x (fun u ↦ (1 + ‖u‖ ^ 3) ^ 2) := by
      rw [hD_eq_rad, mul_pow, Real.sq_sqrt hpos_e.le]; ring
    have hw_sq : 4 * empiricalExpectation x (fun u ↦ (w_fn u) ^ 2) ≤ D_rad ^ 2 := by
      have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ (w_fn u) ^ 2) =
          fun u ↦ C ^ 2 * (1 + ‖u‖ ^ 3) ^ 2 := by ext u; dsimp only [w_fn]; ring
      rw [heq, empiricalExpectation_const_mul, hD_sq]; linarith
    let clampEmp (v : EmpiricalL2 x) : EmpiricalL2 x :=
      toEmpiricalL2 x (fun u ↦ clampReal ((N + 1 : ℕ) : ℝ) ((toEmpiricalL2 x).symm v u))
    have hclamp_lip : ∀ v₁ v₂ : EmpiricalL2 x, dist (clampEmp v₁) (clampEmp v₂) ≤ dist v₁ v₂ :=
      fun v₁ v₂ ↦ by
      rcases (toEmpiricalL2 x).surjective v₁ with ⟨f₁, rfl⟩
      rcases (toEmpiricalL2 x).surjective v₂ with ⟨f₂, rfl⟩
      dsimp only [clampEmp]; simp only [Equiv.symm_apply_apply]
      rw [dist_toEmpiricalL2, dist_toEmpiricalL2]
      refine le_of_sq_le_sq ?_ (empiricalL2Dist_nonneg x f₁ f₂)
      rw [empiricalL2Dist_sq, empiricalL2Dist_sq]
      exact empiricalExpectation_mono fun i ↦
        sq_le_sq.2 (abs_clampReal_sub_le ((N + 1 : ℕ) : ℝ) (f₁ (x i)) (f₂ (x i)))
    have hS_sub : toEmpiricalL2 x '' H_N ⊆
        clampEmp '' (toEmpiricalL2 x '' weightedSmoothClass d s C) := by
      rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
      exact ⟨toEmpiricalL2 x (g_seq k), ⟨g_seq k, hg_mem k, rfl⟩, rfl⟩
    obtain ⟨A_x, hA_x⟩ : ∃ a : ℝ, a = K_cov * empiricalSubgaussianL x σ ^ (p / 2) * (2 * C) ^ p *
        (1 + σ ^ d) * (1 + σ ^ ps) ^ p := ⟨_, rfl⟩
    have hL_pos_x : 0 < empiricalSubgaussianL x σ :=
      zero_lt_one.trans_le (one_le_empiricalSubgaussianL x σ)
    have hA_x_nn : 0 ≤ A_x := by rw [hA_x]; positivity
    have hrad0 := absEmpiricalRademacherMoment_two_finite_le x
      ((Finset.range (N + 1)).finite_toSet.image h_cl)
      ((Finset.coe_nonempty.2 Finset.nonempty_range_add_one).image h_cl)
      (w := w_fn) (D := D_rad) (fun _ ↦ by dsimp only [w_fn]; positivity) hD_pos.le hw_sq
      hA_x_nn hp2
      (fun _ ⟨k, _, hEq⟩ i ↦
        hEq ▸ (abs_clampReal_le_abs (Nat.cast_nonneg _) _).trans ((hg_mem k).2.1 (x i)))
      fun ε hε0 _ ↦ by
        obtain ⟨hext_fin, hext_log⟩ := hcov_ext x hσ hC (half_pos hε0)
        have h1 := log_packingNumber_le_of_subset_contraction hclamp_lip hS_sub hε0 hext_fin
        have hp_half : (d : ℝ) / (2 * s) = p / 2 := by dsimp only [p]; ring
        have hratio : (C / (ε / 2)) ^ p = (2 * C) ^ p * ε ^ (-p) := by
          rw [show C / (ε / 2) = (2 * C) * ε⁻¹ by field_simp [hε0.ne'],
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hε0.le,
            Real.rpow_neg hε0.le]
        change Real.log _ ≤ K_cov * empiricalSubgaussianL x σ ^ ((d : ℝ) / (2 * s)) *
          (C / (ε / 2)) ^ p * (1 + σ ^ d) * (1 + σ ^ ps) ^ p at hext_log
        rw [hp_half, hratio] at hext_log
        have hA_eq : K_cov * empiricalSubgaussianL x σ ^ (p / 2) * ((2 * C) ^ p * ε ^ (-p)) *
            (1 + σ ^ d) * (1 + σ ^ ps) ^ p = A_x * ε ^ (-p) := by rw [hA_x]; ring
        linarith [h1, hext_log, hA_eq]
    have hE6_nn : 0 ≤ E6_div x := by dsimp only [E6_div]; positivity
    have hD_sq_E6 : D_rad ^ 2 = C ^ 2 * (1 + σ ^ 6) * E6_div x := by
      rw [hD_sq]; dsimp only [E6_div]; field_simp [(by positivity : (0 : ℝ) < 1 + σ ^ 6).ne']
    have hterm1 : 4 * Real.log 2 * D_rad ^ 2 ≤ c1 * tail_v * E6_div x := by
      rw [hD_sq_E6]; have h1d : 1 ≤ 1 + σ ^ d := le_add_of_nonneg_right (pow_nonneg hσ.le d)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hprod : C ^ 2 * (1 + σ ^ 6) ≤ 2 * tail_v := by
        rw [htail_v]
        exact (mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul h1d hσ6_le_2ps (by positivity) (by positivity))
          (sq_nonneg C)).trans_eq (by simp only [mul_assoc, mul_left_comm])
      rw [← mul_assoc (4 * Real.log 2) (C ^ 2 * (1 + σ ^ 6)) (E6_div x)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) hlog2_nn))
        hE6_nn).trans_eq (by rw [hc1]; ring)
    have hD_2mp : D_rad ^ (2 - p) =
        C ^ (2 - p) * (1 + σ ^ 6) ^ (1 - p / 2) * (E6_div x) ^ (1 - p / 2) := by
      have hD_eq : D_rad = (C ^ 2 * (1 + σ ^ 6) * E6_div x) ^ ((1 : ℝ) / 2) := by
        rw [← hD_sq_E6, ← Real.rpow_natCast D_rad 2, ← Real.rpow_mul hD_pos.le]; norm_num
      rw [hD_eq, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / 2 * (2 - p) = 1 - p / 2 by ring,
        Real.mul_rpow (by positivity) hE6_nn, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le,
        show (2 : ℕ) * (1 - p / 2) = 2 - p by push_cast; ring]
    have hC_merge : (2 * C) ^ p * C ^ (2 - p) = (2 : ℝ) ^ p * C ^ 2 := by
      rw [Real.mul_rpow zero_le_two hC.le, mul_assoc, ← Real.rpow_add hC,
        show p + (2 - p) = (2 : ℝ) by ring, Real.rpow_two]
    have hyoung' : empiricalSubgaussianL x σ ^ (p / 2) * (E6_div x) ^ (1 - p / 2) ≤
        empiricalSubgaussianL x σ + E6_div x := by
      linarith [weighted_am_gm_two hL_pos_x.le hE6_nn hθ0 hθ1,
        mul_le_mul_of_nonneg_right hθ1.le hL_pos_x.le,
        mul_le_mul_of_nonneg_right (by linarith : 1 - p / 2 ≤ 1) hE6_nn]
    have hterm2 : 2 * (1 - p / 2)⁻¹ ^ 2 * A_x * D_rad ^ (2 - p) ≤
        c2 * tail_v * (empiricalSubgaussianL x σ + E6_div x) := by
      obtain ⟨k_pre, hk_pre⟩ : ∃ kp : ℝ, kp = 2 * (1 - p / 2)⁻¹ ^ 2 * K_cov := ⟨_, rfl⟩
      have hc2' : c2 = 2 * k_pre * (2 : ℝ) ^ p := by rw [hc2, hk_pre]; ring
      have halg1 : 2 * (1 - p / 2)⁻¹ ^ 2 * A_x * D_rad ^ (2 - p) =
          k_pre * ((2 * C) ^ p * C ^ (2 - p)) * (1 + σ ^ d) *
            ((1 + σ ^ ps) ^ p * (1 + σ ^ 6) ^ (1 - p / 2)) *
            (empiricalSubgaussianL x σ ^ (p / 2) * (E6_div x) ^ (1 - p / 2)) := by
        simp only [hD_2mp, hA_x, hk_pre, mul_assoc, mul_left_comm, mul_comm]
      rw [halg1, hC_merge]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hσ_comb (by rw [hk_pre]; positivity)) hyoung'
        (by positivity) (by rw [hk_pre]; positivity)).trans_eq
        (by rw [hc2', htail_v]; simp only [mul_assoc, mul_left_comm])
    have hfac_pos : 0 ≤ rademacherEntropyConstSq / (Fintype.card κ : ℝ) :=
      div_nonneg rademacherEntropyConstSq_pos.le hcard_pos.le
    exact hrad0.trans ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hfac_pos).trans_eq
      (by dsimp only [R_bound]; rw [hfac_out]; ring))
/-! ### 4. Zero-Smoothness Covering Blowup and Non-Vacuity Witnesses -/
/-- At `s = 0` (`d = 1`, `C = 1`), for every `N ≥ 1` there exist a sample `x : Fin N → ℝ¹` and
`ε_N > 0` such that `2 ^ N ≤ coveringNumber ε (𝒢^0(1), L²(P̂_x))` for all `0 < ε ≤ ε_N`. -/
theorem exists_weightedSmoothClass_unbounded_covering_at_s_zero (N : ℕ) (hN : 1 ≤ N) : ∃ (x : Fin N
    → EuclideanSpace ℝ (Fin 1)) (ε_N : ℝ), 0 < ε_N ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_N → (2 ^ N : ℕ∞) ≤
    Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' weightedSmoothClass 1 0 1) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let x : Fin N → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 (fun _ ↦ 2 * (k.val : ℝ))
  let ε_N : ℝ := 1 / (2 * √(N : ℝ)); have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨x, ε_N, by dsimp only [ε_N]; positivity, fun ε hε hε_le ↦ ?_⟩
  let hat (k : Fin N) (u : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (1 - |u 0 - 2 * (k.val : ℝ)|)
  let fn (η : Fin N → Bool) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    ∑ k : Fin N, (if η k then (1 : ℝ) else -1) * hat k u
  have hhat_nonneg : ∀ k u, 0 ≤ hat k u := fun _ _ ↦ le_max_left 0 _
  have hhat_sum_le1 : ∀ u, (∑ k : Fin N, hat k u) ≤ 1 := fun u ↦ by
    by_cases hex : ∃ k₀ : Fin N, 0 < hat k₀ u
    · obtain ⟨k₀, hk₀⟩ := hex
      have hlt1 : |u 0 - 2 * (k₀.val : ℝ)| < 1 := by
        by_contra! hge
        have : max 0 (1 - |u 0 - 2 * (k₀.val : ℝ)|) = 0 := max_eq_left (by linarith)
        dsimp only [hat] at hk₀; linarith
      have hother0 : ∀ k : Fin N, k ≠ k₀ → hat k u = 0 := fun k hk ↦ by
        have hk_ne : (k.val : ℤ) ≠ (k₀.val : ℤ) := fun h ↦ hk (Fin.ext (Int.ofNat.inj h))
        have hreal1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k₀.val : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk_ne)
        have hdist_ge2 : (2 : ℝ) ≤ |2 * (k.val : ℝ) - 2 * (k₀.val : ℝ)| := by
          rw [show 2 * (k.val : ℝ) - 2 * (k₀.val : ℝ) = 2 * ((k.val : ℝ) - (k₀.val : ℝ)) by ring,
            abs_mul, abs_of_pos zero_lt_two]; linarith
        have htri := abs_sub_le (2 * (k.val : ℝ)) (u 0) (2 * (k₀.val : ℝ))
        rw [abs_sub_comm (2 * (k.val : ℝ)) (u 0)] at htri; exact max_eq_left (by linarith)
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hother0 k hk)
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      dsimp only [hat]; exact max_le zero_le_one (by linarith [abs_nonneg (u 0 - 2 * (k₀.val : ℝ))])
    · push Not at hex; simp [fun k ↦ le_antisymm (hex k) (hhat_nonneg k u)]
  have hfn_mem : ∀ η : Fin N → Bool, fn η ∈ weightedSmoothClass 1 0 1 := fun η ↦ by
    have hcont : Continuous (fn η) := by
      change Continuous (fun u ↦ ∑ k ∈ Finset.univ, (if η k then (1 : ℝ) else -1) * hat k u)
      refine Finset.induction_on Finset.univ continuous_const fun k s _ ih ↦ ?_
      simp_rw [Finset.sum_insert ‹k ∉ s›]
      exact (continuous_const.mul (continuous_const.max (continuous_const.sub
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).abs)))).add ih
    refine ⟨contDiff_zero.2 hcont, fun u ↦ ?_, fun α h1 h0 _ ↦ by omega⟩
    have habs : |fn η u| ≤ 1 := ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hhat_nonneg k u)]; cases η k <;> simp)).trans (hhat_sum_le1 u)
    exact habs.trans (by linarith [pow_nonneg (norm_nonneg u) 3])
  have hfn_eval : ∀ (η : Fin N → Bool) (j : Fin N),
      fn η (x j) = if η j then 1 else -1 := fun η j ↦ by
    dsimp only [fn]; rw [Finset.sum_eq_single j]
    · simp [hat, x]
    · intro k _ hkj; have hk_ne : (k.val : ℤ) ≠ (j.val : ℤ) :=
        fun h ↦ hkj (Fin.ext (Int.ofNat.inj h))
      have habs1 : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk_ne.symm)
      have hge2 : (2 : ℝ) ≤ |2 * (j.val : ℝ) - 2 * (k.val : ℝ)| := by
        rw [show 2 * (j.val : ℝ) - 2 * (k.val : ℝ) = 2 * ((j.val : ℝ) - (k.val : ℝ)) by ring,
          abs_mul, abs_of_pos zero_lt_two]; linarith
      have hhat0 : hat k (x j) = 0 := by dsimp only [hat, x]; exact max_eq_left (by linarith)
      rw [hhat0, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hsep_dist : ∀ η₁ η₂ : Fin N → Bool, η₁ ≠ η₂ →
      2 / √(N : ℝ) ≤ dist (toEmpiricalL2 x (fn η₁)) (toEmpiricalL2 x (fn η₂)) :=
    fun η₁ η₂ hne ↦ by
    have hex_j : ∃ j : Fin N, η₁ j ≠ η₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j; rw [dist_toEmpiricalL2]
    refine le_of_sq_le_sq ?_ (empiricalL2Dist_nonneg x _ _)
    rw [div_pow, Real.sq_sqrt hN_rpos.le, empiricalL2Dist_sq, empiricalExpectation_def,
      Fintype.card_fin]
    have hj_sq : (fn η₁ (x j₀) - fn η₂ (x j₀)) ^ 2 = 4 := by
      rw [hfn_eval η₁ j₀, hfn_eval η₂ j₀]
      cases h1 : η₁ j₀ <;> cases h2 : η₂ j₀ <;>
        first | exact (hj₀ (h1.trans h2.symm)).elim | norm_num
    have hsum4 : (4 : ℝ) ≤ ∑ i : Fin N, (fn η₁ (x i) - fn η₂ (x i)) ^ 2 := by
      rw [← hj_sq]
      exact Finset.single_le_sum (f := fun i : Fin N ↦ (fn η₁ (x i) - fn η₂ (x i)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    exact ((show (2 : ℝ) ^ 2 / (N : ℝ) = ((N : ℝ)⁻¹) * 4 by ring).le).trans
      (mul_le_mul_of_nonneg_left hsum4 (by positivity))
  simp only [Metric.coveringNumber, le_iInf_iff]
  intro C_net _ hcov
  by_cases hfin_net : C_net.Finite
  · have hex_c : ∀ η : Fin N → Bool, ∃ c : hfin_net.toFinset,
        dist (toEmpiricalL2 x (fn η)) c.val ≤ ε := fun η ↦ by
      rcases Set.mem_iUnion₂.1 (hcov.subset_iUnion_closedBall ⟨fn η, hfn_mem η, rfl⟩) with
        ⟨c, hc, hd⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε.le] at hd
      exact ⟨⟨c, hfin_net.mem_toFinset.2 hc⟩, hd⟩
    choose pickC hpickC using hex_c
    have hinj : Function.Injective pickC := fun η₁ η₂ heq ↦ by
      by_contra hne
      have hd1 := hpickC η₁; have hd2 := hpickC η₂; rw [heq] at hd1
      have htri := (dist_triangle_right (toEmpiricalL2 x (fn η₁)) (toEmpiricalL2 x (fn η₂))
        (pickC η₂).val).trans (add_le_add hd1 hd2)
      have h2ε : 2 * ε ≤ 1 / √(N : ℝ) := (mul_le_mul_of_nonneg_left hε_le zero_le_two).trans_eq
          (by dsimp only [ε_N]; field_simp [hN_rpos.ne'])
      linarith [hsep_dist η₁ η₂ hne, div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.2 hN_rpos)]
    have hcard_le : 2 ^ N ≤ hfin_net.toFinset.card := by
      simpa using Fintype.card_le_of_injective pickC hinj
    rw [hfin_net.encard_eq_coe_toFinset_card]; exact_mod_cast hcard_le
  · rw [Set.Infinite.encard_eq hfin_net]; exact le_top
/-- Membership characterization of `weightedSmoothClass`. -/
@[simp] theorem mem_weightedSmoothClass_iff {d s : ℕ} {C : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ weightedSmoothClass d s C ↔ ContDiff ℝ s f ∧ (∀ u, |f u| ≤ C * (1 + ‖u‖ ^ 3)) ∧
      ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ u,
        |Analysis.euclideanPartialDeriv α f u| ≤ C * (1 + ‖u‖ ^ (s + 1)) := Iff.rfl
/-- Non-vacuity witness: `δ_0` on `ℝ¹` is `1`-quadratic-subgaussian and `weightedSmoothClass 1 1 1`
contains distinct smooth functions (`0` and `1`). -/
theorem exists_weightedSmoothClass_nontrivial_witness : ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
    (f g : EuclideanSpace ℝ (Fin 1) → ℝ), IsProbabilityMeasure P ∧ IsEuclideanSubgaussian 1 P ∧ f ∈
    weightedSmoothClass 1 1 1 ∧ g ∈ weightedSmoothClass 1 1 1 ∧ f ≠ g := by
  refine ⟨Measure.dirac 0, 0, fun _ ↦ 1, inferInstance, isEuclideanSubgaussian_dirac_zero
    zero_lt_one, zero_mem_weightedSmoothClass zero_le_one, ?_, ?_⟩
  · refine ⟨contDiff_const, fun u ↦ ?_, fun α h1 _ u ↦ ?_⟩
    · simp only [abs_one, one_mul]; linarith [pow_nonneg (norm_nonneg u) 3]
    · rw [Analysis.euclideanPartialDeriv_const, ite_eq_right_iff.2 fun h0 ↦ by omega, abs_zero]
      positivity
  · intro heq; have h01 : (0 : ℝ) = 1 := congr_fun heq 0; norm_num at h01
end ProbabilityTheory
