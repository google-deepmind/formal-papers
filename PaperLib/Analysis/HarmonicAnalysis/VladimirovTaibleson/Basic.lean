module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Vladimirov--Taibleson Fractional Calculus: Supremum Norm, Balls, and Operator Basics

Foundational analytic infrastructure on $K^n$ over a nonarchimedean local field $K$
($q = \lvert \kappa_K \rvert$) for the Vladimirov--Taibleson operator $D^{\alpha, n}$:
ultrametric supremum norm $\lVert x \rVert_{K^n}$, product Haar measure $\mu_{K^n}$, closed balls
$B_N(K^n)$ and spheres $S_N(K^n)$, exterior power integrals and $\alpha \le 0$ divergence,
rank-zero additive characters and ball character integrals, and $D^{\alpha, n}$ calculus.

## Main declarations

* `VladimirovTaibleson.localSupNorm`, `VladimirovTaibleson.localSupNorm_add_le`,
  `VladimirovTaibleson.localSupNorm_eq_left_of_lt`,
  `VladimirovTaibleson.exists_int_localSupNorm_eq_zpow`: nonarchimedean supremum norm on $K^n$.
* `VladimirovTaibleson.localVecAddHaar`, `VladimirovTaibleson.localClosedBall`,
  `VladimirovTaibleson.localSphere`, `VladimirovTaibleson.localVecAddHaar_localClosedBall`,
  `VladimirovTaibleson.measureReal_localVecAddHaar_localSphere`:
  normalized product Haar measure, ultrametric balls and spheres, and exact Haar volumes.
* `VladimirovTaibleson.integrableOn_inv_rpow_localClosedBall_compl`,
  `VladimirovTaibleson.setIntegral_inv_rpow_localClosedBall_compl`,
  `VladimirovTaibleson.setIntegral_inv_rpow_valuationBall_compl`,
  `VladimirovTaibleson.not_integrableOn_inv_rpow_localClosedBall_compl_of_nonpos`:
  exterior power integrals.
* `VladimirovTaibleson.IsRankZeroAddChar`, `VladimirovTaibleson.exists_isRankZeroAddChar`,
  `VladimirovTaibleson.localDotProduct`, `VladimirovTaibleson.setIntegral_localClosedBall_addChar`,
  `VladimirovTaibleson.setIntegral_valuationBall_addChar`:
  rank-zero additive characters, unconditional existence, and ball character integrals.
* `VladimirovTaibleson.vladimirovConst`, `VladimirovTaibleson.vladimirovOp`,
  `VladimirovTaibleson.vladimirovOpComplex`,
  `VladimirovTaibleson.integrable_vladimirovIntegrand_of_eventuallyEq_bounded`,
  `VladimirovTaibleson.integrable_vladimirovIntegrand_of_isLocallyConstant_bounded`,
  `VladimirovTaibleson.vladimirovOp_translate`,
  `VladimirovTaibleson.setIntegral_prod_localClosedBall_vladimirov_eq_zero`:
  Vladimirov--Taibleson operator.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong
  solutions*, arXiv:2508.20548 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise

namespace VladimirovTaibleson

/-! ### Nonarchimedean Supremum Norm on $K^n$ -/

section SupNorm
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Nonarchimedean supremum norm $\lVert x \rVert_{K^n} = \max_i \lvert x_i \rvert_K$ on $K^n$. -/
noncomputable def localSupNorm (n : ℕ) (x : Fin n → K) : ℝ :=
  (((Finset.univ.sup fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ≥0)) : ℝ≥0) : ℝ)

theorem localSupNorm_def (n : ℕ) (x : Fin n → K) :
    localSupNorm K n x =
      (((Finset.univ.sup fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ≥0)) : ℝ≥0) : ℝ) := rfl

variable {K}
private lemma coe_nnreal_normalizedAbsoluteValue (a : K) :
    ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ) = (normalizedAbsoluteValue K a : ℝ) := by
  exact_mod_cast rfl

private lemma normalizedAbsoluteValue_neg (a : K) :
    normalizedAbsoluteValue K (-a) = normalizedAbsoluteValue K a := by
  have hle (b : K) : normalizedAbsoluteValue K (-b) ≤ normalizedAbsoluteValue K b := by
    rw [neg_eq_neg_one_mul, map_mul]
    exact mul_le_of_le_one_left ((normalizedAbsoluteValue K).nonneg b)
      ((mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (neg_mem (one_mem 𝒪[K])))
  have hrev := hle (-a); rw [neg_neg] at hrev; exact le_antisymm (hle a) hrev

@[simp, grind =] theorem localSupNorm_zero {n : ℕ} : localSupNorm K n 0 = 0 := by
  simp [localSupNorm]

/-- The nonarchimedean supremum norm on $K^n$ is nonnegative. -/
theorem localSupNorm_nonneg {n : ℕ} (x : Fin n → K) : 0 ≤ localSupNorm K n x := NNReal.coe_nonneg _

private lemma norm_inv_rpow_eq_self {n : ℕ} {α : ℝ} (y : Fin n → K) :
    ‖((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹‖ = ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ :=
  Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg y) _))

/-- Coordinatewise bound $\lvert x_i \rvert_K \le \lVert x \rVert_{K^n}$. -/
theorem le_localSupNorm_apply {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (normalizedAbsoluteValue K (x i) : ℝ) ≤ localSupNorm K n x := by
  rw [← coe_nnreal_normalizedAbsoluteValue, localSupNorm_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦ (normalizedAbsoluteValue K (x j) : ℝ≥0))
    (Finset.mem_univ i)

/-- For $r \ge 0$, $\lVert x \rVert_{K^n} \le r$ iff $\lvert x_i \rvert_K \le r$ for every $i$. -/
theorem localSupNorm_le_iff {n : ℕ} {x : Fin n → K} {r : ℝ} (hr : 0 ≤ r) :
    localSupNorm K n x ≤ r ↔ ∀ i : Fin n, (normalizedAbsoluteValue K (x i) : ℝ) ≤ r := by
  lift r to ℝ≥0 using hr; rw [localSupNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [← coe_nnreal_normalizedAbsoluteValue]; exact_mod_cast h i (Finset.mem_univ i)
  · have hi := h i; rw [← coe_nnreal_normalizedAbsoluteValue] at hi; exact_mod_cast hi

/-- For $r > 0$, $\lVert x \rVert_{K^n} < r$ iff $\lvert x_i \rvert_K < r$ for every $i$. -/
theorem localSupNorm_lt_iff {n : ℕ} {x : Fin n → K} {r : ℝ} (hr : 0 < r) :
    localSupNorm K n x < r ↔ ∀ i : Fin n, (normalizedAbsoluteValue K (x i) : ℝ) < r := by
  lift r to ℝ≥0 using hr.le; have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  rw [localSupNorm_def, NNReal.coe_lt_coe, Finset.sup_lt_iff hr0]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [← coe_nnreal_normalizedAbsoluteValue]; exact_mod_cast h i (Finset.mem_univ i)
  · have hi := h i; rw [← coe_nnreal_normalizedAbsoluteValue] at hi; exact_mod_cast hi

@[simp, grind =] theorem localSupNorm_eq_zero_iff {n : ℕ} {x : Fin n → K} :
    localSupNorm K n x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ localSupNorm_zero⟩
  have hi : (normalizedAbsoluteValue K (x i) : ℝ) ≤ 0 := (le_localSupNorm_apply x i).trans h.le
  exact (normalizedAbsoluteValue K).eq_zero.mp
    (le_antisymm (by exact_mod_cast hi) ((normalizedAbsoluteValue K).nonneg (x i)))

/-- Strict positivity characterization: $\lVert x \rVert_{K^n} > 0 \iff x \ne 0$. -/
theorem localSupNorm_pos_iff {n : ℕ} {x : Fin n → K} : 0 < localSupNorm K n x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (localSupNorm_nonneg x), ne_comm, not_iff_not,
    localSupNorm_eq_zero_iff]

@[simp, grind =] theorem localSupNorm_neg {n : ℕ} (x : Fin n → K) :
    localSupNorm K n (-x) = localSupNorm K n x := by
  simp [localSupNorm, normalizedAbsoluteValue_neg]

/-- Strong ultrametric triangle inequality on $K^n$. -/
theorem localSupNorm_add_le {n : ℕ} (x y : Fin n → K) :
    localSupNorm K n (x + y) ≤ max (localSupNorm K n x) (localSupNorm K n y) := by
  rw [localSupNorm_le_iff (le_max_of_le_left (localSupNorm_nonneg x))]; intro i
  have hna : (normalizedAbsoluteValue K (x i + y i) : ℝ) ≤
      max (normalizedAbsoluteValue K (x i) : ℝ) (normalizedAbsoluteValue K (y i) : ℝ) := by
    exact_mod_cast isNonarchimedean_normalizedAbsoluteValue (x i) (y i)
  exact hna.trans (max_le_max (le_localSupNorm_apply x i) (le_localSupNorm_apply y i))

/-- Strong ultrametric triangle inequality for subtraction on $K^n$. -/
theorem localSupNorm_sub_le {n : ℕ} (x y : Fin n → K) :
    localSupNorm K n (x - y) ≤ max (localSupNorm K n x) (localSupNorm K n y) := by
  simpa [sub_eq_add_neg] using localSupNorm_add_le x (-y)

/-- Symmetry of distance: $\lVert x - y \rVert_{K^n} = \lVert y - x \rVert_{K^n}$. -/
theorem localSupNorm_sub_comm {n : ℕ} (x y : Fin n → K) :
    localSupNorm K n (x - y) = localSupNorm K n (y - x) := by rw [← neg_sub, localSupNorm_neg]

/-- **Ultrametric equality:** if $\lVert y \rVert_{K^n} < \lVert x \rVert_{K^n}$, then
$\lVert x + y \rVert_{K^n} = \lVert x \rVert_{K^n}$. -/
theorem localSupNorm_eq_left_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localSupNorm K n y < localSupNorm K n x) :
    localSupNorm K n (x + y) = localSupNorm K n x := by
  refine le_antisymm ((localSupNorm_add_le x y).trans (max_eq_left h.le).le) ?_
  have hrev : localSupNorm K n x ≤ max (localSupNorm K n (x + y)) (localSupNorm K n y) := by
    simpa using localSupNorm_add_le (x + y) (-y)
  exact (le_max_iff.mp hrev).resolve_right (not_le_of_gt h)

/-- Ultrametric equality on the right for addition. -/
theorem localSupNorm_eq_right_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localSupNorm K n x < localSupNorm K n y) :
    localSupNorm K n (x + y) = localSupNorm K n y := by rw [add_comm, localSupNorm_eq_left_of_lt h]

/-- Ultrametric equality on the left for subtraction. -/
theorem localSupNorm_sub_eq_left_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localSupNorm K n y < localSupNorm K n x) :
    localSupNorm K n (x - y) = localSupNorm K n x := by
  rw [sub_eq_add_neg]; exact localSupNorm_eq_left_of_lt (by simpa using h)

/-- Ultrametric equality on the right for subtraction. -/
theorem localSupNorm_sub_eq_right_of_lt {n : ℕ} {x y : Fin n → K}
    (h : localSupNorm K n x < localSupNorm K n y) :
    localSupNorm K n (x - y) = localSupNorm K n y := by
  rw [localSupNorm_sub_comm, localSupNorm_sub_eq_left_of_lt h]

/-- Scalar homogeneity $\lVert c \cdot x \rVert_{K^n} = \lvert c \rvert_K \lVert x \rVert_{K^n}$. -/
theorem localSupNorm_smul {n : ℕ} (c : K) (x : Fin n → K) :
    localSupNorm K n (c • x) = (normalizedAbsoluteValue K c : ℝ) * localSupNorm K n x := by
  have hle_smul : ∀ {d : K} (y : Fin n → K),
      localSupNorm K n (d • y) ≤ (normalizedAbsoluteValue K d : ℝ) * localSupNorm K n y := by
    intro d y
    rw [localSupNorm_le_iff (mul_nonneg (by positivity) (localSupNorm_nonneg y))]
    intro i; simp only [Pi.smul_apply, smul_eq_mul, map_mul, NNRat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_localSupNorm_apply y i) (by positivity)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (hle_smul x) ?_
    have hc_pos : 0 < (normalizedAbsoluteValue K c : ℝ) := by
      have hne : normalizedAbsoluteValue K c ≠ 0 := (normalizedAbsoluteValue K).ne_zero hc
      exact lt_of_le_of_ne (by positivity) (by exact_mod_cast hne.symm)
    have hinv : localSupNorm K n x ≤
        ((normalizedAbsoluteValue K c : ℝ))⁻¹ * localSupNorm K n (c • x) := by
      have h := hle_smul (d := c⁻¹) (c • x)
      rwa [inv_smul_smul₀ hc, map_inv₀, NNRat.cast_inv] at h
    calc (normalizedAbsoluteValue K c : ℝ) * localSupNorm K n x
      _ ≤ (normalizedAbsoluteValue K c : ℝ) *
            (((normalizedAbsoluteValue K c : ℝ))⁻¹ * localSupNorm K n (c • x)) :=
          mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = localSupNorm K n (c • x) := mul_inv_cancel_left₀ hc_pos.ne' _

@[simp] theorem localSupNorm_fin_zero (x : Fin 0 → K) : localSupNorm K 0 x = 0 := by
  simp [localSupNorm]

@[simp] theorem localSupNorm_fin_one (x : Fin 1 → K) :
    localSupNorm K 1 x = (normalizedAbsoluteValue K (x 0) : ℝ) := by
  rw [localSupNorm_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton,
    coe_nnreal_normalizedAbsoluteValue]

/-- Continuity of the supremum norm `localSupNorm K n` on $K^n$. -/
theorem continuous_localSupNorm (n : ℕ) : Continuous (localSupNorm K n) := by
  have hcoord : Continuous (fun a : K ↦ (normalizedAbsoluteValue K a : ℝ≥0)) := by
    have hreal : Continuous (fun a : K ↦ (normalizedAbsoluteValue K a : ℝ)) := by
      let _ := normalizedNormedField K
      have hc : @Continuous K ℝ (normalizedNormedFieldTopology K) _ norm := continuous_norm
      rwa [normalizedNormedField_topology_eq K] at hc
    exact (continuous_real_toNNReal.comp hreal).congr fun a ↦ by
      dsimp only [Function.comp_apply]; rw [← coe_nnreal_normalizedAbsoluteValue, Real.toNNReal_coe]
  have hsup : ∀ s : Finset (Fin n),
      Continuous (fun x : Fin n → K ↦
        s.sup fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ≥0)) := by
    intro s; classical
    refine Finset.induction_on s (by simpa using continuous_const) fun i t _ iht ↦ ?_
    simp_rw [Finset.sup_insert]; exact (hcoord.comp (continuous_apply i)).max iht
  exact NNReal.continuous_coe.comp (hsup Finset.univ)

/-- Every nonzero vector $x \in K^n \setminus \{0\}$ has supremum norm in $q^{\mathbb{Z}}$. -/
theorem exists_int_localSupNorm_eq_zpow {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    ∃ m : ℤ, localSupNorm K n x = (Nat.card 𝓀[K] : ℝ) ^ m := by
  have hpos : 0 < localSupNorm K n x := localSupNorm_pos_iff.mpr hx
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [localSupNorm_def, hempty] at hpos; simp at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun j : Fin n ↦ (normalizedAbsoluteValue K (x j) : ℝ≥0))
  have hval : localSupNorm K n x = (normalizedAbsoluteValue K (x i) : ℝ) := by
    rw [localSupNorm_def, hi, coe_nnreal_normalizedAbsoluteValue]
  have hxi : x i ≠ 0 := fun h0 ↦ by
    rw [hval, h0, map_zero, NNRat.cast_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨-(normalizedValuation K (Units.mk0 (x i) hxi)).toAdd, ?_⟩
  rw [hval, normalizedAbsoluteValue_apply_ne_zero (x i) hxi]; push_cast; rfl
end SupNorm

/-! ### Product Haar Measure, Ultrametric Closed Balls, and Spheres -/

section BallsAndSpheres
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The closed ultrametric ball $B_N(K^n) = \{x \in K^n \mid \lVert x \rVert_{K^n} \le q^N\}$. -/
def localClosedBall (n : ℕ) (N : ℤ) : Set (Fin n → K) :=
  {x : Fin n → K | localSupNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N}

theorem localClosedBall_def (n : ℕ) (N : ℤ) :
    localClosedBall K n N = {x : Fin n → K | localSupNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N} := rfl

/-- The ultrametric sphere $S_N(K^n) = \{x \in K^n \mid \lVert x \rVert_{K^n} = q^N\}$. -/
def localSphere (n : ℕ) (N : ℤ) : Set (Fin n → K) :=
  {x : Fin n → K | localSupNorm K n x = (Nat.card 𝓀[K] : ℝ) ^ N}

theorem localSphere_def (n : ℕ) (N : ℤ) :
    localSphere K n N = {x : Fin n → K | localSupNorm K n x = (Nat.card 𝓀[K] : ℝ) ^ N} := rfl

variable {K}
@[simp, grind =] theorem mem_localClosedBall_iff {n : ℕ} {N : ℤ} {x : Fin n → K} :
    x ∈ localClosedBall K n N ↔ localSupNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N := Iff.rfl

@[simp, grind =] theorem mem_localSphere_iff {n : ℕ} {N : ℤ} {x : Fin n → K} :
    x ∈ localSphere K n N ↔ localSupNorm K n x = (Nat.card 𝓀[K] : ℝ) ^ N := Iff.rfl

/-- Identification $B_N(K^n) = (\varpi^{-N}\mathcal{O}_K)^n$. -/
theorem localClosedBall_eq_localLatticeBox (n : ℕ) (N : ℤ) :
    localClosedBall K n N = (localLatticeBox K n (-N) : Set (Fin n → K)) := by
  have hcast : (((Nat.card 𝓀[K] : ℚ≥0) ^ N : ℚ≥0) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ N := by
    push_cast; rfl
  ext x; rw [mem_localClosedBall_iff, localSupNorm_le_iff (by positivity), SetLike.mem_coe,
    mem_localLatticeBox_iff]
  exact forall_congr' fun i ↦ by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, ← hcast, NNRat.cast_le]

private lemma localClosedBall_eq_pi_valuationBall (n : ℕ) (N : ℤ) :
    localClosedBall K n N = Set.univ.pi fun _ : Fin n ↦ valuationBall K (-N) := by
  ext x; simp [localClosedBall_eq_localLatticeBox]

/-- In dimension $1$, $B_N(K^1) = \{x \mid x_0 \in B_K(-N)\}$. -/
theorem localClosedBall_fin_one_eq (N : ℤ) :
    localClosedBall K 1 N = (fun x : Fin 1 → K ↦ x 0) ⁻¹' valuationBall K (-N) := by
  ext x; simp [localClosedBall_eq_localLatticeBox, Fin.forall_fin_one]

/-- Membership in $B_N(K^1)$ is equivalent to membership of the unique coordinate in $B_K(-N)$. -/
theorem mem_localClosedBall_fin_one_iff {N : ℤ} {x : Fin 1 → K} :
    x ∈ localClosedBall K 1 N ↔ x 0 ∈ valuationBall K (-N) := by
  rw [localClosedBall_fin_one_eq]; rfl

/-- Every closed ultrametric ball $B_N(K^n)$ is open in $K^n$. -/
theorem isOpen_localClosedBall (n : ℕ) (N : ℤ) : IsOpen (localClosedBall K n N) := by
  rw [localClosedBall_eq_localLatticeBox]; exact isOpen_localLatticeBox n (-N)

/-- Every closed ultrametric ball $B_N(K^n)$ is compact in $K^n$. -/
theorem isCompact_localClosedBall (n : ℕ) (N : ℤ) : IsCompact (localClosedBall K n N) := by
  rw [localClosedBall_eq_localLatticeBox]; exact isCompact_localLatticeBox n (-N)

/-- Every closed ultrametric ball $B_N(K^n)$ is closed in $K^n$. -/
theorem isClosed_localClosedBall (n : ℕ) (N : ℤ) : IsClosed (localClosedBall K n N) :=
  (isCompact_localClosedBall n N).isClosed

/-- Every closed ultrametric ball $B_N(K^n)$ is measurable. -/
theorem measurableSet_localClosedBall [MeasurableSpace K] [OpensMeasurableSpace K]
    (n : ℕ) (N : ℤ) : MeasurableSet (localClosedBall K n N) :=
  (isOpen_localClosedBall n N).measurableSet

/-- Zero belongs to every closed ultrametric ball $B_N(K^n)$. -/
theorem zero_mem_localClosedBall (n : ℕ) (N : ℤ) : (0 : Fin n → K) ∈ localClosedBall K n N := by
  rw [localClosedBall_eq_localLatticeBox]; exact (localLatticeBox K n (-N)).zero_mem

/-- Ultrametric additive closure of $B_N(K^n)$. -/
theorem add_mem_localClosedBall {n : ℕ} {N : ℤ} {x y : Fin n → K}
    (hx : x ∈ localClosedBall K n N) (hy : y ∈ localClosedBall K n N) :
    x + y ∈ localClosedBall K n N := by
  rw [localClosedBall_eq_localLatticeBox] at hx hy ⊢; exact (localLatticeBox K n (-N)).add_mem hx hy

/-- Closure of $B_N(K^n)$ under negation. -/
theorem neg_mem_localClosedBall {n : ℕ} {N : ℤ} {x : Fin n → K}
    (hx : x ∈ localClosedBall K n N) : -x ∈ localClosedBall K n N := by
  rw [localClosedBall_eq_localLatticeBox] at hx ⊢; exact (localLatticeBox K n (-N)).neg_mem hx

/-- Closure of $B_N(K^n)$ under subtraction. -/
theorem sub_mem_localClosedBall {n : ℕ} {N : ℤ} {x y : Fin n → K}
    (hx : x ∈ localClosedBall K n N) (hy : y ∈ localClosedBall K n N) :
    x - y ∈ localClosedBall K n N := by
  rw [localClosedBall_eq_localLatticeBox] at hx hy ⊢; exact (localLatticeBox K n (-N)).sub_mem hx hy

/-- Monotonicity of $B_N(K^n)$ in the radius exponent $N \in \mathbb{Z}$. -/
theorem localClosedBall_monotone (n : ℕ) : Monotone (localClosedBall K n) := fun _ _ hMN _ hx ↦ by
  rw [localClosedBall_eq_localLatticeBox] at hx ⊢
  exact localLatticeBox_antitone n (neg_le_neg hMN) hx

/-- Annular characterization $S_N(K^n) = B_N(K^n) \setminus B_{N - 1}(K^n)$. -/
theorem localSphere_eq_diff (n : ℕ) (N : ℤ) :
    localSphere K n N = localClosedBall K n N \ localClosedBall K n (N - 1) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  ext x; rw [mem_localSphere_iff, Set.mem_sdiff, mem_localClosedBall_iff, mem_localClosedBall_iff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [(zpow_pos hq0 _).ne, (zpow_pos hq0 _).le]
  · obtain ⟨m, hm⟩ := exists_int_localSupNorm_eq_zpow hx
    rw [hm, zpow_right_inj₀ hq0 hq1.ne', zpow_le_zpow_iff_right₀ hq1, zpow_le_zpow_iff_right₀ hq1]
    omega

/-- Every ultrametric sphere $S_N(K^n)$ is open in $K^n$. -/
theorem isOpen_localSphere (n : ℕ) (N : ℤ) : IsOpen (localSphere K n N) := by
  rw [localSphere_eq_diff]
  exact (isOpen_localClosedBall n N).sdiff (isClosed_localClosedBall n (N - 1))

/-- Every ultrametric sphere $S_N(K^n)$ is compact in $K^n$. -/
theorem isCompact_localSphere (n : ℕ) (N : ℤ) : IsCompact (localSphere K n N) := by
  rw [localSphere_eq_diff]
  exact (isCompact_localClosedBall n N).diff (isOpen_localClosedBall n (N - 1))

/-- Every ultrametric sphere $S_N(K^n)$ is measurable. -/
theorem measurableSet_localSphere [MeasurableSpace K] [OpensMeasurableSpace K]
    (n : ℕ) (N : ℤ) : MeasurableSet (localSphere K n N) :=
  (isOpen_localSphere n N).measurableSet

/-- Distinct ultrametric spheres $S_M(K^n)$ and $S_N(K^n)$ are disjoint. -/
theorem pairwiseDisjoint_localSphere (n : ℕ) :
    Pairwise (Function.onFun Disjoint (localSphere K n)) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  intro M N hMN; change Disjoint (localSphere K n M) (localSphere K n N); rw [Set.disjoint_left]
  exact fun _ hxM hxN ↦ hMN ((zpow_right_inj₀ hq0 hq1.ne').mp (hxM.symm.trans hxN))

/-- Shell decomposition $K^n \setminus B_N(K^n) = \bigcup_{k = 0}^\infty S_{N + 1 + k}(K^n)$. -/
theorem compl_localClosedBall_eq_iUnion_localSphere (n : ℕ) (N : ℤ) :
    (localClosedBall K n N)ᶜ = ⋃ k : ℕ, localSphere K n (N + 1 + (k : ℤ)) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  ext x; rw [mem_compl_iff, mem_localClosedBall_iff, not_le, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl; rw [localSupNorm_zero] at hx; exact not_lt_of_ge (zpow_pos hq0 N).le hx
    obtain ⟨m, hm⟩ := exists_int_localSupNorm_eq_zpow hx0
    rw [hm, zpow_lt_zpow_iff_right₀ hq1] at hx
    exact ⟨(m - (N + 1)).toNat, by
      rw [mem_localSphere_iff, hm, show N + 1 + ((m - (N + 1)).toNat : ℤ) = m by omega]⟩
  · rw [mem_localSphere_iff.mp hk, zpow_lt_zpow_iff_right₀ hq1]; omega

private lemma isLocallyConstant_indicator_localClosedBall (n : ℕ) (N : ℤ) :
    IsLocallyConstant ((localClosedBall K n N).indicator fun _ : Fin n → K ↦ (1 : ℝ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro y
  by_cases hy : y ∈ localClosedBall K n N
  · filter_upwards [(isOpen_localClosedBall n N).mem_nhds hy] with z hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy]
  · filter_upwards [(isClosed_localClosedBall n N).isOpen_compl.mem_nhds hy] with z hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hy]

private lemma norm_indicator_localClosedBall_le_one (n : ℕ) (N : ℤ) (y : Fin n → K) :
    ‖((localClosedBall K n N).indicator fun _ : Fin n → K ↦ (1 : ℝ)) y‖ ≤ 1 := by
  by_cases hy : y ∈ localClosedBall K n N
  · rw [Set.indicator_of_mem hy]; norm_num
  · rw [Set.indicator_of_notMem hy]; norm_num
end BallsAndSpheres

section ProductHaarAndVolumes
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- The normalized product additive Haar measure $\mu_{K^n} = \mu_K^{\otimes n}$ on $K^n$. -/
noncomputable def localVecAddHaar (n : ℕ) : Measure (Fin n → K) :=
  Measure.pi fun _ : Fin n ↦ localAddHaar K

theorem localVecAddHaar_def (n : ℕ) :
    localVecAddHaar K n = Measure.pi fun _ : Fin n ↦ localAddHaar K := rfl

/-- `localVecAddHaar K n` is an additive Haar measure on $K^n$. -/
instance instIsAddHaarMeasureLocalVecAddHaar (n : ℕ) : IsAddHaarMeasure (localVecAddHaar K n) :=
  Measure.pi.isAddHaarMeasure _

/-- `localVecAddHaar K n` is $\sigma$-finite on $K^n$. -/
instance instSigmaFiniteLocalVecAddHaar (n : ℕ) : SigmaFinite (localVecAddHaar K n) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin n ↦ localAddHaar K))

/-- `localAddHaar K` is invariant under negation $x \mapsto -x$. -/
scoped instance instIsNegInvariantLocalAddHaar : IsNegInvariant (localAddHaar K) where
  neg_eq_self := by
    ext s hs
    rw [Measure.neg_def, Measure.map_apply continuous_neg.measurable hs,
      show Neg.neg ⁻¹' s = (-1 : K) • s by ext x; simp,
      addHaar_smul_of_isNonarchimedeanLocalField (localAddHaar K) (-1) s,
      normalizedAbsoluteValue_neg, map_one]
    change (((1 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) * localAddHaar K s = localAddHaar K s
    rw [NNRat.cast_one, ENNReal.coe_one, one_mul]

/-- `localVecAddHaar K n` is invariant under negation $x \mapsto -x$. -/
instance instIsNegInvariantLocalVecAddHaar (n : ℕ) : IsNegInvariant (localVecAddHaar K n) :=
  Measure.pi.isNegInvariant _

variable {K}
/-- Reflection $y \mapsto x - y$ preserves `localVecAddHaar K n`. -/
theorem measurePreserving_sub_left_localVecAddHaar {n : ℕ} (x : Fin n → K) :
    MeasurePreserving (fun y : Fin n → K ↦ x - y) (localVecAddHaar K n) (localVecAddHaar K n) := by
  rw [show (fun y : Fin n → K ↦ x - y) = (fun z ↦ x + z) ∘ Neg.neg by ext y; simp [sub_eq_add_neg]]
  exact (measurePreserving_add_left (localVecAddHaar K n) x).comp
    (measurePreserving_neg (localVecAddHaar K n))

/-- Coordinate evaluation `(Fin 1 → K) ≃ᵐ K` is measure-preserving. -/
theorem measurePreserving_funUnique_localVecAddHaar :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) K)
      (localVecAddHaar K 1) (localAddHaar K) :=
  MeasureTheory.measurePreserving_funUnique (localAddHaar K) (Fin 1)

/-- **Exact Haar volume of a closed ball in $K^n$:** $\mu_{K^n}(B_N(K^n)) = (q^N)^n$. -/
@[simp, grind =] theorem localVecAddHaar_localClosedBall (n : ℕ) (N : ℤ) :
    localVecAddHaar K n (localClosedBall K n N) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ N) ^ n := by
  rw [localVecAddHaar_def, localClosedBall_eq_pi_valuationBall, Measure.pi_pi]
  simp [localAddHaar_valuationBall]

/-- **Exact real Haar volume of a closed ball in $K^n$:** $\mu_{K^n}(B_N(K^n)) = q^{n N}$. -/
@[simp, grind =] theorem measureReal_localVecAddHaar_localClosedBall (n : ℕ) (N : ℤ) :
    (localVecAddHaar K n).real (localClosedBall K n N) =
      (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) := by
  have hcoe : (Nat.card 𝓀[K] : ℝ≥0∞) ^ N = (((Nat.card 𝓀[K] : ℝ≥0) ^ N : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]
  rw [Measure.real, localVecAddHaar_localClosedBall, hcoe, ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_zpow, NNReal.coe_natCast, ← zpow_natCast, ← zpow_mul, mul_comm]

/-- **Exact real Haar volume of an ultrametric sphere:**
$\mu_{K^n}(S_N(K^n)) = (1 - q^{-n})\,q^{n N}$. -/
theorem measureReal_localVecAddHaar_localSphere (n : ℕ) (N : ℤ) :
    (localVecAddHaar K n).real (localSphere K n N) =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [localSphere_eq_diff,
    measureReal_sdiff (localClosedBall_monotone n (by omega))
      (measurableSet_localClosedBall n (N - 1))
      (isCompact_localClosedBall n N).measure_lt_top.ne,
    measureReal_localVecAddHaar_localClosedBall, measureReal_localVecAddHaar_localClosedBall]
  have hsplit : (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (N - 1)) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ)) * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  rw [hsplit]; ring

/-- For $n \ge 1$, every ultrametric sphere $S_N(K^n)$ has strictly positive real Haar volume. -/
theorem measureReal_localVecAddHaar_localSphere_pos {n : ℕ} (hn : 1 ≤ n) (N : ℤ) :
    0 < (localVecAddHaar K n).real (localSphere K n N) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  rw [measureReal_localVecAddHaar_localSphere]
  exact mul_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega)))
    (zpow_pos (zero_lt_one.trans hq1) _)

/-! ### Exterior Power Integral and Divergence Sharpness -/

private lemma setIntegral_inv_rpow_localSphere_shift (n : ℕ) (α : ℝ) (N : ℤ) (k : ℕ) :
    ∫ y in localSphere K n (N + 1 + (k : ℤ)),
      ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) =
      ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-((N : ℝ) + 1) * α)) *
        (((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k) := by
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  set m : ℤ := N + 1 + (k : ℤ)
  have hcongr : EqOn (fun y : Fin n → K ↦ ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹)
      (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ m) ^ ((n : ℝ) + α))⁻¹) (localSphere K n m) :=
    fun y hy ↦ by dsimp only; rw [mem_localSphere_iff.mp hy]
  rw [setIntegral_congr_fun (measurableSet_localSphere n m) hcongr, setIntegral_const,
    measureReal_localVecAddHaar_localSphere, smul_eq_mul, mul_assoc, mul_assoc]
  congr 1
  rw [← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) m, ← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le,
    ← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) ((n : ℤ) * m), mul_comm, ← Real.rpow_add hq0,
    ← Real.rpow_natCast ((Nat.card 𝓀[K] : ℝ) ^ (-α)) k, ← Real.rpow_mul hq0.le,
    ← Real.rpow_add hq0]
  congr 1; push_cast [m]; ring

/-- **Integrability of the exterior power kernel on $K^n \setminus B_N(K^n)$** for $\alpha > 0$. -/
theorem integrableOn_inv_rpow_localClosedBall_compl {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IntegrableOn (fun y : Fin n → K ↦ ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹)
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  rw [compl_localClosedBall_eq_iUnion_localSphere n N]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
  · refine (integrableOn_const
      (C := (((Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ))) ^ ((n : ℝ) + α))⁻¹)
      (hs := (isCompact_localSphere n _).measure_lt_top.ne)).congr_fun
      (fun y hy ↦ ?_) (measurableSet_localSphere n _)
    dsimp only; rw [mem_localSphere_iff.mp hy]
  · simp_rw [norm_inv_rpow_eq_self, setIntegral_inv_rpow_localSphere_shift]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hα))).mul_left _

/-- **Closed-form exterior power integral on $K^n \setminus B_N(K^n)$** for $\alpha > 0$:
$\int_{\lVert y \rVert_{K^n} > q^N} \lVert y \rVert_{K^n}^{-(n + \alpha)}\, d\mu_{K^n}(y)
  = \frac{1 - q^{-n}}{q^\alpha - 1}\, q^{-N \alpha}$. -/
theorem setIntegral_inv_rpow_localClosedBall_compl {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ∫ y in (localClosedBall K n N)ᶜ, ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹
        ∂(localVecAddHaar K n) =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  have hint := integrableOn_inv_rpow_localClosedBall_compl (K := K) (n := n) hα N
  rw [compl_localClosedBall_eq_iUnion_localSphere n N] at hint ⊢
  rw [integral_iUnion (fun k : ℕ ↦ measurableSet_localSphere n (N + 1 + (k : ℤ)))
    (fun _ _ hij ↦ pairwiseDisjoint_localSphere n (by omega)) hint]
  simp_rw [setIntegral_inv_rpow_localSphere_shift, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hα))]
  have hqα_ne : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hq1 hα)).ne'
  have hq_neg_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hα))).ne'
  have hsplit : (Nat.card 𝓀[K] : ℝ) ^ (-((N : ℝ) + 1) * α) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) * (Nat.card 𝓀[K] : ℝ) ^ (-α) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hgeom : (Nat.card 𝓀[K] : ℝ) ^ (-α) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹ =
      ((Nat.card 𝓀[K] : ℝ) ^ α - 1)⁻¹ := by
    have hmul : (Nat.card 𝓀[K] : ℝ) ^ α * (Nat.card 𝓀[K] : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
    field_simp [hqα_ne, hq_neg_ne]; linear_combination hmul
  rw [hsplit]
  calc ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) *
        ((Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) * (Nat.card 𝓀[K] : ℝ) ^ (-α))) *
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹
    _ = (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) *
        ((Nat.card 𝓀[K] : ℝ) ^ (-α) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by ring
    _ = (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by rw [hgeom, div_eq_mul_inv]

/-- **One-dimensional exterior power integrability on $K \setminus B_K(-N)$** for $\alpha > 0$. -/
theorem integrableOn_inv_rpow_valuationBall_compl {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IntegrableOn (fun y : K ↦ (((normalizedAbsoluteValue K y : ℝ)) ^ (α + 1))⁻¹)
      (valuationBall K (-N))ᶜ (localAddHaar K) := by
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre : e ⁻¹' (valuationBall K (-N))ᶜ = (localClosedBall K 1 N)ᶜ := by
    ext x; simp [e, localClosedBall_fin_one_eq]
  rw [← (measurePreserving_funUnique_localVecAddHaar (K := K)).integrableOn_comp_preimage
    e.measurableEmbedding, hpre]
  refine (integrableOn_inv_rpow_localClosedBall_compl (K := K) (n := 1) hα N).congr_fun
    (fun x _ ↦ by simp [add_comm]) (measurableSet_localClosedBall 1 N).compl

/-- **One-dimensional exterior power integral on $K \setminus B_K(-N)$** for $\alpha > 0$:
$\int_{\lvert y \rvert_K > q^N} \lvert y \rvert_K^{-(\alpha + 1)}\, d\mu_K(y)
  = \frac{q - 1}{q(q^\alpha - 1)}\, q^{-N \alpha}$. -/
theorem setIntegral_inv_rpow_valuationBall_compl {α : ℝ} (hα : 0 < α) (N : ℤ) :
    ∫ y in (valuationBall K (-N))ᶜ, (((normalizedAbsoluteValue K y : ℝ)) ^ (α + 1))⁻¹
        ∂(localAddHaar K) =
      ((Nat.card 𝓀[K] : ℝ) - 1) /
        ((Nat.card 𝓀[K] : ℝ) * ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre : e ⁻¹' (valuationBall K (-N))ᶜ = (localClosedBall K 1 N)ᶜ := by
    ext x; simp [e, localClosedBall_fin_one_eq]
  rw [← measurePreserving_funUnique_localVecAddHaar.map_eq,
    setIntegral_map_equiv e _ (valuationBall K (-N))ᶜ, hpre]
  have hcongr : EqOn
      (fun x : Fin 1 → K ↦ (((normalizedAbsoluteValue K (e x) : ℝ)) ^ (α + 1))⁻¹)
      (fun x : Fin 1 → K ↦ ((localSupNorm K 1 x) ^ (((1 : ℕ) : ℝ) + α))⁻¹)
      (localClosedBall K 1 N)ᶜ := fun x _ ↦ by
    dsimp only [e]; rw [localSupNorm_fin_one, Nat.cast_one, add_comm α 1]; rfl
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N).compl hcongr,
    setIntegral_inv_rpow_localClosedBall_compl hα N]
  congr 1
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_ne : (Nat.card 𝓀[K] : ℝ) ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqα_ne : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hq1 hα)).ne'
  simp only [Nat.cast_one, zpow_neg_one]; field_simp [hq_ne, hqα_ne]

/-- **Sharpness of $\alpha > 0$:** when $n \ge 1$ and $\alpha \le 0$,
$y \mapsto \lVert y \rVert_{K^n}^{-(n + \alpha)}$ is not integrable on $(B_N(K^n))^c$. -/
theorem not_integrableOn_inv_rpow_localClosedBall_compl_of_nonpos {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ≤ 0) (N : ℤ) :
    ¬ IntegrableOn (fun y : Fin n → K ↦ ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹)
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  intro hint
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  rw [compl_localClosedBall_eq_iUnion_localSphere n N] at hint
  have hsum := (hasSum_integral_iUnion (fun k : ℕ ↦ measurableSet_localSphere n (N + 1 + (k : ℤ)))
    (fun _ _ hij ↦ pairwiseDisjoint_localSphere n (by omega)) hint).summable
  set C : ℝ := (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) *
    (Nat.card 𝓀[K] : ℝ) ^ (-((N : ℝ) + 1) * α)
  have hC_pos : 0 < C :=
    mul_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega))) (Real.rpow_pos_of_pos hq0 _)
  obtain ⟨k, hk⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hC_pos)).exists
  have hge : C ≤ ∫ y in localSphere K n (N + 1 + (k : ℤ)),
      ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) := by
    rw [setIntegral_inv_rpow_localSphere_shift]
    exact le_mul_of_one_le_right hC_pos.le
      (one_le_pow₀ (Real.one_le_rpow hq1.le (neg_nonneg.mpr hα)))
  linarith
end ProductHaarAndVolumes

/-! ### Rank-Zero Additive Characters, Dot Pairing, and Ball Character Integral -/

section DotProduct
variable {K : Type*} [CommRing K] {n : ℕ}

/-- The standard coordinate dot pairing $x \cdot \xi = \sum_{i = 1}^n x_i \xi_i$ on $K^n$. -/
def localDotProduct (x ξ : Fin n → K) : K := ∑ i : Fin n, x i * ξ i

theorem localDotProduct_def (x ξ : Fin n → K) : localDotProduct x ξ = ∑ i : Fin n, x i * ξ i := rfl

/-- Symmetry of `localDotProduct`. -/
theorem localDotProduct_comm (x ξ : Fin n → K) : localDotProduct x ξ = localDotProduct ξ x := by
  simp_rw [localDotProduct_def, mul_comm]

@[simp, grind =] theorem localDotProduct_zero_left (ξ : Fin n → K) : localDotProduct 0 ξ = 0 := by
  simp [localDotProduct]

@[simp, grind =] theorem localDotProduct_zero_right (x : Fin n → K) : localDotProduct x 0 = 0 := by
  simp [localDotProduct]

/-- Left additivity of `localDotProduct`. -/
theorem localDotProduct_add_left (x y ξ : Fin n → K) :
    localDotProduct (x + y) ξ = localDotProduct x ξ + localDotProduct y ξ := by
  simp [localDotProduct, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `localDotProduct`. -/
theorem localDotProduct_add_right (x ξ η : Fin n → K) :
    localDotProduct x (ξ + η) = localDotProduct x ξ + localDotProduct x η := by
  simp [localDotProduct, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem localDotProduct_neg_left (x ξ : Fin n → K) :
    localDotProduct (-x) ξ = -localDotProduct x ξ := by
  simp [localDotProduct, Finset.sum_neg_distrib]

@[simp, grind =] theorem localDotProduct_neg_right (x ξ : Fin n → K) :
    localDotProduct x (-ξ) = -localDotProduct x ξ := by
  simp [localDotProduct, Finset.sum_neg_distrib]

/-- Left subtractivity of `localDotProduct`. -/
theorem localDotProduct_sub_left (x y ξ : Fin n → K) :
    localDotProduct (x - y) ξ = localDotProduct x ξ - localDotProduct y ξ := by
  simp [sub_eq_add_neg, localDotProduct_add_left]

/-- Right subtractivity of `localDotProduct`. -/
theorem localDotProduct_sub_right (x ξ η : Fin n → K) :
    localDotProduct x (ξ - η) = localDotProduct x ξ - localDotProduct x η := by
  simp [sub_eq_add_neg, localDotProduct_add_right]

/-- Left scalar linearity of `localDotProduct`. -/
theorem localDotProduct_smul_left (c : K) (x ξ : Fin n → K) :
    localDotProduct (c • x) ξ = c * localDotProduct x ξ := by
  simp [localDotProduct, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `localDotProduct`. -/
theorem localDotProduct_smul_right (c : K) (x ξ : Fin n → K) :
    localDotProduct x (c • ξ) = c * localDotProduct x ξ := by
  simp_rw [localDotProduct_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

@[simp] theorem localDotProduct_single_left [DecidableEq (Fin n)] (i : Fin n) (a : K)
    (ξ : Fin n → K) : localDotProduct (Pi.single i a) ξ = a * ξ i := by
  rw [localDotProduct_def, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

@[simp] theorem localDotProduct_fin_one (x ξ : Fin 1 → K) : localDotProduct x ξ = x 0 * ξ 0 := by
  simp [localDotProduct]
end DotProduct

section RankZeroAddChar
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A smooth unitary additive character $\chi : K \to \mathbb{C}^\times$ has **rank zero**
(conductor zero) if $\chi\rvert_{\mathcal{O}_K} \equiv 1$ and $\chi(x_0) \ne 1$ for some $x_0 \in K$
with $\lvert x_0 \rvert_K = q$. -/
def IsRankZeroAddChar (χ : AddChar K ℂ) : Prop :=
  IsSmoothUnitaryAddChar χ ∧ (∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
    ∃ x₀ : K, (normalizedAbsoluteValue K x₀ : ℝ) = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1

theorem isRankZeroAddChar_def (χ : AddChar K ℂ) :
    IsRankZeroAddChar K χ =
      (IsSmoothUnitaryAddChar χ ∧ (∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
        ∃ x₀ : K, (normalizedAbsoluteValue K x₀ : ℝ) = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1) := rfl

variable {K}
@[simp, grind =] theorem isRankZeroAddChar_iff {χ : AddChar K ℂ} :
    IsRankZeroAddChar K χ ↔
      IsSmoothUnitaryAddChar χ ∧ (∀ x ∈ (𝒪[K] : Set K), χ x = 1) ∧
        ∃ x₀ : K, (normalizedAbsoluteValue K x₀ : ℝ) = Nat.card 𝓀[K] ∧ χ x₀ ≠ 1 := Iff.rfl

/-- Every rank-zero additive character is a smooth nontrivial unitary character. -/
theorem IsRankZeroAddChar.isSmoothUnitaryAddChar {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) : IsSmoothUnitaryAddChar χ := hχ.1

/-- Conductor-$0$ characterization: trivial on `valuationBall K 0` and nontrivial on
`valuationBall K (-1)`. -/
theorem IsRankZeroAddChar.conductor_zero {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) :
    (∀ x ∈ valuationBall K 0, χ x = 1) ∧ ∃ x₀ ∈ valuationBall K (-1), χ x₀ ≠ 1 := by
  refine ⟨fun x hx ↦ hχ.2.1 x (valuationBall_zero (K := K) ▸ hx), ?_⟩
  rcases hχ.2.2 with ⟨x₀, hx₀_abs, hx₀_ne⟩; refine ⟨x₀, ?_, hx₀_ne⟩
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one]
  exact (show (normalizedAbsoluteValue K x₀ : ℚ≥0) = Nat.card 𝓀[K] by exact_mod_cast hx₀_abs).le

variable (K) in
/-- **Unconditional existence of a rank-zero smooth unitary additive character** on every
nonarchimedean local field $K$. -/
theorem exists_isRankZeroAddChar : ∃ χ : AddChar K ℂ, IsRankZeroAddChar K χ := by
  let H : AddSubgroup K := valuationBallAddSubgroup K 0
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  let x₀ : K := ((ϖ⁻¹ : Kˣ) : K)
  have hx₀_abs : (normalizedAbsoluteValue K x₀ : ℝ) = Nat.card 𝓀[K] := by
    have hq : normalizedAbsoluteValue K x₀ = (Nat.card 𝓀[K] : ℚ≥0) := by
      rw [show x₀ = ((ϖ⁻¹ : Kˣ) : K) from rfl, normalizedAbsoluteValue_coe, map_inv, hϖ,
        ← ofAdd_neg, toAdd_ofAdd, neg_neg, zpow_one]
    exact_mod_cast hq
  have hx₀_notMem : x₀ ∉ H := by
    rw [mem_valuationBallAddSubgroup_iff, valuationBall_zero, SetLike.mem_coe,
      mem_integer_iff_normalizedAbsoluteValue_le_one]
    intro hle
    have hleR : (normalizedAbsoluteValue K x₀ : ℝ) ≤ 1 := by exact_mod_cast hle
    have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    linarith
  have hq₀_ne : (QuotientAddGroup.mk x₀ : K ⧸ H) ≠ 0 :=
    fun h0 ↦ hx₀_notMem ((QuotientAddGroup.eq_zero_iff x₀).mp h0)
  obtain ⟨φ, hφ_ne⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq₀_ne
  let ratToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
      (Rat.castHom ℝ).toAddMonoidHom (by rintro _ ⟨m, rfl⟩; exact ⟨m, by simp⟩)
  have hratToReal_inj : Function.Injective ratToReal := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (QuotientAddGroup.mk ((r : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0 at hz
    rw [AddCircle.coe_eq_zero_iff] at hz ⊢
    rcases hz with ⟨m, hm⟩; exact ⟨m, Rat.cast_injective (α := ℝ) (by simpa using hm)⟩
  let ψ : K →+ AddCircle (1 : ℝ) := ratToReal.comp (φ.comp (QuotientAddGroup.mk' H))
  let χ : AddChar K ℂ :=
    { toFun := fun x ↦ (AddCircle.toCircle (ψ x) : ℂ)
      map_zero_eq_one' := by simp [ψ]
      map_add_eq_mul' := fun x y ↦ by
        simp only [map_add, AddCircle.toCircle_add]; exact Circle.coe_mul _ _ }
  have hχ_triv (x : K) (hx : x ∈ (𝒪[K] : Set K)) : χ x = 1 := by
    have hxH : x ∈ H := by rwa [mem_valuationBallAddSubgroup_iff, valuationBall_zero]
    have hmk : (QuotientAddGroup.mk' H) x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hxH
    have hψx : ψ x = 0 := by
      change ratToReal (φ ((QuotientAddGroup.mk' H) x)) = 0; rw [hmk, map_zero, map_zero]
    simp [χ, hψx]
  have hχ_lc : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      ((Valuation.isOpen_integer (v := valuation K)).mem_nhds
        (by simp : x - x ∈ (𝒪[K] : Set K)))] with y hy
    rw [(sub_add_cancel y x).symm, AddChar.map_add_eq_mul, hχ_triv (y - x) hy, one_mul]
  have hχ_x₀ : χ x₀ ≠ 1 := fun h1 ↦ by
    have htc : AddCircle.toCircle (ψ x₀) = 1 := Subtype.ext h1
    rw [← AddCircle.toCircle_zero (T := (1 : ℝ))] at htc
    exact hφ_ne (hratToReal_inj ((AddCircle.injective_toCircle one_ne_zero htc).trans
      (map_zero ratToReal).symm))
  exact ⟨χ, ⟨⟨hχ_lc.continuous, fun _ ↦ Circle.norm_coe _, x₀, hχ_x₀⟩, hχ_triv,
    x₀, hx₀_abs, hχ_x₀⟩⟩

/-- Ultrametric bound $\lvert x \cdot \xi \rvert_K \le \lVert x \rVert_{K^n}
\lVert \xi \rVert_{K^n}$ on $K^n$. -/
theorem normalizedAbsoluteValue_localDotProduct_le {n : ℕ} (x ξ : Fin n → K) :
    (normalizedAbsoluteValue K (localDotProduct x ξ) : ℝ) ≤
      localSupNorm K n x * localSupNorm K n ξ := by
  have hbound : ∀ s : Finset (Fin n),
      (normalizedAbsoluteValue K (∑ i ∈ s, x i * ξ i) : ℝ) ≤
        localSupNorm K n x * localSupNorm K n ξ := by
    intro s; classical
    refine Finset.induction_on s
      (by simp [mul_nonneg (localSupNorm_nonneg x) (localSupNorm_nonneg ξ)]) fun i t _ iht ↦ ?_
    rw [Finset.sum_insert ‹i ∉ t›]
    have hna : (normalizedAbsoluteValue K (x i * ξ i + ∑ j ∈ t, x j * ξ j) : ℝ) ≤
        max (normalizedAbsoluteValue K (x i * ξ i) : ℝ)
          (normalizedAbsoluteValue K (∑ j ∈ t, x j * ξ j) : ℝ) := by
      exact_mod_cast isNonarchimedean_normalizedAbsoluteValue _ _
    refine hna.trans (max_le ?_ iht); rw [map_mul, NNRat.cast_mul]
    exact mul_le_mul (le_localSupNorm_apply x i) (le_localSupNorm_apply ξ i)
      (by positivity) (localSupNorm_nonneg x)
  exact hbound Finset.univ

/-- Continuity of `x ↦ localDotProduct x ξ` on $K^n$. -/
theorem continuous_localDotProduct_left {n : ℕ} (ξ : Fin n → K) :
    Continuous (fun x : Fin n → K ↦ localDotProduct x ξ) := by unfold localDotProduct; fun_prop

/-- Continuity of `ξ ↦ localDotProduct x ξ` on $K^n$. -/
theorem continuous_localDotProduct_right {n : ℕ} (x : Fin n → K) :
    Continuous (fun ξ : Fin n → K ↦ localDotProduct x ξ) := by unfold localDotProduct; fun_prop

section BallCharacterIntegral
variable [MeasurableSpace K] [BorelSpace K]

/-- **Exact ball character integral on $K^n$:** for rank-zero $\chi$, $N \in \mathbb{Z}$, and
$\xi \in K^n$, $\int_{B_N(K^n)} \chi(x \cdot \xi)\, d\mu_{K^n}(x)$ equals $q^{n N}$ when
$\lVert \xi \rVert_{K^n} \le q^{-N}$ and $0$ otherwise. -/
theorem setIntegral_localClosedBall_addChar {n : ℕ} {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (N : ℤ) (ξ : Fin n → K) :
    ∫ x in localClosedBall K n N, χ (localDotProduct x ξ) ∂(localVecAddHaar K n) =
      if localSupNorm K n ξ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N) then
        ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ)
      else 0 := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  split_ifs with hξ
  · have htriv : EqOn (fun x : Fin n → K ↦ χ (localDotProduct x ξ)) (fun _ ↦ 1)
        (localClosedBall K n N) := fun x hx ↦ by
      refine hχ.2.1 _ ?_; rw [SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hle : (normalizedAbsoluteValue K (localDotProduct x ξ) : ℝ) ≤ 1 :=
        (normalizedAbsoluteValue_localDotProduct_le x ξ).trans <|
          (mul_le_mul (mem_localClosedBall_iff.mp hx) hξ (localSupNorm_nonneg ξ)
            (zpow_pos hq0 N).le).trans_eq (by rw [← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero])
      exact_mod_cast hle
    rw [setIntegral_congr_fun (measurableSet_localClosedBall n N) htriv, setIntegral_const,
      measureReal_localVecAddHaar_localClosedBall, Complex.real_smul, mul_one]
    push_cast; rfl
  · push Not at hξ
    have hnotall := mt (localSupNorm_le_iff (zpow_pos hq0 (-N)).le).mpr (not_le.mpr hξ)
    push Not at hnotall; rcases hnotall with ⟨i, hi⟩
    have hξi_ne : ξ i ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, NNRat.cast_zero] at hi; exact not_lt_of_ge (zpow_pos hq0 (-N)).le hi
    have hξi_val : (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) ≤ (normalizedAbsoluteValue K (ξ i) : ℝ) := by
      have habs := normalizedAbsoluteValue_apply_ne_zero (ξ i) hξi_ne
      have habsR : (normalizedAbsoluteValue K (ξ i) : ℝ) =
          (Nat.card 𝓀[K] : ℝ) ^ (-(normalizedValuation K (Units.mk0 (ξ i) hξi_ne)).toAdd) := by
        rw [habs]; push_cast; rfl
      rw [habsR] at hi ⊢; rw [zpow_lt_zpow_iff_right₀ hq1] at hi
      exact (zpow_le_zpow_iff_right₀ hq1).mpr (by omega)
    rcases hχ.2.2 with ⟨x₀, hx₀_abs, hx₀_ne⟩; classical
    let v : Fin n → K := Pi.single i (x₀ * (ξ i)⁻¹)
    have hv_mem : v ∈ localClosedBall K n N := by
      rw [mem_localClosedBall_iff, localSupNorm_le_iff (zpow_pos hq0 N).le]; intro j
      by_cases hji : j = i
      · subst hji
        simp only [v, Pi.single_eq_same, map_mul, map_inv₀, NNRat.cast_mul, NNRat.cast_inv, hx₀_abs]
        rw [← div_eq_mul_inv, div_le_iff₀ ((zpow_pos hq0 _).trans_le hξi_val)]
        calc (Nat.card 𝓀[K] : ℝ)
          _ = (Nat.card 𝓀[K] : ℝ) ^ N * (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) := by
              rw [← zpow_add₀ hq0.ne', show N + (-N + 1) = 1 by omega, zpow_one]
          _ ≤ (Nat.card 𝓀[K] : ℝ) ^ N * (normalizedAbsoluteValue K (ξ j) : ℝ) :=
              mul_le_mul_of_nonneg_left hξi_val (zpow_pos hq0 N).le
      · simp [v, Pi.single_eq_of_ne hji, (zpow_pos hq0 N).le]
    have hv_dot : localDotProduct v ξ = x₀ := by simp [v, mul_assoc, inv_mul_cancel₀ hξi_ne]
    set B := localClosedBall K n N
    let g : (Fin n → K) → ℂ := B.indicator fun x ↦ χ (localDotProduct x ξ)
    have hshift_pt (x : Fin n → K) : g (x + v) = χ x₀ * g x := by
      have hmem_iff : x + v ∈ B ↔ x ∈ B :=
        ⟨fun hxv ↦ by have h := sub_mem_localClosedBall hxv hv_mem; rwa [add_sub_cancel_right] at h,
          fun hx ↦ add_mem_localClosedBall hx hv_mem⟩
      dsimp only [g]; by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx,
          localDotProduct_add_left, AddChar.map_add_eq_mul, hv_dot, mul_comm]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx, mul_zero]
    have hshift : ∫ x, g x ∂(localVecAddHaar K n) = χ x₀ * ∫ x, g x ∂(localVecAddHaar K n) := by
      calc ∫ x, g x ∂(localVecAddHaar K n)
        _ = ∫ x, g (x + v) ∂(localVecAddHaar K n) := (integral_add_right_eq_self g v).symm
        _ = χ x₀ * ∫ x, g x ∂(localVecAddHaar K n) := by
            simp_rw [hshift_pt]; exact integral_const_mul _ _
    rw [← integral_indicator (measurableSet_localClosedBall n N)]
    have hzero : (1 - χ x₀) * ∫ x, g x ∂(localVecAddHaar K n) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hx₀_ne.symm)

/-- Ball character integral on $K^n$ when $\lVert \xi \rVert_{K^n} \le q^{-N}$. -/
theorem setIntegral_localClosedBall_addChar_of_le {n : ℕ} {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {N : ℤ} {ξ : Fin n → K}
    (hξ : localSupNorm K n ξ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N)) :
    ∫ x in localClosedBall K n N, χ (localDotProduct x ξ) ∂(localVecAddHaar K n) =
      ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) := by
  rw [setIntegral_localClosedBall_addChar hχ N ξ]; split_ifs; rfl

/-- Vanishing of the ball character integral on $K^n$ when $\lVert \xi \rVert_{K^n} > q^{-N}$. -/
theorem setIntegral_localClosedBall_addChar_of_gt {n : ℕ} {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {N : ℤ} {ξ : Fin n → K}
    (hξ : (Nat.card 𝓀[K] : ℝ) ^ (-N) < localSupNorm K n ξ) :
    ∫ x in localClosedBall K n N, χ (localDotProduct x ξ) ∂(localVecAddHaar K n) = 0 := by
  rw [setIntegral_localClosedBall_addChar hχ N ξ]; split_ifs with h
  · exact (not_lt_of_ge h hξ).elim
  · rfl

/-- **One-dimensional ball character integral on $K$:** for rank-zero $\chi$, $N \in \mathbb{Z}$,
and $a \in K$, $\int_{\lvert x \rvert_K \le q^N} \chi(a x)\, d\mu_K(x)$ equals $q^N$ when
$\lvert a \rvert_K \le q^{-N}$ and $0$ otherwise. -/
theorem setIntegral_valuationBall_addChar {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (N : ℤ) (a : K) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) =
      if (normalizedAbsoluteValue K a : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N) then
        ((Nat.card 𝓀[K] : ℝ) ^ N : ℂ)
      else 0 := by
  let e : (Fin 1 → K) ≃ᵐ K := MeasurableEquiv.funUnique (Fin 1) K
  have hpre : e ⁻¹' valuationBall K (-N) = localClosedBall K 1 N :=
    (localClosedBall_fin_one_eq N).symm
  rw [← measurePreserving_funUnique_localVecAddHaar.map_eq,
    setIntegral_map_equiv e _ (valuationBall K (-N)), hpre]
  have hcongr : EqOn (fun x : Fin 1 → K ↦ χ (a * e x))
      (fun x : Fin 1 → K ↦ χ (localDotProduct x (fun _ ↦ a))) (localClosedBall K 1 N) :=
    fun x _ ↦ by dsimp only; simp [e, mul_comm]
  rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 N) hcongr,
    setIntegral_localClosedBall_addChar hχ N (fun _ ↦ a), localSupNorm_fin_one]; simp

/-- One-dimensional ball character integral when $\lvert a \rvert_K \le q^{-N}$. -/
theorem setIntegral_valuationBall_addChar_of_le {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {N : ℤ} {a : K}
    (ha : (normalizedAbsoluteValue K a : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-N)) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) = ((Nat.card 𝓀[K] : ℝ) ^ N : ℂ) := by
  rw [setIntegral_valuationBall_addChar hχ N a]; split_ifs; rfl

/-- One-dimensional ball character integral when $\lvert a \rvert_K \ge q^{-N + 1}$. -/
theorem setIntegral_valuationBall_addChar_of_ge {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {N : ℤ} {a : K}
    (ha : (Nat.card 𝓀[K] : ℝ) ^ (-N + 1) ≤ (normalizedAbsoluteValue K a : ℝ)) :
    ∫ x in valuationBall K (-N), χ (a * x) ∂(localAddHaar K) = 0 := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hlt := (zpow_lt_zpow_right₀ hq1 (by omega : -N < -N + 1)).trans_le ha
  rw [setIntegral_valuationBall_addChar hχ N a]; split_ifs with h
  · exact (not_lt_of_ge h hlt).elim
  · rfl
end BallCharacterIntegral
end RankZeroAddChar

/-! ### Vladimirov--Taibleson Constant and Fractional Differentiation Operator -/

section VladimirovConst
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Vladimirov--Taibleson constant $c_{n, \alpha} = \frac{q^\alpha - 1}{1 - q^{-\alpha - n}}$. -/
noncomputable def vladimirovConst (n : ℕ) (α : ℝ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))

theorem vladimirovConst_def (n : ℕ) (α : ℝ) :
    vladimirovConst K n α =
      ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) := rfl

/-- For $\alpha > 0$, the Vladimirov--Taibleson constant $c_{n, \alpha}$ is strictly positive. -/
theorem vladimirovConst_pos (n : ℕ) {α : ℝ} (hα : 0 < α) : 0 < vladimirovConst K n α := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  rw [vladimirovConst_def]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow hq1 hα))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1
      (by linarith [Nat.cast_nonneg (α := ℝ) n])))

/-- For $\alpha > 0$, `vladimirovConst K n α ≠ 0`. -/
theorem vladimirovConst_ne_zero (n : ℕ) {α : ℝ} (hα : 0 < α) : vladimirovConst K n α ≠ 0 :=
  (vladimirovConst_pos K n hα).ne'

/-- Cancellation identity multiplying `vladimirovConst K n α` by $(1 - q^{-n}) / (q^\alpha - 1)$. -/
theorem vladimirovConst_mul_div (n : ℕ) {α : ℝ} (hα : 0 < α) :
    vladimirovConst K n α *
        ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hnum_ne : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hq1 hα)).ne'
  rw [vladimirovConst_def]; field_simp [hnum_ne]
end VladimirovConst

section VladimirovOperator
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- Product of `vladimirovConst K n α` with the exterior power integral on
$K^n \setminus B_N(K^n)$ for $\alpha > 0$. -/
theorem vladimirovConst_mul_exterior (n : ℕ) {α : ℝ} (hα : 0 < α) (N : ℤ) :
    vladimirovConst K n α *
        (∫ y in (localClosedBall K n N)ᶜ, ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹
          ∂(localVecAddHaar K n)) =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  rw [setIntegral_inv_rpow_localClosedBall_compl hα N, ← mul_assoc, vladimirovConst_mul_div K n hα]

/-- One-dimensional product $c_{1, \alpha} \int_{\lvert y \rvert_K > q^N}
\lvert y \rvert_K^{-(\alpha + 1)}\, d\mu_K(y)$ for $\alpha > 0$. -/
theorem vladimirovConst_one_mul_exterior {α : ℝ} (hα : 0 < α) (N : ℤ) :
    vladimirovConst K 1 α *
        (∫ y in (valuationBall K (-N))ᶜ, (((normalizedAbsoluteValue K y : ℝ)) ^ (α + 1))⁻¹
          ∂(localAddHaar K)) =
      ((Nat.card 𝓀[K] : ℝ) - 1) / ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_ne : (Nat.card 𝓀[K] : ℝ) ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqα_ne : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hq1 hα)).ne'
  have hden_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))).ne'
  rw [setIntegral_inv_rpow_valuationBall_compl hα N, vladimirovConst_def]
  simp only [Nat.cast_one]; field_simp [hq_ne, hqα_ne, hden_ne]

/-- The real-valued Vladimirov--Taibleson operator $D^{\alpha, n}$ on $K^n$. -/
noncomputable def vladimirovOp (n : ℕ) (α : ℝ) (u : (Fin n → K) → ℝ) (x : Fin n → K) : ℝ :=
  vladimirovConst K n α *
    ∫ y, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ∂(localVecAddHaar K n)

theorem vladimirovOp_def (n : ℕ) (α : ℝ) (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    vladimirovOp K n α u x = vladimirovConst K n α *
      ∫ y, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ∂(localVecAddHaar K n) := rfl

/-- The complex-valued Vladimirov--Taibleson operator $D^{\alpha, n}$ on $K^n$. -/
noncomputable def vladimirovOpComplex (n : ℕ) (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  (vladimirovConst K n α : ℂ) *
    ∫ y, (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) ∂(localVecAddHaar K n)

theorem vladimirovOpComplex_def (n : ℕ) (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovOpComplex K n α u x = (vladimirovConst K n α : ℂ) *
      ∫ y, (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
        ∂(localVecAddHaar K n) := rfl

variable {K}
/-- Compatibility between `vladimirovOpComplex` and `vladimirovOp` along $\mathbb{R} \hookrightarrow
\mathbb{C}$. -/
theorem vladimirovOpComplex_ofReal {n : ℕ} (α : ℝ) (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    vladimirovOpComplex K n α (fun y ↦ (u y : ℂ)) x = (vladimirovOp K n α u x : ℂ) := by
  rw [vladimirovOpComplex_def, vladimirovOp_def, Complex.ofReal_mul]; congr 1
  have hcast (y : Fin n → K) :
      ((u x : ℂ) - (u y : ℂ)) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) =
        Complex.ofRealLI ((u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) := by
    simp only [Complex.ofRealLI_apply]; push_cast; rfl
  simp_rw [hcast]
  exact Complex.ofRealLI.integral_comp_comm _

private lemma integrableOn_inv_rpow_subLeft_compl {n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin n → K) (N : ℤ) (C : ℝ) :
    IntegrableOn (fun y : Fin n → K ↦ C * ((localSupNorm K n (x - y)) ^ ((n : ℝ) + α))⁻¹)
      ((fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
  have he_mp : MeasurePreserving e (localVecAddHaar K n) (localVecAddHaar K n) :=
    measurePreserving_sub_left_localVecAddHaar x
  change IntegrableOn ((fun z : Fin n → K ↦ C * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹) ∘ e)
    (e ⁻¹' (localClosedBall K n N)ᶜ) (localVecAddHaar K n)
  rw [he_mp.integrableOn_comp_preimage e.measurableEmbedding]
  exact (integrableOn_inv_rpow_localClosedBall_compl hα N).const_mul C

private lemma integrable_smul_inv_rpow_of_eventuallyEq_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → E} (hu_meas : AEStronglyMeasurable u (localVecAddHaar K n))
    (hu_bdd : ∃ M : ℝ, ∀ y : Fin n → K, ‖u y‖ ≤ M) {x : Fin n → K}
    (hu_loc : u =ᶠ[𝓝 x] fun _ ↦ u x) :
    Integrable (fun y : Fin n → K ↦
      ((localSupNorm K n (x - y)) ^ ((n : ℝ) + α))⁻¹ • (u x - u y)) (localVecAddHaar K n) := by
  rcases hu_bdd with ⟨M, hM⟩
  have hcont : Continuous (fun z : Fin n → K ↦ x - z) := continuous_const.sub continuous_id
  have hnhds0 : (fun z : Fin n → K ↦ x - z) ⁻¹' {y | u y = u x} ∈ 𝓝 (0 : Fin n → K) := by
    refine (hcont.continuousAt (x := (0 : Fin n → K))).preimage_mem_nhds ?_
    rw [sub_zero]; exact Filter.eventually_iff.mp hu_loc
  obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hnhds0
  set Bx : Set (Fin n → K) := (fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n (-m)
  have hBx_meas : MeasurableSet Bx :=
    (measurableSet_localClosedBall n (-m)).preimage hcont.measurable
  rw [← integrableOn_univ, ← Set.union_compl_self Bx, integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun y hy ↦ ?_) hBx_meas, ?_⟩
  · have hz : x - y ∈ localLatticeBox K n m := by
      rwa [← SetLike.mem_coe, ← neg_neg m, ← localClosedBall_eq_localLatticeBox]
    have hy_eq : u y = u x := by simpa [sub_sub_cancel] using hm hz
    simp [hy_eq]
  · have hker_meas : Measurable (fun y : Fin n → K ↦
        ((localSupNorm K n (x - y)) ^ ((n : ℝ) + α))⁻¹) :=
      (((continuous_localSupNorm n).comp hcont).measurable.pow_const _).inv
    refine (integrableOn_inv_rpow_subLeft_compl hα x (-m) (2 * M)).mono'
      (hker_meas.aestronglyMeasurable.smul (aestronglyMeasurable_const.sub hu_meas)).restrict ?_
    filter_upwards with y; rw [norm_smul, norm_inv_rpow_eq_self, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (u x) (u y), hM x, hM y])
      (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))

/-- **Pointwise integrability of the real Vladimirov--Taibleson integrand** for $\alpha > 0$. -/
theorem integrable_vladimirovIntegrand_of_eventuallyEq_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℝ} (hu_meas : AEStronglyMeasurable u (localVecAddHaar K n))
    (hu_bdd : ∃ M : ℝ, ∀ y : Fin n → K, ‖u y‖ ≤ M) {x : Fin n → K}
    (hu_loc : u =ᶠ[𝓝 x] fun _ ↦ u x) :
    Integrable (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n) := by
  simpa [div_eq_inv_mul] using
    integrable_smul_inv_rpow_of_eventuallyEq_bounded hα hu_meas hu_bdd hu_loc

/-- **Pointwise integrability of the complex Vladimirov--Taibleson integrand** for $\alpha > 0$. -/
theorem integrable_vladimirovIntegrandComplex_of_eventuallyEq_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu_meas : AEStronglyMeasurable u (localVecAddHaar K n))
    (hu_bdd : ∃ M : ℝ, ∀ y : Fin n → K, ‖u y‖ ≤ M) {x : Fin n → K}
    (hu_loc : u =ᶠ[𝓝 x] fun _ ↦ u x) :
    Integrable (fun y : Fin n → K ↦
      (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) := by
  refine (integrable_smul_inv_rpow_of_eventuallyEq_bounded hα hu_meas hu_bdd hu_loc).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Pointwise integrability for bounded locally constant $u : K^n \to \mathbb{R}$ ($\alpha > 0$). -/
theorem integrable_vladimirovIntegrand_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ M : ℝ, ∀ y : Fin n → K, ‖u y‖ ≤ M) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n) :=
  integrable_vladimirovIntegrand_of_eventuallyEq_bounded hα hu.continuous.aestronglyMeasurable
    hu_bdd (hu.eventually_eq x)

/-- Pointwise integrability for bounded locally constant $u : K^n \to \mathbb{C}$ ($\alpha > 0$). -/
theorem integrable_vladimirovIntegrandComplex_of_isLocallyConstant_bounded {n : ℕ} {α : ℝ}
    (hα : 0 < α) {u : (Fin n → K) → ℂ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ M : ℝ, ∀ y : Fin n → K, ‖u y‖ ≤ M) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
      (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) :=
  integrable_vladimirovIntegrandComplex_of_eventuallyEq_bounded hα
    hu.continuous.aestronglyMeasurable hu_bdd (hu.eventually_eq x)

/-- Pointwise integrability for Bruhat--Schwartz $u \in \mathcal{D}(K^n)$ when $\alpha > 0$. -/
theorem integrable_vladimirovIntegrandComplex_of_mem_localSchwartz {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
      (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) := by
  obtain ⟨M, hM⟩ := (hu.2.image hu.1.continuous.norm).bddAbove
  refine integrable_vladimirovIntegrandComplex_of_isLocallyConstant_bounded hα hu.1
    ⟨max M 0, fun y ↦ ?_⟩ x
  by_cases hy : y ∈ tsupport u
  · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _

/-- Uniform $L^\infty$ bound for `vladimirovOp` on functions bounded by $M$ and constant on cosets
of $B_N(K^n)$. -/
theorem norm_vladimirovOp_le_of_uniform_locallyConstant {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℝ} (hu_meas : AEStronglyMeasurable u (localVecAddHaar K n))
    {M : ℝ} (hM : ∀ y : Fin n → K, ‖u y‖ ≤ M)
    {N : ℤ} (hN : ∀ x z : Fin n → K, z ∈ localClosedBall K n N → u (x + z) = u x)
    (x : Fin n → K) :
    ‖vladimirovOp K n α u x‖ ≤ 2 * M * ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) /
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) * (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α)) := by
  have hc_pos : 0 < vladimirovConst K n α := vladimirovConst_pos K n hα
  set Bx : Set (Fin n → K) := (fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n N
  have hBx_meas : MeasurableSet Bx :=
    (measurableSet_localClosedBall n N).preimage (continuous_const.sub continuous_id).measurable
  have hy_eq_of_mem {y : Fin n → K} (hy : y ∈ Bx) : u y = u x := by
    have hneg : y - x ∈ localClosedBall K n N := by
      simpa [neg_sub] using neg_mem_localClosedBall (show x - y ∈ localClosedBall K n N from hy)
    simpa [add_sub_cancel] using hN x (y - x) hneg
  have hint_all := integrable_vladimirovIntegrand_of_eventuallyEq_bounded hα hu_meas ⟨M, hM⟩ <| by
    filter_upwards [((isOpen_localClosedBall n N).preimage
      (continuous_const.sub continuous_id)).mem_nhds
      (by change x - x ∈ localClosedBall K n N; rw [sub_self]; exact zero_mem_localClosedBall n N)]
      with y hy using hy_eq_of_mem hy
  have hsplit_int : ∫ y, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
        ∂(localVecAddHaar K n) =
      ∫ y in Bxᶜ, (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
        ∂(localVecAddHaar K n) := by
    have h0 : EqOn (fun y : Fin n → K ↦
        (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) 0 Bx :=
      fun y hy ↦ by dsimp only; simp [hy_eq_of_mem hy]
    rw [← setIntegral_univ, ← Set.union_compl_self Bx,
      setIntegral_union disjoint_compl_right hBx_meas.compl hint_all.integrableOn
        hint_all.integrableOn, setIntegral_congr_fun hBx_meas h0]; simp
  let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
  let fDom : (Fin n → K) → ℝ := fun z ↦ (2 * M) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹
  have heval : ∫ y in Bxᶜ, fDom (e y) ∂(localVecAddHaar K n) =
      (2 * M) * ∫ z in (localClosedBall K n N)ᶜ,
        ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) := by
    have hBx_compl : Bxᶜ = e ⁻¹' (localClosedBall K n N)ᶜ := rfl
    have he_map : Measure.map e (localVecAddHaar K n) = localVecAddHaar K n :=
      (measurePreserving_sub_left_localVecAddHaar x).map_eq
    rw [hBx_compl, ← setIntegral_map_equiv e fDom (localClosedBall K n N)ᶜ, he_map]
    exact integral_const_mul _ _
  have hdom : ∫ y in Bxᶜ, ‖(u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)‖
        ∂(localVecAddHaar K n) ≤
      (2 * M) * ∫ z in (localClosedBall K n N)ᶜ,
        ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂(localVecAddHaar K n) := by
    rw [← heval]
    refine setIntegral_mono_on hint_all.norm.integrableOn
      (integrableOn_inv_rpow_subLeft_compl hα x N (2 * M)) hBx_meas.compl fun y _ ↦ ?_
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg _) _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (u x) (u y), hM x, hM y])
      (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))
  rw [vladimirovOp_def, norm_mul, Real.norm_of_nonneg hc_pos.le, hsplit_int]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hdom)
    hc_pos.le).trans_eq ?_
  rw [← vladimirovConst_mul_exterior K n hα N]; ring

@[simp] theorem vladimirovOp_const {n : ℕ} (α : ℝ) (c : ℝ) (x : Fin n → K) :
    vladimirovOp K n α (fun _ ↦ c) x = 0 := by simp [vladimirovOp]

@[simp] theorem vladimirovOpComplex_const {n : ℕ} (α : ℝ) (c : ℂ) (x : Fin n → K) :
    vladimirovOpComplex K n α (fun _ ↦ c) x = 0 := by simp [vladimirovOpComplex]

/-- Scalar homogeneity of `vladimirovOp`. -/
theorem vladimirovOp_smul {n : ℕ} (α : ℝ) (c : ℝ) (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    vladimirovOp K n α (c • u) x = c * vladimirovOp K n α u x := by
  rw [vladimirovOp_def, vladimirovOp_def]
  have hpt (y : Fin n → K) : ((c • u) x - (c • u) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) =
      c * ((u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hpt]; rw [integral_const_mul]; ring

/-- Complex-scalar homogeneity of `vladimirovOpComplex`. -/
theorem vladimirovOpComplex_smul {n : ℕ} (α : ℝ) (c : ℂ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovOpComplex K n α (c • u) x = c * vladimirovOpComplex K n α u x := by
  rw [vladimirovOpComplex_def, vladimirovOpComplex_def]
  have hpt (y : Fin n → K) :
      ((c • u) x - (c • u) y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) =
        c * ((u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hpt]; rw [integral_const_mul]; ring

/-- Negation commutes with `vladimirovOp`. -/
theorem vladimirovOp_neg {n : ℕ} (α : ℝ) (u : (Fin n → K) → ℝ) (x : Fin n → K) :
    vladimirovOp K n α (-u) x = -vladimirovOp K n α u x := by
  simpa using vladimirovOp_smul α (-1 : ℝ) u x

/-- Pointwise additivity of `vladimirovOp` under integrability at $x$. -/
theorem vladimirovOp_add {n : ℕ} {α : ℝ} {u v : (Fin n → K) → ℝ} {x : Fin n → K}
    (hu : Integrable (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n))
    (hv : Integrable (fun y : Fin n → K ↦
      (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n)) :
    vladimirovOp K n α (u + v) x = vladimirovOp K n α u x + vladimirovOp K n α v x := by
  rw [vladimirovOp_def, vladimirovOp_def, vladimirovOp_def]
  have hpt (y : Fin n → K) : ((u + v) x - (u + v) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) =
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) +
        (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) := by
    simp only [Pi.add_apply]; ring
  simp_rw [hpt]; rw [integral_add hu hv, mul_add]

/-- Pointwise additivity of `vladimirovOpComplex` under integrability at $x$. -/
theorem vladimirovOpComplex_add {n : ℕ} {α : ℝ} {u v : (Fin n → K) → ℂ} {x : Fin n → K}
    (hu : Integrable (fun y : Fin n → K ↦
      (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) (localVecAddHaar K n))
    (hv : Integrable (fun y : Fin n → K ↦
      (v x - v y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n)) :
    vladimirovOpComplex K n α (u + v) x =
      vladimirovOpComplex K n α u x + vladimirovOpComplex K n α v x := by
  rw [vladimirovOpComplex_def, vladimirovOpComplex_def, vladimirovOpComplex_def]
  have hpt (y : Fin n → K) :
      ((u + v) x - (u + v) y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) =
        (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) +
          (v x - v y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) := by
    simp only [Pi.add_apply]; ring
  simp_rw [hpt]; rw [integral_add hu hv, mul_add]

/-- Pointwise subtractivity of `vladimirovOp` under integrability at $x$. -/
theorem vladimirovOp_sub {n : ℕ} {α : ℝ} {u v : (Fin n → K) → ℝ} {x : Fin n → K}
    (hu : Integrable (fun y : Fin n → K ↦
      (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n))
    (hv : Integrable (fun y : Fin n → K ↦
      (v x - v y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n)) :
    vladimirovOp K n α (u - v) x = vladimirovOp K n α u x - vladimirovOp K n α v x := by
  have hnv : Integrable (fun y : Fin n → K ↦
      ((-v) x - (-v) y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) (localVecAddHaar K n) :=
    hv.neg.congr (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply]; ring)
  rw [sub_eq_add_neg, vladimirovOp_add hu hnv, vladimirovOp_neg, sub_eq_add_neg]

/-- Pointwise subtractivity of `vladimirovOpComplex` under integrability at $x$. -/
theorem vladimirovOpComplex_sub {n : ℕ} {α : ℝ} {u v : (Fin n → K) → ℂ} {x : Fin n → K}
    (hu : Integrable (fun y : Fin n → K ↦
      (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) (localVecAddHaar K n))
    (hv : Integrable (fun y : Fin n → K ↦
      (v x - v y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n)) :
    vladimirovOpComplex K n α (u - v) x =
      vladimirovOpComplex K n α u x - vladimirovOpComplex K n α v x := by
  have hnv : Integrable (fun y : Fin n → K ↦
      ((-v) x - (-v) y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) :=
    hv.neg.congr (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.neg_apply]; ring)
  have hneg : vladimirovOpComplex K n α (-v) x = -vladimirovOpComplex K n α v x := by
    simpa using vladimirovOpComplex_smul α (-1 : ℂ) v x
  rw [sub_eq_add_neg, vladimirovOpComplex_add hu hnv, hneg, sub_eq_add_neg]

/-- **Translation equivariance of `vladimirovOp`.** -/
theorem vladimirovOp_translate {n : ℕ} (α : ℝ) (u : (Fin n → K) → ℝ) (h x : Fin n → K) :
    vladimirovOp K n α (fun y ↦ u (y + h)) x = vladimirovOp K n α u (x + h) := by
  rw [vladimirovOp_def, vladimirovOp_def]; congr 1
  let g : (Fin n → K) → ℝ := fun z ↦
    (u (x + h) - u z) / (localSupNorm K n ((x + h) - z)) ^ ((n : ℝ) + α)
  have hpt (y : Fin n → K) :
      (u (x + h) - u (y + h)) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) = g (y + h) := by
    dsimp only [g]; rw [add_sub_add_right_eq_sub]
  simp_rw [hpt]; exact integral_add_right_eq_self g h

/-- **Translation equivariance of `vladimirovOpComplex`.** -/
theorem vladimirovOpComplex_translate {n : ℕ} (α : ℝ) (u : (Fin n → K) → ℂ) (h x : Fin n → K) :
    vladimirovOpComplex K n α (fun y ↦ u (y + h)) x = vladimirovOpComplex K n α u (x + h) := by
  rw [vladimirovOpComplex_def, vladimirovOpComplex_def]; congr 1
  let g : (Fin n → K) → ℂ := fun z ↦
    (u (x + h) - u z) / (((localSupNorm K n ((x + h) - z)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
  have hpt (y : Fin n → K) :
      (u (x + h) - u (y + h)) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ) =
        g (y + h) := by dsimp only [g]; rw [add_sub_add_right_eq_sub]
  simp_rw [hpt]; exact integral_add_right_eq_self g h

/-- Evaluation of `vladimirovOp` on $\mathbf{1}_{B_N(K^n)}$ inside $B_N(K^n)$ for $\alpha > 0$. -/
theorem vladimirovOp_indicator_localClosedBall_of_mem {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {x : Fin n → K} (hx : x ∈ localClosedBall K n N) :
    vladimirovOp K n α ((localClosedBall K n N).indicator fun _ ↦ (1 : ℝ)) x =
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(N : ℝ) * α) := by
  set B := localClosedBall K n N
  have hint := integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα
    (isLocallyConstant_indicator_localClosedBall n N)
    ⟨1, norm_indicator_localClosedBall_le_one n N⟩ x
  rw [vladimirovOp_def, ← setIntegral_univ, ← Set.union_compl_self B,
    setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n N).compl
      hint.integrableOn hint.integrableOn]
  have hzero : EqOn (fun y : Fin n → K ↦
      ((B.indicator fun _ ↦ (1 : ℝ)) x - (B.indicator fun _ ↦ (1 : ℝ)) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) 0 B :=
    fun y hy ↦ by dsimp only; simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  have hcompl : EqOn (fun y : Fin n → K ↦
      ((B.indicator fun _ ↦ (1 : ℝ)) x - (B.indicator fun _ ↦ (1 : ℝ)) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (fun y : Fin n → K ↦ ((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹) Bᶜ := fun y hy ↦ by
    dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero, one_div,
      localSupNorm_sub_eq_right_of_lt ((mem_localClosedBall_iff.mp hx).trans_lt (not_le.mp hy))]
  rw [setIntegral_congr_fun (measurableSet_localClosedBall n N) hzero,
    setIntegral_congr_fun (measurableSet_localClosedBall n N).compl hcompl]
  simp [vladimirovConst_mul_exterior K n hα N]

/-- Evaluation of `vladimirovOp` on $\mathbf{1}_{B_N(K^n)}$ outside $B_N(K^n)$ for $\alpha > 0$. -/
theorem vladimirovOp_indicator_localClosedBall_of_notMem {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {x : Fin n → K} (hx : x ∉ localClosedBall K n N) :
    vladimirovOp K n α ((localClosedBall K n N).indicator fun _ ↦ (1 : ℝ)) x =
      -(vladimirovConst K n α * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) /
        (localSupNorm K n x) ^ ((n : ℝ) + α)) := by
  set B := localClosedBall K n N
  have hint := integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα
    (isLocallyConstant_indicator_localClosedBall n N)
    ⟨1, norm_indicator_localClosedBall_le_one n N⟩ x
  rw [vladimirovOp_def, ← setIntegral_univ, ← Set.union_compl_self B,
    setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n N).compl
      hint.integrableOn hint.integrableOn]
  have hball : EqOn (fun y : Fin n → K ↦
      ((B.indicator fun _ ↦ (1 : ℝ)) x - (B.indicator fun _ ↦ (1 : ℝ)) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (fun _ : Fin n → K ↦ -((localSupNorm K n x) ^ ((n : ℝ) + α))⁻¹) B := fun y hy ↦ by
    dsimp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, zero_sub,
      localSupNorm_sub_eq_left_of_lt ((mem_localClosedBall_iff.mp hy).trans_lt (not_le.mp hx)),
      neg_div, one_div]
  have hcompl : EqOn (fun y : Fin n → K ↦
      ((B.indicator fun _ ↦ (1 : ℝ)) x - (B.indicator fun _ ↦ (1 : ℝ)) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) 0 Bᶜ :=
    fun y hy ↦ by dsimp only; simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  rw [setIntegral_congr_fun (measurableSet_localClosedBall n N) hball, setIntegral_const,
    measureReal_localVecAddHaar_localClosedBall,
    setIntegral_congr_fun (measurableSet_localClosedBall n N).compl hcompl]
  simp only [Pi.zero_apply, integral_zero, add_zero, smul_eq_mul]; ring

private lemma setIntegral_prod_symm_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (α : ℝ) (u : (Fin n → K) → E)
    {s : Set (Fin n → K)} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ s, ((localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))⁻¹ • (u p.1 - u p.2)
      ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) = 0 := by
  let μ := localVecAddHaar K n
  let F : (Fin n → K) × (Fin n → K) → E := fun p ↦
    ((localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))⁻¹ • (u p.1 - u p.2)
  let e := MeasurableEquiv.prodComm (α := Fin n → K) (β := Fin n → K)
  have he_mp : MeasurePreserving e (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hpre : e ⁻¹' (s ×ˢ s) = s ×ˢ s := by
    ext ⟨x, y⟩; change (y ∈ s ∧ x ∈ s) ↔ (x ∈ s ∧ y ∈ s); exact and_comm
  have hanti (p : (Fin n → K) × (Fin n → K)) : F (e p) = -F p := by
    change ((localSupNorm K n (p.2 - p.1)) ^ ((n : ℝ) + α))⁻¹ • (u p.2 - u p.1) = _
    rw [localSupNorm_sub_comm p.2 p.1, ← neg_sub (u p.1) (u p.2), smul_neg]
  have hswap : ∫ p in s ×ˢ s, F p ∂(μ.prod μ) = -∫ p in s ×ˢ s, F p ∂(μ.prod μ) := by
    calc ∫ p in s ×ˢ s, F p ∂(μ.prod μ)
      _ = ∫ p in e ⁻¹' (s ×ˢ s), F (e p) ∂(μ.prod μ) := by
          rw [← setIntegral_map_equiv e F (s ×ˢ s), he_mp.map_eq]
      _ = ∫ p in s ×ˢ s, (-F p) ∂(μ.prod μ) := by
          rw [hpre]; exact setIntegral_congr_fun (hs.prod hs) fun p _ ↦ hanti p
      _ = -∫ p in s ×ˢ s, F p ∂(μ.prod μ) := integral_neg _
  have h2 : (2 : ℝ) • ∫ p in s ×ˢ s, F p ∂(μ.prod μ) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp hswap]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Symmetric ball cancellation for the Vladimirov--Taibleson difference kernel:** whenever
$(x, y) \mapsto (u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ is integrable on
$B_N(K^n) \times B_N(K^n)$, its iterated integral over $B_N(K^n) \times B_N(K^n)$ vanishes. -/
theorem setIntegral_prod_localClosedBall_vladimirov_eq_zero {n : ℕ} {α : ℝ}
    {u : (Fin n → K) → ℝ} {N : ℤ}
    (hInt : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    ∫ x in localClosedBall K n N,
      (∫ y in localClosedBall K n N,
        (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ∂(localVecAddHaar K n))
      ∂(localVecAddHaar K n) = 0 := by
  rw [← setIntegral_prod _ hInt]
  simpa [div_eq_inv_mul] using
    setIntegral_prod_symm_smul_eq_zero α u (measurableSet_localClosedBall n N)

/-- Complex version of symmetric ball cancellation on $B_N(K^n) \times B_N(K^n)$. -/
theorem setIntegral_prod_localClosedBall_vladimirovComplex_eq_zero {n : ℕ} {α : ℝ}
    {u : (Fin n → K) → ℂ} {N : ℤ}
    (hInt : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (((localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    ∫ x in localClosedBall K n N,
      (∫ y in localClosedBall K n N,
        (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
          ∂(localVecAddHaar K n))
      ∂(localVecAddHaar K n) = 0 := by
  rw [← setIntegral_prod _ hInt]
  have hcongr : EqOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (((localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (fun p : (Fin n → K) × (Fin n → K) ↦
        ((localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))⁻¹ • (u p.1 - u p.2))
      (localClosedBall K n N ×ˢ localClosedBall K n N) := fun p _ ↦ by
    dsimp only; rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [setIntegral_congr_fun ((measurableSet_localClosedBall n N).prod
    (measurableSet_localClosedBall n N)) hcongr]
  exact setIntegral_prod_symm_smul_eq_zero α u (measurableSet_localClosedBall n N)
end VladimirovOperator

end VladimirovTaibleson
