module

public import PaperLib.Probability.Queueing.FiniteBlockTridiagonal

/-!
# RG-Factorization and Stationary Distribution of Finite Block-Tridiagonal CTMCs

UL-type $RG$-factorization $Q = (I - R_U) U_D (I - G_L)$, quadratic matrix
equations for the $R$- and $G$-measure blocks, and the explicit level-by-level
matrix-geometric stationary distribution $\pi_{m+1} = \pi_m R_m$ of an
irreducible finite-level block-tridiagonal continuous-time Markov generator.

## Main declarations

* `ProbabilityTheory.blockTridiagGen_eq_rg_factorization`,
  `ProbabilityTheory.blockTridiagGen_eq_rg_factorization_of_isMarkovGenerator`.
* `ProbabilityTheory.rgR_quadratic_last`, `ProbabilityTheory.rgR_quadratic_eq`,
  `ProbabilityTheory.rgG_quadratic_last`, `ProbabilityTheory.rgG_quadratic_eq`.
* `ProbabilityTheory.rgCensoredVec`, `ProbabilityTheory.rgCensoredVec_spec`,
  `ProbabilityTheory.rgCensoredVec_pos`, `ProbabilityTheory.rgCensoredVec_vecMul`,
  `ProbabilityTheory.sum_rgCensoredVec`.
* `ProbabilityTheory.rgUnnormVec`, `ProbabilityTheory.rgUnnormVec_zero`,
  `ProbabilityTheory.rgUnnormVec_succ`, `ProbabilityTheory.rgUnnormVec_nonneg`,
  `ProbabilityTheory.rgUnnormVec_zero_pos`, `ProbabilityTheory.rgUnnormVec_vecMul`.
* `ProbabilityTheory.rgRegConst`, `ProbabilityTheory.rgRegConst_pos`.
* `ProbabilityTheory.rgStationaryVec`, `ProbabilityTheory.rgStationaryVec_zero`,
  `ProbabilityTheory.rgStationaryVec_succ`, `ProbabilityTheory.rgStationaryVec_nonneg`,
  `ProbabilityTheory.rgStationaryVec_vecMul`, `ProbabilityTheory.sum_rgStationaryVec`,
  `ProbabilityTheory.existsUnique_stationaryVec_blockTridiagGen`,
  `ProbabilityTheory.rgStationaryVec_pos`,
  `ProbabilityTheory.stationaryVec_eq_rgStationaryVec`.

## References

* Yan-Xia Chang, Quan-Lin Li, Qing Wang, Xing-Shuo Song, *Dynamic Practical Byzantine Fault
  Tolerance and Its Blockchain System: A Large-Scale Markov Modeling*, arXiv:2210.14003 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace ProbabilityTheory

universe u

section FactorizationAndQuadratic

variable {n : ℕ} {Φ : Fin (n + 1) → Type u}

private lemma sum_sigma_eq_one_level [∀ k, Fintype (Φ k)]
    {f : (k : Fin (n + 1)) × Φ k → ℝ} (k : Fin (n + 1))
    (hf : ∀ z, z.1 ≠ k → f z = 0) :
    ∑ z, f z = ∑ c : Φ k, f ⟨k, c⟩ := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · intro j _ hj; exact Finset.sum_eq_zero fun c _ ↦ hf ⟨j, c⟩ hj
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma sum_sigma_eq_two_levels [∀ k, Fintype (Φ k)]
    {f : (k : Fin (n + 1)) × Φ k → ℝ} {k₁ k₂ : Fin (n + 1)} (hk : k₁ ≠ k₂)
    (hf : ∀ z, z.1 ≠ k₁ → z.1 ≠ k₂ → f z = 0) :
    ∑ z, f z = (∑ c : Φ k₁, f ⟨k₁, c⟩) + ∑ c : Φ k₂, f ⟨k₂, c⟩ := by
  classical
  rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
  congr 1
  rw [Finset.sum_eq_single k₂]
  · intro j hj1 hj2
    exact Finset.sum_eq_zero fun c _ ↦ hf ⟨j, c⟩ (Finset.ne_of_mem_erase hj1) hj2
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩) h

private lemma sum_sigma_eq_three_levels [∀ k, Fintype (Φ k)]
    {f : (k : Fin (n + 1)) × Φ k → ℝ} {k₁ k₂ k₃ : Fin (n + 1)}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    (hf : ∀ z, z.1 ≠ k₁ → z.1 ≠ k₂ → z.1 ≠ k₃ → f z = 0) :
    ∑ z, f z = (∑ c : Φ k₁, f ⟨k₁, c⟩) + (∑ c : Φ k₂, f ⟨k₂, c⟩) + ∑ c : Φ k₃, f ⟨k₃, c⟩ := by
  classical
  rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ k₂⟩)]
  rw [Finset.sum_eq_single k₃]
  · ring
  · intro j hj2 hj3
    have hj1 : j ≠ k₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj2)
    exact Finset.sum_eq_zero fun c _ ↦ hf ⟨j, c⟩ hj1 (Finset.ne_of_mem_erase hj2) hj3
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm,
      Finset.mem_univ k₃⟩⟩) h

private lemma one_sub_rgUpperR_mul_rgDiagU_diag [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (j : Fin (n + 1)) (a b : Φ j) :
    (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨j, a⟩ ⟨j, b⟩ = rgU Q₁ Q₀ Q₂ j a b := by
  rw [Matrix.mul_apply, sum_sigma_eq_one_level j]
  · rw [Finset.sum_eq_single a]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq,
        rgUpperR_eq_zero Q₁ Q₀ Q₂ (x := ⟨j, a⟩) (y := ⟨j, a⟩) (by simp),
        sub_zero, one_mul, rgDiagU_diag]
    · intro c _ hca
      have hne : (⟨j, a⟩ : (k : Fin (n + 1)) × Φ k) ≠ ⟨j, c⟩ :=
        fun h ↦ hca (eq_of_heq (Sigma.mk.inj h).2).symm
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne,
        rgUpperR_eq_zero Q₁ Q₀ Q₂ (x := ⟨j, a⟩) (y := ⟨j, c⟩) (by simp),
        sub_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro z hz
    rw [rgDiagU_eq_zero Q₁ Q₀ Q₂ (x := z) (y := ⟨j, b⟩) hz, mul_zero]

private lemma one_sub_rgUpperR_mul_rgDiagU_up [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.succ)) (a : Φ k.castSucc) (b : Φ k.succ) :
    (((1 : Matrix ((j : Fin (n + 1)) × Φ j) ((j : Fin (n + 1)) × Φ j) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨k.castSucc, a⟩ ⟨k.succ, b⟩ = Q₀ k a b := by
  rw [Matrix.mul_apply, sum_sigma_eq_one_level k.succ]
  · have hsum : (∑ c : Φ k.succ,
        ((1 : Matrix ((j : Fin (n + 1)) × Φ j) ((j : Fin (n + 1)) × Φ j) ℝ) -
          rgUpperR Q₁ Q₀ Q₂) ⟨k.castSucc, a⟩ ⟨k.succ, c⟩ *
          rgDiagU Q₁ Q₀ Q₂ ⟨k.succ, c⟩ ⟨k.succ, b⟩) =
        (rgR Q₁ Q₀ Q₂ k * (-rgU Q₁ Q₀ Q₂ k.succ)) a b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hne : (⟨k.castSucc, a⟩ : (j : Fin (n + 1)) × Φ j) ≠ ⟨k.succ, c⟩ :=
        fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp))
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, rgUpperR_up, rgDiagU_diag,
        Matrix.neg_apply, zero_sub, neg_mul, mul_neg]
    rw [hsum, rgR_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.mul_one]
  · intro z hz
    rw [rgDiagU_eq_zero Q₁ Q₀ Q₂ (x := z) (y := ⟨k.succ, b⟩) hz, mul_zero]

private lemma one_sub_rgUpperR_mul_rgDiagU_up_of_eq [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.succ))
    {i j : Fin (n + 1)} (hi : i = k.castSucc) (hj : j = k.succ) (a : Φ i) (b : Φ j) :
    (((1 : Matrix ((l : Fin (n + 1)) × Φ l) ((l : Fin (n + 1)) × Φ l) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨i, a⟩ ⟨j, b⟩ = Q₀ k (hi ▸ a) (hj ▸ b) := by
  subst hi hj; exact one_sub_rgUpperR_mul_rgDiagU_up Q₁ Q₀ Q₂ k hU a b

private lemma blockTridiagGen_up_of_eq
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) {i j : Fin (n + 1)} (hi : i = k.castSucc) (hj : j = k.succ)
    (a : Φ i) (b : Φ j) :
    blockTridiagGen Q₁ Q₀ Q₂ ⟨i, a⟩ ⟨j, b⟩ = Q₀ k (hi ▸ a) (hj ▸ b) := by
  subst hi hj; exact blockTridiagGen_up Q₁ Q₀ Q₂ k a b

private lemma one_sub_rgUpperR_mul_rgDiagU_eq_zero [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {i j : Fin (n + 1)} (h1 : i ≠ j) (h2 : i.val + 1 ≠ j.val) (a : Φ i) (b : Φ j) :
    (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  rw [Matrix.mul_apply, sum_sigma_eq_one_level j]
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : (⟨i, a⟩ : (k : Fin (n + 1)) × Φ k) ≠ ⟨j, c⟩ :=
      fun h ↦ h1 (Sigma.mk.inj h).1
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne,
      rgUpperR_eq_zero Q₁ Q₀ Q₂ (x := ⟨i, a⟩) (y := ⟨j, c⟩) h2,
      sub_zero, zero_mul]
  · intro z hz
    rw [rgDiagU_eq_zero Q₁ Q₀ Q₂ (x := z) (y := ⟨j, b⟩) hz, mul_zero]

private lemma mul_one_sub_rgLowerG_last [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hU : ∀ k : Fin n, IsUnit (-rgU Q₁ Q₀ Q₂ k.succ))
    (x : (k : Fin (n + 1)) × Φ k) (b : Φ (Fin.last n)) :
    ((((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) *
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgLowerG Q₁ Q₀ Q₂)) x ⟨Fin.last n, b⟩ =
      blockTridiagGen Q₁ Q₀ Q₂ x ⟨Fin.last n, b⟩ := by
  set M := ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
    rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂
  have hmul : (M * ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgLowerG Q₁ Q₀ Q₂)) x ⟨Fin.last n, b⟩ = M x ⟨Fin.last n, b⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨Fin.last n, b⟩]
    · have hnot : ¬ ((Fin.last n).val + 1 = (Fin.last n).val) := by simp
      rw [Matrix.sub_apply, Matrix.one_apply_eq,
        rgLowerG_eq_zero Q₁ Q₀ Q₂ (x := ⟨Fin.last n, b⟩) (y := ⟨Fin.last n, b⟩) hnot,
        sub_zero, mul_one]
    · intro z _ hz
      have hnot : ¬ ((Fin.last n).val + 1 = z.1.val) := by
        have := z.1.isLt; simp only [Fin.val_last]; omega
      rw [Matrix.sub_apply, Matrix.one_apply_ne hz,
        rgLowerG_eq_zero Q₁ Q₀ Q₂ (x := z) (y := ⟨Fin.last n, b⟩) hnot,
        sub_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul]
  dsimp only [M]
  rcases x with ⟨i, a⟩
  by_cases hi : i = Fin.last n
  · subst hi
    rw [one_sub_rgUpperR_mul_rgDiagU_diag, rgU_last, blockTridiagGen_diag]
  · by_cases hi1 : i.val + 1 = (Fin.last n).val
    · have hin : i.val < n := by simp only [Fin.val_last] at hi1; omega
      let k : Fin n := ⟨i.val, hin⟩
      have hik : i = k.castSucc := Fin.ext rfl
      have hlk : Fin.last n = k.succ := Fin.ext (by simp [k, hi1])
      rw [one_sub_rgUpperR_mul_rgDiagU_up_of_eq Q₁ Q₀ Q₂ k (hU k) hik hlk a b,
        blockTridiagGen_up_of_eq Q₁ Q₀ Q₂ k hik hlk a b]
    · rw [one_sub_rgUpperR_mul_rgDiagU_eq_zero Q₁ Q₀ Q₂ hi hi1]
      symm
      apply blockTridiagGen_zero_of_abs_gt_one
      have hne_val : i.val ≠ (Fin.last n).val := fun h ↦ hi (Fin.ext h)
      have := i.isLt
      simp only [Fin.val_last] at hne_val hi1 ⊢
      rw [lt_abs]; omega

private lemma mul_one_sub_rgLowerG_castSucc [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hU : ∀ k : Fin n, IsUnit (-rgU Q₁ Q₀ Q₂ k.succ))
    (x : (k : Fin (n + 1)) × Φ k) (m : Fin n) (b : Φ m.castSucc) :
    ((((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) *
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgLowerG Q₁ Q₀ Q₂)) x ⟨m.castSucc, b⟩ =
      blockTridiagGen Q₁ Q₀ Q₂ x ⟨m.castSucc, b⟩ := by
  set M := ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
    rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂
  have hne_m : m.castSucc ≠ m.succ := Fin.ext_iff.not.mpr (by simp)
  have hmul : (M * ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
      rgLowerG Q₁ Q₀ Q₂)) x ⟨m.castSucc, b⟩ =
      M x ⟨m.castSucc, b⟩ - ∑ c : Φ m.succ, M x ⟨m.succ, c⟩ * rgG Q₁ Q₀ Q₂ m c b := by
    rw [Matrix.mul_apply, sum_sigma_eq_two_levels hne_m]
    · have hs1 : (∑ c : Φ m.castSucc,
          M x ⟨m.castSucc, c⟩ *
            ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
              rgLowerG Q₁ Q₀ Q₂) ⟨m.castSucc, c⟩ ⟨m.castSucc, b⟩) = M x ⟨m.castSucc, b⟩ := by
        rw [Finset.sum_eq_single b]
        · have hnot : ¬ (m.castSucc.val + 1 = m.castSucc.val) := by simp
          rw [Matrix.sub_apply, Matrix.one_apply_eq,
            rgLowerG_eq_zero Q₁ Q₀ Q₂ (x := ⟨m.castSucc, b⟩) (y := ⟨m.castSucc, b⟩) hnot,
            sub_zero, mul_one]
        · intro c _ hcb
          have hne : (⟨m.castSucc, c⟩ : (k : Fin (n + 1)) × Φ k) ≠ ⟨m.castSucc, b⟩ :=
            fun h ↦ hcb (eq_of_heq (Sigma.mk.inj h).2)
          have hnot : ¬ (m.castSucc.val + 1 = m.castSucc.val) := by simp
          rw [Matrix.sub_apply, Matrix.one_apply_ne hne,
            rgLowerG_eq_zero Q₁ Q₀ Q₂ (x := ⟨m.castSucc, c⟩) (y := ⟨m.castSucc, b⟩) hnot,
            sub_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hs2 : (∑ c : Φ m.succ,
          M x ⟨m.succ, c⟩ *
            ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
              rgLowerG Q₁ Q₀ Q₂) ⟨m.succ, c⟩ ⟨m.castSucc, b⟩) =
          -∑ c : Φ m.succ, M x ⟨m.succ, c⟩ * rgG Q₁ Q₀ Q₂ m c b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hne : (⟨m.succ, c⟩ : (k : Fin (n + 1)) × Φ k) ≠ ⟨m.castSucc, b⟩ :=
          fun h ↦ absurd (Sigma.mk.inj h).1 hne_m.symm
        rw [Matrix.sub_apply, Matrix.one_apply_ne hne, rgLowerG_down, zero_sub, mul_neg]
      rw [hs1, hs2, sub_eq_add_neg]
    · intro z hz1 hz2
      have hne : z ≠ ⟨m.castSucc, b⟩ := fun h ↦ hz1 (by rw [h])
      have hnot : ¬ (m.castSucc.val + 1 = z.1.val) := fun h ↦
        hz2 (Fin.ext (by simp only [Fin.val_succ]; exact h.symm))
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne,
        rgLowerG_eq_zero Q₁ Q₀ Q₂ (x := z) (y := ⟨m.castSucc, b⟩) hnot,
        sub_zero, mul_zero]
  rw [hmul]
  dsimp only [M]
  rcases x with ⟨i, a⟩
  by_cases hi1 : i = m.castSucc
  · subst hi1
    rw [one_sub_rgUpperR_mul_rgDiagU_diag, rgU_castSucc, Matrix.add_apply, blockTridiagGen_diag]
    have hsum : (∑ c : Φ m.succ,
        (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
          rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨m.castSucc, a⟩ ⟨m.succ, c⟩ *
          rgG Q₁ Q₀ Q₂ m c b) =
        (Q₀ m * (-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ * Q₂ m) a b := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [one_sub_rgUpperR_mul_rgDiagU_up Q₁ Q₀ Q₂ m (hU m) a c, rgG_def]
    rw [hsum, add_sub_cancel_right]
  · by_cases hi2 : i.val + 1 = m.castSucc.val
    · have hin : i.val < n := by simp only [Fin.val_castSucc] at hi2; omega
      let k : Fin n := ⟨i.val, hin⟩
      have hik : i = k.castSucc := Fin.ext rfl
      have hmk : m.castSucc = k.succ := Fin.ext (by simp [k, hi2])
      have hne_s : i ≠ m.succ := Fin.ext_iff.not.mpr (by
        simp only [Fin.val_castSucc, Fin.val_succ] at hi2 ⊢; omega)
      have hne_s1 : i.val + 1 ≠ m.succ.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at hi2 ⊢; omega
      have hM2 : (∑ c : Φ m.succ,
          (((1 : Matrix ((j : Fin (n + 1)) × Φ j) ((j : Fin (n + 1)) × Φ j) ℝ) -
            rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨i, a⟩ ⟨m.succ, c⟩ *
            rgG Q₁ Q₀ Q₂ m c b) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          rw [one_sub_rgUpperR_mul_rgDiagU_eq_zero Q₁ Q₀ Q₂ hne_s hne_s1, zero_mul]
      rw [one_sub_rgUpperR_mul_rgDiagU_up_of_eq Q₁ Q₀ Q₂ k (hU k) hik hmk a b,
        hM2, sub_zero, blockTridiagGen_up_of_eq Q₁ Q₀ Q₂ k hik hmk a b]
    · by_cases hi3 : i = m.succ
      · subst hi3
        have hne_c : m.succ ≠ m.castSucc := hne_m.symm
        have hne_c1 : m.succ.val + 1 ≠ m.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        rw [one_sub_rgUpperR_mul_rgDiagU_eq_zero Q₁ Q₀ Q₂ hne_c hne_c1, zero_sub,
          blockTridiagGen_down]
        have hsum : (∑ c : Φ m.succ,
            (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
              rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨m.succ, a⟩ ⟨m.succ, c⟩ *
              rgG Q₁ Q₀ Q₂ m c b) =
            -Q₂ m a b := by
          have h1 : (∑ c : Φ m.succ,
              (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
                rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨m.succ, a⟩ ⟨m.succ, c⟩ *
                rgG Q₁ Q₀ Q₂ m c b) =
              (rgU Q₁ Q₀ Q₂ m.succ * ((-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ * Q₂ m)) a b := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [one_sub_rgUpperR_mul_rgDiagU_diag, rgG_def]
          have h2 : rgU Q₁ Q₀ Q₂ m.succ * ((-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ * Q₂ m) = -Q₂ m := by
            rw [← Matrix.mul_assoc]
            have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hU m))
            have h3 : (- -rgU Q₁ Q₀ Q₂ m.succ) * (-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ = -1 := by
              rw [Matrix.neg_mul, hmul]
            rw [show rgU Q₁ Q₀ Q₂ m.succ * (-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ = -1 from by
              simpa only [neg_neg] using h3, Matrix.neg_mul, Matrix.one_mul]
          rw [h1, h2, Matrix.neg_apply]
        rw [hsum, neg_neg]
      · have hne_s1 : i.val + 1 ≠ m.succ.val := by
          have := Fin.ext_iff.not.mp hi1
          simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢; omega
        rw [one_sub_rgUpperR_mul_rgDiagU_eq_zero Q₁ Q₀ Q₂ hi1 hi2]
        have hM2 : (∑ c : Φ m.succ,
            (((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
              rgUpperR Q₁ Q₀ Q₂) * rgDiagU Q₁ Q₀ Q₂) ⟨i, a⟩ ⟨m.succ, c⟩ *
              rgG Q₁ Q₀ Q₂ m c b) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by
            rw [one_sub_rgUpperR_mul_rgDiagU_eq_zero Q₁ Q₀ Q₂ hi3 hne_s1, zero_mul]
        rw [hM2, sub_zero]
        symm
        apply blockTridiagGen_zero_of_abs_gt_one
        have hne_val : i.val ≠ m.castSucc.val := fun h ↦ hi1 (Fin.ext h)
        have hne_s_val : i.val ≠ m.succ.val := fun h ↦ hi3 (Fin.ext h)
        dsimp only
        simp only [Fin.val_castSucc, Fin.val_succ] at hne_val hne_s_val hi2 hne_s1 ⊢
        rw [lt_abs]; omega

/-- UL-type `RG`-factorization `Q = (I - R_U) U_D (I - G_L)` of a finite-level
block-tridiagonal matrix whenever each `-U_{k+1}` (`k : Fin n`) is invertible. -/
theorem blockTridiagGen_eq_rg_factorization [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hU : ∀ k : Fin n, IsUnit (-rgU Q₁ Q₀ Q₂ k.succ)) :
    blockTridiagGen Q₁ Q₀ Q₂ =
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgUpperR Q₁ Q₀ Q₂) *
      rgDiagU Q₁ Q₀ Q₂ *
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgLowerG Q₁ Q₀ Q₂) := by
  ext x ⟨j, b⟩
  refine Fin.lastCases (fun b' ↦ ?_) (fun m b' ↦ ?_) j b
  · exact (mul_one_sub_rgLowerG_last Q₁ Q₀ Q₂ hU x b').symm
  · exact (mul_one_sub_rgLowerG_castSucc Q₁ Q₀ Q₂ hU x m b').symm

/-- UL-type `RG`-factorization `Q = (I - R_U) U_D (I - G_L)` for an irreducible
finite-level block-tridiagonal Markov generator. -/
theorem blockTridiagGen_eq_rg_factorization_of_isMarkovGenerator
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    blockTridiagGen Q₁ Q₀ Q₂ =
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgUpperR Q₁ Q₀ Q₂) *
      rgDiagU Q₁ Q₀ Q₂ *
      ((1 : Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ) -
        rgLowerG Q₁ Q₀ Q₂) :=
  blockTridiagGen_eq_rg_factorization Q₁ Q₀ Q₂ (isUnit_neg_rgU_succ hQ hirr hne0)

private lemma rgR_mul_rgU_succ {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (m + 1)) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.succ)) :
    rgR Q₁ Q₀ Q₂ k * rgU Q₁ Q₀ Q₂ k.succ = -Q₀ k := by
  have h1 : (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ * rgU Q₁ Q₀ Q₂ k.succ = -1 := by
    have hmul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    have h2 : (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ * (- -rgU Q₁ Q₀ Q₂ k.succ) = -1 := by
      rw [Matrix.mul_neg, hmul]
    simpa only [neg_neg] using h2
  rw [rgR_def, Matrix.mul_assoc, h1, Matrix.mul_neg, Matrix.mul_one]

private lemma rgU_succ_mul_rgG {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (m + 1)) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.succ)) :
    rgU Q₁ Q₀ Q₂ k.succ * rgG Q₁ Q₀ Q₂ k = -Q₂ k := by
  have h1 : rgU Q₁ Q₀ Q₂ k.succ * (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ = -1 := by
    have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    have h2 : (- -rgU Q₁ Q₀ Q₂ k.succ) * (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ = -1 := by
      rw [Matrix.neg_mul, hmul]
    simpa only [neg_neg] using h2
  rw [rgG_def, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.one_mul]

/-- Top-level boundary equation `Q₀(m) + R_m Q₁(m + 1) = 0` for the UL-type `R`-measure. -/
theorem rgR_quadratic_last {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hU : IsUnit (-rgU Q₁ Q₀ Q₂ (Fin.last m).succ)) :
    Q₀ (Fin.last m) + rgR Q₁ Q₀ Q₂ (Fin.last m) * Q₁ (Fin.last m).succ = 0 := by
  have hlast : rgU Q₁ Q₀ Q₂ (Fin.last m).succ = Q₁ (Fin.last m).succ := rgU_last Q₁ Q₀ Q₂
  rw [← hlast, rgR_mul_rgU_succ Q₁ Q₀ Q₂ (Fin.last m) hU, add_neg_cancel]

/-- Quadratic matrix equation `Q₀(k) + R_k Q₁(k + 1) + R_k (R_{k+1} Q₂(k + 1)) = 0` for
`k : Fin m`. -/
theorem rgR_quadratic_eq {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin m) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.castSucc.succ)) :
    Q₀ k.castSucc + rgR Q₁ Q₀ Q₂ k.castSucc * Q₁ k.castSucc.succ +
      rgR Q₁ Q₀ Q₂ k.castSucc *
        @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
          (rgR Q₁ Q₀ Q₂ k.succ * Q₂ k.succ) = 0 := by
  have hmul := rgR_mul_rgU_succ Q₁ Q₀ Q₂ k.castSucc hU
  have hUeq : rgU Q₁ Q₀ Q₂ k.castSucc.succ =
      Q₁ k.castSucc.succ +
        @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
          (rgR Q₁ Q₀ Q₂ k.succ * Q₂ k.succ) := by
    have h := rgU_castSucc Q₁ Q₀ Q₂ k.succ
    rw [← rgR_def] at h
    exact h
  rw [hUeq, Matrix.mul_add] at hmul
  rw [add_assoc, hmul, add_neg_cancel]

/-- Top-level boundary equation `Q₂(m) + Q₁(m + 1) G_m = 0` for the UL-type `G`-measure. -/
theorem rgG_quadratic_last {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hU : IsUnit (-rgU Q₁ Q₀ Q₂ (Fin.last m).succ)) :
    Q₂ (Fin.last m) + Q₁ (Fin.last m).succ * rgG Q₁ Q₀ Q₂ (Fin.last m) = 0 := by
  have hlast : rgU Q₁ Q₀ Q₂ (Fin.last m).succ = Q₁ (Fin.last m).succ := rgU_last Q₁ Q₀ Q₂
  rw [← hlast, rgU_succ_mul_rgG Q₁ Q₀ Q₂ (Fin.last m) hU, add_neg_cancel]

/-- Quadratic matrix equation `Q₂(k) + Q₁(k + 1) G_k + (Q₀(k + 1) G_{k+1}) G_k = 0` for
`k : Fin m`. -/
theorem rgG_quadratic_eq {m : ℕ} {Φ : Fin (m + 2) → Type u}
    [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin m) (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.castSucc.succ)) :
    Q₂ k.castSucc + Q₁ k.castSucc.succ * rgG Q₁ Q₀ Q₂ k.castSucc +
      @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
        (Q₀ k.succ * rgG Q₁ Q₀ Q₂ k.succ) *
        rgG Q₁ Q₀ Q₂ k.castSucc = 0 := by
  have hmul := rgU_succ_mul_rgG Q₁ Q₀ Q₂ k.castSucc hU
  have hUeq : rgU Q₁ Q₀ Q₂ k.castSucc.succ =
      Q₁ k.castSucc.succ +
        @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
          (Q₀ k.succ * rgG Q₁ Q₀ Q₂ k.succ) := by
    have h := rgU_castSucc Q₁ Q₀ Q₂ k.succ
    rw [Matrix.mul_assoc, ← rgG_def] at h
    exact h
  rw [hUeq, Matrix.add_mul] at hmul
  rw [add_assoc, hmul, add_neg_cancel]

end FactorizationAndQuadratic

section StationaryVector

variable {n : ℕ} {Φ : Fin (n + 1) → Type u}
  {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
  {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
  {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ}

private lemma vecMul_apply_eq_sum {α β : Type*} [Fintype α]
    (v : α → ℝ) (M : Matrix α β ℝ) (j : β) :
    (v ᵥ* M) j = ∑ i : α, v i * M i j := rfl

private lemma existsUnique_stationaryVec_of_isMarkovGenerator_of_isBlockIrreducible
    {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : C.IsMarkovGenerator) (hirr : C.IsBlockIrreducible) :
    ∃! π : ι → ℝ, ((∀ i, 0 < π i) ∧ π ᵥ* C = 0 ∧ ∑ i, π i = 1) ∧
      ∀ w : ι → ℝ, w ᵥ* C = 0 → w = (∑ i, w i) • π := by
  classical
  have hK : Cᵀ.IsKolmogorov := by
    rw [Matrix.isKolmogorov_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.transpose_apply]; exact hC.offDiag hij.symm
    · simp only [Matrix.transpose_apply]; exact hC.row_sum j
  have hirrT : Cᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  have hmul : ∀ v : ι → ℝ, Cᵀ *ᵥ v = 0 ↔ v ᵥ* C = 0 := fun v ↦ by
    have htr : Cᵀ *ᵥ v = v ᵥ* C := by
      ext j; simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [htr]
  simpa only [hmul] using hK.existsUnique_normalized_perronVec_of_isBlockIrreducible hirrT

/-- Unique normalized stationary distribution `π₀` of the level-`0` censored generator `U₀`. -/
noncomputable def rgCensoredVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) : Φ 0 → ℝ :=
  let _ : ∀ k, DecidableEq (Φ k) := fun _ ↦ Classical.decEq _
  Classical.choose
    (existsUnique_stationaryVec_of_isMarkovGenerator_of_isBlockIrreducible
      (isMarkovGenerator_rgU_zero hQ hirr hne0)
      (isBlockIrreducible_rgU_zero hQ hirr hne0)).exists

private lemma rgCensoredVec_spec_aux [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    let _ : ∀ k, DecidableEq (Φ k) := fun _ ↦ Classical.decEq _
    (∀ a : Φ 0, 0 < rgCensoredVec hQ hirr hne0 a) ∧
      rgCensoredVec hQ hirr hne0 ᵥ* rgU Q₁ Q₀ Q₂ 0 = 0 ∧
      ∑ a : Φ 0, rgCensoredVec hQ hirr hne0 a = 1 := by
  let _ : ∀ k, DecidableEq (Φ k) := fun _ ↦ Classical.decEq _
  exact (Classical.choose_spec
    (existsUnique_stationaryVec_of_isMarkovGenerator_of_isBlockIrreducible
      (isMarkovGenerator_rgU_zero hQ hirr hne0)
      (isBlockIrreducible_rgU_zero hQ hirr hne0)).exists).1

/-- Characterization of `ProbabilityTheory.rgCensoredVec` as the unique strictly positive
normalized stationary vector of `U₀`. -/
theorem rgCensoredVec_spec [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    (∀ a : Φ 0, 0 < rgCensoredVec hQ hirr hne0 a) ∧
      rgCensoredVec hQ hirr hne0 ᵥ* rgU Q₁ Q₀ Q₂ 0 = 0 ∧
      ∑ a : Φ 0, rgCensoredVec hQ hirr hne0 a = 1 := by
  have haux := rgCensoredVec_spec_aux hQ hirr hne0
  dsimp only at haux
  have hdec : (fun _ : Fin (n + 1) ↦ Classical.decEq _) = ‹∀ k, DecidableEq (Φ k)› :=
    Subsingleton.elim _ _
  rwa [← hdec]

/-- Entrywise strict positivity of `ProbabilityTheory.rgCensoredVec`. -/
theorem rgCensoredVec_pos [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (a : Φ 0) :
    0 < rgCensoredVec hQ hirr hne0 a := by
  classical
  exact (rgCensoredVec_spec hQ hirr hne0).1 a

/-- Left-annihilation `π₀ ᵥ* U₀ = 0` for `ProbabilityTheory.rgCensoredVec`. -/
theorem rgCensoredVec_vecMul [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    rgCensoredVec hQ hirr hne0 ᵥ* rgU Q₁ Q₀ Q₂ 0 = 0 :=
  (rgCensoredVec_spec hQ hirr hne0).2.1

/-- Total mass `∑ a, π₀ a = 1` for `ProbabilityTheory.rgCensoredVec`. -/
theorem sum_rgCensoredVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    ∑ a : Φ 0, rgCensoredVec hQ hirr hne0 a = 1 := by
  classical
  exact (rgCensoredVec_spec hQ hirr hne0).2.2

private noncomputable def rgLevelVec [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (π₀ : Φ 0 → ℝ) : ∀ (k : ℕ) (hk : k ≤ n), Φ ⟨k, Nat.lt_succ_of_le hk⟩ → ℝ
  | 0, _, a => π₀ a
  | m + 1, hk, b =>
    ((rgLevelVec Q₁ Q₀ Q₂ π₀ m (Nat.le_of_lt hk)) ᵥ* rgR Q₁ Q₀ Q₂ ⟨m, hk⟩) b

/-- Unnormalized matrix-geometric stationary measure `ν` defined by `ν_0 = π₀` and
`ν_{m+1} = ν_m R_m` for `m : Fin n`. -/
noncomputable def rgUnnormVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) : (k : Fin (n + 1)) × Φ k → ℝ :=
  fun ⟨k, a⟩ ↦
    let _ : ∀ j, DecidableEq (Φ j) := fun _ ↦ Classical.decEq _
    rgLevelVec Q₁ Q₀ Q₂ (rgCensoredVec hQ hirr hne0) k.val (Nat.lt_succ_iff.mp k.isLt) a

private lemma rgUnnormVec_zero_aux [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (a : Φ 0) :
    rgUnnormVec hQ hirr hne0 ⟨0, a⟩ = rgCensoredVec hQ hirr hne0 a := rfl

private lemma rgUnnormVec_succ_aux [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) (b : Φ m.succ) :
    rgUnnormVec hQ hirr hne0 ⟨m.succ, b⟩ =
      ∑ a : Φ m.castSucc, rgUnnormVec hQ hirr hne0 ⟨m.castSucc, a⟩ * rgR Q₁ Q₀ Q₂ m a b := by
  have hdec : (fun _ : Fin (n + 1) ↦ Classical.decEq _) = ‹∀ k, DecidableEq (Φ k)› :=
    Subsingleton.elim _ _
  dsimp only [rgUnnormVec]
  rw [hdec]
  rfl

/-- Level-`0` evaluation `ν(0, a) = π₀(a)` of `ProbabilityTheory.rgUnnormVec`. -/
@[simp, grind =]
theorem rgUnnormVec_zero [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (a : Φ 0) :
    rgUnnormVec hQ hirr hne0 ⟨0, a⟩ = rgCensoredVec hQ hirr hne0 a :=
  rgUnnormVec_zero_aux hQ hirr hne0 a

/-- Level-recursion `ν(m + 1, b) = ∑ a, ν(m, a) R_m(a, b)` for `ProbabilityTheory.rgUnnormVec`. -/
@[simp, grind =]
theorem rgUnnormVec_succ [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) (b : Φ m.succ) :
    rgUnnormVec hQ hirr hne0 ⟨m.succ, b⟩ =
      ∑ a : Φ m.castSucc, rgUnnormVec hQ hirr hne0 ⟨m.castSucc, a⟩ * rgR Q₁ Q₀ Q₂ m a b :=
  rgUnnormVec_succ_aux hQ hirr hne0 m b

private lemma rgLevelVec_nonneg [∀ k, Fintype (Φ k)] [instDec : ∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Φ ⟨k, Nat.lt_succ_of_le hk⟩),
      0 ≤ rgLevelVec Q₁ Q₀ Q₂ (rgCensoredVec hQ hirr hne0) k hk a
  | 0, _, a => (rgCensoredVec_pos hQ hirr hne0 a).le
  | m + 1, hk, b => by
    simp only [rgLevelVec, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (rgLevelVec_nonneg hQ hirr hne0 m (Nat.le_of_lt hk) a)
      (rgR_nonneg hQ hirr hne0 ⟨m, hk⟩ a b)

/-- Entrywise nonnegativity of `ProbabilityTheory.rgUnnormVec`. -/
theorem rgUnnormVec_nonneg [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (x : (k : Fin (n + 1)) × Φ k) :
    0 ≤ rgUnnormVec hQ hirr hne0 x := by
  rcases x with ⟨k, a⟩
  exact rgLevelVec_nonneg (instDec := fun _ ↦ Classical.decEq _)
    hQ hirr hne0 k.val (Nat.lt_succ_iff.mp k.isLt) a

/-- Strict positivity of `ProbabilityTheory.rgUnnormVec` on level `0`. -/
theorem rgUnnormVec_zero_pos [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (a : Φ 0) :
    0 < rgUnnormVec hQ hirr hne0 ⟨0, a⟩ := by
  rw [rgUnnormVec_zero]
  exact rgCensoredVec_pos hQ hirr hne0 a

/-- Normalizing constant `C = ∑ x, ν(x)` of the unnormalized matrix-geometric vector. -/
noncomputable def rgRegConst [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) : ℝ :=
  ∑ x : (k : Fin (n + 1)) × Φ k, rgUnnormVec hQ hirr hne0 x

/-- Strict positivity `0 < C` of the normalizing constant `ProbabilityTheory.rgRegConst`. -/
theorem rgRegConst_pos [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    0 < rgRegConst hQ hirr hne0 := by
  have ⟨a₀⟩ := hne0
  exact lt_of_lt_of_le (rgUnnormVec_zero_pos hQ hirr hne0 a₀)
    (Finset.single_le_sum (fun x _ ↦ rgUnnormVec_nonneg hQ hirr hne0 x)
      (Finset.mem_univ (⟨0, a₀⟩ : (k : Fin (n + 1)) × Φ k)))

/-- Normalized matrix-geometric stationary distribution `π = C⁻¹ • ν`. -/
noncomputable def rgStationaryVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) : (k : Fin (n + 1)) × Φ k → ℝ :=
  fun x ↦ (rgRegConst hQ hirr hne0)⁻¹ * rgUnnormVec hQ hirr hne0 x

/-- Level-`0` evaluation `π(0, a) = C⁻¹ π₀(a)` of `ProbabilityTheory.rgStationaryVec`. -/
@[simp, grind =]
theorem rgStationaryVec_zero [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (a : Φ 0) :
    rgStationaryVec hQ hirr hne0 ⟨0, a⟩ =
      (rgRegConst hQ hirr hne0)⁻¹ * rgCensoredVec hQ hirr hne0 a := by
  rw [rgStationaryVec, rgUnnormVec_zero]

/-- Matrix-geometric level recursion `π(m + 1, b) = ∑ a, π(m, a) R_m(a, b)` for
`ProbabilityTheory.rgStationaryVec`. -/
@[simp, grind =]
theorem rgStationaryVec_succ [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) (b : Φ m.succ) :
    rgStationaryVec hQ hirr hne0 ⟨m.succ, b⟩ =
      ∑ a : Φ m.castSucc, rgStationaryVec hQ hirr hne0 ⟨m.castSucc, a⟩ * rgR Q₁ Q₀ Q₂ m a b := by
  rw [rgStationaryVec, rgUnnormVec_succ hQ hirr hne0 m b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [rgStationaryVec, mul_assoc]

/-- Entrywise nonnegativity of `ProbabilityTheory.rgStationaryVec`. -/
theorem rgStationaryVec_nonneg [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (x : (k : Fin (n + 1)) × Φ k) :
    0 ≤ rgStationaryVec hQ hirr hne0 x :=
  mul_nonneg (inv_nonneg.mpr (rgRegConst_pos hQ hirr hne0).le)
    (rgUnnormVec_nonneg hQ hirr hne0 x)

private lemma sum_rgUnnormVec_succ_mul [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) {γ : Type*} (m : Fin n)
    (M : Matrix (Φ m.succ) γ ℝ) (b : γ) :
    (∑ c : Φ m.succ, rgUnnormVec hQ hirr hne0 ⟨m.succ, c⟩ * M c b) =
      ∑ a : Φ m.castSucc,
        rgUnnormVec hQ hirr hne0 ⟨m.castSucc, a⟩ * (rgR Q₁ Q₀ Q₂ m * M) a b := by
  simp_rw [rgUnnormVec_succ, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.mul_apply]

private lemma rgUnnormVec_vecMul_zero {m : ℕ} {Φ : Fin (m + 2) → Type u} [∀ k, Fintype (Φ k)]
    {Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (b₀ : Φ 0) :
    (rgUnnormVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂) ⟨0, b₀⟩ = 0 := by
  classical
  let r₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let b₀' : Φ r₀.castSucc := b₀
  have hpair0 : (⟨0, b₀⟩ : (k : Fin (m + 2)) × Φ k) = ⟨r₀.castSucc, b₀'⟩ := rfl
  have hne01 : (0 : Fin (m + 2)) ≠ r₀.succ := Fin.ext_iff.not.mpr (by simp [r₀])
  rw [vecMul_apply_eq_sum, sum_sigma_eq_two_levels hne01]
  · have hs1 : (∑ a : Φ 0, rgUnnormVec hQ hirr hne0 ⟨0, a⟩ *
        blockTridiagGen Q₁ Q₀ Q₂ ⟨0, a⟩ ⟨0, b₀⟩) =
        ∑ a : Φ 0, rgCensoredVec hQ hirr hne0 a * Q₁ 0 a b₀ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [rgUnnormVec_zero, blockTridiagGen_diag]
    have hs2 : (∑ c : Φ r₀.succ, rgUnnormVec hQ hirr hne0 ⟨r₀.succ, c⟩ *
        blockTridiagGen Q₁ Q₀ Q₂ ⟨r₀.succ, c⟩ ⟨0, b₀⟩) =
        ∑ a : Φ 0, rgCensoredVec hQ hirr hne0 a *
          (Q₀ r₀ * (-rgU Q₁ Q₀ Q₂ r₀.succ)⁻¹ * Q₂ r₀) a b₀' := by
      have hdown : (∑ c : Φ r₀.succ, rgUnnormVec hQ hirr hne0 ⟨r₀.succ, c⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨r₀.succ, c⟩ ⟨0, b₀⟩) =
          ∑ c : Φ r₀.succ, rgUnnormVec hQ hirr hne0 ⟨r₀.succ, c⟩ * Q₂ r₀ c b₀' := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hpair0, blockTridiagGen_down]
      rw [hdown, sum_rgUnnormVec_succ_mul hQ hirr hne0 r₀ (Q₂ r₀) b₀', rgR_def]
      rfl
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    have hc := congrFun (rgCensoredVec_vecMul hQ hirr hne0) b₀
    rw [vecMul_apply_eq_sum, Pi.zero_apply] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_add]
    have hU0 : rgU Q₁ Q₀ Q₂ 0 a b₀ =
        Q₁ 0 a b₀ + (Q₀ r₀ * (-rgU Q₁ Q₀ Q₂ r₀.succ)⁻¹ * Q₂ r₀) a b₀' :=
      congrFun (congrFun (rgU_castSucc Q₁ Q₀ Q₂ r₀) a) b₀'
    rw [hU0]
  · intro z hz0 hz1
    have hgt : 1 < |(z.1.val : ℤ) - (0 : Fin (m + 2)).val| := by
      have h0' : z.1.val ≠ 0 := fun h ↦ hz0 (Fin.ext h)
      have h1' : z.1.val ≠ 1 := fun h ↦ hz1 (Fin.ext (by simp [r₀, h]))
      simp only [Fin.val_zero]; rw [lt_abs]; omega
    rw [blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂ (x := z) (y := ⟨0, b₀⟩) hgt, mul_zero]

private lemma rgUnnormVec_vecMul_last {m : ℕ} {Φ : Fin (m + 2) → Type u} [∀ k, Fintype (Φ k)]
    {Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (b_last : Φ (Fin.last m).succ) :
    (rgUnnormVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂) ⟨(Fin.last m).succ, b_last⟩ = 0 := by
  classical
  have hne_cs : (Fin.last m).castSucc ≠ (Fin.last m).succ :=
    Fin.ext_iff.not.mpr (by simp)
  rw [vecMul_apply_eq_sum, sum_sigma_eq_two_levels hne_cs]
  · have hs1 : (∑ a : Φ (Fin.last m).castSucc,
        rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).castSucc, a⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨(Fin.last m).castSucc, a⟩ ⟨(Fin.last m).succ, b_last⟩) =
        ∑ a : Φ (Fin.last m).castSucc,
          rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).castSucc, a⟩ * Q₀ (Fin.last m) a b_last := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [blockTridiagGen_up]
    have hs2 : (∑ c : Φ (Fin.last m).succ,
        rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).succ, c⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨(Fin.last m).succ, c⟩ ⟨(Fin.last m).succ, b_last⟩) =
        ∑ a : Φ (Fin.last m).castSucc,
          rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).castSucc, a⟩ *
            (rgR Q₁ Q₀ Q₂ (Fin.last m) * Q₁ (Fin.last m).succ) a b_last := by
      have hdiag : (∑ c : Φ (Fin.last m).succ,
          rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).succ, c⟩ *
            blockTridiagGen Q₁ Q₀ Q₂ ⟨(Fin.last m).succ, c⟩ ⟨(Fin.last m).succ, b_last⟩) =
          ∑ c : Φ (Fin.last m).succ,
            rgUnnormVec hQ hirr hne0 ⟨(Fin.last m).succ, c⟩ * Q₁ (Fin.last m).succ c b_last := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [blockTridiagGen_diag]
      rw [hdiag, sum_rgUnnormVec_succ_mul hQ hirr hne0 (Fin.last m) (Q₁ (Fin.last m).succ) b_last]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← mul_add, ← Matrix.add_apply,
      rgR_quadratic_last Q₁ Q₀ Q₂ (isUnit_neg_rgU_succ hQ hirr hne0 (Fin.last m)),
      Matrix.zero_apply, mul_zero]
  · intro z hz1 hz2
    have hgt : 1 < |(z.1.val : ℤ) - (Fin.last m).succ.val| := by
      have := z.1.isLt
      have h1' : z.1.val ≠ m := fun h ↦ hz1 (Fin.ext (by simp [h]))
      have h2' : z.1.val ≠ m + 1 := fun h ↦ hz2 (Fin.ext (by simp [h]))
      simp only [Fin.val_succ, Fin.val_last]; rw [lt_abs]; omega
    rw [blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂
      (x := z) (y := ⟨(Fin.last m).succ, b_last⟩) hgt, mul_zero]

private lemma rgUnnormVec_vecMul_mid {m : ℕ} {Φ : Fin (m + 2) → Type u} [∀ k, Fintype (Φ k)]
    {Q₁ : ∀ k : Fin (m + 2), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin (m + 1), Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin (m + 1), Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (k : Fin m) (b_mid : Φ k.castSucc.succ) :
    (rgUnnormVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂) ⟨k.castSucc.succ, b_mid⟩ = 0 := by
  classical
  have hcast : (⟨k.castSucc.succ, b_mid⟩ : (i : Fin (m + 2)) × Φ i) = ⟨k.succ.castSucc, b_mid⟩ :=
    rfl
  have h12 : k.castSucc.castSucc ≠ k.castSucc.succ :=
    Fin.ext_iff.not.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h13 : k.castSucc.castSucc ≠ k.succ.succ :=
    Fin.ext_iff.not.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  have h23 : k.castSucc.succ ≠ k.succ.succ :=
    Fin.ext_iff.not.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
  rw [vecMul_apply_eq_sum, sum_sigma_eq_three_levels h12 h13 h23]
  · have hs1 : (∑ a : Φ k.castSucc.castSucc,
        rgUnnormVec hQ hirr hne0 ⟨k.castSucc.castSucc, a⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨k.castSucc.castSucc, a⟩ ⟨k.castSucc.succ, b_mid⟩) =
        ∑ a : Φ k.castSucc.castSucc,
          rgUnnormVec hQ hirr hne0 ⟨k.castSucc.castSucc, a⟩ * Q₀ k.castSucc a b_mid := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [blockTridiagGen_up]
    have hs2 : (∑ c : Φ k.castSucc.succ,
        rgUnnormVec hQ hirr hne0 ⟨k.castSucc.succ, c⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨k.castSucc.succ, c⟩ ⟨k.castSucc.succ, b_mid⟩) =
        ∑ a : Φ k.castSucc.castSucc,
          rgUnnormVec hQ hirr hne0 ⟨k.castSucc.castSucc, a⟩ *
            (rgR Q₁ Q₀ Q₂ k.castSucc * Q₁ k.castSucc.succ) a b_mid := by
      have hdiag : (∑ c : Φ k.castSucc.succ,
          rgUnnormVec hQ hirr hne0 ⟨k.castSucc.succ, c⟩ *
            blockTridiagGen Q₁ Q₀ Q₂ ⟨k.castSucc.succ, c⟩ ⟨k.castSucc.succ, b_mid⟩) =
          ∑ c : Φ k.castSucc.succ,
            rgUnnormVec hQ hirr hne0 ⟨k.castSucc.succ, c⟩ * Q₁ k.castSucc.succ c b_mid := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [blockTridiagGen_diag]
      rw [hdiag, sum_rgUnnormVec_succ_mul hQ hirr hne0 k.castSucc (Q₁ k.castSucc.succ) b_mid]
    have hs3 : (∑ d : Φ k.succ.succ,
        rgUnnormVec hQ hirr hne0 ⟨k.succ.succ, d⟩ *
          blockTridiagGen Q₁ Q₀ Q₂ ⟨k.succ.succ, d⟩ ⟨k.castSucc.succ, b_mid⟩) =
        ∑ a : Φ k.castSucc.castSucc,
          rgUnnormVec hQ hirr hne0 ⟨k.castSucc.castSucc, a⟩ *
            (rgR Q₁ Q₀ Q₂ k.castSucc *
              @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
                (rgR Q₁ Q₀ Q₂ k.succ * Q₂ k.succ)) a b_mid := by
      have hdown : (∑ d : Φ k.succ.succ,
          rgUnnormVec hQ hirr hne0 ⟨k.succ.succ, d⟩ *
            blockTridiagGen Q₁ Q₀ Q₂ ⟨k.succ.succ, d⟩ ⟨k.castSucc.succ, b_mid⟩) =
          ∑ d : Φ k.succ.succ,
            rgUnnormVec hQ hirr hne0 ⟨k.succ.succ, d⟩ * Q₂ k.succ d b_mid := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hcast, blockTridiagGen_down]
      have hstep1 : (∑ d : Φ k.succ.succ,
          rgUnnormVec hQ hirr hne0 ⟨k.succ.succ, d⟩ * Q₂ k.succ d b_mid) =
          ∑ c : Φ k.castSucc.succ,
            rgUnnormVec hQ hirr hne0 ⟨k.castSucc.succ, c⟩ *
              @id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
                (rgR Q₁ Q₀ Q₂ k.succ * Q₂ k.succ) c b_mid :=
        sum_rgUnnormVec_succ_mul hQ hirr hne0 k.succ (Q₂ k.succ) b_mid
      rw [hdown, hstep1,
        sum_rgUnnormVec_succ_mul hQ hirr hne0 k.castSucc
          (@id (Matrix (Φ k.castSucc.succ) (Φ k.castSucc.succ) ℝ)
            (rgR Q₁ Q₀ Q₂ k.succ * Q₂ k.succ)) b_mid]
    rw [hs1, hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← mul_add, ← mul_add, ← Matrix.add_apply, ← Matrix.add_apply,
      rgR_quadratic_eq Q₁ Q₀ Q₂ k (isUnit_neg_rgU_succ hQ hirr hne0 k.castSucc),
      Matrix.zero_apply, mul_zero]
  · intro z hz1 hz2 hz3
    have hgt : 1 < |(z.1.val : ℤ) - k.castSucc.succ.val| := by
      have h1' : z.1.val ≠ k.val := fun h ↦ hz1 (Fin.ext (by simp [h]))
      have h2' : z.1.val ≠ k.val + 1 := fun h ↦ hz2 (Fin.ext (by simp [h]))
      have h3' : z.1.val ≠ k.val + 2 := fun h ↦ hz3 (Fin.ext (by simp [h]))
      simp only [Fin.val_castSucc, Fin.val_succ]; rw [lt_abs]; omega
    rw [blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂
      (x := z) (y := ⟨k.castSucc.succ, b_mid⟩) hgt, mul_zero]

private lemma rgUnnormVec_vecMul_aux :
    ∀ (n : ℕ) {Φ : Fin (n + 1) → Type u} [∀ k, Fintype (Φ k)]
      {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
      {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
      {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
      (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
      (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
      (hne0 : Nonempty (Φ 0)),
      rgUnnormVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0
  | 0, Φ, _, Q₁, Q₀, Q₂, hQ, hirr, hne0 => by
    classical
    ext ⟨j, b⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    rw [vecMul_apply_eq_sum, Pi.zero_apply, sum_sigma_eq_one_level 0]
    · have hU0 : rgU Q₁ Q₀ Q₂ 0 = Q₁ 0 := rgU_last Q₁ Q₀ Q₂
      have hc := congrFun (rgCensoredVec_vecMul hQ hirr hne0) b
      rw [hU0, vecMul_apply_eq_sum, Pi.zero_apply] at hc
      simpa only [rgUnnormVec_zero, blockTridiagGen_diag] using hc
    · intro z hz; exact absurd (Fin.ext (by omega)) hz
  | m + 1, Φ, _, Q₁, Q₀, Q₂, hQ, hirr, hne0 => by
    ext ⟨j, b⟩
    rw [Pi.zero_apply]
    refine Fin.cases (fun b₀ ↦ rgUnnormVec_vecMul_zero hQ hirr hne0 b₀)
      (fun j' b' ↦ Fin.lastCases
        (fun b_last ↦ rgUnnormVec_vecMul_last hQ hirr hne0 b_last)
        (fun k b_mid ↦ rgUnnormVec_vecMul_mid hQ hirr hne0 k b_mid) j' b') j b

/-- Left-annihilation `ν ᵥ* Q = 0` for the unnormalized matrix-geometric vector
`ProbabilityTheory.rgUnnormVec`. -/
theorem rgUnnormVec_vecMul [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    rgUnnormVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0 :=
  rgUnnormVec_vecMul_aux n hQ hirr hne0

/-- Left-annihilation `π ᵥ* Q = 0` for the normalized matrix-geometric stationary distribution
`ProbabilityTheory.rgStationaryVec`. -/
theorem rgStationaryVec_vecMul [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    rgStationaryVec hQ hirr hne0 ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0 := by
  have hsmul : rgStationaryVec hQ hirr hne0 =
      (rgRegConst hQ hirr hne0)⁻¹ • rgUnnormVec hQ hirr hne0 := rfl
  rw [hsmul, Matrix.smul_vecMul, rgUnnormVec_vecMul hQ hirr hne0, smul_zero]

/-- Probability normalization `∑ x, π(x) = 1` for `ProbabilityTheory.rgStationaryVec`. -/
theorem sum_rgStationaryVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    ∑ x : (k : Fin (n + 1)) × Φ k, rgStationaryVec hQ hirr hne0 x = 1 := by
  simp only [rgStationaryVec, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (rgRegConst_pos hQ hirr hne0).ne'

/-- Existence and uniqueness of the strictly positive normalized stationary distribution for
an irreducible finite-level block-tridiagonal continuous-time Markov generator. -/
theorem existsUnique_stationaryVec_blockTridiagGen [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible) :
    ∃! π : (k : Fin (n + 1)) × Φ k → ℝ,
      ((∀ x, 0 < π x) ∧ π ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0 ∧ ∑ x, π x = 1) ∧
        ∀ w : (k : Fin (n + 1)) × Φ k → ℝ,
          w ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0 → w = (∑ x, w x) • π :=
  existsUnique_stationaryVec_of_isMarkovGenerator_of_isBlockIrreducible hQ hirr

/-- Entrywise strict positivity `0 < π(x)` of `ProbabilityTheory.rgStationaryVec`. -/
theorem rgStationaryVec_pos [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (x : (k : Fin (n + 1)) × Φ k) :
    0 < rgStationaryVec hQ hirr hne0 x := by
  obtain ⟨π, ⟨⟨hpos, _, _⟩, huniq⟩, _⟩ :=
    existsUnique_stationaryVec_blockTridiagGen hQ hirr
  have hrg : rgStationaryVec hQ hirr hne0 = π := by
    have h := huniq (rgStationaryVec hQ hirr hne0) (rgStationaryVec_vecMul hQ hirr hne0)
    rwa [sum_rgStationaryVec hQ hirr hne0, one_smul] at h
  rw [hrg]
  exact hpos x

/-- Identification of any normalized left-annihilating vector `π ᵥ* Q = 0` (`∑ x, π(x) = 1`)
with the matrix-geometric stationary distribution `ProbabilityTheory.rgStationaryVec`. -/
theorem stationaryVec_eq_rgStationaryVec [∀ k, Fintype (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0))
    {π : (k : Fin (n + 1)) × Φ k → ℝ}
    (hstat : π ᵥ* blockTridiagGen Q₁ Q₀ Q₂ = 0) (hsum : ∑ x, π x = 1) :
    π = rgStationaryVec hQ hirr hne0 := by
  obtain ⟨πStar, ⟨_, huniq⟩, _⟩ := existsUnique_stationaryVec_blockTridiagGen hQ hirr
  have h1 : π = πStar := by
    have h := huniq π hstat
    rwa [hsum, one_smul] at h
  have h2 : rgStationaryVec hQ hirr hne0 = πStar := by
    have h := huniq (rgStationaryVec hQ hirr hne0) (rgStationaryVec_vecMul hQ hirr hne0)
    rwa [sum_rgStationaryVec hQ hirr hne0, one_smul] at h
  exact h1.trans h2.symm

end StationaryVector

end ProbabilityTheory
