module

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.Queueing.MatrixGeometric
public import PaperLib.Probability.Queueing.QuasiBirthDeath
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Period

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import TauCeti.Probability.Kernel.Invariance

/-!
# Ergodicity, Neuts' Rate Iteration, and Uniformized Kernel of $M/\mathrm{Hypo}/1/\infty$

Matrix resolvent square series, entrywise spectral radius monotonicity, uniqueness of the
continuous-time QBD rate matrix and monotone convergence of Neuts' successive-substitution
iteration, and the complete underloaded/overloaded ergodicity dichotomy and uniformized Markov
kernel bridge for $M/\mathrm{Hypo}/1/\infty$.

## Main declarations

* `Matrix.isUnit_one_sub_of_realSpectralRadius_lt_one`, `Matrix.realSpectralRadius_le_of_nonneg_le`,
  `Matrix.hasSum_nat_add_one_smul_pow_of_realSpectralRadius_lt_one`: invertibility, entrywise
  spectral radius comparison, and second-order Neumann series $\sum_{k=0}^\infty (k + 1) R^k =
  (I - R)^{-2}$.
* `ProbabilityTheory.eq_transpose_hypoRateMatrix_of_isRateMatrix_of_isUnit`,
  `ProbabilityTheory.eq_transpose_hypoRateMatrix_of_isRateMatrix_of_realSpectralRadius_lt_one`,
  `ProbabilityTheory.hypoRateIter`, `ProbabilityTheory.tendsto_hypoRateIter`,
  `ProbabilityTheory.tendsto_linftyOpNorm_sub_hypoRateIter`,
  `ProbabilityTheory.exists_linftyOpNorm_hypoRateIter_sub_lt`: uniqueness of the rate matrix and
  monotone convergence $R_n \uparrow \mathbf{R}(\lambda, \mu)^\top$ of Neuts' iteration.
* `ProbabilityTheory.not_exists_isHypoInfBalanced_hasSum_of_one_le_utilization`,
  `ProbabilityTheory.existsUnique_isHypoInfBalanced_hasSum_iff`,
  `ProbabilityTheory.instMeasurableSpaceHypoQueueInfState`,
  `ProbabilityTheory.instMeasurableSingletonClassHypoQueueInfState`,
  `ProbabilityTheory.hypoInfUniformTransition`, `ProbabilityTheory.hypoInfUniformKernel`,
  `ProbabilityTheory.isPositiveRecurrent_hypoInfUniformKernel_iff`,
  `ProbabilityTheory.tendsto_tvDist_pow_comp_hypoInfUniformKernel`: complete ergodicity dichotomy
  ($\rho(\lambda, \mu) < 1$ iff a stationary probability law exists / the uniformized kernel is
  positive recurrent) and convergence to equilibrium.

## References

* Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia Chang, *Stochastic Performance Modeling for
  Practical Byzantine Fault Tolerance Consensus in Blockchain*, arXiv:2107.00183 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal

private lemma tendsto_sum_finset {α β : Type*} (s : Finset α) {L : Filter β} {f : α → β → ℝ}
    {c : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) L (𝓝 (c a))) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) L (𝓝 (∑ a ∈ s, c a)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [sum_empty] using tendsto_const_nhds
  | cons a s' _ ih =>
    simp only [sum_cons]
    exact (h a (mem_cons_self a s')).add (ih fun b hb ↦ h b (mem_cons_of_mem hb))

namespace Matrix

open PaperLib.Matrix

section SecondOrderNeumann
variable {n : Type*} [Fintype n]

private lemma abs_apply_le_l1OpNorm_aux (M : Matrix n n ℝ) (i j : n) : |M i j| ≤ M.l1OpNorm :=
  (Real.norm_eq_abs (Mᵀ j i)).symm.trans_le (Matrix.norm_apply_le_linfty_opNorm Mᵀ j i)

private lemma pow_nonneg_and_le_of_nonneg_le [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ k i j, 0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> exact ⟨by norm_num, le_rfl⟩
  | k + 1, i, j => by
    have ih := pow_nonneg_and_le_of_nonneg_le hA hAB k
    simp only [pow_succ, Matrix.mul_apply]
    refine ⟨sum_nonneg fun m _ ↦ mul_nonneg (ih i m).1 (hA m j), sum_le_sum fun m _ ↦ ?_⟩
    exact mul_le_mul (ih i m).2 (hAB m j) (hA m j) ((ih i m).1.trans (ih i m).2)

/-- Entrywise monotonicity of `Matrix.realSpectralRadius` on entrywise nonnegative matrices. -/
theorem realSpectralRadius_le_of_nonneg_le {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) : A.realSpectralRadius ≤ B.realSpectralRadius := by
  classical
  have hpow := pow_nonneg_and_le_of_nonneg_le hA hAB
  have hnorm : ∀ k : ℕ, (A ^ k).l1OpNorm ≤ (B ^ k).l1OpNorm := fun k ↦ by
    rw [l1OpNorm_eq_sup_sum, l1OpNorm_eq_sup_sum, NNReal.coe_le_coe]
    refine Finset.sup_mono_fun fun j _ ↦ sum_le_sum fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (hpow k i j).1,
      Real.norm_of_nonneg ((hpow k i j).1.trans (hpow k i j).2)]
    exact (hpow k i j).2
  refine le_of_tendsto_of_tendsto A.tendsto_l1OpNorm_pow_one_div_realSpectralRadius
    B.tendsto_l1OpNorm_pow_one_div_realSpectralRadius (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  exact Real.rpow_le_rpow (A ^ k).l1OpNorm_nonneg (hnorm k) (by positivity)

section Decidable
variable [DecidableEq n]

/-- If $\mathrm{sp}(R) < 1$, then $I - R$ is a unit in `Matrix n n ℝ`. -/
theorem isUnit_one_sub_of_realSpectralRadius_lt_one {R : Matrix n n ℝ}
    (hr : R.realSpectralRadius < 1) : IsUnit (1 - R) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ v : n → ℝ, (1 - R) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hv_eq : v = R *ᵥ v := sub_eq_zero.mp (by simpa only [sub_mulVec, one_mulVec] using hv)
    have hpow : ∀ k : ℕ, v = (R ^ k) *ᵥ v := fun k ↦ by
      induction k with
      | zero => simp only [pow_zero, one_mulVec]
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ← ih, ← hv_eq]
    let p : ℝ := (1 + R.realSpectralRadius) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith [R.realSpectralRadius_nonneg]
    have hp1 : p < 1 := by dsimp only [p]; linarith
    obtain ⟨N, _, hN⟩ := R.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
      (p := p) (by dsimp only [p]; linarith)
    have hle : ∀ k ≥ N, vecL1Norm v ≤ p ^ k * vecL1Norm v := fun k hk ↦ by
      calc vecL1Norm v
          = vecL1Norm ((R ^ k) *ᵥ v) := congr_arg vecL1Norm (hpow k)
        _ ≤ (R ^ k).l1OpNorm * vecL1Norm v := vecL1Norm_mulVec_le (R ^ k) v
        _ ≤ p ^ k * vecL1Norm v := mul_le_mul_of_nonneg_right (hN k hk) (vecL1Norm_nonneg v)
    have hlim : Tendsto (fun k : ℕ ↦ p ^ k * vecL1Norm v) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const _
    have hnorm0 : vecL1Norm v ≤ 0 :=
      ge_of_tendsto (b := vecL1Norm v) hlim (eventually_atTop.mpr ⟨N, hle⟩)
    have hsum0 : ∑ i : n, |v i| = 0 :=
      le_antisymm (vecL1Norm_def v ▸ hnorm0) (sum_nonneg fun i _ ↦ abs_nonneg (v i))
    ext i
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (v j)).mp hsum0 i
      (mem_univ i))
  exact fun u v huv ↦ sub_eq_zero.mp (hker (u - v) (by rw [mulVec_sub, sub_eq_zero.mpr huv]))

/-- **Second-Order Matrix Neumann Series**: if $\mathrm{sp}(R) < 1$ and $(I - R) U = I$, then
$\sum_{k=0}^\infty (k + 1) R^k = U^2$. -/
theorem hasSum_nat_add_one_smul_pow_of_realSpectralRadius_lt_one {R U : Matrix n n ℝ}
    (hr : R.realSpectralRadius < 1) (hRU : (1 - R) * U = 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) • R ^ k) (U ^ 2) := by
  have htel : ∀ N : ℕ, (1 - R) * ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) • R ^ k =
      (∑ k ∈ range N, R ^ k) - (N : ℝ) • R ^ N := fun N ↦ by
    induction N with
    | zero => simp only [range_zero, sum_empty, mul_zero, CharP.cast_eq_zero, zero_smul, sub_zero]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, Matrix.mul_add, ih, mul_smul_comm, sub_mul,
        Matrix.one_mul, ← pow_succ']
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring
  have hpart : ∀ N : ℕ, ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) • R ^ k =
      U * (∑ k ∈ range N, R ^ k) - (N : ℝ) • (U * R ^ N) := fun N ↦ by
    calc ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) • R ^ k
        = (U * (1 - R)) * ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) • R ^ k := by
          rw [mul_eq_one_comm.mp hRU, Matrix.one_mul]
      _ = U * ((1 - R) * ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) • R ^ k) := by rw [Matrix.mul_assoc]
      _ = U * ((∑ k ∈ range N, R ^ k) - (N : ℝ) • R ^ N) := by rw [htel N]
      _ = U * (∑ k ∈ range N, R ^ k) - (N : ℝ) • (U * R ^ N) := by
          rw [Matrix.mul_sub, mul_smul_comm]
  let p : ℝ := (1 + R.realSpectralRadius) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [R.realSpectralRadius_nonneg]
  have hp1 : p < 1 := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := R.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := p) (by dsimp only [p]; linarith)
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * p ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hp0])).summable
  have hs2 : Summable (fun k : ℕ ↦ p ^ k) := summable_geometric_of_lt_one hp0 hp1
  have hs : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * p ^ k) :=
    (hs1.add hs2).congr fun k ↦ by ring
  have hpow0 : ∀ m j : n, Tendsto (fun N : ℕ ↦ (N : ℝ) * (R ^ N) m j) atTop (𝓝 0) := fun m j ↦ by
    refine squeeze_zero_norm' ?_ hs1.tendsto_atTop_zero
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg N), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((R ^ N).abs_apply_le_l1OpNorm_aux m j |>.trans (hN₀ N hN))
      (Nat.cast_nonneg N)
  have hgeom := Matrix.hasSum_pow_of_realSpectralRadius_lt_one hr hRU
  refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
  have hsum_ij : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) • R ^ k) i j) := by
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((R ^ k).abs_apply_le_l1OpNorm_aux i j |>.trans (hN₀ k hk))
      (by positivity)
  rw [hsum_ij.hasSum_iff_tendsto_nat]
  have hUsum : Tendsto (fun N : ℕ ↦ (U * ∑ k ∈ range N, R ^ k) i j) atTop (𝓝 ((U ^ 2) i j)) := by
    rw [sq, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.sum_apply]
    refine tendsto_sum_finset univ fun m _ ↦ ?_
    have hmj := (Pi.hasSum.mp (Pi.hasSum.mp hgeom m) j).summable.hasSum_iff_tendsto_nat.mp
      (Pi.hasSum.mp (Pi.hasSum.mp hgeom m) j)
    simpa only [Matrix.sum_apply] using hmj.const_mul (U i m)
  have hURN : Tendsto (fun N : ℕ ↦ ((N : ℝ) • (U * R ^ N)) i j) atTop (𝓝 0) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
    have hterm : Tendsto (fun N : ℕ ↦ ∑ m : n, U i m * ((N : ℝ) * (R ^ N) m j)) atTop
        (𝓝 (∑ _m : n, (0 : ℝ))) :=
      tendsto_sum_finset univ fun m _ ↦ by
        have hm := (hpow0 m j).const_mul (U i m)
        rwa [mul_zero] at hm
    rw [sum_const_zero] at hterm
    exact hterm.congr fun N ↦ sum_congr rfl fun m _ ↦ (by ring)
  have hdiff : Tendsto
      (fun N : ℕ ↦ (U * ∑ k ∈ range N, R ^ k) i j - ((N : ℝ) • (U * R ^ N)) i j)
      atTop (𝓝 ((U ^ 2) i j)) := by
    simpa only [sub_zero] using hUsum.sub hURN
  exact hdiff.congr fun N ↦ by
    simpa only [Matrix.sub_apply, Matrix.sum_apply] using (congr_fun (congr_fun (hpart N) i) j).symm

end Decidable
end SecondOrderNeumann
end Matrix

namespace ProbabilityTheory

private lemma sum_erase_eq_single {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : b ≠ a)
    (f : α → ℝ) (h : ∀ c, c ≠ a → c ≠ b → f c = 0) : ∑ x ∈ univ.erase a, f x = f b :=
  sum_eq_single b (fun c hc hcb ↦ h c (ne_of_mem_erase hc) hcb)
    fun ha ↦ (ha (mem_erase.mpr ⟨hab, mem_univ b⟩)).elim

private lemma mat_mul_nonneg_aux {J : ℕ} {A B : Matrix (Fin J) (Fin J) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin J) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private lemma mat_mul_le_of_nonneg_le {J : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin J) (Fin J) ℝ}
    (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hA : ∀ i j, A₁ i j ≤ A₂ i j)
    (hB₁ : ∀ i j, 0 ≤ B₁ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) (i j : Fin J) :
    (A₁ * B₁) i j ≤ (A₂ * B₂) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_le_sum fun k _ ↦ mul_le_mul (hA i k) (hB k j) (hB₁ k j) ((hA₁ i k).trans (hA i k))

private lemma hypoQBDUpward_nonneg {J : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (i j : Fin J) :
    0 ≤ hypoQBDUpward J lam i j := by
  rw [hypoQBDUpward_apply]; split_ifs <;> linarith

private lemma hypoQBDDownward_nonneg {J : ℕ} [NeZero J] {μ : Fin J → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (i j : Fin J) : 0 ≤ hypoQBDDownward J μ i j := by
  rw [hypoQBDDownward_apply]; split_ifs <;> [exact hμ i; exact le_rfl]

section RateMatrixUniquenessAndIteration
variable {J : ℕ} [NeZero J]

private lemma hypoQBD_row_sum_zero (lam : ℝ) (μ : Fin J → ℝ) :
    (hypoQBDUpward J lam + hypoQBDIntra lam μ + hypoQBDDownward J μ) *ᵥ (1 : Fin J → ℝ) = 0 := by
  ext i
  simp only [mulVec, dotProduct, Matrix.add_apply, Pi.one_apply, mul_one, Pi.zero_apply,
    hypoQBDUpward_apply, hypoQBDIntra_apply, hypoQBDDownward_apply, sum_add_distrib]
  have hup : (∑ k : Fin J, if i = k then lam else 0) = lam := by
    rw [Fintype.sum_eq_single i (fun k hk ↦ ite_eq_right (fun h ↦ hk h.symm)), ite_eq_left rfl]
  have hintra : (∑ k : Fin J, -hypoPhaseMatrix lam μ k i) =
      -(lam + μ i) + if i.val + 1 < J then μ i else 0 := by
    rw [sum_neg_distrib]
    by_cases hi : i.val + 1 < J
    · let isucc : Fin J := ⟨i.val + 1, hi⟩
      have hne : isucc ≠ i := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [isucc] at hv; omega
      rw [ite_eq_left hi, ← add_sum_erase _ _ (mem_univ i),
        sum_erase_eq_single hne _ fun k hki hks ↦ by
          simp only [hypoPhaseMatrix_apply, hki.symm, ↓reduceIte,
            show i.val + 1 ≠ k.val from fun h ↦ hks (Fin.ext h.symm)]]
      simp only [hypoPhaseMatrix_apply, ↓reduceIte, hne.symm, show i.val + 1 = isucc.val from rfl]
      ring
    · rw [ite_eq_right hi, Fintype.sum_eq_single i fun k hk ↦ by
        simp only [hypoPhaseMatrix_apply, hk.symm, ↓reduceIte, show i.val + 1 ≠ k.val by omega]]
      simp only [hypoPhaseMatrix_apply, ↓reduceIte]
      ring
  have hdown : (∑ k : Fin J, if i.val + 1 = J ∧ k = 0 then μ i else 0) =
      if i.val + 1 < J then 0 else μ i := by
    by_cases hi : i.val + 1 < J
    · rw [ite_eq_left hi]
      exact sum_eq_zero fun k _ ↦ ite_eq_right (fun h ↦ by omega)
    · have hiJ : i.val + 1 = J := by have := i.isLt; omega
      rw [ite_eq_right hi,
        Fintype.sum_eq_single (0 : Fin J) (fun k hk ↦ ite_eq_right (fun h ↦ hk h.2)),
        ite_eq_left ⟨hiJ, rfl⟩]
  rw [hup, hintra, hdown]
  split_ifs <;> ring

/-- **Uniqueness of the QBD Rate Matrix**: any solution $R$ to $A_0 + R A_1 + R^2 A_2 = 0$ with
$I - R$ invertible equals $\mathbf{R}(\lambda, \mu)^\top$. -/
theorem eq_transpose_hypoRateMatrix_of_isRateMatrix_of_isUnit {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) {R : Matrix (Fin J) (Fin J) ℝ}
    (hR : IsRateMatrix (hypoQBDUpward J lam) (hypoQBDIntra lam μ) (hypoQBDDownward J μ) R)
    (hu : IsUnit (1 - R)) : R = (hypoRateMatrix lam μ)ᵀ := by
  let A₀ := hypoQBDUpward J lam
  let A₁ := hypoQBDIntra lam μ
  let A₂ := hypoQBDDownward J μ
  have hquad : R ^ 2 * A₂ = -(A₀ + R * A₁) :=
    eq_neg_of_add_eq_zero_right (isRateMatrix_iff.mp hR)
  have hstep : (1 - R) *ᵥ (A₀ *ᵥ 1 - (R * A₂) *ᵥ 1) = 0 := by
    calc (1 - R) *ᵥ (A₀ *ᵥ 1 - (R * A₂) *ᵥ 1)
        = (A₀ *ᵥ 1 - (R * A₂) *ᵥ 1) - R *ᵥ (A₀ *ᵥ 1 - (R * A₂) *ᵥ 1) := by
          rw [sub_mulVec, one_mulVec]
      _ = A₀ *ᵥ 1 - (R * A₀) *ᵥ 1 - (R * A₂) *ᵥ 1 + (R ^ 2 * A₂) *ᵥ 1 := by
          rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← sq]
          abel
      _ = - (R *ᵥ ((A₀ + A₁ + A₂) *ᵥ 1)) := by
          rw [hquad, neg_mulVec, add_mulVec, add_mulVec, mulVec_add, add_mulVec,
            mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
          abel
      _ = 0 := by rw [hypoQBD_row_sum_zero lam μ, mulVec_zero, neg_zero]
  have hdiff0 : A₀ *ᵥ 1 - (R * A₂) *ᵥ 1 = 0 := by
    have hmul := congr_arg ((1 - R)⁻¹ *ᵥ ·) hstep
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      one_mulVec, mulVec_zero] at hmul
  have hRA₂_ones : (R * A₂) *ᵥ 1 = A₀ *ᵥ 1 := (sub_eq_zero.mp hdiff0).symm
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have hjlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
  have hRA₂_apply : ∀ i j : Fin J,
      (R * A₂) i j = if j = 0 then R i jlast * μ jlast else 0 := fun i j ↦ by
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left rfl, Fintype.sum_eq_single jlast fun k hk ↦ by
        simp only [A₂, hypoQBDDownward_apply,
          show k.val + 1 ≠ J from fun h ↦ hk (Fin.ext (by dsimp [jlast]; omega)),
          false_and, ↓reduceIte, mul_zero]]
      simp only [A₂, hypoQBDDownward_apply, hjlast, and_self, ↓reduceIte]
    · rw [ite_eq_right hj]
      exact sum_eq_zero fun k _ ↦ by
        simp only [A₂, hypoQBDDownward_apply, hj, and_false, ↓reduceIte, mul_zero]
  have hlast_row : ∀ i : Fin J, R i jlast * μ jlast = lam := fun i ↦ by
    have hi := congr_fun hRA₂_ones i
    have hleft : ((R * A₂) *ᵥ 1) i = R i jlast * μ jlast := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one, hRA₂_apply]
      rw [Fintype.sum_eq_single (0 : Fin J) (fun j hj ↦ ite_eq_right (fun h ↦ hj h)),
        ite_eq_left rfl]
    have hright : (A₀ *ᵥ (1 : Fin J → ℝ)) i = lam := by
      simp only [A₀, mulVec, dotProduct, hypoQBDUpward_apply, Pi.one_apply, mul_one]
      rw [Fintype.sum_eq_single i (fun j hj ↦ ite_eq_right (fun h ↦ hj h.symm)), ite_eq_left rfl]
    linarith
  have hRA₂_eq : R * A₂ = lam • (hypoRankOneRowZero J)ᵀ := by
    ext i j
    rw [hRA₂_apply i j, hlast_row i, Matrix.smul_apply, transpose_apply, hypoRankOneRowZero_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hRM : R * (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)ᵀ =
      lam • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    have hq := isRateMatrix_iff.mp hR
    have hsub : (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)ᵀ =
        -A₁ - lam • (hypoRankOneRowZero J)ᵀ := by
      dsimp only [A₁]
      rw [transpose_sub, transpose_smul, hypoQBDIntra_def, neg_neg]
    rw [hsub, Matrix.mul_sub, Matrix.mul_neg, ← hRA₂_eq, ← Matrix.mul_assoc, ← sq]
    have hA₀ : A₀ = lam • (1 : Matrix (Fin J) (Fin J) ℝ) := rfl
    rw [← hA₀]
    calc -(R * A₁) - R ^ 2 * A₂
        = -(R * A₁) - R ^ 2 * A₂ + (A₀ + R * A₁ + R ^ 2 * A₂) := by rw [hq, add_zero]
      _ = A₀ := by abel
  have htrans : (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)ᵀ * (hypoRateMatrix lam μ)ᵀ =
      lam • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    have ht := congr_arg Matrix.transpose (hypoRateMatrix_mul_hypoPhaseMatrix_sub hlam hμ)
    rwa [transpose_mul, transpose_smul, transpose_one] at ht
  have hsmul : lam • R = lam • (hypoRateMatrix lam μ)ᵀ := by
    calc lam • R
        = R * (lam • (1 : Matrix (Fin J) (Fin J) ℝ)) := by rw [mul_smul_comm, Matrix.mul_one]
      _ = R * ((hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)ᵀ * (hypoRateMatrix lam μ)ᵀ) :=
          by rw [htrans]
      _ = (R * (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)ᵀ) * (hypoRateMatrix lam μ)ᵀ :=
          by rw [Matrix.mul_assoc]
      _ = (lam • (1 : Matrix (Fin J) (Fin J) ℝ)) * (hypoRateMatrix lam μ)ᵀ := by rw [hRM]
      _ = lam • (hypoRateMatrix lam μ)ᵀ := by rw [smul_mul_assoc, Matrix.one_mul]
  exact smul_right_inj hlam.ne' |>.mp hsmul

/-- **Spectral Uniqueness of the QBD Rate Matrix**: any solution $R$ to $A_0 + R A_1 + R^2 A_2 = 0$
with $\mathrm{sp}(R) < 1$ equals $\mathbf{R}(\lambda, \mu)^\top$. -/
theorem eq_transpose_hypoRateMatrix_of_isRateMatrix_of_realSpectralRadius_lt_one {lam : ℝ}
    {μ : Fin J → ℝ} (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) {R : Matrix (Fin J) (Fin J) ℝ}
    (hR : IsRateMatrix (hypoQBDUpward J lam) (hypoQBDIntra lam μ) (hypoQBDDownward J μ) R)
    (hr : R.realSpectralRadius < 1) : R = (hypoRateMatrix lam μ)ᵀ :=
  eq_transpose_hypoRateMatrix_of_isRateMatrix_of_isUnit hlam hμ hR
    (Matrix.isUnit_one_sub_of_realSpectralRadius_lt_one hr)

/-- Neuts' successive-substitution matrix sequence $R_0 = 0$,
$R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$ for the $M/\mathrm{Hypo}/1/\infty$ QBD generator. -/
noncomputable def hypoRateIter (lam : ℝ) (μ : Fin J → ℝ) : ℕ → Matrix (Fin J) (Fin J) ℝ
  | 0 => 0
  | n + 1 =>
      ((hypoRateIter lam μ n) ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
        (hypoPhaseInv lam μ)ᵀ

/-- Initial iterate $R_0 = 0$ of `ProbabilityTheory.hypoRateIter`. -/
@[simp, grind =] lemma hypoRateIter_zero (lam : ℝ) (μ : Fin J → ℝ) :
    hypoRateIter lam μ 0 = 0 := rfl

/-- Recursive step of `ProbabilityTheory.hypoRateIter`. -/
@[simp, grind =] lemma hypoRateIter_succ (lam : ℝ) (μ : Fin J → ℝ) (n : ℕ) :
    hypoRateIter lam μ (n + 1) =
      ((hypoRateIter lam μ n) ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
        (hypoPhaseInv lam μ)ᵀ := rfl

end RateMatrixUniquenessAndIteration

private lemma transpose_hypoPhaseInv_mul_transpose_hypoPhaseMatrix {J : ℕ} {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    (hypoPhaseInv lam μ)ᵀ * (hypoPhaseMatrix lam μ)ᵀ = 1 := by
  have ht := congr_arg Matrix.transpose (hypoPhaseMatrix_mul_hypoPhaseInv hlam hμ)
  rwa [transpose_mul, transpose_one] at ht

/-- Explicit inverse identity $(-A_1)^{-1} = B^{-1}(\lambda, \mu)^\top$ for $\lambda \ge 0$ and
$\mu_j > 0$. -/
theorem inv_neg_hypoQBDIntra {J : ℕ} {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam)
    (hμ : ∀ j, 0 < μ j) :
    (-hypoQBDIntra lam μ)⁻¹ = (hypoPhaseInv lam μ)ᵀ := by
  rw [hypoQBDIntra_def, neg_neg]
  exact Matrix.inv_eq_right_inv
    (mul_eq_one_comm.mp (transpose_hypoPhaseInv_mul_transpose_hypoPhaseMatrix hlam hμ))

section RateMatrixUniquenessAndIteration2
variable {J : ℕ} [NeZero J]

/-- Equivalent inverse-matrix form $R_{n+1} = (R_n^2 A_2 + A_0)(-A_1)^{-1}$ of
`ProbabilityTheory.hypoRateIter`. -/
theorem hypoRateIter_succ_eq_inv {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j)
    (n : ℕ) :
    hypoRateIter lam μ (n + 1) =
      ((hypoRateIter lam μ n) ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
        (-hypoQBDIntra lam μ)⁻¹ := by
  rw [hypoRateIter_succ, inv_neg_hypoQBDIntra hlam hμ]

/-- Entrywise nonnegativity $0 \le R_n$ of Neuts' rate iterates. -/
theorem hypoRateIter_nonneg {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    ∀ n i j, 0 ≤ hypoRateIter lam μ n i j
  | 0, i, j => le_rfl
  | n + 1, i, j => by
    have ih := hypoRateIter_nonneg hlam hμ n
    have hsq_nn : ∀ a b, 0 ≤ ((hypoRateIter lam μ n) ^ 2) a b := fun a b ↦ by
      rw [sq]; exact mat_mul_nonneg_aux ih ih a b
    rw [hypoRateIter_succ]
    refine mat_mul_nonneg_aux (fun a b ↦ add_nonneg (mat_mul_nonneg_aux hsq_nn
      (hypoQBDDownward_nonneg fun k ↦ (hμ k).le) a b) (hypoQBDUpward_nonneg hlam a b))
      (fun a b ↦ hypoPhaseInv_nonneg hlam hμ b a) i j

/-- Stepwise entrywise monotonicity $R_n \le R_{n+1}$ of Neuts' rate iterates. -/
theorem hypoRateIter_mono_succ {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    ∀ n i j, hypoRateIter lam μ n i j ≤ hypoRateIter lam μ (n + 1) i j
  | 0, i, j => hypoRateIter_nonneg hlam hμ 1 i j
  | n + 1, i, j => by
    have ih := hypoRateIter_mono_succ hlam hμ n
    have hnn := hypoRateIter_nonneg hlam hμ n
    have hsq_nn : ∀ a b, 0 ≤ ((hypoRateIter lam μ n) ^ 2) a b := fun a b ↦ by
      rw [sq]; exact mat_mul_nonneg_aux hnn hnn a b
    have hsq_le : ∀ a b, ((hypoRateIter lam μ n) ^ 2) a b ≤
        ((hypoRateIter lam μ (n + 1)) ^ 2) a b := fun a b ↦ by
      rw [sq, sq]; exact mat_mul_le_of_nonneg_le hnn ih hnn ih a b
    rw [hypoRateIter_succ, hypoRateIter_succ]
    refine mat_mul_le_of_nonneg_le
      (fun a b ↦ add_nonneg (mat_mul_nonneg_aux hsq_nn
        (hypoQBDDownward_nonneg fun k ↦ (hμ k).le) a b) (hypoQBDUpward_nonneg hlam a b))
      (fun a b ↦ add_le_add_left (mat_mul_le_of_nonneg_le hsq_nn hsq_le
        (hypoQBDDownward_nonneg fun k ↦ (hμ k).le) (fun _ _ ↦ le_rfl) a b) _)
      (fun a b ↦ hypoPhaseInv_nonneg hlam hμ b a) (fun _ _ ↦ le_rfl) i j

/-- General entrywise monotonicity $m \le n \implies R_m \le R_n$ of `hypoRateIter`. -/
theorem hypoRateIter_mono {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j)
    {m n : ℕ} (hmn : m ≤ n) (i j : Fin J) :
    hypoRateIter lam μ m i j ≤ hypoRateIter lam μ n i j := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hypoRateIter_mono_succ hlam hμ _ i j)

private lemma transpose_hypoRateMatrix_fixed_point {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    (hypoRateMatrix lam μ)ᵀ =
      (((hypoRateMatrix lam μ)ᵀ) ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
        (hypoPhaseInv lam μ)ᵀ := by
  let R := (hypoRateMatrix lam μ)ᵀ
  have hq := qbd_quadratic_hypoRateMatrix hlam hμ
  have h1 : R * (hypoPhaseMatrix lam μ)ᵀ = R ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam := by
    rw [hypoQBDIntra_def, Matrix.mul_neg] at hq
    calc R * (hypoPhaseMatrix lam μ)ᵀ
        = R * (hypoPhaseMatrix lam μ)ᵀ +
            (hypoQBDUpward J lam + -(R * (hypoPhaseMatrix lam μ)ᵀ) +
              R ^ 2 * hypoQBDDownward J μ) := by rw [hq, add_zero]
      _ = R ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam := by abel
  calc R
      = R * 1 := (Matrix.mul_one R).symm
    _ = R * ((hypoPhaseMatrix lam μ)ᵀ * (hypoPhaseInv lam μ)ᵀ) := by
        rw [← transpose_mul, mul_eq_one_comm.mp (hypoPhaseMatrix_mul_hypoPhaseInv hlam.le hμ),
          transpose_one]
    _ = (R * (hypoPhaseMatrix lam μ)ᵀ) * (hypoPhaseInv lam μ)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (R ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) * (hypoPhaseInv lam μ)ᵀ := by rw [h1]

/-- Entrywise upper bound $R_n \le \mathbf{R}(\lambda, \mu)^\top$ for all $n \in \mathbb{N}$. -/
theorem hypoRateIter_le_transpose_hypoRateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    ∀ n i j, hypoRateIter lam μ n i j ≤ (hypoRateMatrix lam μ)ᵀ i j
  | 0, i, j => (hypoRateMatrix_pos hlam hμ j i).le
  | n + 1, i, j => by
    have ih := hypoRateIter_le_transpose_hypoRateMatrix hlam hμ n
    have hnn := hypoRateIter_nonneg hlam.le hμ n
    have hsq_nn : ∀ a b, 0 ≤ ((hypoRateIter lam μ n) ^ 2) a b := fun a b ↦ by
      rw [sq]; exact mat_mul_nonneg_aux hnn hnn a b
    have hsq_le : ∀ a b, ((hypoRateIter lam μ n) ^ 2) a b ≤
        (((hypoRateMatrix lam μ)ᵀ) ^ 2) a b := fun a b ↦ by
      rw [sq, sq]; exact mat_mul_le_of_nonneg_le hnn ih hnn ih a b
    rw [hypoRateIter_succ, transpose_hypoRateMatrix_fixed_point hlam hμ]
    refine mat_mul_le_of_nonneg_le
      (fun a b ↦ add_nonneg (mat_mul_nonneg_aux hsq_nn
        (hypoQBDDownward_nonneg fun k ↦ (hμ k).le) a b) (hypoQBDUpward_nonneg hlam.le a b))
      (fun a b ↦ add_le_add_left (mat_mul_le_of_nonneg_le hsq_nn hsq_le
        (hypoQBDDownward_nonneg fun k ↦ (hμ k).le) (fun _ _ ↦ le_rfl) a b) _)
      (fun a b ↦ hypoPhaseInv_nonneg hlam.le hμ b a) (fun _ _ ↦ le_rfl) i j

/-- **Entrywise Monotone Convergence of Neuts' Iteration**: under `IsHypoQueueUnderloaded`,
$R_n(i, j) \uparrow \mathbf{R}(\lambda, \mu)^\top(i, j)$ as $n \to \infty$. -/
theorem tendsto_hypoRateIter {lam : ℝ} {μ : Fin J → ℝ} (h : IsHypoQueueUnderloaded lam μ)
    (i j : Fin J) :
    Tendsto (fun n : ℕ ↦ hypoRateIter lam μ n i j) atTop (𝓝 ((hypoRateMatrix lam μ)ᵀ i j)) := by
  let Rlim : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun a b ↦ ⨆ n : ℕ, hypoRateIter lam μ n a b
  have hconv : ∀ a b : Fin J, Tendsto (fun n : ℕ ↦ hypoRateIter lam μ n a b) atTop (𝓝 (Rlim a b)) :=
    fun a b ↦ tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun n ↦ hypoRateIter_mono_succ h.lam_pos.le h.mu_pos n a b)
      ⟨(hypoRateMatrix lam μ)ᵀ a b, fun y ⟨n, hn⟩ ↦
        hn ▸ hypoRateIter_le_transpose_hypoRateMatrix h.lam_pos h.mu_pos n a b⟩
  have hRlim_nn : ∀ a b : Fin J, 0 ≤ Rlim a b := fun a b ↦
    (hypoRateIter_nonneg h.lam_pos.le h.mu_pos 0 a b).trans
      (le_ciSup ⟨(hypoRateMatrix lam μ)ᵀ a b, fun y ⟨n, hn⟩ ↦
        hn ▸ hypoRateIter_le_transpose_hypoRateMatrix h.lam_pos h.mu_pos n a b⟩ 0)
  have hRlim_le : ∀ a b : Fin J, Rlim a b ≤ (hypoRateMatrix lam μ)ᵀ a b := fun a b ↦
    ciSup_le fun n ↦ hypoRateIter_le_transpose_hypoRateMatrix h.lam_pos h.mu_pos n a b
  have hstep_lim : ∀ a b : Fin J, Tendsto (fun n : ℕ ↦ hypoRateIter lam μ (n + 1) a b) atTop
      (𝓝 ((((Rlim ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
        (hypoPhaseInv lam μ)ᵀ)) a b)) := fun a b ↦ by
    simp only [hypoRateIter_succ, sq, Matrix.mul_apply, Matrix.add_apply]
    refine tendsto_sum_finset univ fun k _ ↦ ?_
    refine Tendsto.mul_const _ (Tendsto.add ?_ tendsto_const_nhds)
    refine tendsto_sum_finset univ fun l _ ↦ Tendsto.mul_const _ ?_
    exact tendsto_sum_finset univ fun m _ ↦ (hconv a m).mul (hconv m l)
  have hfp : Rlim = (Rlim ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) *
      (hypoPhaseInv lam μ)ᵀ := by
    ext a b
    exact tendsto_nhds_unique ((hconv a b).comp (tendsto_add_atTop_nat 1)) (hstep_lim a b)
  have hrate : IsRateMatrix (hypoQBDUpward J lam) (hypoQBDIntra lam μ) (hypoQBDDownward J μ)
      Rlim := by
    rw [isRateMatrix_iff]
    have hm := congr_arg (· * (hypoPhaseMatrix lam μ)ᵀ) hfp
    rw [Matrix.mul_assoc,
      transpose_hypoPhaseInv_mul_transpose_hypoPhaseMatrix h.lam_pos.le h.mu_pos,
      Matrix.mul_one] at hm
    rw [hypoQBDIntra_def, Matrix.mul_neg]
    calc hypoQBDUpward J lam + -(Rlim * (hypoPhaseMatrix lam μ)ᵀ) + Rlim ^ 2 * hypoQBDDownward J μ
        = hypoQBDUpward J lam + -(Rlim ^ 2 * hypoQBDDownward J μ + hypoQBDUpward J lam) +
            Rlim ^ 2 * hypoQBDDownward J μ := by rw [← hm]
      _ = 0 := by abel
  have hsp : Rlim.realSpectralRadius < 1 :=
    (Matrix.realSpectralRadius_le_of_nonneg_le hRlim_nn hRlim_le).trans_lt
      (by simpa only [Matrix.realSpectralRadius_transpose] using
        realSpectralRadius_hypoRateMatrix_lt_one h)
  have heq : Rlim = (hypoRateMatrix lam μ)ᵀ :=
    eq_transpose_hypoRateMatrix_of_isRateMatrix_of_realSpectralRadius_lt_one h.lam_pos h.mu_pos
      hrate hsp
  exact heq ▸ hconv i j

/-- **Operator-Norm Convergence of Neuts' Iteration**: under `IsHypoQueueUnderloaded`,
$\|\mathbf{R}(\lambda, \mu)^\top - R_n\|_\infty \to 0$ as $n \to \infty$. -/
theorem tendsto_linftyOpNorm_sub_hypoRateIter {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    Tendsto (fun n : ℕ ↦ ((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ n).linftyOpNorm)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hentry : ∀ i j : Fin J, ∃ N : ℕ, ∀ n ≥ N,
      |(hypoRateMatrix lam μ)ᵀ i j - hypoRateIter lam μ n i j| < ε / (J : ℝ) := fun i j ↦ by
    have hlim := Metric.tendsto_atTop.mp (tendsto_hypoRateIter h i j)
      (ε / (J : ℝ)) (div_pos hε hJ_pos)
    obtain ⟨N, hN⟩ := hlim
    exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hN n hn⟩
  choose N hN using hentry
  let Nmax : ℕ := univ.sup fun i : Fin J ↦ univ.sup fun j : Fin J ↦ N i j
  refine ⟨Nmax, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ n).linftyOpNorm_nonneg),
    Matrix.linftyOpNorm_def]
  let εnn : ℝ≥0 := ⟨ε, hε.le⟩
  have hεnn : (0 : ℝ≥0) < εnn := NNReal.coe_pos.mp hε
  have hsup : (univ.sup fun i : Fin J ↦ ∑ j : Fin J,
      ‖((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ n) i j‖₊) < εnn := by
    refine (Finset.sup_lt_iff hεnn).mpr fun i _ ↦ ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sum]
    calc ∑ j : Fin J, ‖((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ n) i j‖
        < ∑ _j : Fin J, ε / (J : ℝ) := by
          refine sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ ?_
          simp only [Matrix.sub_apply, Real.norm_eq_abs]
          exact hN i j n (le_trans (le_trans (Finset.le_sup (mem_univ j))
            (Finset.le_sup (f := fun a : Fin J ↦ univ.sup fun b : Fin J ↦ N a b) (mem_univ i))) hn)
      _ = ε := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hJ_pos.ne']
  exact NNReal.coe_lt_coe.mpr hsup

/-- **Stopping Criterion Existence**: under `IsHypoQueueUnderloaded`, for every $\varepsilon > 0$
there exists $n \ge 1$ with $\|R_{n+1} - R_n\|_\infty < \varepsilon$. -/
theorem exists_linftyOpNorm_hypoRateIter_sub_lt {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ (hypoRateIter lam μ (n + 1) - hypoRateIter lam μ n).linftyOpNorm < ε := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_linftyOpNorm_sub_hypoRateIter h) (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := hlim
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  let n := max N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn1 : N ≤ n + 1 := hnN.trans (Nat.le_succ n)
  have hsub1 := hN n hnN
  have hsub2 := hN (n + 1) hn1
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ n).linftyOpNorm_nonneg)] at hsub1
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (((hypoRateMatrix lam μ)ᵀ - hypoRateIter lam μ (n + 1)).linftyOpNorm_nonneg)]
    at hsub2
  let R := (hypoRateMatrix lam μ)ᵀ
  have htri : (hypoRateIter lam μ (n + 1) - hypoRateIter lam μ n).linftyOpNorm ≤
      (R - hypoRateIter lam μ n).linftyOpNorm + (R - hypoRateIter lam μ (n + 1)).linftyOpNorm := by
    have heq : hypoRateIter lam μ (n + 1) - hypoRateIter lam μ n =
        (R - hypoRateIter lam μ n) - (R - hypoRateIter lam μ (n + 1)) := by abel
    have hnorm := @norm_sub_le _
      Matrix.linftyOpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup
      (R - hypoRateIter lam μ n) (R - hypoRateIter lam μ (n + 1))
    rw [← heq] at hnorm
    exact hnorm
  linarith

end RateMatrixUniquenessAndIteration2

section UniformizationGeneral
variable {J : ℕ}

/-- Uniformization rate $\gamma(\lambda, \mu) = \lambda + \sum_j \mu_j + 1$ for
$M/\mathrm{Hypo}/1/\infty$. -/
noncomputable def hypoInfUniformRate (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  lam + ∑ j : Fin J, μ j + 1

/-- Definitional evaluation of `ProbabilityTheory.hypoInfUniformRate`. -/
@[simp, grind =] lemma hypoInfUniformRate_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoInfUniformRate lam μ = lam + ∑ j : Fin J, μ j + 1 := rfl

/-- Strict positivity of `ProbabilityTheory.hypoInfUniformRate` for $\lambda, \mu_j \ge 0$. -/
lemma hypoInfUniformRate_pos {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    0 < hypoInfUniformRate lam μ := by
  rw [hypoInfUniformRate_apply]; linarith [sum_nonneg fun j (_ : j ∈ univ) ↦ hμ j]

end UniformizationGeneral

section ErgodicityDichotomyAndKernel
variable {J : ℕ} [NeZero J]

private lemma hypoInfBalanceResidual_some_add_mulVec (lam : ℝ) (μ : Fin J → ℝ)
    (ν : HypoQueueInfState J → ℝ) (n : ℕ) (j : Fin J) :
    let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
    hypoInfBalanceResidual lam μ ν (some (n, j)) + ((hypoPhaseMatrix lam μ -
      lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) j =
      lam * hypoMeasureLevelVec ν n j + if j = 0 then μ jlast * hypoMeasureLevelVec ν (n + 2) jlast
        - lam * ∑ i, hypoMeasureLevelVec ν (n + 1) i else 0 := by
  intro jlast; rw [sub_mulVec, Pi.sub_apply, hypoPhaseMatrix_mulVec]; by_cases hj : 0 < j.val
  · have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
    have he0 : ((lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) j = 0 := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, hypoRankOneRowZero_apply, hj0, ↓reduceIte,
        smul_zero, zero_mul, sum_const_zero]
    rw [hypoInfBalanceResidual_some_of_pos lam μ ν n hj, dite_eq_left hj, ite_eq_right hj0, he0]
    simp only [hypoMeasureLevelVec_succ]; ring
  · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj); subst hj0
    have he0 : ((lam • hypoRankOneRowZero J) *ᵥ hypoMeasureLevelVec ν (n + 1)) 0 =
        lam * ∑ i, hypoMeasureLevelVec ν (n + 1) i := by
      simp only [mulVec, dotProduct, Matrix.smul_apply, hypoRankOneRowZero_apply, ↓reduceIte,
        smul_eq_mul, mul_one, ← mul_sum]
    rw [hypoInfBalanceResidual_some_zero, dite_eq_right hj, ite_eq_left rfl, he0]
    simp only [hypoMeasureLevelVec_succ, jlast]; ring

/-- Matrix-geometric level characterization of `IsHypoInfBalanced` for all $\lambda, \mu_j > 0$.
-/
theorem isHypoInfBalanced_iff_level_rateMatrix {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (ν : HypoQueueInfState J → ℝ) :
    IsHypoInfBalanced lam μ ν ↔ ∀ n : ℕ, hypoMeasureLevelVec ν (n + 1) =
      ν none • (((hypoRateMatrix lam μ) ^ (n + 1)) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) := by
  rw [isHypoInfBalanced_iff_hypoInfBalanceResidual]
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  set M := hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J; set R := hypoRateMatrix lam μ
  set u := hypoMeasureLevelVec ν
  have h0_eq : u 0 = ν none • Pi.single (0 : Fin J) (1 : ℝ) := by
    ext j; simp only [u, hypoMeasureLevelVec_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hsum_sub : ∀ w : Fin J → ℝ, ∑ j, (M *ᵥ w) j = μ jlast * w jlast := fun w ↦ by
    have hd := dotProduct_mulVec (fun _ : Fin J ↦ (1 : ℝ)) M w
    simp only [dotProduct, one_mul, M, ones_vecMul_hypoPhaseMatrix_sub] at hd
    rw [hd, sum_eq_single jlast (fun i _ hi ↦ by
      rw [ite_eq_right fun h ↦ hi (Fin.ext (by dsimp [jlast]; omega)), zero_mul])
      (fun h ↦ (h (mem_univ jlast)).elim)]
    have hlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J); rw [ite_eq_left hlast]
  constructor
  · intro hstat
    have hflux : ∀ n, μ jlast * u (n + 1) jlast = lam * ∑ j, u n j := fun n ↦ by
      induction n with
      | zero =>
        have h0 := hstat none; rw [hypoInfBalanceResidual_none] at h0
        simp only [u, hypoMeasureLevelVec_zero, sum_ite_eq', mem_univ, ↓reduceIte,
          hypoMeasureLevelVec_succ, jlast]; linarith
      | succ n ih =>
        have hs := congr_arg (∑ j, · j) (funext (hypoInfBalanceResidual_some_add_mulVec lam μ ν n))
        simp only [sum_add_distrib, hstat (some (n, _)), zero_add, ← mul_sum, sum_ite_eq',
          mem_univ, ↓reduceIte] at hs
        rw [show ∑ x, ((hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) *ᵥ
          hypoMeasureLevelVec ν (n + 1)) x = μ jlast * u (n + 1) jlast from hsum_sub (u (n + 1))]
          at hs
        dsimp only [jlast, u] at hs ih ⊢; linarith
    have hstep : ∀ n, u (n + 1) = R *ᵥ u n := fun n ↦ by
      have hlin : M *ᵥ u (n + 1) = lam • u n := by
        ext j; have hrel := hypoInfBalanceResidual_some_add_mulVec lam μ ν n j
        have hfn := hflux (n + 1); dsimp only [jlast, u] at hrel hfn
        rw [hstat (some (n, j)), zero_add, hfn, sub_self, ite_self, add_zero] at hrel
        simpa only [Pi.smul_apply, smul_eq_mul] using hrel
      have hm := congr_arg (R *ᵥ ·) hlin
      rw [mulVec_mulVec, hypoRateMatrix_mul_hypoPhaseMatrix_sub hlam hμ, smul_mulVec, one_mulVec,
        mulVec_smul] at hm
      ext j; exact mul_left_cancel₀ hlam.ne' (congr_fun hm j)
    intro n; induction n with
    | zero => rw [hstep 0, h0_eq, pow_one, mulVec_smul]
    | succ n ih => rw [hstep (n + 1), ih, mulVec_smul, mulVec_mulVec, ← pow_succ']
  · intro hrec
    have hstep : ∀ n, u (n + 1) = R *ᵥ u n := fun n ↦ by
      rcases n with _ | m
      · rw [hrec 0, h0_eq, pow_one, mulVec_smul]
      · rw [hrec (m + 1), hrec m, mulVec_smul, mulVec_mulVec, ← pow_succ']
    intro y; rcases y with _ | ⟨n, j⟩
    · rw [hypoInfBalanceResidual_none]
      have hfl := mu_last_mul_hypoRateMatrix_mulVec hlam hμ (u 0); rw [← hstep 0] at hfl
      simp only [u, hypoMeasureLevelVec_succ, hypoMeasureLevelVec_zero, sum_ite_eq', mem_univ,
        ↓reduceIte] at hfl
      linarith
    · have hrel := hypoInfBalanceResidual_some_add_mulVec lam μ ν n j
      have hfl := mu_last_mul_hypoRateMatrix_mulVec hlam hμ (u (n + 1))
      rw [← hstep (n + 1)] at hfl; have hBR : (M *ᵥ u (n + 1)) j = lam * u n j := by
        rw [hstep n, mulVec_mulVec, hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ, smul_mulVec,
          one_mulVec, Pi.smul_apply, smul_eq_mul]
      change hypoInfBalanceResidual lam μ ν (some (n, j)) + (M *ᵥ u (n + 1)) j =
        lam * u n j + if j = 0 then μ jlast * u (n + 2) jlast - lam * ∑ i, u (n + 1) i else 0
        at hrel
      rw [hBR, hfl, sub_self, ite_self, add_zero] at hrel; linarith

private lemma residualServiceWeight_vecMul_hypoPhaseMatrix_sub {lam : ℝ} {μ : Fin J → ℝ}
    (hμ : ∀ j, 0 < μ j) (k : Fin J) :
    ((fun i : Fin J ↦ ∑ m ∈ Ici i, (μ m)⁻¹) ᵥ*
      (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) k =
      1 - hypoQueueUtilization lam μ + lam * ∑ m ∈ Ici k, (μ m)⁻¹ := by
  let w : Fin J → ℝ := fun i ↦ ∑ m ∈ Ici i, (μ m)⁻¹
  change (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) k =
    1 - hypoQueueUtilization lam μ + lam * w k
  simp only [vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    sum_sub_distrib]
  have hrank : ∑ j : Fin J, w j * (lam * hypoRankOneRowZero J j k) = lam * w 0 := by
    rw [Fintype.sum_eq_single (0 : Fin J) fun j hj ↦ by
      simp only [hypoRankOneRowZero_apply, hj, ↓reduceIte, mul_zero]]
    simp only [hypoRankOneRowZero_apply, ↓reduceIte, mul_one, mul_comm]
  have hw0 : lam * w 0 = hypoQueueUtilization lam μ := by
    rw [hypoQueueUtilization_apply]
    congr 1; exact sum_congr (by ext m; simp only [mem_Ici, Fin.zero_le, mem_univ]) fun _ _ ↦ rfl
  have hphase : ∑ j : Fin J, w j * hypoPhaseMatrix lam μ j k = lam * w k + 1 := by
    by_cases hk : k.val + 1 < J
    · let ks : Fin J := ⟨k.val + 1, hk⟩
      have hne : ks ≠ k := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [ks] at hv; omega
      rw [← add_sum_erase _ _ (mem_univ k), sum_erase_eq_single hne _ fun j hjk hjks ↦ by
        have hne_s : k.val + 1 ≠ j.val := fun hs ↦ hjks (Fin.ext hs.symm)
        simp only [hypoPhaseMatrix_apply, hjk.symm, ↓reduceIte, hne_s, mul_zero]]
      simp only [hypoPhaseMatrix_apply, ↓reduceIte, hne.symm, show k.val + 1 = ks.val from rfl]
      have hIci : Ici k = insert k (Ici ks) := by
        ext m; simp only [mem_Ici, mem_insert, ← Fin.val_fin_le, Fin.ext_iff, ks]; omega
      have hk_not : k ∉ Ici ks := by simp only [mem_Ici, ← Fin.val_fin_le, ks]; omega
      have hdiff : w k - w ks = (μ k)⁻¹ := by
        dsimp only [w]; rw [hIci, sum_insert hk_not]; ring
      have hmul1 : (w k - w ks) * μ k = 1 := by rw [hdiff, inv_mul_cancel₀ (hμ k).ne']
      linear_combination hmul1
    · rw [Fintype.sum_eq_single k fun j hjk ↦ by
        have hne_s : k.val + 1 ≠ j.val := by have := j.isLt; omega
        simp only [hypoPhaseMatrix_apply, hjk.symm, ↓reduceIte, hne_s, mul_zero]]
      simp only [hypoPhaseMatrix_apply, ↓reduceIte]
      have hIci : Ici k = {k} := by
        ext m; simp only [mem_Ici, mem_singleton, ← Fin.val_fin_le, Fin.ext_iff]
        have := m.isLt; omega
      have hwk : w k = (μ k)⁻¹ := by dsimp only [w]; rw [hIci, sum_singleton]
      have hmul1 : w k * μ k = 1 := by rw [hwk, inv_mul_cancel₀ (hμ k).ne']
      linear_combination hmul1
  rw [hphase, hrank, hw0]
  ring

private lemma residualServiceWeight_dotProduct_pow_le {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (hρ : 1 ≤ hypoQueueUtilization lam μ) (n : ℕ) :
    (∑ m : Fin J, (μ m)⁻¹) ≤
      (fun i : Fin J ↦ ∑ m ∈ Ici i, (μ m)⁻¹) ⬝ᵥ
        (((hypoRateMatrix lam μ) ^ n) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)) := by
  let w : Fin J → ℝ := fun i ↦ ∑ m ∈ Ici i, (μ m)⁻¹
  let u : ℕ → Fin J → ℝ := fun m ↦ ((hypoRateMatrix lam μ) ^ m) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)
  have hu_nn : ∀ m k, 0 ≤ u m k := fun m ↦ by
    induction m with
    | zero =>
      intro k; simp only [u, pow_zero, one_mulVec, Pi.single_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro k
      have hstep : u (m + 1) = hypoRateMatrix lam μ *ᵥ u m := by
        simp only [u, pow_succ', mulVec_mulVec]
      rw [hstep, mulVec, dotProduct]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hypoRateMatrix_pos hlam hμ k i).le (ih i)
  have hmono : ∀ m, w ⬝ᵥ u m ≤ w ⬝ᵥ u (m + 1) := fun m ↦ by
    have hstep : (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) *ᵥ u (m + 1) = lam • u m := by
      have hu1 : u (m + 1) = hypoRateMatrix lam μ *ᵥ u m := by
        simp only [u, pow_succ', mulVec_mulVec]
      rw [hu1, mulVec_mulVec, hypoPhaseMatrix_sub_mul_hypoRateMatrix hlam hμ,
        smul_mulVec, one_mulVec]
    have hdot : lam * (w ⬝ᵥ u m) =
        (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) ⬝ᵥ u (m + 1) := by
      calc lam * (w ⬝ᵥ u m)
          = w ⬝ᵥ (lam • u m) := by rw [dotProduct_smul, smul_eq_mul]
        _ = w ⬝ᵥ ((hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J) *ᵥ u (m + 1)) := by
            rw [hstep]
        _ = (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) ⬝ᵥ u (m + 1) :=
            dotProduct_mulVec _ _ _
    have hrhs : (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) ⬝ᵥ u (m + 1) =
        (1 - hypoQueueUtilization lam μ) * (∑ k : Fin J, u (m + 1) k) + lam * (w ⬝ᵥ u (m + 1)) := by
      rw [dotProduct]
      have hterm : ∀ k : Fin J,
          (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) k * u (m + 1) k =
            (1 - hypoQueueUtilization lam μ) * u (m + 1) k + lam * (w k * u (m + 1) k) := fun k ↦ by
        have hk := residualServiceWeight_vecMul_hypoPhaseMatrix_sub (lam := lam) hμ k
        change (w ᵥ* (hypoPhaseMatrix lam μ - lam • hypoRankOneRowZero J)) k =
          1 - hypoQueueUtilization lam μ + lam * w k at hk
        rw [hk]; ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum, dotProduct]
    have hdiff : lam * (w ⬝ᵥ u (m + 1) - w ⬝ᵥ u m) =
        (hypoQueueUtilization lam μ - 1) * ∑ k : Fin J, u (m + 1) k := by
      linarith
    have hnonneg : 0 ≤ lam * (w ⬝ᵥ u (m + 1) - w ⬝ᵥ u m) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hρ) (sum_nonneg fun k _ ↦ hu_nn (m + 1) k)
    have hsub : 0 ≤ w ⬝ᵥ u (m + 1) - w ⬝ᵥ u m :=
      nonneg_of_mul_nonneg_right hnonneg hlam
    linarith
  have hbase : w ⬝ᵥ u 0 = ∑ m : Fin J, (μ m)⁻¹ := by
    simp only [u, pow_zero, one_mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, w]
    exact sum_congr (by ext m; simp only [mem_Ici, Fin.zero_le, mem_univ]) fun _ _ ↦ rfl
  rw [← hbase]
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (hmono n)

/-- **Overloaded and Critical Non-Existence**: when $\lambda > 0$, $\mu_j > 0$, and
$\rho(\lambda, \mu) \ge 1$, there exists no unit-mass global balance distribution $\nu$ on
$\mathcal{S}_\infty(J)$. -/
theorem not_exists_isHypoInfBalanced_hasSum_of_one_le_utilization {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (hρ : 1 ≤ hypoQueueUtilization lam μ) :
    ¬ ∃ ν : HypoQueueInfState J → ℝ, IsHypoInfBalanced lam μ ν ∧ HasSum ν 1 := by
  rintro ⟨ν, hstat, hsum⟩
  have hrec := (isHypoInfBalanced_iff_level_rateMatrix hlam hμ ν).mp hstat
  by_cases h0 : ν none = 0
  · have hν0 : ν = 0 := by
      ext x
      rcases x with _ | ⟨n, j⟩
      · exact h0
      · have hj := congr_fun (hrec n) j
        simp only [hypoMeasureLevelVec_succ, Pi.smul_apply, smul_eq_mul, h0, zero_mul] at hj
        exact hj
    rw [hν0] at hsum
    exact one_ne_zero (hsum.unique hasSum_zero)
  · let w : Fin J → ℝ := fun i ↦ ∑ m ∈ Ici i, (μ m)⁻¹
    let u : ℕ → Fin J → ℝ := fun n ↦ ((hypoRateMatrix lam μ) ^ n) *ᵥ Pi.single (0 : Fin J) (1 : ℝ)
    have hlim_u : ∀ j : Fin J, Tendsto (fun n : ℕ ↦ u (n + 1) j) atTop (𝓝 0) := fun j ↦ by
      have hinj : Function.Injective (fun n : ℕ ↦ (some (n, j) : HypoQueueInfState J)) := by
        intro a b hab; exact (Prod.mk.inj (Option.some.inj hab)).1
      have hs : Summable (fun n : ℕ ↦ ν (some (n, j))) := hsum.summable.comp_injective hinj
      have ht := hs.tendsto_atTop_zero
      have hdiv : Tendsto (fun n : ℕ ↦ (ν none)⁻¹ * ν (some (n, j))) atTop (𝓝 ((ν none)⁻¹ * 0)) :=
        ht.const_mul (ν none)⁻¹
      rw [mul_zero] at hdiv
      refine hdiv.congr fun n ↦ ?_
      have hj := congr_fun (hrec n) j
      simp only [hypoMeasureLevelVec_succ, Pi.smul_apply, smul_eq_mul] at hj
      rw [hj, inv_mul_cancel_left₀ h0]
    have hlim_dot : Tendsto (fun n : ℕ ↦ w ⬝ᵥ u (n + 1)) atTop (𝓝 0) := by
      simp only [dotProduct]
      simpa only [mul_zero, sum_const_zero] using
        tendsto_sum_finset univ fun j _ ↦ (hlim_u j).const_mul (w j)
    have hle0 : (∑ m : Fin J, (μ m)⁻¹) ≤ 0 :=
      ge_of_tendsto hlim_dot (Eventually.of_forall fun n ↦
        residualServiceWeight_dotProduct_pow_le hlam hμ hρ (n + 1))
    have hpos : (0 : ℝ) < ∑ m : Fin J, (μ m)⁻¹ :=
      sum_pos (fun m _ ↦ inv_pos.mpr (hμ m)) univ_nonempty
    linarith

/-- **Global Balance Existence Dichotomy**: for $\lambda > 0$ and $\mu_j > 0$, a unit-mass
global balance distribution exists if and only if `IsHypoQueueUnderloaded lam μ`. -/
theorem exists_isHypoInfBalanced_hasSum_iff {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    (∃ ν : HypoQueueInfState J → ℝ, IsHypoInfBalanced lam μ ν ∧ HasSum ν 1) ↔
      IsHypoQueueUnderloaded lam μ := by
  refine ⟨fun hex ↦ ?_, fun h ↦ ?_⟩
  · rw [isHypoQueueUnderloaded_iff]
    refine ⟨hlam, hμ, ?_⟩
    by_contra! hρ
    exact not_exists_isHypoInfBalanced_hasSum_of_one_le_utilization hlam hμ hρ hex
  · obtain ⟨ν, hν, _⟩ := existsUnique_hypoInfStationary h
    exact ⟨ν, hν⟩

/-- **Unique Global Balance Dichotomy**: for $\lambda > 0$ and $\mu_j > 0$, there exists a unique
unit-mass global balance distribution if and only if `IsHypoQueueUnderloaded lam μ`. -/
theorem existsUnique_isHypoInfBalanced_hasSum_iff {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    (∃! ν : HypoQueueInfState J → ℝ, IsHypoInfBalanced lam μ ν ∧ HasSum ν 1) ↔
      IsHypoQueueUnderloaded lam μ :=
  ⟨fun ⟨ν, hν, _⟩ ↦ (exists_isHypoInfBalanced_hasSum_iff hlam hμ).mp ⟨ν, hν⟩,
    existsUnique_hypoInfStationary⟩

/-- Uniformized one-step transition weight $P_\infty(x, y) = \mathbf{1}_{x = y} +
\gamma(\lambda, \mu)^{-1} Q_\infty(x, y)$ on `HypoQueueInfState J`. -/
noncomputable def hypoInfUniformTransition (lam : ℝ) (μ : Fin J → ℝ)
    (x y : HypoQueueInfState J) : ℝ :=
  (if x = y then 1 else 0) + (hypoInfUniformRate lam μ)⁻¹ * hypoInfGen lam μ x y

/-- Definitional evaluation of `ProbabilityTheory.hypoInfUniformTransition`. -/
@[simp, grind =] lemma hypoInfUniformTransition_apply (lam : ℝ) (μ : Fin J → ℝ)
    (x y : HypoQueueInfState J) :
    hypoInfUniformTransition lam μ x y =
      (if x = y then 1 else 0) + (hypoInfUniformRate lam μ)⁻¹ * hypoInfGen lam μ x y := rfl

/-- Unconditional row-sum normalization $\sum_y P_\infty(x, y) = 1$ for every state $x$. -/
theorem hasSum_hypoInfUniformTransition (lam : ℝ) (μ : Fin J → ℝ) (x : HypoQueueInfState J) :
    HasSum (hypoInfUniformTransition lam μ x) 1 := by
  have hs := (hasSum_ite_eq x (1 : ℝ)).add
    ((hasSum_hypoInfGen_right lam μ x).mul_left (hypoInfUniformRate lam μ)⁻¹)
  rw [mul_zero, add_zero] at hs
  refine hs.congr_fun fun y ↦ ?_
  rw [hypoInfUniformTransition_apply]
  simp only [eq_comm]

/-- Strict diagonal positivity $P_\infty(x, x) > 0$ for $\lambda \ge 0$ and $\mu_j \ge 0$. -/
theorem hypoInfUniformTransition_self_pos {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x : HypoQueueInfState J) :
    0 < hypoInfUniformTransition lam μ x x := by
  have hγ : 0 < hypoInfUniformRate lam μ := hypoInfUniformRate_pos hlam hμ
  have hout_lt : hypoInfOutgoingRate lam μ x < hypoInfUniformRate lam μ * 1 := by
    rw [mul_one, hypoInfUniformRate_apply]
    have hsum_nn : 0 ≤ ∑ j : Fin J, μ j := sum_nonneg fun j _ ↦ hμ j
    rcases x with _ | ⟨_, j⟩
    · rw [hypoInfOutgoingRate_none]; linarith
    · rw [hypoInfOutgoingRate_some]
      have hj_le : μ j ≤ ∑ i : Fin J, μ i := single_le_sum (fun i _ ↦ hμ i) (mem_univ j)
      linarith
  rw [hypoInfUniformTransition_apply, ite_eq_left rfl, hypoInfGen_self]
  linarith [(inv_mul_lt_iff₀ hγ).mpr hout_lt]

/-- Entrywise nonnegativity $P_\infty(x, y) \ge 0$ for $\lambda \ge 0$ and $\mu_j \ge 0$. -/
theorem hypoInfUniformTransition_nonneg {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x y : HypoQueueInfState J) :
    0 ≤ hypoInfUniformTransition lam μ x y := by
  by_cases hxy : x = y
  · subst hxy; exact (hypoInfUniformTransition_self_pos hlam hμ x).le
  · rw [hypoInfUniformTransition_apply, ite_eq_right hxy, zero_add]
    exact mul_nonneg (inv_nonneg.mpr (hypoInfUniformRate_pos hlam hμ).le)
      (hypoInfGen_nonneg_of_ne hlam hμ hxy)

/-- Row probability mass function of the uniformized $M/\mathrm{Hypo}/1/\infty$ transition kernel.
-/
noncomputable def hypoInfUniformPMF {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x : HypoQueueInfState J) :
    PMF (HypoQueueInfState J) :=
  ⟨fun y ↦ ENNReal.ofReal (hypoInfUniformTransition lam μ x y),
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have hsum := hasSum_hypoInfUniformTransition lam μ x
      rw [← ENNReal.ofReal_tsum_of_nonneg (hypoInfUniformTransition_nonneg hlam hμ x) hsum.summable,
        hsum.tsum_eq, ENNReal.ofReal_one]⟩

/-- Pointwise evaluation of `ProbabilityTheory.hypoInfUniformPMF`. -/
@[simp, grind =] lemma hypoInfUniformPMF_apply {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x y : HypoQueueInfState J) :
    hypoInfUniformPMF hlam hμ x y = ENNReal.ofReal (hypoInfUniformTransition lam μ x y) := rfl

/-- Stationary probability mass function of $M/\mathrm{Hypo}/1/\infty$ under
`IsHypoQueueUnderloaded`. -/
noncomputable def hypoInfStationaryPMF {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : PMF (HypoQueueInfState J) :=
  ⟨fun x ↦ ENNReal.ofReal (hypoInfStationary lam μ x),
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have hsum := hasSum_hypoInfStationary h
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ (hypoInfStationary_pos h x).le) hsum.summable,
        hsum.tsum_eq, ENNReal.ofReal_one]⟩

/-- Pointwise evaluation of `ProbabilityTheory.hypoInfStationaryPMF`. -/
@[simp, grind =] lemma hypoInfStationaryPMF_apply {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (x : HypoQueueInfState J) :
    hypoInfStationaryPMF h x = ENNReal.ofReal (hypoInfStationary lam μ x) := rfl

private lemma hypoInfUniformTransition_eq_zero_of_notMem {lam : ℝ} {μ : Fin J → ℝ}
    (y : HypoQueueInfState J) :
    ∃ s : Finset (HypoQueueInfState J), ∀ x, x ∉ s → hypoInfUniformTransition lam μ x y = 0 := by
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have hjlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
  have hlast_iff : ∀ i : Fin J, i.val + 1 = J ↔ i = jlast := fun i ↦
    ⟨fun h ↦ Fin.ext (by dsimp only [jlast]; omega), fun h ↦ h ▸ hjlast⟩
  rcases y with _ | ⟨n, j⟩
  · refine ⟨{none, some (0, jlast)}, fun x hx ↦ ?_⟩
    have hx_ne : x ≠ none := fun h ↦ hx (by simp [h])
    rw [hypoInfUniformTransition_apply, ite_eq_right hx_ne, zero_add, hypoInfGen_of_ne lam μ hx_ne]
    rcases x with _ | ⟨m, i⟩
    · exact (hx_ne rfl).elim
    · rw [hypoInfOffDiagRate_some_none,
        ite_eq_right fun ⟨hm, hi⟩ ↦ hx (by subst hm; rw [(hlast_iff i).mp hi]; simp), mul_zero]
  · let arr : HypoQueueInfState J := match n with | 0 => none | r + 1 => some (r, j)
    let svc : HypoQueueInfState J := if hj : 0 < j.val then some (n, ⟨j.val - 1, by omega⟩)
      else some (n + 1, jlast)
    refine ⟨{some (n, j), arr, svc}, fun x hx ↦ ?_⟩
    have hx_ne : x ≠ some (n, j) := fun h ↦ hx (by simp [h])
    have hx_arr : x ≠ arr := fun h ↦ hx (by simp [h])
    have hx_svc : x ≠ svc := fun h ↦ hx (by simp [h])
    rw [hypoInfUniformTransition_apply, ite_eq_right hx_ne, zero_add, hypoInfGen_of_ne lam μ hx_ne]
    rcases x with _ | ⟨m, i⟩
    · rw [hypoInfOffDiagRate_none_some,
        ite_eq_right fun ⟨hn0, _⟩ ↦ hx_arr (by subst hn0; rfl), mul_zero]
    · rw [hypoInfOffDiagRate_some_some,
        ite_eq_right fun ⟨hnm, hji⟩ ↦ hx_arr (by subst hnm hji; rfl),
        ite_eq_right fun ⟨hnm, hij⟩ ↦ hx_svc (by
          subst hnm; have hj : 0 < j.val := by omega
          simp [svc, hj, Fin.ext_iff]; omega),
        ite_eq_right fun ⟨hmn, hiJ, hj0⟩ ↦ hx_svc (by
          subst hmn hj0; simp [svc, (hlast_iff i).mp hiJ]), mul_zero]

/-- Discrete measurable space on the countable state space `HypoQueueInfState J`, scoped to
`ProbabilityTheory`. -/
scoped instance instMeasurableSpaceHypoQueueInfState (J : ℕ) :
    MeasurableSpace (HypoQueueInfState J) := ⊤

/-- Discrete `MeasurableSingletonClass` on `HypoQueueInfState J`, scoped to
`ProbabilityTheory`. -/
scoped instance instMeasurableSingletonClassHypoQueueInfState (J : ℕ) :
    MeasurableSingletonClass (HypoQueueInfState J) := ⟨fun _ ↦ trivial⟩

section KernelBridge

/-- Uniformized discrete-time Markov kernel $K_\infty$ of $M/\mathrm{Hypo}/1/\infty$ on
`HypoQueueInfState J`. -/
noncomputable def hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    Kernel (HypoQueueInfState J) (HypoQueueInfState J) :=
  Kernel.ofPMF (hypoInfUniformPMF hlam hμ)

/-- Definitional unfolding of `ProbabilityTheory.hypoInfUniformKernel`. -/
lemma hypoInfUniformKernel_def {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    hypoInfUniformKernel hlam hμ = Kernel.ofPMF (hypoInfUniformPMF hlam hμ) := rfl

/-- `ProbabilityTheory.hypoInfUniformKernel` is a Markov kernel. -/
instance instIsMarkovKernelHypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) : IsMarkovKernel (hypoInfUniformKernel hlam hμ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton transition mass of `ProbabilityTheory.hypoInfUniformKernel`. -/
@[simp, grind =] theorem hypoInfUniformKernel_apply_singleton {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x y : HypoQueueInfState J) :
    hypoInfUniformKernel hlam hμ x {y} =
      ENNReal.ofReal (hypoInfUniformTransition lam μ x y) := by
  rw [hypoInfUniformKernel_def, Kernel.ofPMF_apply_singleton, hypoInfUniformPMF_apply]

/-- `ProbabilityTheory.hypoInfUniformKernel` is aperiodic for all $\lambda \ge 0$ and
$\mu_j \ge 0$ due to uniformized self-loops. -/
theorem isAperiodic_hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    (hypoInfUniformKernel hlam hμ).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro x
  exact Kernel.period_eq_one_of_pos_apply (by
    rw [hypoInfUniformKernel_apply_singleton, ENNReal.ofReal_pos]
    exact hypoInfUniformTransition_self_pos hlam hμ x)

private lemma reaches_hypoInfUniformKernel_of_offDiag_pos {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) {x y : HypoQueueInfState J}
    (hxy : x ≠ y) (hr : 0 < hypoInfOffDiagRate lam μ x y) :
    (hypoInfUniformKernel hlam hμ).Reaches x y := by
  refine Kernel.reaches_of_pos ?_
  rw [hypoInfUniformKernel_apply_singleton, ENNReal.ofReal_pos, hypoInfUniformTransition_apply,
    ite_eq_right hxy, zero_add, hypoInfGen_of_ne lam μ hxy]
  exact mul_pos (inv_pos.mpr (hypoInfUniformRate_pos hlam hμ)) hr

/-- `ProbabilityTheory.hypoInfUniformKernel` is counting-measure irreducible whenever $\lambda > 0$
and $\mu_j > 0$. -/
theorem isIrreducible_hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    Kernel.IsIrreducible Measure.count
      (hypoInfUniformKernel hlam.le fun j ↦ (hμ j).le) := by
  let hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  let κ := hypoInfUniformKernel hlam.le hμ_nn
  let jlast : Fin J := ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩
  have hjlast : jlast.val + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
  have hphase : ∀ (n d : ℕ) (i j : Fin J), j.val - i.val = d → i ≤ j →
      κ.Reaches (some (n, i)) (some (n, j)) := by
    intro n d; induction d with
    | zero =>
      intro i j hd hij
      have hij_eq : i = j := Fin.ext (by have := Fin.le_def.mp hij; omega)
      exact hij_eq ▸ Kernel.Reaches.refl _
    | succ d ih =>
      intro i j hd hij
      let is : Fin J := ⟨i.val + 1, by have := j.isLt; have := Fin.le_def.mp hij; omega⟩
      have h1 : κ.Reaches (some (n, i)) (some (n, is)) :=
        reaches_hypoInfUniformKernel_of_offDiag_pos hlam.le hμ_nn (by simp [Fin.ext_iff, is]) (by
          simp only [hypoInfOffDiagRate_some_some, Nat.left_eq_add, one_ne_zero, false_and,
            ↓reduceIte, is, and_self]; exact hμ i)
      exact h1.trans
        (ih is j (by dsimp only [is]; omega) (Fin.le_def.mpr (by dsimp only [is]; omega)))
  have hlvl_fwd : ∀ n : ℕ, κ.Reaches (none : HypoQueueInfState J) (some (n, 0)) := fun n ↦ by
    induction n with
    | zero =>
      exact reaches_hypoInfUniformKernel_of_offDiag_pos hlam.le hμ_nn (by simp) (by
        simp only [hypoInfOffDiagRate_none_some, and_self, ↓reduceIte]; exact hlam)
    | succ n ih =>
      exact ih.trans (reaches_hypoInfUniformKernel_of_offDiag_pos hlam.le hμ_nn
        (by simp) (by
          simp only [hypoInfOffDiagRate_some_some, and_self, ↓reduceIte]; exact hlam))
  have hlvl_down : ∀ n : ℕ, κ.Reaches (some (n, jlast)) (none : HypoQueueInfState J) :=
      fun n ↦ by
    induction n with
    | zero =>
      exact reaches_hypoInfUniformKernel_of_offDiag_pos hlam.le hμ_nn (by simp) (by
        simp only [hypoInfOffDiagRate_some_none, hjlast, and_self, ↓reduceIte]; exact hμ jlast)
    | succ n ih =>
      have h1 : κ.Reaches (some (n + 1, jlast)) (some (n, 0)) :=
        reaches_hypoInfUniformKernel_of_offDiag_pos hlam.le hμ_nn
          (by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq]; omega) (by
            simp only [hypoInfOffDiagRate_some_some, show n ≠ n + 1 + 1 by omega,
              show n ≠ n + 1 by omega, false_and, ↓reduceIte, hjlast, and_self]; exact hμ jlast)
      exact (h1.trans (hphase n _ 0 jlast rfl (Fin.zero_le _))).trans ih
  have hto : ∀ x : HypoQueueInfState J, κ.Reaches x none := by
    rintro (_ | ⟨n, j⟩)
    · exact Kernel.Reaches.refl _
    · exact (hphase n _ j jlast rfl (Fin.le_def.mpr (by dsimp only [jlast]; omega))).trans
        (hlvl_down n)
  have hfrom : ∀ y : HypoQueueInfState J, κ.Reaches none y := by
    rintro (_ | ⟨n, j⟩)
    · exact Kernel.Reaches.refl _
    · exact (hlvl_fwd n).trans (hphase n _ 0 j rfl (Fin.zero_le j))
  exact Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ (hto x).trans (hfrom y)

/-- **Kernel Invariance vs. Continuous-Time Global Balance**: for $\lambda > 0$, $\mu_j > 0$, and
any finite measure $\pi_0$ on `HypoQueueInfState J`, $\pi_0$ is invariant under
`hypoInfUniformKernel` if and only if $x \mapsto \pi_0(\{x\}).\mathrm{toReal}$ satisfies
`IsHypoInfBalanced`. -/
theorem invariant_hypoInfUniformKernel_iff {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (π₀ : Measure (HypoQueueInfState J))
    [IsFiniteMeasure π₀] :
    (hypoInfUniformKernel hlam.le fun j ↦ (hμ j).le).Invariant π₀ ↔
      IsHypoInfBalanced lam μ (fun x ↦ (π₀ {x}).toReal) := by
  let hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  let ν : HypoQueueInfState J → ℝ := fun x ↦ (π₀ {x}).toReal
  have hγ : 0 < hypoInfUniformRate lam μ := hypoInfUniformRate_pos hlam.le hμ_nn
  rw [Kernel.invariant_iff_singleton]
  refine forall_congr' fun y ↦ ?_
  obtain ⟨s, hs⟩ := hypoInfUniformTransition_eq_zero_of_notMem (lam := lam) (μ := μ) y
  let s' : Finset (HypoQueueInfState J) := insert y s
  have hs' : ∀ x, x ∉ s' → hypoInfUniformTransition lam μ x y = 0 :=
    fun x hx ↦ hs x fun hxs ↦ hx (mem_insert_of_mem hxs)
  have htsum_enn : ∑' x : HypoQueueInfState J,
      π₀ {x} * (hypoInfUniformKernel hlam.le hμ_nn) x {y} =
      ∑ x ∈ s', π₀ {x} * ENNReal.ofReal (hypoInfUniformTransition lam μ x y) := by
    rw [tsum_eq_sum (s := s') fun x hx ↦ by
      rw [hypoInfUniformKernel_apply_singleton, hs' x hx, ENNReal.ofReal_zero, mul_zero]]
    exact sum_congr rfl fun x _ ↦ by rw [hypoInfUniformKernel_apply_singleton]
  have hsum_real : HasSum (fun x : HypoQueueInfState J ↦
      ν x * hypoInfUniformTransition lam μ x y)
      (∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y) :=
    hasSum_sum_of_ne_finset_zero fun x hx ↦ by rw [hs' x hx, mul_zero]
  have hsum_gen : HasSum (fun x : HypoQueueInfState J ↦ ν x * hypoInfGen lam μ x y)
      ((hypoInfUniformRate lam μ) *
        (∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y - ν y)) := by
    have hite : HasSum (fun x : HypoQueueInfState J ↦ if x = y then ν x else 0) (ν y) :=
      (hasSum_ite_eq y (ν y)).congr_fun fun x ↦ by by_cases hxy : x = y <;> simp [hxy]
    have h1 := (hsum_real.sub hite).mul_left (hypoInfUniformRate lam μ)
    refine h1.congr_fun fun x ↦ ?_
    rw [hypoInfUniformTransition_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; field_simp [hγ.ne']; ring
    · simp only [hxy, ↓reduceIte, zero_add, sub_zero]; field_simp [hγ.ne']
  rw [htsum_enn]
  constructor
  · intro heq
    have hreal : ∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y = ν y := by
      have hto := congr_arg ENNReal.toReal heq
      rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top π₀ {x})
        ENNReal.ofReal_ne_top] at hto
      refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) hto
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (hypoInfUniformTransition_nonneg hlam.le hμ_nn x y)]
    rw [hreal, sub_self, mul_zero] at hsum_gen
    exact hsum_gen
  · intro hbal
    have hzero : (hypoInfUniformRate lam μ) *
        (∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y - ν y) = 0 :=
      hsum_gen.unique hbal
    have hreal : ∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y = ν y := by
      rcases mul_eq_zero.mp hzero with hg0 | hsub0
      · exact absurd hg0 hγ.ne'
      · exact sub_eq_zero.mp hsub0
    have hofReal : ∑ x ∈ s', π₀ {x} * ENNReal.ofReal (hypoInfUniformTransition lam μ x y) =
        ENNReal.ofReal (ν y) := by
      calc ∑ x ∈ s', π₀ {x} * ENNReal.ofReal (hypoInfUniformTransition lam μ x y)
          = ∑ x ∈ s', ENNReal.ofReal (ν x * hypoInfUniformTransition lam μ x y) := by
            refine sum_congr rfl fun x _ ↦ ?_
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top π₀ {x})]
        _ = ENNReal.ofReal (∑ x ∈ s', ν x * hypoInfUniformTransition lam μ x y) :=
            (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (hypoInfUniformTransition_nonneg hlam.le hμ_nn x y)).symm
        _ = ENNReal.ofReal (ν y) := by rw [hreal]
    rwa [ENNReal.ofReal_toReal (measure_ne_top π₀ {y})] at hofReal

/-- Canonical stationary probability measure of `hypoInfUniformKernel` under
`IsHypoQueueUnderloaded`. -/
noncomputable def hypoInfStationaryMeasure {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : Measure (HypoQueueInfState J) :=
  (hypoInfStationaryPMF h).toMeasure

/-- `ProbabilityTheory.hypoInfStationaryMeasure` is a probability measure. -/
instance isProbabilityMeasure_hypoInfStationaryMeasure {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : IsProbabilityMeasure (hypoInfStationaryMeasure h) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton evaluation of `ProbabilityTheory.hypoInfStationaryMeasure`. -/
@[simp, grind =] theorem hypoInfStationaryMeasure_apply_singleton {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (x : HypoQueueInfState J) :
    hypoInfStationaryMeasure h {x} = ENNReal.ofReal (hypoInfStationary lam μ x) := by
  rw [hypoInfStationaryMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hypoInfStationaryPMF_apply]

/-- `ProbabilityTheory.hypoInfStationaryMeasure` is invariant under
`ProbabilityTheory.hypoInfUniformKernel`. -/
theorem invariant_hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le).Invariant
      (hypoInfStationaryMeasure h) := by
  rw [invariant_hypoInfUniformKernel_iff h.lam_pos h.mu_pos]
  convert isHypoInfBalanced_hypoInfStationary h using 1
  ext x
  rw [hypoInfStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (hypoInfStationary_pos h x).le]

/-- **Positive Recurrence Dichotomy for the Uniformized Kernel**: for $\lambda > 0$, $\mu_j > 0$,
and any state $x \in \mathcal{S}_\infty(J)$, `hypoInfUniformKernel` is positive recurrent at $x$ if
and only if `IsHypoQueueUnderloaded lam μ`. -/
theorem isPositiveRecurrent_hypoInfUniformKernel_iff {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (x : HypoQueueInfState J) :
    (hypoInfUniformKernel hlam.le fun j ↦ (hμ j).le).IsPositiveRecurrent x ↔
      IsHypoQueueUnderloaded lam μ := by
  let hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  let κ := hypoInfUniformKernel hlam.le hμ_nn
  let _ : Kernel.IsIrreducible Measure.count κ := isIrreducible_hypoInfUniformKernel hlam hμ
  have htfae := Kernel.tfae_isPositiveRecurrent_of_isIrreducible κ
  constructor
  · intro hx
    have hex_rec : ∃ y : HypoQueueInfState J, κ.IsPositiveRecurrent y := ⟨x, hx⟩
    obtain ⟨π₀, hprob, hinv⟩ := (htfae.out 3 1).mp hex_rec
    have hbal : IsHypoInfBalanced lam μ (fun z ↦ (π₀ {z}).toReal) :=
      (invariant_hypoInfUniformKernel_iff hlam hμ π₀).mp hinv
    have htsum_enn : ∑' z : HypoQueueInfState J, π₀ {z} = 1 := by
      have h := π₀.toPMF.tsum_coe
      simpa only [Measure.toPMF_apply] using h
    have hsumm : Summable (fun z : HypoQueueInfState J ↦ (π₀ {z}).toReal) :=
      ENNReal.summable_toReal (by rw [htsum_enn]; exact ENNReal.one_ne_top)
    have hhas : HasSum (fun z : HypoQueueInfState J ↦ (π₀ {z}).toReal) 1 := by
      have h := hsumm.hasSum
      convert h using 1
      rw [← ENNReal.tsum_toReal_eq (fun z ↦ measure_ne_top π₀ {z}), htsum_enn, ENNReal.toReal_one]
    exact (exists_isHypoInfBalanced_hasSum_iff hlam hμ).mp ⟨_, hbal, hhas⟩
  · intro h
    have hex_inv : ∃ π : Measure (HypoQueueInfState J),
        IsProbabilityMeasure π ∧ κ.Invariant π :=
      ⟨hypoInfStationaryMeasure h, isProbabilityMeasure_hypoInfStationaryMeasure h,
        invariant_hypoInfUniformKernel h⟩
    obtain ⟨hall, _, _⟩ := (htfae.out 1 4).mp hex_inv
    exact hall x

/-- **Kac's Return-Time Formula for $M/\mathrm{Hypo}/1/\infty$**: under `IsHypoQueueUnderloaded`,
for every state $x$, the mean return time of `hypoInfUniformKernel` equals
$(\widetilde{\eta}(x))^{-1}$. -/
theorem meanReturnTime_hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (x : HypoQueueInfState J) :
    (hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le).meanReturnTime x =
      (ENNReal.ofReal (hypoInfStationary lam μ x))⁻¹ := by
  let _ : Kernel.IsIrreducible Measure.count
      (hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le) :=
    isIrreducible_hypoInfUniformKernel h.lam_pos h.mu_pos
  rw [(invariant_hypoInfUniformKernel h).meanReturnTime_eq_inv_apply_singleton x,
    hypoInfStationaryMeasure_apply_singleton]

/-- Mean return time to the empty state `none`: $(1 - \rho(\lambda, \mu))^{-1}$. -/
theorem meanReturnTime_hypoInfUniformKernel_none {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    (hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le).meanReturnTime none =
      (ENNReal.ofReal (1 - hypoQueueUtilization lam μ))⁻¹ := by
  rw [meanReturnTime_hypoInfUniformKernel h none, hypoInfStationary_none]

/-- **Convergence to Equilibrium in Total Variation**: under `IsHypoQueueUnderloaded`, from any
initial probability measure $\nu$, the $n$-step distribution of `hypoInfUniformKernel` converges
to `hypoInfStationaryMeasure h` in total variation distance. -/
theorem tendsto_tvDist_pow_comp_hypoInfUniformKernel {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (ν : Measure (HypoQueueInfState J))
    [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦
      tvDist (((hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le) ^ n) ∘ₘ ν)
        (hypoInfStationaryMeasure h)) atTop (𝓝 0) := by
  let _ : Kernel.IsIrreducible Measure.count
      (hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le) :=
    isIrreducible_hypoInfUniformKernel h.lam_pos h.mu_pos
  exact (invariant_hypoInfUniformKernel h).tendsto_tvDist_pow_comp
    (isAperiodic_hypoInfUniformKernel h.lam_pos.le fun j ↦ (h.mu_pos j).le) ν

end KernelBridge
end ErgodicityDichotomyAndKernel

section ErgodicityWitnesses

/-- Concrete Neuts rate iterate $R_1$ at $J = 2$, $\lambda = \frac{1}{4}$, $\mu = (1, 1)$. -/
theorem hypoRateIter_two_quarter_one_one :
    hypoRateIter (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 =
      Matrix.of ![![(1 / 5 : ℝ), 4 / 25], ![0, 1 / 5]] := by
  ext i j
  rw [hypoRateIter_succ, hypoRateIter_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hypoPhaseInv_apply, hypoQBDUpward_apply] <;> norm_num

/-- Critical-boundary non-existence witness at $J = 2, \lambda = \frac{1}{2}, \mu = (1, 1)$
($\rho = 1$). -/
theorem not_exists_isHypoInfBalanced_critical_witness :
    ¬ ∃ ν : HypoQueueInfState 2 → ℝ,
      IsHypoInfBalanced (1 / 2) (fun _ : Fin 2 ↦ (1 : ℝ)) ν ∧ HasSum ν 1 := by
  refine not_exists_isHypoInfBalanced_hasSum_of_one_le_utilization (by norm_num)
    (fun _ ↦ zero_lt_one) ?_
  rw [hypoQueueUtilization_apply, Fin.sum_univ_two]
  norm_num

/-- Positive-recurrence witness on `HypoQueueInfState 2` equipped with the discrete measurable
structure, separating underloaded ($\lambda = \frac{1}{4}$) from critical ($\lambda = \frac{1}{2}$).
-/
theorem exists_nontrivial_isPositiveRecurrent_hypoInfUniformKernel :
    (hypoInfUniformKernel (lam := 1 / 4) (μ := fun _ : Fin 2 ↦ (1 : ℝ))
      (by norm_num) (fun _ ↦ zero_le_one)).IsPositiveRecurrent none ∧
    ¬ (hypoInfUniformKernel (lam := 1 / 2) (μ := fun _ : Fin 2 ↦ (1 : ℝ))
      (by norm_num) (fun _ ↦ zero_le_one)).IsPositiveRecurrent none := by
  refine ⟨?_, ?_⟩
  · exact (isPositiveRecurrent_hypoInfUniformKernel_iff (by norm_num)
      (fun _ ↦ zero_lt_one) none).mpr isHypoQueueUnderloaded_two_quarter_one
  · rw [isPositiveRecurrent_hypoInfUniformKernel_iff (lam := 1 / 2)
      (μ := fun _ : Fin 2 ↦ (1 : ℝ)) (by norm_num) (fun _ ↦ zero_lt_one) none,
      isHypoQueueUnderloaded_iff]
    rintro ⟨_, _, hρ⟩
    rw [hypoQueueUtilization_apply, Fin.sum_univ_two] at hρ
    norm_num at hρ

end ErgodicityWitnesses
end ProbabilityTheory
