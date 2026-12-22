module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.SpectralPartition.MultiwayPartition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kadison–Singer Two-Partition Theorem and Iterated Matrix Partition

Canonical Marcus–Spielman–Srivastava two-partition theorem for finite Parseval vector frames
in Euclidean space over an `RCLike` scalar field `𝕜`, proved unconditionally under standard Lean
axioms by specializing `Matrix.marcusSpielmanSrivastava_isotropic_partition` to `r = 2`, together
with its complement, normalized positive-definite, and Nitzan–Olevskii–Ulanovskii iterated
partition corollaries, plus direct elementary base-case and sharpness theorems.

## Main declarations

* `Matrix.kadisonSinger_partition_two`: Marcus–Spielman–Srivastava two-partition theorem for a
  family `v : ι → EuclideanSpace 𝕜 d` with `∑ i, v i (v i)ᴴ = 1` and `‖v i‖ ^ 2 ≤ ε`.
* `Matrix.kadisonSinger_partition_two_compl`: complement form giving two-sided Loewner bounds on
  both `S` and `Sᶜ`.
* `Matrix.kadisonSinger_partition_psd`: normalized two-partition for a subset `S` whose frame
  matrix `M` satisfies `α • 1 ≤ M`.
* `Matrix.kadisonSinger_iterated_partition`: Nitzan–Olevskii–Ulanovskii iterated partition
  splitting a bounded frame `α • 1 ≤ M ≤ β • 1` (`100 * δ < α`) into pairwise disjoint cells
  `J : Fin t → Finset ι` with `(25 * δ) • 1 ≤ M_s ≤ (3600 * (β / α) * δ) • 1`.
* `Matrix.kadisonSinger_partition_two_of_ge`: elementary threshold case `(1 - 1 / √2) ^ 2 ≤ ε`.
* `Matrix.kadisonSinger_partition_two_card_one`: elementary singleton-frame case.
* `Matrix.kadisonSinger_partition_two_sharpness`: sharpness counterexample on `Fin 1` showing no
  upper bound `< 1` can hold on both halves simultaneously at `ε = 1`.
* `Matrix.kadisonSinger_iterated_partition_witness`: joint satisfiability witness on a
  two-dimensional redundant Parseval frame.

## Source correspondence

* A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) 182 (2015), no. 1, 327–350,
  Corollary 1.5.
* S. Nitzan, A. Olevskii, and A. Ulanovskii, *Exponential frames on unbounded sets*, Proc. Amer.
  Math. Soc. 144 (2016), no. 1, 109–118, Lemma 1 and Corollary B.

## Formalization Notes

None.

## References

* Matthieu Dolbeault, David Krieg, Mario Ullrich, *A sharp upper bound for sampling numbers in
  $L_{2}$*, arXiv:2204.12621 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

universe u v

/-! ### Private Loewner, Frame-Matrix, and Scalar Helpers -/

section Helpers

private lemma real_smul_one_le_smul_one {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [DecidableEq d]
    {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix d d 𝕜) ≤ b • (1 : Matrix d d 𝕜) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (PosSemidef.one).smul (sub_nonneg.mpr hab)

private lemma zero_le_real_smul_one {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [DecidableEq d]
    {c : ℝ} (hc : 0 ≤ c) :
    (0 : Matrix d d 𝕜) ≤ c • (1 : Matrix d d 𝕜) := by
  simpa only [zero_smul] using real_smul_one_le_smul_one (𝕜 := 𝕜) (d := d) hc

private lemma smul_le_smul_of_nonneg_left_matrix {𝕜 : Type*} {d : Type u} [RCLike 𝕜]
    {c : ℝ} (hc : 0 ≤ c) {A B : Matrix d d 𝕜} (hab : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hab).smul hc

private lemma conjugate_le_conjugate_matrix {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [Fintype d]
    (C : Matrix d d 𝕜) {A B : Matrix d d 𝕜} (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

private lemma le_of_smul_one_le_smul_one {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [DecidableEq d]
    [Nonempty d] {a b : ℝ}
    (hab : a • (1 : Matrix d d 𝕜) ≤ b • (1 : Matrix d d 𝕜)) : a ≤ b := by
  have hpsd := Matrix.le_iff.mp hab
  rw [← sub_smul] at hpsd
  have hdiag := hpsd.diag_nonneg (i := Classical.arbitrary d)
  have hre : 0 ≤ RCLike.re (((b - a : ℝ) • (1 : Matrix d d 𝕜))
      (Classical.arbitrary d) (Classical.arbitrary d)) :=
    (RCLike.nonneg_iff.mp hdiag).1
  change 0 ≤ RCLike.re ((b - a : ℝ) • ((1 : Matrix d d 𝕜)
      (Classical.arbitrary d) (Classical.arbitrary d))) at hre
  rw [Matrix.one_apply_eq, RCLike.smul_re, RCLike.one_re, mul_one] at hre
  linarith

private lemma nonempty_of_smul_one_le_sum {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [DecidableEq d] [Nonempty d]
    {v : ι → EuclideanSpace 𝕜 d} {S : Finset ι} {α : ℝ} (hα : 0 < α)
    (hM : α • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S, vecMulVec (v i) (star (v i))) :
    S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.sum_empty] at hM
  have hM' : α • (1 : Matrix d d 𝕜) ≤ (0 : ℝ) • (1 : Matrix d d 𝕜) := by
    simpa only [zero_smul] using hM
  have h0 : α ≤ 0 := le_of_smul_one_le_smul_one hM'
  linarith

private lemma posDef_of_smul_one_le {𝕜 : Type*} {d : Type u} [RCLike 𝕜]
    [DecidableEq d] {α : ℝ} (hα : 0 < α) {M : Matrix d d 𝕜}
    (hM : α • (1 : Matrix d d 𝕜) ≤ M) : M.PosDef := by
  have h1 : (α • (1 : Matrix d d 𝕜)).PosDef := (PosDef.one).smul hα
  simpa only [add_sub_cancel] using h1.add_posSemidef (Matrix.le_iff.mp hM)

private lemma mul_vecMulVec_mul_conjTranspose {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] (A : Matrix d d 𝕜) (x : EuclideanSpace 𝕜 d) :
    A * vecMulVec x (star x) * Aᴴ =
      vecMulVec (A.toEuclideanLin x) (star (A.toEuclideanLin x)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, toLpLin_apply,
    WithLp.ofLp_toLp, mulVec, dotProduct, Pi.star_apply, RCLike.star_def]
  simp_rw [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma norm_sq_toEuclideanLin_eq_re_dot {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] (A : Matrix d d 𝕜) (x : EuclideanSpace 𝕜 d) :
    ‖A.toEuclideanLin x‖ ^ 2 = RCLike.re (star x.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ x.ofLp) := by
  have hnorm : RCLike.re ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_𝕜 = ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hnorm]
  have hinner : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_𝕜 =
      ⟪x, (Aᴴ * A).toEuclideanLin x⟫_𝕜 := by
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      inner_toEuclideanLin_toEuclideanLin A 1 x
  rw [hinner]
  have heq : ⟪x, (Aᴴ * A).toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq]

private lemma re_dotProduct_vecMulVec_self_trace {𝕜 : Type*} {d : Type u} [RCLike 𝕜] [Fintype d]
    (x : EuclideanSpace 𝕜 d) :
    RCLike.re (vecMulVec (x : d → 𝕜) (star (x : d → 𝕜))).trace = ‖x‖ ^ 2 := by
  have htr : (vecMulVec (x : d → 𝕜) (star (x : d → 𝕜))).trace =
      ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.trace_vecMulVec, dotProduct, PiLp.norm_sq_eq_of_L2]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.mul_conj]
  rw [htr, RCLike.ofReal_re]

private lemma ksEta_lt_of_lt {u : ℝ} (hu : u < 0.01) :
    (1 / Real.sqrt 2 + Real.sqrt u) ^ 2 < 0.652 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv_ub : 1 / Real.sqrt 2 < 0.7073 := by
    rw [div_lt_iff₀ hs2_pos]
    nlinarith
  have hsu_ub : Real.sqrt u < 0.1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsum_nn : 0 ≤ 1 / Real.sqrt 2 + Real.sqrt u := by positivity
  nlinarith

private lemma one_sub_ksEta_gt_of_lt {u : ℝ} (hu : u < 0.01) :
    0.348 < 1 - (1 / Real.sqrt 2 + Real.sqrt u) ^ 2 := by
  linarith [ksEta_lt_of_lt hu]

private lemma ksEta_div_one_sub_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 0.1) :
    (1 / Real.sqrt 2 + t) ^ 2 / (1 - (1 / Real.sqrt 2 + t) ^ 2) ≤ Real.exp (7 * t) := by
  set s : ℝ := 1 / Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lb : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_ub : s < 0.708 := by
    dsimp [s]
    rw [div_lt_iff₀ hs2_pos]
    nlinarith
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hden_eta : 0 < 1 - (s + t) ^ 2 := by
    have hlt : s + t < 0.808 := by linarith
    have hnn : 0 ≤ s + t := by positivity
    nlinarith
  have hpoly : (2 + 7 * t + 24.5 * t ^ 2) * (s + t) ^ 2 ≤ 1 + 7 * t + 24.5 * t ^ 2 := by
    have hexp : (2 + 7 * t + 24.5 * t ^ 2) * (s + t) ^ 2 - (1 + 7 * t + 24.5 * t ^ 2) =
        (4 * s - 3.5) * t + (14 * s - 10.25) * t ^ 2 +
          (7 + 49 * s) * t ^ 3 + 24.5 * t ^ 4 := by
      calc (2 + 7 * t + 24.5 * t ^ 2) * (s + t) ^ 2 - (1 + 7 * t + 24.5 * t ^ 2)
          = (2 * s ^ 2 - 1) + (4 * s + 7 * s ^ 2 - 7) * t +
              (2 + 14 * s + 24.5 * s ^ 2 - 24.5) * t ^ 2 +
              (7 + 49 * s) * t ^ 3 + 24.5 * t ^ 4 := by ring
        _ = (4 * s - 3.5) * t + (14 * s - 10.25) * t ^ 2 +
              (7 + 49 * s) * t ^ 3 + 24.5 * t ^ 4 := by rw [hs_sq]; ring
    have ht2 : t ^ 2 ≤ 0.01 := by nlinarith
    have ht3 : t ^ 3 ≤ 0.01 * t := by nlinarith
    have ht4 : t ^ 4 ≤ 0.001 * t := by nlinarith
    have h1 : (4 * s - 3.5) * t ≤ (-0.668 : ℝ) * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    have h2 : (14 * s - 10.25) * t ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
    have h3 : (7 + 49 * s) * t ^ 3 ≤ 0.41692 * t := by
      have hcoef : 7 + 49 * s ≤ 41.692 := by linarith
      have hcoef_nn : 0 ≤ 7 + 49 * s := by
        have : 0 ≤ s := by positivity
        linarith
      calc (7 + 49 * s) * t ^ 3 ≤ 41.692 * t ^ 3 :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ 41.692 * (0.01 * t) := by linarith
        _ = 0.41692 * t := by ring
    have h4 : 24.5 * t ^ 4 ≤ 0.0245 * t := by linarith
    linarith
  have hfrac : (s + t) ^ 2 / (1 - (s + t) ^ 2) ≤ 1 + 7 * t + 24.5 * t ^ 2 := by
    rw [div_le_iff₀ hden_eta]
    nlinarith
  have hexp_ub : 1 + 7 * t + 24.5 * t ^ 2 ≤ Real.exp (7 * t) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 7 * t)
    have heq : 1 + 7 * t + (7 * t) ^ 2 / 2 = 1 + 7 * t + 24.5 * t ^ 2 := by ring
    linarith
  exact hfrac.trans hexp_ub

private lemma exp_17_sqrt_lt_36 {δ α : ℝ} (hδ : 0 < δ) (hα : 34 * δ < α) :
    Real.exp (17 * Real.sqrt (δ / α)) < 36 := by
  have hα_pos : 0 < α := by linarith
  have hratio : δ / α < 1 / 34 := by
    rw [div_lt_div_iff₀ hα_pos (by norm_num)]
    linarith
  have h17 : 17 * Real.sqrt (δ / α) < 3 := by
    have hsq : (17 * Real.sqrt (δ / α)) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hδ.le hα_pos.le)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hexp3 : Real.exp 3 < 36 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 h1pos (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ 3 < 36 := by norm_num
    exact hpow.trans hnum
  exact (Real.exp_lt_exp.mpr h17).trans hexp3

end Helpers

/-! ### Marcus–Spielman–Srivastava Two-Partition Theorem and Corollaries -/

/-- **Kadison–Singer two-partition theorem**: for any finite Parseval frame
`v : ι → EuclideanSpace 𝕜 d` over an `RCLike` scalar field `𝕜` satisfying
`∑ i, vecMulVec (v i) (star (v i)) = 1` and `‖v i‖ ^ 2 ≤ ε` for `ε ≥ 0`, there exists a
bipartition `S₁ ⊔ S₂ = Finset.univ` such that both partial frame matrices are bounded above in the
Loewner order by `((1 / √2 + √ε) ^ 2) • 1`. -/
theorem kadisonSinger_partition_two {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype ι]
    (v : ι → EuclideanSpace 𝕜 d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsum : ∑ i : ι, vecMulVec (v i) (star (v i)) = (1 : Matrix d d 𝕜))
    (hv : ∀ i : ι, ‖v i‖ ^ 2 ≤ ε) :
    ∃ S₁ S₂ : Finset ι, (∀ i : ι, i ∈ S₁ ↔ i ∉ S₂) ∧
      (∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) ∧
      (∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) := by
  let u : ι → d → 𝕜 := fun i ↦ (v i).ofLp
  have hiso : sumVecMulVec u = (1 : Matrix d d 𝕜) := by
    rw [sumVecMulVec_def]
    exact hsum
  have hnorm : ∀ i : ι, RCLike.re (star (u i) ⬝ᵥ u i) ≤ ε := fun i ↦ by
    have hdot : RCLike.re (star (u i) ⬝ᵥ u i) = ‖v i‖ ^ 2 := by
      simpa [u, Matrix.one_mulVec, Matrix.mul_one] using
        (norm_sq_toEuclideanLin_eq_re_dot (1 : Matrix d d 𝕜) (v i)).symm
    rw [hdot]
    exact hv i
  obtain ⟨T, hdisj, hcov, hbd⟩ :=
    marcusSpielmanSrivastava_isotropic_partition (r := 2) (by norm_num) u hε hiso hnorm
  refine ⟨T 0, T 1, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact fun h0 h1 ↦ Finset.disjoint_left.mp (hdisj 0 1 (by decide)) h0 h1
    · intro h1
      obtain ⟨j, hj⟩ := hcov i
      fin_cases j
      · exact hj
      · exact absurd hj h1
  · simpa [finsetSumVecMulVec_def, u] using hbd 0
  · simpa [finsetSumVecMulVec_def, u] using hbd 1

/-- Complement form of the Kadison–Singer two-partition theorem with simultaneous two-sided
Loewner bounds on `S` and `Sᶜ`. -/
theorem kadisonSinger_partition_two_compl {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace 𝕜 d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsum : ∑ i : ι, vecMulVec (v i) (star (v i)) = (1 : Matrix d d 𝕜))
    (hv : ∀ i : ι, ‖v i‖ ^ 2 ≤ ε) :
    ∃ S : Finset ι,
      ((1 - (1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) ≤
          ∑ i ∈ S, vecMulVec (v i) (star (v i))) ∧
        (∑ i ∈ S, vecMulVec (v i) (star (v i)) ≤
          ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) ∧
        ((1 - (1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜) ≤
          ∑ i ∈ Sᶜ, vecMulVec (v i) (star (v i))) ∧
        (∑ i ∈ Sᶜ, vecMulVec (v i) (star (v i)) ≤
          ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) := by
  obtain ⟨S₁, S₂, hpart, h1, h2⟩ := kadisonSinger_partition_two v ε hε hsum hv
  have hS₂ : S₂ = S₁ᶜ := by
    ext i
    rw [Finset.mem_compl, hpart i, not_not]
  rw [hS₂] at h2
  have hadd :
      (∑ i ∈ S₁, vecMulVec (v i) (star (v i))) +
        (∑ i ∈ S₁ᶜ, vecMulVec (v i) (star (v i))) = (1 : Matrix d d 𝕜) := by
    rw [Finset.sum_add_sum_compl, hsum]
  set η : ℝ := (1 / Real.sqrt 2 + Real.sqrt ε) ^ 2
  have hlow₁ : (1 - η : ℝ) • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) := by
    rw [Matrix.le_iff] at h2 ⊢
    have heq : (∑ i ∈ S₁, vecMulVec (v i) (star (v i))) - (1 - η : ℝ) • (1 : Matrix d d 𝕜) =
        η • (1 : Matrix d d 𝕜) - ∑ i ∈ S₁ᶜ, vecMulVec (v i) (star (v i)) := by
      rw [sub_smul, one_smul, ← hadd]
      abel
    rwa [heq]
  have hlow₂ : (1 - η : ℝ) • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S₁ᶜ, vecMulVec (v i) (star (v i)) := by
    rw [Matrix.le_iff] at h1 ⊢
    have heq : (∑ i ∈ S₁ᶜ, vecMulVec (v i) (star (v i))) - (1 - η : ℝ) • (1 : Matrix d d 𝕜) =
        η • (1 : Matrix d d 𝕜) - ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) := by
      rw [sub_smul, one_smul, ← hadd]
      abel
    rwa [heq]
  exact ⟨S₁, hlow₁, h1, hlow₂, h2⟩

/-- Normalized Kadison–Singer two-partition for an arbitrary finite subset `S : Finset ι` whose
partial frame matrix `M = ∑ i ∈ S, vecMulVec (v i) (star (v i))` satisfies `α • 1 ≤ M` with
`0 < α` and `‖v i‖ ^ 2 ≤ δ` on `S`. -/
theorem kadisonSinger_partition_psd {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]
    (v : ι → EuclideanSpace 𝕜 d) (S : Finset ι) (α δ : ℝ) (hα : 0 < α)
    (hM : α • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S, vecMulVec (v i) (star (v i)))
    (hv : ∀ i ∈ S, ‖v i‖ ^ 2 ≤ δ) :
    ∃ S₁ S₂ : Finset ι, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      ((1 - (1 / Real.sqrt 2 + Real.sqrt (δ / α)) ^ 2 : ℝ) •
          (∑ i ∈ S, vecMulVec (v i) (star (v i))) ≤
        ∑ i ∈ S₁, vecMulVec (v i) (star (v i))) ∧
      (∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt (δ / α)) ^ 2 : ℝ) •
          (∑ i ∈ S, vecMulVec (v i) (star (v i)))) ∧
      ((1 - (1 / Real.sqrt 2 + Real.sqrt (δ / α)) ^ 2 : ℝ) •
          (∑ i ∈ S, vecMulVec (v i) (star (v i))) ≤
        ∑ i ∈ S₂, vecMulVec (v i) (star (v i))) ∧
      (∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt (δ / α)) ^ 2 : ℝ) •
          (∑ i ∈ S, vecMulVec (v i) (star (v i)))) := by
  set M : Matrix d d 𝕜 := ∑ i ∈ S, vecMulVec (v i) (star (v i))
  have hS_ne : S.Nonempty := nonempty_of_smul_one_le_sum hα hM
  obtain ⟨i₀, hi₀⟩ := hS_ne
  have hδ : 0 ≤ δ := (sq_nonneg ‖v i₀‖).trans (hv i₀ hi₀)
  have hM_pd : M.PosDef := posDef_of_smul_one_le hα hM
  have hM_sp : IsStrictlyPositive M := hM_pd.isStrictlyPositive
  let B : Matrix d d 𝕜 := CFC.sqrt M
  let A : Matrix d d 𝕜 := B⁻¹
  have hB_nonneg : 0 ≤ B := CFC.sqrt_nonneg M
  have hB_herm : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 hB_nonneg).isHermitian
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hB_herm.eq]
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM_pd.posSemidef.nonneg
  have hB_unit : IsUnit B := hM_sp.isUnit_cfcSqrt M
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBA : B * A = 1 := Matrix.mul_nonsing_inv B hB_det
  have hAB : A * B = 1 := Matrix.nonsing_inv_mul B hB_det
  have hAMA : A * M * A = 1 := by
    rw [← hBB, ← Matrix.mul_assoc A B B, hAB, Matrix.one_mul, hBA]
  let w : S → EuclideanSpace 𝕜 d := fun i ↦ A.toEuclideanLin (v i.val)
  have hw_sum : ∑ i : S, vecMulVec (w i) (star (w i)) = (1 : Matrix d d 𝕜) := by
    have hterm : ∀ i : S, vecMulVec (w i) (star (w i)) =
        A * vecMulVec (v i.val) (star (v i.val)) * Aᴴ := fun i ↦
      (mul_vecMulVec_mul_conjTranspose A (v i.val)).symm
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach S
      (fun i ↦ vecMulVec (v i) (star (v i))), hA_herm.eq]
    change A * M * A = 1
    exact hAMA
  have hAA_le : A * A ≤ α⁻¹ • (1 : Matrix d d 𝕜) := by
    have hconj : A * (α • (1 : Matrix d d 𝕜)) * Aᴴ ≤ A * M * Aᴴ :=
      conjugate_le_conjugate_matrix A hM
    rw [hA_herm.eq, hAMA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hconj
    have hinv := smul_le_smul_of_nonneg_left_matrix (inv_nonneg.mpr hα.le) hconj
    rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at hinv
  have hw_norm : ∀ i : S, ‖w i‖ ^ 2 ≤ δ / α := fun i ↦ by
    have hpsd : (α⁻¹ • (1 : Matrix d d 𝕜) - A * A).PosSemidef := Matrix.le_iff.mp hAA_le
    have hquad : 0 ≤ RCLike.re (star (v i.val).ofLp ⬝ᵥ (α⁻¹ • (1 : Matrix d d 𝕜) - A * A) *ᵥ
        (v i.val).ofLp) := hpsd.re_dotProduct_nonneg (v i.val).ofLp
    have hdiff : RCLike.re (star (v i.val).ofLp ⬝ᵥ (α⁻¹ • (1 : Matrix d d 𝕜) - A * A) *ᵥ
        (v i.val).ofLp) = α⁻¹ * ‖v i.val‖ ^ 2 - ‖w i‖ ^ 2 := by
      have hAA_herm : A * A = Aᴴ * A := by rw [hA_herm.eq]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, map_sub, RCLike.smul_re, hAA_herm]
      have hdot1 : RCLike.re (star (v i.val).ofLp ⬝ᵥ (v i.val).ofLp) = ‖v i.val‖ ^ 2 := by
        simpa [Matrix.one_mulVec, Matrix.mul_one] using
          (norm_sq_toEuclideanLin_eq_re_dot (1 : Matrix d d 𝕜) (v i.val)).symm
      have hdot2 : RCLike.re (star (v i.val).ofLp ⬝ᵥ (Aᴴ * A) *ᵥ (v i.val).ofLp) = ‖w i‖ ^ 2 := by
        rw [← norm_sq_toEuclideanLin_eq_re_dot A (v i.val)]
      rw [hdot1, hdot2]
    have hle : ‖w i‖ ^ 2 ≤ α⁻¹ * ‖v i.val‖ ^ 2 := by linarith
    exact hle.trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hv i.val i.property) (inv_nonneg.mpr hα.le))
  obtain ⟨T₁, T₂, hpart, hT₁, hT₂⟩ :=
    kadisonSinger_partition_two w (δ / α) (div_nonneg hδ hα.le) hw_sum hw_norm
  let S₁ : Finset ι := T₁.image Subtype.val
  let S₂ : Finset ι := T₂.image Subtype.val
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨a, ha₁, rfl⟩ := hx₁
    obtain ⟨b, hb₂, hab⟩ := hx₂
    have ha₂ : a ∈ T₂ := Subtype.ext hab ▸ hb₂
    exact (hpart a).mp ha₁ ha₂
  have hunion : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, S₁, S₂]
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) <;> exact Subtype.coe_prop _
    · intro hx
      by_cases hmem : (⟨x, hx⟩ : S) ∈ T₁
      · exact Or.inl ⟨⟨x, hx⟩, hmem, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, (not_iff_not.mpr (hpart ⟨x, hx⟩)).mp hmem |> not_not.mp, rfl⟩
  have hlift : ∀ T : Finset S,
      ∑ i ∈ T.image Subtype.val, vecMulVec (v i) (star (v i)) =
        B * (∑ i ∈ T, vecMulVec (w i) (star (w i))) * Bᴴ := fun T ↦ by
    rw [Finset.sum_image (f := fun i ↦ vecMulVec (v i) (star (v i)))
      (fun a _ b _ h ↦ Subtype.ext h)]
    have hconj_term : ∀ i : S,
        B * vecMulVec (w i) (star (w i)) * Bᴴ = vecMulVec (v i.val) (star (v i.val)) := fun i ↦ by
      rw [mul_vecMulVec_mul_conjTranspose B (w i)]
      have hBw : B.toEuclideanLin (w i) = v i.val := by
        simp only [w, toEuclideanLin, toLpLin_apply, mulVec_mulVec, hBA, one_mulVec]
      rw [hBw]
    simp_rw [Finset.mul_sum, Finset.sum_mul, hconj_term]
  set η : ℝ := (1 / Real.sqrt 2 + Real.sqrt (δ / α)) ^ 2
  have hS₁_up : ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤ η • M := by
    rw [hlift T₁]
    have hconj := conjugate_le_conjugate_matrix B hT₁
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hB_herm.eq, hBB] using hconj
  have hS₂_up : ∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤ η • M := by
    rw [hlift T₂]
    have hconj := conjugate_le_conjugate_matrix B hT₂
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hB_herm.eq, hBB] using hconj
  have hadd : (∑ i ∈ S₁, vecMulVec (v i) (star (v i))) +
      (∑ i ∈ S₂, vecMulVec (v i) (star (v i))) = M := by
    rw [← Finset.sum_union hdisj, hunion]
  have hS₁_low : (1 - η : ℝ) • M ≤ ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) := by
    rw [Matrix.le_iff] at hS₂_up ⊢
    have heq : (∑ i ∈ S₁, vecMulVec (v i) (star (v i))) - (1 - η : ℝ) • M =
        η • M - ∑ i ∈ S₂, vecMulVec (v i) (star (v i)) := by
      rw [sub_smul, one_smul, ← hadd]
      abel
    rwa [heq]
  have hS₂_low : (1 - η : ℝ) • M ≤ ∑ i ∈ S₂, vecMulVec (v i) (star (v i)) := by
    rw [Matrix.le_iff] at hS₁_up ⊢
    have heq : (∑ i ∈ S₂, vecMulVec (v i) (star (v i))) - (1 - η : ℝ) • M =
        η • M - ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) := by
      rw [sub_smul, one_smul, ← hadd]
      abel
    rwa [heq]
  exact ⟨S₁, S₂, hdisj, hunion, hS₁_low, hS₁_up, hS₂_low, hS₂_up⟩

/-! ### Nitzan–Olevskii–Ulanovskii Iterated Partition -/

private theorem iterated_partition_aux {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]
    (v : ι → EuclideanSpace 𝕜 d) (α₀ β₀ δ : ℝ) (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hδ : 0 < δ)
    (hv : ∀ i : ι, ‖v i‖ ^ 2 ≤ δ) :
    ∀ (n : ℕ) (S : Finset ι), S.card ≤ n →
      ∀ (α_S β_S : ℝ), 34 * δ < α_S → 0 < β_S →
        (α_S • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S, vecMulVec (v i) (star (v i))) →
        (∑ i ∈ S, vecMulVec (v i) (star (v i)) ≤ β_S • (1 : Matrix d d 𝕜)) →
        (β_S / α_S ≤ (β₀ / α₀) * Real.exp (17 * Real.sqrt (δ / α_S))) →
        ∃ (t : ℕ) (J : Fin t → Finset ι),
          Pairwise (Function.onFun Disjoint J) ∧
            Finset.univ.biUnion J = S ∧
            ∀ s : Fin t,
              (25 * δ) • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ J s, vecMulVec (v i) (star (v i)) ∧
                ∑ i ∈ J s, vecMulVec (v i) (star (v i)) ≤
                  (3600 * (β₀ / α₀) * δ) • (1 : Matrix d d 𝕜) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard α_S β_S hα_lb hβ_pos hlow hup hinv
    have hα_pos : 0 < α_S := by linarith
    by_cases hstop : α_S ≤ 100 * δ
    · refine ⟨1, fun _ ↦ S, ?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro a b hab
        exact absurd (Subsingleton.elim a b) hab
      · simp
      · exact (real_smul_one_le_smul_one (by linarith)).trans hlow
      · have hexp_lt : Real.exp (17 * Real.sqrt (δ / α_S)) < 36 :=
          exp_17_sqrt_lt_36 hδ hα_lb
        have hβ_ub : β_S ≤ 3600 * (β₀ / α₀) * δ := by
          have h1 : β_S = (β_S / α_S) * α_S := by field_simp
          have h2 : β_S / α_S ≤ 36 * (β₀ / α₀) := by
            calc β_S / α_S ≤ (β₀ / α₀) * Real.exp (17 * Real.sqrt (δ / α_S)) := hinv
              _ ≤ (β₀ / α₀) * 36 :=
                mul_le_mul_of_nonneg_left hexp_lt.le (div_nonneg hβ₀.le hα₀.le)
              _ = 36 * (β₀ / α₀) := by ring
          calc β_S = (β_S / α_S) * α_S := h1
            _ ≤ (36 * (β₀ / α₀)) * (100 * δ) :=
              mul_le_mul h2 hstop hα_pos.le (by positivity)
            _ = 3600 * (β₀ / α₀) * δ := by ring
        exact hup.trans (real_smul_one_le_smul_one hβ_ub)
    · have hα_gt : 100 * δ < α_S := lt_of_not_ge hstop
      have hu_nn : 0 ≤ δ / α_S := div_nonneg hδ.le hα_pos.le
      have hu_lt : δ / α_S < 0.01 := by
        rw [div_lt_iff₀ hα_pos]
        linarith
      obtain ⟨S₁, S₂, hdisj, hunion, h1_low, h1_up, h2_low, h2_up⟩ :=
        kadisonSinger_partition_psd v S α_S δ hα_pos hlow (fun i _ ↦ hv i)
      set η : ℝ := (1 / Real.sqrt 2 + Real.sqrt (δ / α_S)) ^ 2
      have hη_pos : 0 < η := by
        have hsq : 0 < 1 / Real.sqrt 2 := by positivity
        have hs : 0 ≤ Real.sqrt (δ / α_S) := Real.sqrt_nonneg _
        dsimp [η]
        positivity
      have hη_lt : η < 0.652 := ksEta_lt_of_lt hu_lt
      have h1m_gt : 0.348 < 1 - η := one_sub_ksEta_gt_of_lt hu_lt
      have h1m_pos : 0 < 1 - η := by linarith
      set α' : ℝ := (1 - η) * α_S
      set β' : ℝ := η * β_S
      have hα'_lb : 34 * δ < α' := by
        dsimp [α']
        nlinarith
      have hα'_pos : 0 < α' := by linarith
      have hβ'_pos : 0 < β' := mul_pos hη_pos hβ_pos
      have h1_low' : α' • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) := by
        dsimp [α']
        rw [mul_smul]
        exact (smul_le_smul_of_nonneg_left_matrix h1m_pos.le hlow).trans h1_low
      have h1_up' : ∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤ β' • (1 : Matrix d d 𝕜) := by
        dsimp [β']
        rw [mul_smul]
        exact h1_up.trans (smul_le_smul_of_nonneg_left_matrix hη_pos.le hup)
      have h2_low' : α' • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ S₂, vecMulVec (v i) (star (v i)) := by
        dsimp [α']
        rw [mul_smul]
        exact (smul_le_smul_of_nonneg_left_matrix h1m_pos.le hlow).trans h2_low
      have h2_up' : ∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤ β' • (1 : Matrix d d 𝕜) := by
        dsimp [β']
        rw [mul_smul]
        exact h2_up.trans (smul_le_smul_of_nonneg_left_matrix hη_pos.le hup)
      have hinv' : β' / α' ≤ (β₀ / α₀) * Real.exp (17 * Real.sqrt (δ / α')) := by
        set t : ℝ := Real.sqrt (δ / α_S)
        have ht0 : 0 ≤ t := Real.sqrt_nonneg _
        have ht_lt : t < 0.1 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith
        have hratio_exp : η / (1 - η) ≤ Real.exp (7 * t) := by
          have hη_eq : η = (1 / Real.sqrt 2 + t) ^ 2 := rfl
          rw [hη_eq]
          exact ksEta_div_one_sub_le_exp ht0 ht_lt
        have h1m_le_half : 1 - η ≤ 1 / 2 := by
          have hs_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          have hs_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
          have hη_ge : 1 / 2 ≤ η := by
            dsimp [η]
            nlinarith
          linarith
        have hsqrt_rel : Real.sqrt 2 * t ≤ Real.sqrt (δ / α') := by
          have hsq : (Real.sqrt 2 * t) ^ 2 ≤ (Real.sqrt (δ / α')) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hδ.le hα'_pos.le),
              Real.sq_sqrt hu_nn]
            dsimp [α']
            rw [mul_comm (1 - η) α_S, div_mul_eq_div_div, le_div_iff₀ h1m_pos]
            nlinarith [div_nonneg hδ.le hα_pos.le]
          exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) hsq
        have h17_rel : 17 * t + 7 * t ≤ 17 * Real.sqrt (δ / α') := by
          have hs2_lb : (1.412 : ℝ) < Real.sqrt 2 := by
            rw [Real.lt_sqrt (by norm_num)]
            norm_num
          nlinarith
        calc β' / α' = (η / (1 - η)) * (β_S / α_S) := by
              dsimp [α', β']
              field_simp
          _ ≤ Real.exp (7 * t) * ((β₀ / α₀) * Real.exp (17 * t)) :=
              mul_le_mul hratio_exp hinv (div_nonneg hβ_pos.le hα_pos.le) (Real.exp_pos _).le
          _ = (β₀ / α₀) * Real.exp (17 * t + 7 * t) := by
              rw [mul_left_comm, ← Real.exp_add, add_comm (7 * t)]
          _ ≤ (β₀ / α₀) * Real.exp (17 * Real.sqrt (δ / α')) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h17_rel) (div_nonneg hβ₀.le hα₀.le)
      have hS₁_ne : S₁.Nonempty := nonempty_of_smul_one_le_sum hα'_pos h1_low'
      have hS₂_ne : S₂.Nonempty := nonempty_of_smul_one_le_sum hα'_pos h2_low'
      have hcard_add : S.card = S₁.card + S₂.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hcard₁ : S₁.card < n := by
        have := hS₂_ne.card_pos
        omega
      have hcard₂ : S₂.card < n := by
        have := hS₁_ne.card_pos
        omega
      obtain ⟨t₁, J₁, hpw₁, hun₁, hbd₁⟩ :=
        ih S₁.card hcard₁ S₁ le_rfl α' β' hα'_lb hβ'_pos h1_low' h1_up' hinv'
      obtain ⟨t₂, J₂, hpw₂, hun₂, hbd₂⟩ :=
        ih S₂.card hcard₂ S₂ le_rfl α' β' hα'_lb hβ'_pos h2_low' h2_up' hinv'
      let J : Fin (t₁ + t₂) → Finset ι := Sum.elim J₁ J₂ ∘ finSumFinEquiv.symm
      refine ⟨t₁ + t₂, J, ?_, ?_, fun s ↦ ?_⟩
      · intro a b hab
        have hne : finSumFinEquiv.symm a ≠ finSumFinEquiv.symm b :=
          fun h ↦ hab (finSumFinEquiv.symm.injective h)
        cases ha : finSumFinEquiv.symm a with
        | inl i =>
          cases hb : finSumFinEquiv.symm b with
          | inl j =>
            have hij : i ≠ j := fun h ↦ hne (by rw [ha, hb, h])
            simpa [Function.onFun, J, ha, hb] using hpw₁ hij
          | inr j =>
            have hiS₁ : J₁ i ⊆ S₁ := hun₁ ▸ Finset.subset_biUnion_of_mem J₁ (Finset.mem_univ i)
            have hjS₂ : J₂ j ⊆ S₂ := hun₂ ▸ Finset.subset_biUnion_of_mem J₂ (Finset.mem_univ j)
            simpa [Function.onFun, J, ha, hb] using hdisj.mono hiS₁ hjS₂
        | inr i =>
          cases hb : finSumFinEquiv.symm b with
          | inl j =>
            have hiS₂ : J₂ i ⊆ S₂ := hun₂ ▸ Finset.subset_biUnion_of_mem J₂ (Finset.mem_univ i)
            have hjS₁ : J₁ j ⊆ S₁ := hun₁ ▸ Finset.subset_biUnion_of_mem J₁ (Finset.mem_univ j)
            simpa [Function.onFun, J, ha, hb] using hdisj.symm.mono hiS₂ hjS₁
          | inr j =>
            have hij : i ≠ j := fun h ↦ hne (by rw [ha, hb, h])
            simpa [Function.onFun, J, ha, hb] using hpw₂ hij
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, J, Function.comp_apply]
        constructor
        · rintro ⟨s, hs⟩
          cases hs' : finSumFinEquiv.symm s with
          | inl i =>
            rw [hs', Sum.elim_inl] at hs
            exact hunion ▸ Finset.mem_union_left S₂
              (hun₁ ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩)
          | inr j =>
            rw [hs', Sum.elim_inr] at hs
            exact hunion ▸ Finset.mem_union_right S₁
              (hun₂ ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩)
        · intro hx
          rw [← hunion, Finset.mem_union] at hx
          rcases hx with hx₁ | hx₂
          · rw [← hun₁, Finset.mem_biUnion] at hx₁
            obtain ⟨i, _, hi⟩ := hx₁
            refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
            simpa using hi
          · rw [← hun₂, Finset.mem_biUnion] at hx₂
            obtain ⟨j, _, hj⟩ := hx₂
            refine ⟨finSumFinEquiv (Sum.inr j), ?_⟩
            simpa using hj
      · cases hs : finSumFinEquiv.symm s with
        | inl i => simpa [J, hs] using hbd₁ i
        | inr j => simpa [J, hs] using hbd₂ j

/-- **Nitzan–Olevskii–Ulanovskii iterated Kadison–Singer partition**: any finite frame
`v : ι → EuclideanSpace 𝕜 d` satisfying `α • 1 ≤ ∑ i, vecMulVec (v i) (star (v i)) ≤ β • 1`
with `100 * δ < α` and `‖v i‖ ^ 2 ≤ δ` (`0 < δ`) can be partitioned into pairwise disjoint subsets
`J : Fin t → Finset ι` covering `Finset.univ` such that every partial frame operator satisfies
`(25 * δ) • 1 ≤ ∑ i ∈ J s, vecMulVec (v i) (star (v i)) ≤ (3600 * (β / α) * δ) • 1`. -/
theorem kadisonSinger_iterated_partition {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Nonempty d] [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace 𝕜 d) (α β δ : ℝ) (hδ : 0 < δ) (hδα : 100 * δ < α)
    (hlow : α • (1 : Matrix d d 𝕜) ≤ ∑ i : ι, vecMulVec (v i) (star (v i)))
    (hup : ∑ i : ι, vecMulVec (v i) (star (v i)) ≤ β • (1 : Matrix d d 𝕜))
    (hv : ∀ i : ι, ‖v i‖ ^ 2 ≤ δ) :
    ∃ (t : ℕ) (J : Fin t → Finset ι),
      Pairwise (Function.onFun Disjoint J) ∧
        Finset.univ.biUnion J = Finset.univ ∧
        ∀ s : Fin t,
          (25 * δ) • (1 : Matrix d d 𝕜) ≤ ∑ i ∈ J s, vecMulVec (v i) (star (v i)) ∧
            ∑ i ∈ J s, vecMulVec (v i) (star (v i)) ≤
              (3600 * (β / α) * δ) • (1 : Matrix d d 𝕜) := by
  have hα : 0 < α := by linarith
  have hαβ : α ≤ β := le_of_smul_one_le_smul_one (hlow.trans hup)
  have hβ : 0 < β := hα.trans_le hαβ
  have hinv0 : β / α ≤ (β / α) * Real.exp (17 * Real.sqrt (δ / α)) :=
    le_mul_of_one_le_right (div_nonneg hβ.le hα.le) (Real.one_le_exp (by positivity))
  exact iterated_partition_aux v α β δ hα hβ hδ hv (Finset.univ : Finset ι).card
    Finset.univ le_rfl α β (by linarith) hβ hlow hup hinv0

/-! ### Unconditional Base Cases and Sharpness Witness -/

/-- Unconditional threshold case of the Kadison–Singer two-partition bound: whenever
`(1 - 1 / √2) ^ 2 ≤ ε`, the trivial partition `S₁ = Finset.univ`, `S₂ = ∅` already satisfies the
upper bound `((1 / √2 + √ε) ^ 2) • 1` under standard Lean axioms. -/
theorem kadisonSinger_partition_two_of_ge {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [DecidableEq d] [Fintype ι]
    (v : ι → EuclideanSpace 𝕜 d) (ε : ℝ) (hε : (1 - 1 / Real.sqrt 2) ^ 2 ≤ ε)
    (hsum : ∑ i : ι, vecMulVec (v i) (star (v i)) = (1 : Matrix d d 𝕜)) :
    ∃ S₁ S₂ : Finset ι, (∀ i : ι, i ∈ S₁ ↔ i ∉ S₂) ∧
      (∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) ∧
      (∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) := by
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hdiff_nn : 0 ≤ 1 - 1 / Real.sqrt 2 :=
    sub_nonneg.mpr (div_le_one_of_le₀ hs2_ge (Real.sqrt_nonneg 2))
  have hsqrt_le : 1 - 1 / Real.sqrt 2 ≤ Real.sqrt ε := by
    rw [← Real.sqrt_sq hdiff_nn]
    exact Real.sqrt_le_sqrt hε
  have hge1 : 1 ≤ (1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 := by
    have h1 : 1 ≤ 1 / Real.sqrt 2 + Real.sqrt ε := by linarith
    nlinarith
  refine ⟨Finset.univ, ∅, fun _ ↦ by simp, ?_, ?_⟩
  · simpa only [hsum, one_smul] using
      (by simpa only [one_smul] using real_smul_one_le_smul_one (𝕜 := 𝕜) (d := d) hge1)
  · simpa only [Finset.sum_empty] using
      zero_le_real_smul_one (𝕜 := 𝕜) (d := d) (by positivity)

/-- Unconditional singleton-index case (`Fintype.card ι = 1`) of the Kadison–Singer two-partition
bound under standard Lean axioms. -/
theorem kadisonSinger_partition_two_card_one {𝕜 : Type*} {d : Type u} {ι : Type v}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype ι]
    (hcard : Fintype.card ι = 1)
    (v : ι → EuclideanSpace 𝕜 d) (ε : ℝ)
    (hsum : ∑ i : ι, vecMulVec (v i) (star (v i)) = (1 : Matrix d d 𝕜))
    (hv : ∀ i : ι, ‖v i‖ ^ 2 ≤ ε) :
    ∃ S₁ S₂ : Finset ι, (∀ i : ι, i ∈ S₁ ↔ i ∉ S₂) ∧
      (∑ i ∈ S₁, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) ∧
      (∑ i ∈ S₂, vecMulVec (v i) (star (v i)) ≤
        ((1 / Real.sqrt 2 + Real.sqrt ε) ^ 2 : ℝ) • (1 : Matrix d d 𝕜)) := by
  by_cases hd : Nonempty d
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
    have hsingle : vecMulVec (v i₀ : d → 𝕜) (star (v i₀ : d → 𝕜)) = (1 : Matrix d d 𝕜) := by
      have huniq : Finset.univ = ({i₀} : Finset ι) := by
        ext i
        simp [hi₀ i]
      simpa [huniq] using hsum
    have htr : RCLike.re (vecMulVec (v i₀ : d → 𝕜) (star (v i₀ : d → 𝕜))).trace =
        (Fintype.card d : ℝ) := by
      rw [hsingle, Matrix.trace_one]
      simp
    have hnorm_eq : ‖v i₀‖ ^ 2 = (Fintype.card d : ℝ) := by
      rw [← re_dotProduct_vecMulVec_self_trace (v i₀), htr]
    have h1_le_eps : 1 ≤ ε := by
      have hcard_pos : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast Fintype.card_pos
      linarith [hv i₀]
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hdiff_nn : 0 ≤ 1 - 1 / Real.sqrt 2 :=
      sub_nonneg.mpr (div_le_one_of_le₀ hs2_ge (Real.sqrt_nonneg 2))
    have hdiff_le : 1 - 1 / Real.sqrt 2 ≤ 1 := by
      have : 0 ≤ 1 / Real.sqrt 2 := by positivity
      linarith
    have hthr : (1 - 1 / Real.sqrt 2) ^ 2 ≤ ε := by
      nlinarith
    exact kadisonSinger_partition_two_of_ge v ε hthr hsum
  · have : IsEmpty d := not_nonempty_iff.mp hd
    refine ⟨Finset.univ, ∅, fun _ ↦ by simp, ?_, ?_⟩ <;>
      exact le_of_eq (Subsingleton.elim _ _)

/-- Unconditional sharpness counterexample under standard Lean axioms: for the one-element
orthonormal frame `v _ = EuclideanSpace.single 0 (1 : ℂ)` in `EuclideanSpace ℂ (Fin 1)` (where
`ε = 1` satisfies the Parseval identity and norm bound), every bipartition `(S₁, S₂)` fails any
simultaneous upper bound `c < 1`. -/
theorem kadisonSinger_partition_two_sharpness :
    (∑ _ : Fin 1,
      vecMulVec ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) : Fin 1 → ℂ)
        (star ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) :
          Fin 1 → ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    (∀ _ : Fin 1, ‖EuclideanSpace.single (0 : Fin 1) (1 : ℂ)‖ ^ 2 ≤ (1 : ℝ)) ∧
    ∀ (c : ℝ), c < 1 →
      ¬ ∃ S₁ S₂ : Finset (Fin 1), (∀ i : Fin 1, i ∈ S₁ ↔ i ∉ S₂) ∧
        (∑ _ ∈ S₁,
          vecMulVec
            ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) : Fin 1 → ℂ)
            (star ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) :
              Fin 1 → ℂ)) ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
        (∑ _ ∈ S₂,
          vecMulVec
            ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) : Fin 1 → ℂ)
            (star ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) :
              Fin 1 → ℂ)) ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  let v₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
  have hsingle_mat : vecMulVec (v₀ : Fin 1 → ℂ) (star (v₀ : Fin 1 → ℂ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b
    fin_cases a; fin_cases b
    simp [v₀, vecMulVec_apply]
  have hsum : ∑ _ : Fin 1, vecMulVec (v₀ : Fin 1 → ℂ) (star (v₀ : Fin 1 → ℂ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simpa using hsingle_mat
  have hnorm : ‖v₀‖ ^ 2 ≤ (1 : ℝ) := by
    simp [v₀, PiLp.norm_single]
  refine ⟨hsum, fun _ ↦ hnorm, fun c hc ⟨S₁, S₂, hpart, h1, h2⟩ ↦ ?_⟩
  have hle_one : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    by_cases hmem : (0 : Fin 1) ∈ S₁
    · have hS₁ : S₁ = {0} := by
        ext i
        fin_cases i
        simp [hmem]
      rw [hS₁, Finset.sum_singleton, hsingle_mat] at h1
      exact h1
    · have hmem₂ : (0 : Fin 1) ∈ S₂ := by
        by_contra hmem₂
        exact hmem ((hpart 0).mpr hmem₂)
      have hS₂ : S₂ = {0} := by
        ext i
        fin_cases i
        simp [hmem₂]
      rw [hS₂, Finset.sum_singleton, hsingle_mat] at h2
      exact h2
  have h1c : (1 : ℝ) ≤ c := le_of_smul_one_le_smul_one
    (by simpa only [one_smul] using hle_one :
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  linarith

/-- Unconditional joint satisfiability witness for `Matrix.kadisonSinger_iterated_partition` on
`EuclideanSpace ℝ (Fin 2)` using `402` scaled standard basis vectors (`201` copies per axis) with
`α = β = 1` and `δ = 1 / 201`. -/
theorem kadisonSinger_iterated_partition_witness :
    let v : Fin 2 × Fin 201 → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ (1 / Real.sqrt 201) • EuclideanSpace.single p.1 (1 : ℝ)
    (0 : ℝ) < 1 / 201 ∧
      100 * (1 / 201 : ℝ) < 1 ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        ∑ p : Fin 2 × Fin 201, vecMulVec (v p) (star (v p)) ∧
      ∑ p : Fin 2 × Fin 201, vecMulVec (v p) (star (v p)) ≤
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∀ p : Fin 2 × Fin 201, ‖v p‖ ^ 2 ≤ (1 / 201 : ℝ) := by
  intro v
  have hsum : ∑ p : Fin 2 × Fin 201, vecMulVec (v p) (star (v p)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : Fin 2, ∑ j : Fin 201, vecMulVec (v (k, j)) (star (v (k, j))) =
        Matrix.single k k (1 : ℝ) := fun k ↦ by
      have hterm : ∀ j : Fin 201, vecMulVec (v (k, j)) (star (v (k, j))) =
          ((1 / 201 : ℝ)) • Matrix.single k k (1 : ℝ) := fun j ↦ by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
        ext a b
        simp only [v, vecMulVec_apply, star_trivial, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, Matrix.single_apply]
        by_cases ha : a = k <;> by_cases hb : b = k
        · subst ha hb
          simp only [↓reduceIte, true_and, mul_one, one_div]
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        · simp [ha, hb, Ne.symm hb]
        · simp [ha, hb, Ne.symm ha]
        · simp [ha, hb, Ne.symm ha]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp_rw [hinner, Fin.sum_univ_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hv : ∀ p : Fin 2 × Fin 201, ‖v p‖ ^ 2 ≤ (1 / 201 : ℝ) := fun p ↦ by
    simp only [v, norm_smul, PiLp.norm_single, Real.norm_eq_abs, one_div, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_one, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 201), le_refl]
  refine ⟨by norm_num, by norm_num, le_of_eq ?_, le_of_eq ?_, hv⟩ <;> rw [hsum, one_smul]

end

end Matrix
