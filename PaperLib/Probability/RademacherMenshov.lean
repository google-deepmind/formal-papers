module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Rademacher–Menshov $L^2$ Maximal Inequalities for Orthogonal and Pairwise Independent Arrays

This module develops the one-dimensional and multidimensional Rademacher–Menshov $L^2$ maximal
inequalities for partial sums of pairwise orthogonal and pairwise independent mean-zero random
vectors taking values in a real inner product or Hilbert space:

1. **Rademacher–Menshov constants and integer boxes**: `ProbabilityTheory.rademacherMenshovConst`
   ($C_{\mathrm{RM}}(d) = (\log(3/2))^{-2d}$), positivity and dimension recurrence, and
   coordinatewise closed boxes `ProbabilityTheory.boxIcc` in $\mathbb{N}^d$ with membership,
   nonemptiness, and monotonicity APIs.
2. **Orthogonality and Pythagorean $L^2$ identities**:
   `ProbabilityTheory.IndepFun.integral_inner_eq_zero` and
   `ProbabilityTheory.IndepFun.integral_inner_eq_zero_right` (via `IndepFun.integral_bilin`
   and `innerSL ℝ`), yielding the Pythagorean identities
   `ProbabilityTheory.integral_norm_sum_sq_eq_of_orthogonal` and
   `ProbabilityTheory.integral_norm_sum_sq_eq_of_pairwise_indep`.
3. **One-dimensional and multidimensional $L^2$ maximal inequalities**: dyadic Cartesian box
   decompositions yielding `ProbabilityTheory.integral_sup_norm_sum_Icc_sq_le_rademacherMenshov`,
   `ProbabilityTheory.integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal`,
   `ProbabilityTheory.integral_sup_norm_boxIcc_sq_le_rademacherMenshov`, and the
   extended-nonnegative (`ENNReal`) version
   `ProbabilityTheory.lintegral_sup_norm_boxIcc_sq_le_rademacherMenshov` without a priori $L^2$
   integrability hypotheses.
4. **Product-space Rademacher witness**: `ProbabilityTheory.exists_rademacherMenshov_witness`
   constructing an explicit product probability space of `Bool`-valued Rademacher random variables
   verifying $C_{\mathrm{RM}}(d) > 0$ and strict positivity of both sides of the maximal bound in
   every dimension.

## Main declarations

- `ProbabilityTheory.rademacherMenshovConst`, `ProbabilityTheory.rademacherMenshovConst_def`,
  `ProbabilityTheory.rademacherMenshovConst_zero`, `ProbabilityTheory.rademacherMenshovConst_pos`,
  `ProbabilityTheory.rademacherMenshovConst_succ`.
- `ProbabilityTheory.boxIcc`, `ProbabilityTheory.boxIcc_def`, `ProbabilityTheory.mem_boxIcc`,
  `ProbabilityTheory.boxIcc_nonempty`, `ProbabilityTheory.boxIcc_mono`.
- `ProbabilityTheory.IndepFun.integral_inner_eq_zero`,
  `ProbabilityTheory.IndepFun.integral_inner_eq_zero_right`,
  `ProbabilityTheory.integral_norm_sum_sq_eq_of_orthogonal`,
  `ProbabilityTheory.integral_norm_sum_sq_eq_of_pairwise_indep`.
- `ProbabilityTheory.integral_sup_norm_sum_Icc_sq_le_rademacherMenshov`,
  `ProbabilityTheory.integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal`,
  `ProbabilityTheory.integral_sup_norm_boxIcc_sq_le_rademacherMenshov`,
  `ProbabilityTheory.lintegral_sup_norm_boxIcc_sq_le_rademacherMenshov`, and
  `ProbabilityTheory.lintegral_enorm_sup_norm_boxIcc_sq_le_rademacherMenshov`.
- `ProbabilityTheory.exists_rademacherMenshov_witness`.

## References

* Dat Thai Van, *A note on convergence in mean for $d$-dimensional arrays of random vectors in
  Hilbert spaces under the Ces\`{a}ro uniform integrability*, arXiv:2207.11487 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section ConstantsAndBoxes

/-- Dimension-dependent Rademacher–Menshov constant
$C_{\mathrm{RM}}(d) = (\log(3/2))^{-2d}$. -/
noncomputable def rademacherMenshovConst (d : ℕ) : ℝ :=
  (Real.log (3 / 2)) ^ (-(2 * (d : ℝ)))

/-- Definitional unfolding of `ProbabilityTheory.rademacherMenshovConst`. -/
theorem rademacherMenshovConst_def (d : ℕ) :
    rademacherMenshovConst d = (Real.log (3 / 2)) ^ (-(2 * (d : ℝ))) :=
  rfl

/-- At dimension zero, the Rademacher–Menshov constant equals `1`. -/
@[simp]
theorem rademacherMenshovConst_zero : rademacherMenshovConst 0 = 1 := by
  simp [rademacherMenshovConst]

/-- The Rademacher–Menshov constant is strictly positive in every dimension. -/
theorem rademacherMenshovConst_pos (d : ℕ) : 0 < rademacherMenshovConst d :=
  Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _

/-- Multiplicative recurrence for `ProbabilityTheory.rademacherMenshovConst` under dimension
increment. -/
theorem rademacherMenshovConst_succ (d : ℕ) :
    rademacherMenshovConst (d + 1) = rademacherMenshovConst 1 * rademacherMenshovConst d := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  simp only [rademacherMenshovConst, Nat.cast_add, Nat.cast_one]
  rw [← Real.rpow_add hlog]
  ring_nf

/-- Coordinatewise closed integer box $\prod_{r=0}^{d-1} [a_r, b_r]$ in $\mathbb{N}^d$. -/
def boxIcc {d : ℕ} (a b : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun r ↦ Finset.Icc (a r) (b r)

/-- Definitional unfolding of `ProbabilityTheory.boxIcc`. -/
theorem boxIcc_def {d : ℕ} (a b : Fin d → ℕ) :
    boxIcc a b = Fintype.piFinset fun r ↦ Finset.Icc (a r) (b r) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.boxIcc`. -/
@[simp, grind =]
theorem mem_boxIcc {d : ℕ} {a b k : Fin d → ℕ} :
    k ∈ boxIcc a b ↔ ∀ r, a r ≤ k r ∧ k r ≤ b r := by
  simp [boxIcc]

/-- A coordinatewise box `boxIcc a b` is nonempty if and only if `a r ≤ b r` for every
coordinate `r`. -/
theorem boxIcc_nonempty {d : ℕ} {a b : Fin d → ℕ} :
    (boxIcc a b).Nonempty ↔ ∀ r, a r ≤ b r :=
  ⟨fun ⟨_, hk⟩ r ↦ (mem_boxIcc.1 hk r).1.trans (mem_boxIcc.1 hk r).2,
    fun h ↦ ⟨a, mem_boxIcc.2 fun r ↦ ⟨le_rfl, h r⟩⟩⟩

/-- Inclusion monotonicity of `ProbabilityTheory.boxIcc` under coordinatewise bounds. -/
theorem boxIcc_mono {d : ℕ} {a₁ a₂ b₁ b₂ : Fin d → ℕ}
    (ha : ∀ r, a₂ r ≤ a₁ r) (hb : ∀ r, b₁ r ≤ b₂ r) :
    boxIcc a₁ b₁ ⊆ boxIcc a₂ b₂ := by
  intro k hk
  rw [mem_boxIcc] at hk ⊢
  intro r
  exact ⟨(ha r).trans (hk r).1, (hk r).2.trans (hb r)⟩

end ConstantsAndBoxes

section OrthogonalityAndPythagorean

/-- Independent square-integrable Hilbert-space random vectors are orthogonal whenever the left
factor has mean zero. -/
theorem IndepFun.integral_inner_eq_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] {X Y : Ω → H} (hXY : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hX0 : ∫ ω, X ω ∂μ = 0) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ ∧ ∫ ω, ⟪X ω, Y ω⟫ ∂μ = 0 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  refine ⟨(hXY.integrable_bilin hX1 hY1 (innerSL ℝ)).congr
    (ae_of_all _ fun ω ↦ innerSL_apply_apply ℝ (X ω) (Y ω)), ?_⟩
  have hbilin := hXY.integral_bilin hX1 hY1 (innerSL ℝ)
  have heq : (fun ω ↦ ((innerSL ℝ) (X ω)) (Y ω)) = fun ω ↦ ⟪X ω, Y ω⟫ :=
    funext fun ω ↦ innerSL_apply_apply ℝ (X ω) (Y ω)
  rw [heq] at hbilin
  simpa [hX0] using hbilin

/-- Independent square-integrable Hilbert-space random vectors are orthogonal whenever the right
factor has mean zero. -/
theorem IndepFun.integral_inner_eq_zero_right {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {X Y : Ω → H} (hXY : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY0 : ∫ ω, Y ω ∂μ = 0) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ ∧ ∫ ω, ⟪X ω, Y ω⟫ ∂μ = 0 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  refine ⟨(hXY.integrable_bilin hX1 hY1 (innerSL ℝ)).congr
    (ae_of_all _ fun ω ↦ innerSL_apply_apply ℝ (X ω) (Y ω)), ?_⟩
  have hbilin := hXY.integral_bilin hX1 hY1 (innerSL ℝ)
  have heq : (fun ω ↦ ((innerSL ℝ) (X ω)) (Y ω)) = fun ω ↦ ⟪X ω, Y ω⟫ :=
    funext fun ω ↦ innerSL_apply_apply ℝ (X ω) (Y ω)
  rw [heq] at hbilin
  simpa [hY0] using hbilin

private lemma memLp_finsetSum {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] (s : Finset ι) {X : ι → Ω → H} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha' : MemLp (X a) 2 μ := hX a (Finset.mem_insert_self a t)
    have ht' : MemLp (fun ω ↦ ∑ i ∈ t, X i ω) 2 μ :=
      ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    convert ha'.add ht' using 1
    ext ω
    simp [Finset.sum_insert ha]

private lemma integrable_norm_sq_of_memLp {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] {f : Ω → H} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (hf.norm.integrable_mul hf.norm).congr (ae_of_all _ fun ω ↦ (sq ‖f ω‖).symm)

/-- Pythagorean $L^2$ identity for a finite sum of pairwise orthogonal square-integrable
random vectors in a real inner product space. -/
theorem integral_norm_sum_sq_eq_of_orthogonal {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Finset ι}
    {X : ι → Ω → H} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (horth : Set.Pairwise (s : Set ι) fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ∧
      ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  refine ⟨memLp_finsetSum s hX, ?_⟩
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫) μ := by
    intro i hi j hj
    exact ((hX i hi).norm.integrable_mul (hX j hj).norm).mono'
      ((hX i hi).aestronglyMeasurable.inner (hX j hj).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ norm_inner_le_norm _ _)
  simp_rw [← real_inner_self_eq_norm_sq, _root_.sum_inner, _root_.inner_sum]
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj,
    Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ horth hi hj hji.symm]

/-- Pythagorean $L^2$ identity for a finite sum of pairwise independent mean-zero
square-integrable random vectors in a real Hilbert space. -/
theorem integral_norm_sum_sq_eq_of_pairwise_indep {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {s : Finset ι} {X : ι → Ω → H}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hindep : Set.Pairwise (s : Set ι) fun i j ↦ X i ⟂ᵢ[μ] X j) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ∧
      ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
  integral_norm_sum_sq_eq_of_orthogonal hX fun _ hi _ hj hij ↦
    ((hindep hi hj hij).integral_inner_eq_zero (hX _ hi) (hX _ hj) (hmean _ hi)).2

end OrthogonalityAndPythagorean

section DyadicHelpers

private def dyadicBlock (R ℓ j : ℕ) : Finset ℕ :=
  Finset.Ico (j * 2 ^ (R - ℓ)) ((j + 1) * 2 ^ (R - ℓ))

private lemma dyadicBlock_pairwiseDisjoint (R ℓ : ℕ) :
    Pairwise fun j₁ j₂ ↦ Disjoint (dyadicBlock R ℓ j₁) (dyadicBlock R ℓ j₂) := by
  intro j₁ j₂ hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [dyadicBlock, Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (j₁ + 1) * 2 ^ (R - ℓ) ≤ j₂ * 2 ^ (R - ℓ) := Nat.mul_le_mul_right _ h
    omega
  · have hle : (j₂ + 1) * 2 ^ (R - ℓ) ≤ j₁ * 2 ^ (R - ℓ) := Nat.mul_le_mul_right _ h
    omega

private lemma biUnion_dyadicBlock_eq_range (R ℓ : ℕ) (hℓ : ℓ ≤ R) :
    (Finset.range (2 ^ ℓ)).biUnion (dyadicBlock R ℓ) = Finset.range (2 ^ R) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, dyadicBlock, Finset.mem_Ico]
  have hpow : 2 ^ R = 2 ^ ℓ * 2 ^ (R - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓ]
  have hs_pos : 0 < 2 ^ (R - ℓ) := Nat.pos_of_ne_zero (by positivity)
  constructor
  · rintro ⟨j, hj, _, hx2⟩
    rw [hpow]
    exact lt_of_lt_of_le hx2 (Nat.mul_le_mul_right _ hj)
  · intro hx
    have hdiv : (x / 2 ^ (R - ℓ)) * 2 ^ (R - ℓ) + x % 2 ^ (R - ℓ) = x := by
      rw [mul_comm]
      exact Nat.div_add_mod x (2 ^ (R - ℓ))
    have hmod : x % 2 ^ (R - ℓ) < 2 ^ (R - ℓ) := Nat.mod_lt x hs_pos
    have hmul : (x / 2 ^ (R - ℓ) + 1) * 2 ^ (R - ℓ) =
        (x / 2 ^ (R - ℓ)) * 2 ^ (R - ℓ) + 2 ^ (R - ℓ) := by
      rw [add_mul, one_mul]
    refine ⟨x / 2 ^ (R - ℓ), ?_, ?_, ?_⟩
    · rw [hpow, mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    · omega
    · omega

private lemma dyadicBlock_succ_succ (R ℓ j : ℕ) :
    dyadicBlock (R + 1) (ℓ + 1) j = dyadicBlock R ℓ j := by
  simp [dyadicBlock]

private lemma dyadicBlock_succ_shift (R ℓ j : ℕ) (hℓ : ℓ ≤ R) :
    (dyadicBlock R ℓ j).image (· + 2 ^ R) = dyadicBlock (R + 1) (ℓ + 1) (2 ^ ℓ + j) := by
  rw [dyadicBlock_succ_succ]
  have hpow : 2 ^ R = 2 ^ ℓ * 2 ^ (R - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓ]
  have h1 : (2 ^ ℓ + j) * 2 ^ (R - ℓ) = 2 ^ R + j * 2 ^ (R - ℓ) := by
    rw [add_mul, ← hpow]
  have h2 : (2 ^ ℓ + j + 1) * 2 ^ (R - ℓ) = 2 ^ R + (j + 1) * 2 ^ (R - ℓ) := by
    calc (2 ^ ℓ + j + 1) * 2 ^ (R - ℓ)
        = (2 ^ ℓ + j) * 2 ^ (R - ℓ) + 2 ^ (R - ℓ) := by rw [add_mul, one_mul]
      _ = 2 ^ R + (j * 2 ^ (R - ℓ) + 2 ^ (R - ℓ)) := by rw [h1, add_assoc]
      _ = 2 ^ R + (j + 1) * 2 ^ (R - ℓ) := by rw [add_mul, one_mul]
  ext y
  simp only [Finset.mem_image, dyadicBlock, Finset.mem_Ico]
  rw [h1, h2]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    omega
  · rintro ⟨hy1, hy2⟩
    refine ⟨y - 2 ^ R, ⟨by omega, by omega⟩, by omega⟩

private lemma exists_dyadic_decomp_range (R : ℕ) :
    ∀ K ≤ 2 ^ R, ∃ S : Finset (Σ ℓ : Fin (R + 1), Fin (2 ^ ℓ.val)),
      (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
      Set.Pairwise (S : Set (Σ ℓ : Fin (R + 1), Fin (2 ^ ℓ.val)))
        (fun p q ↦ Disjoint (dyadicBlock R p.1.val p.2.val) (dyadicBlock R q.1.val q.2.val)) ∧
      Finset.range K = S.biUnion fun p ↦ dyadicBlock R p.1.val p.2.val := by
  induction R with
  | zero =>
    intro K hK
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · refine ⟨{⟨⟨0, Nat.zero_lt_succ 0⟩, ⟨0, Nat.zero_lt_succ 0⟩⟩}, ?_, ?_, ?_⟩
      · intro p hp q hq _
        rw [Finset.mem_singleton] at hp hq
        exact hp.trans hq.symm
      · simp
      · ext x
        simp [dyadicBlock]
  | succ R ih =>
    intro K hK
    by_cases hfull : K = 2 ^ (R + 1)
    · subst hfull
      refine ⟨{⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩}, ?_, ?_, ?_⟩
      · intro p hp q hq _
        rw [Finset.mem_singleton] at hp hq
        exact hp.trans hq.symm
      · simp
      · ext x
        simp [dyadicBlock]
    · by_cases hle : K ≤ 2 ^ R
      · obtain ⟨S₀, hinj, hdisj, hunion⟩ := ih K hle
        let lift : (Σ ℓ : Fin (R + 1), Fin (2 ^ ℓ.val)) →
            (Σ ℓ : Fin (R + 2), Fin (2 ^ ℓ.val)) :=
          fun p ↦ ⟨p.1.succ, ⟨p.2.val,
            lt_of_lt_of_le p.2.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))⟩⟩
        refine ⟨S₀.image lift, ?_, ?_, ?_⟩
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
          exact congrArg lift (hinj p₀ hp₀ q₀ hq₀ (Fin.succ_injective _ hpq))
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
          have hpq₀ : p₀ ≠ q₀ := fun h ↦ hpq (congrArg lift h)
          simpa only [lift, Fin.val_succ, dyadicBlock_succ_succ] using hdisj hp₀ hq₀ hpq₀
        · rw [hunion]
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, b⟩, hab, hx⟩
            refine ⟨lift ⟨a, b⟩, ⟨⟨a, b⟩, hab, rfl⟩, ?_⟩
            simpa only [lift, Fin.val_succ, dyadicBlock_succ_succ] using hx
          · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, hx⟩
            exact ⟨⟨a, b⟩, hab, by simpa only [lift, Fin.val_succ, dyadicBlock_succ_succ] using hx⟩
      · have hgt : 2 ^ R < K := Nat.lt_of_not_ge hle
        have hlt : K < 2 ^ (R + 1) := lt_of_le_of_ne hK hfull
        have hK'lt : K - 2 ^ R < 2 ^ R := by rw [pow_succ'] at hlt; omega
        obtain ⟨S₀, hinj, hdisj, hunion⟩ := ih (K - 2 ^ R) hK'lt.le
        have hno0 : ∀ p ∈ S₀, p.1.val ≠ 0 := by
          intro p hp hp0
          have hj0 : p.2.val = 0 := by
            have hlt2 : p.2.val < 2 ^ 0 := hp0 ▸ p.2.isLt
            omega
          have hsub : Finset.range (2 ^ R) ⊆ Finset.range (K - 2 ^ R) := by
            rw [hunion]
            intro x hx
            refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
            simp only [dyadicBlock, hp0, hj0, tsub_zero, zero_mul, zero_add, one_mul,
              Finset.mem_Ico, zero_le, true_and]
            exact Finset.mem_range.mp hx
          have hmem : 2 ^ R - 1 ∈ Finset.range (2 ^ R) :=
            Finset.mem_range.mpr (Nat.sub_lt (Nat.pow_pos (by norm_num)) one_pos)
          have hmem' := Finset.mem_range.mp (hsub hmem)
          omega
        let shift : (Σ ℓ : Fin (R + 1), Fin (2 ^ ℓ.val)) →
            (Σ ℓ : Fin (R + 2), Fin (2 ^ ℓ.val)) :=
          fun p ↦ ⟨p.1.succ, ⟨2 ^ p.1.val + p.2.val, by rw [Fin.val_succ, pow_succ']; omega⟩⟩
        let head : Σ ℓ : Fin (R + 2), Fin (2 ^ ℓ.val) :=
          ⟨⟨1, by omega⟩, ⟨0, by norm_num⟩⟩
        have hhead_block : dyadicBlock (R + 1) head.1.val head.2.val = Finset.range (2 ^ R) := by
          ext x
          simp [dyadicBlock, head]
        have hshift_block : ∀ p : Σ ℓ : Fin (R + 1), Fin (2 ^ ℓ.val),
            dyadicBlock (R + 1) (shift p).1.val (shift p).2.val =
              (dyadicBlock R p.1.val p.2.val).image (· + 2 ^ R) := by
          intro p
          exact (dyadicBlock_succ_shift R p.1.val p.2.val (Nat.lt_succ_iff.mp p.1.isLt)).symm
        refine ⟨insert head (S₀.image shift), ?_, ?_, ?_⟩
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · exfalso
            rcases Finset.mem_image.mp hq' with ⟨q₀, hq₀, rfl⟩
            have hval : head.1.val = (shift q₀).1.val := congrArg Fin.val hpq
            simp only [head, shift, Fin.val_succ] at hval
            exact hno0 q₀ hq₀ (by omega)
          · exfalso
            rcases Finset.mem_image.mp hp' with ⟨p₀, hp₀, rfl⟩
            have hval : (shift p₀).1.val = head.1.val := congrArg Fin.val hpq
            simp only [head, shift, Fin.val_succ] at hval
            exact hno0 p₀ hp₀ (by omega)
          · rcases Finset.mem_image.mp hp' with ⟨p₀, hp₀, rfl⟩
            rcases Finset.mem_image.mp hq' with ⟨q₀, hq₀, rfl⟩
            exact congrArg shift (hinj p₀ hp₀ q₀ hq₀ (Fin.succ_injective _ hpq))
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · rcases Finset.mem_image.mp hq' with ⟨q₀, _, rfl⟩
            rw [hhead_block, hshift_block, Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [Finset.mem_range] at hx₁
            rcases Finset.mem_image.mp hx₂ with ⟨y, _, rfl⟩
            omega
          · rcases Finset.mem_image.mp hp' with ⟨p₀, _, rfl⟩
            rw [hhead_block, hshift_block, Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_image.mp hx₁ with ⟨y, _, rfl⟩
            rw [Finset.mem_range] at hx₂
            omega
          · rcases Finset.mem_image.mp hp' with ⟨p₀, hp₀, rfl⟩
            rcases Finset.mem_image.mp hq' with ⟨q₀, hq₀, rfl⟩
            have hpq₀ : p₀ ≠ q₀ := fun h ↦ hpq (congrArg shift h)
            rw [hshift_block, hshift_block, Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.mp hx₂ with ⟨y₂, hy₂, heq⟩
            have hy : y₁ = y₂ := by omega
            subst hy
            exact Finset.disjoint_left.mp (hdisj hp₀ hq₀ hpq₀) hy₁ hy₂
        · rw [Finset.biUnion_insert, hhead_block]
          ext x
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · intro hx
            rcases lt_or_ge x (2 ^ R) with hxlt | hxge
            · exact Or.inl hxlt
            · refine Or.inr ?_
              have hx' : x - 2 ^ R ∈ Finset.range (K - 2 ^ R) := Finset.mem_range.mpr (by omega)
              rw [hunion, Finset.mem_biUnion] at hx'
              rcases hx' with ⟨p, hp, hmem⟩
              refine ⟨shift p, ⟨p, hp, rfl⟩, ?_⟩
              rw [hshift_block p, Finset.mem_image]
              exact ⟨x - 2 ^ R, hmem, by omega⟩
          · rintro (hx | ⟨q, ⟨p, hp, rfl⟩, hmem⟩)
            · omega
            · rw [hshift_block p, Finset.mem_image] at hmem
              rcases hmem with ⟨y, hy, rfl⟩
              have hy' : y ∈ S₀.biUnion fun q ↦ dyadicBlock R q.1.val q.2.val :=
                Finset.mem_biUnion.mpr ⟨p, hp, hy⟩
              rw [← hunion, Finset.mem_range] at hy'
              omega

private def boxRange {d : ℕ} (N : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun r ↦ Finset.range (N r)

private abbrev LevelTuple {d : ℕ} (R : Fin d → ℕ) := ∀ r : Fin d, Fin (R r + 1)

private abbrev BlockTuple {d : ℕ} (R : Fin d → ℕ) (ℓ : LevelTuple R) :=
  ∀ r : Fin d, Fin (2 ^ (ℓ r).val)

private def dyadicBox {d : ℕ} (R : Fin d → ℕ) (ℓ : LevelTuple R)
    (j : BlockTuple R ℓ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun r ↦ dyadicBlock (R r) (ℓ r).val (j r).val

private lemma dyadicBox_pairwiseDisjoint {d : ℕ} (R : Fin d → ℕ) (ℓ : LevelTuple R) :
    Pairwise fun j₁ j₂ : BlockTuple R ℓ ↦ Disjoint (dyadicBox R ℓ j₁) (dyadicBox R ℓ j₂) := by
  intro j₁ j₂ hne
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [dyadicBox, Fintype.mem_piFinset] at hx₁ hx₂
  exact Finset.disjoint_left.mp
    (dyadicBlock_pairwiseDisjoint (R r) (ℓ r).val (Fin.val_ne_of_ne hr)) (hx₁ r) (hx₂ r)

private lemma biUnion_dyadicBox_eq_boxRange {d : ℕ} (R : Fin d → ℕ) (ℓ : LevelTuple R) :
    (Finset.univ : Finset (BlockTuple R ℓ)).biUnion (dyadicBox R ℓ) =
      boxRange (fun r ↦ 2 ^ R r) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, dyadicBox, boxRange,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨j, hj⟩ r
    have hr := biUnion_dyadicBlock_eq_range (R r) (ℓ r).val (Nat.lt_succ_iff.mp (ℓ r).isLt)
    rw [← hr, Finset.mem_biUnion]
    exact ⟨(j r).val, Finset.mem_range.mpr (j r).isLt, hj r⟩
  · intro hx
    have hcoord : ∀ r, ∃ j : Fin (2 ^ (ℓ r).val), x r ∈ dyadicBlock (R r) (ℓ r).val j.val := by
      intro r
      have hr := biUnion_dyadicBlock_eq_range (R r) (ℓ r).val (Nat.lt_succ_iff.mp (ℓ r).isLt)
      obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp (hr ▸ hx r)
      exact ⟨⟨j, Finset.mem_range.mp hj⟩, hmem⟩
    exact ⟨fun r ↦ Classical.choose (hcoord r), fun r ↦ Classical.choose_spec (hcoord r)⟩

private lemma norm_sum_boxRange_le_sum_levels {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (R : Fin d → ℕ) (Y : (Fin d → ℕ) → H) (K : Fin d → ℕ) (hK : ∀ r, K r ≤ 2 ^ R r) :
    ‖∑ u ∈ boxRange K, Y u‖ ≤
      ∑ ℓ : LevelTuple R,
        (Finset.univ : Finset (BlockTuple R ℓ)).sup' Finset.univ_nonempty
          fun j ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u‖ := by
  classical
  have hdecomp := fun r ↦ exists_dyadic_decomp_range (R r) (K r) (hK r)
  let S : ∀ r : Fin d, Finset (Σ l : Fin (R r + 1), Fin (2 ^ l.val)) :=
    fun r ↦ Classical.choose (hdecomp r)
  have hS_inj : ∀ r, ∀ p ∈ S r, ∀ q ∈ S r, p.1 = q.1 → p = q :=
    fun r ↦ (Classical.choose_spec (hdecomp r)).1
  have hS_disj : ∀ r, Set.Pairwise (S r : Set (Σ l : Fin (R r + 1), Fin (2 ^ l.val)))
      (fun p q ↦ Disjoint (dyadicBlock (R r) p.1.val p.2.val) (dyadicBlock (R r) q.1.val q.2.val))
        :=
    fun r ↦ (Classical.choose_spec (hdecomp r)).2.1
  have hS_union : ∀ r, Finset.range (K r) =
      (S r).biUnion fun p ↦ dyadicBlock (R r) p.1.val p.2.val :=
    fun r ↦ (Classical.choose_spec (hdecomp r)).2.2
  let T : Finset (∀ r : Fin d, Σ l : Fin (R r + 1), Fin (2 ^ l.val)) := Fintype.piFinset S
  let boxOf : (∀ r : Fin d, Σ l : Fin (R r + 1), Fin (2 ^ l.val)) → Finset (Fin d → ℕ) :=
    fun p ↦ dyadicBox R (fun r ↦ (p r).1) (fun r ↦ (p r).2)
  have hbox_union : boxRange K = T.biUnion boxOf := by
    ext u
    simp only [boxRange, boxOf, dyadicBox, T, Finset.mem_biUnion, Fintype.mem_piFinset]
    constructor
    · intro hu
      have hcoord : ∀ r, ∃ p ∈ S r, u r ∈ dyadicBlock (R r) p.1.val p.2.val := fun r ↦
        Finset.mem_biUnion.mp ((hS_union r) ▸ hu r)
      exact ⟨fun r ↦ Classical.choose (hcoord r),
        fun r ↦ (Classical.choose_spec (hcoord r)).1,
        fun r ↦ (Classical.choose_spec (hcoord r)).2⟩
    · rintro ⟨p, hpT, hpu⟩ r
      rw [hS_union r, Finset.mem_biUnion]
      exact ⟨p r, hpT r, hpu r⟩
  have hbox_disj : Set.Pairwise (T : Set (∀ r : Fin d, Σ l : Fin (R r + 1), Fin (2 ^ l.val)))
      (fun p q ↦ Disjoint (boxOf p) (boxOf q)) := by
    intro p hp q hq hpq
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hpq
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [boxOf, dyadicBox, Fintype.mem_piFinset] at hu₁ hu₂
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hp hq
    exact Finset.disjoint_left.mp (hS_disj r (hp r) (hq r) hr) (hu₁ r) (hu₂ r)
  rw [hbox_union, Finset.sum_biUnion hbox_disj]
  refine (norm_sum_le T fun p ↦ ∑ u ∈ boxOf p, Y u).trans ?_
  let fst : (∀ r : Fin d, Σ l : Fin (R r + 1), Fin (2 ^ l.val)) → LevelTuple R :=
    fun p r ↦ (p r).1
  let g : LevelTuple R → ℝ := fun ℓ ↦
    (Finset.univ : Finset (BlockTuple R ℓ)).sup' Finset.univ_nonempty
      fun j ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u‖
  have hle_g : ∀ p ∈ T, ‖∑ u ∈ boxOf p, Y u‖ ≤ g (fst p) := fun p _ ↦
    Finset.le_sup' (fun j : BlockTuple R (fst p) ↦ ‖∑ u ∈ dyadicBox R (fst p) j, Y u‖)
      (Finset.mem_univ fun r ↦ (p r).2)
  have hfst_inj : Set.InjOn fst T := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hp hq
    funext r
    exact hS_inj r (p r) (hp r) (q r) (hq r) (congrFun hpq r)
  refine (Finset.sum_le_sum hle_g).trans ?_
  rw [← Finset.sum_image hfst_inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ℓ _ _ ↦ ?_
  dsimp only [g]
  exact le_trans (norm_nonneg _) (Finset.le_sup'
    (fun j : BlockTuple R ℓ ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u‖)
    (Finset.mem_univ (fun _ ↦ ⟨0, Nat.pow_pos (by norm_num)⟩)))

private lemma three_halves_pow_succ_le (R : ℕ) (hR : 1 ≤ R) :
    (3 / 2 : ℝ) ^ (R + 1) ≤ (2 : ℝ) ^ R + 2 := by
  induction R with
  | zero => omega
  | succ R ih =>
    rcases eq_or_lt_of_le hR with h1 | hgt
    · rw [← h1]
      norm_num
    · have hnat : 2 ≤ 2 ^ R := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.lt_succ_iff.mp hgt)
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast hnat
      rw [pow_succ', pow_succ (2 : ℝ) R]
      nlinarith [ih (Nat.lt_succ_iff.mp hgt)]

private lemma nat_clog_add_one_sq_le (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ 2 ≤
      (Real.log (3 / 2)) ^ (-2 : ℝ) * Real.log (2 * (n : ℝ)) ^ 2 := by
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlin : ((Nat.clog 2 n + 1 : ℕ) : ℝ) * Real.log (3 / 2) ≤ Real.log (2 * (n : ℝ)) := by
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp only [Nat.clog_one_right, zero_add, Nat.cast_one, one_mul, mul_one]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · set R := Nat.clog 2 n
      have hR_pos : 0 < R := Nat.clog_pos (by norm_num) hn1
      have hpow_lt : 2 ^ (R - 1) < n := by
        by_contra hle
        push Not at hle
        have hclog : R ≤ R - 1 := by
          simpa [R, Nat.clog_pow 2 (R - 1) (by norm_num)] using Nat.clog_mono_right 2 hle
        omega
      have h2n : 2 ^ R + 2 ≤ 2 * n := by
        have hR_eq : R = (R - 1) + 1 := (Nat.sub_add_cancel hR_pos).symm
        rw [hR_eq, pow_succ']
        omega
      have hpow_real : (3 / 2 : ℝ) ^ (R + 1) ≤ 2 * (n : ℝ) := by
        have h2n_real : (2 : ℝ) ^ R + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast h2n
        exact (three_halves_pow_succ_le R hR_pos).trans h2n_real
      have hlog_pow := Real.log_le_log (by positivity) hpow_real
      rw [Real.log_pow] at hlog_pow
      push_cast at hlog_pow ⊢
      exact hlog_pow
  have hdiv : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) / Real.log (3 / 2) :=
    (le_div_iff₀ hlog_pos).mpr hlin
  have hsq : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ^ 2 ≤
      (Real.log (2 * (n : ℝ)) / Real.log (3 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  refine hsq.trans_eq ?_
  rw [div_pow, div_eq_inv_mul, ← Real.rpow_two (Real.log (3 / 2)), ← Real.rpow_neg hlog_pos.le 2]

end DyadicHelpers

section MaximalInequalities

private lemma aestronglyMeasurable_finset_sup' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfa : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have hft : AEStronglyMeasurable (fun ω ↦ t.sup' ht fun i ↦ f i ω) μ :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ (insert a t).sup' hs fun i ↦ f i ω) =
          fun ω ↦ f a ω ⊔ t.sup' ht fun i ↦ f i ω := by
        ext ω
        exact Finset.sup'_insert (b := a) ht (fun i ↦ f i ω)
      rw [heq]
      exact hfa.sup hft

/-- Multidimensional Rademacher–Menshov $L^2$ maximal inequality over a coordinatewise box
`boxIcc a b` for pairwise orthogonal square-integrable Hilbert-space random vectors. -/
theorem integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {a b : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) {X : (Fin d → ℕ) → Ω → H}
    (hX : ∀ i ∈ boxIcc a b, MemLp (X i) 2 μ)
    (horth : Set.Pairwise (boxIcc a b : Set (Fin d → ℕ))
      fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0) :
    Integrable (fun ω ↦
        ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
          fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2) μ ∧
      ∫ ω, ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
          fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 ∂μ ≤
        rademacherMenshovConst d *
          (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) *
          ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  classical
  let n : Fin d → ℕ := fun r ↦ b r - a r + 1
  let R : Fin d → ℕ := fun r ↦ Nat.clog 2 (n r)
  have hn_pos : ∀ r, 1 ≤ n r := fun r ↦ Nat.succ_pos _
  have hn_le_pow : ∀ r, n r ≤ 2 ^ R r := fun r ↦ Nat.le_pow_clog (by norm_num) (n r)
  let shift : (Fin d → ℕ) → (Fin d → ℕ) := fun u r ↦ a r + u r
  have hshift_inj : Function.Injective shift := by
    intro u v huv
    funext r
    exact add_left_cancel (congrFun huv r)
  have hshift_bij : ∀ k : Fin d → ℕ, (∀ r, a r ≤ k r) →
      boxIcc a k = (boxRange (fun r ↦ k r - a r + 1)).image shift := by
    intro k hk
    ext i
    simp only [mem_boxIcc, Finset.mem_image, boxRange, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · intro hi
      refine ⟨fun r ↦ i r - a r, fun r ↦ ?_, ?_⟩
      · have h1 := (hi r).1
        have h2 := (hi r).2
        dsimp only
        omega
      · funext r
        have h1 := (hi r).1
        dsimp only [shift]
        omega
    · rintro ⟨u, hu, rfl⟩ r
      have hur := hu r
      have hkr := hk r
      dsimp only [shift]
      omega
  let Y : (Fin d → ℕ) → Ω → H := fun u ω ↦
    if h : ∀ r, u r < n r then X (shift u) ω else 0
  have hY_mem : ∀ u, MemLp (Y u) 2 μ := by
    intro u
    by_cases hu : ∀ r, u r < n r
    · simp only [Y, dite_eq_left hu]
      refine hX (shift u) (mem_boxIcc.mpr fun r ↦ ?_)
      have hur := hu r
      have har := hab r
      dsimp only [n, shift] at hur ⊢
      omega
    · simp only [Y, dite_eq_right hu]
      exact MemLp.zero
  have hY_orth : Pairwise fun u v ↦ ∫ ω, ⟪Y u ω, Y v ω⟫ ∂μ = 0 := by
    intro u v huv
    by_cases hu : ∀ r, u r < n r <;> by_cases hv : ∀ r, v r < n r
    · simp only [Y, dite_eq_left hu, dite_eq_left hv]
      have hu_mem : shift u ∈ boxIcc a b := mem_boxIcc.mpr fun r ↦ by
        have hur := hu r; have har := hab r; dsimp only [n, shift] at hur ⊢; omega
      have hv_mem : shift v ∈ boxIcc a b := mem_boxIcc.mpr fun r ↦ by
        have hvr := hv r; have har := hab r; dsimp only [n, shift] at hvr ⊢; omega
      exact horth hu_mem hv_mem (fun h ↦ huv (hshift_inj h))
    · simp only [Y, dite_eq_left hu, dite_eq_right hv, inner_zero_right, integral_zero]
    · simp only [Y, dite_eq_right hu, dite_eq_left hv, inner_zero_left, integral_zero]
    · simp only [Y, dite_eq_right hu, dite_eq_right hv, inner_zero_right, integral_zero]
  have hsum_eq : ∀ k ∈ boxIcc a b, ∀ ω,
      ∑ i ∈ boxIcc a k, X i ω = ∑ u ∈ boxRange (fun r ↦ k r - a r + 1), Y u ω := by
    intro k hk ω
    rw [mem_boxIcc] at hk
    rw [hshift_bij k (fun r ↦ (hk r).1), Finset.sum_image (fun u _ v _ h ↦ hshift_inj h)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [boxRange, Fintype.mem_piFinset, Finset.mem_range] at hu
    have hu_lt : ∀ r, u r < n r := fun r ↦
      lt_of_lt_of_le (hu r) (by have := (hk r).2; dsimp only [n]; omega)
    simp only [Y, dite_eq_left hu_lt]
  let G : LevelTuple R → Ω → ℝ := fun ℓ ω ↦
    (Finset.univ : Finset (BlockTuple R ℓ)).sup' Finset.univ_nonempty
      fun j ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖
  let M : Ω → ℝ := fun ω ↦
    (boxIcc a b).sup' (boxIcc_nonempty.mpr hab) fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖
  have hM_nonneg : ∀ ω, 0 ≤ M ω := fun ω ↦
    le_trans (norm_nonneg _) (Finset.le_sup' (fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖)
      (mem_boxIcc.mpr fun r ↦ ⟨le_rfl, hab r⟩))
  have hM_le_G : ∀ ω, M ω ≤ ∑ ℓ : LevelTuple R, G ℓ ω := by
    intro ω
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [hsum_eq k hk ω]
    refine norm_sum_boxRange_le_sum_levels R (fun u ↦ Y u ω) (fun r ↦ k r - a r + 1) fun r ↦ ?_
    have hk' := mem_boxIcc.mp hk r
    have hle_n : k r - a r + 1 ≤ n r := by dsimp only [n]; omega
    exact le_trans hle_n (hn_le_pow r)
  have hM_sq_le : ∀ ω, M ω ^ 2 ≤
      (Fintype.card (LevelTuple R) : ℝ) *
        ∑ ℓ : LevelTuple R, ∑ j : BlockTuple R ℓ, ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2 := by
    intro ω
    have h1 : M ω ^ 2 ≤ (∑ ℓ : LevelTuple R, G ℓ ω) ^ 2 :=
      pow_le_pow_left₀ (hM_nonneg ω) (hM_le_G ω) 2
    have h2 : (∑ ℓ : LevelTuple R, G ℓ ω) ^ 2 ≤
        ((Finset.univ : Finset (LevelTuple R)).card : ℝ) *
          ∑ ℓ : LevelTuple R, G ℓ ω ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ] at h2
    have h3 : ∑ ℓ : LevelTuple R, G ℓ ω ^ 2 ≤
        ∑ ℓ : LevelTuple R, ∑ j : BlockTuple R ℓ, ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2 := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : BlockTuple R ℓ ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖)
      dsimp only [G]
      rw [hj₀]
      exact Finset.single_le_sum
        (f := fun j : BlockTuple R ℓ ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  have hblock_int : ∀ (ℓ : LevelTuple R) (j : BlockTuple R ℓ),
      Integrable (fun ω ↦ ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2) μ := fun ℓ j ↦
    integrable_norm_sq_of_memLp (memLp_finsetSum (dyadicBox R ℓ j) fun u _ ↦ hY_mem u)
  have hrhs_int : Integrable (fun ω ↦ (Fintype.card (LevelTuple R) : ℝ) *
      ∑ ℓ : LevelTuple R, ∑ j : BlockTuple R ℓ, ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2) μ :=
    (integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun j _ ↦ hblock_int ℓ j).const_mul _
  have hM_meas : AEStronglyMeasurable M μ := by
    refine aestronglyMeasurable_finset_sup' (boxIcc a b) (boxIcc_nonempty.mpr hab)
      (fun k ω ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) fun k hk ↦ ?_
    exact continuous_norm.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum (boxIcc a k) fun i hi ↦
        (hX i (boxIcc_mono (fun _ ↦ le_rfl)
          (fun r ↦ (mem_boxIcc.mp hk r).2) hi)).aestronglyMeasurable)
  have hM_sq_int : Integrable (fun ω ↦ M ω ^ 2) μ := by
    refine hrhs_int.mono' ((continuous_pow 2).comp_aestronglyMeasurable hM_meas)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hM_sq_le ω
  refine ⟨hM_sq_int, ?_⟩
  have hint_le := integral_mono hM_sq_int hrhs_int hM_sq_le
  rw [integral_const_mul] at hint_le
  have hlevel_eq : ∀ ℓ : LevelTuple R,
      ∫ ω, ∑ j : BlockTuple R ℓ, ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2 ∂μ =
        ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
    intro ℓ
    rw [integral_finsetSum _ fun j _ ↦ hblock_int ℓ j]
    have hpyth : ∀ j : BlockTuple R ℓ,
        ∫ ω, ‖∑ u ∈ dyadicBox R ℓ j, Y u ω‖ ^ 2 ∂μ =
          ∑ u ∈ dyadicBox R ℓ j, ∫ ω, ‖Y u ω‖ ^ 2 ∂μ := fun j ↦
      (integral_norm_sum_sq_eq_of_orthogonal (fun u _ ↦ hY_mem u)
        (fun u _ v _ huv ↦ hY_orth huv)).2
    simp_rw [hpyth]
    have hdisj_set : Set.Pairwise ((Finset.univ : Finset (BlockTuple R ℓ)) : Set (BlockTuple R ℓ))
        (fun j₁ j₂ ↦ Disjoint (dyadicBox R ℓ j₁) (dyadicBox R ℓ j₂)) :=
      fun j₁ _ j₂ _ h ↦ dyadicBox_pairwiseDisjoint R ℓ h
    rw [← Finset.sum_biUnion hdisj_set, biUnion_dyadicBox_eq_boxRange]
    have hsub : boxRange n ⊆ boxRange (fun r ↦ 2 ^ R r) := by
      intro u hu
      simp only [boxRange, Fintype.mem_piFinset, Finset.mem_range] at hu ⊢
      exact fun r ↦ lt_of_lt_of_le (hu r) (hn_le_pow r)
    rw [← Finset.sum_subset hsub]
    · rw [hshift_bij b hab, Finset.sum_image (fun u _ v _ h ↦ hshift_inj h)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [boxRange, Fintype.mem_piFinset, Finset.mem_range] at hu
      have hu' : ∀ r, u r < n r := hu
      simp only [Y, dite_eq_left hu']
    · intro u _ hu_nmem
      have hnot : ¬ ∀ r, u r < n r := by
        simpa [boxRange, Fintype.mem_piFinset, Finset.mem_range] using hu_nmem
      simp only [Y, dite_eq_right hnot, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
  rw [integral_finsetSum _ fun ℓ _ ↦
    integrable_finsetSum _ fun j _ ↦ hblock_int ℓ j] at hint_le
  simp_rw [hlevel_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hint_le
  refine hint_le.trans ?_
  have hsum_nn : 0 ≤ ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hsum_nn
  have hcard_eq : (Fintype.card (LevelTuple R) : ℝ) * (Fintype.card (LevelTuple R) : ℝ) =
      ∏ r : Fin d, ((R r + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    ring
  rw [hcard_eq]
  have hconst_prod : rademacherMenshovConst d = ∏ _r : Fin d, (Real.log (3 / 2)) ^ (-2 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (3 / 2) := (Real.log_pos (by norm_num)).le
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hlog_nn, rademacherMenshovConst]
    congr 1
    ring
  rw [hconst_prod, ← Finset.prod_mul_distrib]
  gcongr with r
  exact nat_clog_add_one_sq_le (n r) (hn_pos r)

/-- One-dimensional Rademacher–Menshov $L^2$ maximal inequality for pairwise orthogonal
square-integrable Hilbert-space random vectors over `Finset.Icc a b`. -/
theorem integral_sup_norm_sum_Icc_sq_le_rademacherMenshov {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℕ} (hab : a ≤ b)
    {X : ℕ → Ω → H} (hX : ∀ i ∈ Finset.Icc a b, MemLp (X i) 2 μ)
    (horth : Set.Pairwise (Finset.Icc a b : Set ℕ) fun i j ↦ ∫ ω, ⟪X i ω, X j ω⟫ ∂μ = 0) :
    Integrable (fun ω ↦
        ((Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
          fun k ↦ ‖∑ i ∈ Finset.Icc a k, X i ω‖) ^ 2) μ ∧
      ∫ ω, ((Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
          fun k ↦ ‖∑ i ∈ Finset.Icc a k, X i ω‖) ^ 2 ∂μ ≤
        rademacherMenshovConst 1 * Real.log (2 * ((b - a + 1 : ℕ) : ℝ)) ^ 2 *
          ∑ i ∈ Finset.Icc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  let a₁ : Fin 1 → ℕ := fun _ ↦ a
  let b₁ : Fin 1 → ℕ := fun _ ↦ b
  have hab₁ : ∀ r : Fin 1, a₁ r ≤ b₁ r := fun _ ↦ hab
  let X₁ : (Fin 1 → ℕ) → Ω → H := fun v ω ↦ X (v 0) ω
  let e : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  have he_box : ∀ m n : ℕ, boxIcc (fun _ : Fin 1 ↦ m) (fun _ : Fin 1 ↦ n) =
      (Finset.Icc m n).image e := by
    intro m n
    ext v
    simp only [mem_boxIcc, Fin.forall_fin_one, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hv
      refine ⟨v 0, hv, ?_⟩
      ext r
      fin_cases r
      rfl
    · rintro ⟨k, hk, rfl⟩
      exact hk
  have hX₁ : ∀ v ∈ boxIcc a₁ b₁, MemLp (X₁ v) 2 μ := by
    intro v hv
    rw [he_box a b, Finset.mem_image] at hv
    rcases hv with ⟨i, hi, rfl⟩
    exact hX i hi
  have horth₁ : Set.Pairwise (boxIcc a₁ b₁ : Set (Fin 1 → ℕ))
      fun u v ↦ ∫ ω, ⟪X₁ u ω, X₁ v ω⟫ ∂μ = 0 := by
    intro u hu v hv huv
    rw [Finset.mem_coe, he_box a b, Finset.mem_image] at hu hv
    rcases hu with ⟨i, hi, rfl⟩
    rcases hv with ⟨j, hj, rfl⟩
    exact horth hi hj (fun h ↦ huv (congrArg e h))
  have hrm := integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal hab₁ hX₁ horth₁
  have hsup_eq : ∀ ω,
      ((boxIcc a₁ b₁).sup' (boxIcc_nonempty.mpr hab₁) fun k ↦ ‖∑ i ∈ boxIcc a₁ k, X₁ i ω‖) =
      ((Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab)
        fun k ↦ ‖∑ i ∈ Finset.Icc a k, X i ω‖) := by
    intro ω
    have hsum_k : ∀ k : ℕ, ∑ i ∈ boxIcc a₁ (e k), X₁ i ω = ∑ i ∈ Finset.Icc a k, X i ω := by
      intro k
      have hk_eq : e k = (fun _ : Fin 1 ↦ k) := rfl
      rw [hk_eq, he_box a k, Finset.sum_image (fun x _ y _ h ↦ e.injective h)]
      rfl
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun v hv ↦ ?_
      rw [he_box a b, Finset.mem_image] at hv
      rcases hv with ⟨k, hk, rfl⟩
      rw [hsum_k k]
      exact Finset.le_sup' (fun k ↦ ‖∑ i ∈ Finset.Icc a k, X i ω‖) hk
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [← hsum_k k]
      exact Finset.le_sup' (fun v ↦ ‖∑ i ∈ boxIcc a₁ v, X₁ i ω‖)
        (by rw [he_box a b]; exact Finset.mem_image_of_mem e hk)
  have hprod_eq : (∏ r : Fin 1, Real.log (2 * ((b₁ r - a₁ r + 1 : ℕ) : ℝ)) ^ 2) =
      Real.log (2 * ((b - a + 1 : ℕ) : ℝ)) ^ 2 := by
    simp [a₁, b₁]
  have hrhs_sum : (∑ i ∈ boxIcc a₁ b₁, ∫ ω, ‖X₁ i ω‖ ^ 2 ∂μ) =
      ∑ i ∈ Finset.Icc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
    rw [he_box a b, Finset.sum_image (fun x _ y _ h ↦ e.injective h)]
    rfl
  simpa only [hsup_eq, hprod_eq, hrhs_sum] using hrm

/-- Multidimensional Rademacher–Menshov $L^2$ maximal inequality over a coordinatewise box
`boxIcc a b` for pairwise independent mean-zero square-integrable Hilbert-space random vectors. -/
theorem integral_sup_norm_boxIcc_sq_le_rademacherMenshov {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} {a b : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) {X : (Fin d → ℕ) → Ω → H}
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i ∈ boxIcc a b, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ boxIcc a b, ∫ ω, X i ω ∂μ = 0) :
    Integrable (fun ω ↦
        ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
          fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2) μ ∧
      ∫ ω, ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
          fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 ∂μ ≤
        rademacherMenshovConst d *
          (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) *
          ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
  integral_sup_norm_boxIcc_sq_le_rademacherMenshov_of_orthogonal hab hX fun _ hi _ hj hij ↦
    ((hindep hij).integral_inner_eq_zero (hX _ hi) (hX _ hj) (hmean _ hi)).2

/-- Extended-nonnegative (`ENNReal`) multidimensional Rademacher–Menshov $L^2$ maximal inequality
for pairwise independent mean-zero integrable Hilbert-space random vectors without a priori $L^2$
integrability hypotheses. -/
theorem lintegral_sup_norm_boxIcc_sq_le_rademacherMenshov {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} {a b : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) {X : (Fin d → ℕ) → Ω → H}
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i ∈ boxIcc a b, Integrable (X i) μ)
    (hmean : ∀ i ∈ boxIcc a b, ∫ ω, X i ω ∂μ = 0) :
    ∫⁻ ω, ENNReal.ofReal
        (((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
          fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2) ∂μ ≤
      ENNReal.ofReal
        (rademacherMenshovConst d *
          (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2)) *
        ∑ i ∈ boxIcc a b, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ := by
  by_cases hL2 : ∀ i ∈ boxIcc a b, MemLp (X i) 2 μ
  · have hrm := integral_sup_norm_boxIcc_sq_le_rademacherMenshov hab hindep hL2 hmean
    rw [← ofReal_integral_eq_lintegral_ofReal hrm.1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hrhs_eq : (∑ i ∈ boxIcc a b, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ) =
        ENNReal.ofReal (∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_of_memLp (hL2 i hi))
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hconst_nn : 0 ≤ rademacherMenshovConst d *
        ∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2 :=
      mul_nonneg (rademacherMenshovConst_pos d).le
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hrhs_eq, ← ENNReal.ofReal_mul hconst_nn]
    exact ENNReal.ofReal_le_ofReal hrm.2
  · push Not at hL2
    obtain ⟨i₀, hi₀, hi₀_not_L2⟩ := hL2
    have hi₀_top : ∫⁻ ω, ENNReal.ofReal (‖X i₀ ω‖ ^ 2) ∂μ = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ ω, ENNReal.ofReal (‖X i₀ ω‖ ^ 2) ∂μ < ⊤ := lt_top_iff_ne_top.mpr hne
      have heq : (fun ω ↦ ‖X i₀ ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (‖X i₀ ω‖ ^ 2) := by
        ext ω
        rw [← ofReal_norm (X i₀ ω), ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      have hmem : MemLp (X i₀) 2 μ := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
          ENNReal.ofNat_ne_top (hX i₀ hi₀).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, heq]
        exact hlt
      exact hi₀_not_L2 hmem
    have hsum_top : ∑ i ∈ boxIcc a b, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ = ⊤ :=
      top_unique (hi₀_top ▸ Finset.single_le_sum
        (f := fun i ↦ ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ) (fun _ _ ↦ by simp) hi₀)
    have hconst_pos : 0 < rademacherMenshovConst d *
        ∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2 := by
      refine mul_pos (rademacherMenshovConst_pos d) (Finset.prod_pos fun r _ ↦ ?_)
      have hgt1 : (1 : ℝ) < 2 * ((b r - a r + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((b r - a r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        linarith
      exact sq_pos_of_pos (Real.log_pos hgt1)
    have hconst_ne : ENNReal.ofReal (rademacherMenshovConst d *
        ∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hconst_pos
    rw [hsum_top, ENNReal.mul_top hconst_ne]
    exact le_top

/-- Extended-nonnegative (`ENNReal`) multidimensional Rademacher–Menshov $L^2$ maximal inequality
expressed via `‖·‖ₑ ^ 2` for pairwise independent mean-zero integrable Hilbert-space random
vectors without a priori $L^2$ integrability hypotheses. -/
theorem lintegral_enorm_sup_norm_boxIcc_sq_le_rademacherMenshov {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {d : ℕ} {a b : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) {X : (Fin d → ℕ) → Ω → H}
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i ∈ boxIcc a b, Integrable (X i) μ)
    (hmean : ∀ i ∈ boxIcc a b, ∫ ω, X i ω ∂μ = 0) :
    ∫⁻ ω, ‖(boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
        fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal
        (rademacherMenshovConst d *
          (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2)) *
        ∑ i ∈ boxIcc a b, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂μ := by
  have h := lintegral_sup_norm_boxIcc_sq_le_rademacherMenshov hab hindep hX hmean
  have hlhs : (fun ω ↦ ‖(boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
      fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖‖ₑ ^ 2) =
      fun ω ↦ ENNReal.ofReal (((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
        fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2) := by
    ext ω
    have hnn : 0 ≤ (boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
        fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖ :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖)
        (mem_boxIcc.mpr fun r ↦ ⟨le_rfl, hab r⟩))
    rw [← ofReal_norm _, Real.norm_of_nonneg hnn, ENNReal.ofReal_pow hnn 2]
  have hrhs : ∀ i, (fun ω ↦ ‖X i ω‖ₑ ^ 2) = fun ω ↦ ENNReal.ofReal (‖X i ω‖ ^ 2) := by
    intro i
    ext ω
    rw [← ofReal_norm (X i ω), ENNReal.ofReal_pow (norm_nonneg _) 2]
  simpa only [hlhs, hrhs] using h

end MaximalInequalities

section Witness

/-- Concrete non-vacuity witness on an infinite product probability space of `Bool`-valued
Rademacher variables verifying $C_{\mathrm{RM}}(d) > 0$ and strict positivity of both sides of
the multidimensional Rademacher–Menshov $L^2$ maximal inequality in every dimension `d`. -/
theorem exists_rademacherMenshov_witness (d : ℕ) :
    0 < rademacherMenshovConst d ∧
      ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : (Fin d → ℕ) → Ω → ℝ),
        let a : Fin d → ℕ := fun _ ↦ 0
        let b : Fin d → ℕ := fun _ ↦ 1
        let hab : ∀ r, a r ≤ b r := fun _ ↦ zero_le_one
        (Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) ∧
        (∀ i, MemLp (X i) 2 μ) ∧
        (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
        (0 < ∫ ω, ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
            fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 ∂μ) ∧
        (0 < rademacherMenshovConst d *
            (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) *
            ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ∧
        (∫ ω, ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
            fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 ∂μ ≤
          rademacherMenshovConst d *
            (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) *
            ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) := by
  refine ⟨rademacherMenshovConst_pos d, ?_⟩
  let ρ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hρ_prob : IsProbabilityMeasure ρ := by
    constructor
    simp [ρ, ENNReal.inv_two_add_inv_two]
  let Ω := (Fin d → ℕ) → Bool
  let μ : Measure Ω := Measure.infinitePi fun _ ↦ ρ
  let sign : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin d → ℕ) → Ω → ℝ := fun i ω ↦ sign (ω i)
  refine ⟨Ω, inferInstance, μ, inferInstance, X, ?_⟩
  dsimp only
  have hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j := fun i j hij ↦
    (iIndepFun_infinitePi (P := fun _ ↦ ρ) (X := fun _ b ↦ sign b)
      (fun _ ↦ Measurable.of_discrete)).indepFun hij
  have hnorm_one : ∀ i ω, ‖X i ω‖ = 1 := by
    intro i ω
    cases h : ω i <;> simp [X, sign, h]
  have hmeas : ∀ i, Measurable (X i) := fun i ↦
    (Measurable.of_discrete : Measurable sign).comp (measurable_pi_apply i)
  have hL2 : ∀ i, MemLp (X i) 2 μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [hnorm_one i ω])
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := by
    intro i
    change ∫ ω, sign (Function.eval i ω) ∂μ = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, Measure.infinitePi_map_eval,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [ρ, sign, measureReal_def]
  let a : Fin d → ℕ := fun _ ↦ 0
  let b : Fin d → ℕ := fun _ ↦ 1
  have hab : ∀ r, a r ≤ b r := fun _ ↦ zero_le_one
  have ha_mem : a ∈ boxIcc a b := mem_boxIcc.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hbox_aa : boxIcc a a = {a} := by
    ext i
    simp only [mem_boxIcc, Finset.mem_singleton]
    constructor
    · intro hi
      funext r
      have hir := hi r
      omega
    · rintro rfl r
      exact ⟨le_rfl, le_rfl⟩
  have hM_ge_one : ∀ ω, (1 : ℝ) ≤ ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
      fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 := by
    intro ω
    have h1 : (1 : ℝ) ≤ (boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
        fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖ := by
      have hle := Finset.le_sup' (fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ha_mem
      rw [hbox_aa, Finset.sum_singleton, hnorm_one a ω] at hle
      exact hle
    nlinarith
  have hrm := integral_sup_norm_boxIcc_sq_le_rademacherMenshov hab hindep
    (fun i _ ↦ hL2 i) (fun i _ ↦ hmean i)
  have hlhs_pos : 0 < ∫ ω, ((boxIcc a b).sup' (boxIcc_nonempty.mpr hab)
      fun k ↦ ‖∑ i ∈ boxIcc a k, X i ω‖) ^ 2 ∂μ := by
    have hle := integral_mono (integrable_const (1 : ℝ)) hrm.1 hM_ge_one
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
    linarith
  have hrhs_pos : 0 < rademacherMenshovConst d *
      (∏ r : Fin d, Real.log (2 * ((b r - a r + 1 : ℕ) : ℝ)) ^ 2) *
      ∑ i ∈ boxIcc a b, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    lt_of_lt_of_le hlhs_pos hrm.2
  exact ⟨hindep, hL2, hmean, hlhs_pos, hrhs_pos, hrm.2⟩

end Witness

end ProbabilityTheory
