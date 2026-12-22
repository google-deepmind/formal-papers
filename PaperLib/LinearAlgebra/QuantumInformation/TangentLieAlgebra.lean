module

public import PaperLib.LinearAlgebra.QuantumInformation.UnitaryEvolution
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Skew-Hermitian Lie Algebra, Lie–Trotter Formulas, and Tangent Lie Subalgebras

This module develops the Lie-algebraic and Banach-algebra exponential foundations for unitary
quantum control under standard Lean axioms:
1. The real Lie subalgebra $\mathfrak{u}(d)$ (`skewHermitianLieSubalgebra d`) of skew-Hermitian
   $d \times d$ complex matrices under the commutator Lie bracket $[X, Y] = XY - YX$, together
   with the embedding $A \mapsto -i A$ from Hermitian Hamiltonians into $\mathfrak{u}(d)$ and
   the exponential map $\exp : \mathfrak{u}(d) \to U(d)$.
2. Compatibility of `Matrix.toEuclideanCLM` with the matrix exponential (`toEuclideanCLM_exp`).
3. The Lie–Trotter product formula
   $\lim_{k \to \infty} (\exp(\frac{t}{k} X) \exp(\frac{t}{k} Y))^k = \exp(t(X + Y))$ and the
   commutator product formula
   $\lim_{k \to \infty} (\exp(\sqrt{t/k}\,X)\exp(\sqrt{t/k}\,Y)\exp(-\sqrt{t/k}\,X)
   \exp(-\sqrt{t/k}\,Y))^k = \exp(t[X, Y])$ on $\mathrm{Mat}_{d \times d}(\mathbb{C})$.
4. The tangent Lie set `tangentLieSet H` of a subset
   $H \subseteq \mathrm{Mat}_{d \times d}(\mathbb{C})$ and the real Lie subalgebra structure
   `tangentLieSubalgebra G` on the tangent set of $\overline{G}$ for any submonoid $G$.

## Main declarations

- `QuantumInformation.skewHermitianLieSubalgebra`,
  `QuantumInformation.mem_skewHermitianLieSubalgebra_iff`,
  `QuantumInformation.neg_I_smul_mem_skewHermitianLieSubalgebra`,
  `QuantumInformation.isHermitian_I_smul_of_mem_skewHermitian`,
  `QuantumInformation.exp_mem_unitaryGroup_of_mem_skewHermitian`,
  `QuantumInformation.unitaryEvolution_eq_exp_smul_neg_I`:
  real Lie subalgebra $\mathfrak{u}(d)$ of skew-Hermitian matrices and its connection to
  `unitaryEvolution`.
- `QuantumInformation.toEuclideanCLM_exp`:
  commutation of `Matrix.toEuclideanCLM` with `NormedSpace.exp`.
- `QuantumInformation.tangentLieSet`, `QuantumInformation.mem_tangentLieSet_iff`,
  `QuantumInformation.tendsto_trotter_exp`, `QuantumInformation.tendsto_commutator_exp`,
  `QuantumInformation.tangentLieSubalgebra`, `QuantumInformation.mem_tangentLieSubalgebra_iff`,
  `QuantumInformation.exp_mem_closure_of_mem_tangentLieSubalgebra`,
  `QuantumInformation.neg_I_smul_mem_tangentLieSubalgebra`:
  tangent Lie subalgebra of a closed submonoid via Lie–Trotter and commutator product formulas.

## References

* Chinonso Onah, Kristel Michielsen, *Exposing Finite-Depth, Finite-Shot Guarantees for
  Constrained Quantum Optimization via Fejér Filtering*, arXiv:2603.01809 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace QuantumInformation

section BanachAlgebraExp

private lemma factorial_ge_two_pow_of_ge_two {N m : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) ^ (m + 1) ≤ ((m + N).factorial : ℝ) := by
  exact_mod_cast (by
    have h2 : 2 ^ (m + 1) ≤ (m + 2).factorial := by
      induction m with
      | zero => decide
      | succ m ih =>
          rw [pow_succ', Nat.factorial_succ]
          exact Nat.mul_le_mul (by omega) ih
    exact h2.trans (Nat.factorial_le (by omega)) : 2 ^ (m + 1) ≤ (m + N).factorial)

private lemma exp_nsmul_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (k : ℕ) (x : A) : NormedSpace.exp ((k : ℝ) • x) = NormedSpace.exp x ^ k := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← ih]
      exact NormedSpace.exp_add_of_commute (Commute.refl x |>.smul_left (k : ℝ))

private lemma norm_exp_le_exp_norm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hle : ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • x ^ n‖ ≤ ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using h1
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.pos_of_ne_zero hn0))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsum1 : Summable (fun n : ℕ ↦ ‖((n.factorial : ℝ)⁻¹) • x ^ n‖) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.norm_expSeries_summable (𝕂 := ℝ) x
  have hsum2 : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) ‖x‖
  exact (norm_tsum_le_tsum_norm hsum1).trans (hsum1.tsum_le_tsum hle hsum2)

private lemma norm_exp_sub_tail_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {N : ℕ} (hN : 2 ≤ N) {x : A} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) • x ^ n‖ ≤ ‖x‖ ^ N := by
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • x ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) x
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖(((m + N).factorial : ℝ)⁻¹) • x ^ (m + N)‖) := by
    have hs : Summable (fun n : ℕ ↦ ‖((n.factorial : ℝ)⁻¹) • x ^ n‖) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.norm_expSeries_summable (𝕂 := ℝ) x
    exact hs.comp_injective (add_left_injective N)
  have hgeom : Summable (fun m : ℕ ↦ ‖x‖ ^ N * (1 / 2 : ℝ) ^ (m + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left _
  have hle : ∀ m : ℕ, ‖(((m + N).factorial : ℝ)⁻¹) • x ^ (m + N)‖ ≤
      ‖x‖ ^ N * (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow : ‖x ^ (m + N)‖ ≤ ‖x‖ ^ N * 1 ^ m := by
      calc ‖x ^ (m + N)‖ ≤ ‖x‖ ^ (m + N) := norm_pow_le' x (by omega)
        _ = ‖x‖ ^ N * ‖x‖ ^ m := by rw [add_comm, pow_add]
        _ ≤ ‖x‖ ^ N * 1 ^ m := mul_le_mul_of_nonneg_left
            ((pow_le_one₀ (norm_nonneg _) hx).trans_eq (one_pow m).symm) (by positivity)
    have hfac : (((m + N).factorial : ℝ)⁻¹) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (factorial_ge_two_pow_of_ge_two hN)
    exact (mul_le_mul hfac hpow (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have htsum_geom : (∑' m : ℕ, ‖x‖ ^ N * (1 / 2 : ℝ) ^ (m + 1)) = ‖x‖ ^ N := by
    rw [tsum_mul_left]
    have hhalf : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
      simp_rw [pow_succ', one_div, tsum_mul_left, tsum_geometric_inv_two]; norm_num
    rw [hhalf, mul_one]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hle hgeom).trans_eq htsum_geom)

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (a b : A) {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * M ^ k * ‖a - b‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k by
        rw [pow_succ' a k, pow_succ' b k]; noncomm_ring]
      have h1_mul : ‖a * (a ^ k - b ^ k)‖ ≤ M * ((k : ℝ) * M ^ k * ‖a - b‖) :=
        (norm_mul_le _ _).trans (mul_le_mul ha ih (norm_nonneg _) hM0)
      have hbk : ‖b ^ k‖ ≤ M ^ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using h1
        · exact (norm_pow_le' b (Nat.pos_of_ne_zero hk0)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hb k)
      have h2_mul : ‖(a - b) * b ^ k‖ ≤ M * M ^ k * ‖a - b‖ := by
        calc ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * ‖b ^ k‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ * M ^ k := mul_le_mul_of_nonneg_left hbk (norm_nonneg _)
          _ ≤ ‖a - b‖ * (M * M ^ k) := mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (pow_nonneg hM0 k) hM) (norm_nonneg _)
          _ = M * M ^ k * ‖a - b‖ := by ring
      exact (norm_add_le _ _).trans ((add_le_add h1_mul h2_mul).trans_eq (by
        push_cast; rw [pow_succ]; ring))

private lemma tendsto_pow_exp_of_norm_sub {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (Z : A) (t C : ℝ) (hCZ : |t| * ‖Z‖ ≤ C)
    (a : ℕ → A) (f : ℕ → ℝ)
    (ha_norm : ∀ᶠ k : ℕ in Filter.atTop, ‖a k‖ ≤ Real.exp (C / (k : ℝ)))
    (ha_diff : ∀ᶠ k : ℕ in Filter.atTop, ‖a k - (1 + (t / (k : ℝ)) • Z)‖ ≤ f k)
    (hf_lim : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.exp C * f k)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ a k ^ k) Filter.atTop (nhds (NormedSpace.exp (t • Z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg t) (norm_nonneg Z)).trans hCZ
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have hbound : ∀ᶠ k : ℕ in Filter.atTop,
      ‖a k ^ k - NormedSpace.exp (t • Z)‖ ≤
        (k : ℝ) * Real.exp C * f k + (Real.exp C * t ^ 2 * ‖Z‖ ^ 2) / (k : ℝ) := by
    filter_upwards [ha_norm, ha_diff, Filter.eventually_ge_atTop (max N 1)] with k hak hdiff hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hCk : C ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr (le_trans (le_max_left N 1) hk))
    let h : ℝ := t / (k : ℝ)
    let b : A := NormedSpace.exp (h • Z)
    have hhZ_le : ‖h • Z‖ ≤ C / (k : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hCZ hk_pos.le
    have hhZ : ‖h • Z‖ ≤ 1 := hhZ_le.trans ((div_le_one hk_pos).mpr hCk)
    have hbk : b ^ k = NormedSpace.exp (t • Z) := by
      rw [← exp_nsmul_real, smul_smul, mul_div_cancel₀ t hk_ne]
    have hb_norm : ‖b‖ ≤ Real.exp (C / (k : ℝ)) :=
      (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hhZ_le)
    have hb_diff : ‖b - (1 + h • Z)‖ ≤ (t ^ 2 * ‖Z‖ ^ 2) / (k : ℝ) ^ 2 := by
      have ht2 := norm_exp_sub_tail_le (le_refl 2) hhZ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
        pow_one] at ht2
      refine ht2.trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]; ring
    have hab_diff : ‖a k - b‖ ≤ f k + (t ^ 2 * ‖Z‖ ^ 2) / (k : ℝ) ^ 2 := by
      rw [show a k - b = (a k - (1 + h • Z)) - (b - (1 + h • Z)) by abel]
      exact (norm_sub_le _ _).trans (add_le_add hdiff hb_diff)
    have hpow := norm_pow_sub_pow_le h1 (a k) b
      (Real.one_le_exp (div_nonneg hC0 hk_pos.le)) hak hb_norm k
    have hexp_pow : (Real.exp (C / (k : ℝ))) ^ k = Real.exp C := by
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ C hk_ne]
    rw [← hbk]
    calc ‖a k ^ k - b ^ k‖ ≤ (k : ℝ) * (Real.exp (C / (k : ℝ))) ^ k * ‖a k - b‖ := hpow
      _ = (k : ℝ) * Real.exp C * ‖a k - b‖ := by rw [hexp_pow]
      _ ≤ (k : ℝ) * Real.exp C * (f k + (t ^ 2 * ‖Z‖ ^ 2) / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hab_diff (mul_nonneg hk_pos.le (Real.exp_pos C).le)
      _ = (k : ℝ) * Real.exp C * f k + (Real.exp C * t ^ 2 * ‖Z‖ ^ 2) / (k : ℝ) := by
          field_simp
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  simpa using hf_lim.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_trotter_exp_algebra {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (X Y : A) (t : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (NormedSpace.exp ((t / (k : ℝ)) • X) *
        NormedSpace.exp ((t / (k : ℝ)) • Y)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (t • (X + Y)))) := by
  let C : ℝ := |t| * (‖X‖ + ‖Y‖)
  let K : ℝ := t ^ 2 * (‖X‖ * ‖Y‖ + 2 * ‖Y‖ ^ 2 + ‖X‖ ^ 2 * Real.exp 1)
  have hCZ : |t| * ‖X + Y‖ ≤ C := mul_le_mul_of_nonneg_left (norm_add_le X Y) (abs_nonneg t)
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine tendsto_pow_exp_of_norm_sub h1 (X + Y) t C hCZ
    (fun k ↦ NormedSpace.exp ((t / (k : ℝ)) • X) * NormedSpace.exp ((t / (k : ℝ)) • Y))
    (fun k ↦ K / (k : ℝ) ^ 2) ?_ ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩
    calc ‖NormedSpace.exp ((t / (k : ℝ)) • X) * NormedSpace.exp ((t / (k : ℝ)) • Y)‖
        ≤ Real.exp ‖(t / (k : ℝ)) • X‖ * Real.exp ‖(t / (k : ℝ)) • Y‖ :=
          (norm_mul_le _ _).trans (mul_le_mul (norm_exp_le_exp_norm h1 _)
            (norm_exp_le_exp_norm h1 _) (norm_nonneg _) (Real.exp_pos _).le)
      _ = Real.exp (C / (k : ℝ)) := by
          rw [← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
          congr 1; ring
  · refine Filter.eventually_atTop.mpr ⟨max N 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
    have hCk : C ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr (le_trans (le_max_left N 1) hk))
    let h : ℝ := t / (k : ℝ)
    have hhX : ‖h • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div,
        div_le_one hk_pos]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Y))
        (abs_nonneg t)).trans hCk
    have hhY : ‖h • Y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div,
        div_le_one hk_pos]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg X))
        (abs_nonneg t)).trans hCk
    have hquad : ∀ z : A, ‖z‖ ≤ 1 → ‖NormedSpace.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := fun z hz ↦ by
      simpa [Finset.sum_range_succ, sub_add_eq_sub_sub] using
        norm_exp_sub_tail_le (le_refl 2) hz
    let R₁ : A := NormedSpace.exp (h • X) - 1 - h • X
    let R₂ : A := NormedSpace.exp (h • Y) - 1 - h • Y
    have hR₁ : ‖R₁‖ ≤ h ^ 2 * ‖X‖ ^ 2 := by
      simpa [R₁, norm_smul, mul_pow] using hquad (h • X) hhX
    have hR₂ : ‖R₂‖ ≤ h ^ 2 * ‖Y‖ ^ 2 := by
      simpa [R₂, norm_smul, mul_pow] using hquad (h • Y) hhY
    have heq : NormedSpace.exp (h • X) * NormedSpace.exp (h • Y) - (1 + h • (X + Y)) =
        (h • X) * (h • Y) + (1 + h • X) * R₂ + R₁ * NormedSpace.exp (h • Y) := by
      have h1e : NormedSpace.exp (h • X) = 1 + h • X + R₁ := by simp [R₁]
      have h2e : NormedSpace.exp (h • Y) = 1 + h • Y + R₂ := by simp [R₂]
      calc NormedSpace.exp (h • X) * NormedSpace.exp (h • Y) - (1 + h • (X + Y))
          = (1 + h • X + R₁) * (1 + h • Y + R₂) - (1 + (h • X + h • Y)) := by
              rw [h1e, h2e, smul_add]
        _ = (h • X) * (h • Y) + (1 + h • X) * R₂ + R₁ * (1 + h • Y + R₂) := by
              simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm, smul_add]
              module
        _ = (h • X) * (h • Y) + (1 + h • X) * R₂ + R₁ * NormedSpace.exp (h • Y) := by
              rw [← h2e]
    have h1X : ‖1 + h • X‖ ≤ 2 :=
      (norm_add_le _ _).trans ((add_le_add h1 hhX).trans_eq (by norm_num))
    have hexpY : ‖NormedSpace.exp (h • Y)‖ ≤ Real.exp 1 :=
      (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hhY)
    have ht1 : ‖(h • X) * (h • Y)‖ ≤ h ^ 2 * (‖X‖ * ‖Y‖) :=
      (norm_mul_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs]
        exact le_of_eq (by
          calc |h| * ‖X‖ * (|h| * ‖Y‖) = |h| ^ 2 * (‖X‖ * ‖Y‖) := by ring
            _ = h ^ 2 * (‖X‖ * ‖Y‖) := by rw [sq_abs]))
    have ht2 : ‖(1 + h • X) * R₂‖ ≤ h ^ 2 * (2 * ‖Y‖ ^ 2) :=
      (norm_mul_le _ _).trans ((mul_le_mul h1X hR₂ (norm_nonneg _) (by norm_num)).trans_eq
        (by ring))
    have ht3 : ‖R₁ * NormedSpace.exp (h • Y)‖ ≤ h ^ 2 * (‖X‖ ^ 2 * Real.exp 1) :=
      (norm_mul_le _ _).trans ((mul_le_mul hR₁ hexpY (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    rw [heq]
    calc ‖(h • X) * (h • Y) + (1 + h • X) * R₂ + R₁ * NormedSpace.exp (h • Y)‖
        ≤ (‖(h • X) * (h • Y)‖ + ‖(1 + h • X) * R₂‖) + ‖R₁ * NormedSpace.exp (h • Y)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ K / (k : ℝ) ^ 2 := (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by
          rw [div_pow]; simp only [K]; ring)
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (Real.exp C * K) / (k : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine hlim.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      field_simp

private lemma commutator_poly_identity {A : Type*} [Ring A] [Algebra ℝ A] (X Y : A) (s : ℝ) :
    let X' : A := s • X
    let Y' : A := s • Y
    let P₁ : A := 1 + X' + (2⁻¹ : ℝ) • (X' * X')
    let P₂ : A := 1 + Y' + (2⁻¹ : ℝ) • (Y' * Y')
    let P₃ : A := 1 - X' + (2⁻¹ : ℝ) • (X' * X')
    let P₄ : A := 1 - Y' + (2⁻¹ : ℝ) • (Y' * Y')
    let A₁ : A := X' + Y'
    let A₂ : A := (2⁻¹ : ℝ) • (X' * X') + X' * Y' + (2⁻¹ : ℝ) • (Y' * Y')
    let A₂₀ : A := (2⁻¹ : ℝ) • (X * X) + X * Y + (2⁻¹ : ℝ) • (Y * Y)
    let E₁₂₀ : A := (2⁻¹ : ℝ) • (X * X * Y) + (2⁻¹ : ℝ) • (X * Y * Y) +
      (4⁻¹ * s) • (X * X * Y * Y)
    let E₃₄₀ : A := -((2⁻¹ : ℝ) • (X * X * Y)) - (2⁻¹ : ℝ) • (X * Y * Y) +
      (4⁻¹ * s) • (X * X * Y * Y)
    P₁ * P₂ * P₃ * P₄ - (1 + s ^ 2 • (X * Y - Y * X)) =
      s ^ 3 • (((X + Y) * A₂₀ - A₂₀ * (X + Y)) + s • (A₂₀ * A₂₀) +
        (1 + A₁ + A₂) * E₃₄₀ + E₁₂₀ * (P₃ * P₄)) := by
  intro X' Y' P₁ P₂ P₃ P₄ A₁ A₂ A₂₀ E₁₂₀ E₃₄₀
  have hA₁ : A₁ = s • (X + Y) := by simp only [A₁, X', Y', smul_add]
  have hA₂ : A₂ = s ^ 2 • A₂₀ := by
    simp only [A₂, A₂₀, X', Y', Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    module
  have hP₁₂ : P₁ * P₂ = (1 + A₁ + A₂) + s ^ 3 • E₁₂₀ := by
    simp only [P₁, P₂, A₁, A₂, E₁₂₀, X', Y', add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_assoc]
    module
  have hP₃₄ : P₃ * P₄ = (1 - A₁ + A₂) + s ^ 3 • E₃₄₀ := by
    simp only [P₃, P₄, A₁, A₂, E₃₄₀, X', Y', sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      neg_mul, mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
      smul_neg, smul_smul, mul_assoc]
    module
  have hmid : (1 + A₁ + A₂) * (1 - A₁ + A₂) =
      1 + s ^ 2 • (X * Y - Y * X) + s ^ 3 • ((X + Y) * A₂₀ - A₂₀ * (X + Y)) +
        s ^ 3 • (s • (A₂₀ * A₂₀)) := by
    have h2A₂ : A₂ + A₂ - A₁ * A₁ = s ^ 2 • (X * Y - Y * X) := by
      simp only [A₁, A₂, X', Y', add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_sub, smul_smul]
      module
    have hcomm12 : A₁ * A₂ - A₂ * A₁ = s ^ 3 • ((X + Y) * A₂₀ - A₂₀ * (X + Y)) := by
      rw [hA₁, hA₂]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_sub]
      module
    have hA₂_sq : A₂ * A₂ = s ^ 3 • (s • (A₂₀ * A₂₀)) := by
      rw [hA₂]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      module
    calc (1 + A₁ + A₂) * (1 - A₁ + A₂)
        = 1 + (A₂ + A₂ - A₁ * A₁) + (A₁ * A₂ - A₂ * A₁) + A₂ * A₂ := by noncomm_ring
      _ = 1 + s ^ 2 • (X * Y - Y * X) + s ^ 3 • ((X + Y) * A₂₀ - A₂₀ * (X + Y)) +
            s ^ 3 • (s • (A₂₀ * A₂₀)) := by rw [h2A₂, hcomm12, hA₂_sq]
  have hfirst : (1 + A₁ + A₂) * (P₃ * P₄) =
      (1 + A₁ + A₂) * (1 - A₁ + A₂) + s ^ 3 • ((1 + A₁ + A₂) * E₃₄₀) := by
    rw [hP₃₄, mul_add, Algebra.mul_smul_comm]
  calc P₁ * P₂ * P₃ * P₄ - (1 + s ^ 2 • (X * Y - Y * X))
      = (P₁ * P₂) * (P₃ * P₄) - (1 + s ^ 2 • (X * Y - Y * X)) := by rw [mul_assoc]
    _ = (1 + A₁ + A₂) * (P₃ * P₄) + s ^ 3 • (E₁₂₀ * (P₃ * P₄)) -
          (1 + s ^ 2 • (X * Y - Y * X)) := by rw [hP₁₂, add_mul, Algebra.smul_mul_assoc]
    _ = s ^ 3 • (((X + Y) * A₂₀ - A₂₀ * (X + Y)) + s • (A₂₀ * A₂₀) +
          (1 + A₁ + A₂) * E₃₄₀ + E₁₂₀ * (P₃ * P₄)) := by
          rw [hfirst, hmid]
          simp only [smul_add]
          abel

private lemma tendsto_commutator_exp_algebra {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (X Y : A) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • X) *
         NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • Y) *
         NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • X) *
         NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • Y)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (t • (X * Y - Y * X)))) := by
  let nx : ℝ := ‖X‖
  let ny : ℝ := ‖Y‖
  let nc : ℝ := ‖X * Y - Y * X‖
  let bx : ℝ := 1 + nx + 2⁻¹ * nx ^ 2
  let by_ : ℝ := 1 + ny + 2⁻¹ * ny ^ 2
  let ba : ℝ := 2⁻¹ * nx ^ 2 + nx * ny + 2⁻¹ * ny ^ 2
  let be : ℝ := 2⁻¹ * nx ^ 2 * ny + 2⁻¹ * nx * ny ^ 2 + 4⁻¹ * nx ^ 2 * ny ^ 2
  let M_P : ℝ := 2 * (nx + ny) * ba + ba ^ 2 + (1 + (nx + ny) + ba) * be + be * bx * by_
  let M_R : ℝ :=
    nx ^ 3 * Real.exp 1 ^ 3 + bx * ny ^ 3 * Real.exp 1 ^ 2 +
    bx * by_ * nx ^ 3 * Real.exp 1 + bx * by_ * bx * ny ^ 3
  let M : ℝ := M_P + M_R
  let C' : ℝ := t * (nc + M)
  have hM0 : 0 ≤ M := by positivity
  have hCZ : |t| * nc ≤ C' := by
    rw [abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM0) ht
  obtain ⟨N, hN⟩ := exists_nat_ge (max (t * (nx + ny) ^ 2) t)
  let a : ℕ → A := fun k ↦
    NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • X) *
    NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • Y) *
    NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • X) *
    NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • Y)
  have ha_lin : ∀ᶠ k : ℕ in Filter.atTop,
      ‖a k - (1 + (t / (k : ℝ)) • (X * Y - Y * X))‖ ≤ M * (Real.sqrt (t / (k : ℝ))) ^ 3 := by
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
    have htk : max (t * (nx + ny) ^ 2) t ≤ (k : ℝ) :=
      hN.trans (Nat.cast_le.mpr (le_trans (le_max_left N 1) hk))
    let s : ℝ := Real.sqrt (t / (k : ℝ))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = t / (k : ℝ) := Real.sq_sqrt (div_nonneg ht hk_pos.le)
    have hs1 : s ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hk_pos).mpr ((le_max_right _ _).trans htk))
    have hsxy : s * (nx + ny) ≤ 1 :=
      (sq_le_sq₀ (mul_nonneg hs0 (by positivity)) zero_le_one).mp (by
        rw [mul_pow, hs2, one_pow, div_mul_eq_mul_div, div_le_one hk_pos]
        exact (le_max_left _ _).trans htk)
    have hsX : ‖s • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Y)) hs0).trans hsxy
    have hsY : ‖s • Y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg X)) hs0).trans hsxy
    have hnsX : ‖(-s) • X‖ ≤ 1 := by simpa [norm_smul] using hsX
    have hnsY : ‖(-s) • Y‖ ≤ 1 := by simpa [norm_smul] using hsY
    let U₁ : A := NormedSpace.exp (s • X)
    let U₂ : A := NormedSpace.exp (s • Y)
    let U₃ : A := NormedSpace.exp ((-s) • X)
    let U₄ : A := NormedSpace.exp ((-s) • Y)
    let X' : A := s • X
    let Y' : A := s • Y
    let P₁ : A := 1 + X' + (2⁻¹ : ℝ) • (X' * X')
    let P₂ : A := 1 + Y' + (2⁻¹ : ℝ) • (Y' * Y')
    let P₃ : A := 1 - X' + (2⁻¹ : ℝ) • (X' * X')
    let P₄ : A := 1 - Y' + (2⁻¹ : ℝ) • (Y' * Y')
    have hcubic : ∀ z : A, ‖z‖ ≤ 1 →
        ‖NormedSpace.exp z - (1 + z + (2⁻¹ : ℝ) • (z * z))‖ ≤ ‖z‖ ^ 3 := by
      intro z hz
      have ht3 := norm_exp_sub_tail_le (by decide : 2 ≤ 3) hz
      have hsum3 : (∑ n ∈ Finset.range 3, ((n.factorial : ℝ)⁻¹) • z ^ n) =
          1 + z + (2⁻¹ : ℝ) • (z * z) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
          pow_one]
        congr 1
        · rw [sq]; norm_num
      rwa [← hsum3]
    have hR₁ : ‖U₁ - P₁‖ ≤ s ^ 3 * nx ^ 3 := by
      simpa [U₁, P₁, X', norm_smul, Real.norm_of_nonneg hs0, mul_pow] using hcubic (s • X) hsX
    have hR₂ : ‖U₂ - P₂‖ ≤ s ^ 3 * ny ^ 3 := by
      simpa [U₂, P₂, Y', norm_smul, Real.norm_of_nonneg hs0, mul_pow] using hcubic (s • Y) hsY
    have hR₃ : ‖U₃ - P₃‖ ≤ s ^ 3 * nx ^ 3 := by
      have hsub : 1 + (-s) • X + (2⁻¹ : ℝ) • (((-s) • X) * ((-s) • X)) = P₃ := by
        simp only [P₃, X', neg_smul, neg_mul_neg, sub_eq_add_neg]
      have h3 := hcubic ((-s) • X) hnsX
      rw [hsub] at h3
      simpa [U₃, norm_smul, Real.norm_of_nonneg hs0, mul_pow] using h3
    have hR₄ : ‖U₄ - P₄‖ ≤ s ^ 3 * ny ^ 3 := by
      have hsub : 1 + (-s) • Y + (2⁻¹ : ℝ) • (((-s) • Y) * ((-s) • Y)) = P₄ := by
        simp only [P₄, Y', neg_smul, neg_mul_neg, sub_eq_add_neg]
      have h4 := hcubic ((-s) • Y) hnsY
      rw [hsub] at h4
      simpa [U₄, norm_smul, Real.norm_of_nonneg hs0, mul_pow] using h4
    have hX' : ‖X'‖ ≤ nx := by
      rw [norm_smul, Real.norm_of_nonneg hs0]; exact mul_le_of_le_one_left (norm_nonneg X) hs1
    have hY' : ‖Y'‖ ≤ ny := by
      rw [norm_smul, Real.norm_of_nonneg hs0]; exact mul_le_of_le_one_left (norm_nonneg Y) hs1
    have hquad_p : ∀ z : A, ∀ Mz : ℝ, 0 ≤ Mz → ‖z‖ ≤ Mz →
        ‖1 + z + (2⁻¹ : ℝ) • (z * z)‖ ≤ 1 + Mz + 2⁻¹ * Mz ^ 2 := by
      intro z Mz hMz hz
      have hzz : ‖(2⁻¹ : ℝ) • (z * z)‖ ≤ 2⁻¹ * Mz ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
        exact mul_le_mul_of_nonneg_left
          ((norm_mul_le z z).trans (mul_le_mul hz hz (norm_nonneg _) hMz)) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hz)) hzz)
    have hquad_m : ∀ z : A, ∀ Mz : ℝ, 0 ≤ Mz → ‖z‖ ≤ Mz →
        ‖1 - z + (2⁻¹ : ℝ) • (z * z)‖ ≤ 1 + Mz + 2⁻¹ * Mz ^ 2 := by
      intro z Mz hMz hz
      have hzz : ‖(2⁻¹ : ℝ) • (z * z)‖ ≤ 2⁻¹ * Mz ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
        exact mul_le_mul_of_nonneg_left
          ((norm_mul_le z z).trans (mul_le_mul hz hz (norm_nonneg _) hMz)) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 hz)) hzz)
    have hP₁ : ‖P₁‖ ≤ bx := hquad_p X' nx (norm_nonneg X) hX'
    have hP₂ : ‖P₂‖ ≤ by_ := hquad_p Y' ny (norm_nonneg Y) hY'
    have hP₃ : ‖P₃‖ ≤ bx := hquad_m X' nx (norm_nonneg X) hX'
    have hP₄ : ‖P₄‖ ≤ by_ := hquad_m Y' ny (norm_nonneg Y) hY'
    have hU₂ : ‖U₂‖ ≤ Real.exp 1 := (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hsY)
    have hU₃ : ‖U₃‖ ≤ Real.exp 1 := (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hnsX)
    have hU₄ : ‖U₄‖ ≤ Real.exp 1 := (norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr hnsY)
    have hmul4 : ∀ u v w z : A, ‖u * v * w * z‖ ≤ ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := fun u v w z ↦
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    have haP : ‖a k - P₁ * P₂ * P₃ * P₄‖ ≤ s ^ 3 * M_R := by
      have htele : a k - P₁ * P₂ * P₃ * P₄ =
          (U₁ - P₁) * U₂ * U₃ * U₄ + P₁ * (U₂ - P₂) * U₃ * U₄ +
          P₁ * P₂ * (U₃ - P₃) * U₄ + P₁ * P₂ * P₃ * (U₄ - P₄) := by
        simp only [a, U₁, U₂, U₃, U₄, s]; noncomm_ring
      rw [htele]
      have h4 :
          ‖(U₁ - P₁) * U₂ * U₃ * U₄‖ + ‖P₁ * (U₂ - P₂) * U₃ * U₄‖ +
          ‖P₁ * P₂ * (U₃ - P₃) * U₄‖ + ‖P₁ * P₂ * P₃ * (U₄ - P₄)‖ ≤ s ^ 3 * M_R := by
        calc ‖(U₁ - P₁) * U₂ * U₃ * U₄‖ + ‖P₁ * (U₂ - P₂) * U₃ * U₄‖ +
              ‖P₁ * P₂ * (U₃ - P₃) * U₄‖ + ‖P₁ * P₂ * P₃ * (U₄ - P₄)‖
            ≤ ‖U₁ - P₁‖ * ‖U₂‖ * ‖U₃‖ * ‖U₄‖ + ‖P₁‖ * ‖U₂ - P₂‖ * ‖U₃‖ * ‖U₄‖ +
              ‖P₁‖ * ‖P₂‖ * ‖U₃ - P₃‖ * ‖U₄‖ + ‖P₁‖ * ‖P₂‖ * ‖P₃‖ * ‖U₄ - P₄‖ :=
              add_le_add (add_le_add (add_le_add (hmul4 _ _ _ _) (hmul4 _ _ _ _))
                (hmul4 _ _ _ _)) (hmul4 _ _ _ _)
          _ ≤ (s ^ 3 * nx ^ 3) * Real.exp 1 * Real.exp 1 * Real.exp 1 +
              bx * (s ^ 3 * ny ^ 3) * Real.exp 1 * Real.exp 1 +
              bx * by_ * (s ^ 3 * nx ^ 3) * Real.exp 1 +
              bx * by_ * bx * (s ^ 3 * ny ^ 3) := by gcongr
          _ = s ^ 3 * M_R := by simp only [M_R]; ring
      exact ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans h4
    have hP_diff : ‖P₁ * P₂ * P₃ * P₄ - (1 + s ^ 2 • (X * Y - Y * X))‖ ≤ s ^ 3 * M_P := by
      rw [commutator_poly_identity X Y s, norm_smul, Real.norm_of_nonneg (pow_nonneg hs0 3)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs0 3)
      let A₁ : A := X' + Y'
      let A₂ : A := (2⁻¹ : ℝ) • (X' * X') + X' * Y' + (2⁻¹ : ℝ) • (Y' * Y')
      let A₂₀ : A := (2⁻¹ : ℝ) • (X * X) + X * Y + (2⁻¹ : ℝ) • (Y * Y)
      let E₁₂₀ : A := (2⁻¹ : ℝ) • (X * X * Y) + (2⁻¹ : ℝ) • (X * Y * Y) +
        (4⁻¹ * s) • (X * X * Y * Y)
      let E₃₄₀ : A := -((2⁻¹ : ℝ) • (X * X * Y)) - (2⁻¹ : ℝ) • (X * Y * Y) +
        (4⁻¹ * s) • (X * X * Y * Y)
      have hA₂_fn : ∀ u v : A, ∀ mu mv : ℝ, 0 ≤ mu → 0 ≤ mv → ‖u‖ ≤ mu → ‖v‖ ≤ mv →
          ‖(2⁻¹ : ℝ) • (u * u) + u * v + (2⁻¹ : ℝ) • (v * v)‖ ≤
            2⁻¹ * mu ^ 2 + mu * mv + 2⁻¹ * mv ^ 2 := by
        intro u v mu mv hmu0 hmv0 hu hv
        have h11 : ‖(2⁻¹ : ℝ) • (u * u)‖ ≤ 2⁻¹ * mu ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
          exact mul_le_mul_of_nonneg_left
            ((norm_mul_le u u).trans (mul_le_mul hu hu (norm_nonneg _) hmu0)) (by positivity)
        have h12 : ‖u * v‖ ≤ mu * mv :=
          (norm_mul_le u v).trans (mul_le_mul hu hv (norm_nonneg _) hmu0)
        have h22 : ‖(2⁻¹ : ℝ) • (v * v)‖ ≤ 2⁻¹ * mv ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
          exact mul_le_mul_of_nonneg_left
            ((norm_mul_le v v).trans (mul_le_mul hv hv (norm_nonneg _) hmv0)) (by positivity)
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add h11 h12) h22)
      have hA₁ : ‖A₁‖ ≤ nx + ny := (norm_add_le _ _).trans (add_le_add hX' hY')
      have hA₂ : ‖A₂‖ ≤ ba := hA₂_fn X' Y' nx ny (norm_nonneg X) (norm_nonneg Y) hX' hY'
      have hA₂₀ : ‖A₂₀‖ ≤ ba := hA₂_fn X Y nx ny (norm_nonneg X) (norm_nonneg Y) le_rfl le_rfl
      have h3p : ∀ u v w : A, ‖(2⁻¹ : ℝ) • (u * v * w)‖ ≤ 2⁻¹ * ‖u‖ * ‖v‖ * ‖w‖ := by
        intro u v w
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          (by positivity)).trans_eq (by ring)
      have h4prod : ‖(4⁻¹ * s) • (X * X * Y * Y)‖ ≤ 4⁻¹ * nx ^ 2 * ny ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h4s : 4⁻¹ * s ≤ 4⁻¹ := mul_le_of_le_one_right (by positivity) hs1
        exact (mul_le_mul h4s (hmul4 X X Y Y) (norm_nonneg _) (by positivity)).trans_eq
          (by simp only [nx, ny]; ring)
      have hE₁₂₀ : ‖E₁₂₀‖ ≤ be :=
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (h3p X X Y) (h3p X Y Y))) h4prod)).trans_eq
          (by simp only [be, nx, ny]; ring)
      have hE₃₄₀ : ‖E₃₄₀‖ ≤ be := by
        have h1n : ‖-((2⁻¹ : ℝ) • (X * X * Y))‖ ≤ 2⁻¹ * nx ^ 2 * ny := by
          rw [norm_neg]; exact (h3p X X Y).trans_eq (by ring)
        exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add h1n (h3p X Y Y))) h4prod)).trans_eq (by simp only [be, nx, ny]; ring)
      have hterm0 : ‖(X + Y) * A₂₀ - A₂₀ * (X + Y)‖ ≤ 2 * (nx + ny) * ba := by
        have hxy : ‖X + Y‖ ≤ nx + ny := norm_add_le X Y
        have hl : ‖(X + Y) * A₂₀‖ ≤ (nx + ny) * ba :=
          (norm_mul_le _ _).trans (mul_le_mul hxy hA₂₀ (norm_nonneg _) (by positivity))
        have hr : ‖A₂₀ * (X + Y)‖ ≤ ba * (nx + ny) :=
          (norm_mul_le _ _).trans (mul_le_mul hA₂₀ hxy (norm_nonneg _) (by positivity))
        exact ((norm_sub_le _ _).trans (add_le_add hl hr)).trans_eq (by ring)
      have htermA : ‖s • (A₂₀ * A₂₀)‖ ≤ ba ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs0]
        exact (mul_le_mul hs1 ((norm_mul_le _ _).trans (mul_le_mul hA₂₀ hA₂₀
          (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one).trans_eq (by ring)
      have htermB : ‖(1 + A₁ + A₂) * E₃₄₀‖ ≤ (1 + (nx + ny) + ba) * be :=
        (norm_mul_le _ _).trans (mul_le_mul
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hA₁)) hA₂))
          hE₃₄₀ (norm_nonneg _) (by positivity))
      have htermC : ‖E₁₂₀ * (P₃ * P₄)‖ ≤ be * bx * by_ :=
        (norm_mul_le _ _).trans ((mul_le_mul hE₁₂₀ ((norm_mul_le _ _).trans
          (mul_le_mul hP₃ hP₄ (norm_nonneg _) (by positivity))) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      exact ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
        (add_le_add (add_le_add (add_le_add hterm0 htermA) htermB) htermC)
    have hdiff_s : ‖a k - (1 + s ^ 2 • (X * Y - Y * X))‖ ≤ M * s ^ 3 := by
      have hsplit : a k - (1 + s ^ 2 • (X * Y - Y * X)) =
          (a k - P₁ * P₂ * P₃ * P₄) +
            (P₁ * P₂ * P₃ * P₄ - (1 + s ^ 2 • (X * Y - Y * X))) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans
        ((add_le_add haP hP_diff).trans_eq (by simp only [M]; ring))
    rwa [hs2] at hdiff_s
  refine tendsto_pow_exp_of_norm_sub h1 (X * Y - Y * X) t C' hCZ a
    (fun k ↦ M * (Real.sqrt (t / (k : ℝ))) ^ 3) ?_ ha_lin ?_
  · filter_upwards [ha_lin, Filter.eventually_ge_atTop (max N 1)] with k hdiff hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
    have htk : max (t * (nx + ny) ^ 2) t ≤ (k : ℝ) :=
      hN.trans (Nat.cast_le.mpr (le_trans (le_max_left N 1) hk))
    let s : ℝ := Real.sqrt (t / (k : ℝ))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = t / (k : ℝ) := Real.sq_sqrt (div_nonneg ht hk_pos.le)
    have hs1 : s ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one hk_pos).mpr ((le_max_right _ _).trans htk))
    have hs32 : s ^ 3 ≤ s ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg s) hs1
    have h1nc : ‖(1 : A) + (t / (k : ℝ)) • (X * Y - Y * X)‖ ≤ 1 + (t / (k : ℝ)) * nc :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht hk_pos.le)]; exact add_le_add h1 le_rfl)
    have hM32 : M * s ^ 3 ≤ (t / (k : ℝ)) * M := by
      rw [← hs2, mul_comm]; exact mul_le_mul_of_nonneg_right hs32 hM0
    calc ‖a k‖ = ‖(1 + (t / (k : ℝ)) • (X * Y - Y * X)) +
            (a k - (1 + (t / (k : ℝ)) • (X * Y - Y * X)))‖ := by congr 1; abel
      _ ≤ ‖(1 : A) + (t / (k : ℝ)) • (X * Y - Y * X)‖ +
            ‖a k - (1 + (t / (k : ℝ)) • (X * Y - Y * X))‖ := norm_add_le _ _
      _ ≤ (1 + (t / (k : ℝ)) * nc) + (t / (k : ℝ)) * M := add_le_add h1nc (hdiff.trans hM32)
      _ = C' / (k : ℝ) + 1 := by simp only [C']; ring
      _ ≤ Real.exp (C' / (k : ℝ)) := Real.add_one_le_exp _
  · have hlim :
        Filter.Tendsto (fun k : ℕ ↦ (Real.exp C' * M * t * Real.sqrt t) / Real.sqrt (k : ℝ))
          Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine hlim.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hsqrt_k : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      rw [Real.sqrt_div ht (k : ℝ), div_pow, pow_succ (Real.sqrt t) 2,
        pow_succ (Real.sqrt (k : ℝ)) 2, Real.sq_sqrt hk_pos.le, Real.sq_sqrt ht]
      field_simp

end BanachAlgebraExp

section SkewHermitianAndTangentLie

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real Lie subalgebra $\mathfrak{u}(d)$ of skew-Hermitian $d \times d$ complex matrices
$\{Z \in \mathrm{Mat}_{d \times d}(\mathbb{C}) \mid Z^* = -Z\}$ under the commutator Lie
bracket $[X, Y] = XY - YX$. -/
def skewHermitianLieSubalgebra (d : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {Z : Matrix (Fin d) (Fin d) ℂ | Zᴴ = -Z}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_add] at *
    rw [hX, hY, neg_add]
  smul_mem' (r : ℝ) {X} hX := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_smul] at *
    rw [hX]; simp
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, LieRing.of_associative_ring_bracket,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul] at *
    rw [hX, hY]; noncomm_ring

/-- Membership in `skewHermitianLieSubalgebra d` holds iff $Z^* = -Z$. -/
@[simp, grind =]
theorem mem_skewHermitianLieSubalgebra_iff {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} :
    Z ∈ skewHermitianLieSubalgebra d ↔ Zᴴ = -Z := Iff.rfl

/-- Multiplying a Hermitian matrix $A$ by $-i$ produces an element of
`skewHermitianLieSubalgebra d`. -/
theorem neg_I_smul_mem_skewHermitianLieSubalgebra {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (-Complex.I) • A ∈ skewHermitianLieSubalgebra d := by
  rw [mem_skewHermitianLieSubalgebra_iff, Matrix.conjTranspose_smul, hA.eq]; simp

/-- Multiplying a skew-Hermitian matrix $Z \in \mathfrak{u}(d)$ by $i$ produces a Hermitian
matrix. -/
theorem isHermitian_I_smul_of_mem_skewHermitian {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z ∈ skewHermitianLieSubalgebra d) : (Complex.I • Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, mem_skewHermitianLieSubalgebra_iff.mp hZ]
  simp

/-- The matrix exponential of any skew-Hermitian matrix $Z \in \mathfrak{u}(d)$ is unitary. -/
theorem exp_mem_unitaryGroup_of_mem_skewHermitian {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z ∈ skewHermitianLieSubalgebra d) :
    NormedSpace.exp Z ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    mem_skewHermitianLieSubalgebra_iff.mp hZ, ← Matrix.exp_add_of_commute Z (-Z)
    (Commute.neg_right (Commute.refl Z)), add_neg_cancel, NormedSpace.exp_zero]

/-- Rewrites the unitary time evolution $U_A(t) = \exp(-i t A)$ as the real-scaled matrix
exponential $\exp(t \cdot (-i A))$. -/
theorem unitaryEvolution_eq_exp_smul_neg_I {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    unitaryEvolution A t = NormedSpace.exp (t • ((-Complex.I) • A)) := by
  rw [unitaryEvolution_def]
  congr 1
  ext i j
  simp [Complex.real_smul]
  ring

/-- The tangent Lie set of a subset $H \subseteq \mathrm{Mat}_{d \times d}(\mathbb{C})$, consisting
of all $Z$ whose entire one-parameter exponential flow $t \mapsto \exp(t Z)$ lies in $H$. -/
def tangentLieSet {d : ℕ} (H : Set (Matrix (Fin d) (Fin d) ℂ)) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  {Z | ∀ t : ℝ, NormedSpace.exp (t • Z) ∈ H}

/-- Membership in `tangentLieSet H` holds iff $\exp(t Z) \in H$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem mem_tangentLieSet_iff {d : ℕ} {H : Set (Matrix (Fin d) (Fin d) ℂ)}
    {Z : Matrix (Fin d) (Fin d) ℂ} :
    Z ∈ tangentLieSet H ↔ ∀ t : ℝ, NormedSpace.exp (t • Z) ∈ H := Iff.rfl

/-- Compatibility of the Euclidean operator equivalence `Matrix.toEuclideanCLM` with the normed
algebra exponential map: $\Phi(\exp X) = \exp(\Phi(X))$. -/
theorem toEuclideanCLM_exp {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (NormedSpace.exp X) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) X) := by
  open scoped Matrix.Norms.L2Operator in
  let e : Matrix (Fin d) (Fin d) ℂ ≃L[ℂ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let φ : Matrix (Fin d) (Fin d) ℂ →L[ℝ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    e.toContinuousLinearMap.restrictScalars ℝ
  change φ (NormedSpace.exp X) = NormedSpace.exp (φ X)
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (X ^ n)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) X
  rw [φ.map_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  change φ (((n.factorial : ℝ)⁻¹) • (X ^ n)) = ((n.factorial : ℝ)⁻¹) • ((φ X) ^ n)
  rw [map_smul]; congr 1; exact map_pow (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) X n

private lemma continuous_toEuclideanCLM_symm (d : ℕ) :
    Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm := by
  open scoped Matrix.Norms.L2Operator in
  exact ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin d) (n := Fin d)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.symm.continuous

/-- **Lie–Trotter Product Formula** on $\mathrm{Mat}_{d \times d}(\mathbb{C})$:
$\lim_{k \to \infty} \bigl(\exp(\frac{t}{k} X) \exp(\frac{t}{k} Y)\bigr)^k = \exp(t(X + Y))$. -/
theorem tendsto_trotter_exp {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (NormedSpace.exp ((t / (k : ℝ)) • X) *
        NormedSpace.exp ((t / (k : ℝ)) • Y)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (t • (X + Y)))) := by
  let Φ := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have ht := tendsto_trotter_exp_algebra ContinuousLinearMap.norm_id_le (Φ X) (Φ Y) t
  have hlim := (continuous_toEuclideanCLM_symm d).continuousAt.tendsto.comp ht
  refine hlim.congr' (Filter.Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
  · dsimp only [Function.comp_apply, Φ]
    rw [← LinearMapClass.map_smul_of_tower, ← LinearMapClass.map_smul_of_tower,
      ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← map_mul, ← map_pow,
      StarAlgEquiv.symm_apply_apply]
  · dsimp only [Function.comp_apply, Φ]
    rw [← map_add, ← LinearMapClass.map_smul_of_tower, ← toEuclideanCLM_exp,
      StarAlgEquiv.symm_apply_apply]

/-- **Commutator Product Formula** on $\mathrm{Mat}_{d \times d}(\mathbb{C})$: for $t \ge 0$,
$\lim_{k \to \infty} \bigl(\exp(\sqrt{t/k}\,X)\exp(\sqrt{t/k}\,Y)\exp(-\sqrt{t/k}\,X)
\exp(-\sqrt{t/k}\,Y)\bigr)^k = \exp(t[X, Y])$. -/
theorem tendsto_commutator_exp {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • X) *
         NormedSpace.exp (Real.sqrt (t / (k : ℝ)) • Y) *
         NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • X) *
         NormedSpace.exp ((-Real.sqrt (t / (k : ℝ))) • Y)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (t • ⁅X, Y⁆))) := by
  let Φ := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have hlim := (continuous_toEuclideanCLM_symm d).continuousAt.tendsto.comp
    (tendsto_commutator_exp_algebra ContinuousLinearMap.norm_id_le (Φ X) (Φ Y) ht)
  refine hlim.congr' (Filter.Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
  · dsimp only [Function.comp_apply, Φ]
    rw [← LinearMapClass.map_smul_of_tower, ← LinearMapClass.map_smul_of_tower,
      ← LinearMapClass.map_smul_of_tower, ← LinearMapClass.map_smul_of_tower,
      ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← toEuclideanCLM_exp, ← toEuclideanCLM_exp,
      ← map_mul, ← map_mul, ← map_mul, ← map_pow, StarAlgEquiv.symm_apply_apply]
  · dsimp only [Function.comp_apply, Φ]
    rw [LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub,
      ← LinearMapClass.map_smul_of_tower, ← toEuclideanCLM_exp, StarAlgEquiv.symm_apply_apply]

private lemma closure_submonoid_mul_mem {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    {a b : Matrix (Fin d) (Fin d) ℂ}
    (ha : a ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)))
    (hb : b ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) :
    a * b ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hgb : ∀ g ∈ (G : Set (Matrix (Fin d) (Fin d) ℂ)),
      g * b ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    intro g hg
    have himg : (fun y ↦ g * y) '' (G : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
        (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by rintro _ ⟨y, hy, rfl⟩; exact G.mul_mem hg hy
    exact ((image_closure_subset_closure_image (continuous_const.mul continuous_id)).trans
      (closure_mono himg)) ⟨b, hb, rfl⟩
  have himg2 : (fun x ↦ x * b) '' (G : Set (Matrix (Fin d) (Fin d) ℂ)) ⊆
      closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by rintro _ ⟨g, hg, rfl⟩; exact hgb g hg
  exact ((image_closure_subset_closure_image (continuous_id.mul continuous_const)).trans
    (closure_mono himg2) |>.trans_eq isClosed_closure.closure_eq) ⟨a, ha, rfl⟩

private lemma closure_submonoid_pow_mem {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    {a : Matrix (Fin d) (Fin d) ℂ}
    (ha : a ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) (k : ℕ) :
    a ^ k ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  induction k with
  | zero => rw [pow_zero]; exact subset_closure G.one_mem
  | succ k ih => rw [pow_succ]; exact closure_submonoid_mul_mem G ih ha

/-- Zero belongs to the tangent Lie set of the closure of any submonoid $G$. -/
theorem zero_mem_tangentLieSet_closure {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ)) :
    (0 : Matrix (Fin d) (Fin d) ℂ) ∈
      tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) := by
  intro t; simp only [smul_zero, NormedSpace.exp_zero]; exact subset_closure G.one_mem

/-- The tangent Lie set of the closure of any submonoid $G$ is closed under addition. -/
theorem add_mem_tangentLieSet_closure {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))))
    (hY : Y ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ)))) :
    X + Y ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) := by
  intro t
  refine isClosed_closure.mem_of_tendsto (tendsto_trotter_exp X Y t)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  exact closure_submonoid_pow_mem G
    (closure_submonoid_mul_mem G (hX (t / (k : ℝ))) (hY (t / (k : ℝ)))) k

/-- The tangent Lie set of the closure of any submonoid $G$ is closed under real scalar
multiplication. -/
theorem smul_mem_tangentLieSet_closure {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    (r : ℝ) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ)))) :
    r • X ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) := by
  intro t; rw [smul_smul]; exact hX (t * r)

/-- The tangent Lie set of the closure of any submonoid $G$ is closed under the Lie bracket
$[X, Y] = XY - YX$. -/
theorem lie_mem_tangentLieSet_closure {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))))
    (hY : Y ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ)))) :
    ⁅X, Y⁆ ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) := by
  intro t
  rcases le_total 0 t with ht | ht
  · refine isClosed_closure.mem_of_tendsto (tendsto_commutator_exp X Y ht)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    exact closure_submonoid_pow_mem G (closure_submonoid_mul_mem G
      (closure_submonoid_mul_mem G (closure_submonoid_mul_mem G
        (hX (Real.sqrt (t / (k : ℝ)))) (hY (Real.sqrt (t / (k : ℝ)))))
        (hX (-Real.sqrt (t / (k : ℝ))))) (hY (-Real.sqrt (t / (k : ℝ))))) k
  · have hnX : (-X) ∈ tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ))) := by
      simpa using smul_mem_tangentLieSet_closure G (-1) hX
    rw [show t • ⁅X, Y⁆ = (-t) • ⁅-X, Y⁆ by rw [neg_lie, smul_neg, neg_smul, neg_neg]]
    refine isClosed_closure.mem_of_tendsto (tendsto_commutator_exp (-X) Y (neg_nonneg.mpr ht))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    exact closure_submonoid_pow_mem G (closure_submonoid_mul_mem G
      (closure_submonoid_mul_mem G (closure_submonoid_mul_mem G
        (hnX (Real.sqrt (-t / (k : ℝ)))) (hY (Real.sqrt (-t / (k : ℝ)))))
        (hnX (-Real.sqrt (-t / (k : ℝ))))) (hY (-Real.sqrt (-t / (k : ℝ))))) k

/-- The tangent Lie subalgebra of the closure $\overline{G}$ of a submonoid
$G \subseteq \mathrm{Mat}_{d \times d}(\mathbb{C})$. -/
noncomputable def tangentLieSubalgebra {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ)) :
    LieSubalgebra ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := tangentLieSet (closure (G : Set (Matrix (Fin d) (Fin d) ℂ)))
  zero_mem' := zero_mem_tangentLieSet_closure G
  add_mem' := add_mem_tangentLieSet_closure G
  smul_mem' := smul_mem_tangentLieSet_closure G
  lie_mem' := lie_mem_tangentLieSet_closure G

/-- Membership in `tangentLieSubalgebra G` holds iff $\exp(t Z) \in \overline{G}$ for all
$t \in \mathbb{R}$. -/
@[simp, grind =]
theorem mem_tangentLieSubalgebra_iff {d : ℕ} (G : Submonoid (Matrix (Fin d) (Fin d) ℂ))
    {Z : Matrix (Fin d) (Fin d) ℂ} :
    Z ∈ tangentLieSubalgebra G ↔
      ∀ t : ℝ, NormedSpace.exp (t • Z) ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) :=
  Iff.rfl

/-- Every element $Z \in \mathrm{tangentLieSubalgebra}\ G$ has exponential $\exp(Z)$ in the
closure $\overline{G}$. -/
theorem exp_mem_closure_of_mem_tangentLieSubalgebra {d : ℕ}
    (G : Submonoid (Matrix (Fin d) (Fin d) ℂ)) {Z : Matrix (Fin d) (Fin d) ℂ}
    (hZ : Z ∈ tangentLieSubalgebra G) :
    NormedSpace.exp Z ∈ closure (G : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  simpa [one_smul] using (mem_tangentLieSubalgebra_iff G).mp hZ 1

/-- If a submonoid $G$ contains the full one-parameter unitary evolution flow
$\{U_A(t) \mid t \in \mathbb{R}\}$, then its generator $-i A$ lies in
`tangentLieSubalgebra G`. -/
theorem neg_I_smul_mem_tangentLieSubalgebra {d : ℕ}
    (G : Submonoid (Matrix (Fin d) (Fin d) ℂ)) {A : Matrix (Fin d) (Fin d) ℂ}
    (hG : ∀ t : ℝ, unitaryEvolution A t ∈ G) :
    (-Complex.I) • A ∈ tangentLieSubalgebra G := by
  intro t
  rw [← unitaryEvolution_eq_exp_smul_neg_I]
  exact subset_closure (hG t)

end SkewHermitianAndTangentLie

end QuantumInformation
