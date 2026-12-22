module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange

/-!
# Haagerup–de la Harpe Numerical Radius Inequality for Nilpotent Contractions

This module proves the sharp Haagerup–de la Harpe (1992) numerical radius inequality for nilpotent
operators on real and complex inner product spaces: if `T : H →L[𝕜] H` satisfies `T ^ n = 0` with
`1 ≤ n`, then
`‖⟪x, T x⟫_𝕜‖ ≤ ‖T‖ * Real.cos (Real.pi / (n + 1)) * ‖x‖ ^ 2` for every `x : H`,
and consequently `T.numericalRadius ≤ ‖T‖ * Real.cos (Real.pi / (n + 1))`.
When `H` is complete and `‖T‖ ≤ 1`, the symmetrized operator satisfies
`‖T + T.adjoint‖ ≤ 2 * Real.cos (Real.pi / (n + 1))`
(equivalently `2 - 4 * Real.sin (Real.pi / (2 * (n + 1))) ^ 2`).

The proof is completely elementary and self-contained, proceeding by an explicit real discrete
Fejér quadrature with nonnegative weights `w_r = (1 - cos θ_r / cos α) / (n + 1)` at the nodes
`θ_r = (2 r + 1) π / (n + 1)` (`0 ≤ r ≤ n`) applied to the contraction trigonometric inequality
`0 ≤ ‖x‖ ^ 2 + 2 ∑_{k=1}^{n-1} cos(k θ) ⟪x, T^k x⟫_ℝ`, then lifting from `ℝ` to any `[RCLike 𝕜]`
via scalar phase rotation and `InnerProductSpace.rclikeToReal`.

Sharpness is witnessed for every `1 ≤ n` by the `n`-dimensional nilpotent backward shift
`ContinuousLinearMap.nilpotentShiftCLM n` on `EuclideanSpace ℝ (Fin n)`, whose numerical radius
attains `Real.cos (Real.pi / (n + 1))` on the normalized discrete sine mode and whose symmetrization
attains `2 * Real.cos (Real.pi / (n + 1))`. The identity operator on `EuclideanSpace ℝ (Fin 1)`
separates the nilpotent hypothesis from general contractions.

## Main declarations

- `ContinuousLinearMap.zero_le_norm_sq_add_two_mul_sum_cos_inner_pow`: contraction trigonometric
  positivity for vectors annihilated by `T ^ n` on a real inner product space.
- `ContinuousLinearMap.inner_apply_self_le_cos_pi_div_of_pow_eq_zero`,
  `ContinuousLinearMap.abs_inner_apply_self_le_cos_pi_div_of_pow_eq_zero`,
  `ContinuousLinearMap.abs_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero`: real
  Haagerup–de la Harpe quadratic-form bounds for nilpotent operators.
- `ContinuousLinearMap.norm_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero`,
  `ContinuousLinearMap.numericalRadius_le_opNorm_mul_cos_pi_div_of_pow_eq_zero`,
  `ContinuousLinearMap.numericalRadius_le_cos_pi_div_of_pow_eq_zero`: `[RCLike 𝕜]` quadratic-form
  and numerical-radius inequalities.
- `ContinuousLinearMap.opNorm_add_adjoint_le_two_mul_cos_pi_div_of_pow_eq_zero`,
  `ContinuousLinearMap.opNorm_add_adjoint_le_two_sub_four_sin_sq_of_pow_eq_zero`: symmetrized
  operator-norm bounds for nilpotent contractions on complete Hilbert spaces.
- `ContinuousLinearMap.nilpotentShiftCLM`, `ContinuousLinearMap.nilpotentShiftCLM_pow_eq_zero`,
  `ContinuousLinearMap.opNorm_nilpotentShiftCLM_le_one`,
  `ContinuousLinearMap.exists_unit_inner_nilpotentShiftCLM_eq_cos`,
  `ContinuousLinearMap.numericalRadius_nilpotentShiftCLM`,
  `ContinuousLinearMap.opNorm_nilpotentShiftCLM_add_adjoint`,
  `ContinuousLinearMap.cos_pi_div_lt_numericalRadius_id_finOne`: sharpness and non-nilpotent
  separation witnesses.

## References

* Olaf Steinbach, Carolina Urzúa-Torres, Marco Zank, *Towards coercive boundary element methods
  for the wave equation*, arXiv:2106.01646 (2021) (source licensed under CC BY 4.0).
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Discrete Fejér Quadrature Helpers -/

section DiscreteFejerQuadrature

private lemma cos_pi_div_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < Real.pi / ((n : ℝ) + 1) := by positivity
    linarith [Real.pi_pos]
  · have hn3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 3 ≤ n + 1 by omega)
    have hdiv : Real.pi / ((n : ℝ) + 1) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hn3
    linarith [Real.pi_pos]

private lemma cos_pi_div_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < Real.pi / ((n : ℝ) + 1) := by positivity
    linarith [Real.pi_pos]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hn2

private noncomputable def fejerNode (n : ℕ) (r : Fin (n + 1)) : ℝ :=
  (2 * (r : ℝ) + 1) * (Real.pi / ((n : ℝ) + 1))

private noncomputable def fejerWeight (n : ℕ) (r : Fin (n + 1)) : ℝ :=
  (1 - Real.cos (fejerNode n r) / Real.cos (Real.pi / ((n : ℝ) + 1))) / ((n : ℝ) + 1)

private lemma cos_fejerNode_le_cos_alpha {n : ℕ} (hn : 2 ≤ n) (r : Fin (n + 1)) :
    Real.cos (fejerNode n r) ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  set α : ℝ := Real.pi / ((n : ℝ) + 1)
  have hα_pos : 0 < α := by positivity
  have hα_le_pi : α ≤ Real.pi := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    simpa [α] using div_le_self Real.pi_pos.le hn1
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r.val
  have hr_le : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have hnode_ge : α ≤ fejerNode n r := by
    rw [fejerNode]
    nlinarith
  have hnode_le : fejerNode n r ≤ 2 * Real.pi - α := by
    have hmul : (2 * ((n : ℝ) + 1)) * α = 2 * Real.pi := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp [α]; field_simp
    rw [fejerNode]
    nlinarith
  rcases le_or_gt (fejerNode n r) Real.pi with hle | hgt
  · exact Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, hα_le_pi⟩
      ⟨hα_pos.le.trans hnode_ge, hle⟩ hnode_ge
  · have href : Real.cos (fejerNode n r) = Real.cos (2 * Real.pi - fejerNode n r) := by
      rw [Real.cos_two_pi_sub]
    rw [href]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le, hα_le_pi⟩
      ⟨by linarith, by linarith⟩ (by linarith)

private lemma fejerWeight_nonneg {n : ℕ} (hn : 2 ≤ n) (r : Fin (n + 1)) :
    0 ≤ fejerWeight n r := by
  have hcos_pos : 0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := cos_pi_div_pos hn
  have hdiv_le : Real.cos (fejerNode n r) / Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ 1 :=
    (div_le_one hcos_pos).mpr (cos_fejerNode_le_cos_alpha hn r)
  rw [fejerWeight]
  exact div_nonneg (sub_nonneg.mpr hdiv_le) (by positivity)

private lemma sum_cos_mul_fejerNode {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∑ r : Fin (n + 1), Real.cos ((m : ℝ) * fejerNode n r) = 0 := by
  set α : ℝ := Real.pi / ((n : ℝ) + 1)
  set β : ℝ := (m : ℝ) * α
  have hβ_pos : 0 < β := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hβ_lt_pi : β < Real.pi := by
    have hmn_lt : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show m < n + 1 by omega)
    have hdiv : (m : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hmn_lt
    calc β = ((m : ℝ) / ((n : ℝ) + 1)) * Real.pi := by dsimp [β, α]; ring
      _ < 1 * Real.pi := mul_lt_mul_of_pos_right hdiv Real.pi_pos
      _ = Real.pi := one_mul _
  have hsin_ne : 2 * Real.sin β ≠ 0 := by
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt_pi
    linarith
  have htel :
      2 * Real.sin β * (∑ r : Fin (n + 1), Real.cos ((m : ℝ) * fejerNode n r)) = 0 := by
    simp only [fejerNode]
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun r : ℕ ↦ 2 * Real.sin β * Real.cos ((m : ℝ) * ((2 * (r : ℝ) + 1) * α)))]
    have hterm : ∀ r : ℕ,
        2 * Real.sin β * Real.cos ((m : ℝ) * ((2 * (r : ℝ) + 1) * α)) =
          Real.sin (2 * ((r + 1 : ℕ) : ℝ) * β) - Real.sin (2 * (r : ℝ) * β) := by
      intro r
      have h1 : 2 * ((r + 1 : ℕ) : ℝ) * β = (2 * (r : ℝ) + 1) * β + β := by push_cast; ring
      have h2 : 2 * (r : ℝ) * β = (2 * (r : ℝ) + 1) * β - β := by ring
      have h3 : (m : ℝ) * ((2 * (r : ℝ) + 1) * α) = (2 * (r : ℝ) + 1) * β := by
        dsimp [β]; ring
      rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun r : ℕ ↦ Real.sin (2 * (r : ℝ) * β)) (n + 1)]
    have hend : 2 * ((n + 1 : ℕ) : ℝ) * β = ((2 * m : ℕ) : ℝ) * Real.pi := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp [β, α]; push_cast; field_simp
    rw [hend, Real.sin_nat_mul_pi]
    simp
  exact (mul_eq_zero.mp htel).resolve_left hsin_ne

private lemma sum_fejerWeight {n : ℕ} (hn : 2 ≤ n) :
    ∑ r : Fin (n + 1), fejerWeight n r = 1 := by
  have h1 : ∑ r : Fin (n + 1), Real.cos (fejerNode n r) = 0 := by
    simpa using sum_cos_mul_fejerNode (n := n) (m := 1) le_rfl (by omega)
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp_rw [fejerWeight, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, h1]
  simp [hne]

private lemma sum_fejerWeight_mul_cos {n : ℕ} (hn : 2 ≤ n) :
    ∑ r : Fin (n + 1), fejerWeight n r * Real.cos (fejerNode n r) =
      -(1 / (2 * Real.cos (Real.pi / ((n : ℝ) + 1)))) := by
  set α : ℝ := Real.pi / ((n : ℝ) + 1)
  have h1 : ∑ r : Fin (n + 1), Real.cos (fejerNode n r) = 0 := by
    simpa using sum_cos_mul_fejerNode (n := n) (m := 1) le_rfl (by omega)
  have h2 : ∑ r : Fin (n + 1), Real.cos (2 * fejerNode n r) = 0 := by
    simpa using sum_cos_mul_fejerNode (n := n) (m := 2) (by omega) hn
  have hcos_ne : Real.cos α ≠ 0 := (cos_pi_div_pos hn).ne'
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ r : Fin (n + 1),
      fejerWeight n r * Real.cos (fejerNode n r) =
        (Real.cos (fejerNode n r) -
          (1 + Real.cos (2 * fejerNode n r)) / (2 * Real.cos α)) / ((n : ℝ) + 1) := by
    intro r
    have hsq : Real.cos (fejerNode n r) * Real.cos (fejerNode n r) =
        (1 + Real.cos (2 * fejerNode n r)) / 2 := by
      have h := Real.cos_two_mul (fejerNode n r)
      linarith [sq (Real.cos (fejerNode n r))]
    rw [fejerWeight, show Real.pi / ((n : ℝ) + 1) = α from rfl]
    field_simp [hcos_ne, hne]
    nlinarith [hsq]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, add_zero, zero_sub]
  field_simp [hcos_ne, hne]

private lemma sum_fejerWeight_mul_cos_mul {n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m) (hmn : m < n) :
    ∑ r : Fin (n + 1), fejerWeight n r * Real.cos ((m : ℝ) * fejerNode n r) = 0 := by
  set α : ℝ := Real.pi / ((n : ℝ) + 1)
  have hm0 : ∑ r : Fin (n + 1), Real.cos ((m : ℝ) * fejerNode n r) = 0 :=
    sum_cos_mul_fejerNode (by omega) (by omega)
  have hm_succ : ∑ r : Fin (n + 1), Real.cos (((m + 1 : ℕ) : ℝ) * fejerNode n r) = 0 :=
    sum_cos_mul_fejerNode (by omega) (by omega)
  have hm_pred : ∑ r : Fin (n + 1), Real.cos (((m - 1 : ℕ) : ℝ) * fejerNode n r) = 0 :=
    sum_cos_mul_fejerNode (by omega) (by omega)
  have hcos_ne : Real.cos α ≠ 0 := (cos_pi_div_pos hn).ne'
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ r : Fin (n + 1),
      fejerWeight n r * Real.cos ((m : ℝ) * fejerNode n r) =
        (Real.cos ((m : ℝ) * fejerNode n r) -
          (Real.cos (((m + 1 : ℕ) : ℝ) * fejerNode n r) +
            Real.cos (((m - 1 : ℕ) : ℝ) * fejerNode n r)) / (2 * Real.cos α)) /
          ((n : ℝ) + 1) := by
    intro r
    have hprod :
        2 * Real.cos (fejerNode n r) * Real.cos ((m : ℝ) * fejerNode n r) =
          Real.cos (((m + 1 : ℕ) : ℝ) * fejerNode n r) +
            Real.cos (((m - 1 : ℕ) : ℝ) * fejerNode n r) := by
      have hp : ((m + 1 : ℕ) : ℝ) * fejerNode n r =
          (m : ℝ) * fejerNode n r + fejerNode n r := by push_cast; ring
      have hq : ((m - 1 : ℕ) : ℝ) * fejerNode n r =
          (m : ℝ) * fejerNode n r - fejerNode n r := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [hp, hq, Real.cos_add, Real.cos_sub]
      ring
    rw [fejerWeight, show Real.pi / ((n : ℝ) + 1) = α from rfl, ← hprod]
    field_simp [hcos_ne, hne]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, hm0, hm_succ, hm_pred]
  simp

end DiscreteFejerQuadrature

/-! ### Real Contraction Trigonometric Inequality and Haagerup–de la Harpe Theorem -/

section RealNilpotent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Contraction trigonometric inequality for nilpotent vectors**: if `T : H →L[ℝ] H` satisfies
`‖T‖ ≤ 1`, `1 ≤ n`, and `(T ^ n) x = 0`, then for every real angle `θ`,
`0 ≤ ‖x‖ ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 n, Real.cos (k * θ) * ⟪x, (T ^ k) x⟫_ℝ`. -/
public theorem zero_le_norm_sq_add_two_mul_sum_cos_inner_pow {T : H →L[ℝ] H} {n : ℕ} {x : H}
    (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hx : (T ^ n) x = 0) (θ : ℝ) :
    0 ≤ ‖x‖ ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 n, Real.cos ((k : ℝ) * θ) * ⟪x, (T ^ k) x⟫_ℝ := by
  set c : H := ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ) • (T ^ k) x
  set s : H := ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * θ) • (T ^ k) x
  set a : H := ∑ k ∈ Finset.Ico 1 n, Real.cos ((k : ℝ) * θ) • (T ^ k) x
  set b : H := ∑ k ∈ Finset.Ico 1 n, Real.sin ((k : ℝ) * θ) • (T ^ k) x
  have hc_split : c = x + a := by
    dsimp [c, a]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp
  have hs_split : s = b := by
    dsimp [s, b]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp
  have hTc : T c = Real.cos θ • a + Real.sin θ • b := by
    have hmap : T c = ∑ k ∈ Finset.range n, Real.cos ((k : ℝ) * θ) • (T ^ (k + 1)) x := by
      dsimp [c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, pow_succ', mul_apply_eq_comp]
    have hdrop : T c = ∑ k ∈ Finset.range (n - 1), Real.cos ((k : ℝ) * θ) • (T ^ (k + 1)) x := by
      rw [hmap]
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega, hx, smul_zero, add_zero]
    have hshift :
        ∑ k ∈ Finset.range (n - 1), Real.cos ((k : ℝ) * θ) • (T ^ (k + 1)) x =
          ∑ j ∈ Finset.Ico 1 n, Real.cos (((j : ℝ) * θ) - θ) • (T ^ j) x := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : ((1 + k : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [harg, add_comm 1 k]
    rw [hdrop, hshift]
    dsimp [a, b]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.cos_sub, add_smul, smul_smul, smul_smul, mul_comm (Real.cos θ),
      mul_comm (Real.sin θ)]
  have hTs : T s = Real.cos θ • b - Real.sin θ • a := by
    have hmap : T s = ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) * θ) • (T ^ (k + 1)) x := by
      dsimp [s]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, pow_succ', mul_apply_eq_comp]
    have hdrop : T s = ∑ k ∈ Finset.range (n - 1), Real.sin ((k : ℝ) * θ) • (T ^ (k + 1)) x := by
      rw [hmap]
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ, show n - 1 + 1 = n by omega, hx, smul_zero, add_zero]
    have hshift :
        ∑ k ∈ Finset.range (n - 1), Real.sin ((k : ℝ) * θ) • (T ^ (k + 1)) x =
          ∑ j ∈ Finset.Ico 1 n, Real.sin (((j : ℝ) * θ) - θ) • (T ^ j) x := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : ((1 + k : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [harg, add_comm 1 k]
    rw [hdrop, hshift]
    dsimp [a, b]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sin_sub, sub_smul, smul_smul, smul_smul, mul_comm (Real.cos θ),
      mul_comm (Real.sin θ)]
  have hrot : ‖T c‖ ^ 2 + ‖T s‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hTc, hTs, norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm b a]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [hcs]
  have hT_le : ∀ v : H, ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v ↦ by
    have hv : ‖T v‖ ≤ ‖v‖ := (T.le_opNorm v).trans (by nlinarith [norm_nonneg v])
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  have ha_le_c : ‖a‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    have hsum : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖s‖ ^ 2 := by
      rw [← hrot]
      exact add_le_add (hT_le c) (hT_le s)
    rw [hs_split] at hsum
    linarith
  have hc_norm : ‖c‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, a⟫_ℝ + ‖a‖ ^ 2 := by
    rw [hc_split, norm_add_sq_real]
  have hinner_a : ⟪x, a⟫_ℝ = ∑ k ∈ Finset.Ico 1 n, Real.cos ((k : ℝ) * θ) * ⟪x, (T ^ k) x⟫_ℝ := by
    dsimp [a]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
  linarith [ha_le_c, hc_norm, hinner_a]

/-- **Real Haagerup–de la Harpe inequality (upper bound)**: if `T : H →L[ℝ] H` is a nilpotent
contraction (`‖T‖ ≤ 1`, `1 ≤ n`, `T ^ n = 0`), then for every `x : H`,
`⟪x, T x⟫_ℝ ≤ Real.cos (Real.pi / (n + 1)) * ‖x‖ ^ 2`. -/
public theorem inner_apply_self_le_cos_pi_div_of_pow_eq_zero {T : H →L[ℝ] H} {n : ℕ}
    (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hpow : T ^ n = 0) (x : H) :
    ⟪x, T x⟫_ℝ ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) * ‖x‖ ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [pow_one] at hpow
    rw [hpow, zero_apply, inner_zero_right]
    have hcos : Real.cos (Real.pi / ((1 : ℝ) + 1)) = 0 := by
      norm_num
    simp [hcos]
  · have hn2 : 2 ≤ n := by omega
    set α : ℝ := Real.pi / ((n : ℝ) + 1)
    have hcos_pos : 0 < Real.cos α := cos_pi_div_pos hn2
    have hpow_x : (T ^ n) x = 0 := by rw [hpow, zero_apply]
    have hweighted_nonneg :
        0 ≤ ∑ r : Fin (n + 1), fejerWeight n r *
          (‖x‖ ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 n,
            Real.cos ((k : ℝ) * fejerNode n r) * ⟪x, (T ^ k) x⟫_ℝ) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (fejerWeight_nonneg hn2 r)
        (zero_le_norm_sq_add_two_mul_sum_cos_inner_pow hT hn hpow_x (fejerNode n r))
    have hsum_eval :
        ∑ r : Fin (n + 1), fejerWeight n r *
          (‖x‖ ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 n,
            Real.cos ((k : ℝ) * fejerNode n r) * ⟪x, (T ^ k) x⟫_ℝ) =
          ‖x‖ ^ 2 - ⟪x, T x⟫_ℝ / Real.cos α := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_fejerWeight hn2, one_mul]
      have hdouble :
          ∑ r : Fin (n + 1), fejerWeight n r *
            (2 * ∑ k ∈ Finset.Ico 1 n, Real.cos ((k : ℝ) * fejerNode n r) * ⟪x, (T ^ k) x⟫_ℝ) =
            2 * ∑ k ∈ Finset.Ico 1 n,
              (∑ r : Fin (n + 1), fejerWeight n r * Real.cos ((k : ℝ) * fejerNode n r)) *
                ⟪x, (T ^ k) x⟫_ℝ := by
        calc
          ∑ r : Fin (n + 1), fejerWeight n r *
              (2 * ∑ k ∈ Finset.Ico 1 n, Real.cos ((k : ℝ) * fejerNode n r) * ⟪x, (T ^ k) x⟫_ℝ)
            = ∑ r : Fin (n + 1), ∑ k ∈ Finset.Ico 1 n,
                2 * ((fejerWeight n r * Real.cos ((k : ℝ) * fejerNode n r)) *
                  ⟪x, (T ^ k) x⟫_ℝ) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k ∈ Finset.Ico 1 n, ∑ r : Fin (n + 1),
                2 * ((fejerWeight n r * Real.cos ((k : ℝ) * fejerNode n r)) * ⟪x, (T ^ k) x⟫_ℝ) :=
              Finset.sum_comm
          _ = 2 * ∑ k ∈ Finset.Ico 1 n,
                (∑ r : Fin (n + 1), fejerWeight n r * Real.cos ((k : ℝ) * fejerNode n r)) *
                  ⟪x, (T ^ k) x⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hdouble, Finset.sum_eq_sum_Ico_succ_bot hn2]
      have htail :
          ∑ k ∈ Finset.Ico 2 n,
            (∑ r : Fin (n + 1), fejerWeight n r * Real.cos ((k : ℝ) * fejerNode n r)) *
              ⟪x, (T ^ k) x⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [sum_fejerWeight_mul_cos_mul hn2 hk.1 hk.2, zero_mul]
      rw [htail, add_zero]
      simp only [Nat.cast_one, one_mul, pow_one]
      rw [sum_fejerWeight_mul_cos hn2, show Real.pi / ((n : ℝ) + 1) = α from rfl]
      field_simp [hcos_pos.ne']
      ring
    rw [hsum_eval] at hweighted_nonneg
    have hdiv_le : ⟪x, T x⟫_ℝ / Real.cos α ≤ ‖x‖ ^ 2 := by linarith
    have hle := (div_le_iff₀ hcos_pos).mp hdiv_le
    linarith

/-- **Real Haagerup–de la Harpe inequality (absolute-value form)**: if `T : H →L[ℝ] H` satisfies
`‖T‖ ≤ 1`, `1 ≤ n`, and `T ^ n = 0`, then for every `x : H`,
`|⟪x, T x⟫_ℝ| ≤ Real.cos (Real.pi / (n + 1)) * ‖x‖ ^ 2`. -/
public theorem abs_inner_apply_self_le_cos_pi_div_of_pow_eq_zero {T : H →L[ℝ] H} {n : ℕ}
    (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hpow : T ^ n = 0) (x : H) :
    |⟪x, T x⟫_ℝ| ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) * ‖x‖ ^ 2 := by
  refine abs_le.mpr ⟨?_, inner_apply_self_le_cos_pi_div_of_pow_eq_zero hT hn hpow x⟩
  have hneg_norm : ‖-T‖ ≤ 1 := by simpa using hT
  have hneg_pow : (-T) ^ n = 0 := by rw [neg_pow, hpow, mul_zero]
  have hneg := inner_apply_self_le_cos_pi_div_of_pow_eq_zero hneg_norm hn hneg_pow x
  rw [neg_apply, inner_neg_right] at hneg
  linarith

/-- **Real Haagerup–de la Harpe inequality (arbitrary operator norm)**: if `T : H →L[ℝ] H`
satisfies `1 ≤ n` and `T ^ n = 0`, then for every `x : H`,
`|⟪x, T x⟫_ℝ| ≤ ‖T‖ * Real.cos (Real.pi / (n + 1)) * ‖x‖ ^ 2`. -/
public theorem abs_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero
    {T : H →L[ℝ] H} {n : ℕ} (hn : 1 ≤ n) (hpow : T ^ n = 0) (x : H) :
    |⟪x, T x⟫_ℝ| ≤ ‖T‖ * Real.cos (Real.pi / ((n : ℝ) + 1)) * ‖x‖ ^ 2 := by
  by_cases hT0 : T = 0
  · simp [hT0]
  · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    set S : H →L[ℝ] H := ‖T‖⁻¹ • T
    have hS_norm : ‖S‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hS_pow : S ^ n = 0 := by
      rw [smul_pow, hpow, smul_zero]
    have hS := abs_inner_apply_self_le_cos_pi_div_of_pow_eq_zero hS_norm hn hS_pow x
    rw [smul_apply, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hS
    have hmul := mul_le_mul_of_nonneg_left hS hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    linarith

end RealNilpotent

/-! ### `RCLike` Numerical Radius and Symmetrized Operator-Norm Bounds -/

section RCLikeNilpotent

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Haagerup–de la Harpe quadratic-form inequality over `ℝ` or `ℂ`**: if `T : H →L[𝕜] H`
satisfies `1 ≤ n` and `T ^ n = 0`, then for every `x : H`,
`‖⟪x, T x⟫_𝕜‖ ≤ ‖T‖ * Real.cos (Real.pi / (n + 1)) * ‖x‖ ^ 2`. -/
public theorem norm_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero
    {T : H →L[𝕜] H} {n : ℕ} (hn : 1 ≤ n) (hpow : T ^ n = 0) (x : H) :
    ‖⟪x, T x⟫_𝕜‖ ≤ ‖T‖ * Real.cos (Real.pi / ((n : ℝ) + 1)) * ‖x‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  obtain ⟨ω, hω_norm, hω_mul⟩ := RCLike.exists_norm_eq_mul_self ⟪x, T x⟫_𝕜
  set S : H →L[𝕜] H := ω • T
  have hS_norm : ‖S.restrictScalars ℝ‖ = ‖T‖ := by
    rw [norm_restrictScalars, norm_smul, hω_norm, one_mul]
  have hpow_rs : ∀ k : ℕ, (S.restrictScalars ℝ) ^ k = (S ^ k).restrictScalars ℝ := by
    intro k
    induction k with
    | zero =>
      ext y
      simp
    | succ k ih =>
      ext y
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      rfl
  have hS_pow : (S.restrictScalars ℝ) ^ n = 0 := by
    rw [hpow_rs, smul_pow, hpow, smul_zero]
    ext y
    simp
  have hreal := abs_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero
    (T := S.restrictScalars ℝ) hn hS_pow x
  have hinner : ⟪x, (S.restrictScalars ℝ) x⟫_ℝ = ‖⟪x, T x⟫_𝕜‖ := by
    change RCLike.re ⟪x, (ω • T) x⟫_𝕜 = ‖⟪x, T x⟫_𝕜‖
    rw [smul_apply, inner_smul_right, ← hω_mul, RCLike.ofReal_re]
  rw [hinner, abs_of_nonneg (norm_nonneg _), hS_norm] at hreal
  exact hreal

/-- **Haagerup–de la Harpe numerical radius inequality (arbitrary operator norm)**: if
`T : H →L[𝕜] H` satisfies `1 ≤ n` and `T ^ n = 0`, then
`T.numericalRadius ≤ ‖T‖ * Real.cos (Real.pi / (n + 1))`. -/
public theorem numericalRadius_le_opNorm_mul_cos_pi_div_of_pow_eq_zero {T : H →L[𝕜] H} {n : ℕ}
    (hn : 1 ≤ n) (hpow : T ^ n = 0) :
    T.numericalRadius ≤ ‖T‖ * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  rw [numericalRadius_le_iff (mul_nonneg (norm_nonneg T) (cos_pi_div_nonneg hn))]
  intro x hx
  simpa [hx] using norm_inner_apply_self_le_opNorm_mul_cos_pi_div_of_pow_eq_zero hn hpow x

/-- **Haagerup–de la Harpe numerical radius inequality for nilpotent contractions**: if
`T : H →L[𝕜] H` satisfies `‖T‖ ≤ 1`, `1 ≤ n`, and `T ^ n = 0`, then
`T.numericalRadius ≤ Real.cos (Real.pi / (n + 1))`. -/
public theorem numericalRadius_le_cos_pi_div_of_pow_eq_zero {T : H →L[𝕜] H} {n : ℕ}
    (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hpow : T ^ n = 0) :
    T.numericalRadius ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  calc T.numericalRadius
      ≤ ‖T‖ * Real.cos (Real.pi / ((n : ℝ) + 1)) :=
        numericalRadius_le_opNorm_mul_cos_pi_div_of_pow_eq_zero hn hpow
    _ ≤ 1 * Real.cos (Real.pi / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hT (cos_pi_div_nonneg hn)
    _ = Real.cos (Real.pi / ((n : ℝ) + 1)) := one_mul _

/-- **Symmetrized operator-norm bound for nilpotent contractions**: on a complete real or complex
Hilbert space, if `T : H →L[𝕜] H` satisfies `‖T‖ ≤ 1`, `1 ≤ n`, and `T ^ n = 0`, then
`‖T + T.adjoint‖ ≤ 2 * Real.cos (Real.pi / (n + 1))`. -/
public theorem opNorm_add_adjoint_le_two_mul_cos_pi_div_of_pow_eq_zero [CompleteSpace H]
    {T : H →L[𝕜] H} {n : ℕ} (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hpow : T ^ n = 0) :
    ‖T + T.adjoint‖ ≤ 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hsymm : (T + T.adjoint).IsSymmetric := by
    intro x y
    simp only [coe_coe, add_apply, inner_add_left, inner_add_right, adjoint_inner_left,
      adjoint_inner_right, add_comm]
  rw [← numericalRadius_eq_opNorm_of_isSymmetric hsymm]
  have htri : (T + T.adjoint).numericalRadius ≤ 2 * T.numericalRadius := by
    have h1 := numericalRadius_add_le T T.adjoint
    rw [numericalRadius_adjoint] at h1
    linarith
  have hrad := numericalRadius_le_cos_pi_div_of_pow_eq_zero hT hn hpow
  linarith

/-- **Sine-squared form of the symmetrized operator-norm bound**: on a complete real or complex
Hilbert space, if `T : H →L[𝕜] H` satisfies `‖T‖ ≤ 1`, `1 ≤ n`, and `T ^ n = 0`, then
`‖T + T.adjoint‖ ≤ 2 - 4 * Real.sin (Real.pi / (2 * (n + 1))) ^ 2`. -/
public theorem opNorm_add_adjoint_le_two_sub_four_sin_sq_of_pow_eq_zero [CompleteSpace H]
    {T : H →L[𝕜] H} {n : ℕ} (hT : ‖T‖ ≤ 1) (hn : 1 ≤ n) (hpow : T ^ n = 0) :
    ‖T + T.adjoint‖ ≤ 2 - 4 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  have hcos : 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) =
      2 - 4 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
    set u : ℝ := Real.pi / (2 * ((n : ℝ) + 1))
    have harg : Real.pi / ((n : ℝ) + 1) = 2 * u := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp [u]
      field_simp [hne]
    rw [harg, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq u]
  rw [← hcos]
  exact opNorm_add_adjoint_le_two_mul_cos_pi_div_of_pow_eq_zero hT hn hpow

end RCLikeNilpotent

/-! ### Sharpness Witnesses: Nilpotent Backward Shift and Non-Nilpotent Separation -/

section SharpnessWitness

/-- The `n`-dimensional nilpotent backward shift on `EuclideanSpace ℝ (Fin n)`, mapping
coordinate `i` to `x (i + 1)` when `i + 1 < n` and to `0` otherwise. -/
@[expose] public noncomputable def nilpotentShiftCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦
        if h : i.val + 1 < n then x.ofLp ⟨i.val + 1, h⟩ else 0)
      map_add' := fun x y ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

@[simp] public theorem nilpotentShiftCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (nilpotentShiftCLM n x).ofLp i = if h : i.val + 1 < n then x.ofLp ⟨i.val + 1, h⟩ else 0 := rfl

private lemma nilpotentShiftCLM_pow_apply (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((nilpotentShiftCLM n ^ k) x).ofLp i =
        if h : i.val + k < n then x.ofLp ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero =>
    simp [i.isLt]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, nilpotentShiftCLM_apply]
    split_ifs with h1 h2
    · rw [ih ⟨i.val + 1, h1⟩]
      have h2' : i.val + 1 + k < n := by omega
      simp only [h2', ↓reduceDIte]
      have heq : (⟨i.val + 1 + k, h2'⟩ : Fin n) = ⟨i.val + (k + 1), h2⟩ := by
        ext
        dsimp
        omega
      rw [heq]
    · rw [ih ⟨i.val + 1, h1⟩]
      have h2' : ¬ (i.val + 1 + k < n) := by omega
      simp only [h2', ↓reduceDIte]
    · omega
    · rfl

/-- The `n`-dimensional nilpotent backward shift satisfies `(nilpotentShiftCLM n) ^ n = 0`. -/
public theorem nilpotentShiftCLM_pow_eq_zero (n : ℕ) : (nilpotentShiftCLM n) ^ n = 0 := by
  ext x i
  rw [nilpotentShiftCLM_pow_apply]
  have hnot : ¬ (i.val + n < n) := by omega
  simp [hnot]

/-- The `n`-dimensional nilpotent backward shift is a contraction: `‖nilpotentShiftCLM n‖ ≤ 1`. -/
public theorem opNorm_nilpotentShiftCLM_le_one (n : ℕ) : ‖nilpotentShiftCLM n‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  cases n with
  | zero =>
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  | succ m =>
    have hsq : ‖nilpotentShiftCLM (m + 1) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hlast : ‖(nilpotentShiftCLM (m + 1) x).ofLp (Fin.last m)‖ ^ 2 = 0 := by
        rw [nilpotentShiftCLM_apply]
        simp
      have hbody :
          ∑ i : Fin m, ‖(nilpotentShiftCLM (m + 1) x).ofLp i.castSucc‖ ^ 2 =
            ∑ i : Fin m, ‖x.ofLp i.succ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [nilpotentShiftCLM_apply]
        have hi : i.castSucc.val + 1 < m + 1 := by
          simp only [Fin.val_castSucc]
          omega
        simp only [hi, ↓reduceDIte]
        have heq : (⟨i.castSucc.val + 1, hi⟩ : Fin (m + 1)) = i.succ := by
          ext
          simp [Fin.val_castSucc, Fin.val_succ]
        rw [heq]
      rw [hlast, add_zero, hbody]
      linarith [sq_nonneg ‖x.ofLp 0‖]
    nlinarith [norm_nonneg (nilpotentShiftCLM (m + 1) x), norm_nonneg x]

/-- For every `1 ≤ n`, there exists a unit vector `x : EuclideanSpace ℝ (Fin n)` (the normalized
discrete sine mode) attaining `⟪x, nilpotentShiftCLM n x⟫_ℝ = Real.cos (Real.pi / (n + 1))`. -/
public theorem exists_unit_inner_nilpotentShiftCLM_eq_cos {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ⟪x, nilpotentShiftCLM n x⟫_ℝ = Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  cases n with
  | zero => omega
  | succ m =>
    set α : ℝ := Real.pi / (((m + 1 : ℕ) : ℝ) + 1)
    set v : EuclideanSpace ℝ (Fin (m + 1)) :=
      WithLp.toLp 2 (fun i : Fin (m + 1) ↦ Real.sin (((i.val + 1 : ℕ) : ℝ) * α))
    have hα_pos : 0 < α := by positivity
    have hα_lt_pi : α < Real.pi := by
      have h2 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; linarith
      exact div_lt_self Real.pi_pos h2
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v.ofLp 0 = 0 := by rw [hv0]; rfl
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
      have hval : v.ofLp 0 = Real.sin α := by simp [v]
      linarith
    have hinner_eq : ⟪v, nilpotentShiftCLM (m + 1) v⟫_ℝ =
        ∑ i : Fin m, v.ofLp i.succ * v.ofLp i.castSucc := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
      have hlast :
          (nilpotentShiftCLM (m + 1) v).ofLp (Fin.last m) * star (v.ofLp (Fin.last m)) = 0 := by
        rw [nilpotentShiftCLM_apply]; simp
      simp only [star_trivial] at hlast ⊢
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nilpotentShiftCLM_apply]
      have hi : i.castSucc.val + 1 < m + 1 := by
        simp only [Fin.val_castSucc]; omega
      simp only [hi, ↓reduceDIte]
      have heq : (⟨i.castSucc.val + 1, hi⟩ : Fin (m + 1)) = i.succ := by
        ext
        simp [Fin.val_castSucc, Fin.val_succ]
      rw [heq]
    have hquad : 2 * Real.cos α * ‖v‖ ^ 2 = 2 * ⟪v, nilpotentShiftCLM (m + 1) v⟫_ℝ := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hstep : ∀ k : Fin (m + 1),
          2 * Real.cos α * ‖v.ofLp k‖ ^ 2 =
            v.ofLp k * Real.sin (((k.val + 2 : ℕ) : ℝ) * α) +
              v.ofLp k * Real.sin ((k.val : ℝ) * α) := by
        intro k
        have htrig :
            2 * Real.cos α * Real.sin (((k.val + 1 : ℕ) : ℝ) * α) =
              Real.sin (((k.val + 2 : ℕ) : ℝ) * α) + Real.sin ((k.val : ℝ) * α) := by
          have ha : ((k.val + 2 : ℕ) : ℝ) * α = ((k.val + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
          have hb : (k.val : ℝ) * α = ((k.val + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]
          ring
        rw [Real.norm_eq_abs, sq_abs]
        have hvk : v.ofLp k = Real.sin (((k.val + 1 : ℕ) : ℝ) * α) := rfl
        rw [sq, ← mul_assoc, mul_comm (2 * Real.cos α) (v.ofLp k), mul_assoc, hvk, htrig]
        ring
      simp_rw [hstep, Finset.sum_add_distrib]
      have hfirst :
          ∑ k : Fin (m + 1), v.ofLp k * Real.sin (((k.val + 2 : ℕ) : ℝ) * α) =
            ∑ i : Fin m, v.ofLp i.succ * v.ofLp i.castSucc := by
        rw [Fin.sum_univ_castSucc]
        have hlast : Real.sin ((((Fin.last m).val + 2 : ℕ) : ℝ) * α) = 0 := by
          have hpi : (((Fin.last m).val + 2 : ℕ) : ℝ) * α = Real.pi := by
            have hne : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
            simp only [Fin.val_last, α]
            push_cast
            field_simp [hne]
            ring
          rw [hpi, Real.sin_pi]
        rw [hlast, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvi : v.ofLp i.succ = Real.sin (((i.castSucc.val + 2 : ℕ) : ℝ) * α) := by
          simp [v, Fin.val_castSucc, Fin.val_succ, add_assoc]
        rw [hvi, mul_comm]
      have hsecond :
          ∑ k : Fin (m + 1), v.ofLp k * Real.sin ((k.val : ℝ) * α) =
            ∑ i : Fin m, v.ofLp i.succ * v.ofLp i.castSucc := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvi : v.ofLp i.castSucc = Real.sin (((i.succ.val : ℕ) : ℝ) * α) := by
          simp [v, Fin.val_castSucc, Fin.val_succ]
        rw [hvi]
      rw [hfirst, hsecond, hinner_eq]
      ring
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
        inv_mul_cancel₀ hv_norm_pos.ne']
    · rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hinner_v : ⟪v, nilpotentShiftCLM (m + 1) v⟫_ℝ = Real.cos α * ‖v‖ ^ 2 := by linarith
      rw [hinner_v]
      field_simp [hv_norm_pos.ne']

/-- Exact numerical radius of the `n`-dimensional nilpotent backward shift (`1 ≤ n`):
`(nilpotentShiftCLM n).numericalRadius = Real.cos (Real.pi / (n + 1))`. -/
public theorem numericalRadius_nilpotentShiftCLM {n : ℕ} (hn : 1 ≤ n) :
    (nilpotentShiftCLM n).numericalRadius = Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine le_antisymm
    (numericalRadius_le_cos_pi_div_of_pow_eq_zero
      (opNorm_nilpotentShiftCLM_le_one n) hn (nilpotentShiftCLM_pow_eq_zero n)) ?_
  obtain ⟨x, hx, hinner⟩ := exists_unit_inner_nilpotentShiftCLM_eq_cos hn
  have hbound := (nilpotentShiftCLM n).norm_inner_apply_self_le_numericalRadius x
  rw [hx, one_pow, mul_one, hinner, Real.norm_eq_abs,
    abs_of_nonneg (cos_pi_div_nonneg hn)] at hbound
  exact hbound

/-- Exact symmetrized operator norm of the `n`-dimensional nilpotent backward shift (`1 ≤ n`):
`‖nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint‖ = 2 * Real.cos (Real.pi / (n + 1))`. -/
public theorem opNorm_nilpotentShiftCLM_add_adjoint {n : ℕ} (hn : 1 ≤ n) :
    ‖nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint‖ =
      2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine le_antisymm
    (opNorm_add_adjoint_le_two_mul_cos_pi_div_of_pow_eq_zero
      (opNorm_nilpotentShiftCLM_le_one n) hn (nilpotentShiftCLM_pow_eq_zero n)) ?_
  obtain ⟨x, hx, hinner⟩ := exists_unit_inner_nilpotentShiftCLM_eq_cos hn
  have hval : ⟪x, (nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint) x⟫_ℝ =
      2 * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rw [add_apply, inner_add_right, adjoint_inner_right,
      real_inner_comm x (nilpotentShiftCLM n x), hinner]
    ring
  have hle1 : ‖⟪x, (nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint) x⟫_ℝ‖ ≤
      ‖x‖ * ‖(nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint) x‖ :=
    norm_inner_le_norm x _
  have hle2 : ‖(nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint) x‖ ≤
      ‖nilpotentShiftCLM n + (nilpotentShiftCLM n).adjoint‖ * ‖x‖ :=
    le_opNorm _ x
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (cos_pi_div_nonneg hn)),
    hx, one_mul] at hle1
  rw [hx, mul_one] at hle2
  exact hle1.trans hle2

/-- Non-nilpotent sharpness witness: on `EuclideanSpace ℝ (Fin 1)`, the identity contraction has
numerical radius `1`, which strictly exceeds `Real.cos (Real.pi / (n + 1))` for every `n : ℕ`. -/
public theorem cos_pi_div_lt_numericalRadius_id_finOne (n : ℕ) :
    Real.cos (Real.pi / ((n : ℝ) + 1)) <
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).numericalRadius := by
  rw [numericalRadius_id]
  have hpos : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
  have hle : Real.pi / ((n : ℝ) + 1) ≤ Real.pi := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact div_le_self Real.pi_pos.le h1
  have hlt : Real.cos (Real.pi / ((n : ℝ) + 1)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
  simpa using hlt

end SharpnessWitness

end ContinuousLinearMap
