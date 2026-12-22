module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Infinite-Dimensional Hilbert-Space Discrete Lyapunov / Stein Operator

This module develops operator-theoretic stability, discrete Lyapunov (Stein) operator inversion,
and positive-product resolvent bounds on an arbitrary complete Hilbert space `H` over `RCLike 𝕜`:

1. **Gelfand radius and complexification**:
   `ContinuousLinearMap.spectralRadius_complexifyL2_eq_gelfandRadius`.
2. **Stability constant $\tau(L, \rho)$ and Duhamel perturbation bounds**:
   `ContinuousLinearMap.stabilityConst`, its finiteness for $\rho > r(L)$, monotonicity,
   equivalence with uniform exponential power bounds, the Duhamel telescoping expansion
   `ContinuousLinearMap.pow_add_eq_duhamel`, and the perturbation estimates
   `ContinuousLinearMap.norm_pow_add_le_stabilityConst`,
   `ContinuousLinearMap.stabilityConst_add_le`,
   `ContinuousLinearMap.gelfandRadius_add_le`, and
   `ContinuousLinearMap.stabilityConst_add_midpoint_le`.
3. **Hilbert-space discrete Lyapunov / Stein operator and sharp inverse norm bound**:
   `ContinuousLinearMap.steinConjOp`, `ContinuousLinearMap.steinOp`, and
   `ContinuousLinearMap.steinInv`, with Neumann-series invertibility for $r(L) < 1$, preservation
   of self-adjointness and Loewner nonnegativity, and the sharp norm estimate
   `ContinuousLinearMap.norm_steinInv_le`
   ($\|\mathcal{T}_L^{-1}\| \le \tau(L, \rho)^2 / (1 - \rho^2)$).
4. **Positive-product resolvent bounds**:
   For nonnegative bounded operators $M, N \ge 0$, invertibility of $I + MN$, symmetry and Loewner
   domination $0 \le N(I + MN)^{-1} \le N$, operator norm bounds
   $\|N(I + MN)^{-1}\| \le \|N\|$ and $\|(I + NM)^{-1}N\| \le \|N\|$, and coercive resolvent
   bounds $\|(I + NM)^{-1}\| \le \sqrt{\|M\| / c}$ whenever $cI \le M$ with $c > 0$.
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
   Non-normal Jordan-type contraction with $\|L\| > 1$ and $r(L) = 1/2$, sharpness at $L = I$, and
   non-commuting positive operators witnessing $0 \le N(I + MN)^{-1} \le N$.

## Main declarations

- `ContinuousLinearMap.spectralRadius_complexifyL2_eq_gelfandRadius`.
- `ContinuousLinearMap.stabilityConst`, `ContinuousLinearMap.stabilityConst_def`,
  `ContinuousLinearMap.stabilityConst_nonneg`,
  `ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt`,
  `ContinuousLinearMap.one_le_stabilityConst`,
  `ContinuousLinearMap.norm_pow_le_stabilityConst_mul_pow`,
  `ContinuousLinearMap.stabilityConst_le_iff`,
  `ContinuousLinearMap.stabilityConst_eq_one_of_norm_le`,
  `ContinuousLinearMap.stabilityConst_antitone`,
  `ContinuousLinearMap.pow_add_eq_duhamel`,
  `ContinuousLinearMap.norm_pow_add_le_stabilityConst`,
  `ContinuousLinearMap.stabilityConst_add_le`,
  `ContinuousLinearMap.gelfandRadius_add_le`,
  `ContinuousLinearMap.stabilityConst_add_midpoint_le`.
- `ContinuousLinearMap.steinConjOp`, `ContinuousLinearMap.steinConjOp_def`,
  `ContinuousLinearMap.steinConjOp_apply`, `ContinuousLinearMap.norm_steinConjOp_le`,
  `ContinuousLinearMap.steinConjOp_pow_apply`, `ContinuousLinearMap.norm_steinConjOp_pow_le`,
  `ContinuousLinearMap.gelfandRadius_steinConjOp_le`,
  `ContinuousLinearMap.isSelfAdjoint_steinConjOp`,
  `ContinuousLinearMap.steinOp`, `ContinuousLinearMap.steinOp_def`,
  `ContinuousLinearMap.steinOp_apply`, `ContinuousLinearMap.isSelfAdjoint_steinOp`,
  `ContinuousLinearMap.steinInv`, `ContinuousLinearMap.steinInv_def`.
- `ContinuousLinearMap.summable_norm_steinConjOp_pow`,
  `ContinuousLinearMap.steinOp_comp_steinInv`, `ContinuousLinearMap.steinInv_comp_steinOp`,
  `ContinuousLinearMap.isUnit_steinOp`, `ContinuousLinearMap.ringInverse_steinOp`,
  `ContinuousLinearMap.steinInv_apply_eq_tsum`, `ContinuousLinearMap.isSelfAdjoint_steinInv`,
  `ContinuousLinearMap.nonneg_steinInv`, `ContinuousLinearMap.norm_steinInv_le`,
  `ContinuousLinearMap.norm_steinInv_le_of_gelfandRadius_lt`.
- `ContinuousLinearMap.isUnit_one_add_comp_of_nonneg`,
  `ContinuousLinearMap.comp_ringInverse_one_add_comp_eq`,
  `ContinuousLinearMap.isSelfAdjoint_comp_ringInverse_one_add_comp`,
  `ContinuousLinearMap.nonneg_comp_ringInverse_one_add_comp`,
  `ContinuousLinearMap.comp_ringInverse_one_add_comp_le`,
  `ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_le`,
  `ContinuousLinearMap.norm_comp_ringInverse_one_add_comp_right_le`,
  `ContinuousLinearMap.norm_ringInverse_one_add_comp_comp_le`,
  `ContinuousLinearMap.norm_ringInverse_one_add_comp_le_sqrt`,
  `ContinuousLinearMap.norm_ringInverse_one_add_comp_left_le_sqrt`,
  `ContinuousLinearMap.norm_ringInverse_one_add_comp_le_two_mul`.
- `ContinuousLinearMap.jordanHalfFinTwo`, `ContinuousLinearMap.jordanHalfFinTwo_apply`,
  `ContinuousLinearMap.psdRankOneDiagFinTwo`, `ContinuousLinearMap.psdRankOneDiagFinTwo_apply`,
  `ContinuousLinearMap.witness_jordan_steinOp_finTwo`,
  `ContinuousLinearMap.witness_identity_steinOp_not_isUnit_finTwo`,
  `ContinuousLinearMap.witness_noncommuting_positive_resolvent_finTwo`.

## References

* Edoardo Caldarelli, Antoine Chatalic, Adrià Colomé, Cesare Molinari, Carlos Ocampo-Martinez,
  et al., *Linear quadratic control of nonlinear systems with Koopman operator learning and the
  Nyström method*, arXiv:2403.02811 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

/-! ### Spectral Radius, Gelfand Radius, and Complexification -/

section GelfandRadius

/-- On a real Hilbert space, the complex spectral radius of the `L²` complexification
`L.complexifyL2` equals `ENNReal.ofReal (gelfandRadius L)`. -/
theorem spectralRadius_complexifyL2_eq_gelfandRadius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] E) :
    spectralRadius ℂ L.complexifyL2 = ENNReal.ofReal (gelfandRadius L) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  congr 1
  have hpow : ∀ k : ℕ, ‖L.complexifyL2 ^ k‖ = ‖L ^ k‖ := fun k ↦ by
    have hmap : L.complexifyL2 ^ k = (L ^ k).complexifyL2 := by
      simpa only [complexifyL2StarAlgHom_apply] using (map_pow (complexifyL2StarAlgHom E) L k).symm
    rw [hmap, norm_complexifyL2]
  exact gelfandRadius_eq_of_norm_pow_eq hpow

end GelfandRadius

/-! ### Stability Constant and Duhamel Perturbation Bounds -/

section StabilityConstant

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The discrete-time stability constant $\tau(L, \rho) = \sup_{k \in \mathbb{N}} \|L^k\| / \rho^k$
quantifying transient growth of powers of `L` relative to the geometric rate `ρ`. -/
def stabilityConst (L : H →L[𝕜] H) (ρ : ℝ) : ℝ :=
  ⨆ k : ℕ, ‖L ^ k‖ / ρ ^ k

/-- Definitional unfolding of `ContinuousLinearMap.stabilityConst`. -/
theorem stabilityConst_def (L : H →L[𝕜] H) (ρ : ℝ) :
    L.stabilityConst ρ = ⨆ k : ℕ, ‖L ^ k‖ / ρ ^ k := by rw [stabilityConst]

/-- The stability constant `L.stabilityConst ρ` is nonnegative whenever `0 ≤ ρ`. -/
theorem stabilityConst_nonneg (L : H →L[𝕜] H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ L.stabilityConst ρ := by
  rw [stabilityConst_def]
  exact Real.iSup_nonneg fun k ↦ div_nonneg (norm_nonneg _) (pow_nonneg hρ k)

/-- If `gelfandRadius L < ρ`, then the sequence `k ↦ ‖L ^ k‖ / ρ ^ k` is bounded above. -/
theorem bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt (L : H →L[𝕜] H) {ρ : ℝ}
    (hρ : gelfandRadius L < ρ) :
    BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k) := by
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hρ
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L hρ
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (div_le_iff₀ (pow_pos hρ0 k)).mpr (hC k)

/-- On a nontrivial normed space, whenever `k ↦ ‖L ^ k‖ / ρ ^ k` is bounded above, the stability
constant is at least `1` (attained at `k = 0`). -/
theorem one_le_stabilityConst [Nontrivial H] (L : H →L[𝕜] H) {ρ : ℝ}
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k)) :
    1 ≤ L.stabilityConst ρ := by
  rw [stabilityConst_def]
  have h0 : (1 : ℝ) = ‖L ^ 0‖ / ρ ^ 0 := by simp
  rw [h0]
  exact le_ciSup hBdd 0

/-- Uniform power bound from the stability constant: `‖L ^ k‖ ≤ L.stabilityConst ρ * ρ ^ k`. -/
theorem norm_pow_le_stabilityConst_mul_pow (L : H →L[𝕜] H) {ρ : ℝ} (hρ : 0 < ρ)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k)) (k : ℕ) :
    ‖L ^ k‖ ≤ L.stabilityConst ρ * ρ ^ k := by
  rw [stabilityConst_def]
  exact (div_le_iff₀ (pow_pos hρ k)).mp (le_ciSup hBdd k)

/-- Characterization of upper bounds on `L.stabilityConst ρ` as uniform geometric power bounds. -/
theorem stabilityConst_le_iff (L : H →L[𝕜] H) {ρ C : ℝ} (hρ : 0 < ρ)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k)) :
    L.stabilityConst ρ ≤ C ↔ ∀ k : ℕ, ‖L ^ k‖ ≤ C * ρ ^ k := by
  refine ⟨fun h k ↦ (norm_pow_le_stabilityConst_mul_pow L hρ hBdd k).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg hρ.le k)), fun h ↦ ?_⟩
  rw [stabilityConst_def]
  exact ciSup_le fun k ↦ (div_le_iff₀ (pow_pos hρ k)).mpr (h k)

/-- On a nontrivial normed space, if `‖L‖ ≤ ρ` with `0 < ρ`, then `L.stabilityConst ρ = 1`. -/
theorem stabilityConst_eq_one_of_norm_le [Nontrivial H] (L : H →L[𝕜] H) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : ‖L‖ ≤ ρ) : L.stabilityConst ρ = 1 := by
  have hpow : ∀ k : ℕ, ‖L ^ k‖ ≤ 1 * ρ ^ k := fun k ↦ by
    rw [one_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (norm_pow_le' L (Nat.pos_of_ne_zero hk)).trans
        (pow_le_pow_left₀ (norm_nonneg L) hL k)
  have hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (div_le_iff₀ (pow_pos hρ k)).mpr (hpow k)
  exact le_antisymm ((stabilityConst_le_iff L hρ hBdd).mpr hpow)
    (one_le_stabilityConst L hBdd)

/-- The stability constant `ρ ↦ L.stabilityConst ρ` is antitone on `(0, ∞)`. -/
theorem stabilityConst_antitone (L : H →L[𝕜] H) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ₁ ^ k)) :
    L.stabilityConst ρ₂ ≤ L.stabilityConst ρ₁ := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ
  rw [stabilityConst_def, stabilityConst_def]
  refine ciSup_le fun k ↦ ?_
  calc ‖L ^ k‖ / ρ₂ ^ k
      ≤ ‖L ^ k‖ / ρ₁ ^ k :=
        div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hρ₁ k)
          (pow_le_pow_left₀ hρ₁.le hρ k)
    _ ≤ ⨆ j : ℕ, ‖L ^ j‖ / ρ₁ ^ j := le_ciSup hBdd k

/-- Duhamel telescoping expansion for powers of a perturbed bounded operator `M + Δ`. -/
theorem pow_add_eq_duhamel (M Δ : H →L[𝕜] H) (k : ℕ) :
    (M + Δ) ^ k = M ^ k + ∑ i ∈ Finset.range k, (M ^ (k - 1 - i)) ∘L Δ ∘L (M + Δ) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', add_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    have hlast : (1 : H →L[𝕜] H) ∘L Δ ∘L (M + Δ) ^ k = Δ * (M + Δ) ^ k := by
      rw [← mul_def, one_mul, ← mul_def]
    have hsum : ∑ i ∈ Finset.range k, M * ((M ^ (k - 1 - i)) ∘L Δ ∘L (M + Δ) ^ i) =
        ∑ i ∈ Finset.range k, (M ^ (k - i)) ∘L Δ ∘L (M + Δ) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - 1 - i + 1 = k - i := by omega
      calc M * ((M ^ (k - 1 - i)) ∘L Δ ∘L (M + Δ) ^ i)
          = (M * M ^ (k - 1 - i)) ∘L Δ ∘L (M + Δ) ^ i := by
              simp only [mul_def, comp_assoc]
        _ = (M ^ (k - 1 - i + 1)) ∘L Δ ∘L (M + Δ) ^ i := by rw [← pow_succ']
        _ = (M ^ (k - i)) ∘L Δ ∘L (M + Δ) ^ i := by rw [hexp]
    rw [hlast]
    calc (M + Δ) * (M + Δ) ^ k
        = M * (M + Δ) ^ k + Δ * (M + Δ) ^ k := add_mul M Δ ((M + Δ) ^ k)
      _ = M * (M ^ k + ∑ i ∈ Finset.range k, (M ^ (k - 1 - i)) ∘L Δ ∘L (M + Δ) ^ i) +
            Δ * (M + Δ) ^ k := by rw [ih]
      _ = M ^ (k + 1) + ∑ i ∈ Finset.range k, (M ^ (k - i)) ∘L Δ ∘L (M + Δ) ^ i +
            Δ * (M + Δ) ^ k := by rw [mul_add, Finset.mul_sum, ← pow_succ', hsum]
      _ = M ^ (k + 1) + (∑ x ∈ Finset.range k, (M ^ (k - x)) ∘L Δ ∘L (M + Δ) ^ x +
            Δ * (M + Δ) ^ k) := add_assoc _ _ _

/-- Perturbation bound for powers of `M + Δ` via the Duhamel expansion (Mania–Tu–Recht Lemma 5):
for any `0 < ρ` with finite stability constant `τ = M.stabilityConst ρ`,
`‖(M + Δ) ^ k‖ ≤ τ * (τ * ‖Δ‖ + ρ) ^ k` for every `k : ℕ`. -/
theorem norm_pow_add_le_stabilityConst (M Δ : H →L[𝕜] H) {ρ : ℝ} (hρ : 0 < ρ)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖M ^ k‖ / ρ ^ k)) (k : ℕ) :
    ‖(M + Δ) ^ k‖ ≤ M.stabilityConst ρ * (M.stabilityConst ρ * ‖Δ‖ + ρ) ^ k := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : (M + Δ) ^ k = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    have hτ0 : 0 ≤ M.stabilityConst ρ := stabilityConst_nonneg M hρ.le
    positivity
  · set τ := M.stabilityConst ρ
    have hτ1 : 1 ≤ τ := one_le_stabilityConst M hBdd
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1
    have hρ' : 0 ≤ τ * ‖Δ‖ + ρ := by positivity
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases k with _ | n
      · simpa using hτ1
      · rw [pow_add_eq_duhamel M Δ (n + 1)]
        simp only [Nat.add_sub_cancel]
        have hM : ‖M ^ (n + 1)‖ ≤ τ * ρ ^ (n + 1) :=
          norm_pow_le_stabilityConst_mul_pow M hρ hBdd (n + 1)
        have hsum_le :
            ‖∑ i ∈ Finset.range (n + 1), (M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖ ≤
              ∑ i ∈ Finset.range (n + 1),
                τ * ρ ^ (n - i) * (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          have hin : i < n + 1 := Finset.mem_range.mp hi
          have h1 : ‖(M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖ ≤
              ‖M ^ (n - i)‖ * ‖Δ‖ * ‖(M + Δ) ^ i‖ := by
            calc ‖(M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖
                ≤ ‖M ^ (n - i)‖ * ‖Δ ∘L (M + Δ) ^ i‖ := opNorm_comp_le _ _
              _ ≤ ‖M ^ (n - i)‖ * (‖Δ‖ * ‖(M + Δ) ^ i‖) :=
                  mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
              _ = ‖M ^ (n - i)‖ * ‖Δ‖ * ‖(M + Δ) ^ i‖ := by ring
          have h2 : ‖M ^ (n - i)‖ ≤ τ * ρ ^ (n - i) :=
            norm_pow_le_stabilityConst_mul_pow M hρ hBdd (n - i)
          have h3 : ‖(M + Δ) ^ i‖ ≤ τ * (τ * ‖Δ‖ + ρ) ^ i := ih i hin
          calc ‖(M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖
              ≤ ‖M ^ (n - i)‖ * ‖Δ‖ * ‖(M + Δ) ^ i‖ := h1
            _ ≤ (τ * ρ ^ (n - i)) * ‖Δ‖ * (τ * (τ * ‖Δ‖ + ρ) ^ i) := by
                have hA : 0 ≤ τ * ρ ^ (n - i) := by positivity
                gcongr
            _ = τ * ρ ^ (n - i) * (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i := by ring
        have htele :
            (τ * ‖Δ‖ + ρ) ^ (n + 1) - ρ ^ (n + 1) =
              ∑ i ∈ Finset.range (n + 1), (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i * ρ ^ (n - i) := by
          have hgeom := geom_sum₂_mul (τ * ‖Δ‖ + ρ) ρ (n + 1)
          simp only [add_sub_cancel_right, Nat.add_sub_cancel] at hgeom
          rw [← hgeom, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have hcombine :
            τ * ρ ^ (n + 1) +
              ∑ i ∈ Finset.range (n + 1), τ * ρ ^ (n - i) * (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i =
              τ * (τ * ‖Δ‖ + ρ) ^ (n + 1) := by
          have hrew :
              ∑ i ∈ Finset.range (n + 1), τ * ρ ^ (n - i) * (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i =
                τ * ∑ i ∈ Finset.range (n + 1), (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i * ρ ^ (n - i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hrew, ← htele]
          ring
        calc ‖M ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), (M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖
            ≤ ‖M ^ (n + 1)‖ +
                ‖∑ i ∈ Finset.range (n + 1), (M ^ (n - i)) ∘L Δ ∘L (M + Δ) ^ i‖ := norm_add_le _ _
          _ ≤ τ * ρ ^ (n + 1) +
                ∑ i ∈ Finset.range (n + 1), τ * ρ ^ (n - i) * (τ * ‖Δ‖) * (τ * ‖Δ‖ + ρ) ^ i :=
              add_le_add hM hsum_le
          _ = τ * (τ * ‖Δ‖ + ρ) ^ (n + 1) := hcombine

/-- Perturbation bound on the stability constant: if `M.stabilityConst ρ * ‖Δ‖ + ρ ≤ ρ'`, then
`k ↦ ‖(M + Δ) ^ k‖ / ρ' ^ k` is bounded above and `(M + Δ).stabilityConst ρ' ≤ M.stabilityConst ρ`.
-/
theorem stabilityConst_add_le (M Δ : H →L[𝕜] H) {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖M ^ k‖ / ρ ^ k))
    (hρ' : M.stabilityConst ρ * ‖Δ‖ + ρ ≤ ρ') :
    BddAbove (Set.range fun k : ℕ ↦ ‖(M + Δ) ^ k‖ / ρ' ^ k) ∧
      (M + Δ).stabilityConst ρ' ≤ M.stabilityConst ρ := by
  have hτ0 : 0 ≤ M.stabilityConst ρ := stabilityConst_nonneg M hρ.le
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'
  have hpow : ∀ k : ℕ, ‖(M + Δ) ^ k‖ ≤ M.stabilityConst ρ * ρ' ^ k := fun k ↦ by
    calc ‖(M + Δ) ^ k‖
        ≤ M.stabilityConst ρ * (M.stabilityConst ρ * ‖Δ‖ + ρ) ^ k :=
          norm_pow_add_le_stabilityConst M Δ hρ hBdd k
      _ ≤ M.stabilityConst ρ * ρ' ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ' k) hτ0
  have hBdd' : BddAbove (Set.range fun k : ℕ ↦ ‖(M + Δ) ^ k‖ / ρ' ^ k) := by
    refine ⟨M.stabilityConst ρ, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (div_le_iff₀ (pow_pos hρ'_pos k)).mpr (hpow k)
  exact ⟨hBdd', (stabilityConst_le_iff (M + Δ) hρ'_pos hBdd').mpr hpow⟩

/-- Midpoint stability-constant perturbation bound: for `0 < ρ < 1`, if
`‖Δ‖ ≤ (1 - ρ) / (2 * M.stabilityConst ρ)`, then `(M + Δ).stabilityConst ((1 + ρ) / 2)` is bounded
by `M.stabilityConst ρ` and `gelfandRadius (M + Δ) ≤ (1 + ρ) / 2`. -/
theorem stabilityConst_add_midpoint_le (M Δ : H →L[𝕜] H) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖M ^ k‖ / ρ ^ k))
    (hΔ : ‖Δ‖ ≤ (1 - ρ) / (2 * M.stabilityConst ρ)) :
    (M + Δ).stabilityConst ((1 + ρ) / 2) ≤ M.stabilityConst ρ ∧
      gelfandRadius (M + Δ) ≤ (1 + ρ) / 2 := by
  have hτ0 : 0 ≤ M.stabilityConst ρ := stabilityConst_nonneg M hρ0.le
  have hmid : M.stabilityConst ρ * ‖Δ‖ + ρ ≤ (1 + ρ) / 2 := by
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · rw [← h0, zero_mul, zero_add]; linarith
    · have hmul : M.stabilityConst ρ * ‖Δ‖ ≤ (1 - ρ) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hΔ hpos.le
        have h2 : M.stabilityConst ρ * ((1 - ρ) / (2 * M.stabilityConst ρ)) = (1 - ρ) / 2 := by
          field_simp [hpos.ne']
        exact h1.trans_eq h2
      linarith
  obtain ⟨hBdd', hle⟩ := stabilityConst_add_le M Δ hρ0 hBdd hmid
  have hmid_pos : 0 < (1 + ρ) / 2 := by linarith
  have hgr : gelfandRadius (M + Δ) ≤ (1 + ρ) / 2 :=
    gelfandRadius_le_of_bound hmid_pos.le fun k ↦
      norm_pow_le_stabilityConst_mul_pow (M + Δ) hmid_pos hBdd' k
  exact ⟨hle, hgr⟩

end StabilityConstant

/-! ### Hilbert-Space Discrete Lyapunov / Stein Operator -/

section HilbertSteinOperator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The bounded conjugation operator $X \mapsto L^\dagger X L$ on `H →L[𝕜] H`. -/
@[expose] def steinConjOp (L : H →L[𝕜] H) : (H →L[𝕜] H) →L[𝕜] (H →L[𝕜] H) :=
  mulLeftRight 𝕜 (H →L[𝕜] H) L.adjoint L

/-- Definitional unfolding of `ContinuousLinearMap.steinConjOp`. -/
theorem steinConjOp_def (L : H →L[𝕜] H) :
    steinConjOp L = mulLeftRight 𝕜 (H →L[𝕜] H) L.adjoint L := rfl

/-- Evaluation of `steinConjOp L` at `X : H →L[𝕜] H`. -/
@[simp, grind =]
theorem steinConjOp_apply (L X : H →L[𝕜] H) :
    steinConjOp L X = L.adjoint ∘L X ∘L L := by
  rw [steinConjOp_def, mulLeftRight_apply, mul_def, mul_def, comp_assoc]

/-- Operator norm bound `‖steinConjOp L‖ ≤ ‖L‖ ^ 2`. -/
theorem norm_steinConjOp_le (L : H →L[𝕜] H) : ‖steinConjOp L‖ ≤ ‖L‖ ^ 2 := by
  rw [steinConjOp_def]
  calc ‖mulLeftRight 𝕜 (H →L[𝕜] H) L.adjoint L‖
      ≤ ‖L.adjoint‖ * ‖L‖ := opNorm_mulLeftRight_apply_apply_le 𝕜 (H →L[𝕜] H) L.adjoint L
    _ = ‖L‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map adjoint L, sq]

/-- Iterated action of `steinConjOp L`: `(steinConjOp L ^ k) X = (L.adjoint ^ k) ∘L X ∘L L ^ k`. -/
@[simp, grind =]
theorem steinConjOp_pow_apply (L : H →L[𝕜] H) (k : ℕ) (X : H →L[𝕜] H) :
    (steinConjOp L ^ k) X = (L.adjoint ^ k) ∘L X ∘L (L ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, ← mul_def, one_mul, mul_one]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, steinConjOp_apply, ih, pow_succ', pow_succ]
    simp only [mul_def, comp_assoc]

/-- Operator norm bound for powers of `steinConjOp L`: `‖steinConjOp L ^ k‖ ≤ ‖L ^ k‖ ^ 2`. -/
theorem norm_steinConjOp_pow_le (L : H →L[𝕜] H) (k : ℕ) :
    ‖steinConjOp L ^ k‖ ≤ ‖L ^ k‖ ^ 2 := by
  refine opNorm_le_bound _ (sq_nonneg ‖L ^ k‖) fun X ↦ ?_
  rw [steinConjOp_pow_apply]
  have hadj : ‖L.adjoint ^ k‖ = ‖L ^ k‖ := by
    rw [← star_eq_adjoint, ← star_pow, norm_star]
  calc ‖(L.adjoint ^ k) ∘L X ∘L (L ^ k)‖
      ≤ ‖L.adjoint ^ k‖ * ‖X ∘L (L ^ k)‖ := opNorm_comp_le _ _
    _ ≤ ‖L.adjoint ^ k‖ * (‖X‖ * ‖L ^ k‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖L ^ k‖ ^ 2 * ‖X‖ := by rw [hadj]; ring

/-- The Gelfand radius of `steinConjOp L` is at most `(gelfandRadius L) ^ 2`. -/
theorem gelfandRadius_steinConjOp_le (L : H →L[𝕜] H) :
    gelfandRadius (steinConjOp L) ≤ (gelfandRadius L) ^ 2 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr0 : 0 < r := (sq_nonneg _).trans_lt hr
  have hlt : gelfandRadius L < Real.sqrt r := by
    rw [Real.lt_sqrt (gelfandRadius_nonneg L)]
    exact hr
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L hlt
  refine gelfandRadius_le_of_bound (C := C ^ 2) hr0.le fun k ↦ ?_
  calc ‖steinConjOp L ^ k‖
      ≤ ‖L ^ k‖ ^ 2 := norm_steinConjOp_pow_le L k
    _ ≤ (C * (Real.sqrt r) ^ k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hpow k) 2
    _ = C ^ 2 * ((Real.sqrt r) ^ 2) ^ k := by ring
    _ = C ^ 2 * r ^ k := by rw [Real.sq_sqrt hr0.le]

/-- `steinConjOp L` preserves self-adjoint operators. -/
theorem isSelfAdjoint_steinConjOp (L : H →L[𝕜] H) {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (steinConjOp L X) := by
  rw [steinConjOp_apply, IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_comp,
    adjoint_adjoint, hX.adjoint_eq, comp_assoc]

/-- The Hilbert-space discrete Lyapunov / Stein operator $\mathcal{T}_L(X) = X - L^\dagger X L$. -/
@[expose] def steinOp (L : H →L[𝕜] H) : (H →L[𝕜] H) →L[𝕜] (H →L[𝕜] H) :=
  1 - steinConjOp L

/-- Definitional unfolding of `ContinuousLinearMap.steinOp`. -/
theorem steinOp_def (L : H →L[𝕜] H) :
    steinOp L = 1 - steinConjOp L := rfl

/-- Evaluation of `steinOp L` at `X : H →L[𝕜] H`. -/
@[simp, grind =]
theorem steinOp_apply (L X : H →L[𝕜] H) :
    steinOp L X = X - L.adjoint ∘L X ∘L L := by
  rw [steinOp_def, sub_apply, one_apply_eq_self, steinConjOp_apply]

/-- `steinOp L` preserves self-adjoint operators. -/
theorem isSelfAdjoint_steinOp (L : H →L[𝕜] H) {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (steinOp L X) := by
  rw [steinOp_def, sub_apply, one_apply_eq_self]
  exact hX.sub (isSelfAdjoint_steinConjOp L hX)

/-- The Neumann-series inverse $\mathcal{T}_L^{-1} = \sum_{k=0}^\infty (\mathrm{Ad}_L)^k$ of the
discrete Lyapunov / Stein operator `steinOp L`, converging absolutely whenever
`gelfandRadius L < 1`. -/
@[expose] def steinInv (L : H →L[𝕜] H) : (H →L[𝕜] H) →L[𝕜] (H →L[𝕜] H) :=
  ∑' k : ℕ, steinConjOp L ^ k

/-- Definitional unfolding of `ContinuousLinearMap.steinInv`. -/
theorem steinInv_def (L : H →L[𝕜] H) :
    steinInv L = ∑' k : ℕ, steinConjOp L ^ k := rfl

/-- When `gelfandRadius L < 1`, the Neumann series `∑' k, ‖steinConjOp L ^ k‖` is summable. -/
theorem summable_norm_steinConjOp_pow {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) :
    Summable fun k : ℕ ↦ ‖steinConjOp L ^ k‖ := by
  let ρ : ℝ := (gelfandRadius L + 1) / 2
  have hρ_gt : gelfandRadius L < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hρ0 : 0 ≤ ρ := (gelfandRadius_nonneg L).trans hρ_gt.le
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L hρ_gt
  have hgeom : Summable fun k : ℕ ↦ C ^ 2 * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  calc ‖steinConjOp L ^ k‖
      ≤ ‖L ^ k‖ ^ 2 := norm_steinConjOp_pow_le L k
    _ ≤ (C * ρ ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpow k) 2
    _ = C ^ 2 * (ρ ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]

/-- Left inverse identity `steinOp L ∘L steinInv L = 1` when `gelfandRadius L < 1`. -/
theorem steinOp_comp_steinInv {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) :
    steinOp L ∘L steinInv L = 1 := by
  have hs : Summable fun k : ℕ ↦ steinConjOp L ^ k :=
    (summable_norm_steinConjOp_pow hL).of_norm
  have hmul : steinConjOp L * steinInv L = ∑' k : ℕ, steinConjOp L ^ (k + 1) := by
    rw [steinInv_def, ← Summable.tsum_mul_left _ hs]
    congr 1; ext k; rw [pow_succ']
  have hsplit : steinInv L = 1 + ∑' k : ℕ, steinConjOp L ^ (k + 1) := by
    rw [steinInv_def, hs.tsum_eq_zero_add, pow_zero]
  rw [← mul_def, steinOp_def, sub_mul, one_mul, hmul, hsplit, add_sub_cancel_right]

/-- Right inverse identity `steinInv L ∘L steinOp L = 1` when `gelfandRadius L < 1`. -/
theorem steinInv_comp_steinOp {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) :
    steinInv L ∘L steinOp L = 1 := by
  have hs : Summable fun k : ℕ ↦ steinConjOp L ^ k :=
    (summable_norm_steinConjOp_pow hL).of_norm
  have hmul : steinInv L * steinConjOp L = ∑' k : ℕ, steinConjOp L ^ (k + 1) := by
    rw [steinInv_def, ← Summable.tsum_mul_right _ hs]
    congr 1
  have hsplit : steinInv L = 1 + ∑' k : ℕ, steinConjOp L ^ (k + 1) := by
    rw [steinInv_def, hs.tsum_eq_zero_add, pow_zero]
  rw [← mul_def, steinOp_def, mul_sub, mul_one, hmul, hsplit, add_sub_cancel_right]

/-- Whenever `gelfandRadius L < 1`, the Stein operator `steinOp L` is invertible as a bounded
operator on `H →L[𝕜] H`. -/
theorem isUnit_steinOp {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) :
    IsUnit (steinOp L) :=
  ⟨⟨steinOp L, steinInv L, steinOp_comp_steinInv hL, steinInv_comp_steinOp hL⟩, rfl⟩

/-- Whenever `gelfandRadius L < 1`, `Ring.inverse (steinOp L)` equals `steinInv L`. -/
theorem ringInverse_steinOp {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) :
    Ring.inverse (steinOp L) = steinInv L := by
  have hu : IsUnit (steinOp L) := isUnit_steinOp hL
  calc Ring.inverse (steinOp L)
      = (steinInv L * steinOp L) * Ring.inverse (steinOp L) := by
          rw [show steinInv L * steinOp L = 1 from steinInv_comp_steinOp hL, one_mul]
    _ = steinInv L * (steinOp L * Ring.inverse (steinOp L)) := mul_assoc _ _ _
    _ = steinInv L := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

private lemma hasSum_steinConjOp_pow_apply {L : H →L[𝕜] H} (hL : gelfandRadius L < 1)
    (X : H →L[𝕜] H) :
    HasSum (fun k : ℕ ↦ (steinConjOp L ^ k) X) (steinInv L X) := by
  have hs : Summable fun k : ℕ ↦ steinConjOp L ^ k :=
    (summable_norm_steinConjOp_pow hL).of_norm
  rw [steinInv_def]
  exact (hs.hasSum).map (ContinuousLinearMap.apply 𝕜 (H →L[𝕜] H) X)
    (ContinuousLinearMap.continuous _)

/-- Pointwise Neumann-series formula `steinInv L X = ∑' k, (L.adjoint ^ k) ∘L X ∘L (L ^ k)` when
`gelfandRadius L < 1`. -/
theorem steinInv_apply_eq_tsum {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) (X : H →L[𝕜] H) :
    steinInv L X = ∑' k : ℕ, (L.adjoint ^ k) ∘L X ∘L (L ^ k) := by
  simpa only [steinConjOp_pow_apply] using (hasSum_steinConjOp_pow_apply hL X).tsum_eq.symm

/-- Whenever `gelfandRadius L < 1`, `steinInv L` preserves self-adjoint operators. -/
theorem isSelfAdjoint_steinInv {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) {X : H →L[𝕜] H}
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (steinInv L X) := by
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (steinConjOp L ^ k) X)
      atTop (𝓝 (steinInv L X)) :=
    (hasSum_steinConjOp_pow_apply hL X).tendsto_sum_nat
  have hterm : ∀ k : ℕ, IsSelfAdjoint ((steinConjOp L ^ k) X) := fun k ↦ by
    induction k with
    | zero => simpa using hX
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact isSelfAdjoint_steinConjOp L ih
  have hpart : ∀ n : ℕ, IsSelfAdjoint (∑ k ∈ Finset.range n, (steinConjOp L ^ k) X) := fun n ↦ by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).star_eq
  have hstar_lim : Tendsto (fun n : ℕ ↦ star (∑ k ∈ Finset.range n, (steinConjOp L ^ k) X))
      atTop (𝓝 (star (steinInv L X))) := continuous_star.continuousAt.tendsto.comp hlim
  have hstar_eq : (fun n : ℕ ↦ star (∑ k ∈ Finset.range n, (steinConjOp L ^ k) X)) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range n, (steinConjOp L ^ k) X :=
    funext fun n ↦ (hpart n).star_eq
  rw [hstar_eq] at hstar_lim
  exact tendsto_nhds_unique hstar_lim hlim

/-- Whenever `gelfandRadius L < 1`, `steinInv L` preserves Loewner-nonnegative operators. -/
theorem nonneg_steinInv {L : H →L[𝕜] H} (hL : gelfandRadius L < 1) {X : H →L[𝕜] H} (hX : 0 ≤ X) :
    0 ≤ steinInv L X := by
  have hposX : X.IsPositive := nonneg_iff_isPositive.mp hX
  have hsa : IsSelfAdjoint (steinInv L X) := isSelfAdjoint_steinInv hL hposX.isSelfAdjoint
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨hsa, fun x ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (steinConjOp L ^ k) X)
      atTop (𝓝 (steinInv L X)) :=
    (hasSum_steinConjOp_pow_apply hL X).tendsto_sum_nat
  have hcont : Continuous (fun T : H →L[𝕜] H ↦ RCLike.re ⟪T x, x⟫_𝕜) := by
    have h1 : Continuous (fun T : H →L[𝕜] H ↦ T x) :=
      (ContinuousLinearMap.apply 𝕜 H x).continuous
    have h2 : Continuous (fun v : H ↦ ⟪v, x⟫_𝕜) := continuous_id.inner continuous_const
    exact RCLike.continuous_re.comp (h2.comp h1)
  have hre_lim : Tendsto
      (fun n : ℕ ↦ RCLike.re ⟪(∑ k ∈ Finset.range n, (steinConjOp L ^ k) X) x, x⟫_𝕜)
      atTop (𝓝 (RCLike.re ⟪steinInv L X x, x⟫_𝕜)) :=
    hcont.continuousAt.tendsto.comp hlim
  have hre_nonneg : ∀ n : ℕ,
      0 ≤ RCLike.re ⟪(∑ k ∈ Finset.range n, (steinConjOp L ^ k) X) x, x⟫_𝕜 := fun n ↦ by
    simp only [sum_apply, sum_inner, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [steinConjOp_pow_apply, comp_apply, comp_apply, ← star_eq_adjoint, ← star_pow,
      star_eq_adjoint, adjoint_inner_left]
    exact hposX.re_inner_nonneg_left ((L ^ k) x)
  rw [reApplyInnerSelf_apply]
  exact ge_of_tendsto' hre_lim hre_nonneg

/-- **Sharp operator-norm bound for the inverse Stein operator:** if `0 < ρ < 1` and
`k ↦ ‖L ^ k‖ / ρ ^ k` is bounded above, then
`‖steinInv L‖ ≤ (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)`. -/
theorem norm_steinInv_le (L : H →L[𝕜] H) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hBdd : BddAbove (Set.range fun k : ℕ ↦ ‖L ^ k‖ / ρ ^ k)) :
    ‖steinInv L‖ ≤ (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2) := by
  set τ := L.stabilityConst ρ
  have hτ0 : 0 ≤ τ := stabilityConst_nonneg L hρ0.le
  have hρsq_lt : ρ ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun k : ℕ ↦ τ ^ 2 * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg ρ) hρsq_lt).mul_left (τ ^ 2)
  have hterm : ∀ k : ℕ, ‖steinConjOp L ^ k‖ ≤ τ ^ 2 * (ρ ^ 2) ^ k := fun k ↦ by
    calc ‖steinConjOp L ^ k‖
        ≤ ‖L ^ k‖ ^ 2 := norm_steinConjOp_pow_le L k
      _ ≤ (τ * ρ ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le_stabilityConst_mul_pow L hρ0 hBdd k) 2
      _ = τ ^ 2 * (ρ ^ 2) ^ k := by ring
  have hs_norm : Summable fun k : ℕ ↦ ‖steinConjOp L ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  rw [steinInv_def]
  calc ‖∑' k : ℕ, steinConjOp L ^ k‖
      ≤ ∑' k : ℕ, ‖steinConjOp L ^ k‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, τ ^ 2 * (ρ ^ 2) ^ k := hs_norm.tsum_le_tsum hterm hgeom
    _ = τ ^ 2 * ∑' k : ℕ, (ρ ^ 2) ^ k := tsum_mul_left
    _ = τ ^ 2 * (1 - ρ ^ 2)⁻¹ := by rw [tsum_geometric_of_lt_one (sq_nonneg ρ) hρsq_lt]
    _ = τ ^ 2 / (1 - ρ ^ 2) := by rw [div_eq_mul_inv]

/-- Convenience corollary of `norm_steinInv_le`: whenever `gelfandRadius L < ρ` and `ρ < 1`,
`‖steinInv L‖ ≤ (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)`. -/
theorem norm_steinInv_le_of_gelfandRadius_lt {L : H →L[𝕜] H} {ρ : ℝ}
    (hL : gelfandRadius L < ρ) (hρ1 : ρ < 1) :
    ‖steinInv L‖ ≤ (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2) :=
  norm_steinInv_le L ((gelfandRadius_nonneg L).trans_lt hL) hρ1
    (bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt L hL)

end HilbertSteinOperator

/-! ### Positive-Product Resolvent Bounds (Infinite-Dimensional Hilbert Space) -/

section PositiveProductResolvent

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

private lemma real_smul_one_nonneg_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (0 : H →L[𝕜] H) ≤ c • (1 : H →L[𝕜] H) := by
  have hsmul : c • (1 : H →L[𝕜] H) = (c : 𝕜) • (1 : H →L[𝕜] H) := by
    rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  rw [hsmul, nonneg_iff_isPositive, isPositive_def']
  refine ⟨by rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one],
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  positivity

private lemma isPositive_cfcSqrt_comp_comp_cfcSqrt {A B : H →L[𝕜] H} (hB : 0 ≤ B) :
    (CFC.sqrt A ∘L B ∘L CFC.sqrt A).IsPositive := by
  have hposB : B.IsPositive := nonneg_iff_isPositive.mp hB
  simpa only [adjoint_cfcSqrt, comp_assoc] using hposB.adjoint_conj (CFC.sqrt A)

private lemma isUnit_one_add_cfcSqrt_comp_comp_cfcSqrt {A B : H →L[𝕜] H} (hB : 0 ≤ B) :
    IsUnit (1 + CFC.sqrt A ∘L B ∘L CFC.sqrt A) :=
  (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := A) hB).isUnit_one_add

private lemma nonneg_ringInverse_one_add_of_nonneg {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    0 ≤ Ring.inverse (1 + T) := by
  have hposT : T.IsPositive := nonneg_iff_isPositive.mp hT
  have h1T : (1 : ℝ) • (1 : H →L[𝕜] H) ≤ 1 + T := by
    rw [one_smul, le_add_iff_nonneg_right]
    exact hT
  have hsp : IsStrictlyPositive (1 + T) :=
    isStrictlyPositive_of_smul_one_le ((IsSelfAdjoint.one _).add hposT.isSelfAdjoint)
      zero_lt_one h1T
  rw [← invSqrt_comp_invSqrt_eq_inv hsp]
  have hpos : ((invSqrt (1 + T)).adjoint ∘L invSqrt (1 + T)).IsPositive :=
    isPositive_adjoint_comp_self (invSqrt (1 + T))
  rw [adjoint_invSqrt] at hpos
  exact nonneg_iff_isPositive.mpr hpos

private lemma ringInverse_one_add_le_one_of_nonneg {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    Ring.inverse (1 + T) ≤ 1 := by
  have hposT : T.IsPositive := nonneg_iff_isPositive.mp hT
  have h1T : (1 : ℝ) • (1 : H →L[𝕜] H) ≤ 1 + T := by
    rw [one_smul, le_add_iff_nonneg_right]
    exact hT
  have hsp : IsStrictlyPositive (1 + T) :=
    isStrictlyPositive_of_smul_one_le ((IsSelfAdjoint.one _).add hposT.isSelfAdjoint)
      zero_lt_one h1T
  have hinv_le : invSqrt (1 + T) ≤ 1 := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using
      invSqrt_le_inv_sqrt_smul_one zero_lt_one h1T
  have hnorm : ‖invSqrt (1 + T)‖ ≤ 1 :=
    (opNorm_le_iff_le_smul_one_of_nonneg (invSqrt_nonneg _) zero_le_one).mpr
      (by simpa only [one_smul] using hinv_le)
  rw [← invSqrt_comp_invSqrt_eq_inv hsp]
  have hle := (self_comp_adjoint_le_one_iff (invSqrt (1 + T))).mpr hnorm
  rwa [adjoint_invSqrt] at hle

/-- For nonnegative bounded operators `M, N ≥ 0` on a Hilbert space, `1 + M ∘L N` is invertible. -/
theorem isUnit_one_add_comp_of_nonneg {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    IsUnit (1 + M ∘L N) := by
  set S := CFC.sqrt M
  set U := 1 + S ∘L N ∘L S
  have hU : IsUnit U := isUnit_one_add_cfcSqrt_comp_comp_cfcSqrt (A := M) hN
  set V := 1 - S ∘L Ring.inverse U ∘L S ∘L N
  have hSS : S ∘L S = M := cfcSqrt_comp_cfcSqrt hM
  have hU_mul : U * Ring.inverse U = 1 := Ring.mul_inverse_cancel U hU
  have hmul_U : Ring.inverse U * U = 1 := Ring.inverse_mul_cancel U hU
  have hleft : (1 + M ∘L N) * V = 1 := by
    have h1 : (1 + M ∘L N) * (S * Ring.inverse U * S * N) =
        S * (U * Ring.inverse U) * S * N := by
      have hM_eq : M = S * S := hSS.symm
      calc (1 + M ∘L N) * (S * Ring.inverse U * S * N)
          = (1 + S * S * N) * (S * Ring.inverse U * S * N) := by rw [← mul_def, hM_eq]
        _ = S * Ring.inverse U * S * N + S * (S * N * S) * Ring.inverse U * S * N := by
            noncomm_ring
        _ = S * ((1 + S * N * S) * Ring.inverse U) * S * N := by noncomm_ring
        _ = S * (U * Ring.inverse U) * S * N := by
            simp only [U, mul_def, comp_assoc]
    calc (1 + M ∘L N) * V
        = (1 + M ∘L N) * (1 - S * Ring.inverse U * S * N) := by
            simp only [V, mul_def, comp_assoc]
      _ = (1 + M ∘L N) - (1 + M ∘L N) * (S * Ring.inverse U * S * N) := by noncomm_ring
      _ = (1 + M ∘L N) - S * (U * Ring.inverse U) * S * N := by rw [h1]
      _ = (1 + M ∘L N) - S * S * N := by rw [hU_mul, mul_one]
      _ = 1 := by rw [show S * S = M from hSS, ← mul_def]; abel
  have hright : V * (1 + M ∘L N) = 1 := by
    have h1 : (S * Ring.inverse U * S * N) * (1 + M ∘L N) =
        S * (Ring.inverse U * U) * S * N := by
      have hM_eq : M = S * S := hSS.symm
      calc (S * Ring.inverse U * S * N) * (1 + M ∘L N)
          = (S * Ring.inverse U * S * N) * (1 + S * S * N) := by rw [← mul_def, hM_eq]
        _ = S * Ring.inverse U * S * N + S * Ring.inverse U * (S * N * S) * S * N := by
            noncomm_ring
        _ = S * (Ring.inverse U * (1 + S * N * S)) * S * N := by noncomm_ring
        _ = S * (Ring.inverse U * U) * S * N := by
            simp only [U, mul_def, comp_assoc]
    calc V * (1 + M ∘L N)
        = (1 - S * Ring.inverse U * S * N) * (1 + M ∘L N) := by
            simp only [V, mul_def, comp_assoc]
      _ = (1 + M ∘L N) - (S * Ring.inverse U * S * N) * (1 + M ∘L N) := by noncomm_ring
      _ = (1 + M ∘L N) - S * (Ring.inverse U * U) * S * N := by rw [h1]
      _ = (1 + M ∘L N) - S * S * N := by rw [hmul_U, mul_one]
      _ = 1 := by rw [show S * S = M from hSS, ← mul_def]; abel
  exact ⟨⟨1 + M ∘L N, V, hleft, hright⟩, rfl⟩

/-- Symmetrized congruence representation for positive-product resolvents:
for `M, N ≥ 0`, `N ∘L Ring.inverse (1 + M ∘L N) = √N ∘L Ring.inverse (1 + √N ∘L M ∘L √N) ∘L √N`.
-/
theorem comp_ringInverse_one_add_comp_eq {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    N ∘L Ring.inverse (1 + M ∘L N) =
      CFC.sqrt N ∘L Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N) ∘L CFC.sqrt N := by
  set R := CFC.sqrt N
  set W := 1 + R ∘L M ∘L R
  have hW : IsUnit W := isUnit_one_add_cfcSqrt_comp_comp_cfcSqrt (A := N) hM
  have h1MN : IsUnit (1 + M ∘L N) := isUnit_one_add_comp_of_nonneg hM hN
  have hRR : R ∘L R = N := cfcSqrt_comp_cfcSqrt hN
  have hintertwine : R * (1 + M ∘L N) = W * R := by
    have hN_eq : N = R * R := hRR.symm
    calc R * (1 + M ∘L N)
        = R * (1 + M * (R * R)) := by rw [← mul_def, hN_eq]
      _ = (1 + R * M * R) * R := by noncomm_ring
      _ = W * R := by simp only [W, mul_def, comp_assoc]
  have hkey : Ring.inverse W * R = R * Ring.inverse (1 + M ∘L N) := by
    calc Ring.inverse W * R
        = Ring.inverse W * R * ((1 + M ∘L N) * Ring.inverse (1 + M ∘L N)) := by
            rw [Ring.mul_inverse_cancel _ h1MN, mul_one]
      _ = Ring.inverse W * (R * (1 + M ∘L N)) * Ring.inverse (1 + M ∘L N) := by noncomm_ring
      _ = (Ring.inverse W * W) * R * Ring.inverse (1 + M ∘L N) := by rw [hintertwine]; noncomm_ring
      _ = R * Ring.inverse (1 + M ∘L N) := by rw [Ring.inverse_mul_cancel W hW, one_mul]
  calc N ∘L Ring.inverse (1 + M ∘L N)
      = R * (R * Ring.inverse (1 + M ∘L N)) := by
          rw [← mul_def, ← hRR, ← mul_def, mul_assoc]
    _ = R * (Ring.inverse W * R) := by rw [← hkey]
    _ = R ∘L Ring.inverse W ∘L R := by simp only [mul_def]

/-- For `M, N ≥ 0`, `N ∘L Ring.inverse (1 + M ∘L N)` is self-adjoint. -/
theorem isSelfAdjoint_comp_ringInverse_one_add_comp {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    IsSelfAdjoint (N ∘L Ring.inverse (1 + M ∘L N)) := by
  rw [comp_ringInverse_one_add_comp_eq hM hN]
  have hpos : 0 ≤ CFC.sqrt N ∘L M ∘L CFC.sqrt N :=
    nonneg_iff_isPositive.mpr (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := N) hM)
  have hinv_sa : IsSelfAdjoint (Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N)) :=
    (nonneg_iff_isPositive.mp (nonneg_ringInverse_one_add_of_nonneg hpos)).isSelfAdjoint
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_cfcSqrt,
    hinv_sa.adjoint_eq, comp_assoc]

/-- For `M, N ≥ 0`, `0 ≤ N ∘L Ring.inverse (1 + M ∘L N)` in the Loewner order. -/
theorem nonneg_comp_ringInverse_one_add_comp {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ N ∘L Ring.inverse (1 + M ∘L N) := by
  rw [comp_ringInverse_one_add_comp_eq hM hN]
  have hpos : 0 ≤ CFC.sqrt N ∘L M ∘L CFC.sqrt N :=
    nonneg_iff_isPositive.mpr (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := N) hM)
  exact nonneg_iff_isPositive.mpr
    (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := N) (nonneg_ringInverse_one_add_of_nonneg hpos))

/-- For `M, N ≥ 0`, `N ∘L Ring.inverse (1 + M ∘L N) ≤ N` in the Loewner order. -/
theorem comp_ringInverse_one_add_comp_le {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    N ∘L Ring.inverse (1 + M ∘L N) ≤ N := by
  rw [comp_ringInverse_one_add_comp_eq hM hN]
  have hpos : 0 ≤ CFC.sqrt N ∘L M ∘L CFC.sqrt N :=
    nonneg_iff_isPositive.mpr (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := N) hM)
  have hdiff : 0 ≤ 1 - Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N) :=
    sub_nonneg.mpr (ringInverse_one_add_le_one_of_nonneg hpos)
  have hconj : 0 ≤ CFC.sqrt N ∘L (1 - Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N)) ∘L
      CFC.sqrt N :=
    nonneg_iff_isPositive.mpr (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := N) hdiff)
  have heq : N - CFC.sqrt N ∘L Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N) ∘L CFC.sqrt N =
      CFC.sqrt N ∘L (1 - Ring.inverse (1 + CFC.sqrt N ∘L M ∘L CFC.sqrt N)) ∘L CFC.sqrt N := by
    rw [sub_comp, show (1 : H →L[𝕜] H) ∘L CFC.sqrt N = CFC.sqrt N from one_mul _,
      comp_sub, cfcSqrt_comp_cfcSqrt hN]
  rw [← sub_nonneg, heq]
  exact hconj

/-- Operator-norm contraction for positive-product resolvents: for `M, N ≥ 0`,
`‖N ∘L Ring.inverse (1 + M ∘L N)‖ ≤ ‖N‖`. -/
theorem norm_comp_ringInverse_one_add_comp_le {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ‖N ∘L Ring.inverse (1 + M ∘L N)‖ ≤ ‖N‖ := by
  have h0 : 0 ≤ N ∘L Ring.inverse (1 + M ∘L N) :=
    nonneg_comp_ringInverse_one_add_comp hM hN
  have hle : N ∘L Ring.inverse (1 + M ∘L N) ≤ ‖N‖ • (1 : H →L[𝕜] H) :=
    (comp_ringInverse_one_add_comp_le hM hN).trans
      ((opNorm_le_iff_le_smul_one_of_nonneg hN (norm_nonneg N)).mp le_rfl)
  exact (opNorm_le_iff_le_smul_one_of_nonneg h0 (norm_nonneg N)).mpr hle

/-- Left-factor operator-norm contraction for positive-product resolvents: for `M, N ≥ 0`,
`‖M ∘L Ring.inverse (1 + N ∘L M)‖ ≤ ‖M‖`. -/
theorem norm_comp_ringInverse_one_add_comp_right_le {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ‖M ∘L Ring.inverse (1 + N ∘L M)‖ ≤ ‖M‖ :=
  norm_comp_ringInverse_one_add_comp_le hN hM

/-- Adjoint-symmetric operator-norm contraction: for `M, N ≥ 0`,
`‖Ring.inverse (1 + N ∘L M) ∘L N‖ ≤ ‖N‖`. -/
theorem norm_ringInverse_one_add_comp_comp_le {M N : H →L[𝕜] H} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ‖Ring.inverse (1 + N ∘L M) ∘L N‖ ≤ ‖N‖ := by
  have h1NM : IsUnit (1 + N ∘L M) := isUnit_one_add_comp_of_nonneg hN hM
  have h1MN : IsUnit (1 + M ∘L N) := isUnit_one_add_comp_of_nonneg hM hN
  have hcomm : Ring.inverse (1 + N ∘L M) ∘L N = N ∘L Ring.inverse (1 + M ∘L N) := by
    have hint : N * (1 + M ∘L N) = (1 + N ∘L M) * N := by
      simp only [mul_def, mul_add, add_mul, mul_one, one_mul, comp_assoc]
    calc Ring.inverse (1 + N ∘L M) ∘L N
        = Ring.inverse (1 + N ∘L M) * N * ((1 + M ∘L N) * Ring.inverse (1 + M ∘L N)) := by
            rw [Ring.mul_inverse_cancel _ h1MN, mul_one, mul_def]
      _ = Ring.inverse (1 + N ∘L M) * (N * (1 + M ∘L N)) * Ring.inverse (1 + M ∘L N) := by
            noncomm_ring
      _ = (Ring.inverse (1 + N ∘L M) * (1 + N ∘L M)) * N * Ring.inverse (1 + M ∘L N) := by
            rw [hint]; noncomm_ring
      _ = N ∘L Ring.inverse (1 + M ∘L N) := by
            rw [Ring.inverse_mul_cancel _ h1NM, one_mul, mul_def]
  rw [hcomm]
  exact norm_comp_ringInverse_one_add_comp_le hM hN

/-- Coercive positive-product resolvent norm bound (Mania–Tu–Recht Lemma 7):
if `0 ≤ N`, `0 < c`, and `c • 1 ≤ M`, then `‖Ring.inverse (1 + N ∘L M)‖ ≤ Real.sqrt (‖M‖ / c)`. -/
theorem norm_ringInverse_one_add_comp_le_sqrt {M N : H →L[𝕜] H} {c : ℝ}
    (hN : 0 ≤ N) (hc : 0 < c) (hM : c • (1 : H →L[𝕜] H) ≤ M) :
    ‖Ring.inverse (1 + N ∘L M)‖ ≤ Real.sqrt (‖M‖ / c) := by
  have hM0 : 0 ≤ M := (real_smul_one_nonneg_of_nonneg hc.le).trans hM
  have hMsa : IsSelfAdjoint M := (nonneg_iff_isPositive.mp hM0).isSelfAdjoint
  have hMsp : IsStrictlyPositive M := isStrictlyPositive_of_smul_one_le hMsa hc hM
  set S := CFC.sqrt M
  set R := invSqrt M
  set U := 1 + S ∘L N ∘L S
  have hU : IsUnit U := isUnit_one_add_cfcSqrt_comp_comp_cfcSqrt (A := M) hN
  have h1NM : IsUnit (1 + N ∘L M) := isUnit_one_add_comp_of_nonneg hN hM0
  have hRS : R * S = 1 := invSqrt_comp_cfcSqrt hMsp
  have hSR : S * R = 1 := cfcSqrt_comp_invSqrt hMsp
  have hSS : S * S = M := cfcSqrt_comp_cfcSqrt hM0
  have hfac : (1 + N ∘L M) * (R * Ring.inverse U * S) = 1 := by
    have h1 : (1 + N ∘L M) * R = R * U := by
      calc (1 + N ∘L M) * R
          = R + N * (S * (S * R)) := by rw [← mul_def, ← hSS]; noncomm_ring
        _ = R + N * S := by rw [hSR, mul_one]
        _ = R + (R * S) * N * S := by rw [hRS, one_mul]
        _ = R * (1 + S * N * S) := by noncomm_ring
        _ = R * U := by simp only [U, mul_def, comp_assoc]
    calc (1 + N ∘L M) * (R * Ring.inverse U * S)
        = ((1 + N ∘L M) * R) * Ring.inverse U * S := by noncomm_ring
      _ = R * (U * Ring.inverse U) * S := by rw [h1]; noncomm_ring
      _ = R * S := by rw [Ring.mul_inverse_cancel U hU, mul_one]
      _ = 1 := hRS
  have hinv_eq : Ring.inverse (1 + N ∘L M) = R ∘L Ring.inverse U ∘L S := by
    calc Ring.inverse (1 + N ∘L M)
        = Ring.inverse (1 + N ∘L M) * ((1 + N ∘L M) * (R * Ring.inverse U * S)) := by
            rw [hfac, mul_one]
      _ = (Ring.inverse (1 + N ∘L M) * (1 + N ∘L M)) * (R * Ring.inverse U * S) := by noncomm_ring
      _ = R ∘L Ring.inverse U ∘L S := by
            rw [Ring.inverse_mul_cancel _ h1NM, one_mul]
            simp only [mul_def, comp_assoc]
  have hposU : 0 ≤ S ∘L N ∘L S :=
    nonneg_iff_isPositive.mpr (isPositive_cfcSqrt_comp_comp_cfcSqrt (A := M) hN)
  have hUinv_norm : ‖Ring.inverse U‖ ≤ 1 :=
    (opNorm_le_iff_le_smul_one_of_nonneg (nonneg_ringInverse_one_add_of_nonneg hposU)
      zero_le_one).mpr (by simpa only [one_smul] using ringInverse_one_add_le_one_of_nonneg hposU)
  have hR_norm : ‖R‖ ≤ (Real.sqrt c)⁻¹ := opNorm_invSqrt_le hc hM
  have hS_norm : ‖S‖ ≤ Real.sqrt ‖M‖ :=
    opNorm_cfcSqrt_le ((opNorm_le_iff_le_smul_one_of_nonneg hM0 (norm_nonneg M)).mp le_rfl)
  rw [hinv_eq]
  calc ‖R ∘L Ring.inverse U ∘L S‖
      ≤ ‖R‖ * ‖Ring.inverse U ∘L S‖ := opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖Ring.inverse U‖ * ‖S‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg R)
    _ ≤ (Real.sqrt c)⁻¹ * (1 * Real.sqrt ‖M‖) := by
        have h1 : ‖Ring.inverse U‖ * ‖S‖ ≤ 1 * Real.sqrt ‖M‖ :=
          mul_le_mul hUinv_norm hS_norm (norm_nonneg S) zero_le_one
        exact mul_le_mul hR_norm h1 (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg c))
    _ = Real.sqrt (‖M‖ / c) := by
        rw [one_mul, Real.sqrt_div (norm_nonneg M), div_eq_inv_mul]

/-- Adjoint-symmetric coercive positive-product resolvent norm bound:
if `0 ≤ N`, `0 < c`, and `c • 1 ≤ M`, then `‖Ring.inverse (1 + M ∘L N)‖ ≤ Real.sqrt (‖M‖ / c)`. -/
theorem norm_ringInverse_one_add_comp_left_le_sqrt {M N : H →L[𝕜] H} {c : ℝ}
    (hN : 0 ≤ N) (hc : 0 < c) (hM : c • (1 : H →L[𝕜] H) ≤ M) :
    ‖Ring.inverse (1 + M ∘L N)‖ ≤ Real.sqrt (‖M‖ / c) := by
  have hM0 : 0 ≤ M := (real_smul_one_nonneg_of_nonneg hc.le).trans hM
  have hMsa : IsSelfAdjoint M := (nonneg_iff_isPositive.mp hM0).isSelfAdjoint
  have hNsa : IsSelfAdjoint N := (nonneg_iff_isPositive.mp hN).isSelfAdjoint
  have hadj : (1 + N ∘L M).adjoint = 1 + M ∘L N := by
    rw [map_add, adjoint_one, adjoint_comp, hMsa.adjoint_eq, hNsa.adjoint_eq]
  have hinv_star : Ring.inverse (1 + M ∘L N) = star (Ring.inverse (1 + N ∘L M)) := by
    rw [← hadj, ← star_eq_adjoint, Ring.inverse_star]
  rw [hinv_star, norm_star]
  exact norm_ringInverse_one_add_comp_le_sqrt hN hc hM

/-- Corollary of `norm_ringInverse_one_add_comp_le_sqrt`: if `0 ≤ N` and `(1 / 2) • 1 ≤ M`, then
`‖Ring.inverse (1 + N ∘L M)‖ ≤ 2 * ‖M‖`. -/
theorem norm_ringInverse_one_add_comp_le_two_mul {M N : H →L[𝕜] H}
    (hN : 0 ≤ N) (hM : (1 / 2 : ℝ) • (1 : H →L[𝕜] H) ≤ M) :
    ‖Ring.inverse (1 + N ∘L M)‖ ≤ 2 * ‖M‖ := by
  have hsqrt := norm_ringInverse_one_add_comp_le_sqrt hN (by norm_num : (0 : ℝ) < 1 / 2) hM
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h0 : Ring.inverse (1 + N ∘L M) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · have hM_ge : (1 / 2 : ℝ) ≤ ‖M‖ := by
      have hM0 : 0 ≤ M := (real_smul_one_nonneg_of_nonneg (by norm_num)).trans hM
      have hle1 : (1 / 2 : ℝ) • (1 : H →L[𝕜] H) ≤ ‖M‖ • (1 : H →L[𝕜] H) :=
        hM.trans ((opNorm_le_iff_le_smul_one_of_nonneg hM0 (norm_nonneg M)).mp le_rfl)
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hq := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle1)).re_inner_nonneg_left x
      have hsmul_re (r : ℝ) :
          RCLike.re ⟪(r • (1 : H →L[𝕜] H)) x, x⟫_𝕜 = r * ‖x‖ ^ 2 := by
        have hsmul : r • (1 : H →L[𝕜] H) = (r : 𝕜) • (1 : H →L[𝕜] H) := by
          rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
            Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
        rw [hsmul, smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
      rw [sub_apply, inner_sub_left, map_sub, hsmul_re, hsmul_re, sub_nonneg] at hq
      exact le_of_mul_le_mul_right hq hpos
    refine hsqrt.trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩

end PositiveProductResolvent

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- The $2 \times 2$ Jordan-block operator `[[1/2, 1], [0, 1/2]]` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def jordanHalfFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0 + x 1, (1 / 2 : ℝ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Pointwise evaluation of `jordanHalfFinTwo`. -/
@[simp, grind =]
theorem jordanHalfFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    jordanHalfFinTwo x = WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0 + x 1, (1 / 2 : ℝ) * x 1] := rfl

private lemma jordanHalfFinTwo_pow_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (jordanHalfFinTwo ^ k) x =
      WithLp.toLp 2
        ![(1 / 2 : ℝ) ^ k * x 0 + (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * x 1,
          (1 / 2 : ℝ) ^ k * x 1] := by
  induction k with
  | zero =>
    ext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, jordanHalfFinTwo_apply]
    ext i
    fin_cases i
    · cases k with
      | zero => simp
      | succ m =>
        dsimp
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    · dsimp
      ring

private lemma opNorm_jordanHalfFinTwo_gt_one : 1 < ‖jordanHalfFinTwo‖ := by
  have hv : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have hle := le_opNorm jordanHalfFinTwo (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))
  rw [hv, mul_one] at hle
  have hval : ‖jordanHalfFinTwo (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [jordanHalfFinTwo_apply]
    norm_num
  have hgt : 1 < ‖jordanHalfFinTwo (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))‖ := by
    nlinarith [norm_nonneg (jordanHalfFinTwo (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)))]
  exact hgt.trans_le hle

private lemma gelfandRadius_jordanHalfFinTwo : gelfandRadius jordanHalfFinTwo = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hr_pos : 0 < r := by linarith
    have hq_lt : (1 / 2 : ℝ) / r < 1 := (div_lt_one hr_pos).mpr hr
    have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ((1 / 2 : ℝ) / r) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((1 / 2 : ℝ) / r) ^ k) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one (by positivity) hq_lt
      have h2 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) / r) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
      simpa [add_mul] using h1.add h2
    obtain ⟨B, hB⟩ := (hlim.bddAbove_range : BddAbove _)
    have hB0 : 0 ≤ max B 1 := by positivity
    refine gelfandRadius_le_of_bound (C := 4 * max B 1) hr_pos.le fun k ↦ ?_
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hk_le : ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ max B 1 * r ^ k := by
      have hmem : ((k : ℝ) + 1) * ((1 / 2 : ℝ) / r) ^ k ≤ max B 1 :=
        (hB ⟨k, rfl⟩).trans (le_max_left B 1)
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hr_pos k)] at hmem
      exact hmem
    have hcoef : (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤ 2 * (max B 1 * r ^ k) := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        positivity
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hstep : ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m =
            2 * (((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [pow_succ]; ring
        rw [hstep]
        have hle1 : ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤
            (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
          gcongr; linarith
        linarith [hk_le]
    have hhalf_le : (1 / 2 : ℝ) ^ k ≤ max B 1 * r ^ k := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
        le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact h1.trans hk_le
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [jordanHalfFinTwo_pow_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hbound1 : ((1 / 2 : ℝ) ^ k * x 0 + (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * x 1) ^ 2 ≤
        2 * ((1 / 2 : ℝ) ^ k) ^ 2 * (x 0) ^ 2 +
          2 * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) ^ 2 * (x 1) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k * x 0 - (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * x 1)]
    have hsq1 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (max B 1 * r ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf_le 2
    have hsq2 : ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) ^ 2 ≤ (2 * (max B 1 * r ^ k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcoef 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (max B 1 * r ^ k)]
  · refine ge_of_tendsto' (tendsto_gelfandRadius' jordanHalfFinTwo) fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr k.pos
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (norm_nonneg _) hk, Real.rpow_natCast]
    have he0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have hle := le_opNorm (jordanHalfFinTwo ^ (k : ℕ)) (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    rw [he0, mul_one] at hle
    have hval : ‖(jordanHalfFinTwo ^ (k : ℕ)) (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))‖ =
        (1 / 2 : ℝ) ^ (k : ℕ) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [jordanHalfFinTwo_pow_apply]
    exact hval ▸ hle

/-- **Non-normal discrete Lyapunov witness on `EuclideanSpace ℝ (Fin 2)`.**
The Jordan block `L = [[1/2, 1], [0, 1/2]]` satisfies `1 < ‖L‖`, `gelfandRadius L = 1 / 2 < 1`,
`IsUnit (steinOp L)`, and `‖steinInv L‖ ≤ (L.stabilityConst (3 / 4)) ^ 2 / (1 - (3 / 4) ^ 2)`. -/
theorem witness_jordan_steinOp_finTwo :
    1 < ‖jordanHalfFinTwo‖ ∧
      gelfandRadius jordanHalfFinTwo = 1 / 2 ∧
      IsUnit (steinOp jordanHalfFinTwo) ∧
      ‖steinInv jordanHalfFinTwo‖ ≤
        (jordanHalfFinTwo.stabilityConst (3 / 4)) ^ 2 / (1 - (3 / 4 : ℝ) ^ 2) := by
  have hgr : gelfandRadius jordanHalfFinTwo = 1 / 2 := gelfandRadius_jordanHalfFinTwo
  have hlt1 : gelfandRadius jordanHalfFinTwo < 1 := by rw [hgr]; norm_num
  have hlt34 : gelfandRadius jordanHalfFinTwo < 3 / 4 := by rw [hgr]; norm_num
  exact ⟨opNorm_jordanHalfFinTwo_gt_one, hgr, isUnit_steinOp hlt1,
    norm_steinInv_le_of_gelfandRadius_lt hlt34 (by norm_num)⟩

/-- **Sharpness of `gelfandRadius L < 1` in `isUnit_steinOp`.**
On `EuclideanSpace ℝ (Fin 2)`, `L = 1` satisfies `gelfandRadius 1 = 1`, `steinOp 1 = 0`, and
`¬ IsUnit (steinOp 1)`. -/
theorem witness_identity_steinOp_not_isUnit_finTwo :
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
    gelfandRadius L = 1 ∧ steinOp L = 0 ∧ ¬ IsUnit (steinOp L) := by
  intro L
  have hgr : gelfandRadius L = 1 := gelfandRadius_one
  have hzero : steinOp L = 0 := by
    ext X x i
    simp [L, adjoint_one]
  have hnot : ¬ IsUnit (steinOp L) := by
    rw [hzero]
    exact not_isUnit_zero
  exact ⟨hgr, hzero, hnot⟩

/-- The rank-one positive semidefinite operator `[[1, 1], [1, 1]]` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def psdRankOneDiagFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Pointwise evaluation of `psdRankOneDiagFinTwo`. -/
@[simp, grind =]
theorem psdRankOneDiagFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    psdRankOneDiagFinTwo x = WithLp.toLp 2 ![x 0 + x 1, x 0 + x 1] := rfl

private lemma psdRankOneDiagFinTwo_nonneg : 0 ≤ psdRankOneDiagFinTwo := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, psdRankOneDiagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real, psdRankOneDiagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1)]

/-- **Non-commuting positive-product resolvent witness on `EuclideanSpace ℝ (Fin 2)`.**
The operators `M = diag(1, 2)` and `N = [[1, 1], [1, 1]]` are nonnegative, do not commute, and
satisfy `IsUnit (1 + M ∘L N)`, `0 ≤ N ∘L Ring.inverse (1 + M ∘L N) ≤ N`,
`‖N ∘L Ring.inverse (1 + M ∘L N)‖ ≤ ‖N‖`, and `‖Ring.inverse (1 + N ∘L M)‖ ≤ Real.sqrt ‖M‖`. -/
theorem witness_noncommuting_positive_resolvent_finTwo :
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagFinTwo 1 2
    let N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := psdRankOneDiagFinTwo
    0 ≤ M ∧ 0 ≤ N ∧ M ∘L N ≠ N ∘L M ∧
      IsUnit (1 + M ∘L N) ∧
      0 ≤ N ∘L Ring.inverse (1 + M ∘L N) ∧
      N ∘L Ring.inverse (1 + M ∘L N) ≤ N ∧
      ‖N ∘L Ring.inverse (1 + M ∘L N)‖ ≤ ‖N‖ ∧
      ‖Ring.inverse (1 + N ∘L M)‖ ≤ Real.sqrt (‖M‖ / 1) := by
  intro M N
  have hM1 : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ M := by
    rw [le_def, isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [M, coe_coe, sub_apply, diagFinTwo_apply, smul_apply, one_apply_eq_self,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [M, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, diagFinTwo_apply,
        smul_apply, one_apply_eq_self, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hM0 : 0 ≤ M := by
    have h01 : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
        (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [one_smul, nonneg_iff_isPositive]
      exact isPositive_one
    exact h01.trans hM1
  have hN0 : 0 ≤ N := psdRankOneDiagFinTwo_nonneg
  have hnc : M ∘L N ≠ N ∘L M := by
    intro hEq
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hEq (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)))
    simp only [M, N, comp_apply, diagFinTwo_apply, psdRankOneDiagFinTwo_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h
  exact ⟨hM0, hN0, hnc,
    isUnit_one_add_comp_of_nonneg hM0 hN0,
    nonneg_comp_ringInverse_one_add_comp hM0 hN0,
    comp_ringInverse_one_add_comp_le hM0 hN0,
    norm_comp_ringInverse_one_add_comp_le hM0 hN0,
    norm_ringInverse_one_add_comp_le_sqrt hN0 zero_lt_one hM1⟩

end ConcreteWitnesses

end ContinuousLinearMap
