module

public import PaperLib.Analysis.Semigroups.Balakrishnan.Basic

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# Balakrishnan Fractional Inverse Powers of Semigroup Generators

This module develops general negative fractional powers $(-A)^{-r}$ ($r \ge 0$) from the
Balakrishnan inverse powers on $(0, 1)$ constructed in
`PaperLib.Analysis.Semigroups.Balakrishnan.Basic`, establishing the full additive semigroup law,
commutativity with resolvents and the semigroup, higher-order moment interpolation, and
off-real resolvent product bounds:

* `StronglyContinuousSemigroup.negPow`: for every real $r \ge 0$ (and $0$ for $r < 0$),
  $(-A)^{-r} = R(0, A)^{\lfloor r \rfloor} \circ (-A)^{-(r - \lfloor r \rfloor)}$.
* Semigroup laws: `negPow_add` ($(-A)^{-r_1} \circ (-A)^{-r_2} = (-A)^{-(r_1 + r_2)}$ for all
  $r_1, r_2 \ge 0$) and `negPow_pow`.
* Commutativity: `resolvent_negPow_comm` and `realOperator_negPow_comm`.
* Higher-order moment interpolation `norm_resolvent_zero_apply_le_interp` for all $r \ge 1$.
* Resolvent product bound `norm_resolvent_comp_negPow_le`: for $0 \le r \le 1$, any
  $z \in \rho(A)$ with $\mathrm{Im}\,z \ne 0$ satisfies
  $$\|R(z, A) \circ (-A)^{-r}\| \le C |\mathrm{Im}\,z|^{-r} (1 + \|R(z, A)\|).$$
* Nontrivial concrete witness on $\mathbb{C}$ evaluating `negPow` for $S(t) = e^{-t} I$
  (`negPow_expNegOne_eq_id`).

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.negPow`,
  `negPow_def`, `negPow_zero`, `negPow_natCast`, `negPow_eq_balakrishnanInv`, `negPow_add`,
  `negPow_pow`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_negPow_comm`,
  `realOperator_negPow_comm`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_resolvent_zero_apply_le_interp`,
  `norm_resolvent_comp_negPow_le`
* `TauCeti.Semigroups.negPow_expNegOne_eq_id`
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Scalar tail integral and resolvent positivity helper -/

section Helpers

private lemma integrableOn_rpow_neg_div_add_Ioi {θ a : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) : IntegrableOn (fun s : ℝ ↦ s ^ (-θ) / (a + s)) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a from Set.ext fun x ↦
    ⟨fun hx ↦ (lt_or_ge x a).imp (⟨hx, ·⟩) fun hax ↦ hax,
     fun h ↦ h.elim And.left (lt_of_lt_of_le ha)⟩]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ ↦ a⁻¹ * s ^ (-θ)) (Ioo 0 a) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a⁻¹
    refine h1.mono' (ContinuousOn.aestronglyMeasurable (fun s hs ↦
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.1.ne')).div
        (continuousAt_const.add continuousAt_id)
        (show a + s ≠ 0 by linarith [hs.1])).continuousWithinAt) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by linarith [hs.1])),
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (by linarith [hs.1]))
      (Real.rpow_nonneg hs.1.le _)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) ha).mono'
      (ContinuousOn.aestronglyMeasurable (fun s hs ↦
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (lt_trans ha hs).ne')).div
          (continuousAt_const.add continuousAt_id)
          (show a + s ≠ 0 by linarith [mem_Ioi.mp hs])).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans ha hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by linarith)),
      Real.rpow_sub hs0, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)

private lemma integral_rpow_neg_div_one_add_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫ s in Ioi (0 : ℝ), s ^ (-θ) / (1 + s) ≤ 1 / (1 - θ) + 1 / θ := by
  have hint := integrableOn_rpow_neg_div_add_Ioi hθ0 hθ1 zero_lt_one
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hp1 : ∫ s in Ioc 0 1, s ^ (-θ) / (1 + s) ≤ 1 / (1 - θ) := by
    have hi1 : IntegrableOn (fun s : ℝ ↦ s ^ (-θ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hi1 measurableSet_Ioc
      fun s hs ↦ div_le_self (Real.rpow_nonneg hs.1.le _) (by linarith [hs.1])).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < -θ)),
      Real.zero_rpow (by linarith : -θ + 1 ≠ 0), Real.one_rpow, sub_zero]; ring
  have hp2 : ∫ s in Ioi 1, s ^ (-θ) / (1 + s) ≤ 1 / θ := by
    have hi2 := integrableOn_Ioi_rpow_of_lt (by linarith : -θ - 1 < -1) zero_lt_one
    refine (setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one)) hi2 measurableSet_Ioi
      fun s hs ↦ ?_).trans (le_of_eq ?_)
    · have hs0 : 0 < s := lt_trans zero_lt_one hs
      rw [Real.rpow_sub hs0, Real.rpow_one]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) hs0 (by linarith)
    · rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]; ring
  linarith

private lemma resolvent_zero_pos_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {z : X} (hz0 : z ≠ 0) : 0 < ‖LinearPMap.resolvent (S.complexGenerator hS) 0 z‖ := by
  set A := S.complexGenerator hS
  refine norm_pos_iff.mpr fun hRz ↦ hz0 ?_
  have hbij := LinearPMap.smul_sub_apply_resolvent h0 z
  have hsub : (⟨A.resolvent 0 z, LinearPMap.resolvent_mem_domain h0 z⟩ : A.domain) = 0 :=
    Subtype.ext hRz
  simpa [hsub] using hbij.symm

end Helpers

/-! ### Section 2: General negative fractional powers, semigroup law, and moment interpolation -/

section NegPow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **General negative fractional power** `(-A)^{-r}` (`negPow S hS r : X →L[ℂ] X`) for every
real `r ≥ 0` (and `0` for `r < 0`), combining integer powers of `R(0, A)` with
`balakrishnanInv` on the fractional part `r - ⌊r⌋₊`. -/
def negPow (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (r : ℝ) : X →L[ℂ] X :=
  if r < 0 then 0
  else if r - (⌊r⌋₊ : ℝ) = 0 then
    LinearPMap.resolvent (S.complexGenerator hS) 0 ^ ⌊r⌋₊
  else
    (LinearPMap.resolvent (S.complexGenerator hS) 0 ^ ⌊r⌋₊) ∘L
      S.balakrishnanInv hS (r - (⌊r⌋₊ : ℝ))

omit [CompleteSpace X] in
/-- Definitional unfolding of `negPow`. -/
theorem negPow_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (r : ℝ) :
    S.negPow hS r =
      if r < 0 then 0
      else if r - (⌊r⌋₊ : ℝ) = 0 then
        LinearPMap.resolvent (S.complexGenerator hS) 0 ^ ⌊r⌋₊
      else
        (LinearPMap.resolvent (S.complexGenerator hS) 0 ^ ⌊r⌋₊) ∘L
          S.balakrishnanInv hS (r - (⌊r⌋₊ : ℝ)) := (rfl)

omit [CompleteSpace X] in
/-- At `r = 0`, `negPow S hS 0` is the identity operator `ContinuousLinearMap.id ℂ X`. -/
@[simp, grind =]
theorem negPow_zero (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.negPow hS 0 = ContinuousLinearMap.id ℂ X := by
  simp [negPow_def, ContinuousLinearMap.one_def]

omit [CompleteSpace X] in
/-- At natural integer exponents `n : ℕ`, `negPow S hS n = R(0, A) ^ n`. -/
@[simp, grind =]
theorem negPow_natCast (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) :
    S.negPow hS (n : ℝ) = LinearPMap.resolvent (S.complexGenerator hS) 0 ^ n := by
  simp [negPow_def, not_lt.mpr (Nat.cast_nonneg n)]

omit [CompleteSpace X] in
/-- For `0 < θ < 1`, `negPow S hS θ` coincides with `balakrishnanInv S hS θ`. -/
theorem negPow_eq_balakrishnanInv (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    S.negPow hS θ = S.balakrishnanInv hS θ := by
  simp [negPow_def, not_lt.mpr hθ0.le, Nat.floor_eq_zero.mpr hθ1, hθ0.ne',
    ContinuousLinearMap.one_def]

omit [CompleteSpace X] in
private lemma resolvent_comm_pow {A : X →ₗ.[ℂ] X} {z w : ℂ}
    (hz : z ∈ A.continuousResolventSet) (hw : w ∈ A.continuousResolventSet) (n : ℕ) :
    A.resolvent z ∘L (A.resolvent w ^ n) = (A.resolvent w ^ n) ∘L A.resolvent z := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc, LinearPMap.resolvent_comm hz hw,
      ← ContinuousLinearMap.comp_assoc]

/-- `R(z, A)` commutes with `negPow S hS r` for every `z ∈ ρ(A)` and `r : ℝ`. -/
theorem resolvent_negPow_comm {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {z : ℂ} (hz : z ∈ (S.complexGenerator hS).continuousResolventSet) (r : ℝ) :
    LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.negPow hS r =
      S.negPow hS r ∘L LinearPMap.resolvent (S.complexGenerator hS) z := by
  rw [negPow_def]; split_ifs with hr hθ
  · simp
  · exact resolvent_comm_pow hz h0 ⌊r⌋₊
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (not_lt.mp hr))) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [← ContinuousLinearMap.comp_assoc, resolvent_comm_pow hz h0 ⌊r⌋₊,
      ContinuousLinearMap.comp_assoc, resolvent_balakrishnanInv_comm hS hb h0 hz hθ0 hθ1,
      ← ContinuousLinearMap.comp_assoc]

/-- `S(t)` commutes with `negPow S hS r` for every `t : ℝ` and `r : ℝ`. -/
theorem realOperator_negPow_comm {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) (r t : ℝ) (x : X) :
    S.realOperator t (S.negPow hS r x) = S.negPow hS r (S.realOperator t x) := by
  have hpow : ∀ (n : ℕ) (y : X),
      S.realOperator t ((LinearPMap.resolvent (S.complexGenerator hS) 0 ^ n) y) =
        (LinearPMap.resolvent (S.complexGenerator hS) 0 ^ n) (S.realOperator t y) := fun n ↦ by
    induction n with
    | zero => intro y; simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      intro y; rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        S.realOperator_resolvent_comm hS h0 t y, ContinuousLinearMap.comp_apply]
  rw [negPow_def]; split_ifs with hr hθ
  · simp
  · exact hpow ⌊r⌋₊ x
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le (not_lt.mp hr))) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [ContinuousLinearMap.comp_apply, hpow,
      realOperator_balakrishnanInv_comm hS hb h0 hθ0 hθ1 t x, ContinuousLinearMap.comp_apply]

private lemma balakrishnanInv_comp_gt_one {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv1 : v < 1) (huv : 1 < u + v) :
    S.balakrishnanInv hS u ∘L S.balakrishnanInv hS v =
      LinearPMap.resolvent (S.complexGenerator hS) 0 ∘L S.balakrishnanInv hS (u + v - 1) := by
  have hsum : (1 - u) + (u + v - 1) = v := by ring
  have hsplit := balakrishnanInv_comp_add hS hb h0 (sub_pos.mpr hu1) (sub_pos.mpr huv)
    (hsum.symm ▸ hv1)
  rw [hsum] at hsplit
  rw [← hsplit, ← ContinuousLinearMap.comp_assoc, balakrishnanInv_comp_sub_one hS hb h0 hu0 hu1]

/-- **Semigroup law for `negPow`**: for all `r₁ ≥ 0` and `r₂ ≥ 0`,
`negPow S hS r₁ ∘L negPow S hS r₂ = negPow S hS (r₁ + r₂)`. -/
theorem negPow_add {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    S.negPow hS r₁ ∘L S.negPow hS r₂ = S.negPow hS (r₁ + r₂) := by
  set R := LinearPMap.resolvent (S.complexGenerator hS) 0
  have hR_comm_J : ∀ (n : ℕ) {θ : ℝ}, 0 < θ → θ < 1 →
      (R ^ n) ∘L S.balakrishnanInv hS θ = S.balakrishnanInv hS θ ∘L (R ^ n) := by
    intro n θ h0' h1'
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
        resolvent_balakrishnanInv_comm hS hb h0 h0 h0' h1', ← ContinuousLinearMap.comp_assoc,
        ih, ContinuousLinearMap.comp_assoc]
  have hpow_mul : ∀ m n : ℕ, (R ^ m) ∘L (R ^ n) = R ^ (m + n) := fun m n ↦ by
    rw [← ContinuousLinearMap.mul_def, ← pow_add]
  have hneg_nat_add : ∀ (n : ℕ) {θ : ℝ}, 0 ≤ θ → θ < 1 →
      S.negPow hS ((n : ℝ) + θ) =
        if θ = 0 then R ^ n else (R ^ n) ∘L S.balakrishnanInv hS θ := fun n {θ} hθ0 hθ1 ↦ by
    have hfl : ⌊(n : ℝ) + θ⌋₊ = n :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
    simp only [negPow_def, not_lt.mpr (by positivity : 0 ≤ (n : ℝ) + θ), ↓reduceIte, hfl,
      add_sub_cancel_left, R]
  set n₁ := ⌊r₁⌋₊; set n₂ := ⌊r₂⌋₊; set θ₁ := r₁ - (n₁ : ℝ); set θ₂ := r₂ - (n₂ : ℝ)
  have hθ₁_nn : 0 ≤ θ₁ := sub_nonneg.mpr (Nat.floor_le hr₁)
  have hθ₁_lt : θ₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r₁)
  have hθ₂_nn : 0 ≤ θ₂ := sub_nonneg.mpr (Nat.floor_le hr₂)
  have hθ₂_lt : θ₂ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r₂)
  rw [show r₁ = (n₁ : ℝ) + θ₁ by dsimp [θ₁]; ring, show r₂ = (n₂ : ℝ) + θ₂ by dsimp [θ₂]; ring,
    hneg_nat_add n₁ hθ₁_nn hθ₁_lt, hneg_nat_add n₂ hθ₂_nn hθ₂_lt]
  by_cases h1 : θ₁ = 0
  · by_cases h2 : θ₂ = 0
    · simp only [h1, h2, ↓reduceIte, add_zero]
      rw [show (n₁ : ℝ) + (n₂ : ℝ) = ((n₁ + n₂ : ℕ) : ℝ) by push_cast; ring,
        S.negPow_natCast hS, hpow_mul]
    · simp only [h1, h2, ↓reduceIte, add_zero]
      rw [show (n₁ : ℝ) + ((n₂ : ℝ) + θ₂) = ((n₁ + n₂ : ℕ) : ℝ) + θ₂ by push_cast; ring,
        hneg_nat_add (n₁ + n₂) hθ₂_nn hθ₂_lt]
      simp only [h2, ↓reduceIte, ← ContinuousLinearMap.comp_assoc, hpow_mul]
  · have hθ₁_pos : 0 < θ₁ := lt_of_le_of_ne hθ₁_nn (Ne.symm h1)
    by_cases h2 : θ₂ = 0
    · simp only [h1, h2, ↓reduceIte, add_zero]
      rw [show (n₁ : ℝ) + θ₁ + (n₂ : ℝ) = ((n₁ + n₂ : ℕ) : ℝ) + θ₁ by push_cast; ring,
        hneg_nat_add (n₁ + n₂) hθ₁_nn hθ₁_lt]
      simp only [h1, ↓reduceIte]
      rw [ContinuousLinearMap.comp_assoc, ← hR_comm_J n₂ hθ₁_pos hθ₁_lt,
        ← ContinuousLinearMap.comp_assoc, hpow_mul]
    · have hθ₂_pos : 0 < θ₂ := lt_of_le_of_ne hθ₂_nn (Ne.symm h2)
      simp only [h1, h2, ↓reduceIte]
      have hcomm_mid :
          ((R ^ n₁) ∘L S.balakrishnanInv hS θ₁) ∘L ((R ^ n₂) ∘L S.balakrishnanInv hS θ₂) =
            (R ^ (n₁ + n₂)) ∘L (S.balakrishnanInv hS θ₁ ∘L S.balakrishnanInv hS θ₂) := by
        rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
          (S.balakrishnanInv hS θ₁), ← hR_comm_J n₂ hθ₁_pos hθ₁_lt]
        simp only [← ContinuousLinearMap.comp_assoc, hpow_mul]
      rw [hcomm_mid]
      rcases lt_trichotomy (θ₁ + θ₂) 1 with hlt | heq | hgt
      · rw [balakrishnanInv_comp_add hS hb h0 hθ₁_pos hθ₂_pos hlt,
          show (n₁ : ℝ) + θ₁ + ((n₂ : ℝ) + θ₂) = ((n₁ + n₂ : ℕ) : ℝ) + (θ₁ + θ₂) by
            push_cast; ring,
          hneg_nat_add (n₁ + n₂) (add_pos hθ₁_pos hθ₂_pos).le hlt]
        simp only [(add_pos hθ₁_pos hθ₂_pos).ne', ↓reduceIte]
      · rw [show θ₂ = 1 - θ₁ by linarith, balakrishnanInv_comp_sub_one hS hb h0 hθ₁_pos hθ₁_lt,
          show (n₁ : ℝ) + θ₁ + ((n₂ : ℝ) + (1 - θ₁)) = ((n₁ + n₂ + 1 : ℕ) : ℝ) by
            push_cast; ring,
          S.negPow_natCast hS, pow_succ, ContinuousLinearMap.mul_def]
      · have hcomp_gt : S.balakrishnanInv hS θ₁ ∘L S.balakrishnanInv hS θ₂ =
            R ∘L S.balakrishnanInv hS (θ₁ + θ₂ - 1) :=
          balakrishnanInv_comp_gt_one hS hb h0 hθ₁_pos hθ₁_lt hθ₂_lt hgt
        have hR_succ : (R ^ (n₁ + n₂)) ∘L R = R ^ (n₁ + n₂ + 1) := by
          rw [pow_succ, ContinuousLinearMap.mul_def]
        rw [hcomp_gt, ← ContinuousLinearMap.comp_assoc, hR_succ,
          show (n₁ : ℝ) + θ₁ + ((n₂ : ℝ) + θ₂) =
            ((n₁ + n₂ + 1 : ℕ) : ℝ) + (θ₁ + θ₂ - 1) by push_cast; ring,
          hneg_nat_add (n₁ + n₂ + 1) (sub_pos.mpr hgt).le (by linarith)]
        simp only [(sub_pos.mpr hgt).ne', ↓reduceIte]

/-- Natural-number power law for `negPow`: for `r ≥ 0` and `m : ℕ`,
`(negPow S hS r) ^ m = negPow S hS (m * r)`. -/
theorem negPow_pow {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    S.negPow hS r ^ m = S.negPow hS ((m : ℝ) * r) := by
  induction m with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih, negPow_add hS hb h0 (by positivity) hr]
    congr 1; push_cast; ring

private lemma norm_resolvent_zero_le_sq_half {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) (z : X) :
    ‖LinearPMap.resolvent (S.complexGenerator hS) 0 z‖ ≤
      (1 + 2 * M) ^ 4 *
        ‖(LinearPMap.resolvent (S.complexGenerator hS) 0 ^ 2) z‖ ^ (1 / 2 : ℝ) *
        ‖z‖ ^ (1 / 2 : ℝ) := by
  set R := (S.complexGenerator hS).resolvent 0
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hRz_pos : 0 < ‖R z‖ := resolvent_zero_pos_of_ne_zero hS h0 hz0
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  set J := S.balakrishnanInv hS (1 / 2)
  have hJJ : J (J z) = R z := by
    have hcomp := balakrishnanInv_comp_sub_one hS hb h0 hhalf0 hhalf1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp; exact congrArg (· z) hcomp
  have hcomm : R (J z) = J (R z) :=
    congrArg (· z) (resolvent_balakrishnanInv_comm hS hb h0 h0 hhalf0 hhalf1)
  set K := 1 + 2 * M
  have hK_pos : 0 < K := by positivity
  have h1 : ‖R z‖ ≤ K * ‖J (R z)‖ ^ (1 / 2 : ℝ) * ‖J z‖ ^ (1 / 2 : ℝ) := by
    have h := norm_balakrishnanInv_apply_le hS hb h0 hhalf0 hhalf1 (J z)
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h; simpa only [J, R, K, hJJ, hcomm] using h
  have h2_pow : ‖J (R z)‖ ^ (1 / 2 : ℝ) ≤
      K ^ (1 / 2 : ℝ) * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ) := by
    have h := norm_balakrishnanInv_apply_le hS hb h0 hhalf0 hhalf1 (R z)
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
      show (S.complexGenerator hS).resolvent 0 (R z) = (R ^ 2) z by
        change R (R z) = (R ^ 2) z; rw [sq, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]] at h
    refine (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hRz_pos.le]; norm_num
  have h3_pow : ‖J z‖ ^ (1 / 2 : ℝ) ≤
      K ^ (1 / 2 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    have h := norm_balakrishnanInv_apply_le hS hb h0 hhalf0 hhalf1 z
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    refine (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_mul hRz_pos.le, ← Real.rpow_mul hz_pos.le]; norm_num
  have hcomb : ‖R z‖ ≤ K ^ 2 * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 2 : ℝ) *
      ‖z‖ ^ (1 / 4 : ℝ) := by
    refine h1.trans ((by gcongr : K * ‖J (R z)‖ ^ (1 / 2 : ℝ) * ‖J z‖ ^ (1 / 2 : ℝ) ≤
      K * (K ^ (1 / 2 : ℝ) * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ)) *
        (K ^ (1 / 2 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ))).trans (le_of_eq ?_))
    have hK_sq : K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = K := by rw [← Real.rpow_add hK_pos]; norm_num
    have hR_half : ‖R z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ) = ‖R z‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hRz_pos]; norm_num
    calc K * (K ^ (1 / 2 : ℝ) * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ)) *
            (K ^ (1 / 2 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ))
        = K * (K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) *
            (‖R z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 4 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := by ring
      _ = K ^ 2 * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖R z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
            rw [hK_sq, hR_half]; ring
  have hhalf_cancel : ‖R z‖ ^ (1 / 2 : ℝ) ≤
      K ^ 2 * ‖(R ^ 2) z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hRz_pos (1 / 2 : ℝ))
    rw [← Real.rpow_add hRz_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hcomb.trans_eq (by ring)
  have hsq := Real.rpow_le_rpow (by positivity) hhalf_cancel (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← Real.rpow_mul hRz_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast K 2, ← Real.rpow_mul hK_pos.le,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hz_pos.le,
    show ((2 : ℕ) : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at hsq

private lemma norm_resolvent_zero_le_pow_interp {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) :
    ∀ n : ℕ, 1 ≤ n → ∃ C > 0, ∀ y : X,
      ‖LinearPMap.resolvent (S.complexGenerator hS) 0 y‖ ≤
        C * ‖(LinearPMap.resolvent (S.complexGenerator hS) 0 ^ n) y‖ ^ (1 / (n : ℝ)) *
          ‖y‖ ^ (1 - 1 / (n : ℝ)) := by
  set R := (S.complexGenerator hS).resolvent 0
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set K := (1 + 2 * M) ^ 4
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨1, zero_lt_one, fun y ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Cn, hCn_pos, hCn⟩ := ih (Nat.le_add_left 1 m)
    set k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨(K * Cn ^ (1 / 2 : ℝ)) ^ ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)),
      by positivity, fun z ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; rw [ContinuousLinearMap.map_zero, norm_zero]; positivity
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hRz_pos : 0 < ‖R z‖ := resolvent_zero_pos_of_ne_zero hS h0 hz0
    have hstep := hCn (R z)
    change ‖R (R z)‖ ≤ Cn * ‖(R ^ k) (R z)‖ ^ (1 / (k : ℝ)) * ‖R z‖ ^ (1 - 1 / (k : ℝ)) at hstep
    rw [show R (R z) = (R ^ 2) z by rw [sq, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply],
      show (R ^ k) (R z) = (R ^ (k + 1)) z by change (R ^ k * R) z = _; rw [← pow_succ]] at hstep
    have hstep_half : ‖(R ^ 2) z‖ ^ (1 / 2 : ℝ) ≤
        Cn ^ (1 / 2 : ℝ) * ‖(R ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) *
          ‖R z‖ ^ ((1 - 1 / (k : ℝ)) / 2) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hstep (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCn_pos.le (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hRz_pos.le]
      congr 2 <;> · congr 1; ring
    have hcomb : ‖R z‖ ≤ (K * Cn ^ (1 / 2 : ℝ)) *
        ‖(R ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) * ‖z‖ ^ (1 / 2 : ℝ) *
        ‖R z‖ ^ ((1 - 1 / (k : ℝ)) / 2) :=
      (norm_resolvent_zero_le_sq_half hS hb h0 z).trans
        ((by gcongr : K * ‖(R ^ 2) z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) ≤
          K * (Cn ^ (1 / 2 : ℝ) * ‖(R ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) *
            ‖R z‖ ^ ((1 - 1 / (k : ℝ)) / 2)) * ‖z‖ ^ (1 / 2 : ℝ)).trans_eq (by ring))
    have hdiv : ‖R z‖ ^ (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) ≤
        (K * Cn ^ (1 / 2 : ℝ)) * ‖(R ^ (k + 1)) z‖ ^ (1 / (2 * (k : ℝ))) *
          ‖z‖ ^ (1 / 2 : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hRz_pos ((1 - 1 / (k : ℝ)) / 2))
      rw [← Real.rpow_add hRz_pos,
        show (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) + ((1 - 1 / (k : ℝ)) / 2) = 1 by
          push_cast; field_simp [hk_pos.ne']; ring, Real.rpow_one]
      exact hcomb
    have hpow := Real.rpow_le_rpow (by positivity) hdiv
      (by positivity : 0 ≤ (2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ))
    rwa [← Real.rpow_mul hRz_pos.le,
      show (((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 by
        field_simp [hk_pos.ne', hk1_pos.ne'],
      Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hz_pos.le,
      show (1 / (2 * (k : ℝ))) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) by
        field_simp [hk_pos.ne', hk1_pos.ne'],
      show (1 / 2 : ℝ) * ((2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) = 1 - 1 / ((k + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hk1_pos.ne']; ring] at hpow

/-- **Moment interpolation inequality** (`norm_resolvent_zero_apply_le_interp`):
for every real `r ≥ 1`, a uniformly bounded complex-linear semigroup `S` with `0 ∈ ρ(A)`
admits `C > 0` such that `‖R(0, A) y‖ ≤ C * ‖(-A)^{-r} y‖ ^ (1 / r) * ‖y‖ ^ (1 - 1 / r)`
for all `y ∈ X`. -/
theorem norm_resolvent_zero_apply_le_interp {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ y : X,
      ‖LinearPMap.resolvent (S.complexGenerator hS) 0 y‖ ≤
        C * ‖S.negPow hS r y‖ ^ (1 / r) * ‖y‖ ^ (1 - 1 / r) := by
  set R := (S.complexGenerator hS).resolvent 0
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set n : ℕ := ⌊r⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff hr_pos.le).mpr (by simpa using hr)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨Cn, hCn_pos, hCn⟩ := norm_resolvent_zero_le_pow_interp hS hb h0 n hn1
  set θ : ℝ := r - (n : ℝ)
  by_cases hθ : θ = 0
  · exact ⟨Cn, hCn_pos, fun y ↦ by rw [sub_eq_zero.mp hθ, S.negPow_natCast hS n]; exact hCn y⟩
  · have hθ0 : 0 < θ := lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le hr_pos.le)) (Ne.symm hθ)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
    have h1θ1 : 1 - θ < 1 := by linarith
    set K := 1 + 2 * M
    have hK_pos : 0 < K := by positivity
    set γ : ℝ := (r - 1) / (n : ℝ)
    have hγ_nonneg : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hr) hn_pos.le
    set p : ℝ := (n : ℝ) / ((1 - θ) * r)
    have hp_pos : 0 < p := by positivity
    refine ⟨(K * Cn ^ (1 - θ) * K ^ γ) ^ p, by positivity, fun y ↦ ?_⟩
    have hneg_eq : S.negPow hS r y = (R ^ n) (S.balakrishnanInv hS θ y) := by
      simp [negPow_def, not_lt.mpr hr_pos.le, hθ, R, n, θ]
    by_cases hy0 : y = 0
    · subst hy0; rw [ContinuousLinearMap.map_zero, norm_zero]; positivity
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hRy_pos : 0 < ‖R y‖ := resolvent_zero_pos_of_ne_zero hS h0 hy0
    set Jθ := S.balakrishnanInv hS θ
    have hcomp : S.balakrishnanInv hS (1 - θ) (Jθ y) = R y := by
      have hc := balakrishnanInv_comp_sub_one hS hb h0 h1θ0 h1θ1
      rw [sub_sub_cancel] at hc; exact congrArg (· y) hc
    have hb1 : ‖R y‖ ≤ K * ‖R (Jθ y)‖ ^ (1 - θ) * ‖Jθ y‖ ^ θ := by
      have h := norm_balakrishnanInv_apply_le hS hb h0 h1θ0 h1θ1 (Jθ y)
      rw [sub_sub_cancel] at h; simpa only [R, K, hcomp] using h
    have hb2_pow : ‖R (Jθ y)‖ ^ (1 - θ) ≤
        Cn ^ (1 - θ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖Jθ y‖ ^ ((1 - 1 / (n : ℝ)) * (1 - θ)) := by
      have hb2 : ‖R (Jθ y)‖ ≤ Cn * ‖S.negPow hS r y‖ ^ (1 / (n : ℝ)) *
          ‖Jθ y‖ ^ (1 - 1 / (n : ℝ)) := by rw [hneg_eq]; exact hCn (Jθ y)
      refine (Real.rpow_le_rpow (norm_nonneg _) hb2 h1θ0.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCn_pos.le (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 2; congr 1; ring
    have hJθ_pos : 0 < ‖Jθ y‖ := by
      by_contra hle
      have hR0 : R y = 0 := by
        rw [← hcomp, norm_le_zero_iff.mp (not_lt.mp hle), ContinuousLinearMap.map_zero]
      exact hRy_pos.ne' (by rw [hR0, norm_zero])
    have hmid : ‖R y‖ ≤ K * Cn ^ (1 - θ) *
        ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * ‖Jθ y‖ ^ γ := by
      refine hb1.trans ((by gcongr : K * ‖R (Jθ y)‖ ^ (1 - θ) * ‖Jθ y‖ ^ θ ≤
        K * (Cn ^ (1 - θ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖Jθ y‖ ^ ((1 - 1 / (n : ℝ)) * (1 - θ))) * ‖Jθ y‖ ^ θ).trans (le_of_eq ?_))
      have hγ_eq : (1 - 1 / (n : ℝ)) * (1 - θ) + θ = γ := by
        dsimp [γ, θ]; field_simp [hn_pos.ne']; ring
      have hpow_add := Real.rpow_add hJθ_pos ((1 - 1 / (n : ℝ)) * (1 - θ)) θ
      rw [hγ_eq] at hpow_add
      linear_combination -(K * Cn ^ (1 - θ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * hpow_add)
    have hb3_pow : ‖Jθ y‖ ^ γ ≤ K ^ γ * ‖R y‖ ^ (θ * γ) * ‖y‖ ^ ((1 - θ) * γ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _)
        (norm_balakrishnanInv_apply_le hS hb h0 hθ0 hθ1 y) hγ_nonneg).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK_pos.le (by positivity),
        ← Real.rpow_mul hRy_pos.le, ← Real.rpow_mul hy_pos.le]
    have hcomb : ‖R y‖ ≤ (K * Cn ^ (1 - θ) * K ^ γ) *
        ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) * ‖y‖ ^ ((1 - θ) * γ) *
        ‖R y‖ ^ (θ * γ) :=
      hmid.trans ((by gcongr : K * Cn ^ (1 - θ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖Jθ y‖ ^ γ ≤ K * Cn ^ (1 - θ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
            (K ^ γ * ‖R y‖ ^ (θ * γ) * ‖y‖ ^ ((1 - θ) * γ))).trans_eq (by ring))
    have hdiv : ‖R y‖ ^ ((1 - θ) * r / (n : ℝ)) ≤
        (K * Cn ^ (1 - θ) * K ^ γ) * ‖S.negPow hS r y‖ ^ ((1 - θ) / (n : ℝ)) *
          ‖y‖ ^ ((1 - θ) * γ) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hRy_pos (θ * γ))
      rw [← Real.rpow_add hRy_pos,
        show ((1 - θ) * r / (n : ℝ)) + θ * γ = 1 by dsimp [γ, θ]; field_simp [hn_pos.ne']; ring,
        Real.rpow_one]
      exact hcomb
    have hpow := Real.rpow_le_rpow (by positivity) hdiv hp_pos.le
    rwa [← Real.rpow_mul hRy_pos.le,
      show ((1 - θ) * r / (n : ℝ)) * p = 1 by
        dsimp [p]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne'],
      Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hy_pos.le,
      show ((1 - θ) / (n : ℝ)) * p = 1 / r by
        dsimp [p]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne'],
      show ((1 - θ) * γ) * p = 1 - 1 / r by
        dsimp [p, γ]; field_simp [hn_pos.ne', h1θ0.ne', hr_pos.ne']] at hpow

omit [CompleteSpace X] in
/-- **Resolvent product bound** (`norm_resolvent_comp_negPow_le`):
for `0 ≤ r ≤ 1`, a uniformly bounded complex-linear semigroup `S` with `0 ∈ ρ(A)` admits
`C > 0` such that for every `z ∈ ρ(A)` with `z.im ≠ 0`,
`‖R(z, A) ∘L (-A)^{-r}‖ ≤ C * |z.im| ^ (-r) * (1 + ‖R(z, A)‖)`. -/
theorem norm_resolvent_comp_negPow_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ C > 0, ∀ {z : ℂ}, z ∈ (S.complexGenerator hS).continuousResolventSet → z.im ≠ 0 →
      ‖LinearPMap.resolvent (S.complexGenerator hS) z ∘L S.negPow hS r‖ ≤
        C * |z.im| ^ (-r) * (1 + ‖LinearPMap.resolvent (S.complexGenerator hS) z‖) := by
  set A := S.complexGenerator hS
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨1, zero_lt_one, fun {z} _ _ ↦ ?_⟩
    rw [S.negPow_zero hS, ContinuousLinearMap.comp_id, neg_zero, Real.rpow_zero, one_mul, one_mul]
    linarith [norm_nonneg (A.resolvent z)]
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
  · refine ⟨max ‖A.resolvent 0‖ 1, by positivity, fun {z} hz_mem hω ↦ ?_⟩
    have hω_pos : 0 < |z.im| := abs_pos.mpr hω
    have hz_ne : z ≠ 0 := fun h ↦ hω (by simp [h])
    rw [show S.negPow hS 1 = A.resolvent 0 by simpa using S.negPow_natCast hS 1]
    have hprod : A.resolvent z ∘L A.resolvent 0 = z⁻¹ • (A.resolvent 0 - A.resolvent z) := by
      have hsub : A.resolvent z - A.resolvent 0 = -z • (A.resolvent z ∘L A.resolvent 0) := by
        simpa using LinearPMap.resolvent_sub_resolvent hz_mem h0
      have h1 : z • (A.resolvent z ∘L A.resolvent 0) = A.resolvent 0 - A.resolvent z := by
        rw [← neg_neg (z • _), ← neg_smul, ← hsub, neg_sub]
      rw [← h1, smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
    rw [hprod, norm_smul, norm_inv]
    have hinv_le : ‖z‖⁻¹ ≤ |z.im| ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ hω_pos (Complex.abs_im_le_norm z)
    calc ‖z‖⁻¹ * ‖A.resolvent 0 - A.resolvent z‖
        ≤ |z.im| ^ (-(1 : ℝ)) * (‖A.resolvent 0‖ + ‖A.resolvent z‖) :=
          mul_le_mul hinv_le (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ |z.im| ^ (-(1 : ℝ)) * (max ‖A.resolvent 0‖ 1 * (1 + ‖A.resolvent z‖)) := by
          gcongr
          nlinarith [le_max_left ‖A.resolvent 0‖ 1, le_max_right ‖A.resolvent 0‖ 1,
            norm_nonneg (A.resolvent z)]
      _ = max ‖A.resolvent 0‖ 1 * |z.im| ^ (-(1 : ℝ)) * (1 + ‖A.resolvent z‖) := by ring
  · by_cases hcomp : CompleteSpace X
    · have h1r0 : 0 < 1 - r := sub_pos.mpr hr_lt1
      set C₀ := 2 * ((1 + M) * ‖A.resolvent 0‖ + M)
      have hC₀_pos : 0 < C₀ := by positivity
      set C_small := ‖S.balakrishnanInv hS r‖ + 1
      set C_big := (1 + C₀) / (1 - r) + C₀ / r + M / r
      refine ⟨max C_small C_big, by positivity, fun {z} hz_mem hω ↦ ?_⟩
      set ω : ℝ := z.im
      have hω_pos : 0 < |ω| := abs_pos.mpr hω
      rw [S.negPow_eq_balakrishnanInv hS hr_pos hr_lt1]
      by_cases hω1 : |ω| ≤ 1
      · have hpow_ge1 : 1 ≤ |ω| ^ (-r) := by
          rw [Real.rpow_neg hω_pos.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hω_pos r)).mpr
            (Real.rpow_le_one hω_pos.le hω1 hr_pos.le)
        calc ‖A.resolvent z ∘L S.balakrishnanInv hS r‖
            ≤ ‖A.resolvent z‖ * ‖S.balakrishnanInv hS r‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C_small * 1 * (1 + ‖A.resolvent z‖) := by
              dsimp [C_small]
              nlinarith [norm_nonneg (A.resolvent z), norm_nonneg (S.balakrishnanInv hS r)]
          _ ≤ max C_small C_big * |ω| ^ (-r) * (1 + ‖A.resolvent z‖) := by
              gcongr; exact le_max_left _ _
      · push Not at hω1
        have hsin_pos : 0 < Real.sin (Real.pi * r) / Real.pi :=
          div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
            Real.pi_pos
        have hsin_le1 : Real.sin (Real.pi * r) / Real.pi ≤ 1 :=
          (div_le_one Real.pi_pos).mpr
            ((Real.sin_le (by positivity)).trans (by nlinarith [Real.pi_pos]))
        let L : (X →L[ℂ] X) →L[ℝ] (X →L[ℂ] X) :=
          (ContinuousLinearMap.compL ℂ X X X (A.resolvent z)).restrictScalars ℝ
        have hcomp_int : A.resolvent z ∘L S.balakrishnanInv hS r =
            (Real.sin (Real.pi * r) / Real.pi) •
              ∫ s in Ioi (0 : ℝ), (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ)) := by
          change L (S.balakrishnanInv hS r) = _
          rw [balakrishnanInv_def, map_smul]; congr 1
          rw [← L.integral_comp_comm (integrableOn_rpow_neg_smul_resolvent hS hb h0 hr_pos hr_lt1)]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          change L ((s ^ (-r) : ℝ) • A.resolvent (s : ℂ)) = _; rw [map_smul]; rfl
        rw [hcomp_int, norm_smul, Real.norm_of_nonneg hsin_pos.le]
        have hint_prod : IntegrableOn
            (fun s : ℝ ↦ (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))) (Ioi 0) :=
          IntegrableOn.congr_fun
            (L.integrable_comp (integrableOn_rpow_neg_smul_resolvent hS hb h0 hr_pos hr_lt1))
            (fun s _ ↦ by change L ((s ^ (-r) : ℝ) • A.resolvent (s : ℂ)) = _; rw [map_smul]; rfl)
            measurableSet_Ioi
        rw [show Ioi (0 : ℝ) = Ioc 0 |ω| ∪ Ioi |ω| from (Ioc_union_Ioi_eq_Ioi hω_pos.le).symm,
          setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (hint_prod.mono_set Ioc_subset_Ioi_self)
            (hint_prod.mono_set (Ioi_subset_Ioi hω_pos.le))]
        have hint_full :=
          (integrableOn_rpow_neg_div_add_Ioi hr_pos hr_lt1 zero_lt_one).const_mul C₀
        have hIoc : ‖∫ s in Ioc 0 |ω|,
              (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))‖ ≤
            (((1 + C₀) / (1 - r) + C₀ / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖) := by
          have h1 : IntegrableOn (fun s : ℝ ↦ ‖A.resolvent z‖ * s ^ (-r)) (Ioc 0 |ω|) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hω_pos.le).mp
              ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
          have h2 : IntegrableOn (fun s : ℝ ↦ C₀ * (s ^ (-r) / (1 + s))) (Ioc 0 |ω|) :=
            IntegrableOn.mono_set hint_full Ioc_subset_Ioi_self
          have hle1 : ‖∫ s in Ioc 0 |ω|,
                (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))‖ ≤
              |ω|⁻¹ * (‖A.resolvent z‖ * (|ω| ^ (1 - r) / (1 - r)) +
                C₀ * (1 / (1 - r) + 1 / r)) := by
            refine (norm_integral_le_of_norm_le ((h1.add h2).const_mul |ω|⁻¹)
              ?_).trans ?_
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              have hs0 : 0 < s := hs.1
              have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using hs0
              have hs_mem := S.mem_continuousResolventSet_complexGenerator hS hb hs_re
              have hsz_ge : |ω| ≤ ‖(s : ℂ) - z‖ := by
                have h := Complex.abs_im_le_norm ((s : ℂ) - z)
                rwa [show ((s : ℂ) - z).im = -ω by simp [ω], abs_neg] at h
              have hsz_ne : (s : ℂ) - z ≠ 0 := fun h ↦
                hω_pos.ne' (by rw [h, norm_zero] at hsz_ge; linarith)
              have hprod : A.resolvent z ∘L A.resolvent (s : ℂ) =
                  ((s : ℂ) - z)⁻¹ • (A.resolvent z - A.resolvent (s : ℂ)) := by
                rw [LinearPMap.resolvent_sub_resolvent hz_mem hs_mem, smul_smul,
                  inv_mul_cancel₀ hsz_ne, one_smul]
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), hprod,
                norm_smul, norm_inv]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul (inv_anti₀ hω_pos hsz_ge) ((norm_sub_le _ _).trans
                  (add_le_add le_rfl (norm_resolvent_real_le_div_one_add hS hb h0 hs0)))
                  (norm_nonneg _) (by positivity))
                (Real.rpow_nonneg hs0.le _)).trans_eq (by dsimp only [Pi.add_apply, C₀, A]; ring)
            · dsimp only [Pi.add_apply]; rw [integral_const_mul, integral_add h1 h2]; gcongr
              · rw [integral_const_mul, ← intervalIntegral.integral_of_le hω_pos.le,
                  integral_rpow (Or.inl (by linarith : -1 < -r)),
                  Real.zero_rpow (by linarith : -r + 1 ≠ 0), sub_zero,
                  show -r + 1 = 1 - r by ring]
              · refine (setIntegral_mono_set hint_full
                  ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
                    mul_nonneg hC₀_pos.le (div_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
                      (by linarith [mem_Ioi.mp hs])))
                  (Eventually.of_forall Ioc_subset_Ioi_self)).trans ?_
                rw [integral_const_mul]
                exact mul_le_mul_of_nonneg_left (integral_rpow_neg_div_one_add_le hr_pos hr_lt1)
                  hC₀_pos.le
          refine hle1.trans ?_
          have hω_pow1 : |ω|⁻¹ * |ω| ^ (1 - r) = |ω| ^ (-r) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hω_pos]; congr 1; ring
          have hω_inv_le : |ω|⁻¹ ≤ |ω| ^ (-r) := by
            rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hω1.le (by linarith)
          rw [show |ω|⁻¹ * (‖A.resolvent z‖ * (|ω| ^ (1 - r) / (1 - r)) +
                C₀ * (1 / (1 - r) + 1 / r)) =
              (1 / (1 - r)) * (|ω|⁻¹ * |ω| ^ (1 - r)) * ‖A.resolvent z‖ +
                (C₀ / (1 - r) + C₀ / r) * |ω|⁻¹ by ring, hω_pow1]
          have h2' := mul_le_mul_of_nonneg_left hω_inv_le
            (show 0 ≤ C₀ / (1 - r) + C₀ / r by positivity)
          have hdiff : 0 ≤
              (((1 + C₀) / (1 - r) + C₀ / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖) -
                ((1 / (1 - r)) * |ω| ^ (-r) * ‖A.resolvent z‖ +
                  (C₀ / (1 - r) + C₀ / r) * |ω| ^ (-r)) := by
            rw [show (((1 + C₀) / (1 - r) + C₀ / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖) -
                ((1 / (1 - r)) * |ω| ^ (-r) * ‖A.resolvent z‖ +
                  (C₀ / (1 - r) + C₀ / r) * |ω| ^ (-r)) =
                (1 / (1 - r)) * |ω| ^ (-r) +
                  (C₀ / (1 - r) + C₀ / r) * |ω| ^ (-r) * ‖A.resolvent z‖ by ring]
            positivity
          linarith
        have hIoi : ‖∫ s in Ioi |ω|,
              (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))‖ ≤
            ((M / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖) := by
          have hint_tail :=
            (integrableOn_Ioi_rpow_of_lt (by linarith : -r - 1 < -1) hω_pos).const_mul
              (M * ‖A.resolvent z‖)
          refine (norm_integral_le_of_norm_le hint_tail ?_).trans ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            have hs0 : 0 < s := lt_trans hω_pos hs
            have hs_re : (0 : ℝ) < (s : ℂ).re := by simpa using hs0
            have hhy : ‖A.resolvent (s : ℂ)‖ ≤ M / s := by
              simpa using S.norm_resolvent_complexGenerator_le hS hb hs_re
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
            refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hhy (norm_nonneg (A.resolvent z))))
              (Real.rpow_nonneg hs0.le _)).trans_eq ?_
            rw [Real.rpow_sub hs0, Real.rpow_one]; ring
          · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hω_pos,
              show -r - 1 + 1 = -r by ring,
              show (M * ‖A.resolvent z‖) * (-|ω| ^ (-r) / -r) =
                ((M / r) * |ω| ^ (-r)) * ‖A.resolvent z‖ by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (Real.sin (Real.pi * r) / Real.pi) *
                ‖(∫ s in Ioc 0 |ω|, (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))) +
                  ∫ s in Ioi |ω|, (s ^ (-r) : ℝ) • (A.resolvent z ∘L A.resolvent (s : ℂ))‖
            ≤ 1 * ((((1 + C₀) / (1 - r) + C₀ / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖) +
                ((M / r) * |ω| ^ (-r)) * (1 + ‖A.resolvent z‖)) :=
              mul_le_mul hsin_le1 ((norm_add_le _ _).trans (add_le_add hIoc hIoi))
                (norm_nonneg _) zero_le_one
          _ = C_big * |ω| ^ (-r) * (1 + ‖A.resolvent z‖) := by dsimp [C_big]; ring
          _ ≤ max C_small C_big * |ω| ^ (-r) * (1 + ‖A.resolvent z‖) := by
              gcongr; exact le_max_right _ _
    · rcases subsingleton_or_nontrivial X with hsub | hnontriv
      · refine ⟨1, zero_lt_one, fun {z} _ _ ↦ ?_⟩
        rw [Subsingleton.elim (A.resolvent z ∘L S.negPow hS r) 0, norm_zero]
        positivity
      · have hnotCLM : ¬ CompleteSpace (X →L[ℂ] X) := fun hc ↦
          hcomp (SeparatingDual.completeSpace_of_completeSpace_continuousLinearMap ℂ X X)
        refine ⟨1, zero_lt_one, fun {z} _ _ ↦ ?_⟩
        rw [S.negPow_eq_balakrishnanInv hS hr_pos hr_lt1, balakrishnanInv_def,
          integral_of_not_completeSpace hnotCLM, smul_zero, ContinuousLinearMap.comp_zero,
          norm_zero]
        positivity

end NegPow

end StronglyContinuousSemigroup

/-! ### Section 3: Nontrivial concrete witness on `ℂ` -/

section Witnesses

/-- Nontrivial witness on `ℂ`: for `S(t) = e^{-t} I`, `negPow S hS r = id` for every `r ≥ 0`. -/
theorem negPow_expNegOne_eq_id {r : ℝ} (hr : 0 ≤ r) :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).negPow
        expNegOne_isComplexLinear r = ContinuousLinearMap.id ℂ ℂ := by
  set S := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hR0 : LinearPMap.resolvent (S.complexGenerator expNegOne_isComplexLinear) 0 =
      ContinuousLinearMap.id ℂ ℂ := by simpa using (expNegOne_resolvent_nonneg_eq 0 le_rfl).2
  have hpow : ∀ n : ℕ, (ContinuousLinearMap.id ℂ ℂ) ^ n = ContinuousLinearMap.id ℂ ℂ := fun n ↦ by
    rw [← ContinuousLinearMap.one_def, one_pow]
  rw [S.negPow_def]; simp only [not_lt.mpr hr, ↓reduceIte]
  split_ifs with hθ
  · rw [hR0, hpow]
  · have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le hr)) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [hR0, hpow, balakrishnanInv_expNegOne_eq_id hθ0 hθ1, ContinuousLinearMap.comp_id]

end Witnesses

end TauCeti.Semigroups

end
