module

public import PaperLib.NumberTheory.LFunctions.DirichletTwistedMoment

/-!
# Off-Diagonal and Tail Bounds for the Twisted Second Moment

Establishes off-diagonal congruence branch estimates, diagonal rescaling by greatest common
divisors, parity-offset weight bounds, and modulus-divisible tail bounds under standard Lean axioms
for the twisted second moment asymptotic in
`PaperLib.NumberTheory.LFunctions.DirichletTwistedAsymp`.

## Main declarations

* `DirichletCharacter.norm_offdiag_branch_le`: off-diagonal branch bound for `m₁ n₁ ≡ ± m₂ n₂`.
* `DirichletCharacter.diag_tsum_eq`: diagonal rescaling into a one-dimensional `d`-sum.
* `DirichletCharacter.tsum_norm_secondMomentWeight_div_sqrt_le`: full parity-offset bound.
* `DirichletCharacter.tsum_qdiv_T_le`: tail bound for `q ∣ n₁` or `q ∣ n₂`.

## References

* Peng Gao, *Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*,
  arXiv:2412.02080 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory AnalyticNumberTheory
open scoped ComplexConjugate Topology

namespace DirichletCharacter

private lemma log_le_twenty_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 20 : ℝ))
  rw [Real.log_rpow hx_pos] at h1
  linarith

private lemma inv_sum_filter_mod_ge_le {q M : ℕ} (hq : 0 < q) (r : ZMod q) {L0 : ℝ}
    (hL0 : 0 < L0) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ ↦ (n : ZMod q) = r ∧ L0 ≤ (n : ℝ)),
      ((n : ℝ)⁻¹)) ≤
      L0⁻¹ + (q : ℝ)⁻¹ * (1 + Real.log (max (M : ℝ) 1)) := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n : ℕ ↦ (n : ZMod q) = r ∧ L0 ≤ (n : ℝ))
  change (∑ n ∈ S, ((n : ℝ)⁻¹)) ≤ _
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    have h1 : 0 ≤ L0⁻¹ := by positivity
    have h2 : 0 ≤ (q : ℝ)⁻¹ := by positivity
    have h3 : 0 ≤ 1 + Real.log (max (M : ℝ) 1) := by
      linarith [Real.log_nonneg (le_max_right (M : ℝ) 1)]
    positivity
  · set n₀ : ℕ := S.min' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₀_S := Finset.mem_filter.mp hn₀_mem
    have hn₀_inv : (n₀ : ℝ)⁻¹ ≤ L0⁻¹ := inv_anti₀ hL0 hn₀_S.2.2
    have hrest : ∀ n ∈ S.erase n₀, (n₀ : ℝ) + q ≤ (n : ℝ) ∧
        1 ≤ (n - n₀) / q ∧ ((n - n₀) / q) ≤ M := fun n hn ↦ by
      rw [Finset.mem_erase] at hn
      have hn_S := Finset.mem_filter.mp hn.2
      have hle : n₀ ≤ n := Finset.min'_le S n hn.2
      have hlt : n₀ < n := lt_of_le_of_ne hle (Ne.symm hn.1)
      have hdvd : q ∣ (n - n₀) := by
        have hz : ((n - n₀ : ℕ) : ZMod q) = 0 := by
          rw [Nat.cast_sub hle, hn_S.2.1, hn₀_S.2.1, sub_self]
        exact (ZMod.natCast_eq_zero_iff (n - n₀) q).mp hz
      have hpos : 0 < n - n₀ := by omega
      have hge_q : q ≤ n - n₀ := Nat.le_of_dvd hpos hdvd
      have hdiv_ge1 : 1 ≤ (n - n₀) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hdiv_leM : (n - n₀) / q ≤ M :=
        (Nat.div_le_self (n - n₀) q).trans ((Nat.sub_le n n₀).trans (Finset.mem_Icc.mp hn_S.1).2)
      refine ⟨?_, hdiv_ge1, hdiv_leM⟩
      exact_mod_cast (by omega : n₀ + q ≤ n)
    let f : ℕ → ℕ := fun n ↦ (n - n₀) / q
    have hinj : Set.InjOn f ((S.erase n₀ : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_erase] at ha hb
      have ha_S := Finset.mem_filter.mp ha.2
      have hb_S := Finset.mem_filter.mp hb.2
      have ha_le : n₀ ≤ a := Finset.min'_le S a ha.2
      have hb_le : n₀ ≤ b := Finset.min'_le S b hb.2
      have hda : q ∣ (a - n₀) := (ZMod.natCast_eq_zero_iff (a - n₀) q).mp (by
        rw [Nat.cast_sub ha_le, ha_S.2.1, hn₀_S.2.1, sub_self])
      have hdb : q ∣ (b - n₀) := (ZMod.natCast_eq_zero_iff (b - n₀) q).mp (by
        rw [Nat.cast_sub hb_le, hb_S.2.1, hn₀_S.2.1, sub_self])
      have ha_eq : a - n₀ = f a * q := (Nat.div_mul_cancel hda).symm
      have hb_eq : b - n₀ = f b * q := (Nat.div_mul_cancel hdb).symm
      dsimp only [f] at hab ha_eq hb_eq
      rw [hab] at ha_eq
      omega
    have hterm : ∀ n ∈ S.erase n₀, ((n : ℝ)⁻¹) ≤ (q : ℝ)⁻¹ * (((f n : ℝ))⁻¹) := fun n hn ↦ by
      have hle_nat : n₀ ≤ n := Finset.min'_le S n (Finset.mem_of_mem_erase hn)
      have hn_S := Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)
      have hdvd : q ∣ (n - n₀) := (ZMod.natCast_eq_zero_iff (n - n₀) q).mp (by
        rw [Nat.cast_sub hle_nat, hn_S.2.1, hn₀_S.2.1, sub_self])
      have hfn_pos : 0 < f n := (hrest n hn).2.1
      have hmul : (q : ℝ) * (f n : ℝ) ≤ (n : ℝ) := by
        have h1 : q * f n = n - n₀ := by rw [mul_comm]; exact Nat.div_mul_cancel hdvd
        exact_mod_cast (by omega : q * f n ≤ n)
      calc (n : ℝ)⁻¹ ≤ ((q : ℝ) * (f n : ℝ))⁻¹ :=
            inv_anti₀ (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hfn_pos)) hmul
        _ = (q : ℝ)⁻¹ * ((f n : ℝ)⁻¹) := by rw [mul_inv]
    have himg_sub : (S.erase n₀).image f ⊆ Finset.Icc 1 M := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨n, hn, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(hrest n hn).2.1, (hrest n hn).2.2⟩
    have hsum_erase : ∑ n ∈ S.erase n₀, ((n : ℝ)⁻¹) ≤
        (q : ℝ)⁻¹ * (1 + Real.log (max (M : ℝ) 1)) := by
      have himg_eq : ∑ n ∈ S.erase n₀, ((f n : ℝ)⁻¹) =
          ∑ k ∈ (S.erase n₀).image f, ((k : ℝ)⁻¹) :=
        (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ)⁻¹)) (fun a ha b hb h ↦ hinj ha hb h)).symm
      calc ∑ n ∈ S.erase n₀, ((n : ℝ)⁻¹)
          ≤ ∑ n ∈ S.erase n₀, (q : ℝ)⁻¹ * ((f n : ℝ)⁻¹) := Finset.sum_le_sum hterm
        _ = (q : ℝ)⁻¹ * ∑ n ∈ S.erase n₀, ((f n : ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
        _ = (q : ℝ)⁻¹ * ∑ k ∈ (S.erase n₀).image f, ((k : ℝ)⁻¹) := by rw [himg_eq]
        _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
        _ ≤ (q : ℝ)⁻¹ * (1 + Real.log (max (M : ℝ) 1)) := by
            gcongr; exact sum_Icc_inv_le M
    linarith [Finset.add_sum_erase S (fun n : ℕ ↦ (n : ℝ)⁻¹) hn₀_mem]

private lemma norm_offdiag_half_sum_le {q L : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    (hL : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ)) {sgn : ℤ} {even : Bool} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hW1 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₁ * y ^ (-1 / 2 : ℝ))
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 L) (hm₁_ndvd : ¬ q ∣ m₁) {X : ℝ} (hX1 : 1 ≤ X)
    (hXq : X ≤ (q : ℝ) ^ (2 : ℝ)) :
    (∑ n₂ ∈ Finset.Icc 1 (Nat.floor X),
      ∑ n₁ ∈ (Finset.Icc 1 (Nat.floor X)).filter
          (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
            (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X),
        ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖) ≤
      6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hprime : q.Prime := Fact.out
  have hm₁_u : IsUnit (m₁ : ZMod q) :=
    (ZMod.isUnit_iff_coprime m₁ q).mpr (hprime.coprime_iff_not_dvd.mpr hm₁_ndvd).symm
  rw [Finset.mem_Icc] at hm₁
  have hm₁_le : (m₁ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
    (by exact_mod_cast hm₁.2 : (m₁ : ℝ) ≤ L).trans hL
  have hlogX : 1 + Real.log (max ((Nat.floor X : ℕ) : ℝ) 1) ≤ 41 * (q : ℝ) ^ (1 / 10 : ℝ) := by
    have hmax_le : max ((Nat.floor X : ℕ) : ℝ) 1 ≤ (q : ℝ) ^ (2 : ℝ) :=
      max_le ((Nat.floor_le (by linarith)).trans hXq) (Real.one_le_rpow hq1 (by norm_num))
    have hlog1 : Real.log (max ((Nat.floor X : ℕ) : ℝ) 1) ≤ Real.log ((q : ℝ) ^ (2 : ℝ)) :=
      Real.log_le_log (by positivity) hmax_le
    have hlog2 : Real.log ((q : ℝ) ^ (2 : ℝ)) ≤ 40 * (q : ℝ) ^ (1 / 20 : ℝ) := by
      rw [Real.log_rpow hq_pos]; linarith [log_le_twenty_rpow hq1]
    have hq20_10 : (q : ℝ) ^ (1 / 20 : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have h1_10 : 1 ≤ (q : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hinner : ∀ n₂ ∈ Finset.Icc 1 (Nat.floor X),
      (∑ n₁ ∈ (Finset.Icc 1 (Nat.floor X)).filter
          (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
            (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X),
        ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖) ≤
      (43 * C₁ * (q : ℝ) ^ (-2 / 5 : ℝ)) * ((n₂ : ℝ)⁻¹) := fun n₂ hn₂ ↦ by
    have hn2 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
    have hn2_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn2
    let L0 : ℝ := (1 / 2 : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ)
    have hL0 : 0 < L0 := by positivity
    let S₁ := (Finset.Icc 1 (Nat.floor X)).filter
      (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
        (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X)
    let r : ZMod q := (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * ((sgn * ((m₂ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod q)
    have hS₁_sub : S₁ ⊆ (Finset.Icc 1 (Nat.floor X)).filter
        (fun n₁ : ℕ ↦ (n₁ : ZMod q) = r ∧ L0 ≤ (n₁ : ℝ)) := fun n₁ hn₁ ↦ by
      rw [Finset.mem_filter] at hn₁ ⊢
      have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn₁.1).1
      refine ⟨hn₁.1, ?_, ?_⟩
      · have hcong : ((m₁ : ZMod q) * (n₁ : ZMod q)) =
            ((sgn * ((m₂ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod q) := by
          simpa using (ZMod.intCast_eq_intCast_iff _ _ q).mpr hn₁.2.1
        have hunit : (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * (m₁ : ZMod q) = 1 := by
          change ((hm₁_u.unit⁻¹ * hm₁_u.unit : (ZMod q)ˣ) : ZMod q) = 1
          rw [inv_mul_cancel, Units.val_one]
        calc (n₁ : ZMod q) = 1 * (n₁ : ZMod q) := (one_mul _).symm
          _ = ((hm₁_u.unit⁻¹ : (ZMod q)ˣ) * (m₁ : ZMod q)) * (n₁ : ZMod q) := by rw [hunit]
          _ = (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * ((m₁ : ZMod q) * (n₁ : ZMod q)) := by rw [mul_assoc]
          _ = r := by rw [hcong]
      · have hq9 : (q : ℝ) / 2 ≤ (n₁ : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) :=
          hn₁.2.2.1.trans (by
            rw [mul_comm (n₁ : ℝ)]; exact mul_le_mul_of_nonneg_right hm₁_le hn1_pos.le)
        have hpow : (q : ℝ) / 2 = L0 * (q : ℝ) ^ (1 / 10 : ℝ) := by
          dsimp [L0]
          rw [mul_assoc, ← Real.rpow_add hq_pos, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
            Real.rpow_one]
          ring
        rw [hpow] at hq9
        exact le_of_mul_le_mul_right hq9 (by positivity)
    have hterm : ∀ n₁ ∈ S₁, ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖ ≤
        C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) * ((n₁ : ℝ)⁻¹) := fun n₁ hn₁ ↦ by
      have hn1 : 1 ≤ n₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
      have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn1
      have hW := hW1 (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ)) (by positivity)
      have hdiv : (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ)) ^ (-1 / 2 : ℝ) =
          (q : ℝ) ^ (1 / 2 : ℝ) * ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) := by
        rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_neg hq_pos.le, div_eq_mul_inv, inv_inv, mul_comm]
      have hpow : ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
          ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) = ((n₂ : ℝ)⁻¹) * ((n₁ : ℝ)⁻¹) := by
        rw [← Real.rpow_add (by positivity), show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one, mul_inv, mul_comm ((n₁ : ℝ)⁻¹)]
      calc ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖
          ≤ ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
              (C₁ * (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ)) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * (((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
              ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ)) := by rw [hdiv]; ring
        _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) * ((n₁ : ℝ)⁻¹) := by rw [hpow]; ring
    have hinv_le : (∑ n₁ ∈ (Finset.Icc 1 (Nat.floor X)).filter
          (fun n₁ : ℕ ↦ (n₁ : ZMod q) = r ∧ L0 ≤ (n₁ : ℝ)), ((n₁ : ℝ)⁻¹)) ≤
        43 * (q : ℝ) ^ (-9 / 10 : ℝ) := by
      have h1 := inv_sum_filter_mod_ge_le (q := q) (M := Nat.floor X) (by omega) r hL0
      have hL0_inv : L0⁻¹ = 2 * (q : ℝ) ^ (-9 / 10 : ℝ) := by
        dsimp [L0]
        rw [mul_inv, one_div, inv_inv, ← Real.rpow_neg hq_pos.le]
        ring_nf
      have hq_inv : (q : ℝ)⁻¹ * (1 + Real.log (max ((Nat.floor X : ℕ) : ℝ) 1)) ≤
          41 * (q : ℝ) ^ (-9 / 10 : ℝ) := by
        have hqinv : (q : ℝ)⁻¹ = (q : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one q).symm
        have hpow : (q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) = (q : ℝ) ^ (-9 / 10 : ℝ) := by
          rw [← Real.rpow_add hq_pos]; norm_num
        calc (q : ℝ)⁻¹ * (1 + Real.log (max ((Nat.floor X : ℕ) : ℝ) 1))
            ≤ (q : ℝ)⁻¹ * (41 * (q : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
          _ = 41 * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ)) := by rw [hqinv]; ring
          _ = 41 * (q : ℝ) ^ (-9 / 10 : ℝ) := by rw [hpow]
      linarith
    have hqpow : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-9 / 10 : ℝ) = (q : ℝ) ^ (-2 / 5 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; norm_num
    calc (∑ n₁ ∈ S₁, ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
            ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖)
        ≤ ∑ n₁ ∈ S₁, C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) * ((n₁ : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) * ∑ n₁ ∈ S₁, ((n₁ : ℝ)⁻¹) := by
          rw [← Finset.mul_sum]
      _ ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) *
            ∑ n₁ ∈ (Finset.Icc 1 (Nat.floor X)).filter
              (fun n₁ : ℕ ↦ (n₁ : ZMod q) = r ∧ L0 ≤ (n₁ : ℝ)), ((n₁ : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun _ _ _ ↦ by positivity
      _ ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((n₂ : ℝ)⁻¹) * (43 * (q : ℝ) ^ (-9 / 10 : ℝ)) := by gcongr
      _ = (43 * C₁ * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-9 / 10 : ℝ))) * ((n₂ : ℝ)⁻¹) := by ring
      _ = (43 * C₁ * (q : ℝ) ^ (-2 / 5 : ℝ)) * ((n₂ : ℝ)⁻¹) := by rw [hqpow]
  have hsum2 := (sum_Icc_inv_le (Nat.floor X)).trans hlogX
  have hqpow2 : (q : ℝ) ^ (-2 / 5 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) = (q : ℝ) ^ (-3 / 10 : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  calc (∑ n₂ ∈ Finset.Icc 1 (Nat.floor X),
          ∑ n₁ ∈ (Finset.Icc 1 (Nat.floor X)).filter
              (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X),
            ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖)
      ≤ ∑ n₂ ∈ Finset.Icc 1 (Nat.floor X), (43 * C₁ * (q : ℝ) ^ (-2 / 5 : ℝ)) * ((n₂ : ℝ)⁻¹) :=
        Finset.sum_le_sum hinner
    _ = (43 * C₁ * (q : ℝ) ^ (-2 / 5 : ℝ)) * ∑ n₂ ∈ Finset.Icc 1 (Nat.floor X), ((n₂ : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
    _ ≤ (43 * C₁ * (q : ℝ) ^ (-2 / 5 : ℝ)) * (41 * (q : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
    _ = 1763 * C₁ * ((q : ℝ) ^ (-2 / 5 : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ)) := by ring
    _ = 1763 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) := by rw [hqpow2]
    _ ≤ 6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) := by
        have h1763 : (1763 : ℝ) ≤ 6000 := by norm_num
        gcongr

/-- Off-diagonal branch bound for `secondMomentWeight` over `m₁ n₁ ≡ ± m₂ n₂ (mod q)` with
`m₁ n₁ ≠ m₂ n₂`. -/
theorem norm_offdiag_branch_le {q L : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    (hL : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ)) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {even : Bool} {C₁ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hW1 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₁ * y ^ (-1 / 2 : ℝ))
    (hW3 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₃ * y ^ (-3 : ℝ))
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 L) (hm₂ : m₂ ∈ Finset.Icc 1 L) :
    (∑' p : ℕ × ℕ,
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
          ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ)) then
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
      else 0) ≤
      (164 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ + 12000 * C₁) *
        (q : ℝ) ^ (-3 / 20 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hm₁_mem := Finset.mem_Icc.mp hm₁
  have hm₂_mem := Finset.mem_Icc.mp hm₂
  have hm₁_ndvd : ¬ q ∣ m₁ := fun hd ↦ by
    have hle : (q : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hm₁_mem.1 hd
    have hq_lt : (q : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q))
        (by norm_num : (1 / 10 : ℝ) < 1)
    have hm₁_le : (m₁ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
      (by exact_mod_cast hm₁_mem.2 : (m₁ : ℝ) ≤ L).trans hL
    linarith
  have hm₂_ndvd : ¬ q ∣ m₂ := fun hd ↦ by
    have hle : (q : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast Nat.le_of_dvd hm₂_mem.1 hd
    have hq_lt : (q : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q))
        (by norm_num : (1 / 10 : ℝ) < 1)
    have hm₂_le : (m₂ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
      (by exact_mod_cast hm₂_mem.2 : (m₂ : ℝ) ≤ L).trans hL
    linarith
  have hterm_le3 : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
          ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ ≤
        C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := fun p hp1 hp2 ↦ by
    have hp1_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp1
    have hp2_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2
    have hW := hW3 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) (by positivity)
    have hdiv : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) =
        (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := by
      rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
        Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm]
    have h12 : ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      have h11 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
      have h12' : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
      nlinarith
    calc ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
            ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
        ≤ 1 * (C₃ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ)) := by gcongr
      _ = C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := by
          rw [hdiv]; ring
  let P : ℕ × ℕ → Prop := fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
    ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
    ((m₁ : ℤ) * (p.1 : ℤ) ≠ (m₂ : ℤ) * (p.2 : ℤ))
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) *
      ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
  have hS_full : Summable (fun p : ℕ × ℕ ↦ if P p then F p else 0) := by
    have hdom : Summable (fun p : ℕ × ℕ ↦
        C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ)))) :=
      (summable_prod_nat_rpow (p := 3) (by norm_num)).mul_left _
    refine hdom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ ?_
    split_ifs with hp
    · rw [← Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)]
      exact hterm_le3 p hp.1 hp.2.1
    · positivity
  let X : ℝ := (q : ℝ) ^ (13 / 8 : ℝ)
  have hX1 : 1 ≤ X := Real.one_le_rpow hq1 (by norm_num)
  have hXq : X ≤ (q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hsplit : (∑' p : ℕ × ℕ, if P p then F p else 0) =
      (∑' p : ℕ × ℕ, if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) +
        (∑' p : ℕ × ℕ, if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) := by
    have hS1 : Summable (fun p : ℕ × ℕ ↦ if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) :=
      hS_full.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · positivity
        · exact le_rfl
    have hS2 : Summable (fun p : ℕ × ℕ ↦ if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) :=
      hS_full.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · positivity
        · exact le_rfl
    rw [← hS1.tsum_add hS2]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : P p <;> by_cases hx : X < (p.1 : ℝ) * (p.2 : ℝ) <;>
      simp [hp, hx, show ¬ ((p.1 : ℝ) * (p.2 : ℝ) ≤ X) ↔ X < (p.1 : ℝ) * (p.2 : ℝ) from not_le]
  have htail_le : (∑' p : ℕ × ℕ, if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) ≤
      164 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ * (q : ℝ) ^ (-3 / 20 : ℝ) := by
    have hsum_dom : Summable (fun p : ℕ × ℕ ↦
        C₃ * (q : ℝ) ^ (3 : ℝ) *
          (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) else 0)) :=
      ((summable_prod_nat_rpow (p := 3) (by norm_num)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
          split_ifs
          · exact (Real.mul_rpow (Nat.cast_nonneg k.1) (Nat.cast_nonneg k.2)).le
          · positivity).mul_left _
    have hsum1 : Summable (fun p : ℕ × ℕ ↦ if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) :=
      hS_full.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun p ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · positivity
        · exact le_rfl
    have hterm_dom : ∀ p : ℕ × ℕ,
        (if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) ≤
          C₃ * (q : ℝ) ^ (3 : ℝ) *
            (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then
              ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) else 0) := fun p ↦ by
      split_ifs with h1 h2
      · exact hterm_le3 p h1.1.1 h1.1.2.1
      · exact False.elim (h2 ⟨h1.1.1, h1.1.2.1, h1.2⟩)
      · positivity
      · positivity
    have hts := (hsum1.tsum_le_tsum hterm_dom hsum_dom).trans_eq tsum_mul_left
    have hprod := sum_prod_rpow_Igt_le (p := 3) (by norm_num) hX1
    have hlogX : Real.log X ≤ 40 * (q : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : Real.log X = (13 / 8 : ℝ) * Real.log (q : ℝ) := by
        dsimp [X]; rw [Real.log_rpow hq_pos]
      have h2 := log_le_twenty_rpow hq1
      nlinarith [show (0 : ℝ) ≤ (q : ℝ) ^ (1 / 20 : ℝ) by positivity]
    have hq20 : 1 ≤ (q : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    have hS0_nn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    have hfac : 1 + Real.log X + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) ≤
        41 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : 1 ≤ 41 * (q : ℝ) ^ (1 / 20 : ℝ) := by linarith
      have h2 : ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) ≤
          41 * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by
        calc ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)
            = (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (41 * (q : ℝ) ^ (1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hS0_nn
          _ = 41 * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by ring
      linarith
    have hXpow : X ^ (1 - (3 : ℝ)) = (q : ℝ) ^ (-13 / 4 : ℝ) := by
      dsimp [X]
      rw [← Real.rpow_mul hq_pos.le]
      norm_num
    have hqexp : (q : ℝ) ^ (3 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (-13 / 4 : ℝ)) ≤
        (q : ℝ) ^ (-3 / 20 : ℝ) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    calc (∑' p : ℕ × ℕ, if P p ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0)
        ≤ C₃ * (q : ℝ) ^ (3 : ℝ) *
            ((2 ^ (3 : ℝ) / ((3 : ℝ) - 1)) * (1 + Real.log X + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) *
              X ^ (1 - (3 : ℝ))) := hts.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
      _ ≤ C₃ * (q : ℝ) ^ (3 : ℝ) *
            (4 * (41 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ)) *
              (q : ℝ) ^ (-13 / 4 : ℝ)) := by
          rw [hXpow]
          have h23 : (2 : ℝ) ^ (3 : ℝ) / ((3 : ℝ) - 1) = 4 := by norm_num
          rw [h23]
          gcongr
      _ = 164 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ *
            ((q : ℝ) ^ (3 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (-13 / 4 : ℝ))) := by ring
      _ ≤ 164 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ * (q : ℝ) ^ (-3 / 20 : ℝ) := by gcongr
  have hbulk_le : (∑' p : ℕ × ℕ, if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
      12000 * C₁ * (q : ℝ) ^ (-3 / 20 : ℝ) := by
    let Y : ℕ := Nat.floor X
    have hfin : (∑' p : ℕ × ℕ, if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) =
        ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0 := by
      refine tsum_eq_sum fun p hp ↦ ?_
      split_ifs with h
      · exfalso
        apply hp
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hp1_le : (p.1 : ℝ) ≤ X :=
          (le_mul_of_one_le_right (Nat.cast_nonneg p.1)
            (by exact_mod_cast h.1.2.1 : (1 : ℝ) ≤ p.2)).trans h.2
        have hp2_le : (p.2 : ℝ) ≤ X :=
          (le_mul_of_one_le_left (Nat.cast_nonneg p.2)
            (by exact_mod_cast h.1.1 : (1 : ℝ) ≤ p.1)).trans h.2
        exact ⟨⟨h.1.1, Nat.le_floor hp1_le⟩, ⟨h.1.2.1, Nat.le_floor hp2_le⟩⟩
      · rfl
    have hdichot : ∀ p : ℕ × ℕ, P p →
        (q : ℝ) / 2 ≤ (m₁ : ℝ) * (p.1 : ℝ) ∨ (q : ℝ) / 2 ≤ (m₂ : ℝ) * (p.2 : ℝ) := fun p hp ↦ by
      rcases hsgn with rfl | rfl
      · have hne : (m₁ : ℤ) * (p.1 : ℤ) - (m₂ : ℤ) * (p.2 : ℤ) ≠ 0 := sub_ne_zero.mpr hp.2.2.2
        have hdvd : (q : ℤ) ∣ (m₁ : ℤ) * (p.1 : ℤ) - (m₂ : ℤ) * (p.2 : ℤ) := by
          have hz : (((m₁ : ℤ) * (p.1 : ℤ) - (m₂ : ℤ) * (p.2 : ℤ) : ℤ) : ZMod q) = 0 := by
            have hmod := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hp.2.2.1
            push_cast at hmod ⊢
            linear_combination hmod
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
        have hge : (q : ℤ) ≤ |(m₁ : ℤ) * (p.1 : ℤ) - (m₂ : ℤ) * (p.2 : ℤ)| :=
          Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
        have hreal : (q : ℝ) ≤ |(m₁ : ℝ) * (p.1 : ℝ) - (m₂ : ℝ) * (p.2 : ℝ)| := by
          exact_mod_cast hge
        rcases le_or_gt ((m₂ : ℝ) * (p.2 : ℝ)) ((m₁ : ℝ) * (p.1 : ℝ)) with h | h
        · left; rw [abs_of_nonneg (by linarith)] at hreal
          linarith [show (0 : ℝ) ≤ (m₂ : ℝ) * (p.2 : ℝ) by positivity]
        · right; rw [abs_of_neg (by linarith)] at hreal
          linarith [show (0 : ℝ) ≤ (m₁ : ℝ) * (p.1 : ℝ) by positivity]
      · have hpos : 0 < (m₁ : ℤ) * (p.1 : ℤ) + (m₂ : ℤ) * (p.2 : ℤ) :=
          add_pos (mul_pos (by exact_mod_cast hm₁_mem.1) (by exact_mod_cast hp.1))
            (mul_pos (by exact_mod_cast hm₂_mem.1) (by exact_mod_cast hp.2.1))
        have hdvd : (q : ℤ) ∣ (m₁ : ℤ) * (p.1 : ℤ) + (m₂ : ℤ) * (p.2 : ℤ) := by
          have hz : (((m₁ : ℤ) * (p.1 : ℤ) + (m₂ : ℤ) * (p.2 : ℤ) : ℤ) : ZMod q) = 0 := by
            have hmod := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hp.2.2.1
            push_cast at hmod ⊢
            linear_combination hmod
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
        have hge : (q : ℤ) ≤ (m₁ : ℤ) * (p.1 : ℤ) + (m₂ : ℤ) * (p.2 : ℤ) :=
          Int.le_of_dvd hpos hdvd
        have hreal : (q : ℝ) ≤ (m₁ : ℝ) * (p.1 : ℝ) + (m₂ : ℝ) * (p.2 : ℝ) := by
          exact_mod_cast hge
        rcases le_total ((m₁ : ℝ) * (p.1 : ℝ)) ((m₂ : ℝ) * (p.2 : ℝ)) with h | h
        · right; linarith
        · left; linarith
    have hsum1 :
        (∑ n₂ ∈ Finset.Icc 1 Y,
          ∑ n₁ ∈ (Finset.Icc 1 Y).filter
              (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X),
            ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((n₁ * n₂ : ℕ) : ℝ) / (q : ℝ))‖) ≤
          6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) :=
      norm_offdiag_half_sum_le hq3 hL (sgn := sgn) hC₁ hW1 hm₁ hm₁_ndvd hX1 hXq
    have hsum2 :
        (∑ n₁ ∈ Finset.Icc 1 Y,
          ∑ n₂ ∈ (Finset.Icc 1 Y).filter
              (fun n₂ : ℕ ↦ ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₂ : ℝ) * (n₂ : ℝ) ∧ (n₂ : ℝ) * (n₁ : ℝ) ≤ X),
            ((n₂ : ℝ) * (n₁ : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((n₂ * n₁ : ℕ) : ℝ) / (q : ℝ))‖) ≤
          6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) :=
      norm_offdiag_half_sum_le hq3 hL (sgn := sgn) (m₁ := m₂) (m₂ := m₁)
        hC₁ hW1 hm₂ hm₂_ndvd hX1 hXq
    have hsym_cong : ∀ n₁ n₂ : ℕ,
        ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) →
        ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) := fun n₁ n₂ h ↦ by
      rcases hsgn with rfl | rfl
      · simpa using h.symm
      · have h1 := (h.mul_left (-1)).symm
        simpa [mul_assoc] using h1
    have hsplit_sum :
        ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            (if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
          (∑ n₂ ∈ Finset.Icc 1 Y,
            ∑ n₁ ∈ (Finset.Icc 1 Y).filter
                (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X), F (n₁, n₂)) +
          (∑ n₁ ∈ Finset.Icc 1 Y,
            ∑ n₂ ∈ (Finset.Icc 1 Y).filter
                (fun n₂ : ℕ ↦ ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₂ : ℝ) * (n₂ : ℝ) ∧ (n₂ : ℝ) * (n₁ : ℝ) ≤ X), F (n₁, n₂)) := by
      have hterm_le : ∀ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          (if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
            (if ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₁ : ℝ) * (p.1 : ℝ) ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) +
            (if ((m₂ : ℤ) * (p.2 : ℤ) ≡ sgn * ((m₁ : ℤ) * (p.1 : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₂ : ℝ) * (p.2 : ℝ) ∧
                  (p.2 : ℝ) * (p.1 : ℝ) ≤ X then F p else 0) := by
        intro p _
        by_cases h : P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X
        · rcases hdichot p h.1 with hA | hB
          · have h1 : ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₁ : ℝ) * (p.1 : ℝ) ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X :=
              ⟨h.1.2.2.1, hA, h.2⟩
            rw [ite_eq_left_iff.mpr (fun nh ↦ (nh h).elim),
              ite_eq_left_iff.mpr (fun nh1 ↦ (nh1 h1).elim)]
            have hnn : 0 ≤ if ((m₂ : ℤ) * (p.2 : ℤ) ≡ sgn * ((m₁ : ℤ) * (p.1 : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₂ : ℝ) * (p.2 : ℝ) ∧ (p.2 : ℝ) * (p.1 : ℝ) ≤ X then F p else 0 := by
              split_ifs <;> positivity
            linarith
          · have h2 : ((m₂ : ℤ) * (p.2 : ℤ) ≡ sgn * ((m₁ : ℤ) * (p.1 : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₂ : ℝ) * (p.2 : ℝ) ∧ (p.2 : ℝ) * (p.1 : ℝ) ≤ X :=
              ⟨hsym_cong p.1 p.2 h.1.2.2.1, hB, by linarith [mul_comm (p.1 : ℝ) (p.2 : ℝ)]⟩
            rw [ite_eq_left_iff.mpr (fun nh ↦ (nh h).elim),
              ite_eq_left_iff.mpr (fun nh2 ↦ (nh2 h2).elim)]
            have hnn : 0 ≤ if ((m₁ : ℤ) * (p.1 : ℤ) ≡ sgn * ((m₂ : ℤ) * (p.2 : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₁ : ℝ) * (p.1 : ℝ) ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0 := by
              split_ifs <;> positivity
            linarith
        · rw [ite_eq_right_iff.mpr (fun hh ↦ (h hh).elim)]; split_ifs <;> positivity
      refine (Finset.sum_le_sum hterm_le).trans_eq ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
        rw [Finset.sum_filter]
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        rw [Finset.sum_filter]
    have hF_symm : ∀ n₁ n₂ : ℕ, F (n₁, n₂) = F (n₂, n₁) := fun n₁ n₂ ↦ by
      dsimp [F]; rw [mul_comm (n₁ : ℝ) (n₂ : ℝ), mul_comm n₁ n₂]
    have hsum2_eq :
        (∑ n₁ ∈ Finset.Icc 1 Y,
          ∑ n₂ ∈ (Finset.Icc 1 Y).filter
              (fun n₂ : ℕ ↦ ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₂ : ℝ) * (n₂ : ℝ) ∧ (n₂ : ℝ) * (n₁ : ℝ) ≤ X), F (n₁, n₂)) =
        (∑ n₁ ∈ Finset.Icc 1 Y,
          ∑ n₂ ∈ (Finset.Icc 1 Y).filter
              (fun n₂ : ℕ ↦ ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) ∧
                (q : ℝ) / 2 ≤ (m₂ : ℝ) * (n₂ : ℝ) ∧ (n₂ : ℝ) * (n₁ : ℝ) ≤ X),
            ((n₂ : ℝ) * (n₁ : ℝ)) ^ (-1 / 2 : ℝ) *
              ‖secondMomentWeight even (((n₂ * n₁ : ℕ) : ℝ) / (q : ℝ))‖) := by
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ hF_symm n₁ n₂
    have hq30 : (q : ℝ) ^ (-3 / 10 : ℝ) ≤ (q : ℝ) ^ (-3 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    rw [hfin]
    calc (∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            if P p ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0)
        ≤ (∑ n₂ ∈ Finset.Icc 1 Y,
            ∑ n₁ ∈ (Finset.Icc 1 Y).filter
                (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ) ∧ (n₁ : ℝ) * (n₂ : ℝ) ≤ X), F (n₁, n₂)) +
          (∑ n₁ ∈ Finset.Icc 1 Y,
            ∑ n₂ ∈ (Finset.Icc 1 Y).filter
                (fun n₂ : ℕ ↦ ((m₂ : ℤ) * (n₂ : ℤ) ≡ sgn * ((m₁ : ℤ) * (n₁ : ℤ)) [ZMOD q]) ∧
                  (q : ℝ) / 2 ≤ (m₂ : ℝ) * (n₂ : ℝ) ∧ (n₂ : ℝ) * (n₁ : ℝ) ≤ X), F (n₁, n₂)) :=
          hsplit_sum
      _ ≤ 6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) + 6000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) := by
          rw [hsum2_eq]; exact add_le_add hsum1 hsum2
      _ = 12000 * C₁ * (q : ℝ) ^ (-3 / 10 : ℝ) := by ring
      _ ≤ 12000 * C₁ * (q : ℝ) ^ (-3 / 20 : ℝ) := by gcongr
  rw [hsplit]
  linarith

/-- Rescaling identity rewriting the diagonal sum `m₁ n₁ = m₂ n₂` into a one-dimensional
`d`-sum. -/
theorem diag_tsum_eq {even : Bool} {q m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (∑' p : ℕ × ℕ,
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then
        secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
          ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)
      else 0) =
      ((Nat.gcd m₁ m₂ : ℝ) / Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) *
        ∑' d : ℕ, if 1 ≤ d then
          secondMomentWeight even
            (((m₁ : ℝ) * (m₂ : ℝ) / ((q : ℝ) * (Nat.gcd m₁ m₂ : ℝ) ^ 2)) * (d : ℝ) ^ 2) /
            (d : ℂ)
        else 0 := by
  let g : ℕ := Nat.gcd m₁ m₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ hm₁
  let u₁ : ℕ := m₁ / g
  let u₂ : ℕ := m₂ / g
  have hu₁ : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hm₁ (Nat.gcd_dvd_left m₁ m₂)) hg_pos
  have hu₂ : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hm₂ (Nat.gcd_dvd_right m₁ m₂)) hg_pos
  have hm₁_eq : m₁ = u₁ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left m₁ m₂)).symm
  have hm₂_eq : m₂ = u₂ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right m₁ m₂)).symm
  have hcop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  let f : ℕ → ℕ × ℕ := fun d ↦ (u₂ * d, u₁ * d)
  have hbij : ∀ p : ℕ × ℕ,
      (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2) ↔ ∃ d : ℕ, 1 ≤ d ∧ f d = p := by
    intro ⟨n₁, n₂⟩
    constructor
    · rintro ⟨hn1, hn2, heq⟩
      have heq_u : u₁ * n₁ = u₂ * n₂ := by
        have h1 : g * (u₁ * n₁) = g * (u₂ * n₂) := by
          calc g * (u₁ * n₁) = (u₁ * g) * n₁ := by ring
            _ = m₁ * n₁ := by rw [← hm₁_eq]
            _ = m₂ * n₂ := heq
            _ = (u₂ * g) * n₂ := by rw [← hm₂_eq]
            _ = g * (u₂ * n₂) := by ring
        exact mul_left_cancel₀ hg_pos.ne' h1
      have hdvd : u₂ ∣ n₁ := hcop.symm.dvd_of_dvd_mul_left ⟨n₂, heq_u⟩
      rcases hdvd with ⟨d, rfl⟩
      have hd1 : 1 ≤ d := Nat.pos_of_mul_pos_left hn1
      have hn2_eq : n₂ = u₁ * d := by
        have h1 : u₂ * n₂ = u₂ * (u₁ * d) := by calc u₂ * n₂ = u₁ * (u₂ * d) := heq_u.symm
          _ = u₂ * (u₁ * d) := by ring
        exact mul_left_cancel₀ (by omega) h1
      exact ⟨d, hd1, by ext <;> simp [f, hn2_eq]⟩
    · rintro ⟨d, hd1, hfd⟩
      have h1 : n₁ = u₂ * d := (congrArg Prod.fst hfd).symm
      have h2 : n₂ = u₁ * d := (congrArg Prod.snd hfd).symm
      refine ⟨h1 ▸ Nat.mul_pos hu₂ hd1, h2 ▸ Nat.mul_pos hu₁ hd1, ?_⟩
      rw [h1, h2]
      calc m₁ * (u₂ * d) = (u₁ * g) * (u₂ * d) := by rw [← hm₁_eq]
        _ = (u₂ * g) * (u₁ * d) := by ring
        _ = m₂ * (u₁ * d) := by rw [← hm₂_eq]
  have hinj : Function.Injective f := fun a b h ↦ by
    have h1 : u₂ * a = u₂ * b := congrArg Prod.fst h
    exact mul_left_cancel₀ (by omega) h1
  let G : ℕ × ℕ → ℂ := fun p ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 then
      secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)
    else 0
  have hts_eq : ∑' p : ℕ × ℕ, G p = ∑' d : ℕ, G (f d) := by
    symm
    refine hinj.tsum_eq ?_
    intro p hp
    have hpG : G p ≠ 0 := by simpa using hp
    have hcond : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ m₁ * p.1 = m₂ * p.2 := by
      by_contra hnot
      exact hpG (by simp [G, hnot])
    rcases (hbij p).mp hcond with ⟨d, _, rfl⟩
    exact ⟨d, rfl⟩
  rw [show (∑' p : ℕ × ℕ, _) = ∑' p : ℕ × ℕ, G p from rfl, hts_eq, ← tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  by_cases hd : 1 ≤ d
  · have hcond : 1 ≤ (f d).1 ∧ 1 ≤ (f d).2 ∧ m₁ * (f d).1 = m₂ * (f d).2 :=
      (hbij (f d)).mpr ⟨d, hd, rfl⟩
    simp only [G, hcond, and_self, ↓reduceIte, hd]
    have hm12_pos : (0 : ℝ) < (m₁ : ℝ) * (m₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm₁) (Nat.cast_pos.mpr hm₂)
    have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hu12_pos : (0 : ℝ) < (u₁ : ℝ) * (u₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hu₁) (Nat.cast_pos.mpr hu₂)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hu_prod : (u₁ : ℝ) * (u₂ : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) / (g : ℝ) ^ 2 := by
      have hm1r : (m₁ : ℝ) = (u₁ : ℝ) * (g : ℝ) := by exact_mod_cast hm₁_eq
      have hm2r : (m₂ : ℝ) = (u₂ : ℝ) * (g : ℝ) := by exact_mod_cast hm₂_eq
      rw [hm1r, hm2r]
      field_simp [hg_pos_r.ne']
    have harg_eq : (((f d).1 * (f d).2 : ℕ) : ℝ) / (q : ℝ) =
        ((m₁ : ℝ) * (m₂ : ℝ) / ((q : ℝ) * (g : ℝ) ^ 2)) * (d : ℝ) ^ 2 := by
      simp only [f]
      push_cast
      rw [show (u₂ : ℝ) * d * ((u₁ : ℝ) * d) = ((u₁ : ℝ) * (u₂ : ℝ)) * (d : ℝ) ^ 2 by ring,
        hu_prod]
      ring
    have hden_eq : (((f d).1 * (f d).2 : ℕ) : ℂ) ^ (1 / 2 : ℂ) =
        ((Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) / (g : ℝ) : ℝ) : ℂ) * (d : ℂ) := by
      have hreal : Real.sqrt (((f d).1 * (f d).2 : ℕ) : ℝ) =
          (Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) / (g : ℝ)) * (d : ℝ) := by
        simp only [f]
        push_cast
        rw [show (u₂ : ℝ) * d * ((u₁ : ℝ) * d) = ((u₁ : ℝ) * (u₂ : ℝ)) * (d : ℝ) ^ 2 by ring,
          hu_prod, Real.sqrt_mul (div_nonneg hm12_pos.le (sq_nonneg _)),
          Real.sqrt_div hm12_pos.le, Real.sqrt_sq hg_pos_r.le, Real.sqrt_sq hd_pos.le]
      have hprod_nn : (0 : ℝ) ≤ (((f d).1 * (f d).2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcp : (((f d).1 * (f d).2 : ℕ) : ℂ) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (((f d).1 * (f d).2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, ← Complex.ofReal_natCast,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hprod_nn]
      rw [hcp, hreal, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [harg_eq, hden_eq]
    have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos_r.ne'
    have hsqrt_ne : (Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm12_pos).ne'
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    dsimp only [g]
    push_cast
    field_simp [hg_ne, hsqrt_ne, hd_ne]
  · have hnot : ¬ (1 ≤ (f d).1 ∧ 1 ≤ (f d).2 ∧ m₁ * (f d).1 = m₂ * (f d).2) := by
      rintro ⟨h1, _⟩; exact hd (Nat.pos_of_mul_pos_left h1)
    simp [G, hnot, hd]

/-- Bound on the full two-dimensional sum `∑_{n₁, n₂ ≥ 1} ‖secondMomentWeight(n₁ n₂ / q)‖ /
√(n₁ n₂)` used for the `even` parity offset. -/
theorem tsum_norm_secondMomentWeight_div_sqrt_le {even : Bool} {q : ℕ} (hq3 : 3 ≤ q)
    {C₁ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃)
    (hW1 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₁ * y ^ (-1 / 2 : ℝ))
    (hW3 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₃ * y ^ (-3 : ℝ)) :
    (∑' p : ℕ × ℕ,
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
          ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
      else 0) ≤
      (120 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ + 800 * C₁) * (q : ℝ) ^ (17 / 20 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  let F : ℕ × ℕ → ℝ := fun p ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
    else 0
  have hF_bd3 : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      F p ≤ C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := fun p hp1 hp2 ↦ by
    simp only [F, hp1, hp2, and_self, ↓reduceIte, norm_div]
    have hden_ge1 : 1 ≤ ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp only [div_ofNat_re, one_re]
      exact Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hp1 hp2) (by norm_num)
    have hW := hW3 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) (by positivity)
    have hdiv : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) =
        (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := by
      rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
        Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm]
    calc ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ /
            ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
        ≤ ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
      _ ≤ C₃ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) := by simpa using hW
      _ = C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := by rw [hdiv]; ring
  have hF_bd1 : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      F p ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) := fun p hp1 hp2 ↦ by
    simp only [F, hp1, hp2, and_self, ↓reduceIte, norm_div]
    have hp1_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp1
    have hp2_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp2
    have hden : ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ =
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Nat.cast_mul]
    have hW := hW1 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) (by positivity)
    have hdiv : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-1 / 2 : ℝ) =
        (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) := by
      rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
        Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm]
    have hpow : ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) =
        ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) := by
      rw [← Real.rpow_sub (by positivity), show (-1 / 2 : ℝ) - 1 / 2 = -1 by norm_num,
        Real.rpow_neg_one, mul_inv]
    rw [hden]
    calc ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ /
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (C₁ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-1 / 2 : ℝ)) /
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) *
            (((p.1 : ℝ) * (p.2 : ℝ)) ^ (-1 / 2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ)) := by
          rw [hdiv]; ring
      _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) := by rw [hpow]; ring
  have hS_full : Summable F := by
    have hdom : Summable (fun p : ℕ × ℕ ↦
        C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) ^ (-3 : ℝ)) * ((p.2 : ℝ) ^ (-3 : ℝ)))) :=
      (summable_prod_nat_rpow (p := 3) (by norm_num)).mul_left _
    refine hdom.of_nonneg_of_le (fun p ↦ by dsimp [F]; split_ifs <;> positivity) fun p ↦ ?_
    by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
    · rw [← Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)]
      exact hF_bd3 p hp.1 hp.2
    · simp only [F, hp, ↓reduceIte]; positivity
  let X : ℝ := (q : ℝ) ^ (13 / 10 : ℝ)
  have hX1 : 1 ≤ X := Real.one_le_rpow hq1 (by norm_num)
  have hsplit : ∑' p : ℕ × ℕ, F p =
      (∑' p : ℕ × ℕ, if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) +
        (∑' p : ℕ × ℕ, if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) := by
    have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by dsimp [F]; split_ifs <;> positivity
    have hS1 : Summable (fun p : ℕ × ℕ ↦ if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) :=
      hS_full.of_nonneg_of_le
        (fun p ↦ by by_cases h : X < (p.1 : ℝ) * (p.2 : ℝ) <;> simp [h, hF_nn])
        fun p ↦ by by_cases h : X < (p.1 : ℝ) * (p.2 : ℝ) <;> simp [h, hF_nn]
    have hS2 : Summable (fun p : ℕ × ℕ ↦ if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) :=
      hS_full.of_nonneg_of_le
        (fun p ↦ by by_cases h : (p.1 : ℝ) * (p.2 : ℝ) ≤ X <;> simp [h, hF_nn])
        fun p ↦ by by_cases h : (p.1 : ℝ) * (p.2 : ℝ) ≤ X <;> simp [h, hF_nn]
    rw [← hS1.tsum_add hS2]
    refine tsum_congr fun p ↦ ?_
    by_cases hx : X < (p.1 : ℝ) * (p.2 : ℝ)
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  have htail : (∑' p : ℕ × ℕ, if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) ≤
      120 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ * (q : ℝ) ^ (17 / 20 : ℝ) := by
    have hsum_dom : Summable (fun p : ℕ × ℕ ↦
        C₃ * (q : ℝ) ^ (3 : ℝ) *
          (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) else 0)) :=
      ((summable_prod_nat_rpow (p := 3) (by norm_num)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) fun k ↦ by
          split_ifs
          · exact (Real.mul_rpow (Nat.cast_nonneg k.1) (Nat.cast_nonneg k.2)).le
          · positivity).mul_left _
    have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by dsimp [F]; split_ifs <;> positivity
    have hsum1 : Summable (fun p : ℕ × ℕ ↦ if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) :=
      hS_full.of_nonneg_of_le
        (fun p ↦ by by_cases h : X < (p.1 : ℝ) * (p.2 : ℝ) <;> simp [h, hF_nn])
        fun p ↦ by by_cases h : X < (p.1 : ℝ) * (p.2 : ℝ) <;> simp [h, hF_nn]
    have hterm_dom : ∀ p : ℕ × ℕ,
        (if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0) ≤
          C₃ * (q : ℝ) ^ (3 : ℝ) *
            (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ X < (p.1 : ℝ) * (p.2 : ℝ) then
              ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) else 0) := fun p ↦ by
      by_cases hx : X < (p.1 : ℝ) * (p.2 : ℝ)
      · by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
        · simp only [hx, hp, and_self, ↓reduceIte]; exact hF_bd3 p hp.1 hp.2
        · simp [F, hp, hx]
      · simp [hx]
    have hts := (hsum1.tsum_le_tsum hterm_dom hsum_dom).trans_eq tsum_mul_left
    have hprod := sum_prod_rpow_Igt_le (p := 3) (by norm_num) hX1
    have hlogX : 1 + Real.log X + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) ≤
        27 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : Real.log X = (13 / 10 : ℝ) * Real.log (q : ℝ) := by
        dsimp [X]; rw [Real.log_rpow hq_pos]
      have h2 := log_le_twenty_rpow hq1
      have hq20 : 1 ≤ (q : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      have hS0_nn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) := tsum_nonneg fun _ ↦ by positivity
      have hZ_bd : ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) ≤
          27 * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by
        have h27 : 1 ≤ 27 * (q : ℝ) ^ (1 / 20 : ℝ) := by linarith
        calc ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)
            = (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (27 * (q : ℝ) ^ (1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left h27 hS0_nn
          _ = 27 * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ) := by ring
      nlinarith
    have hXpow : X ^ (1 - (3 : ℝ)) = (q : ℝ) ^ (-13 / 5 : ℝ) := by
      dsimp [X]
      rw [← Real.rpow_mul hq_pos.le]
      norm_num
    have hqexp : (q : ℝ) ^ (3 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (-13 / 5 : ℝ)) ≤
        (q : ℝ) ^ (17 / 20 : ℝ) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    calc (∑' p : ℕ × ℕ, if X < (p.1 : ℝ) * (p.2 : ℝ) then F p else 0)
        ≤ C₃ * (q : ℝ) ^ (3 : ℝ) *
            ((2 ^ (3 : ℝ) / ((3 : ℝ) - 1)) * (1 + Real.log X + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) *
              X ^ (1 - (3 : ℝ))) := hts.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
      _ ≤ C₃ * (q : ℝ) ^ (3 : ℝ) *
            (4 * (27 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * (q : ℝ) ^ (1 / 20 : ℝ)) *
              (q : ℝ) ^ (-13 / 5 : ℝ)) := by
          rw [hXpow]
          have h23 : (2 : ℝ) ^ (3 : ℝ) / ((3 : ℝ) - 1) = 4 := by norm_num
          rw [h23]
          gcongr
      _ = 108 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ *
            ((q : ℝ) ^ (3 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (-13 / 5 : ℝ))) := by ring
      _ ≤ 108 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ * (q : ℝ) ^ (17 / 20 : ℝ) := by gcongr
      _ ≤ 120 * (1 + ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) * C₃ * (q : ℝ) ^ (17 / 20 : ℝ) := by
          have hS0_nn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ) := tsum_nonneg fun _ ↦ by positivity
          have h108 : (108 : ℝ) ≤ 120 := by norm_num
          gcongr
  have hbulk : (∑' p : ℕ × ℕ, if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
      800 * C₁ * (q : ℝ) ^ (17 / 20 : ℝ) := by
    let Y : ℕ := Nat.floor X
    have hfin : (∑' p : ℕ × ℕ, if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) =
        ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0 := by
      refine tsum_eq_sum fun p hp ↦ ?_
      split_ifs with h
      · by_cases hp12 : 1 ≤ p.1 ∧ 1 ≤ p.2
        · exfalso
          apply hp
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          have hp1_le : (p.1 : ℝ) ≤ X :=
            (le_mul_of_one_le_right (Nat.cast_nonneg p.1)
              (by exact_mod_cast hp12.2 : (1 : ℝ) ≤ p.2)).trans h
          have hp2_le : (p.2 : ℝ) ≤ X :=
            (le_mul_of_one_le_left (Nat.cast_nonneg p.2)
              (by exact_mod_cast hp12.1 : (1 : ℝ) ≤ p.1)).trans h
          exact ⟨⟨hp12.1, Nat.le_floor hp1_le⟩, ⟨hp12.2, Nat.le_floor hp2_le⟩⟩
        · simp [F, hp12]
      · rfl
    have hlogX : 1 + Real.log (max ((Y : ℕ) : ℝ) 1) ≤ 27 * (q : ℝ) ^ (1 / 20 : ℝ) := by
      have hmax_le : max ((Y : ℕ) : ℝ) 1 ≤ X :=
        max_le (Nat.floor_le (by linarith)) hX1
      have hlog1 : Real.log (max ((Y : ℕ) : ℝ) 1) ≤ Real.log X :=
        Real.log_le_log (by positivity) hmax_le
      have hlog2 : Real.log X ≤ 26 * (q : ℝ) ^ (1 / 20 : ℝ) := by
        dsimp [X]; rw [Real.log_rpow hq_pos]
        linarith [log_le_twenty_rpow hq1]
      have hq20 : 1 ≤ (q : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      linarith
    have hsumY := (sum_Icc_inv_le Y).trans hlogX
    have hterm : ∀ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
        (if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
          C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      split_ifs
      · exact hF_bd1 p hp.1.1 hp.2.1
      · positivity
    have hqpow : (q : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ)) ≤
        (q : ℝ) ^ (17 / 20 : ℝ) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    rw [hfin]
    have hsum_le : (∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0) ≤
        ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
          C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) :=
      Finset.sum_le_sum hterm
    calc (∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            if (p.1 : ℝ) * (p.2 : ℝ) ≤ X then F p else 0)
        ≤ ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
            C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹) * ((p.2 : ℝ)⁻¹) := hsum_le
      _ = C₁ * (q : ℝ) ^ (1 / 2 : ℝ) *
            ((∑ n₁ ∈ Finset.Icc 1 Y, (n₁ : ℝ)⁻¹) * (∑ n₂ ∈ Finset.Icc 1 Y, (n₂ : ℝ)⁻¹)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ ↦ by ring
      _ ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) *
            ((27 * (q : ℝ) ^ (1 / 20 : ℝ)) * (27 * (q : ℝ) ^ (1 / 20 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hsumY hsumY (by positivity) (by positivity))
            (by positivity)
      _ = 729 * C₁ *
            ((q : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (1 / 20 : ℝ))) := by ring
      _ ≤ 729 * C₁ * (q : ℝ) ^ (17 / 20 : ℝ) := by gcongr
      _ ≤ 800 * C₁ * (q : ℝ) ^ (17 / 20 : ℝ) := by
          have h729 : (729 : ℝ) ≤ 800 := by norm_num
          gcongr
  rw [hsplit]
  linarith

private lemma prod_nat_rpow_neg_three_eq {Z3 : ℝ} (hZ3 : Z3 = ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) :
    (∑' k : ℕ × ℕ, ((k.1 : ℝ) ^ (-3 : ℝ)) * ((k.2 : ℝ) ^ (-3 : ℝ))) = Z3 ^ 2 := by
  have hs3 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) :=
    (Real.summable_nat_rpow (p := -3)).mpr (by norm_num)
  have h1 : (∑' k : ℕ × ℕ, ((k.1 : ℝ) ^ (-3 : ℝ)) * ((k.2 : ℝ) ^ (-3 : ℝ))) =
      (∑' k₁ : ℕ, (k₁ : ℝ) ^ (-3 : ℝ)) * (∑' k₂ : ℕ, (k₂ : ℝ) ^ (-3 : ℝ)) :=
    (tsum_mul_tsum_of_summable_norm
      (hs3.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hs3.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)).symm
  rw [h1, ← hZ3, sq]

/-- Tail bound for terms with `q ∣ n₁` or `q ∣ n₂` in the two-dimensional `secondMomentWeight`
sum. -/
theorem tsum_qdiv_T_le {even : Bool} {q : ℕ} (hq : 0 < q) {C₃ : ℝ} (hC₃ : 0 < C₃)
    (hW3 : ∀ y : ℝ, 0 < y → ‖secondMomentWeight even y‖ ≤ C₃ * y ^ (-3 : ℝ)) :
    (∑' p : ℕ × ℕ,
      if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
          ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
      else 0) ≤
      2 * C₃ * (∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)) ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let Z3 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-3 : ℝ)
  have hZ3_nn : 0 ≤ Z3 := tsum_nonneg fun _ ↦ by positivity
  let Tnorm : ℕ × ℕ → ℝ := fun p ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
    else 0
  have hT_div_norm : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      Tnorm p ≤ C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) := by
    intro p hp1 hp2
    simp only [Tnorm, hp1, hp2, and_self, ↓reduceIte, norm_div]
    have hden : ‖((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ =
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Nat.cast_mul]
    have hW := hW3 (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) (by positivity)
    have hdiv1 : (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ) =
        (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) := by
      rw [Nat.cast_mul, Real.div_rpow (by positivity) hq_pos.le,
        Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm]
    have hdiv2 : ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) /
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) =
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]; norm_num
    rw [hden]
    calc ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ /
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (C₃ * (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) ^ (-3 : ℝ)) /
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = C₃ * (q : ℝ) ^ (3 : ℝ) * (((p.1 : ℝ) * (p.2 : ℝ)) ^ (-3 : ℝ) /
            ((p.1 : ℝ) * (p.2 : ℝ)) ^ (1 / 2 : ℝ)) := by rw [hdiv1]; ring
      _ = C₃ * (q : ℝ) ^ (3 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) := by rw [hdiv2]
  have hS_a : Summable (fun p : ℕ × ℕ ↦
      if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) := by
    refine ((summable_prod_nat_rpow (p := 3) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun p ↦ ?_)
    split_ifs with hp
    · have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.2.1
      have hp2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.2
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    · positivity
  have hS_b : Summable (fun p : ℕ × ℕ ↦
      if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) := by
    refine ((summable_prod_nat_rpow (p := 3) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun p ↦ ?_)
    split_ifs with hp
    · have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.2.1
      have hp2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.2
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    · positivity
  have hsum_a : (∑' p : ℕ × ℕ,
      if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) ≤
      (q : ℝ) ^ (-7 / 2 : ℝ) * Z3 ^ 2 := by
    let fa : ℕ × ℕ → ℕ × ℕ := fun k ↦ (q * k.1, k.2)
    have hfa_inj : Function.Injective fa := by
      intro x y h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext (mul_left_cancel₀ hq.ne' h1) h2
    let Fa : ℕ × ℕ → ℝ := fun p ↦
      if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0
    have hts_a : ∑' p : ℕ × ℕ, Fa p = ∑' k : ℕ × ℕ, Fa (fa k) := by
      symm
      refine hfa_inj.tsum_eq ?_
      intro p hp
      have hpF : Fa p ≠ 0 := by simpa using hp
      have hcond : q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 := by
        by_contra hnot; exact hpF (by simp [Fa, hnot])
      rcases hcond.1 with ⟨k1, hk1⟩
      exact ⟨(k1, p.2), by ext <;> simp [fa, hk1]⟩
    rw [show (∑' p : ℕ × ℕ, _) = ∑' p : ℕ × ℕ, Fa p from rfl, hts_a]
    have hdom_a : Summable (fun k : ℕ × ℕ ↦
        (q : ℝ) ^ (-7 / 2 : ℝ) * (((k.1 : ℝ) ^ (-3 : ℝ)) * ((k.2 : ℝ) ^ (-3 : ℝ)))) :=
      (summable_prod_nat_rpow (p := 3) (by norm_num)).mul_left _
    have hSa_k : Summable (fun k : ℕ × ℕ ↦ Fa (fa k)) := hS_a.comp_injective hfa_inj
    have hterm_a : ∀ k : ℕ × ℕ, Fa (fa k) ≤
        (q : ℝ) ^ (-7 / 2 : ℝ) * (((k.1 : ℝ) ^ (-3 : ℝ)) * ((k.2 : ℝ) ^ (-3 : ℝ))) := fun k ↦ by
      dsimp [Fa, fa]
      split_ifs with hk
      · have hk1 : 1 ≤ k.1 := Nat.pos_of_mul_pos_left hk.2.1
        have hk2 : 1 ≤ k.2 := hk.2.2
        have hk12 : (1 : ℝ) ≤ (k.1 : ℝ) * (k.2 : ℝ) := by
          have h11 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
          have h22 : (1 : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast hk2
          nlinarith
        have hmul : (((q * k.1 : ℕ) : ℝ) * (k.2 : ℝ)) ^ (-7 / 2 : ℝ) =
            (q : ℝ) ^ (-7 / 2 : ℝ) * ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-7 / 2 : ℝ) := by
          push_cast; rw [mul_assoc, Real.mul_rpow hq_pos.le (by positivity)]
        have hexp : ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-7 / 2 : ℝ) ≤
            ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk12 (by norm_num)
        have hexp2 : ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-3 : ℝ) =
            (k.1 : ℝ) ^ (-3 : ℝ) * (k.2 : ℝ) ^ (-3 : ℝ) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [hmul, ← hexp2]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      · positivity
    calc ∑' k : ℕ × ℕ, Fa (fa k)
        ≤ ∑' k : ℕ × ℕ,
            (q : ℝ) ^ (-7 / 2 : ℝ) * (((k.1 : ℝ) ^ (-3 : ℝ)) * ((k.2 : ℝ) ^ (-3 : ℝ))) :=
          hSa_k.tsum_le_tsum hterm_a hdom_a
      _ = (q : ℝ) ^ (-7 / 2 : ℝ) * Z3 ^ 2 := by
          rw [tsum_mul_left, prod_nat_rpow_neg_three_eq rfl]
  have hsum_b : (∑' p : ℕ × ℕ,
      if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) ≤
      (q : ℝ) ^ (-7 / 2 : ℝ) * Z3 ^ 2 := by
    have hswap : (∑' p : ℕ × ℕ,
        if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) =
        ∑' p : ℕ × ℕ,
          if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0 := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
        if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0)]
      refine tsum_congr fun p ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm (p.1 : ℝ), and_comm]
    rw [hswap]
    exact hsum_a
  have hterm_split : ∀ p : ℕ × ℕ,
      (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then Tnorm p else 0) ≤
        C₃ * (q : ℝ) ^ (3 : ℝ) *
          ((if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) +
           (if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
             ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0)) := by
    intro p
    by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
    · have hTp := hT_div_norm p hp.1 hp.2
      by_cases h1 : q ∣ p.1 <;> by_cases h2 : q ∣ p.2
      · simp only [h1, h2, or_self, hp, and_self, ↓reduceIte]
        nlinarith [show 0 ≤ ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) by positivity,
          show 0 ≤ C₃ * (q : ℝ) ^ (3 : ℝ) by positivity]
      · simp only [h1, h2, or_false, hp, and_self, false_and, ↓reduceIte, add_zero]
        exact hTp
      · simp only [h1, h2, false_or, hp, and_self, false_and, ↓reduceIte, zero_add]
        exact hTp
      · simp only [h1, h2, or_self, false_and, ↓reduceIte]; positivity
    · simp [hp]
  have hS_rhs : Summable (fun p : ℕ × ℕ ↦ C₃ * (q : ℝ) ^ (3 : ℝ) *
      ((if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) +
       (if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0))) :=
    (hS_a.add hS_b).mul_left _
  have hS_lhs : Summable (fun p : ℕ × ℕ ↦
      if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then Tnorm p else 0) :=
    hS_rhs.of_nonneg_of_le (fun _ ↦ by dsimp [Tnorm]; split_ifs <;> positivity) hterm_split
  have hq4 : (q : ℝ) ^ (3 : ℝ) * (q : ℝ) ^ (-7 / 2 : ℝ) = (q : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hrew : (fun p : ℕ × ℕ ↦
      if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ‖secondMomentWeight even (((p.1 * p.2 : ℕ) : ℝ) / (q : ℝ)) /
          ((p.1 * p.2 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖
      else 0) =
      fun p : ℕ × ℕ ↦ if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then Tnorm p else 0 := by
    ext p; by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2 <;> simp [Tnorm, hp]
  rw [hrew]
  calc ∑' p : ℕ × ℕ, (if (q ∣ p.1 ∨ q ∣ p.2) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then Tnorm p else 0)
      ≤ ∑' p : ℕ × ℕ, C₃ * (q : ℝ) ^ (3 : ℝ) *
          ((if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) +
           (if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0)) :=
        hS_lhs.tsum_le_tsum hterm_split hS_rhs
    _ = C₃ * (q : ℝ) ^ (3 : ℝ) *
          ((∑' p : ℕ × ℕ, if q ∣ p.1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
              ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) +
           ∑' p : ℕ × ℕ, if q ∣ p.2 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 then
              ((p.1 : ℝ) * (p.2 : ℝ)) ^ (-7 / 2 : ℝ) else 0) := by
        rw [tsum_mul_left, hS_a.tsum_add hS_b]
    _ ≤ C₃ * (q : ℝ) ^ (3 : ℝ) *
          ((q : ℝ) ^ (-7 / 2 : ℝ) * Z3 ^ 2 + (q : ℝ) ^ (-7 / 2 : ℝ) * Z3 ^ 2) := by
        gcongr
    _ = 2 * C₃ * Z3 ^ 2 * ((q : ℝ) ^ (3 : ℝ) * (q : ℝ) ^ (-7 / 2 : ℝ)) := by ring
    _ = 2 * C₃ * Z3 ^ 2 * (q : ℝ) ^ (-1 / 2 : ℝ) := by rw [hq4]

end DirichletCharacter
