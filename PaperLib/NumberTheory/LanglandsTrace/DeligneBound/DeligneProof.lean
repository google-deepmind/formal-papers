module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.BorelDwork
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DifferentialIrred
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DiskFrobenius
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkFrobeniusTrace
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.FiniteFieldModel
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.MomentZeta
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.TensorDiffPurity

import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Complete Proof of Deligne's Bound for `n`-Dimensional Hyper-Kloosterman Sums

Assembles the pure-proof under standard Lean axioms of `AddChar.deligne_hyperKloosterman_bound`
via `p`-adic Dwork
cohomology, Borel–Dwork rationality, and tensor-product differential purity:

1. **Differential semisimplicity of Dwork connections** (`dworkConnMatrix_isDiffSemisimple`):
   transfers `DworkKoszul.dworkConnMatrix_norm_approx_at_b` and `DworkFrobeniusMatrix` into
   `DifferentialIrred.isDiffSemisimple_of_dwork_data`, then restricts via
   `ofTateDiskField_restrict`.
2. **Rationality and single-pole determination of `momentZetaSeries`** (`momentZeta_poly_bound`):
   combines `DworkFrobeniusTrace.sum_trace_frobMatIter_tensor_eq_moment`,
   `DiskFrobenius.momentSeries_mul_fredholmDet_eq`, `BorelDwork.borel_dwork_rational`,
   `DiskFrobenius.exists_tateDisk_horizontal_frob_eigenvector`, and
   `TensorDiffPurity.eigenvalue_eq_of_dwork_tensor_frob` to show that every pole of the `2k`-th
   moment zeta series equals `q^{-(k m + 1)}`.
3. **Final purity bound** (`Dwork.deligne_hyperKloosterman_bound_proof`): extracts the complex
   Frobenius eigenvalues `α : Fin (m + 1) → ℂ` via `FiniteFieldModel`, bounds
   `‖α j‖ ^ (2 * k) ≤ q ^ (k * m + 1)` for every `k ≥ 1` via `BorelDwork.norm_le_of_sum_pow_le`,
   and lets `k → ∞`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix

/-! ### Part 1: Differential Semisimplicity of Dwork Connections -/

section ConnectionSemisimplicity

private lemma exists_norm_rpow_quarter (p : ℕ) [Fact p.Prime] :
    ∃ c₀ : ℂ_[p], ‖c₀‖ = (p : ℝ) ^ ((1 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p])⁻¹) (by norm_num : 0 < 4)
  refine ⟨c₀, ?_⟩
  have hpow : ‖c₀‖ ^ 4 = ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [← norm_pow, hc₀, norm_inv, norm_p_padicComplex, inv_inv,
      ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hp_pos.le]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg c₀) (Real.rpow_nonneg hp_pos.le _) (by norm_num : 4 ≠ 0)).mp
    hpow

private lemma dworkConnMatrix_isDiffSemisimple (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (s : ℤˣ)
    {d : ℕ} (hd : 1 ≤ d) :
    let q := p ^ d
    let r_q := dworkRadiusQ p m d
    let G_s : Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (PosReal.pow r_q q)) :=
      (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s).map
        (TateDisk.restrict (dworkRadiusQ_pow_le p m hd))
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G_s.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow (one_lt_dworkRadiusQ p m d)
          (Nat.pow_pos (Fact.out : p.Prime).pos)))))) := by
  intro q r_q G_s
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hB_pos : 0 < dworkB p := by
    have hB : dworkB p = 1 / ((p : ℝ) - 1) + 1 / 4 := rfl
    rw [hB]
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  let r_c : PosReal := dworkRadius p (m + 1) (dworkC p)
  let r_b : PosReal := dworkRadius p (m + 1) (dworkB p)
  have hr_c : 1 < r_c.val := one_lt_dworkRadius_dworkC p m
  have hr_b : 1 < r_b.val := one_lt_dworkRadius (Nat.succ_pos m) hB_pos
  have hr_bc : r_b.val ≤ (PosReal.pow r_c p).val :=
    (dworkRadius_mono (p := p) (n := m + 1) dworkB_le_p_mul_dworkC).trans_eq
      (dworkRadius_mul p (m + 1) (dworkC p))
  obtain ⟨c₀, hc₀_eq⟩ := exists_norm_rpow_quarter p
  have hc₀ : 1 < ‖c₀‖ := by
    rw [hc₀_eq]
    exact Real.one_lt_rpow hp1 (by norm_num)
  have hc₀_ne : c₀ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc₀)
  let α : ℂ_[p] := (dworkGammaSigned p s / c₀) ^ (m + 1)
  have happrox := dworkConnMatrix_norm_approx_at_b (p := p) (m := m) s hc₀_eq
  dsimp only at happrox
  have hα : ‖α‖ * r_b.val = 1 := by
    have hu := happrox.1
    rwa [norm_smul, TateDisk.norm_T] at hu
  have hG_ss_p := isDiffSemisimple_of_dwork_data (p := p) (n := m + 1) (by omega)
    hr_c hr_b hr_bc (dworkConnMatrixAtPow p m s) (dworkFrobMatrixP p m s)
    (dworkConnMatrixAtPow_evalZero p m s) (dworkFrobMatrixP_evalZero_det_ne_zero p m s)
    (dworkFrobMatrixP_ode p m s) c₀ α hc₀ hα (fun i j => by
      have hcoef : c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1) = c₀⁻¹ * c₀ ^ i.val * c₀⁻¹ ^ j.val := by
        rw [zpow_sub₀ hc₀_ne, zpow_sub₀ hc₀_ne, zpow_natCast, zpow_natCast, zpow_one, inv_pow]
        field_simp [hc₀_ne]
      have hres : TateDisk.restrict hr_bc (dworkConnMatrixAtPow p m s i j) =
          dworkConnMatrix le_rfl dworkB_le_p_mul_dworkC s i j :=
        dworkConnMatrixAtPow_restrict_dworkB p m s i j
      have hjord : jordanShiftMatrix ℂ_[p] (m + 1) i j • (1 : TateDisk p r_b) =
          jordanShiftMatrix (TateDisk p r_b) (m + 1) i j := by
        rw [jordanShiftMatrix_apply, jordanShiftMatrix_apply]
        by_cases hij : i.val = j.val + 1
        · simp only [hij, ↓reduceIte, one_smul]
        · simp only [hij, ↓reduceIte, zero_smul]
      have hcond : (i.val = 0 ∧ j.val = m + 1 - 1) ↔ (i = 0 ∧ j = Fin.last m) :=
        ⟨fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext (by simp only [Fin.val_last]; omega)⟩,
          fun ⟨h1, h2⟩ => ⟨by rw [h1]; rfl, by rw [h2]; simp⟩⟩
      have hlt : (p : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
      rw [hcoef, hres, hjord]
      simpa only [hcond] using (happrox.2 i j).trans_lt hlt)
  have hG_eq : G_s.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow (one_lt_dworkRadiusQ p m d) (Nat.pow_pos hp.pos))) =
      (dworkConnMatrixAtPow p m s).map
        (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_c hp.pos)) := by
    have hr_pc : 1 < (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)).val :=
      one_lt_dworkRadius (Nat.succ_pos m) (mul_pos hp_pos dworkC_pos)
    ext i j
    simp only [Matrix.map_apply, G_s]
    have h1 := ofTateDiskField_restrict (p := p)
      (PosReal.one_lt_pow (one_lt_dworkRadiusQ p m d) (Nat.pow_pos hp.pos))
      hr_pc (dworkRadiusQ_pow_le p m hd)
      (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s i j)
    have h2 := ofTateDiskField_restrict (p := p)
      (PosReal.one_lt_pow hr_c hp.pos) hr_pc (dworkRadius_pow_dworkC_le p m)
      (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s i j)
    exact h1.trans h2.symm
  rw [hG_eq]
  exact hG_ss_p

end ConnectionSemisimplicity

/-! ### Part 2: Coprime Rational Form and Single-Pole Polynomial Factorization -/

section RationalFactorization

private lemma exists_coprime_poly_mul_eq {F : PowerSeries ℚ} {P₀ Q₀ : Polynomial ℚ}
    (hQ₀ : Q₀.coeff 0 = 1) (hEq : (Q₀ : PowerSeries ℚ) * F = (P₀ : PowerSeries ℚ)) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
      (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ) := by
  let g : Polynomial ℚ := EuclideanDomain.gcd P₀ Q₀
  obtain ⟨P₁, hP₁⟩ := EuclideanDomain.gcd_dvd_left P₀ Q₀
  obtain ⟨Q₁, hQ₁⟩ := EuclideanDomain.gcd_dvd_right P₀ Q₀
  have hprod0 : g.coeff 0 * Q₁.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hQ₁, hQ₀]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hprod0
  have hQ₁0 : Q₁.coeff 0 ≠ 0 := right_ne_zero_of_mul_eq_one hprod0
  have hg_ne : g ≠ 0 := fun h0 => hg0 (by rw [h0, Polynomial.coeff_zero])
  have hg_ps_ne : (g : PowerSeries ℚ) ≠ 0 := fun h0 => hg_ne (Polynomial.coe_eq_zero_iff.mp h0)
  have hEq₁ : (Q₁ : PowerSeries ℚ) * F = (P₁ : PowerSeries ℚ) := by
    apply mul_left_cancel₀ hg_ps_ne
    rw [← mul_assoc, ← Polynomial.coe_mul, ← hQ₁, ← Polynomial.coe_mul, ← hP₁]
    exact hEq
  have hcop₁ : IsCoprime P₁ Q₁ := by
    refine ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA P₀ Q₀ * P₁ + EuclideanDomain.gcdB P₀ Q₀ * Q₁)
        = (g * P₁) * EuclideanDomain.gcdA P₀ Q₀ + (g * Q₁) * EuclideanDomain.gcdB P₀ Q₀ := by
          ring
      _ = P₀ * EuclideanDomain.gcdA P₀ Q₀ + Q₀ * EuclideanDomain.gcdB P₀ Q₀ := by
          rw [← hP₁, ← hQ₁]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀).symm
      _ = g * 1 := (mul_one g).symm
  let c : ℚ := (Q₁.coeff 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hQ₁0
  refine ⟨Polynomial.C c * P₁, Polynomial.C c * Q₁, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hQ₁0]
  · obtain ⟨A, B, hAB⟩ := hcop₁
    refine ⟨Polynomial.C c⁻¹ * A, Polynomial.C c⁻¹ * B, ?_⟩
    calc Polynomial.C c⁻¹ * A * (Polynomial.C c * P₁) +
          Polynomial.C c⁻¹ * B * (Polynomial.C c * Q₁)
        = Polynomial.C (c⁻¹ * c) * (A * P₁ + B * Q₁) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc, map_one, hAB, mul_one]
  · rw [Polynomial.coe_mul, mul_assoc, hEq₁, ← Polynomial.coe_mul]

private lemma eq_pow_one_sub_of_all_roots_eq {p : ℕ} [Fact p.Prime] {Q : Polynomial ℚ}
    (hQ0 : Q.coeff 0 = 1) {Λ : ℚ} (hΛ : Λ ≠ 0)
    (hroots : ∀ z : ℂ_[p], (Q.map (Rat.castHom ℂ_[p])).eval z = 0 → z = (Λ : ℂ_[p])⁻¹) :
    Q = (1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree := by
  let φ : ℚ →+* ℂ_[p] := Rat.castHom ℂ_[p]
  let Qp : Polynomial ℂ_[p] := Q.map φ
  have hQp0 : Qp.coeff 0 = 1 := by
    simp only [Qp, Polynomial.coeff_map, hQ0, map_one]
  have hQp_ne : Qp ≠ 0 := fun h0 => by
    have := hQp0; rw [h0, Polynomial.coeff_zero] at this; exact zero_ne_one this
  have hdeg : Qp.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective φ.injective Q
  have hsplit : Qp.Splits := IsAlgClosed.splits Qp
  have hprod := hsplit.eq_prod_roots
  have hcard : Qp.roots.card = Q.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  have hmem : ∀ a ∈ Qp.roots, a = (Λ : ℂ_[p])⁻¹ := fun a ha =>
    hroots a ((Polynomial.mem_roots hQp_ne).mp ha)
  have hroots_eq : (Qp.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) ^ Q.natDegree := by
    have hmap : Qp.roots.map (fun a => Polynomial.X - Polynomial.C a) =
        Multiset.replicate Q.natDegree (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) := by
      refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      rw [hmem a ha]
    rw [hmap, Multiset.prod_replicate]
  rw [hroots_eq] at hprod
  have hΛp : (Λ : ℂ_[p]) ≠ 0 := by exact_mod_cast hΛ
  have heval0 : Qp.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQp0]
  have hlead_mul : Qp.leadingCoeff * (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree = 1 := by
    have h0 := congr_arg (Polynomial.eval 0) hprod
    rw [heval0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub] at h0
    exact h0.symm
  have hlead : Qp.leadingCoeff = (-(Λ : ℂ_[p])) ^ Q.natDegree := by
    have hinv : (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree * (-(Λ : ℂ_[p])) ^ Q.natDegree = 1 := by
      rw [← mul_pow, neg_mul_neg, inv_mul_cancel₀ hΛp, one_pow]
    calc Qp.leadingCoeff
        = Qp.leadingCoeff * (( -(Λ : ℂ_[p])⁻¹) ^ Q.natDegree * (-(Λ : ℂ_[p])) ^ Q.natDegree) := by
          rw [hinv, mul_one]
      _ = (Qp.leadingCoeff * (-(Λ : ℂ_[p])⁻¹) ^ Q.natDegree) * (-(Λ : ℂ_[p])) ^ Q.natDegree := by
          ring
      _ = (-(Λ : ℂ_[p])) ^ Q.natDegree := by rw [hlead_mul, one_mul]
  have hQp_eq : Qp = ((1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree).map φ := by
    rw [hprod, hlead, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_pow, ← mul_pow]
    congr 1
    have h1 : Polynomial.C (-(Λ : ℂ_[p])) * (Polynomial.X - Polynomial.C (Λ : ℂ_[p])⁻¹) =
        1 - Polynomial.C (φ Λ) * Polynomial.X := by
      rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hΛp, map_neg, map_neg, map_one,
        sub_neg_eq_add]
      change -(Polynomial.C (Λ : ℂ_[p])) * Polynomial.X + 1 =
        1 - Polynomial.C (Λ : ℂ_[p]) * Polynomial.X
      ring
    exact h1
  exact Polynomial.map_injective φ φ.injective hQp_eq

end RationalFactorization

/-! ### Part 3: Moment Zeta Rationality, Purity Bound, and Main Theorem -/

section MainProof

private lemma momentZeta_poly_bound {p m d k : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ r : ℕ, 1 ≤ r →
      (hyperKloostermanMoment p d (m + 1) k r : ℝ) ≤
        C * ((r + 1 : ℝ) ^ (e + 1)) * (((p ^ d : ℕ) : ℝ) ^ (k * m + 1)) ^ r := by
  have hp : p.Prime := Fact.out
  set q : ℕ := p ^ d
  have hq : 2 ≤ q := two_le_prime_pow p hd
  have hq_pos : 0 < q := by omega
  let r_q : PosReal := dworkRadiusQ p m d
  have hr_q : 1 < r_q.val := one_lt_dworkRadiusQ p m d
  let N : ℕ := (m + 1) ^ (2 * k)
  let eIdx : (Fin (2 * k) → Fin (m + 1)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [N])
  let sSign : Fin (2 * k) → ℤˣ := fun i => if i.val < k then 1 else -1
  let G_fac : Fin (2 * k) → Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (PosReal.pow r_q q)) :=
    fun r => (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl (sSign r)).map
      (TateDisk.restrict (dworkRadiusQ_pow_le p m hd))
  let M_fac : Fin (2 * k) → Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p r_q) :=
    fun r => dworkFrobMatrixQ p m (sSign r) d
  let G_tot : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r_q q)) :=
    (tensorMatrixSum G_fac).reindex eIdx eIdx
  let M_tot : Matrix (Fin N) (Fin N) (TateDisk p r_q) :=
    (tensorMatrixProd M_fac).reindex eIdx eIdx
  let φ : ℚ →+* ℂ_[p] := Rat.castHom ℂ_[p]
  let F_q : PowerSeries ℚ := momentZetaSeries p d (m + 1) k
  let F_p : PowerSeries ℂ_[p] := PowerSeries.map φ F_q
  let Ψ := diskFrobCLM (p := p) q hq hr_q M_tot
  -- Step 1: Fredholm determinant quotient identity `F_p * det(1 - q T Ψ) = det(1 - T Ψ)`
  have hF0 : PowerSeries.constantCoeff F_p = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_momentZetaSeries, map_one]
  have hFode : PowerSeries.X * PowerSeries.derivative F_p =
      PowerSeries.mk (fun r => if r = 0 then 0 else
        (hyperKloostermanMoment p d (m + 1) k r : ℂ_[p])) * F_p := by
    have hq_ode := congr_arg (PowerSeries.map φ) (X_mul_derivative_momentZetaSeries p d (m + 1) k)
    have hderiv_map : PowerSeries.map φ (PowerSeries.derivative F_q) =
        PowerSeries.derivative F_p := by
      ext n
      simp [F_p, PowerSeries.coeff_map, PowerSeries.coeff_derivative]
    rw [map_mul, map_mul, PowerSeries.map_X, hderiv_map] at hq_ode
    convert hq_ode using 2
    ext r
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map]
    split_ifs <;> simp [φ]
  have hdet : F_p * fredholmDet ((q : ℂ_[p]) • Ψ) = fredholmDet Ψ := by
    refine momentSeries_mul_fredholmDet_eq hq hr_q M_tot hF0 hFode fun r hr => ?_
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) (one_le_pow_sub_one hq hr)
    refine ⟨ζ, hζ, ?_⟩
    exact (sum_trace_frobMatIter_tensor_eq_moment hm hd hk eIdx r hr hζ).symm
  -- Step 2: Borel–Dwork rationality over `ℚ` and coprime reduction
  obtain ⟨C₀, hC₀, harch⟩ := abs_momentZetaCoeff_le p d (m + 1) k
  have hΨ_nuc : IsNuclear Ψ := isNuclear_diskFrobCLM q hq hr_q M_tot
  have hprod_bd : PowerSeries.mk (fun n => (momentZetaCoeff p d (m + 1) k n : ℂ_[p])) *
        PowerSeries.mk (fredholmCoeff ((q : ℂ_[p]) • Ψ)) =
      PowerSeries.mk (fredholmCoeff Ψ) := by
    have hFp_mk : PowerSeries.mk (fun n => (momentZetaCoeff p d (m + 1) k n : ℂ_[p])) = F_p := by
      ext n
      simp only [PowerSeries.coeff_mk, F_p, F_q, PowerSeries.coeff_map,
        coeff_momentZetaSeries_eq_intCast, φ, map_intCast]
    have hdet1 : PowerSeries.mk (fredholmCoeff ((q : ℂ_[p]) • Ψ)) =
        fredholmDet ((q : ℂ_[p]) • Ψ) := by
      ext n; simp [coeff_fredholmDet]
    have hdet2 : PowerSeries.mk (fredholmCoeff Ψ) = fredholmDet Ψ := by
      ext n; simp [coeff_fredholmDet]
    rw [hFp_mk, hdet1, hdet2, hdet]
  have hh0 : fredholmCoeff ((q : ℂ_[p]) • Ψ) 0 = 1 :=
    fredholmCoeff_zero _
  obtain ⟨P₀, Q₀, hQ₀, hQF₀⟩ := borel_dwork_rational (momentZetaCoeff p d (m + 1) k) C₀ hC₀ harch
    (fredholmCoeff Ψ) (fredholmCoeff ((q : ℂ_[p]) • Ψ))
    hΨ_nuc.isPadicEntire_fredholmCoeff (hΨ_nuc.smul _).isPadicEntire_fredholmCoeff hh0 hprod_bd
  have hFq_mk : PowerSeries.mk (fun n => (momentZetaCoeff p d (m + 1) k n : ℚ)) = F_q := by
    ext n; simp [F_q, coeff_momentZetaSeries_eq_intCast]
  rw [hFq_mk] at hQF₀
  obtain ⟨P, Q, hQ0, hcop, hQF⟩ := exists_coprime_poly_mul_eq hQ₀ hQF₀
  -- Step 3: Verify factor ODE, factor `T = 0` data, and factor differential semisimplicity
  have hode_fac : ∀ (r : Fin (2 * k)) (i j : Fin (m + 1)),
      TateDisk.D (M_fac r i j) +
        (q : ℂ_[p]) • ∑ l : Fin (m + 1),
          TateDisk.frob q (by omega) (G_fac r i l) * M_fac r l j =
      ∑ l : Fin (m + 1), M_fac r i l *
        TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_fac r l j) := fun r i j => by
    have h := dworkFrobMatrixQ_ode p m (sSign r) hd i j
    have hfrob_eq : ∀ l, TateDisk.frob q (by omega) (G_fac r i l) =
        tateFrobRes (p ^ d) (Nat.pow_pos hp.pos) (dworkRadiusQ_pow_le p m hd)
          (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl (sSign r) i l) := fun l =>
      TateDisk.ext fun k => by
        simp [G_fac, coeff_tateFrobRes, TateDisk.coeff_frob, TateDisk.coeff_restrict, q]
    have hres_eq : ∀ l, TateDisk.restrict (PosReal.le_pow hr_q.le (by omega)) (G_fac r l j) =
        TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m d)
          (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl (sSign r) l j) := fun l =>
      TateDisk.ext fun _ => rfl
    simp_rw [hfrob_eq, hres_eq]
    exact h
  have hode_tot := tensorMatrixProd_reindex_ode q hq r_q hr_q eIdx G_fac M_fac hode_fac
  have hG0 : ∀ r i j, TateDisk.evalZero (G_fac r i j) = jordanShiftMatrix ℂ_[p] (m + 1) i j :=
    fun r i j => by
      dsimp only [G_fac]
      rw [Matrix.map_apply, TateDisk.evalZero_apply, TateDisk.coeff_restrict,
        ← TateDisk.evalZero_apply]
      exact dworkConnMatrix_evalZero dworkB_le_p_mul_dworkC le_rfl (sSign r) i j
  have hM0_lower : ∀ r (i j : Fin (m + 1)), i.val < j.val → TateDisk.evalZero (M_fac r i j) = 0 :=
    fun r i j hij => dworkFrobMatrixQ_evalZero_eq_zero_of_lt p m (sSign r) d hij
  have hM0_diag : ∀ r (j : Fin (m + 1)), TateDisk.evalZero (M_fac r j j) = (q : ℂ_[p]) ^ j.val :=
    fun r j => dworkFrobMatrixQ_evalZero_diag p m (sSign r) d j
  have hss_fac : ∀ r : Fin (2 * k),
      IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
        (-((G_fac r).map (ofTateDiskField (p := p) (PosReal.one_lt_pow hr_q (by omega)))))) :=
    fun r => dworkConnMatrix_isDiffSemisimple p m hm (sSign r) hd
  -- Step 4: Every root `z₀ ∈ ℂ_[p]` of `Q` equals `(q^(k*m + 1))⁻¹`
  let Λ : ℚ := ((q ^ (k * m + 1) : ℕ) : ℚ)
  have hΛ_pos : (0 : ℚ) < Λ := Nat.cast_pos.mpr (Nat.pow_pos hq_pos)
  have hQF_p : (Q.map φ).toPowerSeries * F_p = (P.map φ).toPowerSeries := by
    have hmap := congr_arg (PowerSeries.map φ) hQF
    rw [map_mul] at hmap
    have hpoly : ∀ R : Polynomial ℚ, PowerSeries.map φ (R : PowerSeries ℚ) =
        (R.map φ).toPowerSeries := fun R => by
      ext n
      simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [hpoly Q, hpoly P] at hmap
    exact hmap
  have hroots : ∀ z₀ : ℂ_[p], (Q.map φ).eval z₀ = 0 → z₀ = (Λ : ℂ_[p])⁻¹ := by
    intro z₀ hQz₀
    have hz₀ : z₀ ≠ 0 := by
      intro h0; subst h0
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hQ0, map_one] at hQz₀
      exact one_ne_zero hQz₀
    have hPz₀ : (P.map φ).eval z₀ ≠ 0 := by
      intro hP0
      obtain ⟨A, B, hAB⟩ := hcop
      have h1 := congr_arg (fun R => (R.map φ).eval z₀) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hP0, hQz₀, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    obtain ⟨v, hv_ne, hv_ode, _, hv_eig⟩ :=
      exists_tateDisk_horizontal_frob_eigenvector q hq hr_q M_tot G_tot hode_tot hdet hQF_p
        hz₀ hQz₀ hPz₀
    have heig := eigenvalue_eq_of_dwork_tensor_frob (by omega : 2 ≤ m + 1) hk q hq r_q hr_q eIdx
      G_fac M_fac hG0 hM0_lower hM0_diag hode_fac hss_fac v hv_ne hv_ode hv_eig
    have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hqz : (q : ℂ_[p]) * z₀ = ((q : ℂ_[p]) ^ (k * m))⁻¹ := by
      rw [← inv_inv ((q : ℂ_[p]) * z₀), heig, Nat.add_sub_cancel]
    have hΛ_cast : (Λ : ℂ_[p]) = (q : ℂ_[p]) ^ (k * m + 1) := by
      simp [Λ]
    rw [hΛ_cast, pow_succ', mul_inv]
    apply mul_left_cancel₀ hq_ne
    rw [hqz, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  have hQ_eq : Q = (1 - Polynomial.C Λ * Polynomial.X) ^ Q.natDegree :=
    eq_pow_one_sub_of_all_roots_eq hQ0 hΛ_pos.ne' hroots
  rw [hQ_eq] at hQF
  -- Step 5: Extract polynomial growth bound for `hyperKloostermanMoment`
  obtain ⟨C, hC, hbound⟩ :=
    coeff_bound_of_pow_one_sub_mul_eq_poly F_q P Λ hΛ_pos Q.natDegree hQF
  refine ⟨C, hC, Q.natDegree, fun r hr => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv := moment_div_le_momentZetaCoeff (p := p) (d := d) (n := m + 1) (k := k) hr
  have hcoeff := hbound r
  rw [coeff_momentZetaSeries_eq_intCast] at hcoeff
  have hΛ_real : (Λ : ℝ) = ((q : ℝ) ^ (k * m + 1)) := by
    simp [Λ]
  rw [hΛ_real] at hcoeff
  have hle_abs : (momentZetaCoeff p d (m + 1) k r : ℝ) ≤
      C * ((r + 1 : ℝ) ^ Q.natDegree) * ((q : ℝ) ^ (k * m + 1)) ^ r :=
    (le_abs_self _).trans (by simpa only [Rat.cast_intCast] using hcoeff)
  have hmom_nonneg : (0 : ℝ) ≤ (hyperKloostermanMoment p d (m + 1) k r : ℝ) := by
    exact_mod_cast hyperKloostermanMoment_nonneg p d (m + 1) k r
  calc (hyperKloostermanMoment p d (m + 1) k r : ℝ)
      ≤ (r : ℝ) * (momentZetaCoeff p d (m + 1) k r : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hr_pos).mp hdiv
    _ ≤ (r + 1 : ℝ) * (C * ((r + 1 : ℝ) ^ Q.natDegree) * ((q : ℝ) ^ (k * m + 1)) ^ r) :=
        mul_le_mul (by linarith) hle_abs
          (le_trans (div_nonneg hmom_nonneg hr_pos.le) hdiv)
          (by positivity)
    _ = C * ((r + 1 : ℝ) ^ (Q.natDegree + 1)) * ((q : ℝ) ^ (k * m + 1)) ^ r := by
        rw [pow_succ]; ring

/-- Complete proof under standard Lean axioms of Deligne's bound for `n`-dimensional
hyper-Kloosterman sums. -/
theorem deligne_hyperKloosterman_bound_proof
    {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 1 ≤ n) (a : Eˣ) :
    ‖AddChar.hyperKloostermanSum ψ n a‖ ≤ (n : ℝ) * (Fintype.card E : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      set m := m' + 1
      have hm : 1 ≤ m := Nat.succ_pos m'
      obtain ⟨p, d, hp, hd, hcard, a₀, hKl_eq⟩ :=
        exists_canonical_hyperKloostermanSum hψ (m + 1) a
      let _ : Fact p.Prime := hp
      have hp_prime : p.Prime := hp.out
      set q : ℕ := p ^ d
      have hq : 2 ≤ q := two_le_prime_pow p hd
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Extract complex Frobenius eigenvalues `α : Fin (m + 1) → ℂ`
      let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ_[p] :=
        (dworkFrobMatrixQ p m 1 d).map
          (TateDisk.eval (teichLift p (a₀ : FqSubfield p d 1).val)
            ((norm_teichLift_le_one _).trans (one_lt_dworkRadiusQ p m d).le))
      obtain ⟨α, hα⟩ := exists_complex_roots_of_padic_matrix_trace hd a₀
        (dworkTheta_one_pow_p (p := p)) (dworkTheta_one_ne_one (p := p))
        (expTwoPiI_pow hp_prime.ne_zero) (expTwoPiI_ne_one hp_prime.one_lt) M₀
        (trace_dworkFrobMatrixQ_eval_teichLift_pow hm hd a₀)
      -- For every `k ≥ 1`, prove `‖α j‖ ^ (2 * k) ≤ q ^ (k * m + 1)`
      have hpow_bound : ∀ (k : ℕ), 1 ≤ k → ∀ j : Fin (m + 1),
          ‖α j‖ ^ (2 * k) ≤ (q : ℝ) ^ (k * m + 1) := by
        intro k hk j
        obtain ⟨C, hC, e, hM_bound⟩ := momentZeta_poly_bound (p := p) (d := d) hm hd hk
        let β : (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)) → ℂ := fun fg =>
          (∏ i : Fin k, α (fg.1 i)) * (∏ i : Fin k, starRingEnd ℂ (α (fg.2 i)))
        have hβ_sum : ∀ r : ℕ, 1 ≤ r →
            ‖∑ fg : (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)), β fg ^ r‖ =
              ‖AddChar.hyperKloostermanSum
                (canonicalAddChar p d r (expTwoPiI p) (expTwoPiI_pow hp_prime.ne_zero))
                (m + 1) (Units.map (fqSubfieldIncl p d r).toMonoidHom a₀)‖ ^ (2 * k) := by
          intro r hr
          let S : ℂ := ∑ l : Fin (m + 1), α l ^ r
          have hS_norm : ‖S‖ = ‖AddChar.hyperKloostermanSum
              (canonicalAddChar p d r (expTwoPiI p) (expTwoPiI_pow hp_prime.ne_zero))
              (m + 1) (Units.map (fqSubfieldIncl p d r).toMonoidHom a₀)‖ := by
            dsimp only [S]
            rw [hα r hr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hsum_eq :
              (∑ fg : (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)), β fg ^ r) =
                S ^ k * (starRingEnd ℂ S) ^ k := by
            have h1 : ∀ fg : (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)),
                β fg ^ r = (∏ i : Fin k, α (fg.1 i) ^ r) *
                  (∏ i : Fin k, (starRingEnd ℂ (α (fg.2 i))) ^ r) := fun fg => by
              simp only [β, mul_pow, Finset.prod_pow]
            simp_rw [h1]
            rw [Fintype.sum_prod_type]
            dsimp only
            rw [← Finset.sum_mul_sum]
            congr 1
            · simpa [S, Finset.prod_const] using
                (Fintype.prod_sum (fun (_ : Fin k) (l : Fin (m + 1)) => α l ^ r)).symm
            · have h2 := (Fintype.prod_sum
                (fun (_ : Fin k) (l : Fin (m + 1)) => (starRingEnd ℂ (α l)) ^ r)).symm
              simpa only [S, map_sum, map_pow, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin] using h2
          rw [hsum_eq, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add,
            show k + k = 2 * k by omega, hS_norm]
        have hβ_le := norm_le_of_sum_pow_le β (pow_pos hq_pos (k * m + 1)) hC (e + 1)
          (fun r hr => by
            rw [hβ_sum r hr]
            exact (norm_hyperKloostermanSum_pow_le_moment hr a₀).trans (hM_bound r hr))
          (fun _ => j, fun _ => j)
        simpa only [β, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_mul,
          norm_pow, Complex.norm_conj, ← pow_add, show k + k = 2 * k by omega] using hβ_le
      -- Deduce `‖α j‖ ≤ q^(m/2)` for every `j` by letting `k → ∞`
      have hα_le : ∀ j : Fin (m + 1), ‖α j‖ ≤ (q : ℝ) ^ ((m : ℝ) / 2) := by
        intro j
        by_contra hgt
        push Not at hgt
        set B : ℝ := (q : ℝ) ^ ((m : ℝ) / 2)
        have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos _
        set u : ℝ := ‖α j‖ / B
        have hu : 1 < u := (one_lt_div hB_pos).mpr hgt
        have hδ : 0 < u - 1 := sub_pos.mpr hu
        obtain ⟨k, hk⟩ := exists_nat_gt ((q : ℝ) / (u - 1))
        have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        have hBk : B ^ (2 * (k + 1)) = (q : ℝ) ^ ((k + 1) * m) := by
          rw [← Real.rpow_natCast B, ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (q : ℝ)]
          congr 1
          push_cast; ring
        have huk : u ^ (2 * (k + 1)) ≤ (q : ℝ) := by
          rw [div_pow, hBk, div_le_iff₀ (pow_pos hq_pos _)]
          calc ‖α j‖ ^ (2 * (k + 1))
              ≤ (q : ℝ) ^ ((k + 1) * m + 1) := hpow_bound (k + 1) hk1 j
            _ = (q : ℝ) * (q : ℝ) ^ ((k + 1) * m) := by rw [pow_succ']
        have hbern : 1 + ((2 * (k + 1) : ℕ) : ℝ) * (u - 1) ≤ u ^ (2 * (k + 1)) := by
          have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u - 1) (2 * (k + 1))
          simpa only [add_sub_cancel] using this
        have hgt_q : (q : ℝ) < 1 + ((2 * (k + 1) : ℕ) : ℝ) * (u - 1) := by
          have hkq : (q : ℝ) < (k : ℝ) * (u - 1) := (div_lt_iff₀ hδ).mp hk
          have hk2 : (k : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
            push_cast; linarith
          nlinarith
        linarith
      -- Conclude at `r = 1`
      have hincl1 : Units.map (fqSubfieldIncl p d 1).toMonoidHom a₀ = a₀ :=
        Units.ext (Subtype.ext (fqSubfieldIncl_coe p d 1 (a₀ : FqSubfield p d 1)))
      have h1 := hα 1 le_rfl
      simp only [pow_one, hincl1] at h1
      rw [hKl_eq, hcard]
      have hnorm_eq : ‖AddChar.hyperKloostermanSum
            (canonicalAddChar p d 1 (expTwoPiI p) (expTwoPiI_pow hp_prime.ne_zero)) (m + 1) a₀‖ =
          ‖∑ j : Fin (m + 1), α j‖ := by
        rw [h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [hnorm_eq]
      have hexp : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) / 2 := by
        push_cast; ring
      rw [hexp]
      calc ‖∑ j : Fin (m + 1), α j‖
          ≤ ∑ j : Fin (m + 1), ‖α j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (m + 1), (q : ℝ) ^ ((m : ℝ) / 2) :=
            Finset.sum_le_sum fun j _ => hα_le j
        _ = ((m + 1 : ℕ) : ℝ) * ((p ^ d : ℕ) : ℝ) ^ ((m : ℝ) / 2) := by
            simp [q]

end MainProof

end Dwork

end
