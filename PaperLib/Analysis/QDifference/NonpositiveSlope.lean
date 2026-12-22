module

public import PaperLib.Analysis.QDifference.Summability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slope-Shift Automorphism and Nonpositive-Slope Convergence for $q$-Difference Operators

Slope-shift ring automorphism and Bézivin / Marotte–Zhang nonpositive-slope convergence theory
for linear $q$-difference operators with convergent Laurent-series coefficients
($q \in \mathbb{R}$, $q > 1$), proved under standard Lean axioms:

* `QDifference.slopeShiftOp`: the $R$-algebra automorphism of `LaurentOp R q` fixing scalars and
  sending $\sigma_q \mapsto x^s \sigma_q$, with `coeff_slopeShiftOp`, `newtonSlopes_slopeShiftOp`,
  and `isConvergent_coeff_slopeShiftOp`.
* `QDifference.isConvergent_of_nonpos_newtonSlopes`: Bézivin / Marotte–Zhang nonpositive-slope
  convergence theorem.
-/

public section

open HahnSeries LaurentSeries PowerSeries TauCeti
open scoped LaurentSeries PowerSeries

namespace QDifference

/-! ### Section 1: Slope-shift ring automorphism -/

section SlopeShiftHom

variable (R : Type*) [CommRing R] (q : Rˣ)

private noncomputable def slopeShiftHom (s : ℤ) : LaurentOp R q →ₐ[R] LaurentOp R q :=
  OreExtension.liftAlgHom
    (OreExtension.CAlgHom (σ := laurentRescaleAlgHom q)
      (δ := 0))
    (OreExtension.C (HahnSeries.single s (1 : R)) * OreExtension.X)
    (fun a ↦ by
      simp only [OreExtension.CAlgHom_eq_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
        add_zero]
      rw [mul_assoc, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
        add_zero, ← mul_assoc, ← mul_assoc, ← OreExtension.C_mul, ← OreExtension.C_mul,
        mul_comm (HahnSeries.single s (1 : R))])

private lemma slopeShiftHom_C (s : ℤ) (a : R⸨X⸩) :
    slopeShiftHom R q s (OreExtension.C a) = OreExtension.C a := by
  rw [slopeShiftHom, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

private lemma slopeShiftHom_X (s : ℤ) :
    slopeShiftHom R q s OreExtension.X =
      OreExtension.C (HahnSeries.single s (1 : R)) * OreExtension.X := by
  rw [slopeShiftHom, OreExtension.liftAlgHom_X]

private lemma slopeShiftHom_comp (s t : ℤ) :
    (slopeShiftHom R q s).comp (slopeShiftHom R q t) = slopeShiftHom R q (s + t) := by
  refine OreExtension.algHom_ext (fun a ↦ ?_) ?_
  · simp only [AlgHom.comp_apply, slopeShiftHom_C]
  · simp only [AlgHom.comp_apply, slopeShiftHom_X, map_mul, slopeShiftHom_C]
    rw [← mul_assoc, ← OreExtension.C_mul, HahnSeries.single_mul_single, one_mul, add_comm]

private lemma slopeShiftHom_zero : slopeShiftHom R q 0 = AlgHom.id R (LaurentOp R q) := by
  refine OreExtension.algHom_ext (fun a ↦ ?_) ?_
  · simp [slopeShiftHom_C]
  · simp [slopeShiftHom_X, HahnSeries.single_zero_one]

end SlopeShiftHom

/-- The $R$-algebra automorphism of `LaurentOp R q` fixing scalars `OreExtension.C a` and sending
$\sigma_q \mapsto x^s \sigma_q$, shifting all Newton slopes by $+s$. -/
noncomputable def slopeShiftOp (R : Type*) [CommRing R] (q : Rˣ) (s : ℤ) :
    LaurentOp R q ≃ₐ[R] LaurentOp R q :=
  AlgEquiv.ofAlgHom (slopeShiftHom R q s) (slopeShiftHom R q (-s))
    (by rw [slopeShiftHom_comp, add_neg_cancel, slopeShiftHom_zero])
    (by rw [slopeShiftHom_comp, neg_add_cancel, slopeShiftHom_zero])

section SlopeShift

variable (R : Type*) [CommRing R] (q : Rˣ)

@[simp]
theorem slopeShiftOp_C (s : ℤ) (a : R⸨X⸩) :
    slopeShiftOp R q s (OreExtension.C a) = OreExtension.C a :=
  slopeShiftHom_C R q s a

@[simp]
theorem slopeShiftOp_X (s : ℤ) :
    slopeShiftOp R q s OreExtension.X =
      OreExtension.C (HahnSeries.single s (1 : R)) * OreExtension.X :=
  slopeShiftHom_X R q s

@[simp]
theorem slopeShiftOp_symm (s : ℤ) :
    (slopeShiftOp R q s).symm = slopeShiftOp R q (-s) := by
  ext L; rfl

theorem slopeShiftOp_slopeShiftOp (s t : ℤ) (L : LaurentOp R q) :
    slopeShiftOp R q s (slopeShiftOp R q t L) = slopeShiftOp R q (s + t) L :=
  DFunLike.congr_fun (slopeShiftHom_comp R q s t) L

@[simp]
theorem slopeShiftOp_zero (L : LaurentOp R q) :
    slopeShiftOp R q 0 L = L :=
  DFunLike.congr_fun (slopeShiftHom_zero R q) L

private lemma triangular_succ (j : ℕ) : (j + 1) * j / 2 = j + j * (j - 1) / 2 := by
  rcases j with _ | k
  · rfl
  · simp only [Nat.add_sub_cancel]
    rw [show (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    omega

private lemma slopeShiftOp_X_pow (s : ℤ) (j : ℕ) :
    slopeShiftOp R q s (OreExtension.X ^ j) =
      OreExtension.C (HahnSeries.single (s * (j : ℤ))
        (((q ^ (s * ((j * (j - 1) / 2 : ℕ) : ℤ)) : Rˣ) : R))) * OreExtension.X ^ j := by
  induction j with
  | zero => simp [HahnSeries.single_zero_one]
  | succ j ih =>
    rw [pow_succ', map_mul, slopeShiftOp_X, ih, mul_assoc, ← mul_assoc OreExtension.X,
      OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    change OreExtension.C (HahnSeries.single s 1) *
        (OreExtension.C ((TauCeti.LaurentSeries.rescale q)
          (HahnSeries.single (s * (j : ℤ))
            (((q ^ (s * ((j * (j - 1) / 2 : ℕ) : ℤ)) : Rˣ) : R)))) *
          OreExtension.X * OreExtension.X ^ j) = _
    rw [TauCeti.LaurentSeries.rescale_single, mul_assoc, ← pow_succ', ← mul_assoc,
      ← OreExtension.C_mul, HahnSeries.single_mul_single, one_mul, ← Units.val_mul, ← zpow_add]
    have htri : (((j + 1) * j / 2 : ℕ) : ℤ) = (j : ℤ) + ((j * (j - 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast triangular_succ j
    rw [show s + s * (j : ℤ) = s * ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show s * (j : ℤ) + s * ((j * (j - 1) / 2 : ℕ) : ℤ) =
        s * (((j + 1) * ((j + 1) - 1) / 2 : ℕ) : ℤ) by rw [Nat.add_sub_cancel, htri]; ring]

/-- Exact coefficient formula for the slope-shift automorphism:
`(slopeShiftOp R q s L).coeff j = q^{s j(j-1)/2} x^{s j} L_j`. -/
theorem coeff_slopeShiftOp (s : ℤ) (L : LaurentOp R q) (j : ℕ) :
    (slopeShiftOp R q s L).coeff j =
      HahnSeries.single (s * (j : ℤ)) (((q ^ (s * ((j * (j - 1) / 2 : ℕ) : ℤ)) : Rˣ) : R)) *
        L.coeff j := by
  induction L using OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, OreExtension.coeff_add, OreExtension.coeff_add, ih,
      ← OreExtension.C_mul_X_pow_eq_monomial, map_mul, slopeShiftOp_C, slopeShiftOp_X_pow,
      ← mul_assoc, ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial,
      OreExtension.coeff_monomial, OreExtension.C_mul_X_pow_eq_monomial,
      OreExtension.coeff_monomial, mul_add]
    congr 1; split_ifs with h
    · subst h; rw [mul_comm]
    · simp

/-- `slopeShiftOp` preserves `natDegree`. -/
@[simp]
theorem natDegree_slopeShiftOp [IsDomain R] (s : ℤ) (L : LaurentOp R q) :
    (slopeShiftOp R q s L).natDegree = L.natDegree := by
  have hzero (j : ℕ) : (slopeShiftOp R q s L).coeff j = 0 ↔ L.coeff j = 0 := by
    rw [coeff_slopeShiftOp, mul_eq_zero]; simp [Units.ne_zero]
  exact le_antisymm
    (OreExtension.natDegree_le_iff.mpr fun j hj ↦
      (hzero j).mpr (OreExtension.coeff_eq_zero_of_natDegree_lt hj))
    (OreExtension.natDegree_le_iff.mpr fun j hj ↦
      (hzero j).mp (OreExtension.coeff_eq_zero_of_natDegree_lt hj))

/-- Shifting $\sigma_q \mapsto x^s \sigma_q$ translates every Newton slope by $+s$. -/
theorem newtonSlopes_slopeShiftOp [IsDomain R] (s : ℤ) (L : LaurentOp R q) :
    newtonSlopes (slopeShiftOp R q s L) = (newtonSlopes L).map (· + (s : ℝ)) := by
  set v := LaurentSeries.realAddVal R; set c : R⸨X⸩ := HahnSeries.single s (1 : R)
  have hc : v c = ((s : ℝ) : WithTop ℝ) := LaurentSeries.realAddVal_single s one_ne_zero
  have hvc : v c ≠ ⊤ := by rw [hc]; exact WithTop.coe_ne_top
  have hpoly : (slopeShiftOp R q s L).toPolynomial.newtonPolygon v =
      (L.toPolynomial.comp (Polynomial.C c * Polynomial.X)).newtonPolygon v := by
    rw [Polynomial.newtonPolygon_comp_C_mul_X, Polynomial.newtonPolygon_def,
      Polynomial.newtonPolygon_def, ← lowerConvexEnvelope_add_nsmul _ hvc]
    congr 1; funext j
    rw [OreExtension.coeff_toPolynomial, OreExtension.coeff_toPolynomial, coeff_slopeShiftOp,
      AddValuation.map_mul, LaurentSeries.realAddVal_single _ (Units.ne_zero _), hc, add_comm]
    congr 1
    have hns : j • ((s : ℝ) : WithTop ℝ) = (((j : ℝ) * (s : ℝ) : ℝ) : WithTop ℝ) := by
      induction j with
      | zero => simp
      | succ k ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring
    rw [hns]; congr 1; push_cast; ring
  rw [newtonSlopes_def, oreNewtonSlopes_def, newtonSlopes_def, oreNewtonSlopes_def]
  change (slopeShiftOp R q s L).toPolynomial.newtonSlopes v =
    (L.toPolynomial.newtonSlopes v).map (· + (s : ℝ))
  rw [Polynomial.newtonSlopes_congr hpoly,
    Polynomial.newtonSlopes_comp_C_mul_X L.toPolynomial v hvc, hc, WithTop.untop₀_coe]

end SlopeShift

/-- `slopeShiftOp` preserves coefficientwise convergence over `ℂ`. -/
theorem isConvergent_coeff_slopeShiftOp (q : ℂˣ) (s : ℤ) (L : LaurentOp ℂ q)
    (hconv : ∀ j : ℕ, (L.coeff j).IsConvergent) :
    ∀ j : ℕ, ((slopeShiftOp ℂ q s L).coeff j).IsConvergent := fun j ↦ by
  rw [coeff_slopeShiftOp]; exact (LaurentSeries.isConvergent_single _ _).mul (hconv j)

/-! ### Section 2: Nonpositive-slope convergence theorem -/

section NonposConvergence

private lemma isConvergent_of_norm_coeff_le {f : ℂ⟦X⟧} {B R : ℝ} (hR : 0 < R)
    (hbound : ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ B * R ^ n) : f.IsConvergent := by
  rw [PowerSeries.isConvergent_iff]
  let r : NNReal := ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
  refine lt_of_lt_of_le (show (0 : ENNReal) < (r : ENNReal) by exact_mod_cast inv_pos.mpr hR)
    (PowerSeries.le_radius_of_bound B (r := r) fun n ↦ ?_)
  change ‖PowerSeries.coeff n f‖ * (R⁻¹) ^ n ≤ B
  calc ‖PowerSeries.coeff n f‖ * (R⁻¹) ^ n ≤ (B * R ^ n) * (R⁻¹) ^ n := by gcongr; exact hbound n
    _ = B * (R * R⁻¹) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = B := by rw [mul_inv_cancel₀ hR.ne', one_pow, mul_one]

private lemma exists_common_coeff_bound {d : ℕ} {b : ℕ → ℂ⟦X⟧} {g : ℂ⟦X⟧}
    (hb : ∀ j ≤ d, (b j).IsConvergent) (hg : g.IsConvergent) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ (∀ n : ℕ, ‖PowerSeries.coeff n g‖ ≤ C * A ^ n) ∧
      (∀ j ≤ d, ∀ m : ℕ, ‖PowerSeries.coeff m (b j)‖ ≤ C * A ^ m) := by
  obtain ⟨Cg, Ag, hCg0, hAg0, hgb⟩ := hg.exists_bound
  have hball : ∀ j ∈ Finset.range (d + 1),
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ m, ‖PowerSeries.coeff m (b j)‖ ≤ p.1 * p.2 ^ m :=
    fun j hj ↦ let ⟨Cj, Aj, h1, h2, h3⟩ :=
      (hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).exists_bound
      ⟨(Cj, Aj), h1, h2, h3⟩
  choose f hf using hball
  have hne : (Finset.range (d + 1)).attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
  let C : ℝ := max 1 (max Cg
    ((Finset.range (d + 1)).attach.sup' hne fun j ↦ (f j.val j.property).1))
  let A : ℝ := max 1 (max Ag
    ((Finset.range (d + 1)).attach.sup' hne fun j ↦ (f j.val j.property).2))
  refine ⟨C, A, le_max_left _ _, le_max_left _ _, fun n ↦ (hgb n).trans (by
      have hC : Cg ≤ C := (le_max_left Cg _).trans (le_max_right 1 _)
      have hA : Ag ≤ A := (le_max_left Ag _).trans (le_max_right 1 _); gcongr), fun j hjd m ↦ ?_⟩
  have hjmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)
  have h1 := (hf j hjmem).1; have h2 := (hf j hjmem).2.1
  have hCjf : (f j hjmem).1 ≤ C :=
    (Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (d + 1)} ↦ (f x.val x.property).1)
      (Finset.mem_attach _ ⟨j, hjmem⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAjf : (f j hjmem).2 ≤ A :=
    (Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (d + 1)} ↦ (f x.val x.property).2)
      (Finset.mem_attach _ ⟨j, hjmem⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ((hf j hjmem).2.2 m).trans (by gcongr)

private lemma exists_pow_inv_le {q K ε : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, K * (q⁻¹) ^ n ≤ ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have htend : Filter.Tendsto (fun n : ℕ ↦ K * (q⁻¹) ^ n) Filter.atTop (nhds (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).const_mul K
  rw [mul_zero] at htend; obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact ⟨N₀, fun n hn ↦ by
    have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le⟩

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ k ∈ Finset.range n, f (k + 1) :=
  (Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm
                   exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_half_pow_le_two (n : ℕ) : ∑ k ∈ Finset.range n, ((1 / 2 : ℝ)) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
    show ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n by ring]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

private lemma isConvergent_powerSeries_of_sum_rescale
    {q : ℝ} (hq : 1 < q) (d : ℕ) (b : ℕ → ℂ⟦X⟧)
    (hb : ∀ j ≤ d, (b j).IsConvergent) (hbd : PowerSeries.coeff 0 (b d) ≠ 0) (f : ℂ⟦X⟧)
    (hg : (∑ j ∈ Finset.range (d + 1),
      b j * PowerSeries.rescale ((q : ℂ) ^ j) f).IsConvergent) : f.IsConvergent := by
  set g : ℂ⟦X⟧ := ∑ j ∈ Finset.range (d + 1), b j * PowerSeries.rescale ((q : ℂ) ^ j) f
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C, A, hC1, hA1, hgb, hbb⟩ := exists_common_coeff_bound hb hg
  set c₀ : ℝ := ‖PowerSeries.coeff 0 (b d)‖ / 2
  have hc0_pos : 0 < c₀ := half_pos (norm_pos_iff.mpr hbd)
  set S₀ : ℝ := ∑ j ∈ Finset.range d, ‖PowerSeries.coeff 0 (b j)‖
  obtain ⟨N₀, hN₀⟩ := exists_pow_inv_le hq (K := S₀)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hc0_pos
  set D : ℕ → ℂ := fun n ↦
    ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff 0 (b j) * (q : ℂ) ^ (j * n)
  have hD_lower : ∀ n ≥ N₀, c₀ * q ^ (d * n) ≤ ‖D n‖ := fun n hn ↦ by
    have hDsplit : D n = PowerSeries.coeff 0 (b d) * (q : ℂ) ^ (d * n) +
        ∑ j ∈ Finset.range d, PowerSeries.coeff 0 (b j) * (q : ℂ) ^ (j * n) := by
      simp only [D, Finset.sum_range_succ, add_comm]
    have htail : ‖∑ j ∈ Finset.range d, PowerSeries.coeff 0 (b j) * (q : ℂ) ^ (j * n)‖ ≤
        c₀ * q ^ (d * n) := by
      calc _ ≤ ∑ j ∈ Finset.range d, ‖PowerSeries.coeff 0 (b j)‖ * (q ^ (d * n) * (q⁻¹) ^ n) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]; gcongr
              have hjd : j + 1 ≤ d := Finset.mem_range.mp hj
              have hdn : d * n = (d - 1) * n + n := by
                conv_lhs => rw [show d = (d - 1) + 1 by omega]
                ring
              calc q ^ (j * n) ≤ q ^ ((d - 1) * n) :=
                    pow_le_pow_right₀ hq.le (Nat.mul_le_mul_right n (by omega))
                _ = q ^ (d * n) * (q⁻¹) ^ n := by
                    rw [hdn, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0.ne',
                      one_pow, mul_one]
        _ = (S₀ * (q⁻¹) ^ n) * q ^ (d * n) := by rw [← Finset.sum_mul]; ring
        _ ≤ c₀ * q ^ (d * n) := by gcongr; exact hN₀ n hn
    have hmain : ‖PowerSeries.coeff 0 (b d) * (q : ℂ) ^ (d * n)‖ = 2 * c₀ * q ^ (d * n) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]; simp only [c₀]; ring
    have hrev := norm_sub_norm_le (PowerSeries.coeff 0 (b d) * (q : ℂ) ^ (d * n))
      (-(∑ j ∈ Finset.range d, PowerSeries.coeff 0 (b j) * (q : ℂ) ^ (j * n)))
    rw [sub_neg_eq_add, norm_neg, ← hDsplit, hmain] at hrev; linarith
  have hrec (n : ℕ) : D n * PowerSeries.coeff n f = PowerSeries.coeff n g -
      ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.Icc 1 n,
        PowerSeries.coeff m (b j) * (q : ℂ) ^ (j * (n - m)) * PowerSeries.coeff (n - m) f := by
    have hgcoeff : PowerSeries.coeff n g = ∑ j ∈ Finset.range (d + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (b j) * ((q : ℂ) ^ j) ^ p.2 * PowerSeries.coeff p.2 f := by
      simp only [g, map_sum, PowerSeries.coeff_mul, PowerSeries.coeff_rescale]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit (j : ℕ) :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (b j) * ((q : ℂ) ^ j) ^ p.2 * PowerSeries.coeff p.2 f =
        PowerSeries.coeff 0 (b j) * (q : ℂ) ^ (j * n) * PowerSeries.coeff n f +
        ∑ m ∈ Finset.Icc 1 n,
          PowerSeries.coeff m (b j) * (q : ℂ) ^ (j * (n - m)) * PowerSeries.coeff (n - m) f := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v ↦ PowerSeries.coeff u (b j) * ((q : ℂ) ^ j) ^ v * PowerSeries.coeff v f),
        Finset.sum_range_succ', add_comm, sum_Icc_one_eq_sum_range]
      congr 1 <;> simp [pow_mul]
    rw [hgcoeff]; simp_rw [hsplit]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  let R : ℝ := max (2 * A) (4 * ((d : ℝ) + 1) * C * A / c₀)
  let B : ℝ := max (2 * C / c₀) (∑ k ∈ Finset.range N₀, ‖PowerSeries.coeff k f‖)
  have hR_2A : 2 * A ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_ge1 : 1 ≤ R := by linarith
  have hB_pos : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine isConvergent_of_norm_coeff_le (B := B) hR_pos fun n ↦ ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < N₀
    · exact ((Finset.single_le_sum (fun k _ ↦ norm_nonneg (PowerSeries.coeff k f))
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right hB_pos (one_le_pow₀ hR_ge1))
    · push Not at hn
      have hDn := hD_lower n hn; have hqdn_pos : 0 < q ^ (d * n) := by positivity
      have hsum_m : ∀ j ∈ Finset.range (d + 1),
          ∑ m ∈ Finset.Icc 1 n,
            ‖PowerSeries.coeff m (b j)‖ * q ^ (j * (n - m)) * ‖PowerSeries.coeff (n - m) f‖ ≤
          q ^ (d * n) * (C * B * R ^ n * (2 * A / R)) := fun j hj ↦ by
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hAR : A / R ≤ 1 / 2 := (div_le_div_iff₀ hR_pos (by norm_num)).mpr (by linarith)
        calc _ ≤ ∑ m ∈ Finset.Icc 1 n, (C * A ^ m) * q ^ (d * n) * (B * R ^ (n - m)) :=
              Finset.sum_le_sum fun m hm ↦ by
                have hm1 := (Finset.mem_Icc.mp hm).1; have hmn := (Finset.mem_Icc.mp hm).2
                have := pow_le_pow_right₀ hq.le (Nat.mul_le_mul hjd (Nat.sub_le n m))
                have := ih (n - m) (by omega); have := hbb j hjd m; gcongr
          _ = q ^ (d * n) * (C * B * R ^ n) * ∑ m ∈ Finset.Icc 1 n, (A / R) ^ m := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hRn : R ^ n = R ^ m * R ^ (n - m) := by
                rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).2]
              rw [div_pow, hRn]; field_simp [hR_pos.ne']
          _ ≤ q ^ (d * n) * (C * B * R ^ n) * (2 * A / R) := by
              gcongr
              calc ∑ m ∈ Finset.Icc 1 n, (A / R) ^ m
                  = (A / R) * ∑ k ∈ Finset.range n, (A / R) ^ k := by
                      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun k _ ↦ pow_succ' _ _
                _ ≤ (A / R) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by gcongr
                _ ≤ (A / R) * 2 := by gcongr; exact sum_half_pow_le_two n
                _ = 2 * A / R := by ring
          _ = q ^ (d * n) * (C * B * R ^ n * (2 * A / R)) := by ring
      have htotal : c₀ * q ^ (d * n) * ‖PowerSeries.coeff n f‖ ≤
          q ^ (d * n) * (C * R ^ n + ((d : ℝ) + 1) * (C * B * R ^ n * (2 * A / R))) := by
        have hg1 : ‖PowerSeries.coeff n g‖ ≤ q ^ (d * n) * (C * R ^ n) := by
          have hA_R : A ≤ R := by linarith
          exact (hgb n).trans ((by gcongr : C * A ^ n ≤ C * R ^ n).trans
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq.le)))
        calc c₀ * q ^ (d * n) * ‖PowerSeries.coeff n f‖
            ≤ ‖D n * PowerSeries.coeff n f‖ := by rw [norm_mul]; gcongr
          _ ≤ ‖PowerSeries.coeff n g‖ + ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.Icc 1 n,
                ‖PowerSeries.coeff m (b j)‖ * q ^ (j * (n - m)) *
                  ‖PowerSeries.coeff (n - m) f‖ := by
              rw [hrec n]; refine (norm_sub_le _ _).trans ?_; gcongr
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          _ ≤ q ^ (d * n) * (C * R ^ n) +
                ((d : ℝ) + 1) * (q ^ (d * n) * (C * B * R ^ n * (2 * A / R))) := by
              refine add_le_add hg1 ((Finset.sum_le_sum hsum_m).trans ?_); simp
          _ = q ^ (d * n) * (C * R ^ n + ((d : ℝ) + 1) * (C * B * R ^ n * (2 * A / R))) := by ring
      have hdiv : c₀ * ‖PowerSeries.coeff n f‖ ≤
          C * R ^ n + ((d : ℝ) + 1) * (C * B * R ^ n * (2 * A / R)) :=
        le_of_mul_le_mul_left (by linarith) hqdn_pos
      have hC_term : C ≤ c₀ * B / 2 := by
        have := (div_le_iff₀ hc0_pos).mp (le_max_left (2 * C / c₀) _ : 2 * C / c₀ ≤ B); linarith
      have hR_term : ((d : ℝ) + 1) * C * (2 * A / R) ≤ c₀ / 2 := by
        have := (div_le_iff₀ hc0_pos).mp (le_max_right (2 * A) _ : _ ≤ R)
        rw [mul_div_assoc', div_le_iff₀ hR_pos]; linarith
      exact le_of_mul_le_mul_left (calc c₀ * ‖PowerSeries.coeff n f‖
          ≤ C * R ^ n + (((d : ℝ) + 1) * C * (2 * A / R)) * (B * R ^ n) := by linarith
        _ ≤ (c₀ * B / 2) * R ^ n + (c₀ / 2) * (B * R ^ n) := by gcongr
        _ = c₀ * (B * R ^ n) := by ring) hc0_pos

private lemma realAddVal_leading_le_of_nonpos_newtonSlopes
    {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {L : LaurentOp R q}
    (htop : L.coeff L.natDegree ≠ 0) (hnonpos : ∀ s ∈ newtonSlopes L, s ≤ 0) (j : ℕ) :
    LaurentSeries.realAddVal R (L.coeff L.natDegree) ≤ LaurentSeries.realAddVal R (L.coeff j) := by
  set v := LaurentSeries.realAddVal R; set P := L.toPolynomial; set h := P.newtonPolygon v
  have hd_eq : P.natDegree = L.natDegree := OreExtension.natDegree_toPolynomial L
  have hhd : h L.natDegree = v (L.coeff L.natDegree) := by
    rw [← hd_eq]; simpa [h, P, Polynomial.leadingCoeff] using Polynomial.newtonPolygon_natDegree P v
  have hhd_ne : h L.natDegree ≠ ⊤ := by
    rw [hhd]; exact fun hc ↦ htop (LaurentSeries.realAddVal_eq_top_iff.mp hc)
  have hsupp : IsSupportingLine h 0 ((h L.natDegree).untop₀ - 0 * L.natDegree) := by
    rw [(Polynomial.isConvexSeq_newtonPolygon P v).isSupportingLine_iff_unitSlope hhd_ne 0]
    exact ⟨fun i hi hhi ↦ hnonpos _ (by
        rw [newtonSlopes_def, oreNewtonSlopes_def, Polynomial.mem_newtonSlopes]
        exact ⟨i, mem_finiteEdges.mpr ⟨hhi, hi.symm ▸ hhd_ne⟩, rfl⟩),
      fun hnext ↦ absurd (Polynomial.newtonPolygon_eq_top_of_natDegree_lt P v (by omega)) hnext⟩
  have hle := isSupportingLine_iff_forall.mp hsupp j
  simp only [zero_mul, sub_zero, add_zero] at hle
  rw [WithTop.coe_untop₀_of_ne_top hhd_ne, hhd] at hle
  exact hle.trans (by simpa [h, P] using Polynomial.newtonPolygon_le P v j)

private lemma exists_powerSeries_of_nonneg_realAddVal {a : ℂ⸨X⸩}
    (ha : (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ a) : ∃ f : ℂ⟦X⟧, (f : ℂ⸨X⸩) = a :=
  TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr fun n hn ↦ by
    by_contra hne
    have h0n : (0 : ℝ) ≤ (n : ℝ) := WithTop.coe_le_coe.mp
      (ha.trans (LaurentSeries.realAddVal_le_of_coeff_ne_zero hne))
    linarith [show (n : ℝ) < 0 by exact_mod_cast hn]

/-- **Bézivin / Marotte–Zhang nonpositive-slope convergence theorem**:
if $L \in (\mathbb{C}[x^{-1}]\{x\})[\sigma_q]$ ($q > 1$) has nonzero leading coefficient and all
Newton slopes $\le 0$, then every formal Laurent series $f \in \mathbb{C}\llparenthesis X
\rrparenthesis$ with $L(f)$ convergent is itself convergent. -/
theorem isConvergent_of_nonpos_newtonSlopes
    {q : ℝ} (hq : 1 < q) (L : LaurentOp ℂ (realUnit hq))
    (hconv : ∀ j : ℕ, (L.coeff j).IsConvergent) (htop : L.coeff L.natDegree ≠ 0)
    (hnonpos : ∀ s ∈ newtonSlopes L, s ≤ 0) (f : ℂ⸨X⸩)
    (hLf : (apply (realUnit hq) L f).IsConvergent) : f.IsConvergent := by
  by_cases hf0 : f = 0
  · subst hf0; exact LaurentSeries.isConvergent_zero
  let qU := realUnit hq; let d := L.natDegree; let m₀ : ℤ := (L.coeff d).order
  let L₁ : LaurentOp ℂ qU := OreExtension.C (HahnSeries.single (-m₀) (1 : ℂ)) * L
  have hL₁_nonneg (j : ℕ) : (0 : WithTop ℝ) ≤ LaurentSeries.realAddVal ℂ (L₁.coeff j) := by
    rw [OreExtension.coeff_C_mul, AddValuation.map_mul,
      LaurentSeries.realAddVal_single (-m₀) one_ne_zero]
    have hle := realAddVal_leading_le_of_nonpos_newtonSlopes htop hnonpos j
    rw [LaurentSeries.realAddVal_of_ne_zero htop] at hle
    have hsum : (((-m₀ : ℤ) : ℝ) : WithTop ℝ) + ((m₀ : ℝ) : WithTop ℝ) = 0 := by
      rw [← WithTop.coe_add]; congr 1; push_cast; ring
    rw [← hsum]; gcongr
  choose a ha using fun j ↦ exists_powerSeries_of_nonneg_realAddVal (hL₁_nonneg j)
  have had0 : PowerSeries.coeff 0 (a d) ≠ 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries (a d) 0, Int.natCast_zero, ha d,
      OreExtension.coeff_C_mul, HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg]
    exact HahnSeries.coeff_order_eq_zero.not.mpr htop
  let M : ℤ := f.order; let f₀ : ℂ⟦X⟧ := LaurentSeries.powerSeriesPart f
  let b : ℕ → ℂ⟦X⟧ := fun j ↦ (((qU ^ ((j : ℤ) * M) : ℂˣ) : ℂ)) • a j
  have happly : apply qU L₁ f = HahnSeries.single M (1 : ℂ) *
      ((∑ j ∈ Finset.range (d + 1),
        b j * PowerSeries.rescale ((q : ℂ) ^ j) f₀ : ℂ⟦X⟧) : ℂ⸨X⸩) := by
    rw [apply_eq_sum_support, (LaurentSeries.single_order_mul_powerSeriesPart f).symm]
    have hsub : L₁.toFinsupp.support ⊆ Finset.range (d + 1) := fun j hj ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]; by_contra hgt; push Not at hgt
      exact (Finsupp.mem_support_iff.mp hj) (by
        simpa [OreExtension.coeff_def] using show L₁.coeff j = 0 by
          rw [OreExtension.coeff_C_mul, OreExtension.coeff_eq_zero_of_natDegree_lt hgt, mul_zero])
    rw [Finset.sum_subset hsub (fun j _ hj ↦ by
      rw [show L₁.coeff j = 0 by simpa [OreExtension.coeff_def] using
        Finsupp.notMem_support_iff.mp hj, zero_mul]), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ha j, map_mul, TauCeti.LaurentSeries.rescale_single, mul_one,
      TauCeti.LaurentSeries.rescale_coe,
      show ((qU ^ j : ℂˣ) : ℂ) = (q : ℂ) ^ j by simp [qU, realUnit_def],
      show (((qU ^ j) ^ M : ℂˣ) : ℂ) = ((qU ^ ((j : ℤ) * M) : ℂˣ) : ℂ) by
        congr 1; rw [← zpow_natCast, ← zpow_mul]]
    have hsingle : HahnSeries.single M (((qU ^ ((j : ℤ) * M) : ℂˣ) : ℂ)) =
        HahnSeries.single M (1 : ℂ) * algebraMap ℂ ℂ⸨X⸩ (((qU ^ ((j : ℤ) * M) : ℂˣ) : ℂ)) := by
      ext n; rw [mul_comm (HahnSeries.single M (1 : ℂ)), TauCeti.LaurentSeries.coeff_algebraMap_mul,
        HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
    have hcoe_b : ((b j : ℂ⟦X⟧) : ℂ⸨X⸩) =
        algebraMap ℂ ℂ⸨X⸩ (((qU ^ ((j : ℤ) * M) : ℂˣ) : ℂ)) * (a j : ℂ⸨X⸩) := by
      ext n; rw [TauCeti.LaurentSeries.coeff_algebraMap_mul]
      rcases n with n | n
      · change ((HahnSeries.ofPowerSeries ℤ ℂ) (b j)).coeff (n : ℤ) =
            _ * ((HahnSeries.ofPowerSeries ℤ ℂ) (a j)).coeff (n : ℤ)
        rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]; simp [b]
      · have hneg := Int.negSucc_lt_zero n
        rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨b j, rfl⟩ _ hneg,
          TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨a j, rfl⟩ _ hneg, mul_zero]
    rw [hsingle, PowerSeries.coe_mul, hcoe_b]; ring
  have hg_conv : (∑ j ∈ Finset.range (d + 1),
      b j * PowerSeries.rescale ((q : ℂ) ^ j) f₀).IsConvergent := by
    rw [← LaurentSeries.isConvergent_coe_iff,
      ← show HahnSeries.single (-M) (1 : ℂ) * apply qU L₁ f =
        ((∑ j ∈ Finset.range (d + 1), b j * PowerSeries.rescale ((q : ℂ) ^ j) f₀ : ℂ⟦X⟧) : ℂ⸨X⸩) by
      rw [happly, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one, one_mul]]
    exact (LaurentSeries.isConvergent_single _ _).mul
      (by rw [apply_mul, apply_C]; exact (LaurentSeries.isConvergent_single _ _).mul hLf)
  rw [LaurentSeries.isConvergent_iff]
  exact isConvergent_powerSeries_of_sum_rescale hq d b
    (fun j _ ↦ ((LaurentSeries.isConvergent_coe_iff (a j)).mp (by
      rw [ha j, OreExtension.coeff_C_mul]
      exact (LaurentSeries.isConvergent_single _ _).mul (hconv j))).smul _)
    (by simp only [b, map_smul, smul_eq_mul, mul_ne_zero_iff]; exact ⟨Units.ne_zero _, had0⟩)
    f₀ hg_conv

end NonposConvergence

end QDifference
