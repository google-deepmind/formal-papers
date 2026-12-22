module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongEllipticReg
import PaperLib.Analysis.SemilinearEllipticSplitting.KwongFreqScale
import PaperLib.Analysis.SemilinearEllipticSplitting.KwongMovingPlanes
import PaperLib.Analysis.SemilinearEllipticSplitting.KwongShooting

/-!
# Proof of Kwong's Fixed-Frequency Ground-State Uniqueness Theorem

Assembles the energy-subcritical Nehari minimizer (`PaperLib.Analysis.PDE.NehariMinimization`),
classical $C^2$ regularity,
positivity, and 1D classification (`KwongEllipticReg`), Gidas--Ni--Nirenberg moving-plane radial
symmetry (`KwongMovingPlanes`), Kwong's radial ODE shooting uniqueness (`KwongShooting`), and exact
frequency rescaling (`KwongFreqScale`) to prove `TauCeti.kwong_fixedFreq_uniqueness_proof`.

## Main declarations

* `TauCeti.kwong_fixedFreq_uniqueness_proof`: complete proof under standard Lean axioms of
  existence, $C^2$ strict
  radial monotonicity, positive orbital uniqueness up to translation, and Nehari action minimization
  with classification up to sign and translation for $-\Delta w + \lambda w = |w|^{p-2} w$ on
  $\mathbb{R}^N$.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section KwongUniqueAssembly

private lemma subcritical_radial_coeff {N : ℕ} {p : ℝ}
    (hp : IsEnergySubcritical N p) (hN2 : 2 ≤ N) :
    0 < (((N - 1 : ℕ) : ℝ) + 1) / ((p - 1) + 1) - (((N - 1 : ℕ) : ℝ) - 1) / 2 := by
  obtain ⟨-, hp2, hpstar⟩ := isEnergySubcritical_iff.mp hp
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1, show (N : ℝ) - 1 + 1 = (N : ℝ) by ring, show p - 1 + 1 = p by ring,
    show (N : ℝ) - 1 - 1 = (N : ℝ) - 2 by ring]
  by_cases hN3 : 3 ≤ N
  · have hlt : p < 2 * (N : ℝ) / ((N : ℝ) - 2) := by
      have := hpstar hN3; rwa [sobolevCriticalExp_def] at this
    have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hp0 : 0 < p := by linarith
    rw [sub_pos, div_lt_div_iff₀ zero_lt_two hp0]
    have hmul := (lt_div_iff₀ hN2pos).mp hlt
    linarith
  · have hNeq : N = 2 := by omega
    rw [hNeq]; norm_num; positivity

private lemma ae_comp_smul_pos {N : ℕ} {P : ℝ^[N] → Prop} {t : ℝ} (ht : 0 < t)
    (h : ∀ᵐ x : ℝ^[N], P x) : ∀ᵐ x : ℝ^[N], P (t • x) := by
  rw [ae_iff] at h ⊢
  change (volume : Measure ℝ^[N]) ((fun x : ℝ^[N] ↦ t • x) ⁻¹' {z : ℝ^[N] | ¬ P z}) = 0
  rw [Measure.addHaar_preimage_smul volume ht.ne', h, mul_zero]

private lemma inner_half_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u v φ : E} (h : w = (1 / 2 : ℝ) • (u + v)) :
    ⟪w, φ⟫_ℝ = (1 / 2 : ℝ) * (⟪u, φ⟫_ℝ + ⟪v, φ⟫_ℝ) := by
  rw [h, real_inner_smul_left, inner_add_left]

private lemma neg_eq_of_half_add_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (h : (1 / 2 : ℝ) • (u + v) = 0) : -v = u :=
  (eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm

private lemma eq_of_half_add_neg_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (h : (1 / 2 : ℝ) • (u + (-v)) = 0) : v = u := by
  have h0 : u + (-v) = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact (sub_eq_zero.mp (by rwa [sub_eq_add_neg])).symm

private lemma eq_neg_of_neg_eq' {E : Type*} [AddGroup E] {a b : E} (h : -a = b) : a = -b :=
  neg_eq_iff_eq_neg.mp h

private lemma eq_subst_pred {α : Type*} {P : α → Prop} {a b : α} (h : a = b) (hb : P b) : P a :=
  h ▸ hb

private lemma neg_ne_zero' {E : Type*} [AddGroup E] {x : E} (hx : x ≠ 0) : -x ≠ 0 :=
  neg_ne_zero.mpr hx

private lemma abs_neg_eq_trans {a b c : ℝ} (h1 : a = |b|) (h2 : c = -b) : a = |c| := by
  rw [h1, h2, abs_neg]

private lemma half_sum_pointwise {p a b c d : ℝ} (hb : b = (|a| + a) / 2) (hc : c = |a|) :
    |b| ^ (p - 2) * b * d = (1 / 2 : ℝ) * (|c| ^ (p - 2) * c * d + |a| ^ (p - 2) * a * d) := by
  rw [hb, hc, abs_abs]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, show (a + a) / 2 = a by ring, abs_of_nonneg ha]; ring
  · rw [abs_of_nonpos ha, show (-a + a) / 2 = 0 by ring, mul_zero]; ring

private lemma half_sum_prod_zero_pointwise {a b c d e : ℝ}
    (hb : b = (c + a) / 2) (hd : d = (c + e) / 2) (hc : c = |a|) (he : e = -a) :
    b * d = 0 := by
  rw [hb, hd, hc, he]
  linear_combination (1 / 4 : ℝ) * sq_abs a

private lemma w1p0_value_half_sum_ae {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    (W1p.value (((1 / 2 : ℝ) • (u + v) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x + W1p.value (v : H¹(⊤Ω[N])) x) / 2 := by
  have hval : W1p.value (((1 / 2 : ℝ) • (u + v) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      (1 / 2 : ℝ) • (W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N]))) := by
    change W1p.value ((1 / 2 : ℝ) • ((u : H¹(⊤Ω[N])) + (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add]
  have hcoe : (W1p.value (((1 / 2 : ℝ) • (u + v) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict ⊤Ω[N]]
        fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x + W1p.value (v : H¹(⊤Ω[N])) x) / 2 := by
    rw [hval]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N]))),
      Lp.coeFn_add (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (v : H¹(⊤Ω[N])))] with x hsm hadd
    rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply]; ring
  exact hcoe.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma w1p0_value_neg_ae {N : ℕ} (v : H₀¹(⊤Ω[N])) :
    (W1p.value ((-v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ -W1p.value (v : H¹(⊤Ω[N])) x :=
  (W1p.value_neg_ae (v : H¹(⊤Ω[N]))).filter_mono
    (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma half_sum_isAutonomousLimitSol {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {u v : H₀¹(⊤Ω[N])} (hu_sol : IsAutonomousLimitSol p 1 u) (hv_sol : IsAutonomousLimitSol p 1 v)
    (habs : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x|) :
    (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (((1 / 2 : ℝ) • (u + v) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x) ∧
      IsAutonomousLimitSol p 1 ((1 / 2 : ℝ) • (u + v)) := by
  let w : H₀¹(⊤Ω[N]) := (1 / 2 : ℝ) • (u + v)
  have hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ (|W1p.value (v : H¹(⊤Ω[N])) x| + W1p.value (v : H¹(⊤Ω[N])) x) / 2 := by
    filter_upwards [w1p0_value_half_sum_ae u v, habs] with x h1 h2
    exact h1.trans (congrArg (fun t ↦ (t + W1p.value (v : H¹(⊤Ω[N])) x) / 2) h2)
  refine ⟨hw_ae.mono fun x hx ↦ hx.symm ▸ by linarith [neg_abs_le (W1p.value (v : H¹(⊤Ω[N])) x)],
    ?_⟩
  have hu' := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hu_sol)
  have hv' := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hv_sol)
  have hgrad_eq : W1p.gradient (w : H¹(⊤Ω[N])) =
      (1 / 2 : ℝ) • (W1p.gradient (u : H¹(⊤Ω[N])) + W1p.gradient (v : H¹(⊤Ω[N]))) := by
    change W1p.gradient ((1 / 2 : ℝ) • ((u : H¹(⊤Ω[N])) + (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add]
  have hval_eq : W1p.value (w : H¹(⊤Ω[N])) =
      (1 / 2 : ℝ) • (W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N]))) := by
    change W1p.value ((1 / 2 : ℝ) • ((u : H¹(⊤Ω[N])) + (v : H¹(⊤Ω[N])))) = _
    rw [map_smul, map_add]
  refine isAutonomousLimitSol_iff.mpr (isWeakSchrodingerSol_iff.mpr fun φ ↦ ?_)
  refine ⟨by simp, ?_, ?_⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      (PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow hp w φ).1
  · have hint_u : Integrable (fun x : ℝ^[N] ↦
        |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (φ : H¹(⊤Ω[N])) x) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using (hu' φ).2.1
    have hint_v : Integrable (fun x : ℝ^[N] ↦
        |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
          W1p.value (φ : H¹(⊤Ω[N])) x) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using (hv' φ).2.1
    have hu_eq := (hu' φ).2.2
    have hv_eq := (hv' φ).2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul, Opens.coe_top,
      setIntegral_univ] at hu_eq hv_eq ⊢
    have hae : (fun x : ℝ^[N] ↦ |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) =ᵐ[volume]
        fun x : ℝ^[N] ↦ (1 / 2 : ℝ) *
          (|W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
            W1p.value (φ : H¹(⊤Ω[N])) x +
          |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (v : H¹(⊤Ω[N])) x *
            W1p.value (φ : H¹(⊤Ω[N])) x) :=
      hw_ae.mp (habs.mono fun _ hux hwx ↦ half_sum_pointwise hwx hux)
    have hrhs : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) =
        (1 / 2 : ℝ) * ((∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
            W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) +
          (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ (p - 2) *
            W1p.value (v : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x)) :=
      (integral_congr_ae hae).trans <|
        (integral_const_mul (1 / 2 : ℝ) _).trans <|
          congrArg ((1 / 2 : ℝ) * ·) (integral_add hint_u hint_v)
    linarith [inner_half_add_left (φ := W1p.gradient (φ : H¹(⊤Ω[N]))) hgrad_eq,
      inner_half_add_left (φ := W1p.value (φ : H¹(⊤Ω[N]))) hval_eq, hrhs, hu_eq, hv_eq]

private lemma ae_zero_prod_of_half_sums {N : ℕ} (u v : H₀¹(⊤Ω[N]))
    (habs : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x|) :
    ∀ᵐ x : ℝ^[N],
      W1p.value (((1 / 2 : ℝ) • (u + v) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
        W1p.value (((1 / 2 : ℝ) • (u + (-v)) : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x = 0 := by
  let nv : H₀¹(⊤Ω[N]) := -v
  filter_upwards [w1p0_value_half_sum_ae u v, w1p0_value_half_sum_ae u nv, habs,
    w1p0_value_neg_ae v] with _ hsp hsm hu hneg
  exact half_sum_prod_zero_pointwise hsp hsm hu hneg

private lemma not_both_pos_sol_of_ae_prod_zero {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {vp vm : H₀¹(⊤Ω[N])} (hvp : vp ≠ 0) (hvm : vm ≠ 0)
    (hvp_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (vp : H¹(⊤Ω[N])) x)
    (hvm_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (vm : H¹(⊤Ω[N])) x)
    (hvp_sol : IsAutonomousLimitSol p 1 vp) (hvm_sol : IsAutonomousLimitSol p 1 vm)
    (hprod : ∀ᵐ x : ℝ^[N],
      W1p.value (vp : H¹(⊤Ω[N])) x * W1p.value (vm : H¹(⊤Ω[N])) x = 0) : False :=
  (kwong_classical_regularity_one hp hvp hvp_nn hvp_sol).elim fun gp hgp ↦
    (kwong_classical_regularity_one hp hvm hvm_nn hvm_sol).elim fun gm hgm ↦ by
      have hfalse : ∀ᵐ x : ℝ^[N], False := by
        filter_upwards [hgp.2.1, hgm.2.1, hprod] with x hgp_x hgm_x hp0
        have hmul : gp x * gm x = 0 := (congrArg₂ (· * ·) hgp_x.symm hgm_x.symm).trans hp0
        exact (mul_pos (hgp.2.2.1 x) (hgm.2.2.1 x)).ne' hmul
      have huniv : (volume : Measure ℝ^[N]) Set.univ = 0 := by
        simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
      have hpos : 0 < (volume : Measure ℝ^[N]) (ball (0 : ℝ^[N]) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      exact hpos.not_ge (huniv ▸ measure_mono (subset_univ _))

private lemma sign_definite_of_abs_sol_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {v : H₀¹(⊤Ω[N])} (hv_sol : IsAutonomousLimitSol p 1 v)
    (habs_sol : IsAutonomousLimitSol p 1 (PaperLib.Analysis.PDE.w1p0Abs ENNReal.ofNat_ne_top v)) :
    (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) ∨
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value ((-v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x) := by
  let u : H₀¹(⊤Ω[N]) := PaperLib.Analysis.PDE.w1p0Abs ENNReal.ofNat_ne_top v
  let nv : H₀¹(⊤Ω[N]) := -v
  let vp : H₀¹(⊤Ω[N]) := (1 / 2 : ℝ) • (u + v)
  let vm : H₀¹(⊤Ω[N]) := (1 / 2 : ℝ) • (u + nv)
  have habs_pos : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ |W1p.value (v : H¹(⊤Ω[N])) x| := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      PaperLib.Analysis.PDE.value_w1p0Abs_ae ENNReal.ofNat_ne_top v
  have habs_neg : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ |W1p.value (nv : H¹(⊤Ω[N])) x| :=
    habs_pos.mp ((w1p0_value_neg_ae v).mono fun _ h2 h1 ↦ abs_neg_eq_trans h1 h2)
  have hvp_pair := half_sum_isAutonomousLimitSol hp habs_sol hv_sol habs_pos
  have hvm_pair := half_sum_isAutonomousLimitSol hp habs_sol hv_sol.neg habs_neg
  have hu_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (u : H¹(⊤Ω[N])) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      PaperLib.Analysis.PDE.w1p0Abs_ae_nonneg ENNReal.ofNat_ne_top v
  by_cases hvp : vp = 0
  · exact Or.inr (eq_subst_pred
      (P := fun z : H₀¹(⊤Ω[N]) ↦ ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (z : H¹(⊤Ω[N])) x)
      (neg_eq_of_half_add_eq_zero hvp) hu_nn)
  · by_cases hvm : vm = 0
    · exact Or.inl (eq_subst_pred
        (P := fun z : H₀¹(⊤Ω[N]) ↦ ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (z : H¹(⊤Ω[N])) x)
        (eq_of_half_add_neg_eq_zero hvm) hu_nn)
    · exact False.elim (not_both_pos_sol_of_ae_prod_zero hp hvp hvm hvp_pair.1 hvm_pair.1
        hvp_pair.2 hvm_pair.2 (ae_zero_prod_of_half_sums u v habs_pos))

private lemma nehari_eq_imp_orbit_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {w₀ v : H₀¹(⊤Ω[N])}
    (hw₀_min : ∀ z : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 z →
      autonomousAction ⊤Ω[N] p 1 w₀ ≤ autonomousAction ⊤Ω[N] p 1 z)
    (huniq_pos : ∀ z : H₀¹(⊤Ω[N]), z ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (z : H¹(⊤Ω[N])) x) →
      IsAutonomousLimitSol p 1 z → ∃ y : ℝ^[N], z = W1p0.translateUniv y w₀)
    (hv : IsMassNehariMember ⊤Ω[N] p 1 0 v)
    (heq : autonomousAction ⊤Ω[N] p 1 v = autonomousAction ⊤Ω[N] p 1 w₀) :
    ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀ ∨ v = -W1p0.translateUniv y w₀ := by
  have hv_ne : v ≠ 0 := (isMassNehariMember_iff.mp hv).1
  have hv_sol : IsAutonomousLimitSol p 1 v :=
    PaperLib.Analysis.PDE.isAutonomousLimitSol_of_nehari_minimizer hp zero_lt_one hv
      fun z hz ↦ heq.symm ▸ hw₀_min z hz
  have habs_neh : IsMassNehariMember ⊤Ω[N] p 1 0
      (PaperLib.Analysis.PDE.w1p0Abs ENNReal.ofNat_ne_top v) :=
    PaperLib.Analysis.PDE.w1p0Abs_isMassNehariMember hv
  have habs_eq : autonomousAction ⊤Ω[N] p 1
      (PaperLib.Analysis.PDE.w1p0Abs ENNReal.ofNat_ne_top v) =
      autonomousAction ⊤Ω[N] p 1 w₀ :=
    (PaperLib.Analysis.PDE.autonomousAction_w1p0Abs p 1 v).trans heq
  have habs_sol : IsAutonomousLimitSol p 1
      (PaperLib.Analysis.PDE.w1p0Abs ENNReal.ofNat_ne_top v) :=
    PaperLib.Analysis.PDE.isAutonomousLimitSol_of_nehari_minimizer hp zero_lt_one habs_neh
      fun z hz ↦ habs_eq.symm ▸ hw₀_min z hz
  exact (sign_definite_of_abs_sol_one hp hv_sol habs_sol).elim
    (fun hv_nn ↦ (huniq_pos v hv_ne hv_nn hv_sol).elim fun y hy ↦ ⟨y, Or.inl hy⟩)
    (fun hnv_nn ↦ (huniq_pos (-v) (neg_ne_zero' hv_ne) hnv_nn hv_sol.neg).elim
      fun y hy ↦ ⟨y, Or.inr (eq_neg_of_neg_eq' hy)⟩)

private lemma nehari_classification_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {w₀ : H₀¹(⊤Ω[N])}
    (hw₀_min : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
      autonomousAction ⊤Ω[N] p 1 w₀ ≤ autonomousAction ⊤Ω[N] p 1 v)
    (huniq_pos : ∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
      IsAutonomousLimitSol p 1 v → ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀) :
    ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
      autonomousAction ⊤Ω[N] p 1 w₀ ≤ autonomousAction ⊤Ω[N] p 1 v ∧
      (autonomousAction ⊤Ω[N] p 1 v = autonomousAction ⊤Ω[N] p 1 w₀ ↔
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀ ∨ v = -W1p0.translateUniv y w₀) :=
  fun v hv ↦ ⟨hw₀_min v hv, ⟨nehari_eq_imp_orbit_one hp hw₀_min huniq_pos hv,
    fun h ↦ h.elim fun y hy ↦ hy.elim
      (fun h1 ↦ (congrArg (autonomousAction ⊤Ω[N] p 1) h1).trans
        (autonomousAction_translateUniv y p 1 w₀))
      (fun h2 ↦ (congrArg (autonomousAction ⊤Ω[N] p 1) h2).trans
        ((autonomousAction_neg ⊤Ω[N] p 1 _).trans (autonomousAction_translateUniv y p 1 w₀)))⟩⟩

private lemma translateUniv_value_radial {N : ℕ} {u w₀ : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {y : ℝ^[N]}
    (hu_ae : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x - y‖)
    (hw₀_ae : (W1p.value (w₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) :
    u = W1p0.translateUniv y w₀ := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_translateUniv_ae y w₀
  have h2 := (measurePreserving_sub_right (volume : Measure ℝ^[N]) y
    ).quasiMeasurePreserving.ae_eq_comp hw₀_ae
  have hall : (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      W1p.value (W1p0.translateUniv y w₀ : H¹(⊤Ω[N])) := by
    filter_upwards [hu_ae, h1, h2] with x hxu hx1 hx2
    exact hxu.trans ((hx2 : W1p.value (w₀ : H¹(⊤Ω[N])) (x - y) = w_rad ‖x - y‖).symm.trans hx1.symm)
  exact hall.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma recenter_value_radial {N : ℕ} {w₁ : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {y₁ : ℝ^[N]}
    (hw₁_ae : (W1p.value (w₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x - y₁‖) :
    (W1p.value (W1p0.translateUniv (-y₁) w₁ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ w_rad ‖x‖ := by
  have h1 := W1p0.value_translateUniv_ae (-y₁) w₁
  have h2 := (measurePreserving_add_right (volume : Measure ℝ^[N]) y₁
    ).quasiMeasurePreserving.ae_eq_comp hw₁_ae
  filter_upwards [h1, h2] with x hx1 hx2
  have hx2' : W1p.value (w₁ : H¹(⊤Ω[N])) (x + y₁) = w_rad ‖x + y₁ - y₁‖ := hx2
  rw [hx1, sub_neg_eq_add, hx2', add_sub_cancel_right]

private lemma translateUniv_ne_zero {N : ℕ} (y : ℝ^[N]) {u : H₀¹(⊤Ω[N])} (hu : u ≠ 0) :
    W1p0.translateUniv y u ≠ 0 :=
  fun h0 ↦ hu ((W1p0.translateUniv y).injective (h0.trans (map_zero _).symm))

private lemma translateUniv_nehari_min {N : ℕ} {p : ℝ} {w₁ : H₀¹(⊤Ω[N])} (y : ℝ^[N])
    (hw₁_min : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
      autonomousAction ⊤Ω[N] p 1 w₁ ≤ autonomousAction ⊤Ω[N] p 1 v) :
    ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
      autonomousAction ⊤Ω[N] p 1 (W1p0.translateUniv y w₁) ≤ autonomousAction ⊤Ω[N] p 1 v :=
  fun v hv ↦ (autonomousAction_translateUniv y p 1 w₁).symm ▸ hw₁_min v hv

private lemma pos_unique_dim1_one {p : ℝ} (hp : IsEnergySubcritical 1 p) {w₀ : H₀¹(⊤Ω[1])}
    (hw₀_ae : (W1p.value (w₀ : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume]
      fun x ↦ kwongSechProfile p ‖x‖) :
    ∀ v : H₀¹(⊤Ω[1]), v ≠ 0 →
      (∀ᵐ x : ℝ^[1], 0 ≤ W1p.value (v : H¹(⊤Ω[1])) x) →
      IsAutonomousLimitSol p 1 v → ∃ y : ℝ^[1], v = W1p0.translateUniv y w₀ :=
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  fun _ hv_ne hv_nn hv_sol ↦
    (kwong_classical_regularity_one hp hv_ne hv_nn hv_sol).elim fun _ hgv ↦
      (kwong_unique_one_dim hp2 hgv.1 hgv.2.2.1 hgv.2.2.2.1 hgv.2.2.2.2.1).elim fun y hy ↦
        ⟨y, translateUniv_value_radial (hgv.2.1.mono fun x hx ↦ hx.trans (hy x)) hw₀_ae⟩

private lemma pos_unique_dim2_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) (hN2 : 2 ≤ N)
    {w₀ : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hrad_cd : ContDiff ℝ 2 w_rad) (hrad_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r)
    (hrad_anti : StrictAntiOn w_rad (Ici 0)) (hrad_d0 : deriv w_rad 0 = 0)
    (hrad_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv w_rad) r + ((N : ℝ) - 1) * deriv w_rad r / r - w_rad r +
        (w_rad r) ^ (p - 1) = 0)
    (hw₀_ae : (W1p.value (w₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) :
    ∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
      IsAutonomousLimitSol p 1 v → ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀ := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  exact fun v hv_ne hv_nn hv_sol ↦
    (kwong_classical_regularity_one hp hv_ne hv_nn hv_sol).elim fun _ hgv ↦
      hgv.2.2.2.2.2.elim fun _ hCv ↦
        (kwong_movingPlanes_radial hN2 hp2 hgv.1 hgv.2.2.1 hgv.2.2.2.1 hgv.2.2.2.2.1
            hCv.1 hCv.2).elim fun y hy ↦
          hy.elim fun uv huv ↦
            have hu_eq : ∀ r : ℝ, 0 ≤ r → uv r = w_rad r :=
              kwong_radialODE_unique (n := N - 1) (q := p - 1) (by linarith)
                (subcritical_radial_coeff hp hN2)
                huv.1 huv.2.1 huv.2.2.1 huv.2.2.2.2.1
                (fun r hr ↦ by rw [hcast]; exact huv.2.2.2.2.2.1 r hr)
                hrad_cd hrad_pos hrad_anti hrad_d0
                (fun r hr ↦ by rw [hcast]; exact hrad_ode r hr)
            ⟨y, translateUniv_value_radial
              (hgv.2.1.mono fun x hx ↦
                hx.trans ((huv.2.2.2.1 x).trans (hu_eq ‖x - y‖ (norm_nonneg _))))
              hw₀_ae⟩

private lemma kwong_fixedFreq_uniqueness_one_dim1 {p : ℝ} (hp : IsEnergySubcritical 1 p) :
    ∃ (w : H₀¹(⊤Ω[1])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p 1 w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[1])) : ℝ^[1] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[1]), v ≠ 0 →
        (∀ᵐ x : ℝ^[1], 0 ≤ W1p.value (v : H¹(⊤Ω[1])) x) →
        IsAutonomousLimitSol p 1 v →
        ∃ y : ℝ^[1], v = W1p0.translateUniv y w) ∧
      (∀ v : H₀¹(⊤Ω[1]), IsMassNehariMember ⊤Ω[1] p 1 0 v →
        autonomousAction ⊤Ω[1] p 1 w ≤ autonomousAction ⊤Ω[1] p 1 v ∧
        (autonomousAction ⊤Ω[1] p 1 v = autonomousAction ⊤Ω[1] p 1 w ↔
          ∃ y : ℝ^[1], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) :=
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  (PaperLib.Analysis.PDE.exists_nehari_minimizer hp zero_lt_one).elim fun w₁ hw₁ ↦
    (kwong_classical_regularity_one hp hw₁.1 hw₁.2.1 hw₁.2.2.2.1).elim fun _ hg₁ ↦
      (kwong_unique_one_dim hp2 hg₁.1 hg₁.2.2.1 hg₁.2.2.2.1 hg₁.2.2.2.2.1).elim fun y₁ hy₁ ↦
        have hw₀_ae := recenter_value_radial (hg₁.2.1.mono fun x hx ↦ hx.trans (hy₁ x))
        have hw₀_min := translateUniv_nehari_min (-y₁) hw₁.2.2.2.2
        have huniq_pos := pos_unique_dim1_one hp hw₀_ae
        ⟨W1p0.translateUniv (-y₁) w₁, kwongSechProfile p, translateUniv_ne_zero (-y₁) hw₁.1,
          kwong_sechProfile_contDiff, hw₁.2.2.2.1.translateUniv (-y₁),
          fun r _ ↦ kwong_sechProfile_pos hp2 r, kwong_sechProfile_strictAntiOn hp2, hw₀_ae,
          huniq_pos, nehari_classification_one hp hw₀_min huniq_pos⟩

private lemma kwong_fixedFreq_uniqueness_one_dim2 {N : ℕ} {p : ℝ}
    (hp : IsEnergySubcritical N p) (hN2 : 2 ≤ N) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p 1 w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
        (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
        IsAutonomousLimitSol p 1 v →
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w) ∧
      (∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
        autonomousAction ⊤Ω[N] p 1 w ≤ autonomousAction ⊤Ω[N] p 1 v ∧
        (autonomousAction ⊤Ω[N] p 1 v = autonomousAction ⊤Ω[N] p 1 w ↔
          ∃ y : ℝ^[N], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) :=
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  (PaperLib.Analysis.PDE.exists_nehari_minimizer hp zero_lt_one).elim fun w₁ hw₁ ↦
    (kwong_classical_regularity_one hp hw₁.1 hw₁.2.1 hw₁.2.2.2.1).elim fun _ hg₁ ↦
      hg₁.2.2.2.2.2.elim fun _ hC₁ ↦
        (kwong_movingPlanes_radial hN2 hp2 hg₁.1 hg₁.2.2.1 hg₁.2.2.2.1 hg₁.2.2.2.2.1
            hC₁.1 hC₁.2).elim fun y₁ hy₁ ↦
          hy₁.elim fun w_rad hrad ↦
            have hw₀_ae := recenter_value_radial (hg₁.2.1.mono fun x hx ↦ hx.trans (hrad.2.2.2.1 x))
            have hw₀_min := translateUniv_nehari_min (-y₁) hw₁.2.2.2.2
            have huniq_pos := pos_unique_dim2_one hp hN2 hrad.1 hrad.2.1 hrad.2.2.1
              hrad.2.2.2.2.1 hrad.2.2.2.2.2.1 hw₀_ae
            ⟨W1p0.translateUniv (-y₁) w₁, w_rad, translateUniv_ne_zero (-y₁) hw₁.1, hrad.1,
              hw₁.2.2.2.1.translateUniv (-y₁), hrad.2.1, hrad.2.2.1, hw₀_ae, huniq_pos,
              nehari_classification_one hp hw₀_min huniq_pos⟩

private lemma scaleSol_inv_left {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (v : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam hlam (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) v) = v := by
  simpa only [inv_inv] using kwong_scaleSol_inv (p := p) (inv_pos.mpr hlam) v

private lemma scaleSol_translateUniv_eq {N : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam hlam (W1p0.translateUniv (√lam • y) u) =
      W1p0.translateUniv y (kwongScaleSol p lam hlam u) := by
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hy : (√lam)⁻¹ • (√lam • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  exact (kwong_scaleSol_translateUniv hlam (√lam • y) u).trans
    (congrArg (fun z ↦ W1p0.translateUniv z (kwongScaleSol p lam hlam u)) hy)

private lemma scaleSol_orbit_iff {N : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    (w₀ v : H₀¹(⊤Ω[N])) :
    (∃ y₀ : ℝ^[N], kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) v = W1p0.translateUniv y₀ w₀ ∨
        kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) v = -W1p0.translateUniv y₀ w₀) ↔
      (∃ y : ℝ^[N], v = W1p0.translateUniv y (kwongScaleSol p lam hlam w₀) ∨
        v = -W1p0.translateUniv y (kwongScaleSol p lam hlam w₀)) := by
  have hinv := scaleSol_inv_left (p := p) hlam v
  constructor
  · exact fun h ↦ h.elim fun y₀ hy₀ ↦ hy₀.elim
      (fun h1 ↦ ⟨(√lam)⁻¹ • y₀, Or.inl <|
        hinv.symm.trans ((congrArg (kwongScaleSol p lam hlam) h1).trans
          (kwong_scaleSol_translateUniv hlam y₀ w₀))⟩)
      (fun h2 ↦ ⟨(√lam)⁻¹ • y₀, Or.inr <|
        hinv.symm.trans ((congrArg (kwongScaleSol p lam hlam) h2).trans
          ((kwong_scaleSol_neg hlam _).trans
            (congrArg Neg.neg (kwong_scaleSol_translateUniv hlam y₀ w₀))))⟩)
  · exact fun h ↦ h.elim fun y hy ↦ hy.elim
      (fun h1 ↦ ⟨√lam • y, Or.inl <|
        (congrArg (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam))
          (h1.trans (scaleSol_translateUniv_eq (p := p) hlam y w₀).symm)).trans
            (kwong_scaleSol_inv hlam _)⟩)
      (fun h2 ↦
        have htr : kwongScaleSol p lam hlam (-W1p0.translateUniv (√lam • y) w₀) =
            -W1p0.translateUniv y (kwongScaleSol p lam hlam w₀) :=
          (kwong_scaleSol_neg hlam _).trans
            (congrArg Neg.neg (scaleSol_translateUniv_eq (p := p) hlam y w₀))
        ⟨√lam • y, Or.inr <|
          (congrArg (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam)) (h2.trans htr.symm)).trans
            (kwong_scaleSol_inv hlam _)⟩)

private lemma scaleSol_value_radial_ae {N : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    {w₀ : H₀¹(⊤Ω[N])} {w_rad₀ : ℝ → ℝ}
    (hw₀_ae : (W1p.value (w₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad₀ ‖x‖) :
    (W1p.value (kwongScaleSol p lam hlam w₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ lam ^ (1 / (p - 2)) * w_rad₀ (√lam * ‖x‖) := by
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  have h1 := kwong_value_scaleSol_ae (p := p) hlam w₀
  have h2 := ae_comp_smul_pos ht hw₀_ae
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, norm_smul, Real.norm_of_nonneg ht.le]

private lemma scaleSol_pos_unique {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) {w₀ : H₀¹(⊤Ω[N])}
    (hw₀_uniq : ∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
      IsAutonomousLimitSol p 1 v → ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀) :
    ∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
      IsAutonomousLimitSol p lam v →
      ∃ y : ℝ^[N], v = W1p0.translateUniv y (kwongScaleSol p lam hlam w₀) :=
  fun v hv_ne hv_nn hv_sol ↦
    let v₀ : H₀¹(⊤Ω[N]) := kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) v
    have hv_eq : kwongScaleSol p lam hlam v₀ = v := scaleSol_inv_left hlam v
    have hv₀_ne : v₀ ≠ 0 := (kwong_scaleSol_ne_zero_iff (p := p) hlam v₀).mp
      (eq_subst_pred (P := (· ≠ 0)) hv_eq hv_ne)
    have hv₀_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v₀ : H¹(⊤Ω[N])) x :=
      (kwong_scaleSol_ae_nonneg_iff (p := p) hlam v₀).mp
        (eq_subst_pred (P := fun z : H₀¹(⊤Ω[N]) ↦ ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (z : H¹(⊤Ω[N])) x)
          hv_eq hv_nn)
    have hv₀_sol : IsAutonomousLimitSol p 1 v₀ :=
      (kwong_scaleSol_isAutonomousLimitSol_iff hp hlam v₀).mp
        (eq_subst_pred (P := IsAutonomousLimitSol p lam) hv_eq hv_sol)
    (hw₀_uniq v₀ hv₀_ne hv₀_nn hv₀_sol).elim fun y₀ hy₀ ↦
      ⟨(√lam)⁻¹ • y₀, hv_eq.symm.trans
        ((congrArg (kwongScaleSol p lam hlam) hy₀).trans (kwong_scaleSol_translateUniv hlam y₀ w₀))⟩

private lemma scaled_le {K a b a₀ b₀ : ℝ} (hK : 0 < K)
    (ha : a = K * a₀) (hb : b = K * b₀) (hle : a₀ ≤ b₀) : a ≤ b := by
  rw [ha, hb]; exact mul_le_mul_of_nonneg_left hle hK.le

private lemma scaled_eq_iff {K a b a₀ b₀ : ℝ} {P Q : Prop} (hK : 0 < K)
    (ha : a = K * a₀) (hb : b = K * b₀) (hiff : a₀ = b₀ ↔ P) (hPQ : P ↔ Q) :
    a = b ↔ Q := by
  rw [ha, hb, mul_right_inj' hK.ne', hiff, hPQ]

private lemma scaleSol_nehari_min {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) {w₀ : H₀¹(⊤Ω[N])}
    (hw₀_neh : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
      autonomousAction ⊤Ω[N] p 1 w₀ ≤ autonomousAction ⊤Ω[N] p 1 v ∧
      (autonomousAction ⊤Ω[N] p 1 v = autonomousAction ⊤Ω[N] p 1 w₀ ↔
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w₀ ∨ v = -W1p0.translateUniv y w₀)) :
    ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
      autonomousAction ⊤Ω[N] p lam (kwongScaleSol p lam hlam w₀) ≤
          autonomousAction ⊤Ω[N] p lam v ∧
      (autonomousAction ⊤Ω[N] p lam v =
          autonomousAction ⊤Ω[N] p lam (kwongScaleSol p lam hlam w₀) ↔
        ∃ y : ℝ^[N], v = W1p0.translateUniv y (kwongScaleSol p lam hlam w₀) ∨
          v = -W1p0.translateUniv y (kwongScaleSol p lam hlam w₀)) :=
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  fun v hv ↦
    let v₀ : H₀¹(⊤Ω[N]) := kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) v
    have hv_eq : kwongScaleSol p lam hlam v₀ = v := scaleSol_inv_left hlam v
    have hv₀ : IsMassNehariMember ⊤Ω[N] p 1 0 v₀ :=
      (kwong_scaleSol_isMassNehariMember_iff hp hlam v₀).mp
        (eq_subst_pred (P := IsMassNehariMember ⊤Ω[N] p lam 0) hv_eq hv)
    let K : ℝ := lam ^ (p / (p - 2) - (N : ℝ) / 2)
    have hK : 0 < K := Real.rpow_pos_of_pos hlam _
    have hAw : autonomousAction ⊤Ω[N] p lam (kwongScaleSol p lam hlam w₀) =
        K * autonomousAction ⊤Ω[N] p 1 w₀ :=
      kwong_scaleSol_autonomousAction hp2 hlam w₀
    have hAv : autonomousAction ⊤Ω[N] p lam v = K * autonomousAction ⊤Ω[N] p 1 v₀ :=
      (congrArg (autonomousAction ⊤Ω[N] p lam) hv_eq.symm).trans
        (kwong_scaleSol_autonomousAction hp2 hlam v₀)
    have hneh₀ := hw₀_neh v₀ hv₀
    ⟨scaled_le hK hAw hAv hneh₀.1,
      scaled_eq_iff hK hAv hAw hneh₀.2 (scaleSol_orbit_iff hlam w₀ v)⟩

private lemma kwong_fixedFreq_uniqueness_one {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p 1 w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
        (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
        IsAutonomousLimitSol p 1 v →
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w) ∧
      (∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p 1 0 v →
        autonomousAction ⊤Ω[N] p 1 w ≤ autonomousAction ⊤Ω[N] p 1 v ∧
        (autonomousAction ⊤Ω[N] p 1 v = autonomousAction ⊤Ω[N] p 1 w ↔
          ∃ y : ℝ^[N], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) := by
  have hN1 : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  by_cases h1 : N = 1
  · subst h1; exact kwong_fixedFreq_uniqueness_one_dim1 hp
  · exact kwong_fixedFreq_uniqueness_one_dim2 hp (by omega)

/-- Complete proof under standard Lean axioms of `TauCeti.kwong_fixedFreq_uniqueness` for every
energy-subcritical
pair $(N, p)$ and frequency $\lambda > 0$. -/
theorem kwong_fixedFreq_uniqueness_proof {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p lam w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
        (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
        IsAutonomousLimitSol p lam v →
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w) ∧
      (∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v ∧
        (autonomousAction ⊤Ω[N] p lam v = autonomousAction ⊤Ω[N] p lam w ↔
          ∃ y : ℝ^[N], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) :=
  have hc : 0 < lam ^ (1 / (p - 2)) := Real.rpow_pos_of_pos hlam _
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  (kwong_fixedFreq_uniqueness_one hp).elim fun w₀ hw₀ ↦
    hw₀.elim fun w_rad₀ h ↦
      ⟨kwongScaleSol p lam hlam w₀, fun r ↦ lam ^ (1 / (p - 2)) * w_rad₀ (√lam * r),
        (kwong_scaleSol_ne_zero_iff (p := p) hlam w₀).mpr h.1,
        contDiff_const.mul (h.2.1.comp (contDiff_const.mul contDiff_id)),
        (kwong_scaleSol_isAutonomousLimitSol_iff hp hlam w₀).mpr h.2.2.1,
        fun r hr ↦ mul_pos hc (h.2.2.2.1 (√lam * r) (mul_nonneg ht.le hr)),
        fun _ hr₁ _ hr₂ hlt ↦
          mul_lt_mul_of_pos_left (h.2.2.2.2.1 (mul_nonneg ht.le hr₁) (mul_nonneg ht.le hr₂)
            (mul_lt_mul_of_pos_left hlt ht)) hc,
        scaleSol_value_radial_ae hlam h.2.2.2.2.2.1,
        scaleSol_pos_unique hp hlam h.2.2.2.2.2.2.1,
        scaleSol_nehari_min hp hlam h.2.2.2.2.2.2.2⟩

end KwongUniqueAssembly

end TauCeti

end
end
