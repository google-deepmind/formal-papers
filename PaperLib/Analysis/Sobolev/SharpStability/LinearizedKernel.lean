module

public import PaperLib.Analysis.Sobolev.SharpStability.TalentiTangentModes

import PaperLib.Analysis.Sobolev.SharpStability.WeightedCoercivity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Linearized Yamabe Kernel Classification on `D^{1,2}_0(ℝⁿ)`

Characterizes the weak kernel of the linearized critical Yamabe operator
`-Δ - (2* - 1) S_{n,2}^{-2} U_{n,2}^{2* - 2}` around `U_{n,2} = TauCeti.talentiProfile 2` in
`TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2` for `n ≥ 3`
(Bianchi–Egnell 1991, Lemma A.1).

## Main declarations

* `Sobolev.IsLinearizedTalentiKernel`, `Sobolev.isLinearizedTalentiKernel_def`,
  `Sobolev.isLinearizedTalentiKernel_zero`, `Sobolev.isLinearizedTalentiKernel_add`,
  `Sobolev.isLinearizedTalentiKernel_smul`, `Sobolev.isLinearizedTalentiKernel_sub`,
  `Sobolev.isLinearizedTalentiKernel_iff_mem_span`:
  weak linearized Yamabe kernel predicate, subspace closure, and Bianchi–Egnell classification.

## References

* Antonio J. Fernández, María Medina, Angela Pistoia, *Blowing-up solutions to competitive
  critical systems in dimension 3*, arXiv:2411.07951 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Sobolev

private lemma ofReal_two_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num

private lemma two_lt_natCast {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ) < n := by
  exact_mod_cast (by omega : 2 < n)

private lemma two_lt_pstar {n : ℕ} (hn : 3 ≤ n) : 2 < TauCeti.sobolevConjugate n 2 :=
  TauCeti.lt_sobolevConjugate two_pos (two_lt_natCast hn)

private def d1p0Cast {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {Omega : Opens E} {p q : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    TauCeti.D1p0 mu Omega p ≃ₗᵢ[ℝ] TauCeti.D1p0 mu Omega q := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; exact LinearIsometryEquiv.refl ℝ _

private lemma sobolevEmbeddingL_d1p0Cast {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q pstar : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (hexp_p : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hexp_q : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = q⁻¹) (u : TauCeti.D1p0 mu Omega p) :
    TauCeti.D1p0.sobolevEmbeddingL hexp_q (d1p0Cast hpq u) =
      TauCeti.D1p0.sobolevEmbeddingL hexp_p u := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; rfl

private lemma coe_d1p0Cast_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {Omega : Opens E} {p q : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (u : TauCeti.D1p0 mu Omega p) (y : E) :
    ((d1p0Cast hpq u : Lp E q (mu.restrict Omega)) : E → E) y =
      ((u : Lp E p (mu.restrict Omega)) : E → E) y := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; rfl

private lemma ae_vol_of_top {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ y ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))), P y) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P y :=
  (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hy ↦ hy trivial

private lemma integral_restrict_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y, f y ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ y : EuclideanSpace ℝ (Fin n), f y := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma coeFn_sum_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (∑ i ∈ s, f i : Lp E p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero E p μ).mono fun x hx ↦ by simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

/-! ### Bianchi–Egnell linearized Yamabe kernel classification on `D^{1,2}_0(ℝⁿ)` -/

section KernelClassification

/-- Predicate expressing that `φ ∈ D^{1,2}_0(ℝⁿ)` (`n ≥ 3`) lies in the weak kernel of the
linearized critical Yamabe operator around `TauCeti.talentiProfile 2`:
`⟪φ, v⟫ = (2* - 1) S_{n,2}^{-2} ∫ U_{n,2}^{2* - 2} φ v` for all `v ∈ D^{1,2}_0(ℝⁿ)`. -/
def IsLinearizedTalentiKernel {n : ℕ} (hn : 3 ≤ n)
    (φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) : Prop :=
  ∀ v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
    ⟪φ, v⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
              EuclideanSpace ℝ (Fin n) → ℝ) y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) v :
              EuclideanSpace ℝ (Fin n) → ℝ) y

/-- Unfolding lemma for `Sobolev.IsLinearizedTalentiKernel`. -/
theorem isLinearizedTalentiKernel_def {n : ℕ} (hn : 3 ≤ n)
    (φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    IsLinearizedTalentiKernel hn φ ↔
      ∀ v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
        ⟪φ, v⟫_ℝ =
          (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
            ∫ y : EuclideanSpace ℝ (Fin n),
              TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
                  EuclideanSpace ℝ (Fin n) → ℝ) y *
                (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) v :
                  EuclideanSpace ℝ (Fin n) → ℝ) y := Iff.rfl

private lemma memLp_emb {n : ℕ} (hn : 3 ≤ n)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    MemLp (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u :
      EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume :=
  (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u)
    ).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])

/-- `0` lies in the linearized Yamabe kernel. -/
@[simp]
theorem isLinearizedTalentiKernel_zero {n : ℕ} (hn : 3 ≤ n) : IsLinearizedTalentiKernel hn 0 := by
  intro v; let E := EuclideanSpace ℝ (Fin n)
  rw [inner_zero_left, map_zero]
  have hae := ae_vol_of_top (Lp.coeFn_zero ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
    ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
  rw [(integral_congr_ae (hae.mono fun y hy ↦ by
    rw [hy, Pi.zero_apply, mul_zero, zero_mul])).trans (integral_zero _ _), mul_zero]

/-- The linearized Yamabe kernel is closed under addition. -/
theorem isLinearizedTalentiKernel_add {n : ℕ} {hn : 3 ≤ n}
    {φ ψ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hφ : IsLinearizedTalentiKernel hn φ) (hψ : IsLinearizedTalentiKernel hn ψ) :
    IsLinearizedTalentiKernel hn (φ + ψ) := by
  intro v; let E := EuclideanSpace ℝ (Fin n)
  let emb := TauCeti.D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) (Omega := ⊤)
    (sobolevConjugate_two_inv_add_finrank_inv hn)
  rw [inner_add_left, hφ v, hψ v, ← mul_add]; congr 1
  rw [← integral_add
    (integrable_talentiProfile_rpow_sub_two_mul hn (memLp_emb hn φ) (memLp_emb hn v))
    (integrable_talentiProfile_rpow_sub_two_mul hn (memLp_emb hn ψ) (memLp_emb hn v))]
  refine integral_congr_ae ((ae_vol_of_top (Lp.coeFn_add (emb φ) (emb ψ))).mono fun y hy ↦ ?_)
  change _ = TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
    (emb (φ + ψ) : E → ℝ) y * (emb v : E → ℝ) y
  dsimp only; rw [map_add, hy]; simp only [Pi.add_apply]; ring

/-- The linearized Yamabe kernel is closed under real scalar multiplication. -/
theorem isLinearizedTalentiKernel_smul {n : ℕ} {hn : 3 ≤ n} (c : ℝ)
    {φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hφ : IsLinearizedTalentiKernel hn φ) :
    IsLinearizedTalentiKernel hn (c • φ) := by
  intro v; let E := EuclideanSpace ℝ (Fin n)
  let emb := TauCeti.D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) (Omega := ⊤)
    (sobolevConjugate_two_inv_add_finrank_inv hn)
  rw [real_inner_smul_left, hφ v]
  have hEq : ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        (emb (c • φ) : E → ℝ) y * (emb v : E → ℝ) y =
      c * ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        (emb φ : E → ℝ) y * (emb v : E → ℝ) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_vol_of_top (Lp.coeFn_smul c (emb φ))).mono fun y hy ↦ ?_)
    dsimp only; rw [map_smul, hy]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  change c * _ = (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) * _
  rw [hEq]; ring

/-- The linearized Yamabe kernel is closed under subtraction. -/
theorem isLinearizedTalentiKernel_sub {n : ℕ} {hn : 3 ≤ n}
    {φ ψ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hφ : IsLinearizedTalentiKernel hn φ) (hψ : IsLinearizedTalentiKernel hn ψ) :
    IsLinearizedTalentiKernel hn (φ - ψ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ψ]
  exact isLinearizedTalentiKernel_add hφ (isLinearizedTalentiKernel_smul (-1) hψ)

private lemma amplitude_orth_of_isLinearizedTalentiKernel {n : ℕ} (hn : 3 ≤ n)
    {φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hφ : IsLinearizedTalentiKernel hn φ) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) *
          (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
            EuclideanSpace ℝ (Fin n) → ℝ) y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
    ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two⟩
  let hexp := sobolevConjugate_two_inv_add_finrank_inv hn
  let hexp_r := TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos (n := n) (p := 2) two_pos hpn
  let emb := TauCeti.D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) (Omega := ⊤) hexp
  let V₂ := d1p0Cast ofReal_two_eq (TauCeti.talentiProfileD1p0 n 2)
  have hV₂_emb : (emb V₂ : E → ℝ) =ᵐ[volume] TauCeti.talentiProfile 2 := by
    rw [sobolevEmbeddingL_d1p0Cast ofReal_two_eq hexp_r hexp]
    exact TauCeti.sobolevEmbeddingL_talentiProfileD1p0_ae one_lt_two hpn
  let φ_r := d1p0Cast ofReal_two_eq.symm φ
  have hel := (TauCeti.talenti_eulerLagrange_d1p0 (n := n) (p := 2) one_lt_two hpn φ_r).2.2
  simp_rw [TauCeti.PDE.pLaplaceVec_two] at hel
  have hinner : ⟪V₂, φ⟫_ℝ = ∫ y : EuclideanSpace ℝ (Fin n),
      ⟪gradient (TauCeti.talentiProfile 2) y,
        ((φ_r : Lp E (ENNReal.ofReal 2)
          ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) y⟫_ℝ := by
    rw [TauCeti.D1p0.inner_def, integral_restrict_top]
    refine integral_congr_ae ((TauCeti.coe_talentiProfileD1p0_ae one_lt_two hpn).mono fun y hy ↦ ?_)
    dsimp only
    rw [coe_d1p0Cast_apply ofReal_two_eq, hy, coe_d1p0Cast_apply ofReal_two_eq.symm]
  have hV₂_el : ⟪V₂, φ⟫_ℝ = TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
      ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) *
        (emb φ : E → ℝ) y := by
    rw [hinner, hel, sobolevEmbeddingL_d1p0Cast ofReal_two_eq.symm hexp hexp_r φ]
  have hprod : ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        (emb φ : E → ℝ) y * (emb V₂ : E → ℝ) y =
      ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) *
        (emb φ : E → ℝ) y := by
    refine integral_congr_ae (hV₂_emb.mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
    have hp : TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiProfile 2 y =
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) := by
      rw [← Real.rpow_add_one (TauCeti.talentiProfile_pos one_lt_two hpn y).ne']; congr 1; ring
    linear_combination (emb φ : E → ℝ) y * hp
  have htest := hφ V₂
  rw [real_inner_comm, hV₂_el] at htest
  change _ = (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
      ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        (emb φ : E → ℝ) y * (emb V₂ : E → ℝ) y at htest
  rw [hprod] at htest
  have hcoeff : 0 < (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) :=
    mul_pos (sub_pos.mpr (two_lt_pstar hn))
      (Real.rpow_pos_of_pos (TauCeti.sharpSobolevConst_pos one_lt_two hpn) _)
  change (∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) *
    (emb φ : E → ℝ) y) = 0
  nlinarith

private lemma eq_zero_of_isLinearizedTalentiKernel_orth {n : ℕ} (hn : 3 ≤ n)
    {w : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hw_ker : IsLinearizedTalentiKernel hn w)
    (horth_amp : ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiAmpMode 2 y *
        (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) w :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0)
    (horth_dil : ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiDilMode 2 y *
        (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) w :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0)
    (horth_tr : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiTransMode 2 i y *
        (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) w :
          EuclideanSpace ℝ (Fin n) → ℝ) y = 0) : w = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) :=
    ⟨TauCeti.one_le_ofReal_of_one_lt one_lt_two⟩
  let hexp := sobolevConjugate_two_inv_add_finrank_inv hn
  let hexp_r := TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos (n := n) (p := 2) two_pos hpn
  let w_r := d1p0Cast ofReal_two_eq.symm w
  have hemb_wr : TauCeti.D1p0.sobolevEmbeddingL hexp_r w_r =
      TauCeti.D1p0.sobolevEmbeddingL hexp w :=
    sobolevEmbeddingL_d1p0Cast ofReal_two_eq.symm hexp hexp_r w
  have hgap := TauCeti.talenti_secondVar_spectral_gap_d1p0_of_two_le (n := n) (p := 2) le_rfl hpn
    w_r (by simpa only [hemb_wr] using And.intro horth_amp (And.intro horth_dil horth_tr))
  rw [hemb_wr, div_self two_ne_zero, one_mul] at hgap
  have hne0 : ∀ᵐ y : E ∂volume, y ≠ 0 := by
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    rw [ae_iff]; simp
  have hsec_eq : ∫ y : E, TauCeti.PDE.pLaplaceSecondVar 2 (gradient (TauCeti.talentiProfile 2) y)
      ((w_r : Lp E (ENNReal.ofReal 2) ((volume : Measure E).restrict (⊤ : Opens E))) y) =
      ‖w‖ ^ 2 := by
    calc ∫ y : E, TauCeti.PDE.pLaplaceSecondVar 2 (gradient (TauCeti.talentiProfile 2) y)
          ((w_r : Lp E (ENNReal.ofReal 2) ((volume : Measure E).restrict (⊤ : Opens E))) y)
        = ∫ y : E, ⟪((w : Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) y,
            ((w : Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) y⟫_ℝ := by
          refine integral_congr_ae (hne0.mono fun y hy ↦ ?_)
          have hgrad_ne : gradient (TauCeti.talentiProfile 2) y ≠ 0 := by
            rw [← norm_ne_zero_iff, TauCeti.norm_gradient_talentiProfile one_lt_two hpn y]
            exact (TauCeti.abs_talentiRadialDeriv_pos one_lt_two hpn (norm_pos_iff.mpr hy)).ne'
          dsimp only
          rw [TauCeti.PDE.pLaplaceSecondVar_two_of_ne hgrad_ne,
            coe_d1p0Cast_apply ofReal_two_eq.symm, real_inner_self_eq_norm_sq]
      _ = ‖w‖ ^ 2 := by
          rw [← integral_restrict_top, ← TauCeti.D1p0.inner_def, real_inner_self_eq_norm_sq]
  have hw_energy : ‖w‖ ^ 2 = (TauCeti.sobolevConjugate n 2 - 1) *
      TauCeti.talentiLinMass n 2 (TauCeti.D1p0.sobolevEmbeddingL hexp w) := by
    have h1 := hw_ker w; rw [real_inner_self_eq_norm_sq] at h1
    rw [h1, TauCeti.talentiLinMass_def, mul_assoc]
    congr 2; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hsec_eq, hw_energy] at hgap
  have hlt := TauCeti.sobolevConjugate_sub_one_lt_talentiSpectralGap (n := n) one_lt_two hpn
  have hmass_nn :=
    TauCeti.talentiLinMass_nonneg (n := n) one_lt_two hpn (TauCeti.D1p0.sobolevEmbeddingL hexp w)
  have hmass0 : TauCeti.talentiLinMass n 2 (TauCeti.D1p0.sobolevEmbeddingL hexp w) = 0 := by
    nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hw_energy, hmass0, mul_zero]))

private lemma weighted_lincomb_alg {n : ℕ} (w x c₀ d₀ : ℝ) (c d : Fin n → ℝ) :
    w * (x - (c₀ * d₀ + ∑ i : Fin n, c i * d i)) =
      w * x - (c₀ * (w * d₀) + ∑ i : Fin n, c i * (w * d i)) := by
  rw [mul_sub, mul_add, Finset.mul_sum]; congr 1; congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma clm_sub_add_smul_sum {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] (L : X →L[ℝ] Y)
    (x₀ x₁ : X) (c₀ : ℝ) (c : ι → ℝ) (y : ι → X) :
    L (x₀ - (c₀ • x₁ + ∑ i : ι, c i • y i)) =
      L x₀ - (c₀ • L x₁ + ∑ i : ι, c i • L (y i)) := by
  simp only [map_sub, map_add, map_smul, map_sum]

private lemma coeFn_sub_add_smul_sum_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (f₀ f₁ : Lp ℝ p μ) (c₀ : ℝ) (c : ι → ℝ) (g : ι → Lp ℝ p μ) :
    ⇑(f₀ - (c₀ • f₁ + ∑ i : ι, c i • g i)) =ᵐ[μ] fun y ↦
      (f₀ : α → ℝ) y - (c₀ * (f₁ : α → ℝ) y + ∑ i : ι, c i * (g i : α → ℝ) y) := by
  have hsm_all : ∀ᵐ y ∂μ, ∀ i : ι, ((c i • g i : Lp ℝ p μ) : α → ℝ) y = c i * (g i : α → ℝ) y :=
    ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul (c i) (g i)).mono fun y hy ↦ by
      rw [hy]; simp only [Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_sub f₀ (c₀ • f₁ + ∑ i : ι, c i • g i),
    Lp.coeFn_add (c₀ • f₁) (∑ i : ι, c i • g i),
    Lp.coeFn_smul c₀ f₁,
    coeFn_sum_ae Finset.univ (fun i : ι ↦ c i • g i),
    hsm_all] with y hsub hadd hsm0 hsum hsm_i
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm0, Pi.smul_apply, smul_eq_mul, hsum]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ hsm_i i

private lemma emb_sub_tangent_ae {n : ℕ} (hn : 3 ≤ n)
    (φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2)
    (c₀ : ℝ) (c : Fin n → ℝ) :
    (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn)
      (φ - (c₀ • talentiDilModeD1p0 n hn + ∑ i : Fin n, c i • talentiTransModeD1p0 n hn i)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun y : EuclideanSpace ℝ (Fin n) ↦
      (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
        EuclideanSpace ℝ (Fin n) → ℝ) y -
      (c₀ * TauCeti.talentiDilMode 2 y + ∑ i : Fin n, c i * TauCeti.talentiTransMode 2 i y) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv (sobolevConjugate_two_inv_add_finrank_inv hn)⟩
  let emb := TauCeti.D1p0.sobolevEmbeddingL
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := ⊤)
    (sobolevConjugate_two_inv_add_finrank_inv hn)
  have hlin := clm_sub_add_smul_sum emb φ (talentiDilModeD1p0 n hn) c₀ c
    (talentiTransModeD1p0 n hn)
  have hae := ae_vol_of_top (coeFn_sub_add_smul_sum_ae (emb φ) (emb (talentiDilModeD1p0 n hn))
    c₀ c (fun i ↦ emb (talentiTransModeD1p0 n hn i)))
  have htr_all : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ i : Fin n,
      (emb (talentiTransModeD1p0 n hn i) : EuclideanSpace ℝ (Fin n) → ℝ) y =
        TauCeti.talentiTransMode 2 i y :=
    ae_all_iff.mpr fun i ↦ sobolevEmbeddingL_talentiTransModeD1p0_ae n hn i
  filter_upwards [hae, sobolevEmbeddingL_talentiDilModeD1p0_ae n hn, htr_all]
    with y hy hdil htr
  change ⇑(emb (φ - (c₀ • talentiDilModeD1p0 n hn +
    ∑ i : Fin n, c i • talentiTransModeD1p0 n hn i))) y = _
  rw [hlin, hy, hdil]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [htr i]

private lemma weighted_pair_sub_tangent_lincomb {n : ℕ} (hn : 3 ≤ n)
    (φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2)
    (c₀ : ℝ) (c : Fin n → ℝ) {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : MemLp M (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
          (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn)
            (φ - (c₀ • talentiDilModeD1p0 n hn + ∑ i : Fin n, c i • talentiTransModeD1p0 n hn i)) :
            EuclideanSpace ℝ (Fin n) → ℝ) y =
      (∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
          (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
            EuclideanSpace ℝ (Fin n) → ℝ) y) -
      (c₀ * (∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
          M y * TauCeti.talentiDilMode 2 y) +
      ∑ i : Fin n, c i * ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
          M y * TauCeti.talentiTransMode 2 i y) := by
  have hi_φ := integrable_talentiProfile_rpow_sub_two_mul hn hM (memLp_emb hn φ)
  have hi_dil := (integrable_talentiProfile_rpow_sub_two_mul hn hM
    (memLp_talentiDilMode_two hn)).const_mul c₀
  have hi_tr (i : Fin n) := (integrable_talentiProfile_rpow_sub_two_mul hn hM
    (memLp_talentiTransMode_two hn i)).const_mul (c i)
  have hi_sum := integrable_finsetSum Finset.univ fun i _ ↦ hi_tr i
  calc ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn)
              (φ - (c₀ • talentiDilModeD1p0 n hn +
                ∑ i : Fin n, c i • talentiTransModeD1p0 n hn i)) :
              EuclideanSpace ℝ (Fin n) → ℝ) y
      = ∫ y : EuclideanSpace ℝ (Fin n),
          (TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
              EuclideanSpace ℝ (Fin n) → ℝ) y) -
          (c₀ * (TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
              M y * TauCeti.talentiDilMode 2 y) +
            ∑ i : Fin n, c i * (TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                M y * TauCeti.talentiTransMode 2 i y)) :=
        integral_congr_ae ((emb_sub_tangent_ae hn φ c₀ c).mono fun y hy ↦ by
          dsimp only; rw [hy]; exact weighted_lincomb_alg _ _ _ _ _ _)
    _ = (∫ y : EuclideanSpace ℝ (Fin n),
            TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
              (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
                EuclideanSpace ℝ (Fin n) → ℝ) y) -
          ∫ y : EuclideanSpace ℝ (Fin n),
            (c₀ * (TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                M y * TauCeti.talentiDilMode 2 y) +
              ∑ i : Fin n, c i * (TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                  M y * TauCeti.talentiTransMode 2 i y)) :=
        integral_sub hi_φ (hi_dil.add hi_sum)
    _ = (∫ y : EuclideanSpace ℝ (Fin n),
            TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
              (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
                EuclideanSpace ℝ (Fin n) → ℝ) y) -
          ((c₀ * ∫ y : EuclideanSpace ℝ (Fin n),
              TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                M y * TauCeti.talentiDilMode 2 y) +
            ∑ i : Fin n, c i * ∫ y : EuclideanSpace ℝ (Fin n),
              TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
                M y * TauCeti.talentiTransMode 2 i y) := by
        rw [integral_add hi_dil hi_sum, integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_tr i]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- **Bianchi–Egnell linearized Yamabe kernel classification (`n ≥ 3`)**:
an element `φ ∈ D^{1,2}_0(ℝⁿ)` satisfies the weak linearized Yamabe equation around
`TauCeti.talentiProfile 2` if and only if it belongs to the `(n + 1)`-dimensional span of
`talentiDilModeD1p0 n hn` and `talentiTransModeD1p0 n hn i` (`i : Fin n`). -/
theorem isLinearizedTalentiKernel_iff_mem_span (n : ℕ) (hn : 3 ≤ n)
    (φ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    IsLinearizedTalentiKernel hn φ ↔
      φ ∈ Submodule.span ℝ
        ({talentiDilModeD1p0 n hn} ∪ Set.range (talentiTransModeD1p0 n hn)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hdil_ker : IsLinearizedTalentiKernel hn (talentiDilModeD1p0 n hn) := fun v ↦ by
    rw [talentiDilModeD1p0_linearized_eq n hn v]; congr 1
    exact integral_congr_ae ((sobolevEmbeddingL_talentiDilModeD1p0_ae n hn).mono fun y hy ↦ by
      dsimp only; rw [hy])
  have htr_ker (i : Fin n) : IsLinearizedTalentiKernel hn (talentiTransModeD1p0 n hn i) :=
    fun v ↦ by
      rw [talentiTransModeD1p0_linearized_eq n hn i v]; congr 1
      exact integral_congr_ae ((sobolevEmbeddingL_talentiTransModeD1p0_ae n hn i).mono fun y hy ↦ by
        dsimp only; rw [hy])
  constructor
  · intro hφ
    have hamp_orth_φ := amplitude_orth_of_isLinearizedTalentiKernel hn hφ
    let d₀ : ℝ := ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
      TauCeti.talentiDilMode 2 y ^ 2
    let d : Fin n → ℝ := fun i ↦ ∫ y : E, TauCeti.talentiProfile 2 y ^
      (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.talentiTransMode 2 i y ^ 2
    have hd₀ : 0 < d₀ := integral_talentiProfile_rpow_sub_two_mul_dil_sq_pos n hn
    have hd (i : Fin n) : 0 < d i := integral_talentiProfile_rpow_sub_two_mul_trans_sq_pos n hn i
    let c₀ : ℝ := (∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
      TauCeti.talentiDilMode 2 y * (TauCeti.D1p0.sobolevEmbeddingL
        (sobolevConjugate_two_inv_add_finrank_inv hn) φ : E → ℝ) y) / d₀
    let c : Fin n → ℝ := fun i ↦ (∫ y : E, TauCeti.talentiProfile 2 y ^
      (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.talentiTransMode 2 i y *
      (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) φ :
        E → ℝ) y) / d i
    let z : TauCeti.D1p0 (volume : Measure E) ⊤ 2 :=
      c₀ • talentiDilModeD1p0 n hn + ∑ i : Fin n, c i • talentiTransModeD1p0 n hn i
    have hz_mem : z ∈ Submodule.span ℝ
        ({talentiDilModeD1p0 n hn} ∪ Set.range (talentiTransModeD1p0 n hn)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ (c i) (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
    have hz_ker : IsLinearizedTalentiKernel hn z := isLinearizedTalentiKernel_add
      (isLinearizedTalentiKernel_smul c₀ hdil_ker)
      (Finset.sum_induction (fun i ↦ c i • talentiTransModeD1p0 n hn i)
        (IsLinearizedTalentiKernel hn) (fun _ _ ↦ isLinearizedTalentiKernel_add)
        (isLinearizedTalentiKernel_zero hn)
        fun i _ ↦ isLinearizedTalentiKernel_smul (c i) (htr_ker i))
    have horth_amp : ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiAmpMode 2 y * (TauCeti.D1p0.sobolevEmbeddingL
          (sobolevConjugate_two_inv_add_finrank_inv hn) (φ - z) : E → ℝ) y = 0 := by
      dsimp only [z]; simp_rw [TauCeti.talentiAmpMode_def]
      rw [weighted_pair_sub_tangent_lincomb hn φ c₀ c (TauCeti.memLp_talentiProfile one_lt_two hpn)]
      have hV_pow (g : E → ℝ) (y : E) : TauCeti.talentiProfile 2 y ^
            (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.talentiProfile 2 y * g y =
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) * g y := by
        rw [← Real.rpow_add_one (TauCeti.talentiProfile_pos one_lt_two hpn y).ne']; congr 2; ring
      simp_rw [hV_pow, TauCeti.integral_talentiProfile_rpow_mul_talentiDilMode one_lt_two hpn,
        TauCeti.integral_talentiProfile_rpow_mul_talentiTransMode 2, hamp_orth_φ]; simp
    have horth_dil : ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiDilMode 2 y * (TauCeti.D1p0.sobolevEmbeddingL
          (sobolevConjugate_two_inv_add_finrank_inv hn) (φ - z) : E → ℝ) y = 0 := by
      dsimp only [z]; rw [weighted_pair_sub_tangent_lincomb hn φ c₀ c (memLp_talentiDilMode_two hn)]
      simp_rw [integral_talentiProfile_rpow_sub_two_mul_dil_trans_eq_zero n, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [show ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
          TauCeti.talentiDilMode 2 y * TauCeti.talentiDilMode 2 y = d₀ from
        integral_congr_ae (ae_of_all _ fun y ↦ by ring)]
      dsimp only [c₀]; rw [div_mul_cancel₀ _ hd₀.ne', sub_self]
    have horth_tr (j : Fin n) : ∫ y : E, TauCeti.talentiProfile 2 y ^
          (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.talentiTransMode 2 j y *
        (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) (φ - z) :
          E → ℝ) y = 0 := by
      dsimp only [z]
      rw [weighted_pair_sub_tangent_lincomb hn φ c₀ c (memLp_talentiTransMode_two hn j),
        show ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            TauCeti.talentiTransMode 2 j y * TauCeti.talentiDilMode 2 y = 0 from
          (integral_congr_ae (ae_of_all _ fun y ↦ by ring)).trans
            (integral_talentiProfile_rpow_sub_two_mul_dil_trans_eq_zero n j), mul_zero, zero_add]
      have hsum : ∑ i : Fin n, c i * ∫ y : E, TauCeti.talentiProfile 2 y ^
          (TauCeti.sobolevConjugate n 2 - 2) * TauCeti.talentiTransMode 2 j y *
          TauCeti.talentiTransMode 2 i y = c j * d j := by
        rw [Finset.sum_eq_single j]
        · congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
        · intro i _ hij
          rw [integral_talentiProfile_rpow_sub_two_mul_trans_trans_eq_zero hij.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsum]; dsimp only [c]; rw [div_mul_cancel₀ _ (hd j).ne', sub_self]
    have hw0 := eq_zero_of_isLinearizedTalentiKernel_orth hn
      (isLinearizedTalentiKernel_sub hφ hz_ker) horth_amp horth_dil horth_tr
    rwa [sub_eq_zero.mp hw0]
  · intro hmem
    refine Submodule.span_induction ?_ (isLinearizedTalentiKernel_zero hn)
      (fun _ _ _ _ hx hy ↦ isLinearizedTalentiKernel_add hx hy)
      (fun c _ _ hx ↦ isLinearizedTalentiKernel_smul c hx) hmem
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hdil_ker
    · exact htr_ker i

end KernelClassification

end Sobolev
