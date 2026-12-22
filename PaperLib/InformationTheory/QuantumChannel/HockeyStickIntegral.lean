module

public import PaperLib.InformationTheory.QuantumChannel.HilbertSchmidt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Frenkel Hockey–Stick Integral Formula for Positive Definite Matrices

Continuity of the Hockey–Stick divergence in the threshold parameter and Frenkel's improper
Hockey–Stick integral representation of quantum relative entropy for positive definite equal-trace
matrices, proved under standard Lean axioms via Sylvester inertia, Fubini-Tonelli, and dominated
convergence.

## Main declarations

- `Matrix.continuous_hockeyStick`: continuity of `s ↦ Matrix.hockeyStick s A B` for Hermitian
  matrices.
- `Matrix.PosDef.lintegral_hockeyStick_eq`: Lebesgue integral of the weighted Hockey–Stick
  divergence equals `ENNReal.ofReal (RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace)`.
- `Matrix.PosDef.relativeEntropy_eq_lintegral_hockeyStick`: Frenkel's Hockey–Stick integral
  representation in `EReal` for equal-trace positive definite matrices.
- `Matrix.PosDef.relativeEntropy_eq_lintegral_hockeyStick_fin_two`: non-vacuity witness on
  diagonal `Fin 2` positive definite density matrices.

## References

* Paula Belzig, Li Gao, Graeme Smith, Peixue Wu, *Reverse-Type Data Processing Inequality*,
  arXiv:2411.19890 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Internal Helpers: Sylvester Inertia, 1D Integrals, and Ray Asymptotics -/

private lemma smul_le_smul_of_le {k : Type*} {X Y : Matrix k k ℂ}
    (hXY : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) : c • X ≤ c • Y := by
  have h := (Matrix.le_iff.mp hXY).smul hc; rwa [smul_sub, ← Matrix.le_iff] at h

private lemma smul_le_smul_of_posSemidef {k : Type*} {X : Matrix k k ℂ}
    (hX : X.PosSemidef) {a b : ℝ} (hab : a ≤ b) : a • X ≤ b • X := by
  rw [Matrix.le_iff, ← sub_smul]; exact hX.smul (sub_nonneg.mpr hab)

private lemma IsHermitian.spectral_conj {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) :
    let U : Matrix k k ℂ := ↑hM.eigenvectorUnitary; let e : k → ℝ := hM.eigenvalues
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ M = U * diagonal (fun i ↦ (e i : ℂ)) * Uᴴ ∧
      Uᴴ * M * U = diagonal (fun i ↦ (e i : ℂ)) := by
  intro U e
  have h1 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have h3 : M = U * diagonal (fun i ↦ (e i : ℂ)) * Uᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.spectral_theorem
  refine ⟨h1, h2, h3, ?_⟩
  calc Uᴴ * M * U = (Uᴴ * U) * diagonal (fun i ↦ (e i : ℂ)) * (Uᴴ * U) := by
        conv_lhs => enter [1, 2]; rw [h3]
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (e i : ℂ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]

private lemma card_pos_le_of_conj_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    {d₁ d₂ : k → ℝ} {S : Matrix k k ℂ}
    (hS : Sᴴ * diagonal (fun i ↦ (d₁ i : ℂ)) * S = diagonal (fun j ↦ (d₂ j : ℂ))) :
    (Finset.univ.filter fun j ↦ 0 < d₂ j).card ≤ (Finset.univ.filter fun i ↦ 0 < d₁ i).card := by
  let P₁ := {i : k // 0 < d₁ i}; let P₂ := {j : k // 0 < d₂ j}
  let ext₂ : (P₂ → ℂ) →ₗ[ℂ] (k → ℂ) :=
    { toFun := fun x j ↦ if hj : 0 < d₂ j then x ⟨j, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; by_cases hj : 0 < d₂ j <;> simp [hj]
      map_smul' := fun c x ↦ by ext j; by_cases hj : 0 < d₂ j <;> simp [hj] }
  let res₁ : (k → ℂ) →ₗ[ℂ] (P₁ → ℂ) := ⟨⟨fun y i ↦ y i.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hinj : Function.Injective (res₁.comp (S.mulVecLin.comp ext₂)) := by
    rw [injective_iff_map_eq_zero]; intro x hx; set v : k → ℂ := ext₂ x; set w : k → ℂ := S *ᵥ v
    have hquad : star v ⬝ᵥ (diagonal (fun j ↦ (d₂ j : ℂ)) *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun i ↦ (d₁ i : ℂ)) *ᵥ w) := by
      rw [← hS]; simp only [w, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
    have hre (d : k → ℝ) (u : k → ℂ) :
        Complex.re (star u ⬝ᵥ (diagonal (fun i ↦ (d i : ℂ)) *ᵥ u)) = ∑ i : k, d i * ‖u i‖ ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (star (u i)), mul_assoc, Complex.star_def, Complex.conj_mul']
      norm_cast
    have h_eq : ∑ j : k, d₂ j * ‖v j‖ ^ 2 = ∑ i : k, d₁ i * ‖w i‖ ^ 2 := by
      simpa only [hre] using congrArg Complex.re hquad
    have h_rhs : ∑ i : k, d₁ i * ‖w i‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      by_cases hi : 0 < d₁ i
      · simp [show w i = 0 from congrFun hx ⟨i, hi⟩]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)
    have h_nn : ∀ j ∈ (Finset.univ : Finset k), 0 ≤ d₂ j * ‖v j‖ ^ 2 := fun j _ ↦ by
      by_cases hj : 0 < d₂ j <;> [exact mul_nonneg hj.le (sq_nonneg _); simp [v, ext₂, hj]]
    have h_z := (Finset.sum_eq_zero_iff_of_nonneg h_nn).mp
      (le_antisymm (h_eq.trans_le h_rhs) (Finset.sum_nonneg h_nn))
    ext ⟨j, hj⟩; simpa [v, ext₂, hj, hj.ne'] using h_z j (Finset.mem_univ j)
  simpa [P₁, P₂, Module.finrank_pi, Fintype.card_subtype] using
    LinearMap.finrank_le_finrank_of_injective hinj

private lemma card_pos_eq_of_conj_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    {d₁ d₂ : k → ℝ} (U : (Matrix k k ℂ)ˣ)
    (hU : (U : Matrix k k ℂ)ᴴ * diagonal (fun i ↦ (d₁ i : ℂ)) * (U : Matrix k k ℂ) =
      diagonal (fun j ↦ (d₂ j : ℂ))) :
    (Finset.univ.filter fun i ↦ 0 < d₁ i).card = (Finset.univ.filter fun j ↦ 0 < d₂ j).card := by
  refine le_antisymm (card_pos_le_of_conj_diagonal (S := (↑U⁻¹ : Matrix k k ℂ)) ?_)
    (card_pos_le_of_conj_diagonal hU)
  have h1 : ((↑U⁻¹ : Matrix k k ℂ))ᴴ * (U : Matrix k k ℂ)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  rw [← hU]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((↑U⁻¹ : Matrix k k ℂ))ᴴ, h1, Matrix.one_mul, Units.mul_inv,
    Matrix.mul_one]

private def posCount {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k k ℂ) : ℝ :=
  by classical exact
    if hM : M.IsHermitian then ∑ i : k, if 0 < hM.eigenvalues i then (1 : ℝ) else 0 else 0

private lemma posCount_of_isHermitian {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) :
    posCount M = ∑ i : k, if 0 < hM.eigenvalues i then (1 : ℝ) else 0 := by
  simp only [posCount, hM, ↓reduceDIte]

private lemma posCount_eq_sum_of_conj_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) {d : k → ℝ} (U : (Matrix k k ℂ)ˣ)
    (hU : (U : Matrix k k ℂ)ᴴ * M * (U : Matrix k k ℂ) = diagonal (fun j ↦ (d j : ℂ))) :
    posCount M = ∑ j : k, if 0 < d j then (1 : ℝ) else 0 := by
  classical
  obtain ⟨hUU1, hUU2, hM_spec, -⟩ := hM.spectral_conj
  set U₀ : Matrix k k ℂ := ↑hM.eigenvectorUnitary
  let V : (Matrix k k ℂ)ˣ := ⟨U₀, U₀ᴴ, hUU2, hUU1⟩; let W : (Matrix k k ℂ)ˣ := V⁻¹ * U
  have hW : (W : Matrix k k ℂ)ᴴ * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) *
      (W : Matrix k k ℂ) = diagonal (fun j ↦ (d j : ℂ)) := by
    calc (W : Matrix k k ℂ)ᴴ * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * (W : Matrix k k ℂ)
        = (U : Matrix k k ℂ)ᴴ * (U₀ * diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * U₀ᴴ) *
            (U : Matrix k k ℂ) := by
          simp only [W, Units.val_mul, show (↑V⁻¹ : Matrix k k ℂ) = U₀ᴴ from rfl,
            conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (d j : ℂ)) := by rw [← hM_spec, hU]
  rw [posCount_of_isHermitian hM]; simp only [Finset.sum_boole]
  exact_mod_cast card_pos_eq_of_conj_diagonal W hW

private lemma measurable_posCount_pencil {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Measurable fun p : ℝ × ℝ ↦ posCount (A + p.1 • 1 - p.2 • B) := by
  classical
  set M : ℝ × ℝ → Matrix k k ℂ := fun p ↦ A + p.1 • 1 - p.2 • B
  have hMH (p : ℝ × ℝ) : (M p).IsHermitian :=
    (hA.add (isHermitian_one.smul (IsSelfAdjoint.all p.1))).sub (hB.smul (IsSelfAdjoint.all p.2))
  have hMc : Continuous M := (continuous_const.add (continuous_fst.smul continuous_const)).sub
    (continuous_snd.smul continuous_const)
  let ramp : ℕ → ℝ → ℝ := fun n x ↦ min (max (((n : ℝ) + 1) * x) 0) 1
  have hfn_cont (n : ℕ) : Continuous fun p : ℝ × ℝ ↦ RCLike.re (cfc (ramp n) (M p)).trace :=
    RCLike.continuous_re.comp <| (traceLinearMap k ℂ ℂ).continuous_of_finiteDimensional.comp <|
      (TauCeti.continuousOn_matrix_cfc
        (((continuous_const.mul continuous_id).max continuous_const).min continuous_const)
        ).comp_continuous hMc hMH
  refine measurable_of_tendsto_metrizable (fun n ↦ (hfn_cont n).measurable)
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have htr_n (n : ℕ) : RCLike.re (cfc (ramp n) (M p)).trace =
      ∑ i : k, ramp n ((hMH p).eigenvalues i) := by
    rw [(hMH p).trace_cfc, RCLike.re_eq_complex_re, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  rw [posCount_of_isHermitian (hMH p)]; simp_rw [htr_n]; refine tendsto_finsetSum _ fun i _ ↦ ?_
  set x := (hMH p).eigenvalues i
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil x⁻¹)] with n hn
    have hceil : x⁻¹ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have h1 : 1 ≤ ((n : ℝ) + 1) * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : x⁻¹ ≤ (n : ℝ) + 1) hx.le
      rwa [inv_mul_cancel₀ hx.ne'] at this
    dsimp only [ramp]; rw [max_eq_left (by linarith : 0 ≤ ((n : ℝ) + 1) * x), min_eq_right h1]
  · simp only [hx, ↓reduceIte]; refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [ramp]; rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (not_lt.mp hx)), min_eq_left zero_le_one]

private lemma integral_finsetSum_interval {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_finsetSum s fun i hi ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf i hi)

private lemma integral_boole_pos_add (lam : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ ↦ if 0 < lam + r then (1 : ℝ) else 0) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, (if 0 < lam + r then (1 : ℝ) else 0) = max (lam + R) 0 - max lam 0 := by
  by_cases h1 : 0 ≤ lam
  · have eq1 : EqOn (fun _ ↦ (1 : ℝ)) (fun r ↦ if 0 < lam + r then (1 : ℝ) else 0)
        (Set.uIoc 0 R) := fun r hr ↦ by
      rw [Set.uIoc_of_le hR] at hr
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hr.1]) h).symm
    refine ⟨(intervalIntegrable_const (μ := volume)).congr eq1, ?_⟩
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hr ↦ (eq1 hr).symm)]
    simp [max_eq_left h1, max_eq_left (by linarith : 0 ≤ lam + R)]
  · push Not at h1; by_cases h2 : lam + R ≤ 0
    · have eq0 : EqOn (fun _ ↦ (0 : ℝ)) (fun r ↦ if 0 < lam + r then (1 : ℝ) else 0)
          (Set.uIoc 0 R) := fun r hr ↦ by
        rw [Set.uIoc_of_le hR] at hr; exact (ite_eq_right_iff.mpr fun _ ↦ by linarith [hr.2]).symm
      refine ⟨(intervalIntegrable_const (μ := volume)).congr eq0, ?_⟩
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hr ↦ (eq0 hr).symm)]
      simp [max_eq_right h1.le, max_eq_right h2]
    · push Not at h2
      have eq1 : EqOn (fun _ ↦ (0 : ℝ)) (fun r ↦ if 0 < lam + r then (1 : ℝ) else 0)
          (Set.uIoc 0 (-lam)) := fun r hr ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hr
        exact (ite_eq_right_iff.mpr fun _ ↦ by linarith [hr.2]).symm
      have eq2 : EqOn (fun _ ↦ (1 : ℝ)) (fun r ↦ if 0 < lam + r then (1 : ℝ) else 0)
          (Set.uIoc (-lam) R) := fun r hr ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hr
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hr.1]) h).symm
      have hm1 := (intervalIntegrable_const (μ := volume)).congr eq1
      have hm2 := (intervalIntegrable_const (μ := volume)).congr eq2
      refine ⟨hm1.trans hm2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm2,
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hr ↦ (eq1 hr).symm),
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hr ↦ (eq2 hr).symm)]
      simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul,
        mul_one, zero_add, max_eq_left h2.le, max_eq_right h1.le]; ring

private lemma integral_boole_lt_div {a b mu : ℝ} (ha : 0 < a) (hamu : a ≤ mu) (hmub : mu ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ (if u < mu then (1 : ℝ) else 0) / u) volume a b ∧
      ∫ u in a..b, (if u < mu then (1 : ℝ) else 0) / u = Real.log mu - Real.log a := by
  have hae1 : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc a mu →
      (if u < mu then (1 : ℝ) else 0) / u = u⁻¹ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton mu)] with u hne hu
    rw [Set.uIoc_of_le hamu] at hu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hu.2 hne) h, one_div]
  have eq2 : EqOn (fun _ ↦ (0 : ℝ)) (fun u ↦ (if u < mu then (1 : ℝ) else 0) / u)
      (Set.uIoc mu b) := fun u hu ↦ by
    rw [Set.uIoc_of_le hmub] at hu; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.1.le), zero_div]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (if u < mu then (1 : ℝ) else 0) / u) volume a mu :=
    ((continuousOn_inv₀.mono fun u hu ↦ by
      rw [Set.uIcc_of_le hamu] at hu; exact ne_of_gt (by linarith [hu.1])).intervalIntegrable
      ).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ h hu ↦ (h hu).symm))
  have h2 := (intervalIntegrable_const (μ := volume)).congr eq2
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr_ae hae1,
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hu ↦ (eq2 hu).symm),
    integral_inv_of_pos ha (lt_of_lt_of_le ha hamu), intervalIntegral.integral_zero, add_zero,
    Real.log_div (lt_of_lt_of_le ha hamu).ne' ha.ne']

private lemma integral_log_add {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ ↦ Real.log (lam + r)) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, Real.log (lam + r) =
        (lam + R) * Real.log (lam + R) - lam * Real.log lam - R := by
  let F : ℝ → ℝ := fun r ↦ (lam + r) * Real.log (lam + r) - (lam + r)
  have hF : ∀ r ∈ Set.uIcc 0 R, HasDerivAt F (Real.log (lam + r)) r := fun r hr ↦ by
    rw [Set.uIcc_of_le hR] at hr; have hpos : 0 < lam + r := by linarith [hr.1]
    have hd : HasDerivAt (fun x : ℝ ↦ lam + x) 1 r := by simpa using (hasDerivAt_id r).const_add lam
    convert (hd.mul (hd.log hpos.ne')).sub hd using 1; field_simp [hpos.ne']; ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ Real.log (lam + r)) volume 0 R :=
    (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun r hr ↦ by
      rw [Set.uIcc_of_le hR] at hr; change lam + r ≠ 0; linarith [hr.1]).intervalIntegrable
  exact ⟨hint, by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; simp [F]; ring⟩

private lemma integral_comp_inv_div_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ s in (1 : ℝ)..a⁻¹, g s / s ^ 2 = ∫ u in a..1, g u⁻¹ := by
  have ha_inv : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  let f : ℝ → ℝ := fun u ↦ g (max u (a / 2))⁻¹
  have hf : Continuous f := hg.comp <| (continuous_id'.max continuous_const).inv₀ fun u ↦
    ne_of_gt (lt_of_lt_of_le (half_pos ha0) (le_max_right _ _))
  let G : ℝ → ℝ := fun x ↦ ∫ u in a..x, f u; let H : ℝ → ℝ := fun s ↦ -G s⁻¹
  have hG (x : ℝ) : HasDerivAt G (f x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable a x)
      (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt).hasDerivAt
  have hH : ∀ s ∈ Set.uIcc 1 a⁻¹, HasDerivAt H (f s⁻¹ / s ^ 2) s := fun s hs ↦ by
    rw [Set.uIcc_of_le ha_inv] at hs; have hs0 : (s : ℝ) ≠ 0 := by linarith [hs.1]
    have hd : HasDerivAt H (-(f s⁻¹ * -(s ^ 2)⁻¹)) s :=
      ((hG s⁻¹).comp s (hasDerivAt_inv hs0)).neg
    have heq : -(f s⁻¹ * -(s ^ 2)⁻¹) = f s⁻¹ / s ^ 2 := by ring
    exact heq ▸ hd
  have hint : IntervalIntegrable (fun s : ℝ ↦ f s⁻¹ / s ^ 2) volume 1 a⁻¹ :=
    ((hf.continuousOn.comp (continuousOn_inv₀.mono fun s hs ↦ by
        rw [Set.uIcc_of_le ha_inv] at hs; exact ne_of_gt (by linarith [hs.1]))
      (mapsTo_univ _ _)).div (continuousOn_pow 2) fun s hs ↦ by
        rw [Set.uIcc_of_le ha_inv] at hs; exact pow_ne_zero 2 (ne_of_gt (by linarith [hs.1]))
      ).intervalIntegrable
  have hlhs : ∫ s in (1 : ℝ)..a⁻¹, g s / s ^ 2 = ∫ s in (1 : ℝ)..a⁻¹, f s⁻¹ / s ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ha_inv] at hs
      have hsa : a ≤ s⁻¹ := (le_inv_comm₀ ha0 (by linarith [hs.1])).mpr hs.2
      simp [f, max_eq_left (by linarith : a / 2 ≤ s⁻¹)]
  have hrhs : ∫ u in a..1, f u = ∫ u in a..1, g u⁻¹ := intervalIntegral.integral_congr fun u hu ↦ by
    rw [Set.uIcc_of_le ha1] at hu; simp [f, max_eq_left (by linarith [hu.1] : a / 2 ≤ u)]
  rw [hlhs, intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint]; simp [H, G, inv_inv, hrhs]

private lemma posSemidef_le_trace_add_one {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) : A ≤ (RCLike.re A.trace + 1) • 1 := by
  set c : ℝ := RCLike.re A.trace + 1
  have hsum : ∑ j : k, hA.1.eigenvalues j = RCLike.re A.trace := by
    simpa using congrArg RCLike.re hA.1.trace_eq_sum_eigenvalues.symm
  rw [Matrix.le_iff, ← cfc_id' ℝ A hA.1.isSelfAdjoint, ← cfc_one ℝ A hA.1.isSelfAdjoint,
    ← cfc_const_mul c _ A (A.finite_real_spectrum.continuousOn _),
    ← cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), ← Matrix.nonneg_iff_posSemidef]
  refine cfc_nonneg fun x hx ↦ ?_
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  have hi := Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  change 0 ≤ c * 1 - hA.1.eigenvalues i; linarith

private lemma tendsto_posPart_ray_sub {k : Type*} [Fintype k] [DecidableEq k]
    {K A : Matrix k k ℂ} (hK : K.IsHermitian) (hA : A.PosSemidef)
    (hK0 : ∀ i : k, hK.eigenvalues i ≠ 0) :
    let P : Matrix k k ℂ := cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) K
    Tendsto (fun R : ℝ ↦ RCLike.re (posPart (R • K + A)).trace - R * RCLike.re (posPart K).trace)
      atTop (𝓝 (RCLike.re (P * A).trace)) := by
  intro P; by_cases hne : Nonempty k
  · have : Nonempty k := hne
    let fP : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
    let fQ : ℝ → ℝ := fun x ↦ if 0 < x then 0 else 1
    set Q : Matrix k k ℂ := cfc fQ K
    have hcK (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ K) := K.finite_real_spectrum.continuousOn g
    have hP0 : P.PosSemidef := posSemidef_cfc_of_nonneg fun x _ ↦ by split_ifs <;> norm_num
    have hQ0 : Q.PosSemidef := posSemidef_cfc_of_nonneg fun x _ ↦ by
      dsimp only [fQ]; split_ifs <;> norm_num
    have hPH : P.IsHermitian := hP0.isHermitian; have hQH : Q.IsHermitian := hQ0.isHermitian
    have hP_le_one : P ≤ 1 := by
      rw [Matrix.le_iff, ← cfc_one ℝ K hK.isSelfAdjoint, show P = cfc fP K from rfl,
        ← cfc_sub _ _ K (hcK _) (hcK _), ← Matrix.nonneg_iff_posSemidef]
      exact cfc_nonneg fun x _ ↦ by change 0 ≤ (1 : ℝ) - fP x; dsimp [fP]; split_ifs <;> norm_num
    have hPQ_sum : P + Q = 1 := by
      rw [show P = cfc fP K from rfl, show Q = cfc fQ K from rfl,
        ← cfc_add K fP fQ (hcK _) (hcK _), ← cfc_one ℝ K hK.isSelfAdjoint]
      exact cfc_congr fun x _ ↦ by dsimp [fP, fQ]; split_ifs <;> norm_num
    have hPP : P * P = P := by
      rw [show P = cfc fP K from rfl, ← cfc_mul fP fP K (hcK _) (hcK _)]
      exact cfc_congr fun x _ ↦ by dsimp [fP]; split_ifs <;> norm_num
    have hQQ : Q * Q = Q := by
      rw [show Q = cfc fQ K from rfl, ← cfc_mul fQ fQ K (hcK _) (hcK _)]
      exact cfc_congr fun x _ ↦ by dsimp [fQ]; split_ifs <;> norm_num
    have hPK : P * K = posPart K := by
      rw [show P = cfc fP K from rfl, posPart_def]
      conv_lhs => enter [2]; rw [← cfc_id' ℝ K hK.isSelfAdjoint]
      rw [← cfc_mul fP (fun x : ℝ ↦ x) K (hcK _) (hcK _)]
      exact cfc_congr fun x _ ↦ by
        dsimp [fP]; split_ifs with hx <;>
          [simp [max_eq_left hx.le]; simp [max_eq_right (not_lt.mp hx)]]
    set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : k ↦ |hK.eigenvalues i|)
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hK0 i)
    have hQ_le_negK : δ • Q ≤ posPart (-K) := by
      have h1 : -K = cfc (fun x : ℝ ↦ -x) K := by
        rw [cfc_neg (fun x : ℝ ↦ x) K, cfc_id' ℝ K hK.isSelfAdjoint]
      rw [Matrix.le_iff, posPart_def, h1,
        ← cfc_comp' (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ -x) K (by fun_prop) (by fun_prop)
          hK.isSelfAdjoint, show Q = cfc fQ K from rfl, ← cfc_const_mul δ fQ K (hcK _),
        ← cfc_sub _ _ K (hcK _) (hcK _), ← Matrix.nonneg_iff_posSemidef]
      refine cfc_nonneg fun x hx ↦ ?_
      rw [hK.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
      have hi : δ ≤ |hK.eigenvalues i| := Finset.inf'_le _ (Finset.mem_univ i)
      dsimp [fQ]; split_ifs with hpos
      · simp [mul_zero]
      · have hle := not_lt.mp hpos; rw [abs_of_nonpos hle] at hi
        simp [mul_one, max_eq_left (neg_nonneg.mpr hle), hi]
    set c : ℝ := RCLike.re A.trace + 1
    have hQAQ_le : Q * A * Q ≤ c • Q := by
      have h := (Matrix.le_iff.mp (posSemidef_le_trace_add_one hA)).mul_mul_conjTranspose_same Q
      rwa [hQH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hQQ, ← Matrix.le_iff] at h
    have htr_PAP : (P * A * P).trace = (P * A).trace := by rw [Matrix.trace_mul_cycle P A P, hPP]
    have hPAP_nn : 0 ≤ RCLike.re (P * A).trace := by
      rw [← htr_PAP]
      exact (RCLike.le_iff_re_im.mp
        (by simpa [hPH.eq] using hA.mul_mul_conjTranspose_same P : (P * A * P).PosSemidef
          ).trace_nonneg).1
    have hlow (R : ℝ) : RCLike.re (P * A).trace ≤
        RCLike.re (posPart (R • K + A)).trace - R * RCLike.re (posPart K).trace := by
      have h1 := ((hK.smul (IsSelfAdjoint.all R)).add hA.1).re_trace_mul_le_trace_posPart hP0
        hP_le_one
      rw [Matrix.mul_add, Matrix.mul_smul, hPK, trace_add, trace_smul, map_add,
        Complex.real_smul] at h1
      simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at h1 ⊢; linarith [h1]
    have hup {r R : ℝ} (hr : 0 < r) (hR0 : 0 ≤ R) (hR : (1 + r⁻¹ ^ 2) * c ≤ R * δ) :
        RCLike.re (posPart (R • K + A)).trace - R * RCLike.re (posPart K).trace ≤
          RCLike.re (P * A).trace + r ^ 2 * RCLike.re (P * A).trace := by
      have hcs : A ≤ (1 + r ^ 2) • (P * A * P) + (1 + r⁻¹ ^ 2) • (Q * A * Q) := by
        rw [Matrix.le_iff]
        have hpsd := hA.mul_mul_conjTranspose_same (r • P - r⁻¹ • Q)
        rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hPH.eq, hQH.eq,
          star_trivial, star_trivial] at hpsd
        have halg : (1 + r ^ 2) • (P * A * P) + (1 + r⁻¹ ^ 2) • (Q * A * Q) - A =
            (r • P - r⁻¹ • Q) * A * (r • P - r⁻¹ • Q) := by
          conv_lhs => enter [2]; rw [show A = (P + Q) * A * (P + Q) by
            rw [hPQ_sum, one_mul, mul_one]]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, add_smul, smul_sub, smul_smul, sq,
            mul_inv_cancel₀ hr.ne', inv_mul_cancel₀ hr.ne', one_smul]; abel
        rwa [halg]
      have hQ_bound : (1 + r⁻¹ ^ 2) • (Q * A * Q) ≤ R • posPart (-K) := by
        have h1 : (1 + r⁻¹ ^ 2) • (Q * A * Q) ≤ ((1 + r⁻¹ ^ 2) * c) • Q := by
          simpa [smul_smul] using smul_le_smul_of_le hQAQ_le (by positivity)
        have h2 : (R * δ) • Q ≤ R • posPart (-K) := by
          simpa [smul_smul] using smul_le_smul_of_le hQ_le_negK hR0
        exact h1.trans ((smul_le_smul_of_posSemidef hQ0 hR).trans h2)
      set W : Matrix k k ℂ := R • posPart K + (1 + r ^ 2) • (P * A * P)
      have hW_psd : W.PosSemidef := ((posPart_posSemidef K).smul hR0).add
        ((by simpa [hPH.eq] using hA.mul_mul_conjTranspose_same P :
          (P * A * P).PosSemidef).smul (by positivity))
      have hRK_le_W : R • K + A ≤ W := by
        rw [show R • K = R • posPart K - R • posPart (-K) by
          rw [← smul_sub, hK.posPart_sub_posPart_neg]]
        calc R • posPart K - R • posPart (-K) + A
            ≤ R • posPart K - R • posPart (-K) +
                ((1 + r ^ 2) • (P * A * P) + R • posPart (-K)) := by
              gcongr; exact hcs.trans (by gcongr)
          _ = W := by simp only [W]; abel
      have htr_le := ((hK.smul (IsSelfAdjoint.all R)).add hA.1).re_trace_posPart_le_of_le_posSemidef
        hW_psd hRK_le_W
      simp only [W, trace_add, trace_smul, htr_PAP, map_add, Complex.real_smul,
        RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at htr_le ⊢; linarith
    rw [Metric.tendsto_atTop]; intro ε hε
    set r : ℝ := Real.sqrt (ε / (2 * (RCLike.re (P * A).trace + 1)))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 * RCLike.re (P * A).trace < ε := by
      rw [Real.sq_sqrt (by positivity)]
      have : ε / (2 * (RCLike.re (P * A).trace + 1)) * RCLike.re (P * A).trace ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    refine ⟨max 0 ((1 + r⁻¹ ^ 2) * c / δ), fun R hR ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlow R))]
    linarith [hup hr_pos (le_trans (le_max_left _ _) hR)
      ((div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hR))]
  · rw [not_nonempty_iff] at hne; have : IsEmpty k := hne
    exact tendsto_const_nhds.congr fun R ↦ by simp

/-! ### Internal Helpers: Positive-Definite Hockey–Stick Integral -/

private lemma integral_posCount_shift_eq_hockeyStick_sub {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (u : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ ↦ posCount (A + r • 1 - u • B)) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, posCount (A + r • 1 - u • B) =
        hockeyStick u (A + R • 1) B - hockeyStick u A B := by
  set H : Matrix k k ℂ := A - u • B
  have hH : H.IsHermitian := hA.sub (hB.smul (IsSelfAdjoint.all u))
  obtain ⟨hUU1, hUU2, -, hH_spec⟩ := hH.spectral_conj
  set U₀ : Matrix k k ℂ := ↑hH.eigenvectorUnitary; let U : (Matrix k k ℂ)ˣ := ⟨U₀, U₀ᴴ, hUU2, hUU1⟩
  have hcnt (r : ℝ) : posCount (A + r • 1 - u • B) =
      ∑ i : k, if 0 < hH.eigenvalues i + r then (1 : ℝ) else 0 := by
    rw [show A + r • 1 - u • B = H + r • 1 by simp only [H]; abel]
    refine posCount_eq_sum_of_conj_diagonal (hH.add (isHermitian_one.smul (IsSelfAdjoint.all r)))
      U ?_
    change U₀ᴴ * (H + r • 1) * U₀ = _
    rw [Matrix.mul_add, Matrix.add_mul, hH_spec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU1]
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij, Complex.real_smul]
  have hhs (r : ℝ) : hockeyStick u (A + r • 1) B = ∑ i : k, max (hH.eigenvalues i + r) 0 := by
    have hlin : A + r • 1 - u • B = cfc (fun x : ℝ ↦ x + r) H := by
      calc A + r • 1 - u • B = H + r • 1 := by simp only [H, add_sub_right_comm]
        _ = cfc (fun x : ℝ ↦ x) H + cfc (fun _ : ℝ ↦ r) H := by
            rw [cfc_id' ℝ H hH.isSelfAdjoint, cfc_const r H hH.isSelfAdjoint,
              Algebra.algebraMap_eq_smul_one]
        _ = cfc (fun x : ℝ ↦ x + r) H :=
            (cfc_add H (fun x : ℝ ↦ x) (fun _ ↦ r) (by fun_prop) (by fun_prop)).symm
    rw [hockeyStick_def, hlin, posPart_def, ← cfc_comp' (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ x + r) H
      (by fun_prop) (by fun_prop) hH.isSelfAdjoint, hH.trace_cfc, RCLike.re_eq_complex_re,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  have hhs0 : hockeyStick u A B = ∑ i : k, max (hH.eigenvalues i) 0 := by simpa using hhs 0
  have hint : IntervalIntegrable (fun r : ℝ ↦ posCount (A + r • 1 - u • B)) volume 0 R :=
    (IntervalIntegrable.sum Finset.univ fun i _ ↦
      (integral_boole_pos_add (hH.eigenvalues i) hR).1).congr
      fun r _ ↦ by simp [hcnt r, Finset.sum_apply]
  refine ⟨hint, ?_⟩; simp_rw [hcnt]
  rw [integral_finsetSum_interval Finset.univ hR fun i _ ↦ (integral_boole_pos_add _ hR).1]
  simp_rw [(integral_boole_pos_add _ hR).2, Finset.sum_sub_distrib, ← hhs R, ← hhs0]

private lemma integral_posCount_diff_eq_sum_log {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef) {r a b : ℝ} (hr : 0 ≤ r) (ha0 : 0 < a)
    (hab : a ≤ b) (haA : a • B ≤ A) (haB : a • B ≤ B)
    (hbA : A + r • 1 ≤ b • B) (hbB : B + r • 1 ≤ b • B) :
    ∫ u in a..b, (posCount (A + r • 1 - u • B) - posCount (B + r • 1 - u • B)) / u =
      ∑ i : k, (Real.log (hA.1.eigenvalues i + r) - Real.log (hB.1.eigenvalues i + r)) := by
  obtain ⟨hUB1, hUB2, hB_spec, -⟩ := hB.1.spectral_conj
  set UB : Matrix k k ℂ := ↑hB.1.eigenvectorUnitary; set eb : k → ℝ := hB.1.eigenvalues
  set S_inv : Matrix k k ℂ := UB * diagonal (fun i ↦ (((eb i).sqrt)⁻¹ : ℂ)) * UBᴴ
  set S : Matrix k k ℂ := UB * diagonal (fun i ↦ ((eb i).sqrt : ℂ)) * UBᴴ
  have hS_H : S_invᴴ = S_inv := by
    simp only [S_inv, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j <;> simp [diagonal, hij, eq_comm]
  have hSS1 : S_inv * S = 1 := by
    simp only [S_inv, S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have hd : (diagonal fun i : k ↦ (((eb i).sqrt : ℂ)⁻¹ * ((eb i).sqrt : ℂ))) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      exact inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne')
    rw [hd, Matrix.one_mul, hUB2]
  have hSS2 : S * S_inv = 1 := by
    simp only [S, S_inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    have hd : (diagonal fun i : k ↦ (((eb i).sqrt : ℂ) * ((eb i).sqrt : ℂ)⁻¹)) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      exact mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne')
    rw [hd, Matrix.one_mul, hUB2]
  have hSB : S_inv * B * S_inv = 1 := by
    calc S_inv * B * S_inv
        = UB * (diagonal (fun i ↦ (((eb i).sqrt : ℂ)⁻¹)) * diagonal (fun i ↦ (eb i : ℂ)) *
            diagonal (fun i ↦ (((eb i).sqrt : ℂ)⁻¹))) * UBᴴ := by
          conv_lhs => enter [1, 2]; rw [hB_spec]
          simp only [S_inv, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul, ← Matrix.mul_assoc UBᴴ UB, hUB1,
            Matrix.one_mul]
      _ = 1 := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          have hd : (diagonal fun i : k ↦
              (((eb i).sqrt : ℂ)⁻¹ * (eb i : ℂ) * ((eb i).sqrt : ℂ)⁻¹)) = 1 := by
            rw [← diagonal_one]; congr 1; ext i; have hbi := hB.eigenvalues_pos i
            have hsq : ((eb i).sqrt : ℂ) * ((eb i).sqrt : ℂ) = (eb i : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt hbi.le
            have hne : ((eb i).sqrt : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hbi).ne'
            rw [← hsq]; field_simp [hne]
          rw [hd, Matrix.mul_one, hUB2]
  have eval_shift (X : Matrix k k ℂ) (hX : X.PosDef) (haX : a • B ≤ X) (hbX : X + r • 1 ≤ b • B) :
      IntervalIntegrable (fun u : ℝ ↦ posCount (X + r • 1 - u • B) / u) volume a b ∧
        ∫ u in a..b, posCount (X + r • 1 - u • B) / u =
          ∑ i : k, (Real.log (hX.1.eigenvalues i + r) - Real.log (eb i) - Real.log a) := by
    set P : Matrix k k ℂ := X + r • 1
    have hP : P.PosDef := hX.add_posSemidef (PosSemidef.one.smul hr)
    set C : Matrix k k ℂ := S_inv * P * S_inv
    have hS_inj : Function.Injective S_inv.mulVec := fun v w hvw ↦ by
      have := congrArg (S *ᵥ ·) hvw
      rwa [mulVec_mulVec, mulVec_mulVec, hSS2, one_mulVec, one_mulVec] at this
    have hC : C.PosDef := by simpa [C, hS_H] using hP.conjTranspose_mul_mul_same hS_inj
    have haP : a • B ≤ P :=
      haX.trans (by rw [Matrix.le_iff]; simpa [P] using PosSemidef.one.smul hr)
    have hC_bounds (j : k) : a ≤ hC.1.eigenvalues j ∧ hC.1.eigenvalues j ≤ b := by
      set vj : k → ℂ := (hC.1.eigenvectorBasis j).ofLp
      have hvj_norm : star vj ⬝ᵥ vj = 1 := by
        have h1 := orthonormal_iff_ite.mp hC.1.eigenvectorBasis.orthonormal j j
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1; simpa [vj] using h1
      have hvj_eig : C *ᵥ vj = (hC.1.eigenvalues j : ℂ) • vj := by
        simpa [vj, Complex.real_smul] using hC.1.mulVec_eigenvectorBasis j
      have hlow_psd : (C - a • 1).PosSemidef := by
        have h := (Matrix.le_iff.mp haP).mul_mul_conjTranspose_same S_inv
        rwa [hS_H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSB] at h
      have hhi_psd : (b • 1 - C).PosSemidef := by
        have h := (Matrix.le_iff.mp hbX).mul_mul_conjTranspose_same S_inv
        rwa [hS_H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSB] at h
      have h1 := (RCLike.le_iff_re_im.mp (hlow_psd.dotProduct_mulVec_nonneg vj)).1
      have h2 := (RCLike.le_iff_re_im.mp (hhi_psd.dotProduct_mulVec_nonneg vj)).1
      simp only [sub_mulVec, smul_mulVec, one_mulVec, hvj_eig, dotProduct_sub, dotProduct_smul,
        hvj_norm, Complex.real_smul, smul_eq_mul, mul_one, RCLike.re_eq_complex_re, Complex.zero_re,
        Complex.sub_re, Complex.ofReal_re] at h1 h2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hUC1, hUC2, -, hC_spec⟩ := hC.1.spectral_conj
    set UC : Matrix k k ℂ := ↑hC.1.eigenvectorUnitary
    let U_tot : (Matrix k k ℂ)ˣ := ⟨S_inv, S, hSS1, hSS2⟩ * ⟨UC, UCᴴ, hUC2, hUC1⟩
    have hcnt (u : ℝ) : posCount (P - u • B) =
        ∑ j : k, if u < hC.1.eigenvalues j then (1 : ℝ) else 0 := by
      have h := posCount_eq_sum_of_conj_diagonal (hP.1.sub (hB.1.smul (IsSelfAdjoint.all u)))
        U_tot (d := fun j ↦ hC.1.eigenvalues j - u) ?_
      · simp_rw [sub_pos] at h; exact h
      · change (S_inv * UC)ᴴ * (P - u • B) * (S_inv * UC) = _
        rw [conjTranspose_mul, hS_H, show UCᴴ * S_inv * (P - u • B) * (S_inv * UC) =
          UCᴴ * (S_inv * (P - u • B) * S_inv) * UC by simp only [Matrix.mul_assoc],
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSB,
          Matrix.mul_sub, Matrix.sub_mul, hC_spec, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUC1]
        ext i j; by_cases hij : i = j <;> simp [diagonal, hij, Complex.real_smul]
    have hsum_div (u : ℝ) : posCount (P - u • B) / u =
        ∑ j : k, (if u < hC.1.eigenvalues j then (1 : ℝ) else 0) / u := by
      rw [hcnt u, Finset.sum_div]
    have hint_j (j : k) := (integral_boole_lt_div ha0 (hC_bounds j).1 (hC_bounds j).2).1
    have hint_P : IntervalIntegrable (fun u : ℝ ↦ posCount (P - u • B) / u) volume a b :=
      (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_j j).congr fun _ _ ↦ by
        simp [hsum_div, Finset.sum_apply]
    have hdet_eq : (∏ j : k, hC.1.eigenvalues j) * (∏ i : k, eb i) =
        ∏ i : k, (hX.1.eigenvalues i + r) := by
      obtain ⟨-, hUX2, hX_spec, -⟩ := hX.1.spectral_conj
      set UX : Matrix k k ℂ := ↑hX.1.eigenvectorUnitary; set ex : k → ℝ := hX.1.eigenvalues
      have hP_spec : P = UX * diagonal (fun i ↦ ((ex i + r : ℝ) : ℂ)) * UXᴴ := by
        have hr_spec : (r • 1 : Matrix k k ℂ) = UX * diagonal (fun _ ↦ (r : ℂ)) * UXᴴ := by
          rw [show diagonal (fun _ : k ↦ (r : ℂ)) = r • 1 by
            ext i j; by_cases hij : i = j <;> simp [diagonal, hij, Complex.real_smul],
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUX2]
        calc P = UX * diagonal (fun i ↦ (ex i : ℂ)) * UXᴴ +
              UX * diagonal (fun _ ↦ (r : ℂ)) * UXᴴ := by
                change X + r • 1 = _; rw [← hX_spec, ← hr_spec]
          _ = UX * diagonal (fun i ↦ ((ex i + r : ℝ) : ℂ)) * UXᴴ := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2
              ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
      have hP_det : P.det = ∏ i : k, ((ex i + r : ℝ) : ℂ) := by
        rw [hP_spec, det_mul, det_mul, mul_right_comm, ← det_mul, hUX2, det_one, one_mul,
          det_diagonal]
      have hCB_det : C.det * B.det = P.det := by
        have h1 : (S_inv * B * S_inv).det = 1 := by rw [hSB, det_one]
        simp only [C, det_mul] at h1 ⊢; linear_combination P.det * h1
      rw [hC.1.det_eq_prod_eigenvalues, hB.1.det_eq_prod_eigenvalues, hP_det] at hCB_det
      exact Complex.ofReal_injective (by simpa [eb, ex] using hCB_det)
    have hlog_sum : ∑ j : k, Real.log (hC.1.eigenvalues j) =
        ∑ i : k, Real.log (hX.1.eigenvalues i + r) - ∑ i : k, Real.log (eb i) := by
      have h := congrArg Real.log hdet_eq
      rw [Real.log_mul (Finset.prod_pos fun j _ ↦ hC.eigenvalues_pos j).ne'
          (Finset.prod_pos fun i _ ↦ hB.eigenvalues_pos i).ne',
        Real.log_prod fun j _ ↦ (hC.eigenvalues_pos j).ne',
        Real.log_prod fun i _ ↦ (hB.eigenvalues_pos i).ne',
        Real.log_prod fun i _ ↦ (by linarith [hX.eigenvalues_pos i] :
          hX.1.eigenvalues i + r ≠ 0)] at h
      linarith
    refine ⟨hint_P, ?_⟩; simp_rw [hsum_div]
    rw [integral_finsetSum_interval Finset.univ hab fun j _ ↦ hint_j j,
      Finset.sum_congr rfl fun j _ ↦ (integral_boole_lt_div ha0 (hC_bounds j).1 (hC_bounds j).2).2,
      Finset.sum_sub_distrib, hlog_sum, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
  obtain ⟨hintA, hvalA⟩ := eval_shift A hA haA hbA
  obtain ⟨hintB, hvalB⟩ := eval_shift B hB haB hbB
  rw [show (fun u : ℝ ↦ (posCount (A + r • 1 - u • B) - posCount (B + r • 1 - u • B)) / u) =
      fun u ↦ posCount (A + r • 1 - u • B) / u - posCount (B + r • 1 - u • B) / u by
        ext u; exact sub_div _ _ _,
    intervalIntegral.integral_sub hintA hintB, hvalA, hvalB, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_hockeyStick_pair {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Continuous fun s : ℝ ↦ hockeyStick s A B := by
  have hc : Continuous fun s : ℝ ↦ A - s • B :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hH (s : ℝ) : (A - s • B).IsHermitian := hA.sub (hB.smul (IsSelfAdjoint.all s))
  simpa only [hockeyStick_def, posPart_def, Function.comp_def, traceLinearMap_apply] using
    RCLike.continuous_re.comp <| (traceLinearMap k ℂ ℂ).continuous_of_finiteDimensional.comp <|
      (TauCeti.continuousOn_matrix_cfc (continuous_id'.max continuous_const)).comp_continuous hc hH

private lemma continuousOn_hockeyStick_integrand {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ContinuousOn (fun s : ℝ ↦ hockeyStick s A B / s + hockeyStick s B A / s ^ 2) (Set.Ioi 1) :=
  (((continuous_hockeyStick_pair hA hB).continuousOn.div (continuousOn_id' _) fun _ hs ↦
      by linarith [hs.out]).add
    ((continuous_hockeyStick_pair hB hA).continuousOn.div (continuousOn_pow 2) fun _ hs ↦
      pow_ne_zero 2 (by linarith [hs.out])))

private lemma hockeyStick_eq_zero_of_le_smul {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) {s : ℝ} (hle : A ≤ s • B) :
    hockeyStick s A B = 0 := by
  rw [hockeyStick_def, (hA.sub (hB.1.smul (IsSelfAdjoint.all s))).posPart_eq_zero_of_neg_posSemidef
    (by simpa using Matrix.le_iff.mp hle)]; simp

private lemma PosDef.inf_eigenvalues_smul_one_le {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {B : Matrix k k ℂ} (hB : B.PosDef) :
    (Finset.univ.inf' Finset.univ_nonempty hB.1.eigenvalues) • 1 ≤ B := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.1.eigenvalues
  rw [Matrix.le_iff, ← cfc_id' ℝ B hB.1.isSelfAdjoint, ← cfc_one ℝ B hB.1.isSelfAdjoint,
    ← cfc_const_mul m _ B (B.finite_real_spectrum.continuousOn _),
    ← cfc_sub _ _ B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _), ← Matrix.nonneg_iff_posSemidef]
  refine cfc_nonneg fun x hx ↦ ?_
  rw [hB.1.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  change 0 ≤ hB.1.eigenvalues i - m * 1
  linarith [Finset.inf'_le hB.1.eigenvalues (Finset.mem_univ i)]

private lemma re_trace_cfc_mul_eq_sum {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℂ} (hB : B.IsHermitian) (X : Matrix k k ℂ) (f : ℝ → ℝ) :
    RCLike.re (cfc f B * X).trace = ∑ i : k, f (hB.eigenvalues i) *
      RCLike.re (((↑hB.eigenvectorUnitary : Matrix k k ℂ)ᴴ * X *
        (↑hB.eigenvectorUnitary : Matrix k k ℂ)) i i) := by
  set U : Matrix k k ℂ := ↑hB.eigenvectorUnitary; rw [hB.cfc_eq f, IsHermitian.cfc]
  have hcyc : (((Unitary.conjStarAlgAut ℂ (Matrix k k ℂ)) hB.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues))) * X).trace =
        (diagonal (fun i ↦ (f (hB.eigenvalues i) : ℂ)) * (Uᴴ * X * U)).trace := by
    dsimp only [U]; simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Function.comp_def, Matrix.mul_assoc]; rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]; rfl
  rw [hcyc, Matrix.trace]
  simp only [RCLike.re_eq_complex_re, Complex.re_sum, diag_apply, diagonal_mul,
    Complex.re_ofReal_mul]

private lemma PosDef.relativeEntropy_eq_lintegral_hockeyStick_both
    {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (htr : A.trace = B.trace) :
    ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (hockeyStick s A B / s + hockeyStick s B A / s ^ 2) =
      ENNReal.ofReal (RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace) := by
  by_cases hne : Nonempty k
  · have : Nonempty k := hne
    set ea : k → ℝ := hA.1.eigenvalues; set eb : k → ℝ := hB.1.eigenvalues
    set b_min : ℝ := Finset.univ.inf' Finset.univ_nonempty eb
    set a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ea
    have hb_min : 0 < b_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hB.eigenvalues_pos i
    have ha_min : 0 < a_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i
    set c : ℝ := RCLike.re B.trace + 1
    have htrB_nn : 0 ≤ RCLike.re B.trace := (RCLike.le_iff_re_im.mp hB.posSemidef.trace_nonneg).1
    have hc_pos : 1 ≤ c := by linarith
    set a₀ : ℝ := min (1 / (2 * c)) (min a_min b_min / (2 * c))
    have ha₀_pos : 0 < a₀ := lt_min (by positivity) (by positivity)
    have ha₀_c : a₀ * c ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * c)) (min a_min b_min / (2 * c)))
        (by positivity : 0 ≤ c)
      field_simp [show c ≠ 0 by positivity] at this; linarith
    have ha₀_lt1 : a₀ < 1 := by nlinarith
    have ha₀_B_c : a₀ • B ≤ (a₀ * c) • 1 := by
      simpa [smul_smul, c] using smul_le_smul_of_le (posSemidef_le_trace_add_one hB.posSemidef)
        ha₀_pos.le
    have ha₀_B_le_min : a₀ • B ≤ (min a_min b_min) • 1 := by
      refine ha₀_B_c.trans (smul_le_smul_of_posSemidef PosSemidef.one ?_)
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * c)) (min a_min b_min / (2 * c)))
        (by positivity : 0 ≤ c)
      field_simp [show c ≠ 0 by positivity] at this; linarith [lt_min ha_min hb_min]
    have ha₀A : a₀ • B ≤ A := ha₀_B_le_min.trans <|
      (smul_le_smul_of_posSemidef PosSemidef.one (min_le_left _ _)).trans
        hA.inf_eigenvalues_smul_one_le
    have ha₀B : a₀ • B ≤ B := ha₀_B_le_min.trans <|
      (smul_le_smul_of_posSemidef PosSemidef.one (min_le_right _ _)).trans
        hB.inf_eigenvalues_smul_one_le
    have ha₀1 : a₀ • B ≤ 1 := ha₀_B_c.trans <| by
      simpa using smul_le_smul_of_posSemidef (X := (1 : Matrix k k ℂ)) PosSemidef.one
        (by linarith : a₀ * c ≤ 1)
    have ha₀_lt_inv (i : k) : a₀ < (eb i)⁻¹ := by
      have hsum : ∑ j : k, eb j = RCLike.re B.trace := by
        simpa [eb] using congrArg RCLike.re hB.1.trace_eq_sum_eigenvalues.symm
      have hbi_le : eb i < c := by
        linarith [Finset.single_le_sum (fun j _ ↦ hB.posSemidef.eigenvalues_nonneg j)
          (Finset.mem_univ i)]
      rw [inv_eq_one_div, lt_div_iff₀ (hB.eigenvalues_pos i)]; nlinarith
    set w₁ : ℝ := max ((2 * c + 2) / b_min + 2) (a₀⁻¹ + 2)
    have hw₁_gt_inv : a₀⁻¹ < w₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hw₁_gt1 : 1 < w₁ := by linarith [(one_le_inv₀ ha₀_pos).mpr ha₀_lt1.le]
    have ha₀_lt_w₁ : a₀ < w₁ := lt_trans ha₀_lt1 hw₁_gt1
    have hinv_lt_w₁ (i : k) : (eb i)⁻¹ < w₁ := by
      have h1 : (eb i)⁻¹ ≤ b_min⁻¹ := inv_anti₀ hb_min (Finset.inf'_le _ (Finset.mem_univ i))
      have h2 : b_min⁻¹ ≤ (2 * c + 2) / b_min := by
        rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hb_min.le
      exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hX1_le {X : Matrix k k ℂ} (hX : X.PosSemidef) (htrX : X.trace = B.trace) :
        X + 1 ≤ w₁ • B := by
      have h1 : X + 1 ≤ (c + 1) • 1 := by
        rw [add_smul, one_smul]; gcongr
        simpa [htrX, c] using posSemidef_le_trace_add_one hX
      have hw : c + 1 ≤ w₁ * b_min := by
        have hw_div : (2 * c + 2) / b_min ≤ w₁ :=
          (by linarith : (2 * c + 2) / b_min ≤ (2 * c + 2) / b_min + 2).trans (le_max_left _ _)
        have hmul := (div_le_iff₀ hb_min).mp hw_div
        linarith
      have hbw : (w₁ * b_min) • (1 : Matrix k k ℂ) ≤ w₁ • B := by
        simpa [smul_smul, b_min] using smul_le_smul_of_le hB.inf_eigenvalues_smul_one_le
          (by linarith : 0 ≤ w₁)
      exact h1.trans ((smul_le_smul_of_posSemidef PosSemidef.one hw).trans hbw)
    have hA1_le : A + 1 ≤ w₁ • B := hX1_le hA.posSemidef htr
    have hB1_le : B + 1 ≤ w₁ • B := hX1_le hB.posSemidef rfl
    have hA_le_w₁ : A ≤ w₁ • B :=
      (by rw [Matrix.le_iff]; simpa using PosSemidef.one : A ≤ A + 1).trans hA1_le
    have hB_le_a₀_inv : B ≤ a₀⁻¹ • A := by
      simpa [smul_smul, inv_mul_cancel₀ ha₀_pos.ne'] using
        smul_le_smul_of_le ha₀A (inv_pos.mpr ha₀_pos).le
    set f_hs : ℝ → ℝ := fun s ↦ hockeyStick s A B / s + hockeyStick s B A / s ^ 2
    set d_hs : ℝ → ℝ := fun u ↦ (hockeyStick u A B - hockeyStick u B B) / u
    set J₀ : ℝ := ∫ u in a₀..w₁, d_hs u
    have hf_hs_nn {s : ℝ} (hs : 1 ≤ s) : 0 ≤ f_hs s :=
      add_nonneg (div_nonneg (hockeyStick_nonneg s A B) (by linarith))
        (div_nonneg (hockeyStick_nonneg s B A) (by positivity))
    have hf_hs_zero {s : ℝ} (hs : w₁ ≤ s) : f_hs s = 0 := by
      have h1 := hockeyStick_eq_zero_of_le_smul hA.1 hB.posSemidef
        (hA_le_w₁.trans (smul_le_smul_of_posSemidef hB.posSemidef hs))
      have h2 := hockeyStick_eq_zero_of_le_smul hB.1 hA.posSemidef
        (hB_le_a₀_inv.trans (smul_le_smul_of_posSemidef hA.posSemidef (hw₁_gt_inv.le.trans hs)))
      simp [f_hs, h1, h2]
    have hI_eq_J₀ : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (f_hs s) = ENNReal.ofReal J₀ := by
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ hockeyStick s A B / s) volume 1 w₁ :=
        ((continuous_hockeyStick_pair hA.1 hB.1).continuousOn.div (continuousOn_id' _) fun s hs ↦ by
          rw [Set.uIcc_of_le hw₁_gt1.le] at hs; linarith [hs.1]).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ hockeyStick s B A / s ^ 2) volume 1 w₁ :=
        ((continuous_hockeyStick_pair hB.1 hA.1).continuousOn.div (continuousOn_pow 2) fun s hs ↦ by
          rw [Set.uIcc_of_le hw₁_gt1.le] at hs; exact pow_ne_zero 2 (by linarith [hs.1])
          ).intervalIntegrable
      have hint_Ioc : IntegrableOn f_hs (Set.Ioc 1 w₁) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hw₁_gt1.le).mp (hint1.add hint2)
      have hl_split : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (f_hs s) =
          ∫⁻ s in Set.Ioc 1 w₁, ENNReal.ofReal (f_hs s) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hw₁_gt1.le, lintegral_union measurableSet_Ioi
          (Set.disjoint_left.mpr fun s (hs1 : s ∈ Set.Ioc 1 w₁) (hs2 : s ∈ Set.Ioi w₁) ↦
            hs2.not_ge hs1.2)]
        rw [(setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          simp [hf_hs_zero (le_of_lt hs)]).trans lintegral_zero, add_zero]
      rw [hl_split, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc ((ae_restrict_iff'
          measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs ↦ hf_hs_nn hs.1.le)),
        ← intervalIntegral.integral_of_le hw₁_gt1.le]
      have hp1 : ∫ s in (1 : ℝ)..w₁, hockeyStick s A B / s = ∫ u in (1 : ℝ)..w₁, d_hs u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hw₁_gt1.le] at hu
          simp [d_hs, hockeyStick_self_of_one_le hu.1 hB.posSemidef]
      have ha₀_inv_le : 1 ≤ a₀⁻¹ := (one_le_inv₀ ha₀_pos).mpr ha₀_lt1.le
      have hp2 : ∫ s in (1 : ℝ)..w₁, hockeyStick s B A / s ^ 2 = ∫ u in a₀..1, d_hs u := by
        have h2a := hint2.mono_set (Set.uIcc_subset_uIcc_left (by
          rw [Set.uIcc_of_le hw₁_gt1.le]; exact ⟨ha₀_inv_le, hw₁_gt_inv.le⟩))
        have h2b := hint2.mono_set (Set.uIcc_subset_uIcc_right (by
          rw [Set.uIcc_of_le hw₁_gt1.le]; exact ⟨ha₀_inv_le, hw₁_gt_inv.le⟩))
        rw [← intervalIntegral.integral_add_adjacent_intervals h2a h2b]
        have hzero2 : ∫ s in a₀⁻¹..w₁, hockeyStick s B A / s ^ 2 = 0 :=
          (intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le hw₁_gt_inv.le] at hs
            simp [hockeyStick_eq_zero_of_le_smul hB.1 hA.posSemidef
              (hB_le_a₀_inv.trans (smul_le_smul_of_posSemidef hA.posSemidef hs.1))]).trans
            intervalIntegral.integral_zero
        rw [hzero2, add_zero, integral_comp_inv_div_sq ha₀_pos ha₀_lt1.le
          (continuous_hockeyStick_pair hB.1 hA.1)]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ha₀_lt1.le] at hu; have hu_pos : 0 < u := lt_of_lt_of_le ha₀_pos hu.1
        have hsmul : B - u⁻¹ • A = u⁻¹ • (-(A - u • B)) := by
          simp only [neg_sub, smul_sub, smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul]
        have hHu : (A - u • B).IsHermitian := hA.1.sub (hB.1.smul (IsSelfAdjoint.all u))
        have hsub_tr : RCLike.re (posPart (-(A - u • B))).trace =
            hockeyStick u A B - hockeyStick u B B := by
          have h1 := congrArg (fun M ↦ RCLike.re M.trace) hHu.posPart_sub_posPart_neg
          have hBu : (B - u • B).PosSemidef := by
            rw [show B - u • B = (1 - u) • B by rw [sub_smul, one_smul]]
            exact hB.posSemidef.smul (sub_nonneg.mpr hu.2)
          have hBB : hockeyStick u B B = RCLike.re (A - u • B).trace := by
            rw [hockeyStick_def, hBu.posPart_eq, trace_sub, trace_smul, trace_sub, trace_smul, htr]
          simp only [trace_sub, map_sub] at h1 hBB; rw [hockeyStick_def, hBB]; linarith
        rw [hockeyStick_def, hsmul, posPart_smul_of_nonneg (inv_pos.mpr hu_pos).le, trace_smul,
          Complex.real_smul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
          ← RCLike.re_eq_complex_re, hsub_tr, inv_mul_eq_div]
      have hd_cont : ContinuousOn d_hs (Set.Icc a₀ w₁) :=
        (((continuous_hockeyStick_pair hA.1 hB.1).sub
          (continuous_hockeyStick_pair hB.1 hB.1)).continuousOn.div (continuousOn_id' _) fun _ hu ↦
            by linarith [hu.1])
      exact congrArg ENNReal.ofReal <| by
        rw [show f_hs = fun s ↦ hockeyStick s A B / s + hockeyStick s B A / s ^ 2 from rfl,
          intervalIntegral.integral_add hint1 hint2, hp1, hp2, add_comm,
          intervalIntegral.integral_add_adjacent_intervals
            ((hd_cont.mono (Set.Icc_subset_Icc_right hw₁_gt1.le)).intervalIntegrable_of_Icc
              ha₀_lt1.le)
            ((hd_cont.mono (Set.Icc_subset_Icc_left ha₀_lt1.le)).intervalIntegrable_of_Icc
              hw₁_gt1.le)]
    set g : ℝ → ℝ → ℝ := fun R w ↦
      hockeyStick (R * w) (A + R • 1) B - hockeyStick (R * w) (B + R • 1) B
    have hfub (n : ℕ) : (∫ w in a₀..w₁, g ((n : ℝ) + 1) w / w) - J₀ =
        ∑ i : k, (((ea i + ((n : ℝ) + 1)) * Real.log (ea i + ((n : ℝ) + 1)) -
            (eb i + ((n : ℝ) + 1)) * Real.log (eb i + ((n : ℝ) + 1))) -
          ea i * Real.log (ea i) + eb i * Real.log (eb i)) := by
      set R : ℝ := (n : ℝ) + 1
      have hR1 : 1 ≤ R := by dsimp [R]; linarith
      have hR0 : 0 ≤ R := by linarith
      set bR : ℝ := R * w₁
      have hw₁_le_bR : w₁ ≤ bR := le_mul_of_one_le_left (by positivity) hR1
      have ha₀_le_bR : a₀ ≤ bR := ha₀_lt_w₁.le.trans hw₁_le_bR
      set μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 R)
      set μ₂ : Measure ℝ := volume.restrict (Set.Ioc a₀ bR)
      let F : ℝ → ℝ → ℝ := fun r u ↦
        (posCount (A + r • 1 - u • B) - posCount (B + r • 1 - u • B)) / u
      have hF_meas : Measurable (Function.uncurry F) :=
        ((measurable_posCount_pencil hA.1 hB.1).sub
          (measurable_posCount_pencil hB.1 hB.1)).div measurable_snd
      have hposCount_bdd (M : Matrix k k ℂ) : |posCount M| ≤ Fintype.card k := by
        by_cases hM : M.IsHermitian
        · rw [posCount_of_isHermitian hM, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> norm_num)]
          exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ ↦ by
            split_ifs <;> norm_num).trans_eq (by simp)
        · simp [posCount, hM]
      have : IsFiniteMeasure μ₁ :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure μ₂ :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
        refine Integrable.mono' (integrable_const ((2 * (Fintype.card k : ℝ)) / a₀))
          hF_meas.aestronglyMeasurable ?_
        rw [Measure.prod_restrict]
        refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
          (Eventually.of_forall fun p hp ↦ ?_)
        have hu_pos : 0 < p.2 := lt_trans ha₀_pos hp.2.1
        dsimp only [Function.uncurry, F]; rw [Real.norm_eq_abs, abs_div, abs_of_pos hu_pos]
        have hnum : |posCount (A + p.1 • 1 - p.2 • B) - posCount (B + p.1 • 1 - p.2 • B)| ≤
            2 * (Fintype.card k : ℝ) := by
          linarith [abs_sub (posCount (A + p.1 • 1 - p.2 • B)) (posCount (B + p.1 • 1 - p.2 • B)),
            hposCount_bdd (A + p.1 • 1 - p.2 • B), hposCount_bdd (B + p.1 • 1 - p.2 • B)]
        exact (div_le_div_of_nonneg_right hnum hu_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) ha₀_pos hp.2.1.le)
      have hXR {X : Matrix k k ℂ} (hX : X.PosSemidef) (hX1 : X + 1 ≤ w₁ • B) {r : ℝ}
          (hr : r ≤ R) : X + r • 1 ≤ bR • B := by
        have h1 : X + r • 1 ≤ R • (X + 1) := by
          rw [Matrix.le_iff, smul_add, show R • X + R • (1 : Matrix k k ℂ) - (X + r • 1) =
            (R - 1) • X + (R - r) • 1 by module]
          exact (hX.smul (by linarith)).add (PosSemidef.one.smul (by linarith))
        exact h1.trans (by simpa [smul_smul, bR] using smul_le_smul_of_le hX1 hR0)
      have hLHS : ∫ r, (∫ u, F r u ∂μ₂) ∂μ₁ =
          ∑ i : k, (((ea i + R) * Real.log (ea i + R) - (eb i + R) * Real.log (eb i + R)) -
            ea i * Real.log (ea i) + eb i * Real.log (eb i)) := by
        rw [← intervalIntegral.integral_of_le hR0]
        have hcongr : EqOn (fun r ↦ ∫ u, F r u ∂μ₂)
            (fun r ↦ ∑ i : k, (Real.log (ea i + r) - Real.log (eb i + r))) (Set.uIoc 0 R) :=
          fun r hr ↦ by
            rw [Set.uIoc_of_le hR0] at hr; dsimp only [μ₂]
            rw [← intervalIntegral.integral_of_le ha₀_le_bR]
            exact integral_posCount_diff_eq_sum_log hA hB hr.1.le ha₀_pos ha₀_le_bR ha₀A ha₀B
              (hXR hA.posSemidef hA1_le hr.2) (hXR hB.posSemidef hB1_le hr.2)
        rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
          integral_finsetSum_interval Finset.univ hR0 fun i _ ↦
            (integral_log_add (hA.eigenvalues_pos i) hR0).1.sub
              (integral_log_add (hB.eigenvalues_pos i) hR0).1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_sub (integral_log_add (hA.eigenvalues_pos i) hR0).1
          (integral_log_add (hB.eigenvalues_pos i) hR0).1,
          (integral_log_add (hA.eigenvalues_pos i) hR0).2,
          (integral_log_add (hB.eigenvalues_pos i) hR0).2]; ring
      have hRHS : ∫ u, (∫ r, F r u ∂μ₁) ∂μ₂ = (∫ w in a₀..w₁, g R w / w) - J₀ := by
        rw [← intervalIntegral.integral_of_le ha₀_le_bR]
        let g_bR : ℝ → ℝ := fun u ↦ (hockeyStick u (A + R • 1) B - hockeyStick u (B + R • 1) B) / u
        have hcongr : EqOn (fun u ↦ ∫ r, F r u ∂μ₁) (fun u ↦ g_bR u - d_hs u) (Set.uIoc a₀ bR) :=
          fun u _ ↦ by
            dsimp only [μ₁, F]
            obtain ⟨hint1, hval1⟩ := integral_posCount_shift_eq_hockeyStick_sub hA.1 hB.1 u hR0
            obtain ⟨hint2, hval2⟩ := integral_posCount_shift_eq_hockeyStick_sub hB.1 hB.1 u hR0
            rw [← intervalIntegral.integral_of_le hR0, intervalIntegral.integral_div,
              intervalIntegral.integral_sub hint1 hint2, hval1, hval2]
            dsimp only [g_bR, d_hs]; ring
        have hg_cont : ContinuousOn g_bR (Set.Icc a₀ bR) :=
          (((continuous_hockeyStick_pair (hA.1.add (isHermitian_one.smul (IsSelfAdjoint.all R)))
            hB.1).sub (continuous_hockeyStick_pair
              (hB.1.add (isHermitian_one.smul (IsSelfAdjoint.all R))) hB.1)).continuousOn.div
            (continuousOn_id' _) fun _ hu ↦ by linarith [hu.1])
        have hd_cont : ContinuousOn d_hs (Set.Icc a₀ bR) :=
          (((continuous_hockeyStick_pair hA.1 hB.1).sub
            (continuous_hockeyStick_pair hB.1 hB.1)).continuousOn.div (continuousOn_id' _)
              fun _ hu ↦ by linarith [hu.1])
        rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
          intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc ha₀_le_bR)
            (hd_cont.intervalIntegrable_of_Icc ha₀_le_bR)]
        have hJ_tail : ∫ u in a₀..bR, d_hs u = J₀ := by
          have hJ_zero : ∫ u in w₁..bR, d_hs u = 0 :=
            (intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hw₁_le_bR] at hu
              simp [d_hs, hockeyStick_eq_zero_of_le_smul hA.1 hB.posSemidef
                (hA_le_w₁.trans (smul_le_smul_of_posSemidef hB.posSemidef hu.1)),
                hockeyStick_self_of_one_le (hw₁_gt1.le.trans hu.1) hB.posSemidef]).trans
              intervalIntegral.integral_zero
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hd_cont.mono (Set.Icc_subset_Icc_right hw₁_le_bR)).intervalIntegrable_of_Icc
              ha₀_lt_w₁.le)
            ((hd_cont.mono (Set.Icc_subset_Icc_left ha₀_lt_w₁.le)).intervalIntegrable_of_Icc
              hw₁_le_bR), hJ_zero, add_zero]
        have hg_head : ∫ u in a₀..bR, g_bR u = ∫ w in a₀..w₁, g R w / w := by
          have ha₀_Ra₀ : a₀ ≤ R * a₀ := le_mul_of_one_le_left ha₀_pos.le hR1
          have hRa₀_bR : R * a₀ ≤ bR := mul_le_mul_of_nonneg_left ha₀_lt_w₁.le hR0
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont.mono (Set.Icc_subset_Icc_right hRa₀_bR)).intervalIntegrable_of_Icc ha₀_Ra₀)
            ((hg_cont.mono (Set.Icc_subset_Icc_left ha₀_Ra₀)).intervalIntegrable_of_Icc hRa₀_bR)]
          have h0 : ∫ u in a₀..(R * a₀), g_bR u = 0 :=
            (intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le ha₀_Ra₀] at hu
              have huB : u • B ≤ R • 1 := (smul_le_smul_of_posSemidef hB.posSemidef hu.2).trans
                (by simpa [smul_smul] using smul_le_smul_of_le ha₀1 hR0)
              have hpsdA : (A + R • 1 - u • B).PosSemidef := by
                rw [show A + R • 1 - u • B = A + (R • 1 - u • B) by abel]
                exact hA.posSemidef.add (Matrix.le_iff.mp huB)
              have hpsdB : (B + R • 1 - u • B).PosSemidef := by
                rw [show B + R • 1 - u • B = B + (R • 1 - u • B) by abel]
                exact hB.posSemidef.add (Matrix.le_iff.mp huB)
              simp [g_bR, hockeyStick_def, hpsdA.posPart_eq, hpsdB.posPart_eq, htr]).trans
              intervalIntegral.integral_zero
          rw [h0, zero_add]; dsimp only [bR]
          have hcongr_w (w : ℝ) : g R w / w = R * g_bR (R * w) := by
            dsimp only [g, g_bR]; field_simp [show R ≠ 0 by positivity]
          simp_rw [hcongr_w]
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left (f := g_bR) (show R ≠ 0 by positivity),
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [hg_head, hJ_tail]
      linarith [MeasureTheory.integral_integral_swap hF_int, hLHS, hRHS]
    let g_lim : ℝ → ℝ := fun w ↦
      RCLike.re (cfc (fun t : ℝ ↦ if 0 < 1 - w * t then (1 : ℝ) else 0) B * (A - B)).trace / w
    have htend_term1 : Tendsto (fun n : ℕ ↦ ∫ w in a₀..w₁, g ((n : ℝ) + 1) w / w) atTop
        (𝓝 (-RCLike.re ((A - B) * cfc Real.log B).trace)) := by
      set M_AB : ℝ := max (RCLike.re (posPart (A - B)).trace) (RCLike.re (posPart (B - A)).trace)
      have hM_nn : 0 ≤ M_AB := le_max_of_le_left
        (RCLike.le_iff_re_im.mp (posPart_posSemidef (A - B)).trace_nonneg).1
      have hg_bdd (R w : ℝ) : |g R w| ≤ M_AB := by
        set X := A + R • 1 - (R * w) • B; set Y := B + R • 1 - (R * w) • B
        have hX : X.IsHermitian := (hA.1.add (isHermitian_one.smul (IsSelfAdjoint.all R))).sub
          (hB.1.smul (IsSelfAdjoint.all (R * w)))
        have hY : Y.IsHermitian := (hB.1.add (isHermitian_one.smul (IsSelfAdjoint.all R))).sub
          (hB.1.smul (IsSelfAdjoint.all (R * w)))
        have h1 := hY.re_trace_posPart_add_le (hA.1.sub hB.1)
        have h2 := hX.re_trace_posPart_add_le (hB.1.sub hA.1)
        rw [show Y + (A - B) = X by simp only [X, Y]; abel] at h1
        rw [show X + (B - A) = Y by simp only [X, Y]; abel] at h2
        have hg_eq : g R w = RCLike.re (posPart X).trace - RCLike.re (posPart Y).trace := by
          simp only [g, hockeyStick_def, X, Y]
        rw [hg_eq, abs_le]
        have hmx1 : RCLike.re (posPart (B - A)).trace ≤ M_AB := le_max_right _ _
        have hmx2 : RCLike.re (posPart (A - B)).trace ≤ M_AB := le_max_left _ _
        exact ⟨by linarith, by linarith⟩
      set μw : Measure ℝ := volume.restrict (Set.Ioc a₀ w₁)
      have : IsFiniteMeasure μw :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hmeas_n (n : ℕ) : AEStronglyMeasurable (fun w ↦ g ((n : ℝ) + 1) w / w) μw := by
        set R := (n : ℝ) + 1
        have hc1 : Continuous fun w : ℝ ↦ hockeyStick (R * w) (A + R • 1) B :=
          (continuous_hockeyStick_pair
            (hA.1.add (isHermitian_one.smul (IsSelfAdjoint.all R))) hB.1).comp
            (continuous_const.mul continuous_id)
        have hc2 : Continuous fun w : ℝ ↦ hockeyStick (R * w) (B + R • 1) B :=
          (continuous_hockeyStick_pair
            (hB.1.add (isHermitian_one.smul (IsSelfAdjoint.all R))) hB.1).comp
            (continuous_const.mul continuous_id)
        exact ((((hc1.sub hc2).continuousOn.div (continuousOn_id' _) fun _ hw ↦
          by linarith [hw.1]).mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
      have hdom (n : ℕ) : ∀ᵐ w ∂μw, ‖g ((n : ℝ) + 1) w / w‖ ≤ M_AB / a₀ :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw ↦ by
          have hw_pos : 0 < w := lt_trans ha₀_pos hw.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos]
          exact (div_le_div_of_nonneg_right (hg_bdd _ w) hw_pos.le).trans
            (div_le_div_of_nonneg_left hM_nn ha₀_pos hw.1.le))
      have hae_lim : ∀ᵐ w ∂μw, Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) w / w) atTop (𝓝 (g_lim w)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr
            ((Set.finite_range fun i : k ↦ (eb i)⁻¹).measure_zero volume))] with w hw_mem hw_nbad
        set K : Matrix k k ℂ := 1 - w • B
        have hK : K.IsHermitian := isHermitian_one.sub (hB.1.smul (IsSelfAdjoint.all w))
        have hK_cfc : K = cfc (fun t : ℝ ↦ 1 - w * t) B := by
          rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ w * t) B (by fun_prop) (by fun_prop),
            cfc_const 1 B hB.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul,
            cfc_const_mul w (fun t : ℝ ↦ t) B (by fun_prop), cfc_id' ℝ B hB.1.isSelfAdjoint]
        have hK0 (i : k) : hK.eigenvalues i ≠ 0 := fun hi0 ↦ by
          have hmem : (0 : ℝ) ∈ spectrum ℝ K := hi0 ▸ hK.eigenvalues_mem_spectrum_real i
          rw [hK_cfc, cfc_map_spectrum (fun t : ℝ ↦ 1 - w * t) B hB.1.isSelfAdjoint
            (by fun_prop)] at hmem
          obtain ⟨t, ht, h0⟩ := hmem; rw [hB.1.spectrum_real_eq_range_eigenvalues] at ht
          obtain ⟨j, rfl⟩ := ht
          dsimp only at h0
          exact hw_nbad ⟨j, (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm).symm⟩
        have hPK_eq : cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) K =
            cfc (fun t : ℝ ↦ if 0 < 1 - w * t then (1 : ℝ) else 0) B := by
          rw [hK_cfc, ← cfc_comp' (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0)
            (fun t : ℝ ↦ 1 - w * t) B ((B.finite_real_spectrum.image _).continuousOn _)
            (by fun_prop) hB.1.isSelfAdjoint]
        have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        have hdiff := (((tendsto_posPart_ray_sub hK hA.posSemidef hK0).comp hseq).sub
          ((tendsto_posPart_ray_sub hK hB.posSemidef hK0).comp hseq)).div_const w
        have hlim_eq : (RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) K * A).trace -
            RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) K * B).trace) / w =
            g_lim w := by rw [hPK_eq, ← map_sub, ← trace_sub, ← Matrix.mul_sub]
        refine (hlim_eq ▸ hdiff).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        have h1 : A + ((n : ℝ) + 1) • (1 : Matrix k k ℂ) - (((n : ℝ) + 1) * w) • B =
            ((n : ℝ) + 1) • K + A := by simp only [K, smul_sub, smul_smul]; abel
        have h2 : B + ((n : ℝ) + 1) • (1 : Matrix k k ℂ) - (((n : ℝ) + 1) * w) • B =
            ((n : ℝ) + 1) • K + B := by simp only [K, smul_sub, smul_smul]; abel
        simp only [g, hockeyStick_def, h1, h2]; ring
      have hdom_conv := MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ M_AB / a₀) hmeas_n (integrable_const _) hdom hae_lim
      dsimp only [μw] at hdom_conv
      simp_rw [← intervalIntegral.integral_of_le ha₀_lt_w₁.le] at hdom_conv
      have hval_lim : ∫ w in a₀..w₁, g_lim w = -RCLike.re ((A - B) * cfc Real.log B).trace := by
        set d : k → ℝ := fun i ↦ RCLike.re (((↑hB.1.eigenvectorUnitary : Matrix k k ℂ)ᴴ * (A - B) *
          (↑hB.1.eigenvectorUnitary : Matrix k k ℂ)) i i)
        have hsum_d : ∑ i : k, d i = 0 := by
          have h1 := re_trace_cfc_mul_eq_sum hB.1 (A - B) (1 : ℝ → ℝ)
          rw [cfc_one ℝ B hB.1.isSelfAdjoint, one_mul, trace_sub, htr, sub_self, map_zero] at h1
          simpa [d] using h1.symm
        have hcongr_w : EqOn g_lim
            (fun w ↦ ∑ i : k, d i * ((if w < (eb i)⁻¹ then (1 : ℝ) else 0) / w))
            (Set.uIoc a₀ w₁) := fun w hw ↦ by
          rw [Set.uIoc_of_le ha₀_lt_w₁.le] at hw; dsimp only [g_lim]
          rw [re_trace_cfc_mul_eq_sum hB.1 (A - B), Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiff : 0 < 1 - w * eb i ↔ w < (eb i)⁻¹ := by
            rw [sub_pos, ← lt_div_iff₀ (hB.eigenvalues_pos i), one_div]
          simp only [eb, hiff, d]; ring
        rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr_w),
          integral_finsetSum_interval Finset.univ ha₀_lt_w₁.le fun i _ ↦
            ((integral_boole_lt_div ha₀_pos (ha₀_lt_inv i).le (hinv_lt_w₁ i).le).1).const_mul (d i)]
        have heval : ∑ i : k, ∫ w in a₀..w₁, d i * ((if w < (eb i)⁻¹ then (1 : ℝ) else 0) / w) =
            ∑ i : k, d i * (-Real.log (eb i) - Real.log a₀) := Finset.sum_congr rfl fun i _ ↦ by
          rw [intervalIntegral.integral_const_mul,
            (integral_boole_lt_div ha₀_pos (ha₀_lt_inv i).le (hinv_lt_w₁ i).le).2, Real.log_inv]
        have hlogB :
            RCLike.re ((A - B) * cfc Real.log B).trace = ∑ i : k, d i * Real.log (eb i) := by
          rw [Matrix.trace_mul_comm (A - B), re_trace_cfc_mul_eq_sum hB.1 (A - B) Real.log]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hlin : ∑ i : k, d i * (-Real.log (eb i) - Real.log a₀) =
            -(∑ i : k, d i * Real.log (eb i)) - (∑ i : k, d i) * Real.log a₀ := by
          simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            ← Finset.sum_mul]
        rw [heval, hlin, hsum_d, zero_mul, sub_zero, hlogB]
      rwa [hval_lim] at hdom_conv
    have htend_rhs : Tendsto (fun n : ℕ ↦
        ∑ i : k, (((ea i + ((n : ℝ) + 1)) * Real.log (ea i + ((n : ℝ) + 1)) -
            (eb i + ((n : ℝ) + 1)) * Real.log (eb i + ((n : ℝ) + 1))) -
          ea i * Real.log (ea i) + eb i * Real.log (eb i))) atTop
        (𝓝 (-RCLike.re (A * cfc Real.log A).trace + RCLike.re (B * cfc Real.log B).trace)) := by
      have hsum_eig : ∑ i : k, ea i = ∑ i : k, eb i := by
        have h1 : ∑ i : k, ea i = RCLike.re A.trace := by
          simpa [ea] using congrArg RCLike.re hA.1.trace_eq_sum_eigenvalues.symm
        have h2 : ∑ i : k, eb i = RCLike.re B.trace := by
          simpa [eb] using congrArg RCLike.re hB.1.trace_eq_sum_eigenvalues.symm
        rw [h1, h2, htr]
      have h_one_lam (lam : ℝ) (_ : 0 < lam) :
          Tendsto (fun n : ℕ ↦ (lam + ((n : ℝ) + 1)) * Real.log (1 + lam * ((n : ℝ) + 1)⁻¹))
            atTop (𝓝 lam) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
            (Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity))
        have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + lam * x)) lam 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul lam).const_add 1).log (by norm_num)
        rw [hasDerivAt_iff_tendsto_slope] at hd
        have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.log (1 + lam * ((n : ℝ) + 1)⁻¹))
            atTop (𝓝 lam) :=
          (hd.comp hinv).congr fun n ↦ by
            dsimp only [Function.comp_apply]
            simp [slope_def_field, mul_comm]
        have hc : ContinuousAt (fun x : ℝ ↦ lam * Real.log (1 + lam * x)) 0 :=
          continuousAt_const.mul (ContinuousAt.log
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num))
        have ht2 : Tendsto (fun n : ℕ ↦ lam * Real.log (1 + lam * ((n : ℝ) + 1)⁻¹))
            atTop (𝓝 0) := by
          simpa [Function.comp_def] using hc.tendsto.comp (hinv.mono_right nhdsWithin_le_nhds)
        simpa [add_mul] using ht2.add ht1
      have htr_mlog (X : Matrix k k ℂ) (hX : X.PosDef) :
          ∑ i : k, hX.1.eigenvalues i * Real.log (hX.1.eigenvalues i) =
            RCLike.re (X * cfc Real.log X).trace := by
        have hmul : X * cfc Real.log X = cfc (fun x : ℝ ↦ x * Real.log x) X := by
          conv_lhs => enter [1]; rw [← cfc_id' ℝ X hX.1.isSelfAdjoint]
          rw [← cfc_mul (fun x : ℝ ↦ x) Real.log X (by fun_prop)
            (X.finite_real_spectrum.continuousOn _)]
        rw [hmul, hX.1.trace_cfc, RCLike.re_eq_complex_re, Complex.re_sum]
        exact (Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _).symm
      have hrew (n : ℕ) :
          ∑ i : k, (((ea i + ((n : ℝ) + 1)) * Real.log (ea i + ((n : ℝ) + 1)) -
              (eb i + ((n : ℝ) + 1)) * Real.log (eb i + ((n : ℝ) + 1))) -
            ea i * Real.log (ea i) + eb i * Real.log (eb i)) =
          (∑ i : k, ((ea i + ((n : ℝ) + 1)) * Real.log (1 + ea i * ((n : ℝ) + 1)⁻¹) -
              (eb i + ((n : ℝ) + 1)) * Real.log (1 + eb i * ((n : ℝ) + 1)⁻¹))) -
            RCLike.re (A * cfc Real.log A).trace + RCLike.re (B * cfc Real.log B).trace := by
        set R : ℝ := (n : ℝ) + 1; have hR_pos : 0 < R := by positivity
        have hsp (lam : ℝ) (hlam : 0 < lam) : (lam + R) * Real.log (lam + R) =
            (lam + R) * Real.log R + (lam + R) * Real.log (1 + lam * R⁻¹) := by
          rw [show lam + R = R * (1 + lam * R⁻¹) by field_simp [hR_pos.ne']; ring]
          conv_lhs => enter [2]; rw [Real.log_mul hR_pos.ne' (by positivity)]
          rw [← show lam + R = R * (1 + lam * R⁻¹) by field_simp [hR_pos.ne']; ring, mul_add]
        simp_rw [fun i ↦ hsp (ea i) (hA.eigenvalues_pos i),
          fun i ↦ hsp (eb i) (hB.eigenvalues_pos i)]
        have hcancel : ∑ i : k, ((ea i + R) * Real.log R - (eb i + R) * Real.log R) = 0 := by
          simp_rw [← sub_mul, ← Finset.sum_mul, add_sub_add_right_eq_sub, Finset.sum_sub_distrib,
            hsum_eig, sub_self, zero_mul]
        rw [← htr_mlog A hA, ← htr_mlog B hB, ← zero_add (∑ i : k, ((ea i + R) * _ - _)), ← hcancel]
        simp only [ea, eb, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hrew]
      have ht_sum : Tendsto (fun n : ℕ ↦
          ∑ i : k, ((ea i + ((n : ℝ) + 1)) * Real.log (1 + ea i * ((n : ℝ) + 1)⁻¹) -
            (eb i + ((n : ℝ) + 1)) * Real.log (1 + eb i * ((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ i : k, (ea i - eb i) by
          rw [Finset.sum_sub_distrib, hsum_eig, sub_self]]
        exact tendsto_finsetSum _ fun i _ ↦
          (h_one_lam _ (hA.eigenvalues_pos i)).sub (h_one_lam _ (hB.eigenvalues_pos i))
      simpa using (ht_sum.sub_const _).add_const _
    have hlim_eq := tendsto_nhds_unique (htend_term1.sub_const J₀)
      (htend_rhs.congr fun n ↦ (hfub n).symm)
    rw [hI_eq_J₀, show J₀ = RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace by
      simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, map_sub] at hlim_eq ⊢; linarith]
  · rw [not_nonempty_iff] at hne; have : IsEmpty k := hne
    rw [Subsingleton.elim A 0, Subsingleton.elim B 0]; simp [hockeyStick_def]


/-- Continuity of `s ↦ Matrix.hockeyStick s A B` for Hermitian matrices `A, B`. -/
theorem continuous_hockeyStick {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Continuous fun s : ℝ ↦ hockeyStick s A B :=
  continuous_hockeyStick_pair hA hB

/-- Lebesgue integral form of Frenkel's Hockey–Stick representation for positive definite matrices
`A, B : Matrix k k ℂ` of equal trace. -/
theorem PosDef.lintegral_hockeyStick_eq
    {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (htr : A.trace = B.trace) :
    ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (hockeyStick s A B / s + hockeyStick s B A / s ^ 2) =
      ENNReal.ofReal (RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace) :=
  hA.relativeEntropy_eq_lintegral_hockeyStick_both hB htr

/-- **Frenkel's Hockey–Stick Integral Representation (Positive Definite Case)**: for any equal-trace
positive definite matrices `A, B : Matrix k k ℂ`, Umegaki quantum relative entropy equals the
improper Lebesgue integral of the weighted Hockey–Stick divergences over `(1, ∞)`. -/
theorem PosDef.relativeEntropy_eq_lintegral_hockeyStick
    {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (htr : A.trace = B.trace) :
    relativeEntropy A B =
      ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (hockeyStick s A B / s + hockeyStick s B A / s ^ 2)) := by
  have hnn : (0 : EReal) ≤ relativeEntropy A B :=
    hA.posSemidef.relativeEntropy_nonneg hB.posSemidef htr
  rw [relativeEntropy_of_posDef hB] at hnn ⊢
  have hreal : 0 ≤ RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace := by
    rwa [← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
  rw [hA.lintegral_hockeyStick_eq hB htr, EReal.coe_ennreal_ofReal, max_eq_left hreal]

/-- Non-vacuity witness on `Fin 2`: Frenkel's Hockey–Stick integral formula on diagonal positive
definite qubit density matrices `diag(2/3, 1/3)` and `I₂ / 2`. -/
theorem PosDef.relativeEntropy_eq_lintegral_hockeyStick_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
    A.PosDef ∧ B.PosDef ∧ A.trace = B.trace ∧
      relativeEntropy A B =
        ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (hockeyStick s A B / s + hockeyStick s B A / s ^ 2)) := by
  intro A B
  have hA : A.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have htr : A.trace = B.trace := by
    simp [A, B, Matrix.trace, Matrix.diagonal, Fin.sum_univ_two]; norm_num
  exact ⟨hA, hB, htr, hA.relativeEntropy_eq_lintegral_hockeyStick hB htr⟩

end Matrix

end
