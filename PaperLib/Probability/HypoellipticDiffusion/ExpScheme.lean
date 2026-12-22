module

public import PaperLib.Probability.HypoellipticDiffusion.ExpSchemeMoments

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Dyadic Exponential Scheme Convergence to Linear Matrix SDEs

This module proves $L^2$ and almost-sure convergence of the dyadic exponential product scheme
`expScheme M N T n (2 ^ n)` to `linearMatrixSDE (M + ½ ∑_k N_k^2) N T` under a uniform
exponential $\ell^2$ growth bound on single-step exponentials.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section DyadicExpScheme

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private def expStepQ [DecidableEq κ] (N : κ → Matrix ι ι ℝ) (h : ℝ) (δ : κ → ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • ∑ k : κ, ∑ l : κ, (δ k * δ l - (if k = l then h else 0)) • (N k * N l)

private def expStepBdisc [DecidableEq κ] (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (h : ℝ)
    (δ : κ → ℝ) : Matrix ι ι ℝ :=
  expStepQ N h δ + (2 : ℝ)⁻¹ • (h • ∑ k : κ, δ k • (M * N k + N k * M))

private def expStepMsde (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (u v : ℝ≥0)
    (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  let Y := linearMatrixSDE D N
  Matrix.of fun a b ↦ ∑ k : κ,
    ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
     (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
     (N k * Y u ω) a b * wienerIncr u v ω k)

private def expStepW3 (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (u v : ℝ≥0)
    (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ ∫ s in Set.Ioc u v,
    (D * (linearMatrixSDE D N s ω - linearMatrixSDE D N u ω)) a b ∂nnvolume

private def expStepU [DecidableEq κ] (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n j : ℕ) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
  let E0 := expScheme M N T n j ω
  let Δ0 := E0 - linearMatrixSDE D N u ω
  let δ := wienerIncr u v ω
  (∑ k : κ, δ k • (N k * Δ0)) + expStepBdisc M N h δ * E0 - expStepMsde D N u v ω

private def expStepV (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n j : ℕ) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
  let E0 := expScheme M N T n j ω
  let Δ0 := E0 - linearMatrixSDE D N u ω
  let δ := wienerIncr u v ω
  let R := expStepMat M N h δ - expTaylorPoly (h • M + ∑ k : κ, δ k • N k) 2
  h • (D * Δ0) + ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R) * E0 - expStepW3 D N u v ω

omit [DecidableEq ι] in
private lemma frobNormSq_add_sub_le (A B C : Matrix ι ι ℝ) :
    frobNormSq (A + B - C) ≤ 3 * frobNormSq A + 3 * frobNormSq B + 3 * frobNormSq C := by
  simp only [frobNormSq_apply, Matrix.sub_apply, Matrix.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  nlinarith [sq_nonneg (A a b - B a b), sq_nonneg (A a b + C a b), sq_nonneg (B a b + C a b)]

private lemma abs_expScheme_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) (a b : ι) (ω : MultiWienerSpace κ) :
    |expScheme M N T n j ω a b| ≤ Real.sqrt ((Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((sq_entry_le_frobNormSq _ a b).trans
    (frobNormSq_expScheme_le M N hr hgrowth T n hj ω))

private lemma memLp_expScheme (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) (a b : ι) :
    MemLp (fun ω ↦ expScheme M N T n j ω a b) 2 (multiWienerMeasure κ) :=
  MemLp.of_bound
    (((stronglyMeasurable_expScheme M N T n j a b).mono
      ((multiWienerFiltration κ).le (dyadicTime T n j))).aestronglyMeasurable)
    (Real.sqrt ((Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))))
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_expScheme_le M N hr hgrowth T n hj a b ω)

private lemma expScheme_step_split [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n j : ℕ) (hj : j < 2 ^ n) (a b : ι) :
    (fun ω ↦ (expScheme M N T n (j + 1) ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N
          (dyadicTime T n (j + 1)) ω) a b) =ᵐ[multiWienerMeasure κ]
      fun ω ↦ (expScheme M N T n j ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N
          (dyadicTime T n j) ω) a b +
        expStepU M N T n j ω a b + expStepV M N T n j ω a b := by
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let Y := linearMatrixSDE D N
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
  let E0 := expScheme M N T n j
  let Δ0 (ω : MultiWienerSpace κ) := E0 ω - Y u ω
  let δ := wienerIncr (κ := κ) u v
  let R (ω : MultiWienerSpace κ) :=
    expStepMat M N h (δ ω) - expTaylorPoly (h • M + ∑ k : κ, δ ω k • N k) 2
  let U (ω : MultiWienerSpace κ) := expStepU M N T n j ω
  let V (ω : MultiWienerSpace κ) := expStepV M N T n j ω
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have huv : u ≤ v := dyadicTime_mono T n (Nat.le_succ j)
  have hvu : (v : ℝ) - (u : ℝ) = h := dyadicTime_step T n j hj
  have hbi_D := brownianIntegrable_mul_linearMatrixSDE D N D a b
  filter_upwards [linearMatrixSDE_ae_eq D N v a b, linearMatrixSDE_ae_eq D N u a b,
    ae_integrableOn_and_continuous_integral_Ioc hbi_D] with ω hv_eq hu_eq hint
  have hIoc_sub : (∫ s in Set.Ioc 0 v, (D * Y s ω) a b ∂nnvolume) -
      (∫ s in Set.Ioc 0 u, (D * Y s ω) a b ∂nnvolume) =
      ∫ s in Set.Ioc u v, (D * Y s ω) a b ∂nnvolume := by
    have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_right huv))
      ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
    rw [Set.Ioc_union_Ioc_eq_Ioc zero_le huv] at hun; linarith
  have hW3_eq : expStepW3 D N u v ω a b =
      (∫ s in Set.Ioc u v, (D * Y s ω) a b ∂nnvolume) - h * (D * Y u ω) a b := by
    have hvol : nnvolume.real (Set.Ioc u v) = h := by
      rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv, hvu]
    have hsub : (fun s ↦ (D * (Y s ω - Y u ω)) a b) =
        fun s ↦ (D * Y s ω) a b - (D * Y u ω) a b := funext fun s ↦ by simp [mul_sub]
    change ∫ s in Set.Ioc u v, (D * (Y s ω - Y u ω)) a b ∂nnvolume = _
    rw [hsub, integral_sub ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
      setIntegral_const, smul_eq_mul, hvol]
  let A : Matrix ι ι ℝ := h • M + ∑ k : κ, δ ω k • N k
  have hG_alg : expStepMat M N h (δ ω) - 1 =
      h • D + (∑ k : κ, δ ω k • N k) + expStepBdisc M N h (δ ω) +
        ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) := by
    have hA2 : A * A = h ^ 2 • (M * M) + h • (∑ k : κ, δ ω k • (M * N k + N k * M)) +
        ∑ k : κ, ∑ l : κ, (δ ω k * δ ω l) • (N k * N l) := by
      let S : Matrix ι ι ℝ := ∑ k : κ, δ ω k • N k
      have h1 : A * A = h ^ 2 • (M * M) + h • (M * S + S * M) + S * S := by
        dsimp only [A, S]
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_add, ← sq]
        abel
      have h2 : M * S + S * M = ∑ k : κ, δ ω k • (M * N k + N k * M) := by
        dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      have h3 : S * S = ∑ k : κ, ∑ l : κ, (δ ω k * δ ω l) • (N k * N l) := by
        dsimp only [S]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [h1, h2, h3]
    have hQ_add : (2 : ℝ)⁻¹ • (h • ∑ k : κ, N k * N k) + expStepQ N h (δ ω) =
        (2 : ℝ)⁻¹ • ∑ k : κ, ∑ l : κ, (δ ω k * δ ω l) • (N k * N l) := by
      ext p q
      simp only [expStepQ, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hdiag : ∑ k : κ, ∑ l : κ, (if k = l then h else 0) * (N k * N l) p q =
          ∑ k : κ, h * (N k * N k) p q := Finset.sum_congr rfl fun k _ ↦ by simp
      have hsplit : ∑ k : κ, ∑ l : κ,
          (δ ω k * δ ω l - if k = l then h else 0) * (N k * N l) p q =
          (∑ k : κ, ∑ l : κ, δ ω k * δ ω l * (N k * N l) p q) -
          ∑ k : κ, ∑ l : κ, (if k = l then h else 0) * (N k * N l) p q := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hdiag, Finset.mul_sum]; ring
    have hT2 : expTaylorPoly A 2 - 1 = A + (2 : ℝ)⁻¹ • (A * A) := by
      rw [expTaylorPoly_two]; abel
    have hR : expStepMat M N h (δ ω) - 1 = (expTaylorPoly A 2 - 1) + R ω := by
      dsimp only [R, A]; abel
    rw [hR, hT2, hA2]
    ext p q
    have hQa := congrArg (fun X : Matrix ι ι ℝ ↦ X p q) hQ_add
    simp only [D, expStepBdisc, A, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul] at hQa ⊢
    linarith
  have hE_diff : expScheme M N T n (j + 1) ω - E0 ω =
      (h • (D * E0 ω) + (∑ k : κ, δ ω k • (N k * E0 ω)) +
        expStepBdisc M N h (δ ω) * E0 ω) +
      ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω := by
    have h1 : expScheme M N T n (j + 1) ω - E0 ω = (expStepMat M N h (δ ω) - 1) * E0 ω := by
      simp [E0, expScheme_succ, sub_mul, u, v, h, δ]
    rw [h1, hG_alg]; simp only [add_mul, smul_mul_assoc, Finset.sum_mul]
  have hE_ab := congrArg (fun X : Matrix ι ι ℝ ↦ X a b) hE_diff
  have hY_ab : Y v ω a b - Y u ω a b =
      (∫ s in Set.Ioc u v, (D * Y s ω) a b ∂nnvolume) +
      (∑ k : κ, (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω) -
      (∑ k : κ, (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω) := by
    have hv' : Y v ω a b = _ := hv_eq
    have hu' : Y u ω a b = _ := hu_eq
    rw [hv', hu']; simp only [multiItoIntegral_apply]
    linarith
  have hNΔ : (∑ k : κ, δ ω k • (N k * Δ0 ω)) a b =
      (∑ k : κ, δ ω k • (N k * E0 ω)) a b - ∑ k : κ, (N k * Y u ω) a b * δ ω k := by
    simp only [Δ0, mul_sub, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hDΔ : (h • (D * Δ0 ω)) a b = (h • (D * E0 ω)) a b - h * (D * Y u ω) a b := by
    simp [Δ0, mul_sub]
  change expScheme M N T n (j + 1) ω a b - Y v ω a b = _
  dsimp only [Δ0, U, V, expStepU, expStepV, expStepMsde, Matrix.add_apply, Matrix.sub_apply,
    Matrix.of_apply] at hE_ab ⊢
  rw [hW3_eq, hNΔ, hDΔ]
  simp only [Finset.sum_sub_distrib]
  dsimp only [Y, δ] at hE_ab hY_ab ⊢
  linarith

omit [DecidableEq ι] in
private lemma expStepBdisc_props [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {u v : ℝ≥0} (huv : u ≤ v) {h : ℝ} (hvu : (v : ℝ) - (u : ℝ) = h) (p q : ι) :
    MemLp (fun ω ↦ expStepBdisc M N h (wienerIncr u v ω) p q) 2 (multiWienerMeasure κ) ∧
    (∫ ω, expStepBdisc M N h (wienerIncr u v ω) p q ∂(multiWienerMeasure κ) = 0) ∧
    Measurable (fun x : κ → ℝ ↦ expStepBdisc M N h x p q) := by
  let P := multiWienerMeasure κ
  let δ := wienerIncr (κ := κ) u v
  have hδ2 (k : κ) : MemLp (fun ω ↦ δ ω k) 2 P := by
    simpa [δ, wienerIncr_apply] using memLp_sub_multiWienerCoord k huv 2
  have hkl (k l : κ) : MemLp (fun ω ↦
      (δ ω k * δ ω l - if k = l then h else 0) * (N k * N l) p q) 2 P :=
    ((memLp_two_mul_of_memLp_four (memLp_sub_multiWienerCoord k huv 4)
      (memLp_sub_multiWienerCoord l huv 4)).sub (memLp_const _)).mul_const _
  have hQ_lp : MemLp (fun ω ↦ expStepQ N h (δ ω) p q) 2 P := by
    have hrew : (fun ω ↦ expStepQ N h (δ ω) p q) =
        fun ω ↦ (2 : ℝ)⁻¹ * ∑ k : κ, ∑ l : κ,
          (δ ω k * δ ω l - if k = l then h else 0) * (N k * N l) p q := by
      ext ω; simp [expStepQ, Matrix.sum_apply, Matrix.smul_apply]
    rw [hrew]
    exact (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum Finset.univ fun l _ ↦ hkl k l).const_mul _
  have hlin_lp : MemLp (fun ω ↦
      ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) p q) 2 P := by
    have hrew : (fun ω ↦ ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) p q) =
        fun ω ↦ (2 : ℝ)⁻¹ * (h * ∑ k : κ, δ ω k * (M * N k + N k * M) p q) := by
      ext ω; simp [Matrix.sum_apply, Matrix.smul_apply, mul_add]
    rw [hrew]
    exact ((memLp_finsetSum Finset.univ fun k _ ↦
      (hδ2 k).mul_const _).const_mul h).const_mul _
  refine ⟨hQ_lp.add hlin_lp, ?_, ?_⟩
  · have hQ0 : ∫ ω, expStepQ N h (δ ω) p q ∂P = 0 := by
      have hrew : (fun ω ↦ expStepQ N h (δ ω) p q) = fun ω ↦ (2 : ℝ)⁻¹ * ∑ k : κ, ∑ l : κ,
          (δ ω k * δ ω l - if k = l then h else 0) * (N k * N l) p q := by
        ext ω; simp [expStepQ, Matrix.sum_apply, Matrix.smul_apply]
      rw [hrew, integral_const_mul]
      have hint (k l : κ) : Integrable (fun ω ↦
          (δ ω k * δ ω l - if k = l then h else 0) * (N k * N l) p q) P :=
        (hkl k l).integrable one_le_two
      rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
      have hterm (k l : κ) : ∫ ω, (δ ω k * δ ω l - if k = l then h else 0) *
          (N k * N l) p q ∂P = 0 := by
        have hδmul : Integrable (fun ω ↦ δ ω k * δ ω l) P := (hδ2 k).integrable_mul (hδ2 l)
        rw [integral_mul_const, integral_sub hδmul (integrable_const _),
          integral_wienerIncr_mul_eq huv k l, hvu, integral_const, probReal_univ, one_smul,
          sub_self, zero_mul]
      simp [integral_finsetSum Finset.univ fun l _ ↦ hint _ l, hterm]
    have hlin0 : ∫ ω, ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) p q ∂P = 0 := by
      have hrew : (fun ω ↦ ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) p q) =
          fun ω ↦ (2 : ℝ)⁻¹ * (h * ∑ k : κ, δ ω k * (M * N k + N k * M) p q) := by
        ext ω; simp [Matrix.sum_apply, Matrix.smul_apply, mul_add]
      have hδ0 (k : κ) : ∫ ω, δ ω k ∂P = 0 := integral_wienerIncr_eq_zero huv k
      rw [hrew, integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun k _ ↦ ((hδ2 k).integrable one_le_two).mul_const _]
      simp [integral_mul_const, hδ0]
    change ∫ ω, (expStepQ N h (δ ω) p q +
      ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) p q) ∂P = 0
    rw [integral_add (hQ_lp.integrable one_le_two) (hlin_lp.integrable one_le_two),
      hQ0, hlin0, add_zero]
  · have hcont : Continuous (fun x : κ → ℝ ↦ expStepBdisc M N h x p q) := by
      have : (fun x : κ → ℝ ↦ expStepBdisc M N h x p q) =
        fun x ↦ (2 : ℝ)⁻¹ * (∑ k : κ, ∑ l : κ,
          (x k * x l - (if k = l then h else 0)) * (N k * N l) p q) +
        (2 : ℝ)⁻¹ * (h * ∑ k : κ, x k * (M * N k + N k * M) p q) :=
        funext fun x ↦ by
          simp [expStepBdisc, expStepQ, Matrix.sum_apply, Matrix.smul_apply, mul_add]
      rw [this]; fun_prop
    exact hcont.measurable

private lemma expScheme_step_orth [DecidableEq κ] (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) (n j : ℕ) (hj : j < 2 ^ n)
    (hY_lp : ∀ a b : ι, MemLp (fun ω ↦
      linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N (dyadicTime T n j) ω a b)
      2 (multiWienerMeasure κ))
    (a b : ι) :
    ∫ ω, (expScheme M N T n j ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N (dyadicTime T n j) ω) a b *
      expStepU M N T n j ω a b ∂(multiWienerMeasure κ) = 0 := by
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let Y := linearMatrixSDE D N
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
  let E0 := expScheme M N T n j
  let Δ0 (ω : MultiWienerSpace κ) := E0 ω - Y u ω
  let δ := wienerIncr (κ := κ) u v
  let U (ω : MultiWienerSpace κ) :=
    (∑ k : κ, δ ω k • (N k * Δ0 ω)) + expStepBdisc M N h (δ ω) * E0 ω - expStepMsde D N u v ω
  change ∫ ω, Δ0 ω a b * U ω a b ∂(multiWienerMeasure κ) = 0
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  let KE : ℝ := (Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))
  have huv : u ≤ v := dyadicTime_mono T n (Nat.le_succ j)
  have hvu : (v : ℝ) - (u : ℝ) = h := dyadicTime_step T n j hj
  have hE_lp (p q : ι) := memLp_expScheme M N hr hgrowth T n hj.le p q
  have hE_bdd (p q : ι) (ω : MultiWienerSpace κ) : |E0 ω p q| ≤ Real.sqrt KE :=
    abs_expScheme_le M N hr hgrowth T n hj.le p q ω
  have hΔ_lp (p q : ι) : MemLp (fun ω ↦ Δ0 ω p q) 2 P := (hE_lp p q).sub (hY_lp p q)
  have hΔ_sm (p q : ι) : StronglyMeasurable[ℱ u] (fun ω ↦ Δ0 ω p q) :=
    (stronglyMeasurable_expScheme M N T n j p q).sub
      ((isStronglyPredictable_linearMatrixSDE D N p q).stronglyAdapted u)
  have hbi_N (k : κ) := brownianIntegrable_mul_linearMatrixSDE D N (N k) a b
  have hU_rew (ω : MultiWienerSpace κ) :
      Δ0 ω a b * U ω a b =
        (∑ k : κ, (Δ0 ω a b * (N k * E0 ω) a b) * δ ω k) +
        (∑ c : ι, (Δ0 ω a b * E0 ω c b) * expStepBdisc M N h (δ ω) a c) -
        ∑ k : κ, Δ0 ω a b *
          ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
           (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω) := by
    have hU_ab : U ω a b =
        (∑ k : κ, (N k * E0 ω) a b * δ ω k) +
        (∑ c : ι, E0 ω c b * expStepBdisc M N h (δ ω) a c) -
        ∑ k : κ, ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
          (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω) := by
      simp only [U, expStepMsde, Δ0, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, mul_sub]
      simp only [Finset.sum_sub_distrib, mul_comm (expStepBdisc M N h (δ ω) a _),
        mul_comm (δ ω _)]
      ring
    rw [hU_ab, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hterm2_lp (c : ι) : MemLp (fun ω ↦ Δ0 ω a b * E0 ω c b) 2 P :=
    (hΔ_lp a b).of_le_mul ((hΔ_lp a b).aestronglyMeasurable.fun_mul
      (hE_lp c b).aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE_bdd c b ω) (abs_nonneg _))
  have hterm1_lp (k : κ) : MemLp (fun ω ↦ Δ0 ω a b * (N k * E0 ω) a b) 2 P := by
    have hrew : (fun ω ↦ Δ0 ω a b * (N k * E0 ω) a b) =
        fun ω ↦ ∑ c : ι, N k a c * (Δ0 ω a b * E0 ω c b) := by
      ext ω; simp only [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; exact memLp_finsetSum Finset.univ fun c _ ↦ (hterm2_lp c).const_mul _
  have hterm1_sm (k : κ) : StronglyMeasurable[ℱ u] (fun ω ↦ Δ0 ω a b * (N k * E0 ω) a b) := by
    have hNE : StronglyMeasurable[ℱ u] (fun ω ↦ (N k * E0 ω) a b) := by
      have : (fun ω ↦ (N k * E0 ω) a b) = fun ω ↦ ∑ c : ι, N k a c * E0 ω c b := by
        ext ω; simp [Matrix.mul_apply]
      rw [this]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦
        (stronglyMeasurable_expScheme M N T n j c b).const_mul _
    exact (hΔ_sm a b).fun_mul hNE
  have hterm2_sm (c : ι) : StronglyMeasurable[ℱ u] (fun ω ↦ Δ0 ω a b * E0 ω c b) :=
    (hΔ_sm a b).fun_mul (stronglyMeasurable_expScheme M N T n j c b)
  have hδ2 (k : κ) : MemLp (fun ω ↦ δ ω k) 2 P := by
    simpa [δ, wienerIncr_apply] using memLp_sub_multiWienerCoord k huv 2
  have hi1 (k : κ) : Integrable (fun ω ↦ (Δ0 ω a b * (N k * E0 ω) a b) * δ ω k) P :=
    (hterm1_lp k).integrable_mul (hδ2 k)
  have hi2 (c : ι) :
      Integrable (fun ω ↦ (Δ0 ω a b * E0 ω c b) * expStepBdisc M N h (δ ω) a c) P :=
    (hterm2_lp c).integrable_mul (expStepBdisc_props M N huv hvu a c).1
  have hi3 (k : κ) : Integrable (fun ω ↦ Δ0 ω a b *
      ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
       (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω)) P :=
    (hΔ_lp a b).integrable_mul
      (((hW k).memLp_itoIntegral (.of_forall (continuous_multiWienerCoord k)) (hbi_N k) v).sub
       ((hW k).memLp_itoIntegral (.of_forall (continuous_multiWienerCoord k)) (hbi_N k) u))
  have hs1 : Integrable (fun ω ↦ ∑ k : κ, (Δ0 ω a b * (N k * E0 ω) a b) * δ ω k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi1 k
  have hs2 : Integrable (fun ω ↦
      ∑ c : ι, (Δ0 ω a b * E0 ω c b) * expStepBdisc M N h (δ ω) a c) P :=
    integrable_finsetSum Finset.univ fun c _ ↦ hi2 c
  have hs12 : Integrable (fun ω ↦
      (∑ k : κ, (Δ0 ω a b * (N k * E0 ω) a b) * δ ω k) +
      (∑ c : ι, (Δ0 ω a b * E0 ω c b) * expStepBdisc M N h (δ ω) a c)) P := hs1.add hs2
  have hs3 : Integrable (fun ω ↦ ∑ k : κ, Δ0 ω a b *
      ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
       (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hi3 k
  rw [integral_congr_ae (.of_forall hU_rew), integral_sub hs12 hs3, integral_add hs1 hs2,
    integral_finsetSum Finset.univ fun k _ ↦ hi1 k,
    integral_finsetSum Finset.univ fun c _ ↦ hi2 c,
    integral_finsetSum Finset.univ fun k _ ↦ hi3 k]
  have hz1 : ∑ k : κ, ∫ ω, (Δ0 ω a b * (N k * E0 ω) a b) * δ ω k ∂P = 0 :=
    Finset.sum_eq_zero fun k _ ↦ integral_mul_comp_wienerIncr_eq_zero huv
      (hterm1_sm k) (hterm1_lp k) (continuous_apply k).measurable
      (memLp_sub_multiWienerCoord k huv 2) (integral_wienerIncr_eq_zero huv k)
  have hz2 : ∑ c : ι, ∫ ω, (Δ0 ω a b * E0 ω c b) * expStepBdisc M N h (δ ω) a c ∂P = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hp := expStepBdisc_props M N huv hvu a c
      exact integral_mul_comp_wienerIncr_eq_zero huv (hterm2_sm c) (hterm2_lp c) hp.2.2 hp.1 hp.2.1
  have hz3 : ∑ k : κ, ∫ ω, Δ0 ω a b *
      ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
       (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω) ∂P = 0 :=
    Finset.sum_eq_zero fun k _ ↦ integral_mul_itoIntegral_sub_eq_zero k huv
      (hΔ_sm a b) (hΔ_lp a b) (hbi_N k)
  rw [hz1, hz2, hz3]; ring

private lemma expScheme_step_U_bound [DecidableEq κ] (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) {Cinc : ℝ}
    (hY : ∀ s ≤ T, ∀ a b : ι, MemLp (fun ω ↦
      linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N s ω a b) 2 (multiWienerMeasure κ))
    (hCinc : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      ∫ ω, frobNormSq (linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N v ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N u ω) ∂(multiWienerMeasure κ) ≤
        Cinc * ((v : ℝ) - (u : ℝ)))
    (n j : ℕ) (hj : j < 2 ^ n) :
    let KE : ℝ := (Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))
    let sumN : ℝ := ∑ k : κ, frobNormSq (N k)
    let sumNN : ℝ := ∑ k : κ, ∑ l : κ, frobNormSq (N k * N l)
    let sumMN : ℝ := ∑ k : κ, frobNormSq (M * N k + N k * M)
    let CT2 : ℝ := KE * ((Fintype.card κ : ℝ) ^ 2 * sumNN +
      (1 / 2 : ℝ) * (T : ℝ) * (Fintype.card κ : ℝ) * sumMN)
    let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
    (∀ a b : ι, MemLp (fun ω ↦ expStepU M N T n j ω a b) 2 (multiWienerMeasure κ)) ∧
    ∫ ω, frobNormSq (expStepU M N T n j ω) ∂(multiWienerMeasure κ) ≤
      3 * (Fintype.card κ : ℝ) * sumN * h *
        (∫ ω, frobNormSq (expScheme M N T n j ω -
          linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N (dyadicTime T n j) ω)
          ∂(multiWienerMeasure κ)) +
      3 * (CT2 + (Fintype.card κ : ℝ) * sumN * Cinc) * h ^ 2 := by
  intro KE sumN sumNN sumMN CT2 h
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let Y := linearMatrixSDE D N
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let E0 := expScheme M N T n j
  let Δ0 (ω : MultiWienerSpace κ) := E0 ω - Y u ω
  let δ := wienerIncr (κ := κ) u v
  let U (ω : MultiWienerSpace κ) := expStepU M N T n j ω
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have huv : u ≤ v := dyadicTime_mono T n (Nat.le_succ j)
  have hvT : v ≤ T := dyadicTime_le T n (j + 1)
  have hvu : (v : ℝ) - (u : ℝ) = h := dyadicTime_step T n j hj
  have hh_le_T : h ≤ (T : ℝ) := div_le_self (NNReal.coe_nonneg T) (one_le_pow₀ (by norm_num))
  have hKE_nn : 0 ≤ KE := by positivity
  have hsumMN_nn : 0 ≤ sumMN := Finset.sum_nonneg fun k _ ↦ frobNormSq_nonneg _
  have hE_lp (p q : ι) := memLp_expScheme M N hr hgrowth T n hj.le p q
  have hE_bdd (p q : ι) (ω : MultiWienerSpace κ) : |E0 ω p q| ≤ Real.sqrt KE :=
    abs_expScheme_le M N hr hgrowth T n hj.le p q ω
  have hΔ_lp (p q : ι) : MemLp (fun ω ↦ Δ0 ω p q) 2 P :=
    (hE_lp p q).sub (hY u (huv.trans hvT) p q)
  have hΔ_sm (p q : ι) : StronglyMeasurable[ℱ u] (fun ω ↦ Δ0 ω p q) :=
    (stronglyMeasurable_expScheme M N T n j p q).sub
      ((isStronglyPredictable_linearMatrixSDE D N p q).stronglyAdapted u)
  let T1 (ω : MultiWienerSpace κ) : Matrix ι ι ℝ := ∑ k : κ, δ ω k • (N k * Δ0 ω)
  let Mdisc (ω : MultiWienerSpace κ) : Matrix ι ι ℝ := expStepBdisc M N h (δ ω) * E0 ω
  let Msde (ω : MultiWienerSpace κ) : Matrix ι ι ℝ := expStepMsde D N u v ω
  have hbi_N (k : κ) (a b : ι) := brownianIntegrable_mul_linearMatrixSDE D N (N k) a b
  have hNkY_sm (k : κ) (a b : ι) : StronglyMeasurable[ℱ u] (fun ω ↦ (N k * Y u ω) a b) :=
    stronglyMeasurable_mul_linearMatrixSDE D N (N k) u a b
  have hNkY_lp (k : κ) (a b : ι) : MemLp (fun ω ↦ (N k * Y u ω) a b) 2 P :=
    memLp_mul_linearMatrixSDE D N (N k) (hY u (huv.trans hvT)) a b
  have hT1_lp (a b : ι) : MemLp (fun ω ↦ T1 ω a b) 2 P := by
    have hrew : (fun ω ↦ T1 ω a b) = fun ω ↦ ∑ k : κ, δ ω k * (N k * Δ0 ω) a b := by
      ext ω; simp [T1, Matrix.sum_apply]
    rw [hrew]; refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hNkΔ_sm : StronglyMeasurable[ℱ u] (fun ω ↦ (N k * Δ0 ω) a b) := by
      have : (fun ω ↦ (N k * Δ0 ω) a b) = fun ω ↦ ∑ c : ι, N k a c * Δ0 ω c b := by
        ext ω; simp [Matrix.mul_apply]
      rw [this]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ (hΔ_sm c b).const_mul _
    have hNkΔ_lp : MemLp (fun ω ↦ (N k * Δ0 ω) a b) 2 P := by
      have : (fun ω ↦ (N k * Δ0 ω) a b) = fun ω ↦ ∑ c : ι, N k a c * Δ0 ω c b := by
        ext ω; simp [Matrix.mul_apply]
      rw [this]; exact memLp_finsetSum Finset.univ fun c _ ↦ (hΔ_lp c b).const_mul _
    have hind := (indepFun_comp_wienerIncr_of_stronglyMeasurable huv
      (g := fun x : κ → ℝ ↦ x k) (continuous_apply k).measurable hNkΔ_sm).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint_sq := hind.integrable_mul
      (memLp_sub_multiWienerCoord k huv 2).integrable_sq hNkΔ_lp.integrable_sq
    exact (memLp_two_iff_integrable_sq
      ((memLp_sub_multiWienerCoord k huv 2).aestronglyMeasurable.fun_mul
        hNkΔ_lp.aestronglyMeasurable)).mpr (hint_sq.congr (.of_forall fun ω ↦ by
      simp [mul_pow, wienerIncr_apply]))
  have hMdisc_lp (a b : ι) : MemLp (fun ω ↦ Mdisc ω a b) 2 P := by
    have hrew : (fun ω ↦ Mdisc ω a b) =
        fun ω ↦ ∑ c : ι, expStepBdisc M N h (δ ω) a c * E0 ω c b :=
      funext fun ω ↦ by simp [Mdisc, Matrix.mul_apply]
    rw [hrew]
    refine memLp_finsetSum Finset.univ fun c _ ↦ ?_
    have hB := (expStepBdisc_props M N huv hvu a c).1
    exact hB.of_le_mul (hB.aestronglyMeasurable.fun_mul (hE_lp c b).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE_bdd c b ω) (abs_nonneg _))
  have hMsde_term_lp (k : κ) (a b : ι) : MemLp (fun ω ↦
      (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
      (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
      (N k * Y u ω) a b * δ ω k) 2 P := by
    have hito := ((hW k).memLp_itoIntegral (.of_forall (continuous_multiWienerCoord k))
      (hbi_N k a b) v).sub
      ((hW k).memLp_itoIntegral (.of_forall (continuous_multiWienerCoord k)) (hbi_N k a b) u)
    have hind := ((indepFun_comp_wienerIncr_of_stronglyMeasurable huv
      (g := fun x : κ → ℝ ↦ x k) (continuous_apply k).measurable (hNkY_sm k a b)).symm).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint_sq := hind.integrable_mul
      (hNkY_lp k a b).integrable_sq (memLp_sub_multiWienerCoord k huv 2).integrable_sq
    have hprod : MemLp (fun ω ↦ (N k * Y u ω) a b * δ ω k) 2 P :=
      (memLp_two_iff_integrable_sq ((hNkY_lp k a b).aestronglyMeasurable.fun_mul
        (memLp_sub_multiWienerCoord k huv 2).aestronglyMeasurable)).mpr
        (hint_sq.congr (.of_forall fun ω ↦ by simp [mul_pow, wienerIncr_apply]))
    exact hito.sub hprod
  have hMsde_lp (a b : ι) : MemLp (fun ω ↦ Msde ω a b) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ hMsde_term_lp k a b
  have hU_lp (a b : ι) : MemLp (fun ω ↦ U ω a b) 2 P :=
    ((hT1_lp a b).add (hMdisc_lp a b)).sub (hMsde_lp a b)
  refine ⟨hU_lp, ?_⟩
  have hT1_le : ∫ ω, frobNormSq (T1 ω) ∂P ≤
      (Fintype.card κ : ℝ) * sumN * h * ∫ ω, frobNormSq (Δ0 ω) ∂P := by
    have hT1_pw (ω : MultiWienerSpace κ) : frobNormSq (T1 ω) ≤
        (Fintype.card κ : ℝ) * ∑ k : κ,
          (δ ω k) ^ 2 * frobNormSq (N k) * frobNormSq (Δ0 ω) := by
      refine (frobNormSq_finset_sum_smul_le (δ ω) (fun k ↦ N k * Δ0 ω)).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (frobNormSq_mul_le (N k) (Δ0 ω)) (sq_nonneg _)
    have hΔfrob_sm : StronglyMeasurable[ℱ u] (fun ω ↦ frobNormSq (Δ0 ω)) := by
      simp_rw [frobNormSq_apply]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ (hΔ_sm a b).pow 2
    have hΔfrob_int : Integrable (fun ω ↦ frobNormSq (Δ0 ω)) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hΔ_lp a b).integrable_sq
    have hind_k (k : κ) : IndepFun (fun ω ↦ (δ ω k) ^ 2) (fun ω ↦ frobNormSq (Δ0 ω)) P :=
      indepFun_comp_wienerIncr_of_stronglyMeasurable huv
        (g := fun x : κ → ℝ ↦ (x k) ^ 2) (by fun_prop) hΔfrob_sm
    have hint_k (k : κ) : Integrable (fun ω ↦
        (δ ω k) ^ 2 * frobNormSq (N k) * frobNormSq (Δ0 ω)) P := by
      have : (fun ω ↦ (δ ω k) ^ 2 * frobNormSq (N k) * frobNormSq (Δ0 ω)) =
          fun ω ↦ frobNormSq (N k) * ((δ ω k) ^ 2 * frobNormSq (Δ0 ω)) :=
        funext fun ω ↦ by ring
      rw [this]
      exact ((hind_k k).integrable_mul
        (memLp_sub_multiWienerCoord k huv 2).integrable_sq hΔfrob_int).const_mul _
    have hint_T1 : Integrable (fun ω ↦ frobNormSq (T1 ω)) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hT1_lp a b).integrable_sq
    calc ∫ ω, frobNormSq (T1 ω) ∂P
        ≤ ∫ ω, (Fintype.card κ : ℝ) * ∑ k : κ,
            (δ ω k) ^ 2 * frobNormSq (N k) * frobNormSq (Δ0 ω) ∂P :=
          integral_mono_ae hint_T1
            ((integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _)
            (.of_forall hT1_pw)
      _ = (Fintype.card κ : ℝ) * ∑ k : κ,
            frobNormSq (N k) * (h * ∫ ω, frobNormSq (Δ0 ω) ∂P) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hrew : (fun ω ↦ (δ ω k) ^ 2 * frobNormSq (N k) * frobNormSq (Δ0 ω)) =
              fun ω ↦ frobNormSq (N k) * ((δ ω k) ^ 2 * frobNormSq (Δ0 ω)) :=
            funext fun ω ↦ by ring
          rw [hrew, integral_const_mul,
            (hind_k k).integral_fun_mul_eq_mul_integral
              (memLp_sub_multiWienerCoord k huv 2).integrable_sq.aestronglyMeasurable
              hΔfrob_int.aestronglyMeasurable]
          have hk2 : ∫ ω, (δ ω k) ^ 2 ∂P = h := by
            simpa [δ, wienerIncr_apply, hvu] using
              integral_pow_two_mul_sub_multiWienerCoord k huv 1
          rw [hk2]
      _ = (Fintype.card κ : ℝ) * sumN * h * ∫ ω, frobNormSq (Δ0 ω) ∂P := by
          simp only [sumN, ← Finset.sum_mul]; ring
  have hT2_le : ∫ ω, frobNormSq (Mdisc ω) ∂P ≤ CT2 * h ^ 2 := by
    have hMdisc_pw (ω : MultiWienerSpace κ) : frobNormSq (Mdisc ω) ≤
        KE * ((1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ,
          (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l) +
        (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
          ∑ k : κ, (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M)) := by
      have hQ_pw : frobNormSq (expStepQ N h (δ ω)) ≤
          (1 / 4 : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
          ∑ k : κ, ∑ l : κ,
            (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l) := by
        rw [show expStepQ N h (δ ω) = (2 : ℝ)⁻¹ • _ from rfl, frobNormSq_smul]
        have := frobNormSq_finset_sum_sum_smul_le
          (fun k l ↦ δ ω k * δ ω l - if k = l then h else 0) (fun k l ↦ N k * N l)
        nlinarith
      have hlin_pw :
          frobNormSq ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M))) ≤
          (1 / 4 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M) := by
        rw [frobNormSq_smul, frobNormSq_smul]
        have := frobNormSq_finset_sum_smul_le (δ ω) (fun k ↦ M * N k + N k * M)
        nlinarith [sq_nonneg h]
      have hmul := (frobNormSq_mul_le (expStepBdisc M N h (δ ω)) (E0 ω)).trans
        (mul_le_mul_of_nonneg_left (frobNormSq_expScheme_le M N hr hgrowth T n hj.le ω)
          (frobNormSq_nonneg _))
      have hadd := frobNormSq_add_le (expStepQ N h (δ ω))
        ((2 : ℝ)⁻¹ • (h • ∑ k : κ, δ ω k • (M * N k + N k * M)))
      have hB : frobNormSq (expStepBdisc M N h (δ ω)) ≤
          (1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ,
            (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l) +
          (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M) := by
        dsimp only [expStepBdisc]; linarith
      calc frobNormSq (Mdisc ω) ≤ frobNormSq (expStepBdisc M N h (δ ω)) * KE := hmul
        _ = KE * frobNormSq (expStepBdisc M N h (δ ω)) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hB hKE_nn
    have hint_Qterm (k l : κ) : Integrable (fun ω ↦
        (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l)) P :=
      ((memLp_two_mul_of_memLp_four (memLp_sub_multiWienerCoord k huv 4)
        (memLp_sub_multiWienerCoord l huv 4)).sub (memLp_const _)).integrable_sq.mul_const _
    have hint_Lterm (k : κ) : Integrable (fun ω ↦
        (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M)) P :=
      (memLp_sub_multiWienerCoord k huv 2).integrable_sq.mul_const _
    have hint_Mdisc : Integrable (fun ω ↦ frobNormSq (Mdisc ω)) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hMdisc_lp a b).integrable_sq
    have hint_Qsum : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
        ∑ k : κ, ∑ l : κ,
          (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l)) P :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint_Qterm k l).const_mul _
    have hint_Lsum : Integrable (fun ω ↦ (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
        ∑ k : κ, (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M)) P :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_Lterm k).const_mul _
    calc ∫ ω, frobNormSq (Mdisc ω) ∂P
        ≤ ∫ ω, KE * ((1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ,
            (δ ω k * δ ω l - if k = l then h else 0) ^ 2 * frobNormSq (N k * N l) +
          (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, (δ ω k) ^ 2 * frobNormSq (M * N k + N k * M)) ∂P :=
          integral_mono_ae hint_Mdisc ((hint_Qsum.add hint_Lsum).const_mul _) (.of_forall hMdisc_pw)
      _ = KE * ((1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ,
            (∫ ω, (δ ω k * δ ω l - if k = l then h else 0) ^ 2 ∂P) * frobNormSq (N k * N l) +
          (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, (∫ ω, (δ ω k) ^ 2 ∂P) * frobNormSq (M * N k + N k * M)) := by
          rw [integral_const_mul, integral_add hint_Qsum hint_Lsum,
            integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦
              integrable_finsetSum Finset.univ fun l _ ↦ hint_Qterm k l,
            integral_finsetSum Finset.univ fun k _ ↦ hint_Lterm k]
          congr 1; congr 1
          · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun l _ ↦ hint_Qterm k l]
            exact Finset.sum_congr rfl fun l _ ↦ integral_mul_const _ _
          · congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
      _ ≤ KE * ((1 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ 2 *
            ∑ k : κ, ∑ l : κ, (2 * h ^ 2) * frobNormSq (N k * N l) +
          (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, h * frobNormSq (M * N k + N k * M)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hKE_nn
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_
                (frobNormSq_nonneg _)) (by positivity)
            simpa only [δ, hvu] using integral_sq_wienerIncr_mul_sub_le huv k l
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
            have hk2 : ∫ ω, (δ ω k) ^ 2 ∂P = h := by
              simpa [δ, wienerIncr_apply, hvu] using
                integral_pow_two_mul_sub_multiWienerCoord k huv 1
            rw [hk2]
      _ ≤ CT2 * h ^ 2 := by
          have h1 : ∑ k : κ, ∑ l : κ, (2 * h ^ 2) * frobNormSq (N k * N l) =
              (2 * h ^ 2) * sumNN := by simp only [sumNN, Finset.mul_sum]
          have h2 : ∑ k : κ, h * frobNormSq (M * N k + N k * M) = h * sumMN := by
            simp only [sumMN, Finset.mul_sum]
          rw [h1, h2]; dsimp only [CT2]
          have h3 : (1 / 2 : ℝ) * h ^ 2 * (Fintype.card κ : ℝ) * (h * sumMN) ≤
              (1 / 2 : ℝ) * (T : ℝ) * (Fintype.card κ : ℝ) * sumMN * h ^ 2 := by
            nlinarith [mul_nonneg (sq_nonneg h) (mul_nonneg (Nat.cast_nonneg (Fintype.card κ))
              hsumMN_nn)]
          nlinarith
  have hT3_le : ∫ ω, frobNormSq (Msde ω) ∂P ≤
      (Fintype.card κ : ℝ) * sumN * Cinc * h ^ 2 := by
    have hMsde_entry (a b : ι) :
        ∫ ω, (Msde ω a b) ^ 2 ∂P ≤ (Fintype.card κ : ℝ) * ∑ k : κ,
          ∫ s in Set.Ioc u v, ∫ ω, ((N k * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
      have hpw (ω : MultiWienerSpace κ) : (Msde ω a b) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ k : κ,
          ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
           (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
           (N k * Y u ω) a b * δ ω k) ^ 2 := by
        simpa only [Msde, expStepMsde, Matrix.of_apply, Finset.card_univ] using
          sq_finset_sum_le_card_mul_sum_sq Finset.univ
            (fun k : κ ↦ (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
              (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
              (N k * Y u ω) a b * δ ω k)
      calc ∫ ω, (Msde ω a b) ^ 2 ∂P
          ≤ ∫ ω, (Fintype.card κ : ℝ) * ∑ k : κ,
              ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
               (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
               (N k * Y u ω) a b * δ ω k) ^ 2 ∂P :=
            integral_mono_ae (hMsde_lp a b).integrable_sq
              ((integrable_finsetSum Finset.univ fun k _ ↦
                (hMsde_term_lp k a b).integrable_sq).const_mul _) (.of_forall hpw)
        _ = (Fintype.card κ : ℝ) * ∑ k : κ, ∫ ω,
              ((hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) v ω -
               (hW k).itoIntegral (fun s ω' ↦ (N k * Y s ω') a b) u ω -
               (N k * Y u ω) a b * δ ω k) ^ 2 ∂P := by
            rw [integral_const_mul,
              integral_finsetSum Finset.univ fun k _ ↦ (hMsde_term_lp k a b).integrable_sq]
        _ = (Fintype.card κ : ℝ) * ∑ k : κ,
              ∫ s in Set.Ioc u v, ∫ ω, ((N k * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_sq_itoIntegral_sub_mul_incr_eq k huv (hbi_N k a b)
              (hNkY_sm k a b) (hNkY_lp k a b)]
            exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
              integral_congr_ae (.of_forall fun ω ↦ by simp [mul_sub, Y])
    rw [integral_frobNormSq_eq_sum hMsde_lp]
    calc ∑ a : ι, ∑ b : ι, ∫ ω, (Msde ω a b) ^ 2 ∂P
        ≤ ∑ a : ι, ∑ b : ι, (Fintype.card κ : ℝ) * ∑ k : κ,
            ∫ s in Set.Ioc u v, ∫ ω, ((N k * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hMsde_entry a b
      _ = (Fintype.card κ : ℝ) * ∑ k : κ, ∑ a : ι, ∑ b : ι,
            ∫ s in Set.Ioc u v, ∫ ω, ((N k * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
          simp only [← Finset.mul_sum]
          congr 1
          conv_lhs => enter [2, a]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ (Fintype.card κ : ℝ) * ∑ k : κ, frobNormSq (N k) * Cinc * h ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
            simpa only [hvu] using
              (integral_Ioc_mul_linearMatrixSDE_sub_bounds D N (N k) hY hCinc huv hvT).1)
            (by positivity)
      _ = (Fintype.card κ : ℝ) * sumN * Cinc * h ^ 2 := by
          simp only [sumN, ← Finset.sum_mul]; ring
  have hint_U : Integrable (fun ω ↦ frobNormSq (U ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hU_lp a b).integrable_sq
  have hint_T1 : Integrable (fun ω ↦ frobNormSq (T1 ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hT1_lp a b).integrable_sq
  have hint_Mdisc : Integrable (fun ω ↦ frobNormSq (Mdisc ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hMdisc_lp a b).integrable_sq
  have hint_Msde : Integrable (fun ω ↦ frobNormSq (Msde ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hMsde_lp a b).integrable_sq
  have h12 : Integrable (fun ω ↦ 3 * frobNormSq (T1 ω) + 3 * frobNormSq (Mdisc ω)) P :=
    (hint_T1.const_mul 3).add (hint_Mdisc.const_mul 3)
  calc ∫ ω, frobNormSq (U ω) ∂P
      ≤ ∫ ω, (3 * frobNormSq (T1 ω) + 3 * frobNormSq (Mdisc ω) + 3 * frobNormSq (Msde ω)) ∂P :=
        integral_mono_ae hint_U (h12.add (hint_Msde.const_mul 3))
          (.of_forall fun ω ↦ frobNormSq_add_sub_le (T1 ω) (Mdisc ω) (Msde ω))
    _ = 3 * (∫ ω, frobNormSq (T1 ω) ∂P) + 3 * (∫ ω, frobNormSq (Mdisc ω) ∂P) +
          3 * (∫ ω, frobNormSq (Msde ω) ∂P) := by
        rw [integral_add h12 (hint_Msde.const_mul 3),
          integral_add (hint_T1.const_mul 3) (hint_Mdisc.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

private lemma expScheme_step_V_bound (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) {Cinc CA : ℝ}
    (hY : ∀ s ≤ T, ∀ a b : ι, MemLp (fun ω ↦
      linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N s ω a b) 2 (multiWienerMeasure κ))
    (hCinc : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      ∫ ω, frobNormSq (linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N v ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N u ω) ∂(multiWienerMeasure κ) ≤
        Cinc * ((v : ℝ) - (u : ℝ)))
    (hCA : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      Integrable (fun ω ↦ (frobNormSq (((v : ℝ) - (u : ℝ)) • M +
        ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3) (multiWienerMeasure κ) ∧
      ∫ ω, (frobNormSq (((v : ℝ) - (u : ℝ)) • M +
        ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3 ∂(multiWienerMeasure κ) ≤
        CA * ((v : ℝ) - (u : ℝ)) ^ 3)
    (n j : ℕ) (hj : j < 2 ^ n) :
    let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    let KE : ℝ := (Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))
    let CW2 : ℝ := KE * ((1 / 2 : ℝ) * (T : ℝ) * frobNormSq (M * M) + (1 / 2 : ℝ) * KE * CA)
    let h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
    (∀ a b : ι, MemLp (fun ω ↦ expStepV M N T n j ω a b) 2 (multiWienerMeasure κ)) ∧
    ∫ ω, frobNormSq (expStepV M N T n j ω) ∂(multiWienerMeasure κ) ≤
      3 * frobNormSq D * h ^ 2 *
        (∫ ω, frobNormSq (expScheme M N T n j ω -
          linearMatrixSDE D N (dyadicTime T n j) ω) ∂(multiWienerMeasure κ)) +
      3 * (CW2 + frobNormSq D * Cinc) * h ^ 3 := by
  intro D KE CW2 h
  let Y := linearMatrixSDE D N
  let u := dyadicTime T n j
  let v := dyadicTime T n (j + 1)
  let E0 := expScheme M N T n j
  let Δ0 (ω : MultiWienerSpace κ) := E0 ω - Y u ω
  let δ := wienerIncr (κ := κ) u v
  let R (ω : MultiWienerSpace κ) :=
    expStepMat M N h (δ ω) - expTaylorPoly (h • M + ∑ k : κ, δ ω k • N k) 2
  let V (ω : MultiWienerSpace κ) := expStepV M N T n j ω
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let A (ω : MultiWienerSpace κ) : Matrix ι ι ℝ := h • M + ∑ k : κ, δ ω k • N k
  have huv : u ≤ v := dyadicTime_mono T n (Nat.le_succ j)
  have hvT : v ≤ T := dyadicTime_le T n (j + 1)
  have hvu : (v : ℝ) - (u : ℝ) = h := dyadicTime_step T n j hj
  have hh_nn : 0 ≤ h := by positivity
  have hh_le_T : h ≤ (T : ℝ) := div_le_self (NNReal.coe_nonneg T) (one_le_pow₀ (by norm_num))
  have hKE_nn : 0 ≤ KE := by positivity
  have hE_lp (p q : ι) := memLp_expScheme M N hr hgrowth T n hj.le p q
  have hE_bdd (p q : ι) (ω : MultiWienerSpace κ) : |E0 ω p q| ≤ Real.sqrt KE :=
    abs_expScheme_le M N hr hgrowth T n hj.le p q ω
  have hΔ_lp (p q : ι) : MemLp (fun ω ↦ Δ0 ω p q) 2 P :=
    (hE_lp p q).sub (hY u (huv.trans hvT) p q)
  have hbi_D (a b : ι) := brownianIntegrable_mul_linearMatrixSDE D N D a b
  have hV1_lp (a b : ι) : MemLp (fun ω ↦ (h • (D * Δ0 ω)) a b) 2 P := by
    have : (fun ω ↦ (h • (D * Δ0 ω)) a b) = fun ω ↦ h * ∑ c : ι, D a c * Δ0 ω c b := by
      ext ω; simp [Matrix.mul_apply]
    rw [this]
    exact (memLp_finsetSum Finset.univ fun c _ ↦ (hΔ_lp c b).const_mul _).const_mul h
  have hR_lp (p q : ι) : MemLp (fun ω ↦ R ω p q) 2 P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ R ω p q) P := by
      have h1 : AEStronglyMeasurable (fun ω ↦ expStepMat M N h (wienerIncr u v ω) p q) P :=
        ((stronglyMeasurable_expStepMat_wienerIncr M N h huv p q).mono
          (ℱ.le v)).aestronglyMeasurable
      have hpoly_cont : Continuous (fun x : κ → ℝ ↦
          expTaylorPoly (h • M + ∑ k : κ, x k • N k) 2 p q) := by
        have hmat : Continuous (fun x : κ → ℝ ↦ h • M + ∑ k : κ, x k • N k) := by
          fun_prop
        have hp : Continuous (fun X : Matrix ι ι ℝ ↦ expTaylorPoly X 2 p q) := by
          simp only [expTaylorPoly_two]; fun_prop
        exact hp.comp hmat
      have hmeas_incr : Measurable[ℱ v] (fun ω ↦ wienerIncr u v ω) := by
        refine @Measurable.of_eval (MultiWienerSpace κ) κ (fun _ ↦ ℝ)
          (ℱ v) (fun _ ↦ inferInstance) _ fun k ↦ ?_
        exact (adapted_multiWienerCoord k v).sub
          ((adapted_multiWienerCoord k u).mono (ℱ.mono huv) le_rfl)
      have h2 : AEStronglyMeasurable (fun ω ↦ expTaylorPoly (A ω) 2 p q) P :=
        (((hpoly_cont.measurable.comp hmeas_incr).stronglyMeasurable).mono
          (ℱ.le v)).aestronglyMeasurable
      exact h1.sub h2
    refine (memLp_two_iff_integrable_sq hsm).mpr <|
      ((hCA huv hvT).1.const_mul (KE / 4)).mono' (hsm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (sq_entry_le_frobNormSq (R ω) p q).trans ?_
    refine (frobNormSq_expStepMat_sub_taylor2_le M N hr hgrowth hh_nn (δ ω)).trans ?_
    have hrh : r * h ≤ r * (T : ℝ) := mul_le_mul_of_nonneg_left hh_le_T hr
    have hexp : (Fintype.card ι : ℝ) * Real.exp (r * h) / 4 ≤ KE / 4 := by dsimp only [KE]; gcongr
    simpa only [hvu] using mul_le_mul_of_nonneg_right hexp (pow_nonneg (frobNormSq_nonneg _) 3)
  have hV2_lp (a b : ι) :
      MemLp (fun ω ↦ (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) a b) 2 P := by
    have hrew : (fun ω ↦ (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) a b) =
        fun ω ↦ ∑ c : ι, ((2 : ℝ)⁻¹ * (h ^ 2 * (M * M) a c) + R ω a c) * E0 ω c b := by
      ext ω; simp [Matrix.mul_apply]
    rw [hrew]
    refine memLp_finsetSum Finset.univ fun c _ ↦ ?_
    have hfac : MemLp (fun ω ↦ (2 : ℝ)⁻¹ * (h ^ 2 * (M * M) a c) + R ω a c) 2 P :=
      (memLp_const _).add (hR_lp a c)
    exact hfac.of_le_mul (hfac.aestronglyMeasurable.fun_mul (hE_lp c b).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE_bdd c b ω) (abs_nonneg _))
  have hW3_lp (a b : ι) : MemLp (fun ω ↦ expStepW3 D N u v ω a b) 2 P := by
    have hIoc_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc u v, (D * Y s ω) a b ∂nnvolume) 2 P := by
      refine ((memLp_and_integral_sq_integral_Ioc_le (hbi_D a b) v).1.sub
        (memLp_and_integral_sq_integral_Ioc_le (hbi_D a b) u).1).ae_eq ?_
      filter_upwards [ae_integrableOn_and_continuous_integral_Ioc (hbi_D a b)] with ω hint
      have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_right huv))
        ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
      rw [Set.Ioc_union_Ioc_eq_Ioc zero_le huv] at hun
      dsimp only [Pi.sub_apply]; linarith
    have hDu_lp : MemLp (fun ω ↦ h * (D * Y u ω) a b) 2 P :=
      (memLp_mul_linearMatrixSDE D N D (hY u (huv.trans hvT)) a b).const_mul h
    refine (hIoc_lp.sub hDu_lp).ae_eq ?_
    filter_upwards [ae_integrableOn_and_continuous_integral_Ioc (hbi_D a b)] with ω hint
    have hvol : nnvolume.real (Set.Ioc u v) = h := by
      rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv, hvu]
    have hsub : (fun s ↦ (D * (Y s ω - Y u ω)) a b) =
        fun s ↦ (D * Y s ω) a b - (D * Y u ω) a b := funext fun s ↦ by simp [mul_sub]
    change _ = ∫ s in Set.Ioc u v, (D * (Y s ω - Y u ω)) a b ∂nnvolume
    rw [hsub, integral_sub ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
      setIntegral_const, smul_eq_mul, hvol]
    rfl
  have hV_lp (a b : ι) : MemLp (fun ω ↦ V ω a b) 2 P :=
    ((hV1_lp a b).add (hV2_lp a b)).sub (hW3_lp a b)
  refine ⟨hV_lp, ?_⟩
  have hV1_le : ∫ ω, frobNormSq (h • (D * Δ0 ω)) ∂P ≤
      frobNormSq D * h ^ 2 * ∫ ω, frobNormSq (Δ0 ω) ∂P := by
    have hpw (ω : MultiWienerSpace κ) :
        frobNormSq (h • (D * Δ0 ω)) ≤ frobNormSq D * h ^ 2 * frobNormSq (Δ0 ω) := by
      rw [frobNormSq_smul]
      have := frobNormSq_mul_le D (Δ0 ω)
      nlinarith [sq_nonneg h]
    have hint1 : Integrable (fun ω ↦ frobNormSq (h • (D * Δ0 ω))) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hV1_lp a b).integrable_sq
    have hintΔ : Integrable (fun ω ↦ frobNormSq (Δ0 ω)) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hΔ_lp a b).integrable_sq
    calc ∫ ω, frobNormSq (h • (D * Δ0 ω)) ∂P
        ≤ ∫ ω, frobNormSq D * h ^ 2 * frobNormSq (Δ0 ω) ∂P :=
          integral_mono_ae hint1 (hintΔ.const_mul _) (.of_forall hpw)
      _ = frobNormSq D * h ^ 2 * ∫ ω, frobNormSq (Δ0 ω) ∂P := integral_const_mul _ _
  have hV2_le : ∫ ω, frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) ∂P ≤
      CW2 * h ^ 3 := by
    have hpw (ω : MultiWienerSpace κ) :
        frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) ≤
          KE * ((1 / 2 : ℝ) * h ^ 4 * frobNormSq (M * M) +
            (1 / 2 : ℝ) * KE * (frobNormSq (A ω)) ^ 3) := by
      have hmul := (frobNormSq_mul_le ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) (E0 ω)).trans
        (mul_le_mul_of_nonneg_left (frobNormSq_expScheme_le M N hr hgrowth T n hj.le ω)
          (frobNormSq_nonneg _))
      have hadd := frobNormSq_add_le ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M))) (R ω)
      rw [frobNormSq_smul, frobNormSq_smul] at hadd
      have hR_le : frobNormSq (R ω) ≤ (KE / 4) * (frobNormSq (A ω)) ^ 3 := by
        refine (frobNormSq_expStepMat_sub_taylor2_le M N hr hgrowth hh_nn (δ ω)).trans ?_
        have hrh : r * h ≤ r * (T : ℝ) := mul_le_mul_of_nonneg_left hh_le_T hr
        have hexp : (Fintype.card ι : ℝ) * Real.exp (r * h) / 4 ≤ KE / 4 := by
          dsimp only [KE]; gcongr
        exact mul_le_mul_of_nonneg_right hexp (pow_nonneg (frobNormSq_nonneg _) 3)
      have hsum : frobNormSq ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) ≤
          (1 / 2 : ℝ) * h ^ 4 * frobNormSq (M * M) +
            (1 / 2 : ℝ) * KE * (frobNormSq (A ω)) ^ 3 := by linarith
      calc frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω)
          ≤ frobNormSq ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * KE := hmul
        _ = KE * frobNormSq ((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum hKE_nn
    have hintV2 : Integrable (fun ω ↦
        frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω)) P := by
      simp_rw [frobNormSq_apply]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hV2_lp a b).integrable_sq
    have hintA : Integrable (fun ω ↦ (frobNormSq (A ω)) ^ 3) P := by
      simpa only [A, δ, hvu] using (hCA huv hvT).1
    have hA_int : ∫ ω, (frobNormSq (A ω)) ^ 3 ∂P ≤ CA * h ^ 3 := by
      simpa only [A, δ, hvu] using (hCA huv hvT).2
    calc ∫ ω, frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) ∂P
        ≤ ∫ ω, KE * ((1 / 2 : ℝ) * h ^ 4 * frobNormSq (M * M) +
            (1 / 2 : ℝ) * KE * (frobNormSq (A ω)) ^ 3) ∂P :=
          integral_mono_ae hintV2
            (((integrable_const _).add (hintA.const_mul _)).const_mul _) (.of_forall hpw)
      _ = KE * ((1 / 2 : ℝ) * h ^ 4 * frobNormSq (M * M) +
            (1 / 2 : ℝ) * KE * ∫ ω, (frobNormSq (A ω)) ^ 3 ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hintA.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ KE * ((1 / 2 : ℝ) * (T : ℝ) * frobNormSq (M * M) * h ^ 3 +
            (1 / 2 : ℝ) * KE * (CA * h ^ 3)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hKE_nn
          · have : h ^ 4 ≤ (T : ℝ) * h ^ 3 := by nlinarith [pow_nonneg hh_nn 3]
            nlinarith [frobNormSq_nonneg (M * M)]
          · exact mul_le_mul_of_nonneg_left hA_int (by positivity)
      _ = CW2 * h ^ 3 := by dsimp only [CW2]; ring
  have hW3_le : ∫ ω, frobNormSq (expStepW3 D N u v ω) ∂P ≤ frobNormSq D * Cinc * h ^ 3 := by
    simpa only [expStepW3, hvu] using
      (integral_Ioc_mul_linearMatrixSDE_sub_bounds D N D hY hCinc huv hvT).2
  have hint_V : Integrable (fun ω ↦ frobNormSq (V ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hV_lp a b).integrable_sq
  have hint_V1 : Integrable (fun ω ↦ frobNormSq (h • (D * Δ0 ω))) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hV1_lp a b).integrable_sq
  have hint_V2 : Integrable (fun ω ↦
      frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hV2_lp a b).integrable_sq
  have hint_W3 : Integrable (fun ω ↦ frobNormSq (expStepW3 D N u v ω)) P := by
    simp_rw [frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hW3_lp a b).integrable_sq
  have h12 : Integrable (fun ω ↦ 3 * frobNormSq (h • (D * Δ0 ω)) +
      3 * frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω)) P :=
    (hint_V1.const_mul 3).add (hint_V2.const_mul 3)
  calc ∫ ω, frobNormSq (V ω) ∂P
      ≤ ∫ ω, (3 * frobNormSq (h • (D * Δ0 ω)) +
          3 * frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) +
          3 * frobNormSq (expStepW3 D N u v ω)) ∂P :=
        integral_mono_ae hint_V (h12.add (hint_W3.const_mul 3))
          (.of_forall fun ω ↦ frobNormSq_add_sub_le (h • (D * Δ0 ω))
            (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) (expStepW3 D N u v ω))
    _ = 3 * (∫ ω, frobNormSq (h • (D * Δ0 ω)) ∂P) +
          3 * (∫ ω, frobNormSq (((2 : ℝ)⁻¹ • (h ^ 2 • (M * M)) + R ω) * E0 ω) ∂P) +
          3 * (∫ ω, frobNormSq (expStepW3 D N u v ω) ∂P) := by
        rw [integral_add h12 (hint_W3.const_mul 3),
          integral_add (hint_V1.const_mul 3) (hint_V2.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-- **Uniform $O(2^{-n})$ $L^2$ error bound** for the dyadic exponential product scheme against
`linearMatrixSDE (M + ½ ∑_k N_k^2) N` under a uniform exponential $\ell^2$ growth bound on single
steps. -/
theorem exists_expScheme_L2_error_bound (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ j ≤ 2 ^ n,
      ∫ ω, frobNormSq (expScheme M N T n j ω -
          linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N
            (dyadicTime T n j) ω) ∂(multiWienerMeasure κ) ≤
        C / (2 : ℝ) ^ n := by
  classical
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let Y := linearMatrixSDE D N
  have hY0_ae : ∀ a b : ι, (fun ω ↦ Y 0 ω a b) =ᵐ[P] fun _ ↦ (1 : Matrix ι ι ℝ) a b := fun a b ↦ by
    have hbi_N (k : κ) := brownianIntegrable_mul_linearMatrixSDE D N (N k) a b
    have h0 (k : κ) := (hW k).itoIntegral_zero_ae_eq (.of_forall (continuous_multiWienerCoord k))
      (hbi_N k)
    filter_upwards [linearMatrixSDE_ae_eq D N 0 a b, ae_all_iff.mpr h0] with ω heq hk
    have hmi : multiItoIntegral (fun k s ω ↦ (N k * Y s ω) a b) 0 ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hk k
    simpa [Y, hmi] using heq
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨0, le_rfl, fun n j _ ↦ ?_⟩
    have hdt (m : ℕ) : dyadicTime 0 n m = 0 := le_antisymm (dyadicTime_le 0 n m) zero_le
    have hE1 : ∀ m ω, expScheme M N 0 n m ω = 1 := fun m ω ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp [expScheme_succ, ih, expStepMat_def, wienerIncr_apply, hdt]
    have hae0 : (fun ω ↦ frobNormSq (expScheme M N 0 n j ω - Y (dyadicTime 0 n j) ω)) =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hY0_ae a b] with ω hω
      rw [hdt j, hE1 j ω]
      have hmat : (1 : Matrix ι ι ℝ) - Y 0 ω = 0 := by ext a b; simp [hω a b]
      simp [hmat]
    rw [integral_congr_ae hae0]; simp
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  obtain ⟨_, hCY, _, _⟩ := linearMatrixSDE_L2_and_tendsto D N T
  obtain ⟨Cinc, hCinc_nn, hCinc⟩ := linearMatrixSDE_increment_L2_le D N T
  obtain ⟨CA, hCA_nn, hCA⟩ := integral_frobNormSq_stepGen_cube_le M N T
  let KE : ℝ := (Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ))
  let sumN : ℝ := ∑ k : κ, frobNormSq (N k)
  let sumNN : ℝ := ∑ k : κ, ∑ l : κ, frobNormSq (N k * N l)
  let sumMN : ℝ := ∑ k : κ, frobNormSq (M * N k + N k * M)
  have hsumN_nn : 0 ≤ sumN := Finset.sum_nonneg fun _ _ ↦ frobNormSq_nonneg _
  have hsumNN_nn : 0 ≤ sumNN :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ frobNormSq_nonneg _
  have hsumMN_nn : 0 ≤ sumMN := Finset.sum_nonneg fun _ _ ↦ frobNormSq_nonneg _
  let CT2 : ℝ := KE * ((Fintype.card κ : ℝ) ^ 2 * sumNN +
    (1 / 2 : ℝ) * (T : ℝ) * (Fintype.card κ : ℝ) * sumMN)
  let CW2 : ℝ := KE * ((1 / 2 : ℝ) * (T : ℝ) * frobNormSq (M * M) + (1 / 2 : ℝ) * KE * CA)
  have hCT2_nn : 0 ≤ CT2 := by positivity
  have hCW2_nn : 0 ≤ CW2 := by have := frobNormSq_nonneg (M * M); positivity
  let Λ : ℝ := 1 + 6 * (Fintype.card κ : ℝ) * sumN + 3 * (2 * (T : ℝ) + 1) * frobNormSq D
  let Γ : ℝ := 6 * CT2 + 6 * (Fintype.card κ : ℝ) * sumN * Cinc +
    3 * (2 * (T : ℝ) + 1) * (CW2 + frobNormSq D * Cinc)
  have hΛ_nn : 0 ≤ Λ := by have := frobNormSq_nonneg D; positivity
  have hΓ_nn : 0 ≤ Γ := by have := frobNormSq_nonneg D; positivity
  refine ⟨Γ * (T : ℝ) ^ 2 * Real.exp (Λ * (T : ℝ)), by positivity, fun n ↦ ?_⟩
  set h : ℝ := (T : ℝ) / (2 : ℝ) ^ n
  have hh_pos : 0 < h := by positivity
  have hh_nn : 0 ≤ h := hh_pos.le
  have hh_le_T : h ≤ (T : ℝ) := div_le_self hT_pos.le (one_le_pow₀ (by norm_num))
  let Δ (j : ℕ) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
    expScheme M N T n j ω - Y (dyadicTime T n j) ω
  have hY_lp (s : ℝ≥0) (hs : s ≤ T) (a b : ι) := (hCY s hs a b).1
  have hΔ_lp (j : ℕ) (hj : j ≤ 2 ^ n) (a b : ι) : MemLp (fun ω ↦ Δ j ω a b) 2 P :=
    (memLp_expScheme M N hr hgrowth T n hj a b).sub
      (hY_lp (dyadicTime T n j) (dyadicTime_le T n j) a b)
  have hstep_rec : ∀ j < 2 ^ n,
      ∫ ω, frobNormSq (Δ (j + 1) ω) ∂P ≤
        (1 + Λ * h) * (∫ ω, frobNormSq (Δ j ω) ∂P) + Γ * h ^ 2 := by
    intro j hj
    let U (ω : MultiWienerSpace κ) := expStepU M N T n j ω
    let V (ω : MultiWienerSpace κ) := expStepV M N T n j ω
    have hsplit (a b : ι) :
        (fun ω ↦ Δ (j + 1) ω a b) =ᵐ[P] fun ω ↦ Δ j ω a b + U ω a b + V ω a b :=
      expScheme_step_split M N T n j hj a b
    have horth (a b : ι) : ∫ ω, Δ j ω a b * U ω a b ∂P = 0 :=
      expScheme_step_orth M N hr hgrowth T n j hj
        (hY_lp (dyadicTime T n j) (dyadicTime_le T n j)) a b
    have hUV_u := expScheme_step_U_bound M N hr hgrowth T hY_lp hCinc n j hj
    have hU_lp : ∀ a b : ι, MemLp (fun ω ↦ U ω a b) 2 P := hUV_u.1
    have hU_bound : ∫ ω, frobNormSq (U ω) ∂P ≤
        3 * (Fintype.card κ : ℝ) * sumN * h * (∫ ω, frobNormSq (Δ j ω) ∂P) +
          3 * (CT2 + (Fintype.card κ : ℝ) * sumN * Cinc) * h ^ 2 := hUV_u.2
    have hUV_v := expScheme_step_V_bound M N hr hgrowth T hY_lp hCinc hCA n j hj
    have hV_lp : ∀ a b : ι, MemLp (fun ω ↦ V ω a b) 2 P := hUV_v.1
    have hV_bound : ∫ ω, frobNormSq (V ω) ∂P ≤
        3 * frobNormSq D * h ^ 2 * (∫ ω, frobNormSq (Δ j ω) ∂P) +
          3 * (CW2 + frobNormSq D * Cinc) * h ^ 3 := hUV_v.2
    have halg (x y z : ℝ) : (x + y + z) ^ 2 ≤
        (1 + h) * x ^ 2 + 2 * (x * y) + 2 * y ^ 2 + (2 + h⁻¹) * z ^ 2 := by
      have h2 : 2 * x * z ≤ h * x ^ 2 + h⁻¹ * z ^ 2 := by
        have hsq : 2 * h * x * z ≤ h ^ 2 * x ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (h * x - z)]
        have hdiv := div_le_div_of_nonneg_right hsq hh_pos.le
        have hne : h ≠ 0 := hh_pos.ne'
        field_simp at hdiv ⊢
        nlinarith
      nlinarith [sq_nonneg (y - z)]
    have hentry_rec (a b : ι) :
        ∫ ω, (Δ (j + 1) ω a b) ^ 2 ∂P ≤
          (1 + h) * (∫ ω, (Δ j ω a b) ^ 2 ∂P) + 2 * (∫ ω, (U ω a b) ^ 2 ∂P) +
          (2 + h⁻¹) * (∫ ω, (V ω a b) ^ 2 ∂P) := by
      have hΔ_sq := (hΔ_lp j hj.le a b).integrable_sq
      have hU_sq := (hU_lp a b).integrable_sq
      have hV_sq := (hV_lp a b).integrable_sq
      have hΔU : Integrable (fun ω ↦ Δ j ω a b * U ω a b) P :=
        (hΔ_lp j hj.le a b).integrable_mul (hU_lp a b)
      have ha1 : Integrable (fun ω ↦ (1 + h) * (Δ j ω a b) ^ 2 + 2 * (Δ j ω a b * U ω a b)) P :=
        (hΔ_sq.const_mul _).add (hΔU.const_mul 2)
      have ha2 : Integrable (fun ω ↦ (1 + h) * (Δ j ω a b) ^ 2 + 2 * (Δ j ω a b * U ω a b) +
          2 * (U ω a b) ^ 2) P := ha1.add (hU_sq.const_mul 2)
      calc ∫ ω, (Δ (j + 1) ω a b) ^ 2 ∂P
          ≤ ∫ ω, ((1 + h) * (Δ j ω a b) ^ 2 + 2 * (Δ j ω a b * U ω a b) +
              2 * (U ω a b) ^ 2 + (2 + h⁻¹) * (V ω a b) ^ 2) ∂P :=
            integral_mono_ae (hΔ_lp (j + 1) hj a b).integrable_sq (ha2.add (hV_sq.const_mul _))
              ((hsplit a b).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; exact halg _ _ _)
        _ = (1 + h) * (∫ ω, (Δ j ω a b) ^ 2 ∂P) + 2 * (∫ ω, Δ j ω a b * U ω a b ∂P) +
              2 * (∫ ω, (U ω a b) ^ 2 ∂P) + (2 + h⁻¹) * (∫ ω, (V ω a b) ^ 2 ∂P) := by
            rw [integral_add ha2 (hV_sq.const_mul _), integral_add ha1 (hU_sq.const_mul 2),
              integral_add (hΔ_sq.const_mul _) (hΔU.const_mul 2),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        _ = (1 + h) * (∫ ω, (Δ j ω a b) ^ 2 ∂P) + 2 * (∫ ω, (U ω a b) ^ 2 ∂P) +
              (2 + h⁻¹) * (∫ ω, (V ω a b) ^ 2 ∂P) := by rw [horth a b]; ring
    have hsum_step : ∫ ω, frobNormSq (Δ (j + 1) ω) ∂P ≤
        (1 + h) * (∫ ω, frobNormSq (Δ j ω) ∂P) + 2 * (∫ ω, frobNormSq (U ω) ∂P) +
        (2 + h⁻¹) * (∫ ω, frobNormSq (V ω) ∂P) := by
      rw [integral_frobNormSq_eq_sum (hΔ_lp (j + 1) hj),
        integral_frobNormSq_eq_sum (hΔ_lp j hj.le),
        integral_frobNormSq_eq_sum hU_lp, integral_frobNormSq_eq_sum hV_lp]
      calc ∑ a : ι, ∑ b : ι, ∫ ω, (Δ (j + 1) ω a b) ^ 2 ∂P
          ≤ ∑ a : ι, ∑ b : ι, ((1 + h) * (∫ ω, (Δ j ω a b) ^ 2 ∂P) +
              2 * (∫ ω, (U ω a b) ^ 2 ∂P) + (2 + h⁻¹) * (∫ ω, (V ω a b) ^ 2 ∂P)) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry_rec a b
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hΔ_nn : 0 ≤ ∫ ω, frobNormSq (Δ j ω) ∂P := integral_nonneg fun _ ↦ frobNormSq_nonneg _
    have hfD_nn : 0 ≤ frobNormSq D := frobNormSq_nonneg D
    have hcombine : ∀ {aΔ1 aΔ aU aV fD cK : ℝ},
        0 ≤ aΔ → 0 ≤ fD → 0 ≤ cK →
        aΔ1 ≤ (1 + h) * aΔ + 2 * aU + (2 + h⁻¹) * aV →
        aU ≤ 3 * cK * sumN * h * aΔ + 3 * (CT2 + cK * sumN * Cinc) * h ^ 2 →
        aV ≤ 3 * fD * h ^ 2 * aΔ + 3 * (CW2 + fD * Cinc) * h ^ 3 →
        aΔ1 ≤ (1 + (1 + 6 * cK * sumN + 3 * (2 * (T : ℝ) + 1) * fD) * h) * aΔ +
          (6 * CT2 + 6 * cK * sumN * Cinc +
            3 * (2 * (T : ℝ) + 1) * (CW2 + fD * Cinc)) * h ^ 2 := by
      intro aΔ1 aΔ aU aV fD cK haΔ hfD hcK h1 h2 h3
      have hmul2 : (2 + h⁻¹) * h ^ 2 ≤ (2 * (T : ℝ) + 1) * h := by
        have hne : h ≠ 0 := hh_pos.ne'
        have heq : (2 + h⁻¹) * h ^ 2 = (2 * h + 1) * h := by field_simp
        rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith [hh_le_T]) hh_nn
      have hmul3 : (2 + h⁻¹) * h ^ 3 ≤ (2 * (T : ℝ) + 1) * h ^ 2 := by
        have hne : h ≠ 0 := hh_pos.ne'
        have heq : (2 + h⁻¹) * h ^ 3 = (2 * h + 1) * h ^ 2 := by field_simp
        rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith [hh_le_T]) (sq_nonneg h)
      have hV1 : (2 + h⁻¹) * aV ≤
          3 * fD * aΔ * ((2 + h⁻¹) * h ^ 2) + 3 * (CW2 + fD * Cinc) * ((2 + h⁻¹) * h ^ 3) := by
        have hmulV := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 + h⁻¹)
        linarith only [hmulV]
      have ht1 : 3 * fD * aΔ * ((2 + h⁻¹) * h ^ 2) ≤
          3 * fD * aΔ * ((2 * (T : ℝ) + 1) * h) :=
        mul_le_mul_of_nonneg_left hmul2 (by positivity)
      have ht2 : 3 * (CW2 + fD * Cinc) * ((2 + h⁻¹) * h ^ 3) ≤
          3 * (CW2 + fD * Cinc) * ((2 * (T : ℝ) + 1) * h ^ 2) :=
        mul_le_mul_of_nonneg_left hmul3 (by positivity)
      linarith only [h1, h2, hV1, ht1, ht2]
    exact hcombine hΔ_nn hfD_nn (Nat.cast_nonneg _) hsum_step hU_bound hV_bound
  have h0 : ∫ ω, frobNormSq (Δ 0 ω) ∂P ≤ 0 := by
    have hae0 : (fun ω ↦ frobNormSq (Δ 0 ω)) =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hY0_ae a b] with ω hω
      have hmat : Δ 0 ω = 0 := by ext a b; simp [Δ, dyadicTime_zero, hω a b]
      simp [hmat]
    rw [integral_congr_ae hae0]; simp
  intro j hj
  have hgron := discrete_gronwall (a := fun m ↦ ∫ ω, frobNormSq (Δ m ω) ∂P)
    (mul_nonneg hΛ_nn hh_nn) (mul_nonneg hΓ_nn (sq_nonneg h)) h0 hstep_rec j hj
  have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hj
  have hpow : (1 + Λ * h) ^ j ≤ Real.exp (Λ * (T : ℝ)) := by
    calc (1 + Λ * h) ^ j
        ≤ (Real.exp (Λ * h)) ^ j :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Λ * h)]) j
      _ = Real.exp ((j : ℝ) * (Λ * h)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (Λ * (T : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h2n : (2 : ℝ) ^ n * h = (T : ℝ) := by
            dsimp only [h]; exact mul_div_cancel₀ _ (by positivity)
          have hle : (j : ℝ) * (Λ * h) ≤ (2 : ℝ) ^ n * (Λ * h) :=
            mul_le_mul_of_nonneg_right hj_le (by positivity)
          nlinarith
  have hjb : (j : ℝ) * (Γ * h ^ 2) ≤ Γ * (T : ℝ) ^ 2 / (2 : ℝ) ^ n := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have heq : (2 : ℝ) ^ n * (Γ * h ^ 2) = Γ * (T : ℝ) ^ 2 / (2 : ℝ) ^ n := by
      dsimp only [h]; field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hj_le (mul_nonneg hΓ_nn (sq_nonneg h))
  calc ∫ ω, frobNormSq (Δ j ω) ∂P
      ≤ (j : ℝ) * (Γ * h ^ 2) * (1 + Λ * h) ^ j := hgron
    _ ≤ (Γ * (T : ℝ) ^ 2 / (2 : ℝ) ^ n) * Real.exp (Λ * (T : ℝ)) :=
        mul_le_mul hjb hpow (pow_nonneg (by positivity) _) (by positivity)
    _ = Γ * (T : ℝ) ^ 2 * Real.exp (Λ * (T : ℝ)) / (2 : ℝ) ^ n := by ring

/-- $L^2$ convergence of the terminal dyadic exponential scheme `expScheme M N T n (2 ^ n)` to
`linearMatrixSDE (M + ½ ∑_k N_k^2) N T`. -/
theorem tendsto_integral_frobNormSq_expScheme_sub_linearMatrixSDE (M : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, frobNormSq (expScheme M N T n (2 ^ n) ω -
        linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N T ω)
        ∂(multiWienerMeasure κ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_expScheme_L2_error_bound M N hr hgrowth T
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ frobNormSq_nonneg _)
    (fun n ↦ by simpa only [dyadicTime_last] using hC n (2 ^ n) le_rfl) ?_
  have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [div_eq_mul_inv, inv_pow] using h2.const_mul C

/-- Almost-sure convergence of the terminal dyadic exponential scheme `expScheme M N T n (2 ^ n)`
to `linearMatrixSDE (M + ½ ∑_k N_k^2) N T` at any fixed horizon `T : ℝ≥0`. -/
theorem ae_tendsto_expScheme_linearMatrixSDE (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Tendsto (fun n ↦ expScheme M N T n (2 ^ n) ω) atTop
        (𝓝 (linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N T ω)) := by
  let P := multiWienerMeasure κ
  let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  let Y := linearMatrixSDE D N
  obtain ⟨C, _, hC⟩ := exists_expScheme_L2_error_bound M N hr hgrowth T
  obtain ⟨_, hCY, _, _⟩ := linearMatrixSDE_L2_and_tendsto D N T
  let f (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    frobNormSq (expScheme M N T n (2 ^ n) ω - Y T ω)
  have hf_int (n : ℕ) : Integrable (f n) P := by
    simp_rw [f, frobNormSq_apply]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        ((memLp_expScheme M N hr hgrowth T n le_rfl a b).sub (hCY T le_rfl a b).1).integrable_sq
  have hsum_fin : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂P) ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal]
    have hle : ∑' n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P ≤
        ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ n) := by
      refine tsum_le_tsum fun n ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (.of_forall fun _ ↦ frobNormSq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [dyadicTime_last] using hC n (2 ^ n) le_rfl)
    have hgeom : ∑' n : ℕ, ENNReal.ofReal (C / (2 : ℝ) ^ n) < ∞ := by
      have hsumm : Summable (fun n : ℕ ↦ C / (2 : ℝ) ^ n) := by
        simpa [div_eq_mul_inv, inv_pow] using
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt hgeom).ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
    (hf_int n).aemeasurable.ennreal_ofReal) hsum_fin] with ω hω
  have hsumm_ω : Summable (fun n ↦ f n ω) := by
    refine summable_of_sum_le (c := (∑' n, ENNReal.ofReal (f n ω)).toReal)
      (fun n ↦ frobNormSq_nonneg _) fun s ↦ ?_
    have hle : ENNReal.ofReal (∑ n ∈ s, f n ω) ≤ ∑' n, ENNReal.ofReal (f n ω) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ frobNormSq_nonneg _]
      exact sum_le_tsum s
    exact ENNReal.ofReal_le_iff_le_toReal hω.ne |>.mp hle
  have hlim0 : Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := hsumm_ω.tendsto_atTop_zero
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hlim0) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N0, fun n hn ↦ ?_⟩
  have hfn : f n ω < ε ^ 2 := by
    have := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNormSq_nonneg _)] at this
    exact this
  have hsq : (expScheme M N T n (2 ^ n) ω a b - Y T ω a b) ^ 2 < ε ^ 2 :=
    (sq_entry_le_frobNormSq (expScheme M N T n (2 ^ n) ω - Y T ω) a b).trans_lt hfn
  rw [Real.dist_eq]
  nlinarith [sq_abs (expScheme M N T n (2 ^ n) ω a b - Y T ω a b),
    abs_nonneg (expScheme M N T n (2 ^ n) ω a b - Y T ω a b)]

end DyadicExpScheme

end ProbabilityTheory
