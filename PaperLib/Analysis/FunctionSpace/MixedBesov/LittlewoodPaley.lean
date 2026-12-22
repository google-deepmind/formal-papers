module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import PaperLib.Analysis.Fourier.TorusGaussianWindow
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.FunctionSpace.MixedBesov.RademacherMultiplier
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane

/-!
# Multivariate Periodic Littlewood–Paley Inequality

Multivariate periodic Littlewood–Paley $L^q$ upper bounds on the $d$-dimensional unit torus
`UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with Haar probability measure `volume`, proved
under standard Lean axioms:

- **Trigonometric polynomial Littlewood–Paley $L^q$ upper bound**
  (`exists_eLpNorm_le_mixedDyadic_l2_trigPoly`): for $d \ge 1$ and $2 \le q < \infty$, combining
  the $L^{q'}$ fattened square-function estimate (via `exists_rademacher_mixedDyadic_eLpNorm_le`
  and `product_khintchine_lower_bound`) with duality and Minkowski's inequality in
  $L^{q/2}(\mathbb{T}^d)$ yields
  $\|f\|_{L^q(\mathbb{T}^d)} \le C_q (\sum_j \|\Delta_j f\|_{L^q(\mathbb{T}^d)}^2)^{1/2}$.
- **Continuous function extension** (`exists_eLpNorm_le_mixedDyadic_l2`): extends the bound to
  all continuous functions $f : \mathbb{T}^d \to \mathbb{C}$ with absolutely summable Fourier
  coefficients via dyadic box truncations and tail estimates.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 0. Utility Lemmas -/

private lemma norm_mFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [AddCircle.fourier_apply]

private lemma eLpNorm_le_ofReal_of_bound {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ x, ‖f x‖ ≤ M) : eLpNorm f p volume ≤ ENNReal.ofReal M := by
  refine (eLpNorm_mono_real hf.aestronglyMeasurable hpt).trans ?_
  rw [eLpNorm_const M hp0 (NeZero.ne volume)]
  simp [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hM]

private lemma sum_sq_le_sq_sum_ennreal {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ^ (2 : ℝ) ≤ (∑ i ∈ s, a i) ^ (2 : ℝ) := by
  have h2 : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z * z := fun z ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  simp_rw [h2]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    calc
      a x * a x + ∑ i ∈ t, a i * a i ≤ a x * a x + (∑ i ∈ t, a i) * (∑ i ∈ t, a i) :=
        add_le_add_right ih _
      _ ≤ (a x + ∑ i ∈ t, a i) * (a x + ∑ i ∈ t, a i) := by
        rw [add_mul, mul_add, mul_add]
        exact add_le_add (le_self_add) (le_add_self)

private lemma sum_piFinset_range_eq_univ {d J : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin d → ℕ) → M) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J), g j =
      ∑ j : Fin d → Fin J, g (fun i ↦ (j i).val) :=
  Finset.sum_bij (fun j hj i ↦ ⟨j i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hj) i)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ by ext i; exact congr_arg Fin.val (congr_fun h i))
    (fun j _ ↦ ⟨fun i ↦ (j i).val, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (j i).isLt,
      by ext i; rfl⟩)
    (fun _ _ ↦ rfl)

private lemma mixedDyadicBlock_torusTrigPoly {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) (j : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    mixedDyadicBlock φ j (torusTrigPoly s c) =
      torusTrigPoly s (fun k ↦ (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * c k) := by
  refine eq_of_mFourierCoeff_eq_of_continuous (continuous_mixedDyadicBlock _ _ _)
    (continuous_torusTrigPoly _ _) fun k ↦ ?_
  rw [mFourierCoeff_mixedDyadicBlock hφ, mFourierCoeff_torusTrigPoly, mFourierCoeff_torusTrigPoly]
  split_ifs <;> ring

private lemma card_units_int : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [Fintype.card, huniv, Finset.card_pair (by decide : (1 : ℤˣ) ≠ -1)]

/-! ### 1. Fattened Square-Function Estimate and Littlewood–Paley Upper Bound -/

section LittlewoodPaleyUpper

private def fattenedDyadic (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (if 1 ≤ n then φ (n - 1) x else 0) + φ n x + φ (n + 1) x

private lemma fattenedDyadic_eq_one_of_ne_zero {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} {x : ℝ} (hne : φ n x ≠ 0) : fattenedDyadic φ n x = 1 := by
  have hhi : |x| ≤ (2 : ℝ) ^ ((n : ℤ) + 1) :=
    (hφ.mem_tsupport_bounds (subset_tsupport (φ n) hne)).2
  have hlo : 1 ≤ n → (2 : ℝ) ^ ((n : ℤ) - 1) < |x| := fun hn ↦ by
    by_contra hle; push Not at hle; exact hne (hφ.eq_zero_of_abs_le hn hle)
  let s : Finset ℕ := if 1 ≤ n then {n - 1, n, n + 1} else {0, 1}
  have hsum_eq : ∑ m ∈ s, φ m x = 1 := by
    refine (hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_).unique (hφ.hasSum x)
    by_cases hn : 1 ≤ n
    · have hm' : m ≠ n - 1 ∧ m ≠ n ∧ m ≠ n + 1 := by simpa [s, hn] using hm
      by_cases hgt : n + 2 ≤ m
      · exact hφ.eq_zero_of_abs_le (by omega)
          (hhi.trans (zpow_le_zpow_right₀ one_le_two (by omega)))
      · exact hφ.eq_zero_of_abs_gt
          ((zpow_le_zpow_right₀ one_le_two (by omega)).trans_lt (hlo hn))
    · have hn0 : n = 0 := by omega
      subst hn0; have hm' : m ≠ 0 ∧ m ≠ 1 := by simpa [s] using hm
      exact hφ.eq_zero_of_abs_le (by omega)
        (hhi.trans (zpow_le_zpow_right₀ one_le_two (by omega)))
  rw [← hsum_eq]; unfold fattenedDyadic
  by_cases hn : 1 ≤ n
  · simp only [s, hn, ite_true]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_singleton]; ring
  · have hn0 : n = 0 := by omega
    subst hn0; simp only [s, show ¬ (1 ≤ (0 : ℕ)) by omega, ite_false, zero_add]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma mul_fattenedDyadic {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) (n : ℕ) (x : ℝ) :
    φ n x * fattenedDyadic φ n x = φ n x := by
  by_cases h : φ n x = 0
  · simp [h]
  · rw [fattenedDyadic_eq_one_of_ne_zero hφ h, mul_one]

private def fattenedBlockTrigPoly {d : ℕ} (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  torusTrigPoly s (fun k ↦ (∏ i : Fin d, (fattenedDyadic φ (j i) (k i : ℝ) : ℂ)) * c k)

private def shiftWeight (J : ℕ) (t : Fin 3) (ε₁ : ℕ → ℝ) (m : ℕ) : ℝ :=
  match t with
  | ⟨0, _⟩ => if m + 1 < J then ε₁ (m + 1) else 0
  | ⟨1, _⟩ => if m < J then ε₁ m else 0
  | ⟨2, _⟩ => if 1 ≤ m then ε₁ (m - 1) else 0

private lemma abs_shiftWeight_le {J : ℕ} (t : Fin 3) {ε₁ : ℕ → ℝ}
    (hε : ∀ j, |ε₁ j| ≤ 1) (m : ℕ) : |shiftWeight J t ε₁ m| ≤ 1 := by
  fin_cases t <;> simp only [shiftWeight] <;> split_ifs <;> simp [hε]

private lemma sum_fattened_eq_sum_shift (φ : ℕ → ℝ → ℝ) (J : ℕ) (ε₁ : ℕ → ℝ) (x : ℝ) :
    ∑ j ∈ Finset.range J, ε₁ j * fattenedDyadic φ j x =
      ∑ t : Fin 3, ∑ m ∈ Finset.range (J + 1), shiftWeight J t ε₁ m * φ m x := by
  rw [Fin.sum_univ_three]
  simp only [fattenedDyadic, mul_add, Finset.sum_add_distrib]
  have h0 : ∑ j ∈ Finset.range J, ε₁ j * (if 1 ≤ j then φ (j - 1) x else 0) =
      ∑ m ∈ Finset.range (J + 1), shiftWeight J 0 ε₁ m * φ m x := by
    cases J with
    | zero => simp [shiftWeight]
    | succ J =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [shiftWeight, show ¬ (1 ≤ (0 : ℕ)) by omega, show ¬ (J + 1 + 1 < J + 1) by omega,
        show ¬ (J + 1 < J + 1) by omega, ite_false, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun m hm ↦ by
        simp [Nat.succ_lt_succ (Finset.mem_range.mp hm)]
  have h1 : ∑ j ∈ Finset.range J, ε₁ j * φ j x =
      ∑ m ∈ Finset.range (J + 1), shiftWeight J 1 ε₁ m * φ m x := by
    rw [Finset.sum_range_succ]
    simp only [shiftWeight, lt_self_iff_false, ite_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
  have h2 : ∑ j ∈ Finset.range J, ε₁ j * φ (j + 1) x =
      ∑ m ∈ Finset.range (J + 1), shiftWeight J 2 ε₁ m * φ m x := by
    rw [Finset.sum_range_succ']; simp [shiftWeight]
  rw [h0, h1, h2]

private lemma exists_rademacher_fattened_eLpNorm_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (ε : Fin d → ℕ → ℝ), (∀ i j, |ε i j| ≤ 1) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        eLpNorm (fun x ↦ ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J),
            ((∏ i, ε i (j i) : ℝ) : ℂ) *
              fattenedBlockTrigPoly canonicalDyadicUnityDecomp j s c x) p volume ≤
          ENNReal.ofReal C * eLpNorm (torusTrigPoly s c) p volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_rademacher_mixedDyadic_eLpNorm_le (d := d) hd hp hp_top
  refine ⟨(3 : ℝ) ^ d * C₀, by positivity, fun J ε hε s c ↦ ?_⟩
  let φ := canonicalDyadicUnityDecomp
  let G : (Fin d → Fin 3) → UnitAddTorus (Fin d) → ℂ := fun σ x ↦
    ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (J + 1)),
      ((∏ i, shiftWeight J (σ i) (ε i) (m i) : ℝ) : ℂ) *
        mixedDyadicBlock φ m (torusTrigPoly s c) x
  have hdecomp : (fun x ↦ ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J),
        ((∏ i, ε i (j i) : ℝ) : ℂ) * fattenedBlockTrigPoly φ j s c x) =
      ∑ σ : Fin d → Fin 3, G σ := by
    ext x
    rw [Finset.sum_apply]
    have hfactor : ∀ (M : ℕ) (w : Fin d → ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (k : Fin d → ℤ),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range M),
            ((∏ i, w i (j i) : ℝ) : ℂ) * ∏ i : Fin d, (ψ (j i) (k i : ℝ) : ℂ) =
          ∏ i : Fin d, ((∑ j ∈ Finset.range M, w i j * ψ j (k i : ℝ) : ℝ) : ℂ) := by
      intro M w ψ k
      rw [sum_piFinset_range_eq_univ]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hpf : ∏ i : Fin d, ∑ j ∈ Finset.range M, (w i j : ℂ) * (ψ j (k i : ℝ) : ℂ) =
          ∏ i : Fin d, ∑ j : Fin M, (w i j.val : ℂ) * (ψ j.val (k i : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun i _ ↦
          (Fin.sum_univ_eq_sum_range (fun j ↦ (w i j : ℂ) * (ψ j (k i : ℝ) : ℂ)) M).symm
      rw [hpf, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; rw [← Finset.prod_mul_distrib]
    have hL : ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J),
          ((∏ i, ε i (j i) : ℝ) : ℂ) * fattenedBlockTrigPoly φ j s c x =
        ∑ k ∈ s, (∏ i : Fin d,
          ((∑ j ∈ Finset.range J, ε i j * fattenedDyadic φ j (k i : ℝ) : ℝ) : ℂ)) *
            (c k * mFourier k x) := by
      simp only [fattenedBlockTrigPoly, torusTrigPoly_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hfactor J ε (fattenedDyadic φ) k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : ∑ σ : Fin d → Fin 3, G σ x =
        ∑ k ∈ s, (∑ σ : Fin d → Fin 3, ∏ i : Fin d,
          ((∑ m ∈ Finset.range (J + 1),
            shiftWeight J (σ i) (ε i) m * φ m (k i : ℝ) : ℝ) : ℂ)) *
            (c k * mFourier k x) := by
      have hG : ∀ σ : Fin d → Fin 3, G σ x =
          ∑ k ∈ s, (∏ i : Fin d,
            ((∑ m ∈ Finset.range (J + 1),
              shiftWeight J (σ i) (ε i) m * φ m (k i : ℝ) : ℝ) : ℂ)) *
              (c k * mFourier k x) := by
        intro σ
        dsimp only [G]
        simp_rw [mixedDyadicBlock_torusTrigPoly (φ := φ) isDyadicUnityDecomp_canonical,
          torusTrigPoly_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hfactor (J + 1) (fun i ↦ shiftWeight J (σ i) (ε i)) φ k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      simp_rw [hG]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hL, hR]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; simp_rw [sum_fattened_eq_sum_shift φ J]
    simp only [Complex.ofReal_sum, Fintype.prod_sum]
  rw [hdecomp]
  calc
    eLpNorm (∑ σ : Fin d → Fin 3, G σ) p volume
        ≤ ∑ σ : Fin d → Fin 3, eLpNorm (G σ) p volume := eLpNorm_sum_le hp.le
    _ ≤ ∑ _σ : Fin d → Fin 3, ENNReal.ofReal C₀ * eLpNorm (torusTrigPoly s c) p volume :=
          Finset.sum_le_sum fun σ _ ↦ hC₀ (J + 1) (fun i ↦ shiftWeight J (σ i) (ε i))
            (fun i m ↦ abs_shiftWeight_le (σ i) (hε i) m) s c
    _ = ENNReal.ofReal ((3 : ℝ) ^ d * C₀) * eLpNorm (torusTrigPoly s c) p volume := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp

private lemma exists_eLpNorm_fattened_sqrt_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      eLpNorm (fun x ↦ Real.sqrt (∑ j : Fin d → Fin J,
          ‖fattenedBlockTrigPoly canonicalDyadicUnityDecomp (fun i ↦ (j i).val) s c x‖ ^ 2))
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  have hp_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨C_fat, hC_fat_pos, hC_fat⟩ := exists_rademacher_fattened_eLpNorm_le hd hp_gt1 hp_top
  set K : ℝ := (TauCeti.kahaneConst p 2 : ℝ)
  have hK_pos : 0 < K := TauCeti.kahaneConst_pos p 2
  refine ⟨K ^ d * C_fat, by positivity, fun J s c ↦ ?_⟩
  let φ := canonicalDyadicUnityDecomp
  let S : UnitAddTorus (Fin d) → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin d → Fin J, ‖fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x‖ ^ 2)
  have hS_cont : Continuous S := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ ↦ ((continuous_torusTrigPoly _ _).norm).pow 2)
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hS_cont.aestronglyMeasurable, htoReal]
  have hpt : ∀ x, ‖S x‖ₑ ^ p ≤
      ENNReal.ofReal ((K ^ d) ^ p * ((2 : ℝ) ^ (d * J))⁻¹) *
        ∑ ε : Fin d → Fin J → ℤˣ,
          ‖∑ j : Fin d → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) *
            fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x‖ₑ ^ p := fun x ↦ by
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      (product_khintchine_lower_bound hp1.le hp2
        (fun j : Fin d → Fin J ↦ fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x)) hp_pos.le
    conv_rhs at hpow =>
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [← Real.sqrt_eq_rpow] at hpow
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp_pos.le]
    refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hfat_cont : ∀ j : Fin d → ℕ, Continuous (fattenedBlockTrigPoly φ j s c) := fun _ ↦
    continuous_torusTrigPoly _ _
  have hsum_cont : ∀ ε : Fin d → Fin J → ℤˣ,
      Continuous (fun x ↦ ∑ j : Fin d → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) *
        fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x) := fun _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hfat_cont _)
  have hint_eps : ∀ ε : Fin d → Fin J → ℤˣ,
      ∫⁻ x, ‖∑ j : Fin d → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) *
          fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x‖ₑ ^ p ≤
        (ENNReal.ofReal C_fat * eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume) ^ p := by
    intro ε
    let ε_ext : Fin d → ℕ → ℝ := fun i m ↦ if hm : m < J then ((ε i ⟨m, hm⟩ : ℤ) : ℝ) else 0
    have hε_ext : ∀ i m, |ε_ext i m| ≤ 1 := fun i m ↦ by
      simp only [ε_ext]; split_ifs with hm
      · rcases Int.units_eq_one_or (ε i ⟨m, hm⟩) with h | h <;> simp [h]
      · simp
    have hfun_eq : (fun x ↦ ∑ j : Fin d → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) *
          fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x) =
        fun x ↦ ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J),
          ((∏ i, ε_ext i (j i) : ℝ) : ℂ) * fattenedBlockTrigPoly φ j s c x := by
      ext x; rw [sum_piFinset_range_eq_univ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [ε_ext, (j i).isLt]
    have hbd := hC_fat J ε_ext hε_ext s c
    rw [← hfun_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (hsum_cont ε).aestronglyMeasurable, htoReal] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  have hint : ∫⁻ x, ‖S x‖ₑ ^ p ≤
      (ENNReal.ofReal (K ^ d * C_fat) *
        eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume) ^ p := by
    calc ∫⁻ x, ‖S x‖ₑ ^ p
        ≤ ENNReal.ofReal ((K ^ d) ^ p * ((2 : ℝ) ^ (d * J))⁻¹) *
            ∑ ε : Fin d → Fin J → ℤˣ, ∫⁻ x,
              ‖∑ j : Fin d → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) *
                fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s c x‖ₑ ^ p := by
          refine (MeasureTheory.lintegral_mono hpt).trans_eq ?_
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            MeasureTheory.lintegral_finsetSum _ fun ε _ ↦
              ((hsum_cont ε).eNorm.measurable).pow_const p]
      _ ≤ ENNReal.ofReal ((K ^ d) ^ p * ((2 : ℝ) ^ (d * J))⁻¹) *
            ∑ _ε : Fin d → Fin J → ℤˣ,
              (ENNReal.ofReal C_fat *
                eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume) ^ p := by
          gcongr with ε; exact hint_eps ε
      _ = (ENNReal.ofReal (K ^ d * C_fat) *
            eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          have hcard : (Fintype.card (Fin d → Fin J → ℤˣ) : ℝ≥0∞) =
              ENNReal.ofReal ((2 : ℝ) ^ (d * J)) := by
            simp only [Fintype.card_fun, Fintype.card_fin, card_units_int, ← pow_mul, mul_comm J d]
            rw [ENNReal.ofReal_pow zero_le_two]; simp
          rw [hcard, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
            inv_mul_cancel₀ (by positivity), mul_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, mul_assoc]
  calc (∫⁻ x, ‖S x‖ₑ ^ p) ^ (1 / p)
      ≤ ((ENNReal.ofReal (K ^ d * C_fat) *
          eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (K ^ d * C_fat) *
          eLpNorm (torusTrigPoly s c) (ENNReal.ofReal p) volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma integral_torusTrigPoly_mul_conj_eq_sum_blocks {d : ℕ}
    {s₁ s₂ : Finset (Fin d → ℤ)} {c₁ c₂ : (Fin d → ℤ) → ℂ} {N : ℕ}
    (hN : ∀ k ∈ s₁, ∀ i : Fin d, |(k i : ℝ)| ≤ (2 : ℝ) ^ N) :
    ∫ x : UnitAddTorus (Fin d), torusTrigPoly s₁ c₁ x * conj (torusTrigPoly s₂ c₂ x) =
      ∑ j : Fin d → Fin (N + 1),
        ∫ x : UnitAddTorus (Fin d),
          mixedDyadicBlock canonicalDyadicUnityDecomp (fun i ↦ (j i).val)
              (torusTrigPoly s₁ c₁) x *
            conj (fattenedBlockTrigPoly canonicalDyadicUnityDecomp (fun i ↦ (j i).val)
              s₂ c₂ x) := by
  let φ := canonicalDyadicUnityDecomp
  rw [integral_torusTrigPoly_mul_conj]
  have hrhs : ∀ j : Fin d → Fin (N + 1),
      ∫ x, mixedDyadicBlock φ (fun i ↦ (j i).val) (torusTrigPoly s₁ c₁) x *
          conj (fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x) =
        ∑ k ∈ s₁ ∩ s₂, (c₁ k * conj (c₂ k)) * ∏ i : Fin d, (φ (j i).val (k i : ℝ) : ℂ) := by
    intro j
    rw [mixedDyadicBlock_torusTrigPoly (φ := φ) isDyadicUnityDecomp_canonical]
    unfold fattenedBlockTrigPoly
    rw [integral_torusTrigPoly_mul_conj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_prod, Complex.conj_ofReal]
    have hprod : (∏ i : Fin d, (φ (j i).val (k i : ℝ) : ℂ)) *
        (∏ i : Fin d, (fattenedDyadic φ (j i).val (k i : ℝ) : ℂ)) =
        ∏ i : Fin d, (φ (j i).val (k i : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_mul, mul_fattenedDyadic isDyadicUnityDecomp_canonical]
    calc (∏ i, (φ (j i).val (k i : ℝ) : ℂ)) * c₁ k *
          ((∏ i, (fattenedDyadic φ (j i).val (k i : ℝ) : ℂ)) * conj (c₂ k))
        = (c₁ k * conj (c₂ k)) * ((∏ i, (φ (j i).val (k i : ℝ) : ℂ)) *
            (∏ i, (fattenedDyadic φ (j i).val (k i : ℝ) : ℂ))) := by ring
      _ = (c₁ k * conj (c₂ k)) * ∏ i, (φ (j i).val (k i : ℝ) : ℂ) := by rw [hprod]
  rw [Finset.sum_congr rfl fun j _ ↦ hrhs j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_sum]
  have h1 : (∑ j : Fin d → Fin (N + 1), ∏ i : Fin d, (φ (j i).val (k i : ℝ) : ℂ)) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin d) (m : Fin (N + 1)) ↦ (φ m.val (k i : ℝ) : ℂ))]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range (fun n ↦ φ n (k i : ℝ)) (N + 1),
      isDyadicUnityDecomp_canonical.sum_finset_eq_one (hN k (Finset.mem_inter.mp hk).1 i),
      Complex.ofReal_one]
  rw [h1, mul_one]

/-- **Multivariate periodic Littlewood–Paley upper bound on trigonometric polynomials**: for
$d \ge 1$ and $2 \le q < \infty$, there exists $C > 0$ depending only on $d$ and $q$ such that
every trigonometric polynomial $f$ satisfies
$\|f\|_{L^q(\mathbb{T}^d)} \le C \left(\sum_j \|\Delta_j f\|_{L^q(\mathbb{T}^d)}^2\right)^{1/2}$. -/
theorem exists_eLpNorm_le_mixedDyadic_l2_trigPoly {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      eLpNorm (torusTrigPoly s c) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          (∑' j : Fin d → ℕ,
            (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j (torusTrigPoly s c))
              (ENNReal.ofReal q) volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < q := by linarith
  let p : ℝ := q / (q - 1)
  have hp_pos : 0 < p := div_pos hq_pos (by linarith)
  have hp1 : 1 < p := by rw [one_lt_div (by linarith)]; linarith
  have hp2 : p ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hqp : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]; refine ⟨by linarith, ?_⟩; simp only [p]; field_simp; ring
  obtain ⟨C, hC_pos, hC_sq⟩ := exists_eLpNorm_fattened_sqrt_le (d := d) hd hp1 hp2
  refine ⟨C, hC_pos, fun s c ↦ ?_⟩
  let φ := canonicalDyadicUnityDecomp
  let f := torusTrigPoly s c
  have hf_cont : Continuous f := continuous_torusTrigPoly s c
  let q_e : ℝ≥0∞ := ENNReal.ofReal q
  let p_e : ℝ≥0∞ := ENNReal.ofReal p
  have hq_e0 : q_e ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_e0 : p_e ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q_e ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hp_top : p_e ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq_toR : q_e.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hp_toR : p_e.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have : Fact (1 ≤ p_e) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  by_cases hf0 : eLpNorm f q_e volume = 0
  · rw [hf0]; exact zero_le
  have hf_ne_top : eLpNorm f q_e volume ≠ (∞ : ℝ≥0∞) :=
    (hf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  let N : ℕ := s.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
  have hN : ∀ k ∈ s, ∀ i : Fin d, |(k i : ℝ)| ≤ (2 : ℝ) ^ N := fun k hk i ↦ by
    have hle : (k i).natAbs ≤ N :=
      (Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) hk)
    rw [show |(k i : ℝ)| = ((k i).natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp]
    exact_mod_cast hle.trans Nat.lt_two_pow_self.le
  let S_f : UnitAddTorus (Fin d) → ℝ := fun x ↦
    Real.sqrt (∑ j : Fin d → Fin (N + 1), ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2)
  have hSf_cont : Continuous S_f := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun j _ ↦ ((continuous_mixedDyadicBlock _ _ _).norm).pow 2)
  have hSf_ne_top : eLpNorm S_f q_e volume ≠ (∞ : ℝ≥0∞) :=
    (hSf_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_ne_top
  have hpair : ∀ (s₂ : Finset (Fin d → ℤ)) (c₂ : (Fin d → ℤ) → ℂ),
      ‖∫ x, f x * conj (torusTrigPoly s₂ c₂ x)‖ₑ ≤
        ENNReal.ofReal C * eLpNorm S_f q_e volume * eLpNorm (torusTrigPoly s₂ c₂) p_e volume := by
    intro s₂ c₂
    let g := torusTrigPoly s₂ c₂
    let S_g : UnitAddTorus (Fin d) → ℝ := fun x ↦
      Real.sqrt (∑ j : Fin d → Fin (N + 1),
        ‖fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x‖ ^ 2)
    have hSg_cont : Continuous S_g := Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ ↦ ((continuous_torusTrigPoly _ _).norm).pow 2)
    have hint_eq : ∫ x, f x * conj (g x) = ∫ x, ∑ j : Fin d → Fin (N + 1),
        mixedDyadicBlock φ (fun i ↦ (j i).val) f x *
          conj (fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x) := by
      rw [integral_torusTrigPoly_mul_conj_eq_sum_blocks hN, ← integral_finsetSum Finset.univ]
      exact fun j _ ↦ ((continuous_mixedDyadicBlock _ _ _).mul
        (continuous_conj.comp (continuous_torusTrigPoly _ _))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hcs : ∀ x, ‖∑ j : Fin d → Fin (N + 1), mixedDyadicBlock φ (fun i ↦ (j i).val) f x *
        conj (fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x)‖ₑ ≤ ‖S_f x‖ₑ * ‖S_g x‖ₑ := by
      intro x
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖∑ j : Fin d → Fin (N + 1), mixedDyadicBlock φ (fun i ↦ (j i).val) f x *
            conj (fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x)‖
          ≤ ∑ j : Fin d → Fin (N + 1), ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ *
              ‖fattenedBlockTrigPoly φ (fun i ↦ (j i).val) s₂ c₂ x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by simp)
        _ ≤ S_f x * S_g x := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc ‖∫ x, f x * conj (g x)‖ₑ
        ≤ ∫⁻ x, ‖S_f x‖ₑ * ‖S_g x‖ₑ := by
          rw [hint_eq]; exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hcs)
      _ ≤ (∫⁻ x, ‖S_f x‖ₑ ^ q) ^ (1 / q) * (∫⁻ x, ‖S_g x‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp
            hSf_cont.eNorm.aemeasurable hSg_cont.eNorm.aemeasurable
      _ = eLpNorm S_f q_e volume * eLpNorm S_g p_e volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top hSf_cont.aestronglyMeasurable,
            hq_toR, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_e0 hp_top
              hSg_cont.aestronglyMeasurable, hp_toR]
      _ ≤ ENNReal.ofReal C * eLpNorm S_f q_e volume * eLpNorm g p_e volume := by
          rw [mul_comm (ENNReal.ofReal C), mul_assoc]; gcongr; exact hC_sq (N + 1) s₂ c₂
  let h : UnitAddTorus (Fin d) → ℂ := fun x ↦ ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * f x
  have hh_cont : Continuous h :=
    (Complex.continuous_ofReal.comp (hf_cont.norm.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      hf_cont
  have hfh : ∀ x, f x * conj (h x) = ((‖f x‖ ^ q : ℝ) : ℂ) := fun x ↦ by
    simp only [h, map_mul, Complex.conj_ofReal]
    have hfc : f x * conj (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc f x * (((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * conj (f x))
        = ((‖f x‖ ^ (q - 2) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hfc]; ring
      _ = ((‖f x‖ ^ q : ℝ) : ℂ) := by
          congr 1; by_cases hx : ‖f x‖ = 0
          · rw [hx, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hq_pos.ne']
          · rw [← Real.rpow_natCast ‖f x‖ 2,
              ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))]
            congr 1; norm_num
  have hnorm_h : ∀ x, ‖h x‖ ^ p = ‖f x‖ ^ q := fun x ↦ by
    have h1 : ‖h x‖ = ‖f x‖ ^ (q - 1) := by
      simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hx : ‖f x‖ = 0
      · rw [hx, mul_zero, Real.zero_rpow (by linarith)]
      · conv_lhs => rhs; rw [← Real.rpow_one ‖f x‖]
        rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))]; congr 1; ring
    rw [h1, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ q (by linarith)]
  have hint_fh : ‖∫ x, f x * conj (h x)‖ₑ = (eLpNorm f q_e volume) ^ q := by
    simp_rw [hfh]
    have hint_real : (∫ x : UnitAddTorus (Fin d), ((‖f x‖ ^ q : ℝ) : ℂ)) =
        ((∫ x : UnitAddTorus (Fin d), ‖f x‖ ^ q : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        ((hf_cont.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (.of_compactSpace _))
    rw [hint_real, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top hf_cont.aestronglyMeasurable, hq_toR,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal
        ((hf_cont.norm.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have heLp_h : eLpNorm h p_e volume = (eLpNorm f q_e volume) ^ (q - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_e0 hp_top hh_cont.aestronglyMeasurable, hp_toR,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top hf_cont.aestronglyMeasurable, hq_toR,
      ← ENNReal.rpow_mul]
    have hInt : ∫⁻ x, ‖h x‖ₑ ^ p = ∫⁻ x, ‖f x‖ₑ ^ q := lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, hnorm_h x]
    rw [hInt]; congr 1; simp only [p]; field_simp
  have hdual : (eLpNorm f q_e volume) ^ q ≤
      ENNReal.ofReal C * eLpNorm S_f q_e volume * (eLpNorm f q_e volume) ^ (q - 1) := by
    rw [← hint_fh, ← heLp_h]
    let h_lp := ContinuousMap.toLp p_e volume ℂ ⟨h, hh_cont⟩
    let K : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm S_f q_e volume + eLpNorm f q_e volume
    have hK_ne_top : K ≠ (∞ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf_ne_top, hf_ne_top⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ := (ε : ℝ) / (K.toReal + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hmem : h_lp ∈ closure {g : Lp ℂ p_e (volume : Measure (UnitAddTorus (Fin d))) |
        ∃ s₂ c₂, g = ContinuousMap.toLp p_e volume ℂ
          ⟨torusTrigPoly s₂ c₂, continuous_torusTrigPoly s₂ c₂⟩} := by
      rw [(dense_torusTrigPoly_lp (d := d) (p := p_e) hp_top).closure_eq]; trivial
    obtain ⟨_, ⟨s₂, c₂, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    let g := torusTrigPoly s₂ c₂
    have hdiff_lp : eLpNorm (h - g) p_e volume ≤ ENNReal.ofReal δ := by
      have h1 :
          dist h_lp (ContinuousMap.toLp p_e volume ℂ ⟨g, continuous_torusTrigPoly s₂ c₂⟩) =
            (eLpNorm (h - g) p_e volume).toReal := by
        rw [dist_eq_norm, Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub h_lp (ContinuousMap.toLp p_e volume ℂ
            ⟨g, continuous_torusTrigPoly s₂ c₂⟩),
          ContinuousMap.coeFn_toLp (p := p_e) (μ := volume) (𝕜 := ℂ) ⟨h, hh_cont⟩,
          ContinuousMap.coeFn_toLp (p := p_e) (μ := volume) (𝕜 := ℂ)
            ⟨g, continuous_torusTrigPoly s₂ c₂⟩] with x hx1 hx2 hx3
        change (h_lp - ContinuousMap.toLp p_e volume ℂ ⟨g, continuous_torusTrigPoly s₂ c₂⟩) x =
          h x - g x
        rw [hx1, Pi.sub_apply, hx2, hx3]; rfl
      have hnt : eLpNorm (h - g) p_e volume ≠ (∞ : ℝ≥0∞) :=
        ((hh_cont.sub (continuous_torusTrigPoly s₂ c₂)).memLp_of_hasCompactSupport
          (.of_compactSpace _)).eLpNorm_ne_top
      rw [← ENNReal.ofReal_toReal hnt]; exact ENNReal.ofReal_le_ofReal (h1 ▸ hdist.le)
    have hg_le : eLpNorm g p_e volume ≤ eLpNorm h p_e volume + ENNReal.ofReal δ := by
      calc eLpNorm g p_e volume = eLpNorm (h - (h - g)) p_e volume := by congr 1; ext x; simp
        _ ≤ eLpNorm h p_e volume + eLpNorm (h - g) p_e volume := eLpNorm_sub_le Fact.out
        _ ≤ eLpNorm h p_e volume + ENNReal.ofReal δ := add_le_add_right hdiff_lp _
    have herr : ‖∫ x, f x * conj (h x - g x)‖ₑ ≤ eLpNorm f q_e volume * ENNReal.ofReal δ := by
      calc ‖∫ x, f x * conj (h x - g x)‖ₑ
          ≤ ∫⁻ x, ‖f x‖ₑ * ‖(h - g) x‖ₑ :=
            (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ by
              simp only [← ofReal_norm, norm_mul, Complex.norm_conj, Pi.sub_apply,
                ENNReal.ofReal_mul (norm_nonneg _)]
              exact le_rfl)
        _ ≤ (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) * (∫⁻ x, ‖(h - g) x‖ₑ ^ p) ^ (1 / p) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp hf_cont.eNorm.aemeasurable
              (hh_cont.sub (continuous_torusTrigPoly s₂ c₂)).eNorm.aemeasurable
        _ = eLpNorm f q_e volume * eLpNorm (h - g) p_e volume := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top hf_cont.aestronglyMeasurable,
              hq_toR, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_e0 hp_top
                (hh_cont.sub (continuous_torusTrigPoly s₂ c₂)).aestronglyMeasurable, hp_toR]
        _ ≤ eLpNorm f q_e volume * ENNReal.ofReal δ := by gcongr
    have hsplit_int : ∫ x, f x * conj (h x) =
        (∫ x, f x * conj (g x)) + (∫ x, f x * conj (h x - g x)) := by
      have hint1 : Integrable (fun x ↦ f x * conj (g x)) volume :=
        (hf_cont.mul (continuous_conj.comp
          (continuous_torusTrigPoly s₂ c₂))).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint2 : Integrable (fun x ↦ f x * conj (h x - g x)) volume :=
        (hf_cont.mul (continuous_conj.comp
          (hh_cont.sub (continuous_torusTrigPoly s₂ c₂)))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [map_sub]; ring)
    calc ‖∫ x, f x * conj (h x)‖ₑ
        ≤ ‖∫ x, f x * conj (g x)‖ₑ + ‖∫ x, f x * conj (h x - g x)‖ₑ := by
          rw [hsplit_int]; exact eNorm_add_le _ _
      _ ≤ ENNReal.ofReal C * eLpNorm S_f q_e volume * (eLpNorm h p_e volume + ENNReal.ofReal δ) +
            eLpNorm f q_e volume * ENNReal.ofReal δ :=
          add_le_add ((hpair s₂ c₂).trans (by gcongr)) herr
      _ = ENNReal.ofReal C * eLpNorm S_f q_e volume * eLpNorm h p_e volume +
            K * ENNReal.ofReal δ := by
          simp only [K]; ring
      _ ≤ ENNReal.ofReal C * eLpNorm S_f q_e volume * eLpNorm h p_e volume + (ε : ℝ≥0∞) := by
          gcongr
          rw [← ENNReal.ofReal_toReal hK_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [NNReal.coe_nonneg ε]
  have hf_le_Sf : eLpNorm f q_e volume ≤ ENNReal.ofReal C * eLpNorm S_f q_e volume := by
    have hq_split : (eLpNorm f q_e volume) ^ q =
        eLpNorm f q_e volume * (eLpNorm f q_e volume) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add 1 (q - 1) hf0 hf_ne_top, ENNReal.rpow_one]
    rw [hq_split] at hdual
    exact (ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf0) hf_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf_ne_top)).mp hdual
  have hSf_le_l2 : eLpNorm S_f q_e volume ≤
      (∑' j : Fin d →
        ℕ, (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    let r_e : ℝ≥0∞ := ENNReal.ofReal (q / 2)
    have hr1 : (1 : ℝ≥0∞) ≤ r_e := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hr0 : r_e ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hr_top : r_e ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    have hr_toR : r_e.toReal = q / 2 := ENNReal.toReal_ofReal (by linarith)
    have hSf_sq : (eLpNorm S_f q_e volume) ^ (2 : ℝ) =
        eLpNorm (∑ j : Fin d → Fin (N + 1),
          fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) r_e volume := by
      have hsc : Continuous (∑ j : Fin d → Fin (N + 1),
          fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) := by
        have heq : (∑ j : Fin d → Fin (N + 1),
              fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) =
            fun x ↦ ∑ j : Fin d → Fin (N + 1),
              ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2 := by
          ext x; simp
        rw [heq]
        exact continuous_finsetSum _ fun j _ ↦
          ((continuous_mixedDyadicBlock φ (fun i ↦ (j i).val) f).norm).pow 2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top hSf_cont.aestronglyMeasurable, hq_toR,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hsc.aestronglyMeasurable, hr_toR,
        ← ENNReal.rpow_mul, show (1 / q) * 2 = 1 / (q / 2) by field_simp]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [Finset.sum_apply, ← ofReal_norm, ← ofReal_norm,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 2; ring
    have hterm_sq : ∀ j : Fin d → Fin (N + 1),
        eLpNorm (fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) r_e volume =
          (eLpNorm (mixedDyadicBlock φ (fun i ↦ (j i).val) f) q_e volume) ^ (2 : ℝ) := fun j ↦ by
      have hcj : Continuous (fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) :=
        ((continuous_mixedDyadicBlock φ (fun i ↦ (j i).val) f).norm).pow 2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hcj.aestronglyMeasurable, hr_toR,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_e0 hq_top
          (continuous_mixedDyadicBlock _ _ _).aestronglyMeasurable, hq_toR,
        ← ENNReal.rpow_mul, show (1 / q) * 2 = 1 / (q / 2) by field_simp]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    have hmink : (eLpNorm S_f q_e volume) ^ (2 : ℝ) ≤
        ∑' j : Fin d → ℕ, (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ) := by
      rw [hSf_sq]
      calc eLpNorm (∑ j : Fin d → Fin (N + 1),
            fun x ↦ ‖mixedDyadicBlock φ (fun i ↦ (j i).val) f x‖ ^ 2) r_e volume
          ≤ ∑ j : Fin d → Fin (N + 1),
              (eLpNorm (mixedDyadicBlock φ (fun i ↦ (j i).val) f) q_e volume) ^ (2 : ℝ) := by
            refine (eLpNorm_sum_le hr1).trans_eq (Finset.sum_congr rfl fun j _ ↦ hterm_sq j)
        _ = ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
              (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ) :=
            (sum_piFinset_range_eq_univ
              (fun j ↦ (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ))).symm
        _ ≤ ∑' j : Fin d → ℕ, (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ) :=
            sum_le_tsum _
    have h12 := ENNReal.rpow_le_rpow hmink (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h12
  exact hf_le_Sf.trans (by gcongr)

/-- **Multivariate periodic Littlewood–Paley upper bound**: for $d \ge 1$ and $2 \le q < \infty$,
there exists $C > 0$ depending only on $d$ and $q$ such that every continuous function
$f : \mathbb{T}^d \to \mathbb{C}$ with absolutely summable Fourier coefficients satisfies
$\|f\|_{L^q(\mathbb{T}^d)} \le C \left(\sum_j \|\Delta_j f\|_{L^q(\mathbb{T}^d)}^2\right)^{1/2}$. -/
theorem exists_eLpNorm_le_mixedDyadic_l2 {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : UnitAddTorus (Fin d) → ℂ}, Continuous f →
      Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff f k‖) →
      eLpNorm f (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          (∑' j : Fin d → ℕ,
            (eLpNorm (mixedDyadicBlock canonicalDyadicUnityDecomp j f)
              (ENNReal.ofReal q) volume) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC_trig⟩ := exists_eLpNorm_le_mixedDyadic_l2_trigPoly (d := d) hd hq
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := isDyadicUnityDecomp_canonical.exists_abs_le
  refine ⟨C, hC_pos, fun {f} hf hsum ↦ ?_⟩
  classical
  let φ := canonicalDyadicUnityDecomp
  let q_e : ℝ≥0∞ := ENNReal.ofReal q
  have hq1 : (1 : ℝ≥0∞) ≤ q_e := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq0 : q_e ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  set S : ℝ≥0∞ := ∑' j : Fin d → ℕ, (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ)
  by_cases hStop : S = (∞ : ℝ≥0∞)
  · rw [hStop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  let box : ℕ → Finset (Fin d → ℤ) := fun M ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(2 ^ (M + 1) : ℤ)) (2 ^ (M + 1) : ℤ)
  let innerBox : ℕ → Finset (Fin d → ℤ) := fun M ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(2 ^ (M - 1) : ℤ)) (2 ^ (M - 1) : ℤ)
  let tail : ℕ → ℝ := fun M ↦ ∑' k : Fin d → ℤ, if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖
  let fM : ℕ → UnitAddTorus (Fin d) → ℂ := fun M ↦ torusTrigPoly (box M) (mFourierCoeff f)
  have htail_nonneg : ∀ M, 0 ≤ tail M := fun M ↦ tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hinner : Tendsto (fun M ↦ ∑ k ∈ innerBox M, ‖mFourierCoeff f k‖) atTop
        (𝓝 (∑' k : Fin d → ℤ, ‖mFourierCoeff f k‖)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
      let M₀ : ℕ := (t.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) + 1
      refine ⟨M₀, fun M hM ↦ ht (innerBox M) fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      have hle : (k i).natAbs ≤ M - 1 := by
        have h1 : (k i).natAbs ≤ M₀ - 1 :=
          (Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs) hk)
        omega
      have habs : |k i| ≤ (2 ^ (M - 1) : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle.trans Nat.lt_two_pow_self.le
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
    have hsub : ∀ M, tail M =
        (∑' k, ‖mFourierCoeff f k‖) - ∑ k ∈ innerBox M, ‖mFourierCoeff f k‖ := by
      intro M
      have hs1 : Summable fun k ↦ if k ∈ innerBox M then ‖mFourierCoeff f k‖ else 0 :=
        summable_of_ne_finset_zero (s := innerBox M) fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ (hk h).elim
      have hs2 : Summable fun k ↦ if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖ :=
        hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp)
      have hadd := hs1.tsum_add hs2
      have heq1 : (∑' k, if k ∈ innerBox M then ‖mFourierCoeff f k‖ else 0) =
          ∑ k ∈ innerBox M, ‖mFourierCoeff f k‖ :=
        (hasSum_sum_of_ne_finset_zero fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ (hk h).elim).tsum_eq.trans
          (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
      have heq2 : (fun k ↦ (if k ∈ innerBox M then ‖mFourierCoeff f k‖ else 0) +
          (if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖)) = fun k ↦ ‖mFourierCoeff f k‖ := by
        ext k; split_ifs <;> ring
      rw [heq1, heq2] at hadd; linarith
    have htail_eq :
        tail = fun M ↦ (∑' k, ‖mFourierCoeff f k‖) - ∑ k ∈ innerBox M, ‖mFourierCoeff f k‖ :=
      funext hsub
    rw [htail_eq]
    simpa using (tendsto_const_nhds (x := ∑' k : Fin d → ℤ, ‖mFourierCoeff f k‖)).sub hinner
  have hdiff_bound : ∀ M, 1 ≤ M → eLpNorm (f - fM M) q_e volume ≤ ENNReal.ofReal (tail M) := by
    intro M hM
    refine eLpNorm_le_ofReal_of_bound hq0 (hf.sub (continuous_torusTrigPoly _ _))
      (htail_nonneg M) fun x ↦ ?_
    have hhs : HasSum (fun k : Fin d → ℤ ↦ mFourierCoeff f k * mFourier k x) (f x) := by
      simpa only [ContinuousMap.coe_mk, smul_eq_mul] using
        hasSum_mFourier_series_apply_of_summable (f := (⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℂ)))
          hsum.of_norm x
    have hbox :
        HasSum (fun k ↦ if k ∈ box M then mFourierCoeff f k * mFourier k x else 0) (fM M x) := by
      have hbox_eq : fM M x =
          ∑ k ∈ box M, if k ∈ box M then mFourierCoeff f k * mFourier k x else 0 := by
        simp only [fM, torusTrigPoly_apply]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [hbox_eq]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    have hhs_sub : HasSum (fun k ↦ if k ∈ box M then (0 : ℂ) else mFourierCoeff f k * mFourier k x)
        (f x - fM M x) :=
      (hhs.sub hbox).congr_fun fun k ↦ by split_ifs <;> ring
    have hns :
        Summable fun k ↦ ‖if k ∈ box M then (0 : ℂ) else mFourierCoeff f k * mFourier k x‖ :=
      hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        split_ifs
        · simp
        · simp [norm_mFourier_apply]
    have hle1 := norm_tsum_le_tsum_norm hns
    rw [hhs_sub.tsum_eq] at hle1
    have hsub : innerBox M ⊆ box M := fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      have hi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hk) i)
      have hp : (2 ^ (M - 1) : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have hst : Summable fun k ↦ if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖ :=
      hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp)
    refine hle1.trans (hns.tsum_le_tsum (fun k ↦ ?_) hst)
    split_ifs with h1 h2 h2
    · simp
    · simp
    · exact (h1 (hsub h2)).elim
    · simp [norm_mFourier_apply]
  have hblocks_bound : ∀ M, 1 ≤ M →
      (∑' j : Fin d → ℕ, (eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ)) ≤
        S + ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2) := by
    intro M hM
    let R_M := Fintype.piFinset fun _ : Fin d ↦ Finset.range M
    let R_big := Fintype.piFinset fun _ : Fin d ↦ Finset.range (M + 3)
    have hzero_big : ∀ j ∉ R_big, mixedDyadicBlock φ j (fM M) = 0 := fun j hj ↦ by
      rw [mixedDyadicBlock_torusTrigPoly (φ := φ) isDyadicUnityDecomp_canonical]; ext x
      simp only [torusTrigPoly_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Fintype.mem_piFinset] at hj; push Not at hj; obtain ⟨i₀, hi₀⟩ := hj
      rw [Finset.mem_range, not_lt] at hi₀
      have hki : |(k i₀ : ℝ)| ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hk) i₀))
      have hφ0 : φ (j i₀) (k i₀ : ℝ) = 0 :=
        isDyadicUnityDecomp_canonical.eq_zero_of_abs_le (by omega)
          (hki.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)))
      have hprod0 : (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hφ0])
      rw [hprod0, zero_mul, zero_mul]
    have htsum_fin : (∑' j, (eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ)) =
        ∑ j ∈ R_big, (eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ) :=
      tsum_eq_sum fun j hj ↦ by rw [hzero_big j hj, eLpNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
    have hRsub : R_M ⊆ R_big := fun j hj ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr
        (by have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hj) i); omega)
    rw [htsum_fin, ← Finset.sum_sdiff hRsub, add_comm]
    refine add_le_add ?_ ?_
    · calc ∑ j ∈ R_M, (eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ)
          = ∑ j ∈ R_M, (eLpNorm (mixedDyadicBlock φ j f) q_e volume) ^ (2 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_; congr 2; ext x
            simp only [mixedDyadicBlock_apply]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_box : k ∈ box M := Fintype.mem_piFinset.mpr fun i ↦ by
              have hjlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hj) i)
              have hki := (mem_mixedFreqBox.mp hk) i
              have hp : (2 ^ (j i + 1) : ℤ) ≤ (2 ^ (M + 1) : ℤ) := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
              exact Finset.mem_Icc.mpr ⟨by linarith [hki.1], by linarith [hki.2]⟩
            rw [mFourierCoeff_torusTrigPoly, ite_eq_left_iff.mpr fun h ↦ (h hk_box).elim]
        _ ≤ S := sum_le_tsum R_M
    · have hterm_le : ∀ j ∈ R_big \ R_M,
          eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume ≤
            ENNReal.ofReal (C₀ ^ d * ∑ k ∈ box M \ innerBox M,
              if (∀ i : Fin d, φ (j i) (k i : ℝ) ≠ 0) then ‖mFourierCoeff f k‖ else 0) := by
        intro j hj
        have hj_not := (Finset.mem_sdiff.mp hj).2
        rw [Fintype.mem_piFinset] at hj_not; push Not at hj_not; obtain ⟨i₀, hi₀⟩ := hj_not
        rw [Finset.mem_range, not_lt] at hi₀
        refine eLpNorm_le_ofReal_of_bound hq0 (continuous_mixedDyadicBlock _ _ _)
          (mul_nonneg (pow_nonneg hC₀_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)) fun x ↦ ?_
        rw [mixedDyadicBlock_torusTrigPoly (φ := φ) isDyadicUnityDecomp_canonical,
          torusTrigPoly_apply]
        have hfilt : ∑ k ∈ box M, ((∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourierCoeff f k) *
              mFourier k x =
            ∑ k ∈ box M \ innerBox M,
              if (∀ i : Fin d, φ (j i) (k i : ℝ) ≠ 0) then
                ((∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourierCoeff f k) * mFourier k x
              else 0 := by
          rw [← Finset.sum_subset Finset.sdiff_subset]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hall; · rfl
            · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
              have hp0 : (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hi₁])
              rw [hp0, zero_mul, zero_mul]
          · intro k hk hnot
            have hkin : k ∈ innerBox M := by
              by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hk, h⟩)
            have hki0 : |(k i₀ : ℝ)| ≤ (2 : ℝ) ^ (M - 1) := by
              exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hkin) i₀))
            have hφ0 : φ (j i₀) (k i₀ : ℝ) = 0 :=
              isDyadicUnityDecomp_canonical.eq_zero_of_abs_le (by omega : 1 ≤ j i₀)
                (hki0.trans (by
                  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)))
            have hp0 : (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hφ0])
            rw [hp0, zero_mul, zero_mul]
        rw [hfilt, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs with hall
        · simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
            norm_mFourier_apply, mul_one]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ∏ i : Fin d, |φ (j i) (k i : ℝ)| ≤ ∏ _i : Fin d, C₀ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hC₀ (j i) (k i : ℝ)
            _ = C₀ ^ d := by simp
        · simp
      have hsum_tail : ∑ j ∈ R_big \ R_M, eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume ≤
          ENNReal.ofReal ((3 * C₀) ^ d * tail M) := by
        calc ∑ j ∈ R_big \ R_M, eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume
            ≤ ENNReal.ofReal (C₀ ^ d * ∑ j ∈ R_big \ R_M, ∑ k ∈ box M \ innerBox M,
                if (∀ i : Fin d, φ (j i) (k i : ℝ) ≠ 0) then ‖mFourierCoeff f k‖ else 0) := by
              refine (Finset.sum_le_sum hterm_le).trans_eq ?_
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg hC₀_pos.le _)
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)), Finset.mul_sum]
          _ ≤ ENNReal.ofReal ((3 * C₀) ^ d * tail M) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Finset.sum_comm]
              have hk_bd : ∀ k ∈ box M \ innerBox M,
                  (∑ j ∈ R_big \ R_M,
                    if (∀ i : Fin d, φ (j i) (k i : ℝ) ≠ 0) then ‖mFourierCoeff f k‖ else 0) ≤
                    (3 : ℝ) ^ d * ‖mFourierCoeff f k‖ := fun k _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                have hsub : (R_big \ R_M).filter (fun j ↦ ∀ i, φ (j i) (k i : ℝ) ≠ 0) ⊆
                    Fintype.piFinset fun i : Fin d ↦
                      (Finset.range (M + 3)).filter fun n ↦ φ n (k i : ℝ) ≠ 0 := fun j hj ↦ by
                  rw [Finset.mem_filter, Finset.mem_sdiff] at hj
                  exact Fintype.mem_piFinset.mpr fun i ↦
                    Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hj.1.1) i, hj.2 i⟩
                have hc :
                    ((R_big \ R_M).filter fun j ↦ ∀ i, φ (j i) (k i : ℝ) ≠ 0).card ≤ 3 ^ d :=
                  (Finset.card_le_card hsub).trans <| by
                    rw [Fintype.card_piFinset]
                    calc ∏ i : Fin d,
                            ((Finset.range (M + 3)).filter fun n ↦ φ n (k i : ℝ) ≠ 0).card
                        ≤ ∏ _i : Fin d, 3 := Finset.prod_le_prod fun i _ ↦
                          isDyadicUnityDecomp_canonical.card_nonzero_le_three _ _
                      _ = 3 ^ d := by simp
                exact_mod_cast hc
              have hst : Summable fun k ↦ if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖ :=
                hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
                  (fun k ↦ by split_ifs <;> simp)
              calc C₀ ^ d * ∑ k ∈ box M \ innerBox M, (∑ j ∈ R_big \ R_M,
                    if (∀ i : Fin d, φ (j i) (k i : ℝ) ≠ 0) then ‖mFourierCoeff f k‖ else 0)
                  ≤ C₀ ^ d * ∑ k ∈ box M \ innerBox M, (3 : ℝ) ^ d * ‖mFourierCoeff f k‖ :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_bd) (by positivity)
                _ = (3 * C₀) ^ d * ∑ k ∈ box M \ innerBox M,
                      if k ∈ innerBox M then 0 else ‖mFourierCoeff f k‖ := by
                    rw [← Finset.mul_sum, mul_pow, ← mul_assoc, mul_comm (C₀ ^ d) ((3 : ℝ) ^ d)]
                    congr 1; exact Finset.sum_congr rfl fun k hk ↦
                      (ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_sdiff.mp hk).2 h).elim).symm
                _ ≤ (3 * C₀) ^ d * tail M := mul_le_mul_of_nonneg_left
                    (hst.sum_le_tsum _ fun k _ ↦ by split_ifs <;> positivity) (by positivity)
      calc ∑ j ∈ R_big \ R_M, (eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ)
          ≤ (∑ j ∈ R_big \ R_M, eLpNorm (mixedDyadicBlock φ j (fM M)) q_e volume) ^ (2 : ℝ) :=
            sum_sq_le_sq_sum_ennreal _ _
        _ ≤ (ENNReal.ofReal ((3 * C₀) ^ d * tail M)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hsum_tail zero_le_two
        _ = ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ENNReal.ofReal_pow (mul_nonneg (by positivity) (htail_nonneg M))]
  have hbound_M : ∀ M, 1 ≤ M → eLpNorm f q_e volume ≤
      ENNReal.ofReal C * (S + ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (tail M) := fun M hM ↦ by
    have htri :
        eLpNorm f q_e volume ≤ eLpNorm (fM M) q_e volume + eLpNorm (f - fM M) q_e volume := by
      conv_lhs => rw [show f = fM M + (f - fM M) by ext x; simp]
      exact eLpNorm_add_le hq1
    have h1 : eLpNorm (fM M) q_e volume ≤
        ENNReal.ofReal C * (S + ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2)) ^ (1 / 2 : ℝ) :=
      (hC_trig (box M) (mFourierCoeff f)).trans (by
        gcongr; exact hblocks_bound M hM)
    exact htri.trans (add_le_add h1 (hdiff_bound M hM))
  have htend_rhs : Tendsto (fun M ↦ ENNReal.ofReal C *
        (S + ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2)) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (tail M))
      atTop (𝓝 (ENNReal.ofReal C * S ^ (1 / 2 : ℝ))) := by
    have ht1 : Tendsto (fun M ↦ ENNReal.ofReal (tail M)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htail_tendsto
    have ht2 : Tendsto (fun M ↦ ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun M ↦ ((3 * C₀) ^ d * tail M) ^ 2) atTop (𝓝 0) := by
        simpa using (htail_tendsto.const_mul ((3 * C₀) ^ d)).pow 2
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsq
    have ht3 : Tendsto (fun M ↦ (S + ENNReal.ofReal (((3 * C₀) ^ d * tail M) ^ 2)) ^ (1 / 2 : ℝ))
        atTop (𝓝 (S ^ (1 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const.tendsto S).comp (by simpa using tendsto_const_nhds.add ht2)
    simpa using (ENNReal.Tendsto.const_mul ht3 (Or.inr ENNReal.ofReal_ne_top)).add ht1
  exact ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨1, hbound_M⟩)

end LittlewoodPaleyUpper

end PaperLib.UnitAddTorus
