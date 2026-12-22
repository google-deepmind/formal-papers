module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryDecay
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Fredholm Determinants, Step-Kernel Discretization, and Continuity (under standard Lean axioms)

This module builds a reusable (under standard Lean axioms) Fredholm determinant API on `(s, ∞)` with
Hadamard bounds,
dominated convergence, continuity of `tracyWidomGUECdf` and `tracyWidomGOECdf`, principal minor
expansion `det(1 - M)`, and exact piecewise-constant step-kernel discretization
`bbpFredDet (stepKernel M h) 0 = (1 - M).det`.

## Main declarations

* `ProbabilityTheory.abs_det_le_of_row_bound`:
  Hadamard determinant inequality for row-bounded real matrices.
* `ProbabilityTheory.bbpFredholmT`, `ProbabilityTheory.bbpFredDet`,
  `ProbabilityTheory.fredholmDet_shift`, `ProbabilityTheory.tendsto_fredholmDet_of_row_exp_bound`:
  general Fredholm determinant series and dominated-convergence theorem.
* `ProbabilityTheory.continuous_tracyWidomGUECdf_zfc`,
  `ProbabilityTheory.continuous_tracyWidomGOECdf_zfc`: proved under standard Lean axioms,
  continuity of `F₂` and `F₁`.
* `ProbabilityTheory.det_one_sub_eq_sum_principal_minors`, `ProbabilityTheory.stepKernel`,
  `ProbabilityTheory.fredholmDet_stepKernel_eq_det_one_sub`: finite-matrix Fredholm identity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Hadamard bounds and general Fredholm determinants -/

/-- **Row-bounded Hadamard inequality**: if `|M i j| ≤ w i` for all `i, j`, then
`|M.det| ≤ k^(k/2) * ∏ i, w i`. -/
theorem abs_det_le_of_row_bound {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hM : ∀ i j, |M i j| ≤ w i) :
    |M.det| ≤ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, w i := by
  calc |M.det|
      ≤ ∏ i : Fin k, ‖WithLp.toLp 2 (M i)‖ := Matrix.abs_det_le_prod_norm_toLp M
    _ ≤ ∏ i : Fin k, (Real.sqrt (k : ℝ) * w i) := by
        gcongr with i
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ j : Fin k, ‖M i j‖ ^ 2 ≤ (k : ℝ) * w i ^ 2 := by
          calc ∑ j : Fin k, ‖M i j‖ ^ 2
              ≤ ∑ _j : Fin k, w i ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
            _ = (k : ℝ) * w i ^ 2 := by simp
        calc Real.sqrt (∑ j : Fin k, ‖M i j‖ ^ 2)
            ≤ Real.sqrt ((k : ℝ) * w i ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (k : ℝ) * w i := by
              rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (hw i)]
    _ = (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, w i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        congr 2; ring

/-- The Hadamard majorant series `∑' k, k^(k/2) * R^k / k!` is summable for every `R ≥ 0`. -/
theorem summable_hadamard_series {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ ((k : ℝ) / 2) * R ^ k / (k.factorial : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ((k : ℝ) / 2) * R ^ k / (k.factorial : ℝ)
  have ha_nonneg (k : ℕ) : 0 ≤ a k := by
    dsimp only [a]; positivity
  let N₀ : ℕ := max 1 (Nat.ceil ((2 * R * Real.exp 1) ^ 2))
  have hstep : ∀ k : ℕ, N₀ ≤ k → a (k + 1) ≤ (1 / 2 : ℝ) * a k := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hkp_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hratio : ((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) ≤ Real.exp 1 := by
      have h1 : (k + 1 : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        calc (1 + 1 / (k : ℝ)) ^ k
            ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
          _ = Real.exp ((k : ℕ) * (1 / (k : ℝ))) := (Real.exp_natCast_mul k _).symm
          _ = Real.exp 1 := by congr 1; field_simp [hk_pos.ne']
      have h3 : ((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) =
          Real.sqrt ((1 + 1 / (k : ℝ)) ^ k) := by
        rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h3]
      calc Real.sqrt ((1 + 1 / (k : ℝ)) ^ k)
          ≤ Real.sqrt (Real.exp 1) := Real.sqrt_le_sqrt h2
        _ ≤ Real.exp 1 := by
            have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
            nlinarith [Real.sq_sqrt (Real.exp_pos 1).le, Real.sqrt_nonneg (Real.exp 1)]
    have hbound : R * Real.exp 1 / Real.sqrt (k + 1 : ℝ) ≤ 1 / 2 := by
      have hsq : (2 * R * Real.exp 1) ^ 2 ≤ (k + 1 : ℝ) := by
        have hc : (2 * R * Real.exp 1) ^ 2 ≤ (N₀ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
        have hkN : (N₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith
      have hrt : 2 * R * Real.exp 1 ≤ Real.sqrt (k + 1 : ℝ) := by
        calc 2 * R * Real.exp 1 = Real.sqrt ((2 * R * Real.exp 1) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (k + 1 : ℝ) := Real.sqrt_le_sqrt hsq
      have hsp : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hsp]; linarith
    have hexp_split : ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt (k + 1 : ℝ) * (((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) *
          (k : ℝ) ^ ((k : ℝ) / 2)) := by
      push_cast
      rw [Real.div_rpow (by positivity) hk_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
      congr 1; ring
    have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [a]
    rw [hexp_split, pow_succ, hfac]
    have hrewrite : Real.sqrt (k + 1 : ℝ) *
          (((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) * (R ^ k * R) /
          ((k + 1 : ℝ) * (k.factorial : ℝ)) =
        (R * ((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) / Real.sqrt (k + 1 : ℝ)) *
          ((k : ℝ) ^ ((k : ℝ) / 2) * R ^ k / (k.factorial : ℝ)) := by
      have hsp : Real.sqrt (k + 1 : ℝ) ≠ 0 := by positivity
      have hkp : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hsp, hkp, hfac_pos.ne']
      rw [Real.sq_sqrt (by positivity)]
    rw [hrewrite]
    have hcoeff : R * ((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) / Real.sqrt (k + 1 : ℝ) ≤ 1 / 2 := by
      calc R * ((k + 1 : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) / Real.sqrt (k + 1 : ℝ)
          ≤ R * Real.exp 1 / Real.sqrt (k + 1 : ℝ) := by gcongr
        _ ≤ 1 / 2 := hbound
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have htail : ∀ m : ℕ, a (m + N₀) ≤ a N₀ * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc a ((m + 1) + N₀) = a ((m + N₀) + 1) := by ring_nf
        _ ≤ (1 / 2 : ℝ) * a (m + N₀) := hstep (m + N₀) (Nat.le_add_left N₀ m)
        _ ≤ (1 / 2 : ℝ) * (a N₀ * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = a N₀ * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hsum_tail : Summable fun m : ℕ ↦ a (m + N₀) :=
    Summable.of_nonneg_of_le (fun m ↦ ha_nonneg _) htail
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (a N₀))
  exact (summable_nat_add_iff N₀).mp hsum_tail

/-- The `k`-th unnormalized Fredholm determinant integral term of a real kernel `K` on `(s, ∞)`. -/
def bbpFredholmT (K : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  ∫ x : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
    (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det

/-- Definitional expansion of `ProbabilityTheory.bbpFredholmT`. -/
theorem bbp_fhTerm_def (K : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) :
    bbpFredholmT K s k =
      ∫ x : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
        (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := (rfl)

/-- The Fredholm determinant `det(I - K)_{L²(s, ∞)}` defined by its Fredholm expansion. -/
def bbpFredDet (K : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * bbpFredholmT K s k

/-- Definitional expansion of `ProbabilityTheory.bbpFredDet`. -/
theorem bbpFredDet_def (K : ℝ → ℝ → ℝ) (s : ℝ) :
    bbpFredDet K s = ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * bbpFredholmT K s k := (rfl)

/-- Shifting the integration domain `(s, ∞)` to `(0, ∞)` shifts both kernel arguments by `+ s`. -/
theorem fredholmTerm_shift (K : ℝ → ℝ → ℝ) (s : ℝ) (k : ℕ) :
    bbpFredholmT K s k = bbpFredholmT (fun x y ↦ K (x + s) (y + s)) 0 k := by
  dsimp only [bbpFredholmT]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.addRight s
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_right volume s
  have he_app (x : Fin k → ℝ) (i : Fin k) : e x i = x i + s := rfl
  have hpre : e ⁻¹' Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s) =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp [he_app]
  have heq := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det)
    (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s))
  rw [hpre] at heq
  simpa [he_app] using heq.symm

/-- Shift invariance of `bbpFredDet`: `bbpFredDet K s = bbpFredDet (K (· + s) (· + s)) 0`. -/
theorem fredholmDet_shift (K : ℝ → ℝ → ℝ) (s : ℝ) :
    bbpFredDet K s = bbpFredDet (fun x y ↦ K (x + s) (y + s)) 0 := by
  dsimp only [bbpFredDet]
  simp_rw [fredholmTerm_shift K s]

private lemma measurable_det_kernel {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (k : ℕ) :
    Measurable fun x : Fin k → ℝ ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := by
  have hentry (i j : Fin k) : Measurable fun x : Fin k → ℝ ↦ K (x i) (x j) :=
    show Measurable (Function.uncurry K ∘ fun x : Fin k → ℝ ↦ (x i, x j)) from
      hK.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
  exact Finset.measurable_prod _ fun i _ ↦ hentry (σ i) i

private lemma volume_restrict_pi_Ioi (s : ℝ) (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi s)) := by
  change (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).restrict
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) = _
  exact Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi s)

private lemma integrableOn_prod_exp_pi {c : ℝ} (hc : 0 < c) (s : ℝ) (k : ℕ) :
    IntegrableOn (fun x : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-c * x i))
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) volume := by
  rw [IntegrableOn, volume_restrict_pi_Ioi]
  exact Integrable.fintype_prod fun _ ↦ integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) s

private lemma integral_prod_exp_pi {c : ℝ} (hc : 0 < c) (s : ℝ) (k : ℕ) :
    ∫ x : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
        ∏ i : Fin k, Real.exp (-c * x i) =
      (Real.exp (-c * s) / c) ^ k := by
  rw [volume_restrict_pi_Ioi,
    MeasureTheory.integral_fintype_prod_eq_pow (f := fun x : ℝ ↦ Real.exp (-c * x)),
    Fintype.card_fin, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) s]
  congr 1; ring

/-- Hadamard bound for `bbpFredholmT` under a row-exponential bound `|K x y| ≤ A exp(-c x)`. -/
theorem abs_fredholmTerm_le_of_row_exp_bound {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) {s c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hbound : ∀ x > s, ∀ y > s, |K x y| ≤ A * Real.exp (-c * x)) (k : ℕ) :
    |bbpFredholmT K s k| ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * (A * Real.exp (-c * s) / c) ^ k := by
  dsimp only [bbpFredholmT]
  let dom : (Fin k → ℝ) → ℝ := fun x ↦
    (k : ℝ) ^ ((k : ℝ) / 2) * A ^ k * ∏ i : Fin k, Real.exp (-c * x i)
  have hdom_int : IntegrableOn dom (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) volume :=
    (integrableOn_prod_exp_pi hc s k).const_mul _
  have hpt : ∀ x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
      |(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det| ≤ dom x := by
    intro x hx
    have hle := abs_det_le_of_row_bound (M := Matrix.of fun i j : Fin k ↦ K (x i) (x j))
      (w := fun i ↦ A * Real.exp (-c * x i)) (fun _ ↦ by positivity)
      (fun i j ↦ hbound (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j)))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    dsimp only [dom]; linarith
  have hint : IntegrableOn (fun x : Fin k → ℝ ↦
      (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det)
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) volume := by
    refine hdom_int.mono' (measurable_det_kernel hK k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
    rw [Real.norm_eq_abs]; exact hpt x hx
  calc |∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det|
      ≤ ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
          |(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s), dom x :=
        setIntegral_mono_on hint.abs hdom_int (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) hpt
    _ = (k : ℝ) ^ ((k : ℝ) / 2) * (A * Real.exp (-c * s) / c) ^ k := by
        dsimp only [dom]
        rw [integral_const_mul, integral_prod_exp_pi hc s k]
        rw [mul_div_assoc, mul_pow]; ring

/-- **Dominated convergence for Fredholm determinants**: if a family of measurable kernels `K_n`
on `(s, ∞)²` satisfies a uniform row-exponential bound `|K_n x y| ≤ A exp(-c x)` and converges
pointwise to `K`, then `bbpFredDet (K_n n) s → bbpFredDet K s`. -/
theorem tendsto_fredholmDet_of_row_exp_bound {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K_n : ι → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {s c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hmeas_n : ∀ n, Measurable (Function.uncurry (K_n n)))
    (hbound : ∀ᶠ n in l, ∀ x > s, ∀ y > s, |K_n n x y| ≤ A * Real.exp (-c * x))
    (hlim : ∀ x > s, ∀ y > s, Tendsto (fun n ↦ K_n n x y) l (nhds (K x y))) :
    Tendsto (fun n ↦ bbpFredDet (K_n n) s) l (nhds (bbpFredDet K s)) := by
  have hterm (k : ℕ) :
      Tendsto (fun n ↦ bbpFredholmT (K_n n) s k) l (nhds (bbpFredholmT K s k)) := by
    dsimp only [bbpFredholmT]
    let dom : (Fin k → ℝ) → ℝ := fun x ↦
      (k : ℝ) ^ ((k : ℝ) / 2) * A ^ k * ∏ i : Fin k, Real.exp (-c * x i)
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s))) (l := l)
      (bound := dom)
      (Eventually.of_forall fun n ↦ (measurable_det_kernel (hmeas_n n) k).aestronglyMeasurable)
      ?_ ((integrableOn_prod_exp_pi hc s k).const_mul _) ?_
    · filter_upwards [hbound] with n hn
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
      rw [Real.norm_eq_abs]
      have hle := abs_det_le_of_row_bound (M := Matrix.of fun i j : Fin k ↦ K_n n (x i) (x j))
        (w := fun i ↦ A * Real.exp (-c * x i)) (fun _ ↦ by positivity)
        (fun i j ↦ hn (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j)))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      dsimp only [dom]; linarith
    · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
      simp_rw [Matrix.det_apply]
      have hterm_lim (σ : Equiv.Perm (Fin k)) :
          Tendsto (fun n ↦ Equiv.Perm.sign σ • ∏ i : Fin k, K_n n (x (σ i)) (x i)) l
            (nhds (Equiv.Perm.sign σ • ∏ i : Fin k, K (x (σ i)) (x i))) := by
        refine Tendsto.const_smul ?_ _
        have hprod : ∀ s : Finset (Fin k),
            Tendsto (fun n ↦ ∏ i ∈ s, K_n n (x (σ i)) (x i)) l
              (nhds (∏ i ∈ s, K (x (σ i)) (x i))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using tendsto_const_nhds
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hlim (x (σ a)) (hx (σ a) (Set.mem_univ _)) (x a) (hx a (Set.mem_univ _))).mul ih
        exact hprod Finset.univ
      have hsum : ∀ s : Finset (Equiv.Perm (Fin k)),
          Tendsto (fun n ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin k, K_n n (x (σ i)) (x i)) l
            (nhds (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin k, K (x (σ i)) (x i))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_lim a).add ih
      exact hsum Finset.univ
  let R : ℝ := A * Real.exp (-c * s) / c
  have hR : 0 ≤ R := by positivity
  refine tendsto_tsum_of_dominated_convergence (summable_hadamard_series hR)
    (fun k ↦ (hterm k).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))) ?_
  filter_upwards [hbound] with n hn k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  have hle := abs_fredholmTerm_le_of_row_exp_bound (hmeas_n n) hc hA hn k
  calc 1 / (k.factorial : ℝ) * |bbpFredholmT (K_n n) s k|
      ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * R ^ k) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (k : ℝ) ^ ((k : ℝ) / 2) * R ^ k / (k.factorial : ℝ) := by ring

/-- **Under standard Lean axioms, continuity of `tracyWidomGUECdf`** (without any megatheorems).
-/
theorem continuous_tracyWidomGUECdf_zfc : Continuous tracyWidomGUECdf := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hshift (t : ℝ) : tracyWidomGUECdf t =
      bbpFredDet (fun x y ↦ (airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re) 0 := by
    rw [← fredholmDet_shift (fun x y ↦ (airyKernel (x : ℂ) (y : ℂ)).re) t,
      tracyWidomGUECdf_def, bbpFredDet_def]
    congr 1; ext k; congr 1
    rw [airyFredholmTerm_def, bbp_fhTerm_def]
  rw [ContinuousAt, show tracyWidomGUECdf = fun t ↦
      bbpFredDet (fun x y ↦ (airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re) 0 from
      funext hshift]
  let A : ℝ := Real.exp (2 * (1 : ℝ) ^ 3 / 3) / (8 * Real.pi * 1 ^ 2) *
    Real.exp (-2 * (s₀ - 1))
  refine tendsto_fredholmDet_of_row_exp_bound (l := nhds s₀) (s := 0) (c := 1) (A := A)
    zero_lt_one (by positivity) ?_ ?_ ?_
  · intro t
    have hcont : Continuous fun p : ℝ × ℝ ↦
        (airyKernel ((p.1 + t : ℝ) : ℂ) ((p.2 + t : ℝ) : ℂ)).re :=
      Complex.continuous_re.comp <| continuous_uncurry_airyKernel.comp <|
        (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).prodMk
          (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))
    exact hcont.measurable
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with t ht x hx y hy
    have ht_lo : s₀ - 1 ≤ t := by
      have hdist : |t - s₀| < 1 := by simpa [Real.dist_eq] using ht
      linarith [(abs_lt.mp hdist).1]
    have hle := bbp_re_AiK_le_exp zero_lt_one (x + t) (y + t)
    have hexp : Real.exp (-1 * ((x + t) + (y + t))) ≤
        Real.exp (-2 * (s₀ - 1)) * Real.exp (-1 * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |(airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re|
        ≤ Real.exp (2 * (1 : ℝ) ^ 3 / 3) / (8 * Real.pi * 1 ^ 2) *
            Real.exp (-1 * ((x + t) + (y + t))) := hle
      _ ≤ Real.exp (2 * (1 : ℝ) ^ 3 / 3) / (8 * Real.pi * 1 ^ 2) *
            (Real.exp (-2 * (s₀ - 1)) * Real.exp (-1 * x)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = A * Real.exp (-1 * x) := by dsimp only [A]; ring
  · intro x _ y _
    have hcont : Continuous fun t : ℝ ↦
        (airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re :=
      Complex.continuous_re.comp <| continuous_uncurry_airyKernel.comp <|
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).prodMk
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))
    exact hcont.continuousAt.tendsto

/-- Rewriting `tracyWidomGOECdf s` as `bbpFredDet (fun x y ↦ Real.airyAi (x + y + s)) 0`. -/
theorem tracyWidomGOECdf_eq_fredholmDet (s : ℝ) :
    tracyWidomGOECdf s = bbpFredDet (fun x y ↦ Real.airyAi (x + y + s)) 0 := by
  rw [tracyWidomGOECdf_def, bbpFredDet_def]
  congr 1; ext k; congr 1
  rw [airyHankelFredholmTerm_def, bbp_fhTerm_def]
  congr 1; ext x; congr 1; ext i j
  simp only [Matrix.of_apply, Real.airyAi_def, Complex.ofReal_add]

/-- **Under standard Lean axioms, continuity of `tracyWidomGOECdf`** (without any megatheorems).
-/
theorem continuous_tracyWidomGOECdf_zfc : Continuous tracyWidomGOECdf := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt, show tracyWidomGOECdf =
      fun t ↦ bbpFredDet (fun x y ↦ Real.airyAi (x + y + t)) 0 from
      funext tracyWidomGOECdf_eq_fredholmDet]
  let A : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
    Real.exp (-(s₀ - 1))
  refine tendsto_fredholmDet_of_row_exp_bound (l := nhds s₀) (s := 0) (c := 1) (A := A)
    zero_lt_one (by positivity) ?_ ?_ ?_
  · intro t
    exact (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).measurable
  · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with t ht x _ y hy
    have ht_lo : s₀ - 1 ≤ t := by
      have hdist : |t - s₀| < 1 := by simpa [Real.dist_eq] using ht
      linarith [(abs_lt.mp hdist).1]
    have hle := bbp_abs_Ai_le_exp zero_lt_one (x + y + t)
    have hexp : Real.exp (-1 * (x + y + t)) ≤ Real.exp (-(s₀ - 1)) * Real.exp (-1 * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |Real.airyAi (x + y + t)|
        ≤ Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
            Real.exp (-1 * (x + y + t)) := hle
      _ ≤ Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1)) *
            (Real.exp (-(s₀ - 1)) * Real.exp (-1 * x)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = A * Real.exp (-1 * x) := by dsimp only [A]; ring
  · intro x _ y _
    exact (Real.continuous_airyAi.comp (continuous_const.add continuous_id)).continuousAt.tendsto

/-! ### Principal minor expansion and piecewise-constant step-kernel Fredholm identity -/

/-- **Principal minor expansion of `det(1 - M)`**:
`(1 - M).det = ∑ S : Finset (Fin N), (-1) ^ S.card * (M.submatrix ((↑) : S → Fin N) (↑)).det`. -/
theorem det_one_sub_eq_sum_principal_minors {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (1 - M).det =
      ∑ S : Finset (Fin N),
        (-1 : ℝ) ^ S.card *
          (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
  rw [← Matrix.eval_one_charpolyRev,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le M.natDegree_charpolyRev_le)]
  simp only [one_pow, mul_one, Matrix.coeff_charpolyRev, Finset.mul_sum, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun S hS ↦ ?_
    · ext S; simp [Finset.mem_powersetCard]
    · rw [(Finset.mem_filter.mp hS).2]
  · intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ S).trans (by simp)

/-- Grid cell index `⌈x / h⌉₊ - 1` for piecewise-constant discretization on `(0, N h]`. -/
def cellIdx (_N : ℕ) (h x : ℝ) : ℕ := Nat.ceil (x / h) - 1

/-- On the `m`-th cell `(m h, (m + 1) h]`, `cellIdx N h x = m`. -/
theorem cellIdx_eq_of_mem_Ioc {N : ℕ} {h : ℝ} (hh : 0 < h) (m : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioc ((m : ℝ) * h) (((m : ℝ) + 1) * h)) :
    cellIdx N h x = m.val := by
  dsimp only [cellIdx]
  have h1 : (m : ℝ) < x / h := (lt_div_iff₀ hh).mpr hx.1
  have h2 : x / h ≤ (m : ℝ) + 1 := (div_le_iff₀ hh).mpr hx.2
  have hceil : Nat.ceil (x / h) = m.val + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m.val)]
    push_cast; exact ⟨by linarith, by linarith⟩
  omega

/-- Every `x ∈ (0, N h]` lies in the cell `(cellIdx N h x * h, (cellIdx N h x + 1) * h]`. -/
theorem mem_Ioc_of_pos_le {N : ℕ} {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx0 : 0 < x) (hxN : x ≤ (N : ℝ) * h) :
    cellIdx N h x < N ∧
      x ∈ Set.Ioc ((cellIdx N h x : ℝ) * h) (((cellIdx N h x : ℝ) + 1) * h) := by
  dsimp only [cellIdx]
  have hxpos : 0 < x / h := div_pos hx0 hh
  have hc_pos : 1 ≤ Nat.ceil (x / h) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hxpos)
  have hc_le : Nat.ceil (x / h) ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hxN)
  have hsub_lt : Nat.ceil (x / h) - 1 < N := by omega
  have hlt : ((Nat.ceil (x / h) - 1 : ℕ) : ℝ) < x / h :=
    Nat.lt_ceil.mp (by omega : Nat.ceil (x / h) - 1 < Nat.ceil (x / h))
  have hle : x / h ≤ ((Nat.ceil (x / h) - 1 : ℕ) : ℝ) + 1 := by
    have heq : ((Nat.ceil (x / h) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (x / h) : ℝ) := by
      have : (Nat.ceil (x / h) - 1) + 1 = Nat.ceil (x / h) := Nat.sub_add_cancel hc_pos
      exact_mod_cast this
    rw [heq]; exact Nat.le_ceil _
  exact ⟨hsub_lt, (lt_div_iff₀ hh).mp hlt, (div_le_iff₀ hh).mp hle⟩

/-- Piecewise-constant step kernel associated to an `N × N` matrix `M` and mesh width `h`. -/
def stepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (x y : ℝ) : ℝ :=
  if hx : 0 < x ∧ x ≤ (N : ℝ) * h ∧ cellIdx N h x < N then
    if hy : 0 < y ∧ y ≤ (N : ℝ) * h ∧ cellIdx N h y < N then
      h⁻¹ * M ⟨cellIdx N h x, hx.2.2⟩ ⟨cellIdx N h y, hy.2.2⟩
    else 0
  else 0

/-- Definitional expansion of `ProbabilityTheory.stepKernel`. -/
theorem stepKernel_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (x y : ℝ) :
    stepKernel M h x y =
      if hx : 0 < x ∧ x ≤ (N : ℝ) * h ∧ cellIdx N h x < N then
        if hy : 0 < y ∧ y ≤ (N : ℝ) * h ∧ cellIdx N h y < N then
          h⁻¹ * M ⟨cellIdx N h x, hx.2.2⟩ ⟨cellIdx N h y, hy.2.2⟩
        else 0
      else 0 := (rfl)

/-- The step kernel of the zero matrix vanishes identically. -/
@[simp]
theorem stepKernel_zero {N : ℕ} (h x y : ℝ) :
    stepKernel (0 : Matrix (Fin N) (Fin N) ℝ) h x y = 0 := by
  simp [stepKernel_def]

/-- The step kernel vanishes for non-positive first argument. -/
@[simp]
theorem stepKernel_of_le_zero_left {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    {x : ℝ} (hx : x ≤ 0) (y : ℝ) : stepKernel M h x y = 0 := by
  rw [stepKernel_def]
  split_ifs with h1 h2
  · exact absurd h1.1 (not_lt.mpr hx)
  · rfl
  · rfl

/-- The step kernel vanishes for non-positive second argument. -/
@[simp]
theorem stepKernel_of_le_zero_right {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ)
    (x : ℝ) {y : ℝ} (hy : y ≤ 0) : stepKernel M h x y = 0 := by
  rw [stepKernel_def]
  split_ifs with h1 h2
  · exact absurd h2.1 (not_lt.mpr hy)
  · rfl
  · rfl

/-- Measurability of the piecewise-constant step kernel `stepKernel M h`. -/
theorem measurable_stepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {h : ℝ} (hh : 0 < h) :
    Measurable (Function.uncurry (stepKernel M h)) := by
  have hcell : ∀ i j : Fin N, MeasurableSet
      (Set.Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h) ×ˢ
        Set.Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h)) := fun _ _ ↦
    measurableSet_Ioc.prod measurableSet_Ioc
  have heq : Function.uncurry (stepKernel M h) = fun p : ℝ × ℝ ↦
      ∑ i : Fin N, ∑ j : Fin N,
        (Set.Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h) ×ˢ
          Set.Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h)).indicator
          (fun _ ↦ h⁻¹ * M i j) p := by
    ext ⟨x, y⟩
    dsimp only [Function.uncurry, stepKernel]
    by_cases hx : 0 < x ∧ x ≤ (N : ℝ) * h
    · by_cases hy : 0 < y ∧ y ≤ (N : ℝ) * h
      · obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) hh hx.1 hx.2
        obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) hh hy.1 hy.2
        rw [dite_eq_left_of_eq_true (eq_true ⟨hx.1, hx.2, hix⟩),
          dite_eq_left_of_eq_true (eq_true ⟨hy.1, hy.2, hiy⟩)]
        symm
        rw [Finset.sum_eq_single ⟨cellIdx N h x, hix⟩]
        · rw [Finset.sum_eq_single ⟨cellIdx N h y, hiy⟩]
          · exact Set.indicator_of_mem (Set.mk_mem_prod hmx hmy) _
          · intro j _ hj
            refine Set.indicator_of_notMem (fun hm ↦ hj ?_) _
            ext; exact (cellIdx_eq_of_mem_Ioc hh j hm.2).symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          refine Set.indicator_of_notMem (fun hm ↦ hi ?_) _
          ext; exact (cellIdx_eq_of_mem_Ioc hh i hm.1).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hny : ¬ (0 < y ∧ y ≤ (N : ℝ) * h ∧ cellIdx N h y < N) := fun h' ↦ hy ⟨h'.1, h'.2.1⟩
        have hsum0 : ∑ i : Fin N, ∑ j : Fin N,
            (Set.Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h) ×ˢ
              Set.Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h)).indicator
              (fun _ ↦ h⁻¹ * M i j) (x, y) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          refine Set.indicator_of_notMem (fun hm ↦ hy ?_) _
          have h1 : 0 < y := lt_of_le_of_lt (by positivity) hm.2.1
          have h2 : y ≤ (N : ℝ) * h := hm.2.2.trans (by
            have : ((j.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast j.isLt
            nlinarith)
          exact ⟨h1, h2⟩
        rw [hsum0]
        by_cases hxc : 0 < x ∧ x ≤ (N : ℝ) * h ∧ cellIdx N h x < N
        · rw [dite_eq_left_of_eq_true (eq_true hxc), dite_eq_right_of_eq_false (eq_false hny)]
        · rw [dite_eq_right_of_eq_false (eq_false hxc)]
    · have hnx : ¬ (0 < x ∧ x ≤ (N : ℝ) * h ∧ cellIdx N h x < N) := fun h' ↦ hx ⟨h'.1, h'.2.1⟩
      rw [dite_eq_right_of_eq_false (eq_false hnx)]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      refine Set.indicator_of_notMem (fun hm ↦ hx ?_) _
      have h1 : 0 < x := lt_of_le_of_lt (by positivity) hm.1.1
      have h2 : x ≤ (N : ℝ) * h := hm.1.2.trans (by
        have : ((i.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast i.isLt
        nlinarith)
      exact ⟨h1, h2⟩
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator (hcell i j)

private lemma fredholmTerm_stepKernel {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {h : ℝ} (hh : 0 < h)
    (k : ℕ) :
    bbpFredholmT (stepKernel M h) 0 k =
      ∑ idx : Fin k → Fin N, (M.submatrix idx idx).det := by
  classical
  dsimp only [bbpFredholmT]
  let box (idx : Fin k → Fin N) : Set (Fin k → ℝ) :=
    Set.pi Set.univ fun a ↦ Set.Ioc ((idx a : ℝ) * h) (((idx a : ℝ) + 1) * h)
  have hbox_meas (idx : Fin k → Fin N) : MeasurableSet (box idx) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hbox_disj : Pairwise (Function.onFun Disjoint box) := by
    intro idx₁ idx₂ hne
    rw [Function.ne_iff] at hne
    obtain ⟨a, ha⟩ := hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 := cellIdx_eq_of_mem_Ioc hh (idx₁ a) (hx₁ a (Set.mem_univ a))
    have h2 := cellIdx_eq_of_mem_Ioc hh (idx₂ a) (hx₂ a (Set.mem_univ a))
    exact ha (Fin.ext (h1.symm.trans h2))
  let S₀ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Ioc 0 ((N : ℝ) * h)
  have hS₀_eq : S₀ = ⋃ idx : Fin k → Fin N, box idx := by
    ext x
    simp only [S₀, box, Set.mem_univ_pi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      refine ⟨fun a ↦ ⟨cellIdx N h (x a), (mem_Ioc_of_pos_le hh (hx a).1 (hx a).2).1⟩, fun a ↦ ?_⟩
      exact (mem_Ioc_of_pos_le hh (hx a).1 (hx a).2).2
    · rintro ⟨idx, hidx⟩ a
      have h1 : 0 < x a := lt_of_le_of_lt (by positivity) (hidx a).1
      have h2 : x a ≤ (N : ℝ) * h := (hidx a).2.trans (by
        have : ((idx a : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast (idx a).isLt
        nlinarith)
      exact ⟨h1, h2⟩
  have hS₀_sub : S₀ ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) := by
    intro x hx a _
    exact (hx a (Set.mem_univ a)).1
  have hzero_outside : ∀ x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
      x ∉ S₀ → (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)).det = 0 := by
    intro x _ hx
    simp only [S₀, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨a, ha⟩ := hx
    refine Matrix.det_eq_zero_of_row_eq_zero a fun j ↦ ?_
    simp only [Matrix.of_apply, stepKernel]
    have hnot : ¬ (0 < x a ∧ x a ≤ (N : ℝ) * h ∧ cellIdx N h (x a) < N) :=
      fun h' ↦ ha ⟨h'.1, h'.2.1⟩
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hrestrict :
      ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)).det =
        ∫ x in S₀, (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)).det := by
    have hmeas_S₀ : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    rw [← integral_indicator hmeas_S₀,
      ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
    congr 1; ext x
    by_cases h1 : x ∈ S₀
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hS₀_sub h1)]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : x ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))
      · rw [Set.indicator_of_mem h2, hzero_outside x h2 h1]
      · rw [Set.indicator_of_notMem h2]
  have hconst_box (idx : Fin k → Fin N) : ∀ x ∈ box idx,
      (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)).det =
        h⁻¹ ^ k * (M.submatrix idx idx).det := by
    intro x hx
    have hmat : (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)) =
        h⁻¹ • M.submatrix idx idx := by
      ext i j
      have hi := hx i (Set.mem_univ i)
      have hj := hx j (Set.mem_univ j)
      have hci := cellIdx_eq_of_mem_Ioc hh (idx i) hi
      have hcj := cellIdx_eq_of_mem_Ioc hh (idx j) hj
      have hi1 : 0 < x i := lt_of_le_of_lt (by positivity) hi.1
      have hi2 : x i ≤ (N : ℝ) * h := hi.2.trans (by
        have : ((idx i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast (idx i).isLt
        nlinarith)
      have hj1 : 0 < x j := lt_of_le_of_lt (by positivity) hj.1
      have hj2 : x j ≤ (N : ℝ) * h := hj.2.trans (by
        have : ((idx j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast (idx j).isLt
        nlinarith)
      have hcond_i : 0 < x i ∧ x i ≤ (N : ℝ) * h ∧ cellIdx N h (x i) < N :=
        ⟨hi1, hi2, by rw [hci]; exact (idx i).isLt⟩
      have hcond_j : 0 < x j ∧ x j ≤ (N : ℝ) * h ∧ cellIdx N h (x j) < N :=
        ⟨hj1, hj2, by rw [hcj]; exact (idx j).isLt⟩
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
        stepKernel, dite_eq_left_of_eq_true (eq_true hcond_i),
        dite_eq_left_of_eq_true (eq_true hcond_j)]
      congr 1; exact congrArg₂ M (Fin.ext hci) (Fin.ext hcj)
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hint_box (idx : Fin k → Fin N) :
      IntegrableOn (fun x : Fin k → ℝ ↦
          (Matrix.of fun i j : Fin k ↦ stepKernel M h (x i) (x j)).det)
        (box idx) volume := by
    have hvol_lt : volume (box idx) < ⊤ := by
      dsimp only [box]
      rw [MeasureTheory.volume_pi_pi]
      refine ENNReal.prod_lt_top fun a _ ↦ ?_
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hc_int : IntegrableOn (fun _ : Fin k → ℝ ↦ h⁻¹ ^ k * (M.submatrix idx idx).det)
        (box idx) volume := integrableOn_const hvol_lt.ne
    exact hc_int.congr_fun (fun x hx ↦ (hconst_box idx x hx).symm) (hbox_meas idx)
  rw [hrestrict, hS₀_eq, show (⋃ idx : Fin k → Fin N, box idx) =
      ⋃ idx ∈ (Finset.univ : Finset (Fin k → Fin N)), box idx by simp,
    MeasureTheory.integral_biUnion_finset _ (fun idx _ ↦ hbox_meas idx)
      (fun idx₁ _ idx₂ _ hne ↦ hbox_disj hne) (fun idx _ ↦ hint_box idx)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [setIntegral_congr_fun (hbox_meas idx) (hconst_box idx), setIntegral_const, smul_eq_mul]
  have hvol : (volume (box idx)).toReal = h ^ k := by
    dsimp only [box]
    rw [MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]
    have h1 (a : Fin k) : (volume (Set.Ioc ((idx a : ℝ) * h) (((idx a : ℝ) + 1) * h))).toReal =
        h := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      ring
    simp_rw [h1]
    simp
  rw [Measure.real_def, hvol, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]

/-- Exact Fredholm determinant of a piecewise-constant step kernel:
`bbpFredDet (stepKernel M h) 0 = (1 - M).det`. -/
theorem fredholmDet_stepKernel_eq_det_one_sub {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {h : ℝ} (hh : 0 < h) :
    bbpFredDet (stepKernel M h) 0 = (1 - M).det := by
  classical
  have hterm_eq (k : ℕ) :
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * bbpFredholmT (stepKernel M h) 0 k =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (-1 : ℝ) ^ S.card *
            (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
    rw [fredholmTerm_stepKernel M hh k]
    have hnoninj : ∀ idx : Fin k → Fin N, ¬ Function.Injective idx →
        (M.submatrix idx idx).det = 0 := by
      intro idx hni
      rw [Function.Injective] at hni
      push Not at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      refine Matrix.det_zero_of_row_eq hne ?_
      ext m; simp [Matrix.submatrix_apply, hij]
    have hsum_inj :
        ∑ idx : Fin k → Fin N, (M.submatrix idx idx).det =
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
            (k.factorial : ℝ) *
              (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
      rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin N ↦ Function.Injective f)
        (fun idx _ hne ↦ by by_contra hni; exact hne (hnoninj idx hni))]
      have hfiber :
          ∑ idx ∈ Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f),
              (M.submatrix idx idx).det =
            ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
              ∑ idx ∈ (Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
                  (fun f ↦ Finset.univ.image f = S),
                (M.submatrix idx idx).det := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun f : Fin k → Fin N ↦ Finset.univ.image f)
          (t := Finset.powersetCard k (Finset.univ : Finset (Fin N)))]
        intro f hf
        rw [Finset.mem_filter] at hf
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective Finset.univ hf.2, Finset.card_fin]⟩
      rw [hfiber]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_powersetCard] at hS
      have hconst : ∀ idx ∈
          (Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
            (fun f ↦ Finset.univ.image f = S),
          (M.submatrix idx idx).det =
            (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
        intro idx hidx
        rw [Finset.mem_filter, Finset.mem_filter] at hidx
        obtain ⟨⟨_, hinj⟩, himg⟩ := hidx
        let e : Fin k ≃ S :=
          Equiv.ofBijective (fun i ↦ ⟨idx i,
              by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
            ⟨fun i j hij ↦ hinj (congrArg Subtype.val hij),
             fun ⟨y, hy⟩ ↦ by
               rw [← himg, Finset.mem_image] at hy
               obtain ⟨i, _, hi⟩ := hy
               exact ⟨i, Subtype.ext hi⟩⟩
        have hsub : M.submatrix idx idx =
            (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).submatrix e e := by
          ext i j; rfl
        rw [hsub, Matrix.det_submatrix_equiv_self]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard :
          ((Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
            (fun f ↦ Finset.univ.image f = S)).card = k.factorial := by
        let φ : (Fin k ≃ S) → (Fin k → Fin N) := fun e i ↦ (e i : Fin N)
        have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ by
          ext i; exact congrArg Fin.val (congrFun h i)
        have hset :
            (Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
              (fun f ↦ Finset.univ.image f = S) = Finset.univ.image φ := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hinj, himg⟩
            refine ⟨Equiv.ofBijective
              (fun i ↦ ⟨f i, by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
              ⟨fun i j hij ↦ hinj (congrArg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
                rw [← himg, Finset.mem_image] at hy
                obtain ⟨i, _, hi⟩ := hy
                exact ⟨i, Subtype.ext hi⟩⟩, rfl⟩
          · rintro ⟨e, rfl⟩
            refine ⟨fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
            constructor
            · rintro ⟨i, rfl⟩; exact (e i).property
            · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
        rw [hset, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
        have hEq : Fin k ≃ S := Fintype.equivOfCardEq (by simp [hS.2])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) hEq.symm),
          Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast hcard
    rw [hsum_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    rw [hS.2]; field_simp [hfac_ne]
  rw [bbpFredDet_def, det_one_sub_eq_sum_principal_minors]
  simp_rw [hterm_eq]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · have hpart :
        ∑ k ∈ Finset.range (N + 1),
            ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
              (-1 : ℝ) ^ S.card *
                (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det =
          ∑ S : Finset (Fin N),
            (-1 : ℝ) ^ S.card *
              (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext S; simp [Finset.mem_powersetCard]
      · intro S _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (Finset.card_le_univ S).trans (by simp)
    exact hpart
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hemp : Finset.powersetCard k (Finset.univ : Finset (Fin N)) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp; omega
    rw [hemp, Finset.sum_empty]

end ProbabilityTheory
