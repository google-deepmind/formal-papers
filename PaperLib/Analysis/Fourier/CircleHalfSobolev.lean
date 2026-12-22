module

public import PaperLib.Analysis.Fourier.CircleRealFourier
import Mathlib.Analysis.PSeries

/-!
# Boundary Dirichlet Energy and `CircleHalfSobolev` on `AddCircle (2π)`

The extended-valued boundary Dirichlet energy `circleDirichletEnergy`, the real fractional Sobolev
Hilbert space `PaperLib.AddCircle.CircleHalfSobolev` (`H^{1/2}(ℝ / 2πℤ)`), its surjective `ℝ`-linear
isometry onto `lp (fun _ : ℤ ↦ ℝ) 2`, its continuous linear embedding into
`TauCeti.CircleSobolev (1 / 2) ℂ`, rational trigonometric density, and an explicit continuous
lacunary cosine series with infinite boundary Dirichlet energy, proved under standard Lean axioms.

## Main definitions

* `PaperLib.AddCircle.circleDirichletEnergy`: extended-valued boundary Dirichlet energy in `ℝ≥0∞`.
* `PaperLib.AddCircle.CircleHalfSobolev`: the real fractional Sobolev Hilbert space
  `H^{1/2}(AddCircle (2 * Real.pi))`.
* `PaperLib.AddCircle.CircleHalfSobolev.circleHalfSobolevEquivLp`: surjective `ℝ`-linear isometry
  onto `lp (fun _ : ℤ ↦ ℝ) 2`.
* `PaperLib.AddCircle.CircleHalfSobolev.toLpCLM`,
  `PaperLib.AddCircle.CircleHalfSobolev.toCircleSobolevCLM`: continuous embeddings into `L²` and
  `TauCeti.CircleSobolev (1 / 2) ℂ`.
* `PaperLib.AddCircle.lacunaryCosSeries`: continuous lacunary cosine series with infinite boundary
  Dirichlet energy.

## Main results

* `PaperLib.AddCircle.circleDirichletEnergy_add_of_disjoint_freq`: additivity of boundary Dirichlet
  energy on functions with disjoint positive frequency supports.
* `PaperLib.AddCircle.CircleHalfSobolev.norm_sq_eq`,
  `PaperLib.AddCircle.CircleHalfSobolev.tendsto_partialSum`,
  `PaperLib.AddCircle.CircleHalfSobolev.span_rat_trigModeSet_closure_eq_top`: norm identity,
  partial-sum convergence, and rational trigonometric density in `H^{1/2}`.
* `PaperLib.AddCircle.circleDirichletEnergy_lacunaryCosSeries`: existence of a continuous function
  on `AddCircle (2 * Real.pi)` with `circleDirichletEnergy = ⊤`.

## References

* A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge University Press, 2002,
  ISBN 978-0-521-81805-6.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  ISBN 978-0-12-044143-3.
* Holger Boche, Volker Pohl, H. Vincent Poor, *Arithmetic Complexity of Solutions of the
  Dirichlet Problem*, arXiv:2601.06954 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Complex _root_.AddCircle
open scoped ENNReal NNReal Real InnerProductSpace

namespace PaperLib

namespace AddCircle

local instance instFactTwoPiPosHalf : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

private lemma integrable_mul_realCosMode {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (n : ℕ) :
    Integrable (fun θ ↦ f θ * realCosMode n θ) haarAddCircle := by
  simpa only [mul_comm] using hf.bdd_mul (c := 1) (continuous_realCosMode n).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by simpa only [Real.norm_eq_abs] using abs_realCosMode_le_one n θ)

private lemma hasSum_int_split {g : ℤ → ℝ} {s : ℝ} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ g (n + 1 : ℤ) + g (-((n + 1 : ℤ)))) (s - g 0) := by
  simpa [Finset.sum_range_one, sub_eq_add_neg, add_assoc] using
    (hasSum_nat_add_iff' 1).mpr hg.nat_add_neg

private lemma tsum_ite_le_eq_tsum_nat_add {a : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha : Summable a) (N : ℕ) : (∑' n : ℕ, if N ≤ n then a n else 0) = ∑' k : ℕ, a (k + N) := by
  have hsub : Summable fun n : ℕ ↦ if N ≤ n then a n else 0 :=
    Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, ha_nonneg n])
      (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, ha_nonneg n]) ha
  have hnat := (hasSum_nat_add_iff' N).mpr hsub.hasSum
  have hzero : ∑ i ∈ Finset.range N, (if N ≤ i then a i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' : ¬ N ≤ i := by rw [Finset.mem_range] at hi; omega
      simp [hi']
  rw [hzero, sub_zero] at hnat; rw [← hnat.tsum_eq]
  exact tsum_congr fun k ↦ by simp [Nat.le_add_left N k]

private lemma tendsto_tsum_nat_add_zero {a : ℕ → ℝ} (ha : Summable a) :
    Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) Filter.atTop (nhds 0) := by
  have h0' := (tendsto_const_nhds (x := ∑' n : ℕ, a n)).sub ha.hasSum.tendsto_sum_nat
  rw [sub_self] at h0'
  exact h0'.congr fun N ↦ (eq_sub_of_add_eq' (ha.sum_add_tsum_nat_add N)).symm

private lemma realCoeff_sub_realFourierPartialSum {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (N m : ℕ) :
    realCosCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) m =
      (if N < m then realCosCoeff f m else 0) ∧
    realSinCoeff (fun θ ↦ f θ - realFourierPartialSum f N θ) m =
      (if N < m then realSinCoeff f m else 0) := by
  have hintp : Integrable (realFourierPartialSum f N) haarAddCircle :=
    (continuous_realFourierPartialSum f N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change realCosCoeff (f - realFourierPartialSum f N) m = _ ∧
    realSinCoeff (f - realFourierPartialSum f N) m = _
  rw [realCosCoeff_sub hf hintp, realSinCoeff_sub hf hintp,
    realCosCoeff_realFourierPartialSum, realSinCoeff_realFourierPartialSum]
  exact ⟨by split_ifs <;> first | omega | ring, by split_ifs <;> first | omega | ring⟩

private lemma span_rat_topologicalClosure_eq_top_of_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [ContinuousConstSMul ℚ E] {S : Set E}
    (hS : (Submodule.span ℝ S).topologicalClosure = ⊤) :
    (Submodule.span ℚ S).topologicalClosure = ⊤ := by
  have hq : ∀ (q : ℚ) (x : E), x ∈ closure (Submodule.span ℚ S : Set E) →
      (q : ℝ) • x ∈ closure (Submodule.span ℚ S : Set E) := fun q x hx ↦ by
    rw [Rat.cast_smul_eq_qsmul ℝ]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact Submodule.smul_mem _ q hy)
      (image_closure_subset_closure_image (continuous_const_smul q) ⟨x, hx, rfl⟩)
  let C : Submodule ℝ E :=
    { carrier := closure (Submodule.span ℚ S : Set E)
      zero_mem' := subset_closure (Submodule.zero_mem _)
      add_mem' := fun {x y} hx hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦
        let ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
        let ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
        ⟨a + b, Submodule.add_mem _ ha hb,
          (dist_add_add_le x y a b).trans_lt ((add_lt_add hxa hyb).trans_le (by linarith))⟩
      smul_mem' := fun r x hx ↦ by
        have hr : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_range]; exact Set.mem_univ r
        exact closure_minimal (by rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact hq q x hx) isClosed_closure
          (image_closure_subset_closure_image
            (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • x) ⟨r, hr, rfl⟩) }
  have hle : Submodule.span ℝ S ≤ C :=
    Submodule.span_le.mpr fun _ hx ↦ subset_closure (Submodule.subset_span hx)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, dense_iff_closure_eq]
  exact Set.eq_univ_iff_forall.mpr fun x ↦ closure_minimal hle isClosed_closure
    (by rw [← Submodule.topologicalClosure_coe, hS, Submodule.top_coe]; exact Set.mem_univ x)

/-! ### Boundary Dirichlet Energy and `CircleHalfSobolev` -/

/-- Extended-valued boundary Dirichlet energy
`E(f) = (1 / 2) * ∑' n : ℕ, (n + 1) * (a_{n+1}(f)^2 + b_{n+1}(f)^2)` in `ℝ≥0∞`. -/
def circleDirichletEnergy (f : AddCircle (2 * Real.pi) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * ∑' n : ℕ, ENNReal.ofReal
    ((n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2))

/-- Fourier series formula for the boundary Dirichlet energy `circleDirichletEnergy`. -/
theorem circleDirichletEnergy_eq_tsum (f : AddCircle (2 * Real.pi) → ℝ) :
    circleDirichletEnergy f = ENNReal.ofReal (1 / 2) * ∑' n : ℕ, ENNReal.ofReal
      ((n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)) := by rfl

theorem circleDirichletEnergy_congr_ae {f g : AddCircle (2 * Real.pi) → ℝ}
    (h : f =ᵐ[haarAddCircle] g) : circleDirichletEnergy f = circleDirichletEnergy g := by
  simp only [circleDirichletEnergy, realCosCoeff_congr_ae h, realSinCoeff_congr_ae h]

@[simp] theorem circleDirichletEnergy_zero :
    circleDirichletEnergy (0 : AddCircle (2 * Real.pi) → ℝ) = 0 := by
  simp [circleDirichletEnergy]

@[simp] theorem circleDirichletEnergy_const (c : ℝ) :
    circleDirichletEnergy (fun _ : AddCircle (2 * Real.pi) ↦ c) = 0 := by
  simp [circleDirichletEnergy, realCosCoeff_const]

theorem circleDirichletEnergy_sub_const {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (c : ℝ) :
    circleDirichletEnergy (fun θ ↦ f θ - c) = circleDirichletEnergy f := by
  have hc : Integrable (fun _ : AddCircle (2 * Real.pi) ↦ c) haarAddCircle := integrable_const c
  rw [circleDirichletEnergy, circleDirichletEnergy]; congr 1; refine tsum_congr fun k ↦ ?_
  change ENNReal.ofReal (_ * (realCosCoeff (f - fun _ ↦ c) _ ^ 2 +
    realSinCoeff (f - fun _ ↦ c) _ ^ 2)) = _
  rw [realCosCoeff_sub hf hc, realSinCoeff_sub hf hc, realCosCoeff_const, realSinCoeff_const,
    ite_eq_right (Nat.succ_ne_zero k), sub_zero, sub_zero]

theorem circleDirichletEnergy_smul (c : ℝ) (f : AddCircle (2 * Real.pi) → ℝ) :
    circleDirichletEnergy (c • f) = ENNReal.ofReal (c ^ 2) * circleDirichletEnergy f := by
  rw [circleDirichletEnergy, circleDirichletEnergy, ← mul_assoc,
    mul_comm (ENNReal.ofReal (c ^ 2)), mul_assoc,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (c ^ 2))]
  refine congr_arg _ (tsum_congr fun n ↦ ?_)
  rw [realCosCoeff_smul, realSinCoeff_smul, ← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; ring

theorem circleDirichletEnergy_realCosMode (n : ℕ) :
    circleDirichletEnergy (realCosMode n) =
      if n = 0 then 0 else ENNReal.ofReal ((n : ℝ) / 2) := by
  rcases n with _ | m
  · simp [circleDirichletEnergy, realCosCoeff_realCosMode]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, circleDirichletEnergy, realSinCoeff_realCosMode,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hts : ∑' k : ℕ, ENNReal.ofReal
        ((k + 1 : ℝ) * realCosCoeff (realCosMode (m + 1)) (k + 1) ^ 2) =
        ENNReal.ofReal (m + 1 : ℝ) := by
      rw [tsum_eq_single m]
      · simp [realCosCoeff_realCosMode]
      · intro k hk; simp [realCosCoeff_realCosMode, hk.symm]
    rw [hts, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; push_cast; ring

theorem circleDirichletEnergy_realSinMode (n : ℕ) :
    circleDirichletEnergy (realSinMode n) =
      if n = 0 then 0 else ENNReal.ofReal ((n : ℝ) / 2) := by
  rcases n with _ | m
  · rw [show realSinMode 0 = 0 from funext realSinMode_zero]; simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, circleDirichletEnergy, realCosCoeff_realSinMode,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hts : ∑' k : ℕ, ENNReal.ofReal
        ((k + 1 : ℝ) * realSinCoeff (realSinMode (m + 1)) (k + 1) ^ 2) =
        ENNReal.ofReal (m + 1 : ℝ) := by
      rw [tsum_eq_single m]
      · simp [realSinCoeff_realSinMode (Nat.succ_pos m)]
      · intro k hk; simp [realSinCoeff_realSinMode (Nat.succ_pos m), hk.symm]
    rw [hts, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; push_cast; ring

theorem circleDirichletEnergy_add_of_disjoint_freq {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle)
    (hdisj : ∀ n : ℕ, (realCosCoeff f (n + 1) = 0 ∧ realSinCoeff f (n + 1) = 0) ∨
      (realCosCoeff g (n + 1) = 0 ∧ realSinCoeff g (n + 1) = 0)) :
    circleDirichletEnergy (f + g) = circleDirichletEnergy f + circleDirichletEnergy g := by
  simp only [circleDirichletEnergy, ← mul_add,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine congr_arg _ (tsum_congr fun n ↦ ?_)
  rw [realCosCoeff_add hf hg, realSinCoeff_add hf hg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; rcases hdisj n with ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> simp [hc, hs]

theorem circleDirichletEnergy_realFourierPartialSum (f : AddCircle (2 * Real.pi) → ℝ) (N : ℕ) :
    circleDirichletEnergy (realFourierPartialSum f N) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
        (n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)) := by
  rw [circleDirichletEnergy, tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [realCosCoeff_realFourierPartialSum, realSinCoeff_realFourierPartialSum,
        show ¬ n + 1 ≤ N by omega])]
  have hsum : ∑ n ∈ Finset.range N, ENNReal.ofReal ((n + 1 : ℝ) *
      (realCosCoeff (realFourierPartialSum f N) (n + 1) ^ 2 +
        realSinCoeff (realFourierPartialSum f N) (n + 1) ^ 2)) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal
        ((n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.mem_range] at hn
      simp [realCosCoeff_realFourierPartialSum, realSinCoeff_realFourierPartialSum,
        Nat.succ_le_of_lt hn]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]

private lemma tsum_ofReal_ne_top_iff {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑' i : ι, ENNReal.ofReal (a i)) ≠ ⊤ ↔ Summable a := by
  have h1 : (fun i : ι ↦ ENNReal.ofReal (a i)) = fun i ↦ (Real.toNNReal (a i) : ℝ≥0∞) :=
    funext fun i ↦ (ENNReal.ofNNReal_toNNReal (a i)).symm
  rw [h1, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact summable_congr fun i ↦ Real.coe_toNNReal (a i) (ha i)

theorem circleDirichletEnergy_lt_top_iff (f : AddCircle (2 * Real.pi) → ℝ) :
    circleDirichletEnergy f < ⊤ ↔ Summable fun n : ℕ ↦
      (n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2)
  have h0 : ENNReal.ofReal (1 / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hlt : circleDirichletEnergy f < ⊤ ↔ ∑' n : ℕ, ENNReal.ofReal (a n) ≠ ⊤ := by
    rw [circleDirichletEnergy]
    by_cases hs : (∑' n : ℕ, ENNReal.ofReal (a n)) = ⊤
    · rw [hs, ENNReal.mul_top h0]; simp
    · exact iff_of_true (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hs)) hs
  exact hlt.trans (tsum_ofReal_ne_top_iff fun _ ↦ by positivity)

theorem toReal_circleDirichletEnergy {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : circleDirichletEnergy f < ⊤) :
    (circleDirichletEnergy f).toReal = (1 / 2 : ℝ) * ∑' n : ℕ,
      (n + 1 : ℝ) * (realCosCoeff f (n + 1) ^ 2 + realSinCoeff f (n + 1) ^ 2) := by
  have hsum := (circleDirichletEnergy_lt_top_iff f).mp hf
  rw [circleDirichletEnergy, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

theorem circleDirichletEnergy_eq_tsum_abs_fourierCoeff {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f haarAddCircle) :
    circleDirichletEnergy f =
      ∑' k : ℤ, ENNReal.ofReal
        (|(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2) := by
  let g : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (|(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2)
  have hsplit : ∑' k : ℤ, g k = g 0 + ∑' n : ℕ, (g (n + 1 : ℤ) + g (-((n + 1 : ℤ)))) := by
    rw [tsum_of_add_one_of_neg_add_one (f := g) CompleteLattice.summable CompleteLattice.summable,
      add_right_comm, add_comm _ (g 0),
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  change circleDirichletEnergy f = ∑' k : ℤ, g k
  rw [hsplit, show g 0 = 0 by simp [g], zero_add, circleDirichletEnergy,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (1 / 2))]
  refine tsum_congr fun n ↦ ?_; dsimp only [g]
  have h1 : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n + 1 : ℝ) := by
    push_cast; exact abs_of_nonneg (by positivity)
  have h2 : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = (n + 1 : ℝ) := by
    push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
  rw [h2, h1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; have hn := norm_sq_fourierCoeff_ofReal_add_neg hf (n + 1); push_cast at hn ⊢
  rw [show ((n : ℝ) + 1) * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) ((n : ℤ) + 1)‖ ^ 2 +
      ((n : ℝ) + 1) * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (-((n : ℤ) + 1))‖ ^ 2 =
      ((n : ℝ) + 1) * (‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) ((n : ℤ) + 1)‖ ^ 2 +
      ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) (-((n : ℤ) + 1))‖ ^ 2) by ring, hn]; ring

theorem circleDirichletEnergy_lt_top_iff_memℓp_weight
    (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) :
    circleDirichletEnergy (⇑f) < ⊤ ↔ Memℓp (fun k : ℤ ↦
      TauCeti.CircleSobolev.weight (1 / 2) k •
        AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k) 2 := by
  have hint := (Lp.memLp f).integrable one_le_two
  have hfC : MemLp (fun θ ↦ (f θ : ℂ)) 2 (haarAddCircle (T := 2 * Real.pi)) := (Lp.memLp f).ofReal
  have hl2 : Summable fun k : ℤ ↦ ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2 :=
    (AddCircle.hasSum_sq_fourierCoeff (hfC.toLp (fun θ ↦ (f θ : ℂ)))).summable.congr fun k ↦ by
      rw [AddCircle.fourierCoeff_congr_ae hfC.coeFn_toLp]
  have hw (k : ℤ) : (TauCeti.CircleSobolev.weight (1 / 2) k *
        ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖) ^ 2 =
      ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2 +
        |(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2 := by
    have hsq : TauCeti.CircleSobolev.weight (1 / 2) k ^ 2 = 1 + |(k : ℝ)| := by
      rw [sq, ← TauCeti.CircleSobolev.weight_add]; norm_num [TauCeti.CircleSobolev.weight_def]
    rw [mul_pow, hsq]; ring
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  simp_rw [hw]
  rw [show Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2 +
      |(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2) ↔
      Summable (fun k : ℤ ↦ |(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (f θ : ℂ)) k‖ ^ 2) from
      ⟨fun h ↦ (h.sub hl2).congr fun k ↦ by ring, fun h ↦ hl2.add h⟩,
    circleDirichletEnergy_eq_tsum_abs_fourierCoeff hint, lt_top_iff_ne_top]
  exact tsum_ofReal_ne_top_iff fun _ ↦ by positivity

/-- The real half-order Sobolev space `H^{1/2}(AddCircle (2 * Real.pi))` with finite energy. -/
@[ext] structure CircleHalfSobolev where
  /-- The underlying `L²` equivalence class on `AddCircle (2 * Real.pi)`. -/
  toLp : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))
  /-- Finiteness of the boundary Dirichlet energy. -/
  circleDirichletEnergy_lt_top : circleDirichletEnergy (⇑toLp) < ⊤

namespace CircleHalfSobolev

theorem toLp_injective : Function.Injective toLp := by rintro ⟨x, hx⟩ ⟨y, hy⟩ rfl; rfl

instance instZero : Zero CircleHalfSobolev where
  zero := ⟨0, by
    rw [circleDirichletEnergy_congr_ae
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := haarAddCircle (T := 2 * Real.pi))),
      circleDirichletEnergy_zero]
    exact ENNReal.zero_lt_top⟩

instance instAdd : Add CircleHalfSobolev where
  add u v := ⟨u.toLp + v.toLp, by
    rw [circleDirichletEnergy_congr_ae (Lp.coeFn_add u.toLp v.toLp),
      circleDirichletEnergy_lt_top_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((circleDirichletEnergy_lt_top_iff (⇑u.toLp)).mp u.circleDirichletEnergy_lt_top |>.add
        ((circleDirichletEnergy_lt_top_iff (⇑v.toLp)).mp
          v.circleDirichletEnergy_lt_top)).mul_left 2)
    rw [realCosCoeff_add ((Lp.memLp u.toLp).integrable one_le_two)
        ((Lp.memLp v.toLp).integrable one_le_two),
      realSinCoeff_add ((Lp.memLp u.toLp).integrable one_le_two)
        ((Lp.memLp v.toLp).integrable one_le_two)]
    nlinarith [sq_nonneg (realCosCoeff (⇑u.toLp) (n + 1) - realCosCoeff (⇑v.toLp) (n + 1)),
      sq_nonneg (realSinCoeff (⇑u.toLp) (n + 1) - realSinCoeff (⇑v.toLp) (n + 1)),
      show (0 : ℝ) ≤ n + 1 by positivity]⟩

instance instSMulReal : SMul ℝ CircleHalfSobolev where
  smul c u := ⟨c • u.toLp, by
    rw [circleDirichletEnergy_congr_ae (Lp.coeFn_smul c u.toLp)]
    change circleDirichletEnergy (c • ⇑u.toLp) < ⊤; rw [circleDirichletEnergy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.circleDirichletEnergy_lt_top⟩

instance instNeg : Neg CircleHalfSobolev where neg u := (-1 : ℝ) • u

instance instSub : Sub CircleHalfSobolev where sub u v := u + (-v)

instance instSMulNat : SMul ℕ CircleHalfSobolev where smul n u := (n : ℝ) • u

instance instSMulInt : SMul ℤ CircleHalfSobolev where smul k u := (k : ℝ) • u

instance instSMulRat : SMul ℚ CircleHalfSobolev where smul q u := (q : ℝ) • u

@[simp] theorem toLp_zero : (0 : CircleHalfSobolev).toLp = 0 := by rfl

@[simp] theorem toLp_add (u v : CircleHalfSobolev) : (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp] theorem toLp_smul (c : ℝ) (u : CircleHalfSobolev) : (c • u).toLp = c • u.toLp := by rfl

@[simp] theorem toLp_neg (u : CircleHalfSobolev) : (-u).toLp = -u.toLp := by
  change ((-1 : ℝ) • u.toLp) = -u.toLp; simp

@[simp] theorem toLp_sub (u v : CircleHalfSobolev) : (u - v).toLp = u.toLp - v.toLp := by
  change u.toLp + (-1 : ℝ) • v.toLp = u.toLp - v.toLp; simp [sub_eq_add_neg]

@[simp] theorem toLp_qsmul (q : ℚ) (u : CircleHalfSobolev) :
    (q • u).toLp = (q : ℝ) • u.toLp := by rfl

instance instAddCommGroup : AddCommGroup CircleHalfSobolev :=
  toLp_injective.addCommGroup toLp toLp_zero toLp_add toLp_neg toLp_sub
    (fun u n ↦ by change ((n : ℝ) • u).toLp = n • u.toLp; simp [Nat.cast_smul_eq_nsmul])
    (fun u k ↦ by change ((k : ℝ) • u).toLp = k • u.toLp; simp [Int.cast_smul_eq_zsmul])

/-- Underlying `AddMonoidHom` into `Lp ℝ 2 haarAddCircle`. -/
@[expose] def toLpAddHom : CircleHalfSobolev →+ Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi)) where
  toFun := toLp; map_zero' := toLp_zero; map_add' := toLp_add

instance instModuleReal : Module ℝ CircleHalfSobolev where
  smul := (· • ·)
  one_smul u := toLp_injective (by simp)
  mul_smul a b u := toLp_injective (by simp [mul_smul])
  smul_zero a := toLp_injective (by simp)
  smul_add a u v := toLp_injective (by simp [smul_add])
  add_smul a b u := toLp_injective (by simp [add_smul])
  zero_smul u := toLp_injective (by simp)

instance instModuleRat : Module ℚ CircleHalfSobolev where
  smul := (· • ·)
  one_smul u := toLp_injective (by simp)
  mul_smul a b u := toLp_injective (by simp [mul_smul])
  smul_zero a := toLp_injective (by simp)
  smul_add a u v := toLp_injective (by simp [smul_add])
  add_smul a b u := toLp_injective (by simp [add_smul])
  zero_smul u := toLp_injective (by simp)

instance instIsScalarTowerRatReal : IsScalarTower ℚ ℝ CircleHalfSobolev where
  smul_assoc q r u := by
    apply toLp_injective; simp only [toLp_smul, toLp_qsmul, Rat.smul_def, mul_smul]

/-- Weighted real Fourier sequence `(a₀/2, √(1/2) a₁, ..., √(1/2) b₁, ...)`. -/
def seqFun (u : CircleHalfSobolev) : ℤ → ℝ
  | 0 => realCosCoeff (⇑u.toLp) 0 / 2
  | Int.ofNat (n + 1) => Real.sqrt ((n + 1 : ℝ) / 2) * realCosCoeff (⇑u.toLp) (n + 1)
  | Int.negSucc n => Real.sqrt ((n + 1 : ℝ) / 2) * realSinCoeff (⇑u.toLp) (n + 1)

lemma memℓp_seqFun (u : CircleHalfSobolev) : Memℓp (seqFun u) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
  have hsum := (circleDirichletEnergy_lt_top_iff (⇑u.toLp)).mp u.circleDirichletEnergy_lt_top
  have hpos : Summable fun n : ℕ ↦ seqFun u (n + 1 : ℕ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hsum.mul_left (1 / 2))
    simp only [seqFun, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)]
    nlinarith [sq_nonneg (realSinCoeff (⇑u.toLp) (n + 1)), show (0 : ℝ) ≤ n + 1 by positivity]
  have hneg : Summable fun n : ℕ ↦ seqFun u (-(n + 1 : ℕ)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hsum.mul_left (1 / 2))
    change seqFun u (Int.negSucc n) ^ 2 ≤ _
    simp only [seqFun, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)]
    nlinarith [sq_nonneg (realCosCoeff (⇑u.toLp) (n + 1)), show (0 : ℝ) ≤ n + 1 by positivity]
  exact Summable.of_add_one_of_neg_add_one (by simpa using hpos) (by simpa using hneg)

/-- Linear map sending `u : CircleHalfSobolev` to its `ℓ²(ℤ, ℝ)` isometric sequence. -/
def toSeqLinear : CircleHalfSobolev →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 where
  toFun u := ⟨seqFun u, memℓp_seqFun u⟩
  map_add' u v := by
    ext k
    have hc m : realCosCoeff (⇑(u + v).toLp) m =
        realCosCoeff (⇑u.toLp) m + realCosCoeff (⇑v.toLp) m := by
      rw [toLp_add, realCosCoeff_congr_ae (Lp.coeFn_add u.toLp v.toLp)]
      exact realCosCoeff_add ((Lp.memLp u.toLp).integrable one_le_two)
        ((Lp.memLp v.toLp).integrable one_le_two) m
    have hs m : realSinCoeff (⇑(u + v).toLp) m =
        realSinCoeff (⇑u.toLp) m + realSinCoeff (⇑v.toLp) m := by
      rw [toLp_add, realSinCoeff_congr_ae (Lp.coeFn_add u.toLp v.toLp)]
      exact realSinCoeff_add ((Lp.memLp u.toLp).integrable one_le_two)
        ((Lp.memLp v.toLp).integrable one_le_two) m
    simp only [FunLike.coe_add, Pi.add_apply]
    change seqFun (u + v) k = seqFun u k + seqFun v k
    rcases k with (_ | n) | n <;> simp only [seqFun]
    · rw [hc 0]; ring
    · rw [hc (n + 1)]; ring
    · rw [hs (n + 1)]; ring
  map_smul' c u := by
    ext k
    have hc m : realCosCoeff (⇑(c • u).toLp) m = c * realCosCoeff (⇑u.toLp) m := by
      rw [toLp_smul, realCosCoeff_congr_ae (Lp.coeFn_smul c u.toLp)]
      exact realCosCoeff_smul c (⇑u.toLp) m
    have hs m : realSinCoeff (⇑(c • u).toLp) m = c * realSinCoeff (⇑u.toLp) m := by
      rw [toLp_smul, realSinCoeff_congr_ae (Lp.coeFn_smul c u.toLp)]
      exact realSinCoeff_smul c (⇑u.toLp) m
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change seqFun (c • u) k = c * seqFun u k
    rcases k with (_ | n) | n <;> simp only [seqFun]
    · rw [hc 0]; ring
    · rw [hc (n + 1)]; ring
    · rw [hs (n + 1)]; ring

theorem toSeqLinear_injective : Function.Injective toSeqLinear := by
  intro u v huv; apply toLp_injective; rw [← sub_eq_zero]; apply Lp.ext
  have hiu := (Lp.memLp (u - v).toLp).integrable one_le_two
  have hc : ∀ m : ℕ, realCosCoeff (⇑(u - v).toLp) m = 0 := fun m ↦ by
    rw [toLp_sub, realCosCoeff_congr_ae (Lp.coeFn_sub u.toLp v.toLp),
      realCosCoeff_sub ((Lp.memLp u.toLp).integrable one_le_two)
        ((Lp.memLp v.toLp).integrable one_le_two)]
    rcases m with _ | m
    · have h0 : seqFun u 0 = seqFun v 0 := congrArg (fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ x 0) huv
      dsimp [seqFun] at h0; linarith
    · have hp : seqFun u (Int.ofNat (m + 1)) = seqFun v (Int.ofNat (m + 1)) :=
        congrArg (fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ x (Int.ofNat (m + 1))) huv
      dsimp [seqFun] at hp
      have hm := mul_left_cancel₀ (by positivity : Real.sqrt ((m + 1 : ℝ) / 2) ≠ 0) hp; linarith
  have hs : ∀ m : ℕ, realSinCoeff (⇑(u - v).toLp) m = 0 := fun m ↦ by
    rcases m with _ | m
    · exact realSinCoeff_zero _
    · rw [toLp_sub, realSinCoeff_congr_ae (Lp.coeFn_sub u.toLp v.toLp),
        realSinCoeff_sub ((Lp.memLp u.toLp).integrable one_le_two)
          ((Lp.memLp v.toLp).integrable one_le_two)]
      have hn : seqFun u (Int.negSucc m) = seqFun v (Int.negSucc m) :=
        congrArg (fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ x (Int.negSucc m)) huv
      dsimp [seqFun] at hn
      have hm := mul_left_cancel₀ (by positivity : Real.sqrt ((m + 1 : ℝ) / 2) ≠ 0) hn; linarith
  filter_upwards [ae_eq_zero_of_forall_realFourierCoeff_eq_zero hiu hc hs,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := haarAddCircle (T := 2 * Real.pi))] with θ h1 h2
  simpa using h1.trans h2.symm

instance instNormedAddCommGroup : NormedAddCommGroup CircleHalfSobolev :=
  NormedAddCommGroup.induced _ _ toSeqLinear toSeqLinear_injective

instance instInnerProductSpace : InnerProductSpace ℝ CircleHalfSobolev where
  toNormedSpace := NormedSpace.induced ℝ _ _ toSeqLinear
  inner x y := ⟪toSeqLinear x, toSeqLinear y⟫_ℝ
  norm_sq_eq_re_inner x := by
    change ‖toSeqLinear x‖ ^ 2 = RCLike.re ⟪toSeqLinear x, toSeqLinear x⟫_ℝ
    exact norm_sq_eq_re_inner (toSeqLinear x)
  conj_inner_symm x y := inner_conj_symm (toSeqLinear x) (toSeqLinear y)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]

instance instContinuousConstSMulRat : ContinuousConstSMul ℚ CircleHalfSobolev where
  continuous_const_smul q := by
    have h : (fun u : CircleHalfSobolev ↦ q • u) = fun u ↦ (q : ℝ) • u := by
      funext u; apply toLp_injective; simp
    rw [h]; exact continuous_const_smul (q : ℝ)

/-- Complex Fourier coefficient sequence attached to an `ℓ²(ℤ, ℝ)` sequence. -/
def seqToComplexCoeff (y : ℤ → ℝ) : ℤ → ℂ
  | 0 => (y 0 : ℂ)
  | Int.ofNat (n + 1) =>
      ((Real.sqrt (2 / (n + 1 : ℝ)) * y (n + 1 : ℤ) / 2 : ℝ) : ℂ) -
      ((Real.sqrt (2 / (n + 1 : ℝ)) * y (-((n + 1 : ℤ))) / 2 : ℝ) : ℂ) * Complex.I
  | Int.negSucc n =>
      ((Real.sqrt (2 / (n + 1 : ℝ)) * y (n + 1 : ℤ) / 2 : ℝ) : ℂ) +
      ((Real.sqrt (2 / (n + 1 : ℝ)) * y (-((n + 1 : ℤ))) / 2 : ℝ) : ℂ) * Complex.I

private lemma seqToComplexCoeff_neg (y : ℤ → ℝ) (k : ℤ) :
    seqToComplexCoeff y (-k) = star (seqToComplexCoeff y k) := by
  rcases k with (_ | n) | n
  · simp [seqToComplexCoeff]
  · change seqToComplexCoeff y (Int.negSucc n) = star (seqToComplexCoeff y (Int.ofNat (n + 1)))
    simp [seqToComplexCoeff, Complex.conj_ofReal]
  · change seqToComplexCoeff y (Int.ofNat (n + 1)) = star (seqToComplexCoeff y (Int.negSucc n))
    simp [seqToComplexCoeff, Complex.conj_ofReal]; ring

private lemma norm_sq_seqToComplexCoeff_succ (n : ℕ) (a b : ℝ) :
    ‖((Real.sqrt (2 / (n + 1 : ℝ)) * a / 2 : ℝ) : ℂ) -
        ((Real.sqrt (2 / (n + 1 : ℝ)) * b / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ a ^ 2 + b ^ 2 ∧
    ‖((Real.sqrt (2 / (n + 1 : ℝ)) * a / 2 : ℝ) : ℂ) +
        ((Real.sqrt (2 / (n + 1 : ℝ)) * b / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤
      a ^ 2 + b ^ 2 := by
  have hle : (1 : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
  have hbound : (Real.sqrt (2 / (n + 1 : ℝ)) * a / 2) ^ 2 +
      (Real.sqrt (2 / (n + 1 : ℝ)) * b / 2) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc (2 / (n + 1 : ℝ) * a ^ 2) / 2 ^ 2 + (2 / (n + 1 : ℝ) * b ^ 2) / 2 ^ 2
        = (1 / (2 * (n + 1 : ℝ))) * (a ^ 2 + b ^ 2) := by field_simp
      _ ≤ 1 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = _ := one_mul _
  exact ⟨by rw [Complex.sq_norm, Complex.normSq_apply]; simpa [sq] using hbound,
    by rw [Complex.sq_norm, Complex.normSq_apply]; simpa [sq] using hbound⟩

lemma memℓp_seqToComplexCoeff (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (seqToComplexCoeff y) 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hy : Summable fun k : ℤ ↦ (y k) ^ 2 := by
    have h := (memℓp_gen_iff (by norm_num)).mp (lp.memℓp y)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using h
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (hy.add ((Equiv.neg ℤ).summable_iff.mpr hy))
  rcases k with (_ | n) | n
  · simp [seqToComplexCoeff, sq_nonneg]
  · exact (norm_sq_seqToComplexCoeff_succ n (y (n + 1 : ℤ)) (y (-((n + 1 : ℤ))))).1
  · change ‖seqToComplexCoeff y (Int.negSucc n)‖ ^ 2 ≤
      y (Int.negSucc n) ^ 2 + y (-(Int.negSucc n)) ^ 2
    have h1 : y (Int.negSucc n) ^ 2 + y (-(Int.negSucc n)) ^ 2 =
        y (n + 1 : ℤ) ^ 2 + y (-((n + 1 : ℤ))) ^ 2 := by simp [Int.negSucc_eq, add_comm]
    rw [h1]; exact (norm_sq_seqToComplexCoeff_succ n (y (n + 1 : ℤ)) (y (-((n + 1 : ℤ))))).2

private lemma fourierCoeff_ofReal_re_compLpL (fC : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)))
    (hconj : ∀ k : ℤ, AddCircle.fourierCoeff (⇑fC) (-k) = star (AddCircle.fourierCoeff (⇑fC) k))
    (k : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦
        ((Complex.reCLM.compLpL 2 (haarAddCircle (T := 2 * Real.pi)) fC) θ : ℂ)) k =
      AddCircle.fourierCoeff (⇑fC) k := by
  have hae : (fun θ ↦
      ((Complex.reCLM.compLpL 2 (haarAddCircle (T := 2 * Real.pi)) fC) θ : ℂ)) =ᵐ[haarAddCircle]
      fun θ ↦ (fC θ + star (fC θ)) / 2 := by
    filter_upwards [Complex.reCLM.coeFn_compLpL fC] with θ hθ; rw [hθ]; simp [Complex.add_conj]
  have h1 : Integrable (⇑fC) haarAddCircle := (Lp.memLp fC).integrable one_le_two
  have h2 : Integrable (fun θ ↦ star (fC θ)) haarAddCircle :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1
  have hstar :
      AddCircle.fourierCoeff (fun θ ↦ star (fC θ)) k =
        star (AddCircle.fourierCoeff (⇑fC) (-k)) := by
    simp only [AddCircle.fourierCoeff, neg_neg, RCLike.star_def, ← integral_conj]
    congr 1 with θ; simp
  rw [AddCircle.fourierCoeff_congr_ae hae, show (fun θ ↦ (fC θ + star (fC θ)) / 2) =
      ((2 : ℂ)⁻¹ • (⇑fC + fun θ ↦ star (fC θ))) from
      funext fun θ ↦ by simp [div_eq_mul_inv, mul_comm],
    AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_add h1 h2, Pi.add_apply, hstar,
    hconj k, star_star, smul_eq_mul]
  ring

/-- Synthesize the underlying `L²` function from an `ℓ²(ℤ, ℝ)` sequence. -/
def ofSeqLp (y : lp (fun _ : ℤ ↦ ℝ) 2) : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi)) :=
  Complex.reCLM.compLpL 2 (haarAddCircle (T := 2 * Real.pi))
    ((AddCircle.fourierBasis (T := 2 * Real.pi)).repr.symm
      ⟨seqToComplexCoeff y, memℓp_seqToComplexCoeff y⟩)

private lemma realCoeff_ofSeqLp (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    realCosCoeff (⇑(ofSeqLp y)) 0 = 2 * y 0 ∧
    (∀ n : ℕ, realCosCoeff (⇑(ofSeqLp y)) (n + 1) =
        Real.sqrt (2 / (n + 1 : ℝ)) * y (n + 1 : ℤ) ∧
      realSinCoeff (⇑(ofSeqLp y)) (n + 1) =
        Real.sqrt (2 / (n + 1 : ℝ)) * y (-((n + 1 : ℤ)))) := by
  set fC : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) :=
    (AddCircle.fourierBasis (T := 2 * Real.pi)).repr.symm
      ⟨seqToComplexCoeff y, memℓp_seqToComplexCoeff y⟩
  have hfC (k : ℤ) : AddCircle.fourierCoeff (⇑fC) k = seqToComplexCoeff y k := by
    rw [← AddCircle.fourierBasis_repr]
    simp [fC]
  have hf (m : ℤ) : AddCircle.fourierCoeff (fun θ ↦ (ofSeqLp y θ : ℂ)) m = seqToComplexCoeff y m :=
    (fourierCoeff_ofReal_re_compLpL fC
      (fun k ↦ by rw [hfC (-k), hfC k, seqToComplexCoeff_neg]) m).trans (hfC m)
  have hint := (Lp.memLp (ofSeqLp y)).integrable one_le_two
  refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
  · have hre := re_fourierCoeff_ofReal hint 0
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, hf 0] at hre
    simp only [seqToComplexCoeff, Complex.ofReal_re] at hre; linarith
  · have hre := re_fourierCoeff_ofReal hint (n + 1)
    rw [show ((n + 1 : ℕ) : ℤ) = Int.ofNat (n + 1) from rfl, hf (Int.ofNat (n + 1))] at hre
    simp only [seqToComplexCoeff, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at hre
    linarith
  · have him := im_fourierCoeff_ofReal hint (n + 1)
    rw [show ((n + 1 : ℕ) : ℤ) = Int.ofNat (n + 1) from rfl, hf (Int.ofNat (n + 1))] at him
    simp only [seqToComplexCoeff, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at him
    linarith

/-- Synthesis inverse `lp (fun _ : ℤ ↦ ℝ) 2 → CircleHalfSobolev`. -/
def ofSeq (y : lp (fun _ : ℤ ↦ ℝ) 2) : CircleHalfSobolev :=
  ⟨ofSeqLp y, by
    rw [circleDirichletEnergy_lt_top_iff]
    have hy : Summable fun k : ℤ ↦ (y k) ^ 2 := by
      have h := (memℓp_gen_iff (by norm_num)).mp (lp.memℓp y)
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] using h
    refine (((hy.comp_injective (show Function.Injective (fun n : ℕ ↦ (n + 1 : ℤ)) from
        fun a b h ↦ Int.ofNat.inj (by simpa using add_right_cancel h))).add
      (hy.comp_injective (show Function.Injective (fun n : ℕ ↦ -((n + 1 : ℤ))) from
        fun a b h ↦ Int.ofNat.inj (by simpa using add_right_cancel (neg_inj.mp h))))).mul_left
      2).congr fun n ↦ ?_
    obtain ⟨_, hcs⟩ := realCoeff_ofSeqLp y
    dsimp only [Function.comp_def]
    rw [(hcs n).1, (hcs n).2, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp⟩

@[simp] theorem toLp_ofSeq (y : lp (fun _ : ℤ ↦ ℝ) 2) : (ofSeq y).toLp = ofSeqLp y := by rfl

@[simp] theorem toSeqLinear_ofSeq (y : lp (fun _ : ℤ ↦ ℝ) 2) : toSeqLinear (ofSeq y) = y := by
  obtain ⟨hc0, hcs⟩ := realCoeff_ofSeqLp y
  ext k; change seqFun (ofSeq y) k = y k
  rcases k with (_ | n) | n
  · simp [seqFun, hc0]
  · simp only [seqFun, toLp_ofSeq, (hcs n).1, ← mul_assoc,
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)]
    rw [show ((n + 1 : ℝ) / 2) * (2 / (n + 1 : ℝ)) = 1 by field_simp, Real.sqrt_one, one_mul]; rfl
  · simp only [seqFun, toLp_ofSeq, (hcs n).2, ← mul_assoc,
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)]
    rw [show ((n + 1 : ℝ) / 2) * (2 / (n + 1 : ℝ)) = 1 by field_simp, Real.sqrt_one, one_mul]; rfl

/-- Isometric linear isomorphism `CircleHalfSobolev ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2`. -/
@[expose] def circleHalfSobolevEquivLp : CircleHalfSobolev ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  { toSeqLinear with
    invFun := ofSeq
    left_inv := fun u ↦ toSeqLinear_injective (toSeqLinear_ofSeq (toSeqLinear u))
    right_inv := toSeqLinear_ofSeq, norm_map' := fun _ ↦ rfl }

instance instCompleteSpace : CompleteSpace CircleHalfSobolev :=
  circleHalfSobolevEquivLp.toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem norm_sq_eq (u : CircleHalfSobolev) :
    ‖u‖ ^ 2 = realCosCoeff (⇑u.toLp) 0 ^ 2 / 4 + (circleDirichletEnergy (⇑u.toLp)).toReal := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toSeqLinear u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  change HasSum (fun k : ℤ ↦ seqFun u k ^ 2) (‖u‖ ^ 2) at h
  have hsplit : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + 1 : ℝ) *
      (realCosCoeff (⇑u.toLp) (n + 1) ^ 2 + realSinCoeff (⇑u.toLp) (n + 1) ^ 2)))
      (‖u‖ ^ 2 - seqFun u 0 ^ 2) := (hasSum_int_split h).congr_fun fun n ↦ by
    have h1 : ((n : ℤ) + 1) = Int.ofNat (n + 1) := by simp [Int.ofNat_eq_natCast]
    have h2 : -((n : ℤ) + 1) = Int.negSucc n := (Int.negSucc_eq n).symm
    rw [h2, h1]; simp only [seqFun, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)]; ring
  rw [show seqFun u 0 ^ 2 = realCosCoeff (⇑u.toLp) 0 ^ 2 / 4 from by simp [seqFun]; ring] at hsplit
  have hts := hsplit.tsum_eq; rw [tsum_mul_left] at hts
  rw [toReal_circleDirichletEnergy u.circleDirichletEnergy_lt_top]; linarith

theorem hasSum_inner (u v : CircleHalfSobolev) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + 1 : ℝ) *
        (realCosCoeff (⇑u.toLp) (n + 1) * realCosCoeff (⇑v.toLp) (n + 1) +
          realSinCoeff (⇑u.toLp) (n + 1) * realSinCoeff (⇑v.toLp) (n + 1))))
      (⟪u, v⟫_ℝ - realCosCoeff (⇑u.toLp) 0 * realCosCoeff (⇑v.toLp) 0 / 4) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (toSeqLinear u) (toSeqLinear v)
  change HasSum (fun k : ℤ ↦ seqFun v k * seqFun u k) ⟪u, v⟫_ℝ at h
  have hsplit : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + 1 : ℝ) *
      (realCosCoeff (⇑u.toLp) (n + 1) * realCosCoeff (⇑v.toLp) (n + 1) +
        realSinCoeff (⇑u.toLp) (n + 1) * realSinCoeff (⇑v.toLp) (n + 1))))
      (⟪u, v⟫_ℝ - seqFun v 0 * seqFun u 0) := (hasSum_int_split h).congr_fun fun n ↦ by
    have h1 : ((n : ℤ) + 1) = Int.ofNat (n + 1) := by simp [Int.ofNat_eq_natCast]
    have h2 : -((n : ℤ) + 1) = Int.negSucc n := (Int.negSucc_eq n).symm
    rw [h2, h1]; simp only [seqFun]; ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
  rwa [show seqFun v 0 * seqFun u 0 =
    realCosCoeff (⇑u.toLp) 0 * realCosCoeff (⇑v.toLp) 0 / 4 from by simp [seqFun]; ring] at hsplit

theorem inner_eq_tsum (u v : CircleHalfSobolev) :
    ⟪u, v⟫_ℝ = realCosCoeff (⇑u.toLp) 0 * realCosCoeff (⇑v.toLp) 0 / 4 +
      (1 / 2 : ℝ) * ∑' n : ℕ, (n + 1 : ℝ) *
        (realCosCoeff (⇑u.toLp) (n + 1) * realCosCoeff (⇑v.toLp) (n + 1) +
          realSinCoeff (⇑u.toLp) (n + 1) * realSinCoeff (⇑v.toLp) (n + 1)) := by
  have h := (hasSum_inner u v).tsum_eq; rw [tsum_mul_left] at h; linarith

theorem inner_eq_zero_of_disjoint_freq {u v : CircleHalfSobolev}
    (h0 : realCosCoeff (⇑u.toLp) 0 = 0 ∨ realCosCoeff (⇑v.toLp) 0 = 0)
    (hdisj : ∀ n : ℕ, (realCosCoeff (⇑u.toLp) (n + 1) = 0 ∧ realSinCoeff (⇑u.toLp) (n + 1) = 0) ∨
      (realCosCoeff (⇑v.toLp) (n + 1) = 0 ∧ realSinCoeff (⇑v.toLp) (n + 1) = 0)) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [inner_eq_tsum]
  have h0' : realCosCoeff (⇑u.toLp) 0 * realCosCoeff (⇑v.toLp) 0 / 4 = 0 := by
    rcases h0 with h | h <;> simp [h]
  have hzero : (fun n : ℕ ↦ (n + 1 : ℝ) *
      (realCosCoeff (⇑u.toLp) (n + 1) * realCosCoeff (⇑v.toLp) (n + 1) +
        realSinCoeff (⇑u.toLp) (n + 1) * realSinCoeff (⇑v.toLp) (n + 1))) = 0 :=
    funext fun n ↦ by rcases hdisj n with ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> simp [hc, hs]
  rw [h0', hzero, show (0 : ℕ → ℝ) = fun _ ↦ 0 from rfl, tsum_zero]; simp

theorem norm_toLp_le (u : CircleHalfSobolev) : ‖u.toLp‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def,
    show (∫ θ, ⟪u.toLp θ, u.toLp θ⟫_ℝ ∂haarAddCircle) = ∫ θ, u.toLp θ ^ 2 ∂haarAddCircle from
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq]),
    integral_sq_eq_realCosCoeff_zero_add_tsum (Lp.memLp u.toLp), norm_sq_eq u,
    toReal_circleDirichletEnergy u.circleDirichletEnergy_lt_top]
  have hle : ∑' n : ℕ, (realCosCoeff (⇑u.toLp) (n + 1) ^ 2 + realSinCoeff (⇑u.toLp) (n + 1) ^ 2) ≤
      ∑' n : ℕ, (n + 1 : ℝ) *
        (realCosCoeff (⇑u.toLp) (n + 1) ^ 2 + realSinCoeff (⇑u.toLp) (n + 1) ^ 2) :=
    (summable_realFourierCoeff_sq (Lp.memLp u.toLp)).tsum_le_tsum (fun n ↦ by
      have hn : (1 : ℝ) ≤ n + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
      nlinarith [sq_nonneg (realCosCoeff (⇑u.toLp) (n + 1)),
        sq_nonneg (realSinCoeff (⇑u.toLp) (n + 1))])
      ((circleDirichletEnergy_lt_top_iff (⇑u.toLp)).mp u.circleDirichletEnergy_lt_top)
  linarith

/-- Continuous embedding `CircleHalfSobolev →L[ℝ] Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))`. -/
def toLpCLM : CircleHalfSobolev →L[ℝ] Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi)) :=
  LinearMap.mkContinuous { toFun := toLp, map_add' := toLp_add, map_smul' := toLp_smul } 1
    fun u ↦ by simpa using norm_toLp_le u

@[simp] theorem toLpCLM_apply (u : CircleHalfSobolev) : toLpCLM u = u.toLp := by rfl

/-- Complex Sobolev embedding `CircleHalfSobolev →ₗ[ℝ] TauCeti.CircleSobolev (1 / 2) ℂ`. -/
def toCircleSobolev : CircleHalfSobolev →ₗ[ℝ] TauCeti.CircleSobolev (1 / 2) ℂ where
  toFun u := ⟨fun k ↦ AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k,
    (circleDirichletEnergy_lt_top_iff_memℓp_weight u.toLp).mp u.circleDirichletEnergy_lt_top⟩
  map_add' u v := by
    ext k; dsimp only
    have hae : (fun θ ↦ ((u + v).toLp θ : ℂ)) =ᵐ[haarAddCircle]
        (fun θ ↦ (u.toLp θ : ℂ)) + (fun θ ↦ (v.toLp θ : ℂ)) := by
      simp only [toLp_add]; filter_upwards [Lp.coeFn_add u.toLp v.toLp] with θ hθ
      rw [hθ, Pi.add_apply, Pi.add_apply, Complex.ofReal_add]
    rw [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, AddCircle.fourierCoeff_congr_ae hae]
    exact congrFun
      (AddCircle.fourierCoeff_add (f := fun θ ↦ (u.toLp θ : ℂ)) (g := fun θ ↦ (v.toLp θ : ℂ))
        ((Lp.memLp u.toLp).integrable one_le_two).ofReal
        ((Lp.memLp v.toLp).integrable one_le_two).ofReal) k
  map_smul' c u := by
    ext k; dsimp only
    have hae : (fun θ ↦ ((c • u).toLp θ : ℂ)) =ᵐ[haarAddCircle]
        (c : ℂ) • (fun θ ↦ (u.toLp θ : ℂ)) := by
      simp only [toLp_smul]; filter_upwards [Lp.coeFn_smul c u.toLp] with θ hθ
      rw [hθ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    rw [RingHom.id_apply, TauCeti.CircleSobolev.coeff_real_smul, Pi.smul_apply,
      AddCircle.fourierCoeff_congr_ae hae, AddCircle.fourierCoeff_const_smul]
    simp [Complex.real_smul]

theorem norm_sq_toCircleSobolev (u : CircleHalfSobolev) :
    ‖toCircleSobolev u‖ ^ 2 = ‖u.toLp‖ ^ 2 + (circleDirichletEnergy (⇑u.toLp)).toReal := by
  have hτ := TauCeti.CircleSobolev.hasSum_norm_sq (toCircleSobolev u)
  have hw (k : ℤ) : TauCeti.CircleSobolev.weight (2 * (1 / 2 : ℝ)) k = 1 + |(k : ℝ)| := by
    norm_num [TauCeti.CircleSobolev.weight_def]
  have hcoeff (k : ℤ) :
      (toCircleSobolev u).coeff k = AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k := rfl
  simp_rw [hw, add_mul, one_mul, hcoeff] at hτ
  have hfC : MemLp (fun θ ↦ (u.toLp θ : ℂ)) 2 (haarAddCircle (T := 2 * Real.pi)) :=
    (Lp.memLp u.toLp).ofReal
  have hl2 : HasSum (fun k : ℤ ↦ ‖AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k‖ ^ 2)
      (‖u.toLp‖ ^ 2) := by
    convert AddCircle.hasSum_sq_fourierCoeff (hfC.toLp (fun θ ↦ (u.toLp θ : ℂ))) using 1
    · ext k
      exact congrArg (‖·‖ ^ 2) (congrFun (AddCircle.fourierCoeff_congr_ae hfC.coeFn_toLp.symm) k)
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hfC.coeFn_toLp.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp [sq])
  have hdir_sum : Summable fun k : ℤ ↦
      |(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k‖ ^ 2 :=
    (hτ.sub hl2).summable.congr fun k ↦ by ring
  have hdir : (circleDirichletEnergy (⇑u.toLp)).toReal =
      ∑' k : ℤ, |(k : ℝ)| * ‖AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k‖ ^ 2 := by
    rw [circleDirichletEnergy_eq_tsum_abs_fourierCoeff ((Lp.memLp u.toLp).integrable one_le_two),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hdir_sum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  rw [← hτ.tsum_eq, hl2.summable.tsum_add hdir_sum, hl2.tsum_eq, hdir]

theorem norm_le_norm_toCircleSobolev (u : CircleHalfSobolev) : ‖u‖ ≤ ‖toCircleSobolev u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toCircleSobolev, norm_sq_eq]
  have h0 : realCosCoeff (⇑u.toLp) 0 ^ 2 / 4 ≤ ‖u.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      show (∫ θ, ⟪u.toLp θ, u.toLp θ⟫_ℝ ∂haarAddCircle) = ∫ θ, u.toLp θ ^ 2 ∂haarAddCircle from
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq]),
      integral_sq_eq_realCosCoeff_zero_add_tsum (Lp.memLp u.toLp)]
    have hts : 0 ≤ (1 / 2 : ℝ) * ∑' n : ℕ,
        (realCosCoeff (⇑u.toLp) (n + 1) ^ 2 + realSinCoeff (⇑u.toLp) (n + 1) ^ 2) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  linarith

theorem norm_toCircleSobolev_le (u : CircleHalfSobolev) :
    ‖toCircleSobolev u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    norm_sq_toCircleSobolev]
  have h1 : ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_toLp_le u)
  have h2 : (circleDirichletEnergy (⇑u.toLp)).toReal ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg (realCosCoeff (⇑u.toLp) 0)]
  linarith

/-- Continuous embedding `CircleHalfSobolev →L[ℝ] TauCeti.CircleSobolev (1 / 2) ℂ`. -/
def toCircleSobolevCLM : CircleHalfSobolev →L[ℝ] TauCeti.CircleSobolev (1 / 2) ℂ :=
  toCircleSobolev.mkContinuous (Real.sqrt 2) norm_toCircleSobolev_le

@[simp, grind =] theorem toCircleSobolev_apply (u : CircleHalfSobolev) (k : ℤ) :
    (toCircleSobolev u).coeff k = AddCircle.fourierCoeff (fun θ ↦ (u.toLp θ : ℂ)) k := by rfl

@[simp] theorem toCircleSobolevCLM_apply (u : CircleHalfSobolev) :
    toCircleSobolevCLM u = toCircleSobolev u := by rfl

theorem toCircleSobolev_injective : Function.Injective toCircleSobolev :=
  fun _ _ h ↦ norm_sub_eq_zero_iff.mp <| le_antisymm
    ((norm_le_norm_toCircleSobolev _).trans (by simp [map_sub, h])) (norm_nonneg _)

/-- The `n`-th real cosine mode `cos (n θ)` lifted into `CircleHalfSobolev`. -/
def cosMode (n : ℕ) : CircleHalfSobolev :=
  let g : C(AddCircle (2 * Real.pi), ℝ) := ⟨realCosMode n, continuous_realCosMode n⟩
  ⟨ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g, by
    have hae : ⇑(ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g)
        =ᵐ[haarAddCircle] realCosMode n :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ) g
    rw [circleDirichletEnergy_congr_ae hae, circleDirichletEnergy_realCosMode]
    split_ifs <;> simp [ENNReal.ofReal_lt_top]⟩

/-- The `n`-th real sine mode `sin (n θ)` lifted into `CircleHalfSobolev`. -/
def sinMode (n : ℕ) : CircleHalfSobolev :=
  let g : C(AddCircle (2 * Real.pi), ℝ) := ⟨realSinMode n, continuous_realSinMode n⟩
  ⟨ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g, by
    have hae : ⇑(ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g)
        =ᵐ[haarAddCircle] realSinMode n :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ) g
    rw [circleDirichletEnergy_congr_ae hae, circleDirichletEnergy_realSinMode]
    split_ifs <;> simp [ENNReal.ofReal_lt_top]⟩

/-- Underlying `L²` function of `cosMode n`. -/
@[simp] theorem toLp_cosMode (n : ℕ) :
    (cosMode n).toLp = ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
      ⟨realCosMode n, continuous_realCosMode n⟩ := by rfl

/-- Underlying `L²` function of `sinMode n`. -/
@[simp] theorem toLp_sinMode (n : ℕ) :
    (sinMode n).toLp = ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
      ⟨realSinMode n, continuous_realSinMode n⟩ := by rfl

/-- The zero-th sine mode vanishes in `CircleHalfSobolev`. -/
@[simp] theorem sinMode_zero : sinMode 0 = 0 := by
  apply toLp_injective; apply Lp.ext
  have h1 : ⇑(sinMode 0).toLp =ᵐ[haarAddCircle] realSinMode 0 :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ)
      ⟨realSinMode 0, continuous_realSinMode 0⟩
  have h2 : ⇑(0 : CircleHalfSobolev).toLp =ᵐ[haarAddCircle] 0 :=
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := haarAddCircle (T := 2 * Real.pi))
  filter_upwards [h1, h2] with θ hθ1 hθ2; rw [hθ1, hθ2]; simp

theorem norm_cosMode_zero : ‖cosMode 0‖ = 1 := by
  have hae : ⇑(cosMode 0).toLp =ᵐ[haarAddCircle] realCosMode 0 :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ)
      ⟨realCosMode 0, continuous_realCosMode 0⟩
  have h := norm_sq_eq (cosMode 0)
  rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae, realCosCoeff_realCosMode,
    circleDirichletEnergy_realCosMode] at h
  simp only [↓reduceIte, ENNReal.toReal_zero, add_zero] at h; nlinarith [norm_nonneg (cosMode 0)]

theorem norm_cosMode_succ (n : ℕ) : ‖cosMode (n + 1)‖ = Real.sqrt ((n + 1 : ℝ) / 2) := by
  have hae : ⇑(cosMode (n + 1)).toLp =ᵐ[haarAddCircle] realCosMode (n + 1) :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ)
      ⟨realCosMode (n + 1), continuous_realCosMode (n + 1)⟩
  have h := norm_sq_eq (cosMode (n + 1))
  rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae, realCosCoeff_realCosMode,
    circleDirichletEnergy_realCosMode] at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_pow two_ne_zero,
    zero_div, zero_add] at h
  push_cast at h
  rw [ENNReal.toReal_ofReal (by positivity)] at h; rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norm_sinMode_succ (n : ℕ) : ‖sinMode (n + 1)‖ = Real.sqrt ((n + 1 : ℝ) / 2) := by
  have hae : ⇑(sinMode (n + 1)).toLp =ᵐ[haarAddCircle] realSinMode (n + 1) :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ)
      ⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩
  have h := norm_sq_eq (sinMode (n + 1))
  rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae, realCosCoeff_realSinMode,
    circleDirichletEnergy_realSinMode] at h
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_pow two_ne_zero,
    zero_div, zero_add] at h
  push_cast at h
  rw [ENNReal.toReal_ofReal (by positivity)] at h; rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The `N`-th Fourier partial sum in `CircleHalfSobolev`. -/
def partialSum (u : CircleHalfSobolev) (N : ℕ) : CircleHalfSobolev :=
  let g : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨realFourierPartialSum (⇑u.toLp) N, continuous_realFourierPartialSum (⇑u.toLp) N⟩
  ⟨ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g, by
    have hae : ⇑(ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g)
        =ᵐ[haarAddCircle] realFourierPartialSum (⇑u.toLp) N :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℝ) g
    rw [circleDirichletEnergy_congr_ae hae, circleDirichletEnergy_realFourierPartialSum]
    exact ENNReal.ofReal_lt_top⟩

theorem partialSum_eq_sum (u : CircleHalfSobolev) (N : ℕ) :
    partialSum u N = (realCosCoeff (⇑u.toLp) 0 / 2) • cosMode 0 +
      ∑ n ∈ Finset.range N, (realCosCoeff (⇑u.toLp) (n + 1) • cosMode (n + 1) +
        realSinCoeff (⇑u.toLp) (n + 1) • sinMode (n + 1)) := by
  apply toLp_injective
  let T := ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
  change (partialSum u N).toLp = toLpAddHom ((realCosCoeff (⇑u.toLp) 0 / 2) • cosMode 0 +
    ∑ n ∈ Finset.range N, (realCosCoeff (⇑u.toLp) (n + 1) • cosMode (n + 1) +
      realSinCoeff (⇑u.toLp) (n + 1) • sinMode (n + 1)))
  rw [map_add, map_sum, Finset.sum_congr rfl fun n _ ↦ map_add toLpAddHom _ _]
  simp_rw [show ∀ x, toLpAddHom x = x.toLp from fun _ ↦ rfl, toLp_smul, partialSum, cosMode,
    sinMode]
  rw [show (realCosCoeff (⇑u.toLp) 0 / 2) • T ⟨realCosMode 0, continuous_realCosMode 0⟩ +
      ∑ n ∈ Finset.range N, (realCosCoeff (⇑u.toLp) (n + 1) •
          T ⟨realCosMode (n + 1), continuous_realCosMode (n + 1)⟩ +
        realSinCoeff (⇑u.toLp) (n + 1) •
          T ⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩) =
      T ((realCosCoeff (⇑u.toLp) 0 / 2) • ⟨realCosMode 0, continuous_realCosMode 0⟩ +
        ∑ n ∈ Finset.range N, (realCosCoeff (⇑u.toLp) (n + 1) •
            ⟨realCosMode (n + 1), continuous_realCosMode (n + 1)⟩ +
          realSinCoeff (⇑u.toLp) (n + 1) •
            ⟨realSinMode (n + 1), continuous_realSinMode (n + 1)⟩)) from by
      simp [map_add, map_smul, map_sum]]
  exact congrArg T (by ext θ; simp [realFourierPartialSum_apply])

theorem norm_sub_partialSum_sq (u : CircleHalfSobolev) (N : ℕ) :
    ‖u - partialSum u N‖ ^ 2 = (1 / 2 : ℝ) * ∑' k : ℕ, (k + N + 1 : ℝ) *
      (realCosCoeff (⇑u.toLp) (k + N + 1) ^ 2 + realSinCoeff (⇑u.toLp) (k + N + 1) ^ 2) := by
  have hintu := (Lp.memLp u.toLp).integrable one_le_two
  have hae : ⇑(u - partialSum u N).toLp =ᵐ[haarAddCircle]
      fun θ ↦ u.toLp θ - realFourierPartialSum (⇑u.toLp) N θ := by
    filter_upwards [Lp.coeFn_sub u.toLp (partialSum u N).toLp, ContinuousMap.coeFn_toLp
      (E := ℝ) (p := 2) (𝕜 := ℝ) (haarAddCircle (T := 2 * Real.pi))
        ⟨realFourierPartialSum (⇑u.toLp) N, continuous_realFourierPartialSum (⇑u.toLp) N⟩]
      with θ h1 h2
    rw [toLp_sub, h1, Pi.sub_apply]
    exact congrArg (u.toLp θ - ·) (by simpa [partialSum] using h2)
  have hc m := (realCosCoeff_congr_ae hae m).trans (realCoeff_sub_realFourierPartialSum hintu N m).1
  have hs m := (realSinCoeff_congr_ae hae m).trans (realCoeff_sub_realFourierPartialSum hintu N m).2
  rw [norm_sq_eq, toReal_circleDirichletEnergy (u - partialSum u N).circleDirichletEnergy_lt_top,
    hc 0]
  simp only [Nat.not_lt_zero, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, zero_add]
  congr 1
  calc ∑' n : ℕ, (n + 1 : ℝ) * (realCosCoeff (⇑(u - partialSum u N).toLp) (n + 1) ^ 2 +
        realSinCoeff (⇑(u - partialSum u N).toLp) (n + 1) ^ 2)
      = ∑' n : ℕ, if N ≤ n then (n + 1 : ℝ) *
          (realCosCoeff (⇑u.toLp) (n + 1) ^ 2 + realSinCoeff (⇑u.toLp) (n + 1) ^ 2) else 0 :=
        tsum_congr fun n ↦ by rw [hc (n + 1), hs (n + 1)]; by_cases hn : N ≤ n <;> simp [hn]
    _ = ∑' k : ℕ, (k + N + 1 : ℝ) *
          (realCosCoeff (⇑u.toLp) (k + N + 1) ^ 2 + realSinCoeff (⇑u.toLp) (k + N + 1) ^ 2) := by
        rw [tsum_ite_le_eq_tsum_nat_add (fun _ ↦ by positivity)
          ((circleDirichletEnergy_lt_top_iff (⇑u.toLp)).mp u.circleDirichletEnergy_lt_top) N]
        exact tsum_congr fun k ↦ by push_cast; ring

theorem tendsto_partialSum (u : CircleHalfSobolev) :
    Filter.Tendsto (partialSum u) Filter.atTop (nhds u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum := (circleDirichletEnergy_lt_top_iff (⇑u.toLp)).mp u.circleDirichletEnergy_lt_top
  have hsub := ((tendsto_tsum_nat_add_zero hsum).const_mul (1 / 2 : ℝ))
  rw [mul_zero] at hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (partialSum u N - u)), norm_sub_rev, norm_sub_partialSum_sq]
  congr 3; ext k; push_cast; rfl

/-- Generating set `{cosMode 0} ∪ {cosMode (n + 1), sinMode (n + 1)}` in `CircleHalfSobolev`. -/
def trigModeSet : Set CircleHalfSobolev :=
  insert (cosMode 0)
    (Set.range (fun n : ℕ ↦ cosMode (n + 1)) ∪ Set.range (fun n : ℕ ↦ sinMode (n + 1)))

/-- Membership characterization for `CircleHalfSobolev.trigModeSet`. -/
theorem mem_trigModeSet_iff (u : CircleHalfSobolev) :
    u ∈ trigModeSet ↔
      u = cosMode 0 ∨ (∃ n : ℕ, u = cosMode (n + 1)) ∨ (∃ n : ℕ, u = sinMode (n + 1)) := by
  simp only [trigModeSet, Set.mem_insert_iff, Set.mem_union, Set.mem_range, @eq_comm _ _ u]

theorem span_real_trigModeSet_closure_eq_top :
    (Submodule.span ℝ trigModeSet).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, Metric.dense_iff]
  intro u ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_partialSum u) ε hε
  refine ⟨partialSum u N, by rw [Metric.mem_ball]; exact hN N le_rfl, ?_⟩
  rw [partialSum_eq_sum]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))) ?_
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl ⟨n, rfl⟩))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨n, rfl⟩))))

theorem span_rat_trigModeSet_closure_eq_top :
    (Submodule.span ℚ trigModeSet).topologicalClosure = ⊤ :=
  span_rat_topologicalClosure_eq_top_of_real span_real_trigModeSet_closure_eq_top

end CircleHalfSobolev

/-- Explicit continuous lacunary cosine series `∑' k : ℕ, (k + 1)⁻² cos(2^(k + 1) θ)` whose
boundary Dirichlet energy is infinite (`⊤`). -/
def lacunaryCosSeries (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ

/-- Pointwise series expansion of `lacunaryCosSeries`. -/
theorem lacunaryCosSeries_apply (θ : AddCircle (2 * Real.pi)) :
    lacunaryCosSeries θ = ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ := by rfl

private lemma summable_inv_succ_sq : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ :=
  ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun _ ↦ by
    push_cast; rfl

/-- The lacunary cosine series `lacunaryCosSeries` is continuous on `AddCircle (2 * Real.pi)`. -/
@[fun_prop] theorem continuous_lacunaryCosSeries : Continuous lacunaryCosSeries := by
  refine continuous_tsum (fun k ↦ (continuous_const.mul (continuous_realCosMode (2 ^ (k + 1)))))
    summable_inv_succ_sq fun k θ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_realCosMode_le_one _ θ)

/-- The lacunary cosine series `lacunaryCosSeries` lies in `Lᵖ` for every `p : ℝ≥0∞`. -/
theorem memLp_lacunaryCosSeries (p : ℝ≥0∞) :
    MemLp lacunaryCosSeries p (haarAddCircle (T := 2 * Real.pi)) :=
  continuous_lacunaryCosSeries.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Real cosine Fourier coefficient of `lacunaryCosSeries` at dyadic frequency `2 ^ (j + 1)`. -/
theorem realCosCoeff_lacunaryCosSeries (j : ℕ) :
    realCosCoeff lacunaryCosSeries (2 ^ (j + 1)) = ((j + 1 : ℝ) ^ 2)⁻¹ := by
  have hsum_θ (θ : AddCircle (2 * Real.pi)) :
      Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ :=
    Summable.of_norm_bounded summable_inv_succ_sq fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_realCosMode_le_one _ θ)
  have hint_k (k : ℕ) : Integrable (fun θ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ *
      realCosMode (2 ^ (k + 1)) θ * realCosMode (2 ^ (j + 1)) θ) haarAddCircle :=
    integrable_mul_realCosMode (((memLp_realCosMode 1 _).integrable le_rfl).const_mul _) _
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ θ, ‖((k + 1 : ℝ) ^ 2)⁻¹ *
      realCosMode (2 ^ (k + 1)) θ * realCosMode (2 ^ (j + 1)) θ‖ ∂haarAddCircle :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (integral_mono (hint_k k).norm (integrable_const _) fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        calc ((k + 1 : ℝ) ^ 2)⁻¹ * |realCosMode (2 ^ (k + 1)) θ| * |realCosMode (2 ^ (j + 1)) θ|
            ≤ ((k + 1 : ℝ) ^ 2)⁻¹ * 1 * 1 := by gcongr <;> exact abs_realCosMode_le_one _ θ
          _ = ((k + 1 : ℝ) ^ 2)⁻¹ := by ring).trans_eq (by simp)) summable_inv_succ_sq
  have hprod : (fun θ ↦ lacunaryCosSeries θ * realCosMode (2 ^ (j + 1)) θ) = fun θ ↦
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ *
        realCosMode (2 ^ (j + 1)) θ := by
    ext θ; simp only [lacunaryCosSeries, ← (hsum_θ θ).tsum_mul_right]
  have hterm (k : ℕ) : 2 * ∫ θ, ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ *
      realCosMode (2 ^ (j + 1)) θ ∂haarAddCircle =
      ((k + 1 : ℝ) ^ 2)⁻¹ * realCosCoeff (realCosMode (2 ^ (k + 1))) (2 ^ (j + 1)) := by
    rw [show (fun θ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ * realCosMode (2 ^ (k + 1)) θ *
        realCosMode (2 ^ (j + 1)) θ) = fun θ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ *
          (realCosMode (2 ^ (k + 1)) θ * realCosMode (2 ^ (j + 1)) θ) from
        funext fun θ ↦ by ring, integral_const_mul, mul_left_comm, ← realCosCoeff_eq_integral]
  rw [realCosCoeff_eq_integral, hprod, ← integral_tsum_of_summable_integral_norm hint_k hnorm_sum,
    ← tsum_mul_left, tsum_eq_single j]
  · rw [hterm j, realCosCoeff_realCosMode]; simp
  · intro k hk; rw [hterm k, realCosCoeff_realCosMode]
    have hne : 2 ^ (k + 1) ≠ 2 ^ (j + 1) := fun h ↦ hk (by
      have := Nat.pow_right_injective (le_refl 2) h; omega)
    simp [hne]

private lemma pow_four_le_two_pow_of_le {n : ℕ} (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 16 * m ^ 3 ≤ m ^ 4 := by
      calc 16 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
        _ = m ^ 4 := by ring
    have h2 : 16 * m ^ 2 ≤ m ^ 3 := by
      calc 16 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
        _ = m ^ 3 := by ring
    have h3 : 16 * m ≤ m ^ 2 := by
      calc 16 * m ≤ m * m := Nat.mul_le_mul_right _ hm
        _ = m ^ 2 := by ring
    calc (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
      _ ≤ 2 * m ^ 4 := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

/-- The boundary Dirichlet energy of `lacunaryCosSeries` is infinite (`⊤`). -/
theorem circleDirichletEnergy_lacunaryCosSeries : circleDirichletEnergy lacunaryCosSeries = ⊤ := by
  by_contra hne
  have htend := ((circleDirichletEnergy_lt_top_iff lacunaryCosSeries).mp
    (lt_top_iff_ne_top.mpr hne)).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  let j := max 15 N
  have hid : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ two_pos)
  have hidx : N ≤ 2 ^ (j + 1) - 1 := by
    have : j + 1 ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self.le; omega
  have hsmall := hN (2 ^ (j + 1) - 1) hidx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hid,
    realCosCoeff_lacunaryCosSeries] at hsmall
  have hbound : ((j + 1 : ℝ) ^ 4) ≤ (2 ^ (j + 1) : ℝ) := by
    exact_mod_cast pow_four_le_two_pow_of_le (by omega)
  have hsq : (1 : ℝ) ≤ (2 ^ (j + 1) : ℝ) * (((j + 1 : ℝ) ^ 2)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hbound
  have hcast : ((2 ^ (j + 1) - 1 : ℕ) + 1 : ℝ) = (2 ^ (j + 1) : ℝ) := by exact_mod_cast hid
  rw [hcast] at hsmall; nlinarith [sq_nonneg (realSinCoeff lacunaryCosSeries (2 ^ (j + 1)))]

end

end AddCircle

end PaperLib
