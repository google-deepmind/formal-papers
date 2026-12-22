module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Stopped Martingale $L^2$ Increment and Complex Exponential Taylor Estimates

This module establishes the stopped-martingale moment, hitting-time truncation, complex-plus-real
exponential Taylor remainder, and single-step martingale orthogonality estimates underlying the
quadratic-variation-to-exponential-martingale implication in Paul Lévy's characterization of
Brownian motion:

1. **Second-moment bound for sums of squared increments (`integral_sq_sum_sub_sq_le`)**: for any
   uniformly bounded real `ℱ`-martingale `X` with `|X_r| ≤ K` and any monotone grid `u`, the
   discrete quadratic variation satisfies `∫ (∑_{j=0}^n (X_{u_{j+1}} - X_{u_j})²)² ≤ 6 K⁴`.
2. **Hitting-time truncation bound (`abs_stoppedProcess_hittingAfter_Ici_le`)**: stopping a
   continuous real process `W` starting at `0` at the first hitting time of `[K, ∞)` by `|W|`
   keeps `|W^{τ_K}_r| ≤ K` uniformly.
3. **Third-order complex exponential remainder (`norm_stopped_exp_remainder_le`)**: quantitative
   remainder bound for expanding `z · (exp (i θ dx + θ² dt / 2) - 1)` around its linear-plus-
   compensated-quadratic step `z · (i θ dx - θ² (dx² - dt) / 2)`.
4. **Zero expectation of the compensated martingale step
   (`setIntegral_stopped_step_martingale_eq_zero`)**: if both `X` and `X² - TK` are `ℱ`-martingales
   under boundedness hypotheses, then the `A`-set integral of the linearized exponential step
   vanishes for every `A ∈ ℱ_a`.

## Main declarations

* `ProbabilityTheory.integral_sq_sum_sub_sq_le`.
* `ProbabilityTheory.abs_stoppedProcess_hittingAfter_Ici_le`.
* `ProbabilityTheory.norm_stopped_exp_remainder_le`.
* `ProbabilityTheory.setIntegral_stopped_step_martingale_eq_zero`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private bounded-measurability, orthogonality, and Taylor helpers -/

section PrivateHelpers

private structure BddSM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (f : Ω → E) :
    Prop where
  sm : StronglyMeasurable f
  bdd : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C

private lemma bddSM_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (c : E) : BddSM (fun _ : Ω ↦ c) :=
  ⟨stronglyMeasurable_const, ‖c‖, fun _ ↦ le_rfl⟩

private lemma BddSM.sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf : BddSM f) (hg : BddSM g) : BddSM (fun ω ↦ f ω - g ω) := by
  rcases hf, hg with ⟨⟨hfm, C₁, hb₁⟩, ⟨hgm, C₂, hb₂⟩⟩
  exact ⟨hfm.sub hgm, C₁ + C₂, fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hb₁ ω) (hb₂ ω))⟩

private lemma BddSM.mul {Ω R : Type*} [MeasurableSpace Ω] [NormedRing R]
    {f g : Ω → R} (hf : BddSM f) (hg : BddSM g) : BddSM (fun ω ↦ f ω * g ω) := by
  rcases hf, hg with ⟨⟨hfm, C₁, hb₁⟩, ⟨hgm, C₂, hb₂⟩⟩
  refine ⟨hfm.mul hgm, max C₁ 0 * max C₂ 0, fun ω ↦ (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul ((hb₁ ω).trans (le_max_left _ _)) ((hb₂ ω).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma BddSM.sq {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : BddSM f) :
    BddSM (fun ω ↦ f ω ^ 2) := by
  rw [show (fun ω ↦ f ω ^ 2) = fun ω ↦ f ω * f ω from funext fun ω ↦ _root_.sq (f ω)]
  exact hf.mul hf

private lemma BddSM.ofReal {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : BddSM f) :
    BddSM (fun ω ↦ (f ω : ℂ)) := by
  rcases hf with ⟨hfm, C, hb⟩
  exact ⟨Complex.continuous_ofReal.comp_stronglyMeasurable hfm, C,
    fun ω ↦ by simpa only [Complex.norm_real] using hb ω⟩

private lemma BddSM.integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {f : Ω → E} (hf : BddSM f) (P : Measure Ω) [IsFiniteMeasure P] : Integrable f P := by
  rcases hf with ⟨hfm, C, hb⟩
  exact Integrable.of_bound hfm.aestronglyMeasurable C (.of_forall hb)

private lemma condExp_martingale_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : Martingale Y ℱ P) {a b : ℝ≥0} (hab : a ≤ b) :
    P[Y b - Y a | ℱ a] =ᵐ[P] 0 := by
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ a) (hY.integrable b) (hY.integrable a),
    hY.condExp_ae_eq hab] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
  rw [h1, h2, condExp_of_stronglyMeasurable (ℱ.le a) (hY.stronglyMeasurable a) (hY.integrable a),
    sub_self]

private lemma integral_mul_ofReal_eq_zero_of_condExp_eq_zero
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) {F : Ω → ℂ} (hFm : StronglyMeasurable[m] F) {C : ℝ} (hFb : ∀ ω, ‖F ω‖ ≤ C)
    (c : ℂ) {D : Ω → ℝ} (hDint : Integrable D P) (hD0 : P[D | m] =ᵐ[P] 0) :
    ∫ ω, F ω * (c * (D ω : ℂ)) ∂P = 0 := by
  let G : Ω → ℂ := fun ω ↦ F ω * c
  have hGm : StronglyMeasurable[m] G := hFm.mul_const c
  have hGb : ∀ ω, ‖G ω‖ ≤ max C 0 * ‖c‖ := fun ω ↦
    (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right ((hFb ω).trans (le_max_left C 0)) (norm_nonneg c))
  have heq : (fun ω ↦ F ω * (c * (D ω : ℂ))) = D • G := by
    ext ω; change F ω * (c * (D ω : ℂ)) = D ω • (F ω * c); rw [Complex.real_smul]; ring
  have hDGint : Integrable (D • G) P :=
    (hDint.norm.mul_const (max C 0 * ‖c‖)).mono'
      (hDint.aestronglyMeasurable.smul (hGm.mono hm).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        change ‖D ω • G ω‖ ≤ ‖D ω‖ * (max C 0 * ‖c‖)
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hGb ω) (norm_nonneg (D ω)))
  have hzero : P[D • G | m] =ᵐ[P] fun _ ↦ (0 : ℂ) := by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right hDint hDGint
      hGm.aestronglyMeasurable, hD0] with ω h1 h2
    rw [h1]; change P[D | m] ω • G ω = 0; simp only [Pi.zero_apply] at h2; rw [h2, zero_smul]
  rw [heq, ← integral_condExp hm, integral_congr_ae hzero, integral_const, smul_zero]

private lemma integral_mul_sub_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) {K : ℝ} (hXb : ∀ r ω, |X r ω| ≤ K)
    {a b : ℝ≥0} (hab : a ≤ b) {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ a] g)
    {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ ω, |g ω| ≤ M) :
    ∫ ω, g ω * (X b ω - X a ω) ^ 2 ∂P = ∫ ω, g ω * (X b ω ^ 2 - X a ω ^ 2) ∂P := by
  let h : Ω → ℝ := fun ω ↦ 2 * g ω * X a ω
  let D : Ω → ℝ := X b - X a
  have hXb_sm : ∀ r, BddSM (X r) := fun r ↦
    ⟨(hX.stronglyMeasurable r).mono (ℱ.le r), K, fun ω ↦ by simpa [Real.norm_eq_abs] using hXb r ω⟩
  have hg_sm : BddSM g := ⟨hg.mono (ℱ.le a), M, fun ω ↦ by simpa [Real.norm_eq_abs] using hgb ω⟩
  have hhm : StronglyMeasurable[ℱ a] h := (hg.const_mul 2).mul (hX.stronglyMeasurable a)
  have hhb : ∀ ω, ‖h ω‖ ≤ 2 * M * K := fun ω ↦ by
    simp only [h, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    exact mul_le_mul (by linarith [hgb ω]) (hXb a ω) (abs_nonneg _) (by positivity)
  have hDint : Integrable D P := (hX.integrable b).sub (hX.integrable a)
  have hce0 : P[h * D | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le a) hhm hDint (2 * M * K)
      (.of_forall hhb), condExp_martingale_sub hX hab] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
  have hint1 : Integrable (fun ω ↦ g ω * (X b ω ^ 2 - X a ω ^ 2)) P :=
    (hg_sm.mul ((hXb_sm b).sq.sub (hXb_sm a).sq)).integrable P
  have hint2 : Integrable (fun ω ↦ h ω * D ω) P :=
    ((((bddSM_const 2).mul hg_sm).mul (hXb_sm a)).mul ((hXb_sm b).sub (hXb_sm a))).integrable P
  have hpoint : ∀ ω, g ω * (X b ω - X a ω) ^ 2 =
      g ω * (X b ω ^ 2 - X a ω ^ 2) - h ω * D ω := fun ω ↦ by
    simp only [h, D, Pi.sub_apply]; ring
  simp_rw [hpoint]; rw [integral_sub hint1 hint2]
  have hint_zero : ∫ ω, h ω * D ω ∂P = 0 := by
    change ∫ ω, (h * D) ω ∂P = 0
    rw [← integral_condExp (ℱ.le a), integral_congr_ae hce0, integral_const, smul_zero]
  linarith

private lemma sq_sum_range_eq_add_two_sum_Ico (a : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, a j) ^ 2 =
      ∑ j ∈ Finset.range n, a j ^ 2 +
        2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, a i * a j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ,
      Finset.sum_range_succ _ m, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hsplit : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) (m + 1), a i * a j =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) m, a i * a j +
          (∑ i ∈ Finset.range m, a i) * a m := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_Ico_succ_top (Finset.mem_range.mp hi) _
    rw [hsplit]; ring

private lemma norm_exp_I_taylor_three (θ x K : ℝ) (hx : |x| ≤ 2 * K) :
    ‖Complex.exp (Complex.I * θ * x) -
        (1 + Complex.I * θ * x - (1 / 2 : ℂ) * θ ^ 2 * x ^ 2)‖ ≤
      (|θ| ^ 3 * Real.exp (2 * |θ| * K)) * (|x| * x ^ 2) := by
  let z : ℂ := Complex.I * θ * x
  have hsum : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) =
      1 + Complex.I * θ * x - (1 / 2 : ℂ) * θ ^ 2 * x ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, z]
    ring_nf; simp only [Complex.I_sq]; ring
  have hz : ‖z‖ = |θ| * |x| := by simp [z, Real.norm_eq_abs]
  have hzle : ‖z‖ ≤ 2 * |θ| * K := by rw [hz]; nlinarith [abs_nonneg θ]
  calc ‖Complex.exp z - (1 + Complex.I * θ * x - (1 / 2 : ℂ) * θ ^ 2 * x ^ 2)‖
      = ‖Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)‖ := by rw [hsum]
    _ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    _ ≤ ‖z‖ ^ 3 * Real.exp (2 * |θ| * K) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzle) (by positivity)
    _ = (|θ| ^ 3 * Real.exp (2 * |θ| * K)) * (|x| * x ^ 2) := by
        rw [hz]
        calc (|θ| * |x|) ^ 3 * Real.exp (2 * |θ| * K)
            = |θ| ^ 3 * (|x| * |x| ^ 2) * Real.exp (2 * |θ| * K) := by ring
          _ = (|θ| ^ 3 * Real.exp (2 * |θ| * K)) * (|x| * x ^ 2) := by rw [sq_abs]; ring

private lemma norm_exp_I_sub_one (θ x K : ℝ) (hx : |x| ≤ 2 * K) :
    ‖Complex.exp (Complex.I * θ * x) - 1‖ ≤ (|θ| * Real.exp (2 * |θ| * K)) * |x| := by
  let z : ℂ := Complex.I * θ * x
  have hz : ‖z‖ = |θ| * |x| := by simp [z, Real.norm_eq_abs]
  have hzle : ‖z‖ ≤ 2 * |θ| * K := by rw [hz]; nlinarith [abs_nonneg θ]
  calc ‖Complex.exp z - 1‖
      = ‖Complex.exp z - ∑ m ∈ Finset.range 1, z ^ m / (m.factorial : ℂ)‖ := by simp
    _ ≤ ‖z‖ ^ 1 * Real.exp ‖z‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
    _ ≤ ‖z‖ ^ 1 * Real.exp (2 * |θ| * K) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzle) (by positivity)
    _ = (|θ| * Real.exp (2 * |θ| * K)) * |x| := by rw [pow_one, hz]; ring

private lemma norm_exp_ofReal_sub_one_sub (y B : ℝ) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    ‖Complex.exp (y : ℂ) - (1 + (y : ℂ))‖ ≤ y ^ 2 * Real.exp B := by
  have hz : ‖(y : ℂ)‖ = y := by simp [Real.norm_eq_abs, abs_of_nonneg hy0]
  calc ‖Complex.exp (y : ℂ) - (1 + (y : ℂ))‖
      = ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 2, (y : ℂ) ^ m / (m.factorial : ℂ)‖ := by
        simp [Finset.sum_range_succ]
    _ ≤ ‖(y : ℂ)‖ ^ 2 * Real.exp ‖(y : ℂ)‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 2
    _ ≤ y ^ 2 * Real.exp B := by
        rw [hz]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyB) (sq_nonneg y)

private lemma norm_exp_ofReal_sub_one (y B : ℝ) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
    ‖Complex.exp (y : ℂ) - 1‖ ≤ y * Real.exp B := by
  have hz : ‖(y : ℂ)‖ = y := by simp [Real.norm_eq_abs, abs_of_nonneg hy0]
  calc ‖Complex.exp (y : ℂ) - 1‖
      = ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 1, (y : ℂ) ^ m / (m.factorial : ℂ)‖ := by simp
    _ ≤ ‖(y : ℂ)‖ ^ 1 * Real.exp ‖(y : ℂ)‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 1
    _ ≤ y * Real.exp B := by
        rw [pow_one, hz]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyB) hy0

end PrivateHelpers

/-! ### Stopped martingale moment, truncation, and Taylor remainder estimates -/

namespace ProbabilityTheory

section StoppedEstimate

/-- For a uniformly bounded real `ℱ`-martingale `X` satisfying `|X r ω| ≤ K` on a probability space
and any monotone grid `u : ℕ → ℝ≥0`, the second moment of the sum of squared increments over the
first `n + 1` grid intervals is uniformly bounded by `6 * K ^ 4`. -/
theorem integral_sq_sum_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) {K : ℝ} (hXb : ∀ r ω, |X r ω| ≤ K)
    {u : ℕ → ℝ≥0} (hu : Monotone u) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range (n + 1), (X (u (j + 1)) ω - X (u j) ω) ^ 2) ^ 2 ∂P ≤ 6 * K ^ 4 := by
  let d : ℕ → Ω → ℝ := fun j ω ↦ X (u (j + 1)) ω - X (u j) ω
  have hX_sm : ∀ k, BddSM (X (u k)) := fun k ↦
    ⟨(hX.stronglyMeasurable (u k)).mono (ℱ.le _), K,
      fun ω ↦ by simpa [Real.norm_eq_abs] using hXb (u k) ω⟩
  have hd_sm : ∀ j, BddSM (d j) := fun j ↦ (hX_sm (j + 1)).sub (hX_sm j)
  have hdm : ∀ j, StronglyMeasurable[ℱ (u (j + 1))] (d j) := fun j ↦
    (hX.stronglyMeasurable (u (j + 1))).sub
      ((hX.stronglyMeasurable (u j)).mono (ℱ.mono (hu (Nat.le_succ j))))
  have hdb : ∀ j ω, d j ω ^ 2 ≤ 4 * K ^ 2 := fun j ω ↦ by
    have habs : |d j ω| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [hXb (u (j + 1)) ω, hXb (u j) ω])
    linarith [sq_le_sq.mpr (habs.trans (le_abs_self _))]
  have hd2int : ∀ j, Integrable (fun ω ↦ d j ω ^ 2) P := fun j ↦ (hd_sm j).sq.integrable P
  have hd4int : ∀ j, Integrable (fun ω ↦ d j ω ^ 4) P := fun j ↦ by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro; ring] using (hd_sm j).sq.sq.integrable P
  have hprod_int : ∀ i j, Integrable (fun ω ↦ d i ω ^ 2 * d j ω ^ 2) P :=
    fun i j ↦ ((hd_sm i).sq.mul (hd_sm j).sq).integrable P
  have hsum_d2 : ∑ j ∈ Finset.range (n + 1), ∫ ω, d j ω ^ 2 ∂P ≤ K ^ 2 := by
    have hstep : ∀ j, ∫ ω, d j ω ^ 2 ∂P =
        ∫ ω, (X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2) ∂P := fun j ↦ by
      simpa only [one_mul] using integral_mul_sub_sq_eq hX hXb (hu (Nat.le_succ j))
        (g := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by norm_num)
    simp_rw [hstep]
    have hX2sub : ∀ j, Integrable (fun ω ↦ X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2) P :=
      fun j ↦ ((hX_sm (j + 1)).sq.sub (hX_sm j).sq).integrable P
    rw [← integral_finsetSum (Finset.range (n + 1)) fun j _ ↦ hX2sub j]
    have htel0 : ∀ ω, ∑ j ∈ Finset.range (n + 1), (X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2) =
        X (u (n + 1)) ω ^ 2 - X (u 0) ω ^ 2 :=
      fun ω ↦ Finset.sum_range_sub (fun k ↦ X (u k) ω ^ 2) (n + 1)
    simp_rw [htel0]
    calc ∫ ω, (X (u (n + 1)) ω ^ 2 - X (u 0) ω ^ 2) ∂P
        ≤ ∫ _, K ^ 2 ∂P := integral_mono (((hX_sm (n + 1)).sq.sub (hX_sm 0).sq).integrable P)
            (integrable_const _) fun ω ↦ by
              linarith [sq_le_sq.mpr ((hXb (u (n + 1)) ω).trans (le_abs_self K)),
                sq_nonneg (X (u 0) ω)]
      _ = K ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hcross : ∀ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Ico (i + 1) (n + 1), ∫ ω, d i ω ^ 2 * d j ω ^ 2 ∂P ≤
        K ^ 2 * ∫ ω, d i ω ^ 2 ∂P := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hstep : ∀ j ∈ Finset.Ico (i + 1) (n + 1),
        ∫ ω, d i ω ^ 2 * d j ω ^ 2 ∂P =
          ∫ ω, d i ω ^ 2 * (X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2) ∂P := fun j hj ↦
      integral_mul_sub_sq_eq hX hXb (hu (Nat.le_succ j))
        (((hdm i).pow 2).mono (ℱ.mono (hu (Finset.mem_Ico.mp hj).1)))
        (by positivity : 0 ≤ 4 * K ^ 2) (fun ω ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hdb i ω)
    rw [Finset.sum_congr rfl hstep]
    have hsub_int : ∀ j, Integrable (fun ω ↦ d i ω ^ 2 *
        (X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2)) P :=
      fun j ↦ ((hd_sm i).sq.mul ((hX_sm (j + 1)).sq.sub (hX_sm j).sq)).integrable P
    rw [← integral_finsetSum _ fun j _ ↦ hsub_int j]
    have htel : (fun ω ↦ ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        d i ω ^ 2 * (X (u (j + 1)) ω ^ 2 - X (u j) ω ^ 2)) =
        fun ω ↦ d i ω ^ 2 * (X (u (n + 1)) ω ^ 2 - X (u (i + 1)) ω ^ 2) := by
      ext ω
      rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k ↦ X (u k) ω ^ 2) (Nat.succ_le_of_lt hi)]
    rw [htel, ← integral_const_mul]
    refine integral_mono (htel ▸ integrable_finsetSum _ fun j _ ↦ hsub_int j)
      ((hd2int i).const_mul (K ^ 2)) fun ω ↦ ?_
    dsimp only
    nlinarith [sq_le_sq.mpr ((hXb (u (n + 1)) ω).trans (le_abs_self K)),
      sq_nonneg (d i ω), sq_nonneg (X (u (i + 1)) ω)]
  have hexp : ∀ ω, (∑ j ∈ Finset.range (n + 1), d j ω ^ 2) ^ 2 =
      (∑ j ∈ Finset.range (n + 1), d j ω ^ 4) +
        2 * ∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.Ico (i + 1) (n + 1), d i ω ^ 2 * d j ω ^ 2 := fun ω ↦
    (sq_sum_range_eq_add_two_sum_Ico (fun j ↦ d j ω ^ 2) (n + 1)).trans
      (congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hint_diag : Integrable (fun ω ↦ ∑ j ∈ Finset.range (n + 1), d j ω ^ 4) P :=
    integrable_finsetSum _ fun j _ ↦ hd4int j
  have hint_off : Integrable (fun ω ↦ ∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Ico (i + 1) (n + 1), d i ω ^ 2 * d j ω ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j
  change ∫ ω, (∑ j ∈ Finset.range (n + 1), d j ω ^ 2) ^ 2 ∂P ≤ 6 * K ^ 4
  simp_rw [hexp]
  rw [integral_add hint_diag (hint_off.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hd4int j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  have hdiag_le : ∑ j ∈ Finset.range (n + 1), ∫ ω, d j ω ^ 4 ∂P ≤
      4 * K ^ 2 * ∑ j ∈ Finset.range (n + 1), ∫ ω, d j ω ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hd4int j) ((hd2int j).const_mul (4 * K ^ 2)) fun ω ↦ ?_
    dsimp only; rw [show d j ω ^ 4 = d j ω ^ 2 * d j ω ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hdb j ω) (sq_nonneg _)
  have hoff_le : ∑ i ∈ Finset.range (n + 1),
      ∫ ω, ∑ j ∈ Finset.Ico (i + 1) (n + 1), d i ω ^ 2 * d j ω ^ 2 ∂P ≤
      K ^ 2 * ∑ i ∈ Finset.range (n + 1), ∫ ω, d i ω ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hprod_int i j]; exact hcross i hi
  nlinarith [sq_nonneg K]

/-- Stopping an everywhere-continuous real process `W` with `W 0 = 0` at the first hitting time of
`[K, ∞)` by `|W|` (`K > 0`) bounds the stopped process uniformly in absolute value by `K`. -/
theorem abs_stoppedProcess_hittingAfter_Ici_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (h0 : ∀ ω, W 0 ω = 0)
    {K : ℝ} (hK : 0 < K) (r : ℝ≥0) (ω : Ω) :
    |stoppedProcess W (fun ω' ↦ Function.hittingAfter (fun u ↦ |W u ω'|) (Set.Ici K) 0) r ω| ≤
      K := by
  let τ : Ω → WithTop ℝ≥0 := fun ω' ↦ Function.hittingAfter (fun u ↦ |W u ω'|) (Set.Ici K) 0
  let v : ℝ≥0 := (min (r : WithTop ℝ≥0) (τ ω)).untopA
  have hv_coe : (v : WithTop ℝ≥0) = min (r : WithTop ℝ≥0) (τ ω) := by
    cases hτ : τ ω with
    | top => simp only [v, hτ, le_top, min_eq_left]; rfl
    | coe c => simp only [v, hτ, ← WithTop.coe_min]; rfl
  change |W v ω| ≤ K
  by_contra! hgt
  have hmem : K ∈ Set.Icc (|W 0 ω|) (|W v ω|) := by rw [h0 ω, abs_zero]; exact ⟨hK.le, hgt.le⟩
  obtain ⟨q, hqIcc, hqeq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v) (hc ω).abs.continuousOn
    hmem
  have hqlt : (q : WithTop ℝ≥0) < (v : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hqIcc.2 fun hqv ↦ hgt.ne' (hqv ▸ hqeq))
  exact not_lt_of_ge (hv_coe ▸ min_le_right (r : WithTop ℝ≥0) (τ ω))
    ((Function.hittingAfter_le_of_mem hqIcc.1 (by simp [hqeq])).trans_lt hqlt)

/-- Third-order complex-plus-real exponential Taylor remainder estimate for a single stopped Lévy
exponential increment `z * (exp (i θ dx + θ² dt / 2) - 1)` relative to its martingale linear-plus-
compensated-quadratic approximation `z * (i θ dx - θ² (dx² - dt) / 2)`. -/
theorem norm_stopped_exp_remainder_le
    {θ K B dx dt osc mesh : ℝ} {z : ℂ} (hBz : ‖z‖ ≤ Real.exp B)
    (hdx2K : |dx| ≤ 2 * K) (hdx_osc : |dx| ≤ osc)
    (hdt0 : 0 ≤ dt) (hdt_mesh : dt ≤ mesh) (hyB : (1 / 2 : ℝ) * θ ^ 2 * dt ≤ B) :
    ‖z * (Complex.exp (Complex.I * θ * dx + (1 / 2 : ℂ) * θ ^ 2 * dt) - 1 -
        (Complex.I * θ * dx - (1 / 2 : ℂ) * θ ^ 2 * (dx ^ 2 - dt)))‖ ≤
      (Real.exp B * (|θ| ^ 3 * Real.exp (2 * |θ| * K))) * (osc * dx ^ 2) +
        (Real.exp B ^ 2 * (θ ^ 4 / 4)) * mesh ^ 2 +
        (Real.exp B ^ 2 * |θ| ^ 3 * Real.exp (2 * |θ| * K) / 2) * (osc * dt) := by
  let C : ℝ := Real.exp B
  let E : ℝ := Real.exp (2 * |θ| * K)
  have hCpos : 0 < C := Real.exp_pos B
  have hEpos : 0 < E := Real.exp_pos _
  have hosc0 : 0 ≤ osc := (abs_nonneg dx).trans hdx_osc
  let a : ℂ := Complex.exp (Complex.I * θ * dx)
  let y : ℝ := (1 / 2 : ℝ) * θ ^ 2 * dt
  let b : ℂ := Complex.exp (y : ℂ)
  let R₃ : ℂ := a - (1 + Complex.I * θ * dx - (1 / 2 : ℂ) * θ ^ 2 * dx ^ 2)
  let R₂ : ℂ := b - (1 + (y : ℂ))
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have halg : Complex.exp (Complex.I * θ * dx + (1 / 2 : ℂ) * θ ^ 2 * dt) - 1 -
      (Complex.I * θ * dx - (1 / 2 : ℂ) * θ ^ 2 * (dx ^ 2 - dt)) =
      R₃ + R₂ + (a - 1) * (b - 1) := by
    have hexp : Complex.exp (Complex.I * θ * dx + (1 / 2 : ℂ) * θ ^ 2 * dt) = a * b := by
      simp only [a, b, y, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; dsimp only [R₃, R₂]; push_cast [y]; ring
  have hR3 : ‖R₃‖ ≤ (|θ| ^ 3 * E) * (osc * dx ^ 2) :=
    (norm_exp_I_taylor_three θ dx K hdx2K).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdx_osc (sq_nonneg dx))
        (by positivity))
  have hR2 : ‖R₂‖ ≤ C * (θ ^ 4 / 4) * mesh ^ 2 := by
    have hyle : y ≤ (1 / 2 : ℝ) * θ ^ 2 * mesh :=
      mul_le_mul_of_nonneg_left hdt_mesh (by positivity)
    have hy2 : y ^ 2 ≤ (θ ^ 4 / 4) * mesh ^ 2 := by
      calc y ^ 2 ≤ ((1 / 2 : ℝ) * θ ^ 2 * mesh) ^ 2 := pow_le_pow_left₀ hy0 hyle 2
        _ = (θ ^ 4 / 4) * mesh ^ 2 := by ring
    calc ‖R₂‖ ≤ y ^ 2 * C := norm_exp_ofReal_sub_one_sub y B hy0 hyB
      _ ≤ ((θ ^ 4 / 4) * mesh ^ 2) * C := mul_le_mul_of_nonneg_right hy2 hCpos.le
      _ = C * (θ ^ 4 / 4) * mesh ^ 2 := by ring
  have ha1 : ‖a - 1‖ ≤ (|θ| * E) * osc :=
    (norm_exp_I_sub_one θ dx K hdx2K).trans (mul_le_mul_of_nonneg_left hdx_osc (by positivity))
  have hb1 : ‖b - 1‖ ≤ (θ ^ 2 * C / 2) * dt :=
    (norm_exp_ofReal_sub_one y B hy0 hyB).trans_eq (by dsimp only [y]; ring)
  have hab1 : ‖(a - 1) * (b - 1)‖ ≤ (C * |θ| ^ 3 * E / 2) * (osc * dt) := by
    rw [norm_mul]
    calc ‖a - 1‖ * ‖b - 1‖
        ≤ ((|θ| * E) * osc) * ((θ ^ 2 * C / 2) * dt) :=
          mul_le_mul ha1 hb1 (norm_nonneg _) (by positivity)
      _ = (C * |θ| ^ 3 * E / 2) * (osc * dt) := by rw [← sq_abs θ]; ring
  rw [halg, norm_mul]
  have htri : ‖R₃ + R₂ + (a - 1) * (b - 1)‖ ≤ ‖R₃‖ + ‖R₂‖ + ‖(a - 1) * (b - 1)‖ := by
    linarith [norm_add_le (R₃ + R₂) ((a - 1) * (b - 1)), norm_add_le R₃ R₂]
  calc ‖z‖ * ‖R₃ + R₂ + (a - 1) * (b - 1)‖
      ≤ C * (‖R₃‖ + ‖R₂‖ + ‖(a - 1) * (b - 1)‖) := mul_le_mul hBz htri (norm_nonneg _) hCpos.le
    _ ≤ C * ((|θ| ^ 3 * E) * (osc * dx ^ 2) + C * (θ ^ 4 / 4) * mesh ^ 2 +
          (C * |θ| ^ 3 * E / 2) * (osc * dt)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hR3 hR2) hab1) hCpos.le
    _ = (C * (|θ| ^ 3 * E)) * (osc * dx ^ 2) + (C ^ 2 * (θ ^ 4 / 4)) * mesh ^ 2 +
          (C ^ 2 * |θ| ^ 3 * E / 2) * (osc * dt) := by ring

/-- If `X` and `X² - TK` are `ℱ`-martingales on a finite measure space with `X` uniformly bounded
by `K`, `TK` strongly adapted and bounded by `b` on `[0, b]`, and `Z` strongly adapted with
`‖Z a‖ ≤ C`, then the set integral over any `A ∈ ℱ a` of the linearized Lévy exponential step
`Z a * (i θ (X b - X a) - θ² ((X b - X a)² - (TK b - TK a)) / 2)` vanishes. -/
theorem setIntegral_stopped_step_martingale_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X TK : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℂ}
    (hMX : Martingale X ℱ P) (hMXsq : Martingale (fun r ω ↦ X r ω ^ 2 - TK r ω) ℱ P)
    (hadpTK : StronglyAdapted ℱ TK) (hadpZ : StronglyAdapted ℱ Z)
    {K C : ℝ} (hCpos : 0 < C) (hXb : ∀ r ω, |X r ω| ≤ K)
    {a b : ℝ≥0} (hab : a ≤ b) (hTKb : ∀ r ≤ b, ∀ ω, |TK r ω| ≤ (b : ℝ))
    (hZa : ∀ ω, ‖Z a ω‖ ≤ C)
    (θ : ℝ) {A : Set Ω} (hA_meas : MeasurableSet A) (hAa : MeasurableSet[ℱ a] A) :
    ∫ ω in A, Z a ω * (Complex.I * θ * ((X b ω - X a ω : ℝ) : ℂ) -
      (1 / 2 : ℂ) * θ ^ 2 * (((X b ω - X a ω) ^ 2 - (TK b ω - TK a ω) : ℝ) : ℂ)) ∂P = 0 := by
  let F : Ω → ℂ := A.indicator (Z a)
  have hFm : StronglyMeasurable[ℱ a] F := (hadpZ a).indicator hAa
  have hFb : ∀ ω, ‖F ω‖ ≤ C := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [F, Set.indicator_of_mem hω]; exact hZa ω
    · simp only [F, Set.indicator_of_notMem hω, norm_zero]; exact hCpos.le
  have hF_sm : BddSM F := ⟨hFm.mono (ℱ.le a), C, hFb⟩
  have hXa_sm : BddSM (X a) :=
    ⟨(hMX.stronglyMeasurable a).mono (ℱ.le a), K, fun ω ↦ by simpa [Real.norm_eq_abs] using hXb a ω⟩
  have hXb_sm : BddSM (X b) :=
    ⟨(hMX.stronglyMeasurable b).mono (ℱ.le b), K, fun ω ↦ by simpa [Real.norm_eq_abs] using hXb b ω⟩
  have hTKa_sm : BddSM (TK a) :=
    ⟨(hadpTK a).mono (ℱ.le a), b, fun ω ↦ by simpa [Real.norm_eq_abs] using hTKb a hab ω⟩
  have hTKb_sm : BddSM (TK b) :=
    ⟨(hadpTK b).mono (ℱ.le b), b, fun ω ↦ by simpa [Real.norm_eq_abs] using hTKb b le_rfl ω⟩
  let D₁ : Ω → ℝ := X b - X a
  have hD₁_sm : BddSM D₁ := hXb_sm.sub hXa_sm
  have hD₁int : Integrable D₁ P := hD₁_sm.integrable P
  have hD₁0 : P[D₁ | ℱ a] =ᵐ[P] 0 := condExp_martingale_sub hMX hab
  let Q : ℝ≥0 → Ω → ℝ := fun r ω ↦ X r ω ^ 2 - TK r ω
  let L : Ω → ℝ := fun ω ↦ -2 * X a ω
  let D₂ : Ω → ℝ := fun ω ↦ D₁ ω ^ 2 - (TK b ω - TK a ω)
  have hD₂_sm : BddSM D₂ := hD₁_sm.sq.sub (hTKb_sm.sub hTKa_sm)
  have hQsub : D₂ = (Q b - Q a) + L * D₁ := by
    ext ω; simp only [D₂, D₁, Q, L, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
  have hQint1 : Integrable (Q b - Q a) P := (hMXsq.integrable b).sub (hMXsq.integrable a)
  have hQint2 : Integrable (L * D₁) P := (((bddSM_const (-2)).mul hXa_sm).mul hD₁_sm).integrable P
  have hD₂int : Integrable D₂ P := hD₂_sm.integrable P
  have hD₂0 : P[D₂ | ℱ a] =ᵐ[P] 0 := by
    rw [hQsub]
    filter_upwards [condExp_add hQint1 hQint2 (ℱ a), condExp_martingale_sub hMXsq hab,
      condExp_stronglyMeasurable_mul_of_bound (ℱ.le a)
        ((hMX.stronglyMeasurable a).const_mul (-2)) hD₁int (2 * K)
        (.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (zero_lt_two' ℝ)]
          linarith [hXb a ω]),
      hD₁0] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, mul_zero, add_zero]
  let M : Ω → ℂ := fun ω ↦ Z a ω * (Complex.I * θ * (D₁ ω : ℂ) - (1 / 2 : ℂ) * θ ^ 2 * (D₂ ω : ℂ))
  have hsplitM : ∀ ω, A.indicator M ω =
      F ω * ((Complex.I * θ) * (D₁ ω : ℂ)) +
        F ω * ((-(1 / 2 : ℂ) * θ ^ 2) * (D₂ ω : ℂ)) := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simp only [F, M, Set.indicator_of_mem hω]; ring
    · simp [F, M, Set.indicator_of_notMem hω]
  have hintM1 : Integrable (fun ω ↦ F ω * ((Complex.I * θ) * (D₁ ω : ℂ))) P :=
    (hF_sm.mul ((bddSM_const (Complex.I * θ)).mul hD₁_sm.ofReal)).integrable P
  have hintM2 : Integrable (fun ω ↦ F ω * ((-(1 / 2 : ℂ) * θ ^ 2) * (D₂ ω : ℂ))) P :=
    (hF_sm.mul ((bddSM_const (-(1 / 2 : ℂ) * θ ^ 2)).mul hD₂_sm.ofReal)).integrable P
  change ∫ ω in A, M ω ∂P = 0
  rw [← integral_indicator hA_meas]; simp_rw [hsplitM]
  rw [integral_add hintM1 hintM2,
    integral_mul_ofReal_eq_zero_of_condExp_eq_zero (ℱ.le a) hFm hFb (Complex.I * θ) hD₁int hD₁0,
    integral_mul_ofReal_eq_zero_of_condExp_eq_zero (ℱ.le a) hFm hFb (-(1 / 2 : ℂ) * θ ^ 2)
      hD₂int hD₂0, add_zero]

end StoppedEstimate

end ProbabilityTheory

end
end
