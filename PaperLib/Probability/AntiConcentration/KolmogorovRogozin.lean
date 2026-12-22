module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.AntiConcentration.EsseenSmallBall
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Interval Lévy Concentration and the Kolmogorov–Rogozin–Petrov Inequality

Fourier-analytic anti-concentration bounds for sums of independent real-valued random variables
under standard Lean axioms, parametrized by closed-interval length:
1. **Interval Lévy concentration** (`ProbabilityTheory.levyConcInterval`): unconditional identity
   `levyConcInterval X P L = levyConc X P (L / 2)` for all `L : ℝ`, basic bounds, law/affine
   symmetries, and convolution / subset-sum contraction under independence.
2. **Esseen Fourier reduction and symmetrization**: the `charFun` interval-integral bound
   `levyConcInterval_le_integral_norm_charFun` and symmetrized product tail bound
   `one_sub_levyConcInterval_le_prod_measureReal_gt`.
3. **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality**: explicit positive universal
   constant `kolmogorovRogozinConst = 16 * √2 * π`, unconditional multiplicative `√D` bounds and
   guarded `D ^ (-1/2)` bounds over `Finset ι`, `[Fintype ι]`, and `Fin M`, existential universal
   constant packaging, and scale-free single-scale (`l_j = L`) corollaries.
4. **Non-vacuity and sharpness witnesses**: two-summand uniform Rademacher witness on `Bool × Bool`
   with `D = 1 > 0`, and a zero-dispersion sharpness witness showing `0 < D` is essential.

## Main declarations

* `ProbabilityTheory.levyConcInterval`, `ProbabilityTheory.levyConcInterval_eq_levyConc`,
  `ProbabilityTheory.IndepFun.levyConcInterval_add_le`,
  `ProbabilityTheory.iIndepFun.levyConcInterval_sum_subset_le`.
* `ProbabilityTheory.levyConcInterval_le_integral_norm_charFun`,
  `ProbabilityTheory.one_sub_levyConcInterval_le_prod_measureReal_gt`.
* `ProbabilityTheory.kolmogorovRogozinConst`, `ProbabilityTheory.kolmogorovRogozinConst_pos`,
  `ProbabilityTheory.iIndepFun.levyConcInterval_sum_mul_sqrt_le`,
  `ProbabilityTheory.iIndepFun.levyConcInterval_sum_le_rpow_neg_half`,
  `ProbabilityTheory.exists_kolmogorov_rogozin_petrov`,
  `ProbabilityTheory.exists_kolmogorov_rogozin_petrov_fin`,
  `ProbabilityTheory.iIndepFun.levyConcInterval_sum_mul_sqrt_one_sub_le`,
  `ProbabilityTheory.iIndepFun.levyConcInterval_sum_le_one_sub_rpow_neg_half`.
* `ProbabilityTheory.kolmogorovRogozin_rademacher_fin2_witness`,
  `ProbabilityTheory.kolmogorovRogozin_zero_dispersion_sharpness_witness`.

## References

* Amirali Fatehizadeh, *A generalization of the Erdős-Sierpiński conjecture*, arXiv:2605.21524
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Interval Lévy concentration function and convolution contraction -/

section LevyConcIntervalBasic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Interval Lévy concentration function** `Q_L(X) = sup_{a ∈ ℝ} P(X ∈ [a, a + L])`, measuring
the maximum real-valued mass assigned by `X` under `P` to any closed interval of length `L`. -/
def levyConcInterval (X : Ω → ℝ) (P : Measure Ω) (L : ℝ) : ℝ :=
  ⨆ a : ℝ, P.real {ω | X ω ∈ Set.Icc a (a + L)}

/-- Definitional expansion of `ProbabilityTheory.levyConcInterval`. -/
theorem levyConcInterval_def (X : Ω → ℝ) (P : Measure Ω) (L : ℝ) :
    levyConcInterval X P L = ⨆ a : ℝ, P.real {ω | X ω ∈ Set.Icc a (a + L)} := by rfl

private lemma mem_Icc_add_iff_abs_sub_le (x a L : ℝ) :
    x ∈ Set.Icc a (a + L) ↔ |x - (a + L / 2)| ≤ L / 2 := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith

/-- Unconditionally for all `L : ℝ`, `levyConcInterval X P L` equals `levyConc X P (L / 2)`. -/
theorem levyConcInterval_eq_levyConc (X : Ω → ℝ) (P : Measure Ω) (L : ℝ) :
    levyConcInterval X P L = levyConc X P (L / 2) := by
  have hset (a : ℝ) : {ω | X ω ∈ Set.Icc a (a + L)} = {ω | |X ω - (a + L / 2)| ≤ L / 2} := by
    ext ω; exact mem_Icc_add_iff_abs_sub_le (X ω) a L
  simp_rw [levyConcInterval_def, hset, levyConc_def]
  exact (Equiv.addRight (L / 2)).iSup_comp (g := fun x ↦ P.real {ω | |X ω - x| ≤ L / 2})

/-- The radius Lévy concentration `levyConc X P r` equals `levyConcInterval X P (2 * r)`. -/
theorem levyConc_eq_levyConcInterval (X : Ω → ℝ) (P : Measure Ω) (r : ℝ) :
    levyConc X P r = levyConcInterval X P (2 * r) := by
  rw [levyConcInterval_eq_levyConc, mul_div_cancel_left₀ r two_ne_zero]

/-- `levyConcInterval X P L` is always nonnegative. -/
theorem levyConcInterval_nonneg (X : Ω → ℝ) (P : Measure Ω) (L : ℝ) :
    0 ≤ levyConcInterval X P L := by
  rw [levyConcInterval_eq_levyConc]; exact levyConc_nonneg X P (L / 2)

/-- For a probability measure `P`, `levyConcInterval X P L ≤ 1`. -/
theorem levyConcInterval_le_one (X : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) :
    levyConcInterval X P L ≤ 1 := by
  rw [levyConcInterval_eq_levyConc]; exact levyConc_le_one X P (L / 2)

/-- For negative length `L < 0`, `levyConcInterval X P L = 0`. -/
theorem levyConcInterval_of_lt_zero (X : Ω → ℝ) (P : Measure Ω) {L : ℝ} (hL : L < 0) :
    levyConcInterval X P L = 0 := by
  rw [levyConcInterval_eq_levyConc]; exact levyConc_eq_zero_of_neg X P (by linarith)

/-- Pointwise upper bound criterion for `levyConcInterval X P L`. -/
theorem levyConcInterval_le_of_forall {X : Ω → ℝ} {P : Measure Ω} {L b : ℝ}
    (h : ∀ a : ℝ, P.real {ω | X ω ∈ Set.Icc a (a + L)} ≤ b) :
    levyConcInterval X P L ≤ b := ciSup_le h

/-- On a finite measure space, `levyConcInterval X P L` is monotone in `L`. -/
theorem levyConcInterval_mono (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] {L₁ L₂ : ℝ}
    (hL : L₁ ≤ L₂) : levyConcInterval X P L₁ ≤ levyConcInterval X P L₂ := by
  rw [levyConcInterval_eq_levyConc, levyConcInterval_eq_levyConc]
  exact levyConc_mono X P (by linarith)

/-- Every closed-interval probability `P(X ∈ [a, a + L])` is bounded by `levyConcInterval X P L`. -/
theorem measureReal_mem_Icc_le_levyConcInterval (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (a L : ℝ) : P.real {ω | X ω ∈ Set.Icc a (a + L)} ≤ levyConcInterval X P L := by
  rw [levyConcInterval_def]
  exact le_ciSup (f := fun b ↦ P.real {ω | X ω ∈ Set.Icc b (b + L)})
    ⟨P.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ a

/-- Every small-ball probability `P(|X - x| ≤ r)` is bounded by `levyConcInterval X P (2 * r)`. -/
theorem measureReal_abs_sub_le_levyConcInterval (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (x r : ℝ) : P.real {ω | |X ω - x| ≤ r} ≤ levyConcInterval X P (2 * r) := by
  rw [← levyConc_eq_levyConcInterval]; exact measureReal_abs_sub_le_levyConc X P r x

/-- If `X =ᵐ[P] Y`, then `levyConcInterval X P L = levyConcInterval Y P L`. -/
theorem levyConcInterval_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) (L : ℝ) :
    levyConcInterval X P L = levyConcInterval Y P L := by
  simp_rw [levyConcInterval_def]
  refine iSup_congr fun a ↦ congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [hXY] with ω hω; simp [hω]

/-- Pushforward-law representation: `levyConcInterval id (P.map X) L = levyConcInterval X P L`. -/
theorem levyConcInterval_id_map {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) (L : ℝ) :
    levyConcInterval id (P.map X) L = levyConcInterval X P L := by
  simp_rw [levyConcInterval_def]; refine iSup_congr fun a ↦ ?_; dsimp only [id]
  rw [Set.ofPred_mem_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hX measurableSet_Icc]
  rfl

/-- Right translation by a constant leaves `levyConcInterval` invariant. -/
theorem levyConcInterval_add_const (X : Ω → ℝ) (P : Measure Ω) (c L : ℝ) :
    levyConcInterval (fun ω ↦ X ω + c) P L = levyConcInterval X P L := by
  have hset (x : ℝ) : {ω | |X ω + c - x| ≤ L / 2} = {ω | |X ω - (x - c)| ≤ L / 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [show X ω + c - x = X ω - (x - c) by ring]
  simp_rw [levyConcInterval_eq_levyConc, levyConc_def, hset]
  exact (Equiv.subRight c).iSup_comp (g := fun y ↦ P.real {ω | |X ω - y| ≤ L / 2})

/-- Left translation by a constant leaves `levyConcInterval` invariant. -/
theorem levyConcInterval_const_add (X : Ω → ℝ) (P : Measure Ω) (c L : ℝ) :
    levyConcInterval (fun ω ↦ c + X ω) P L = levyConcInterval X P L := by
  simp_rw [add_comm c]; exact levyConcInterval_add_const X P c L

/-- Nonzero scalar multiplication rescales the interval length of `levyConcInterval` by `|c|⁻¹`. -/
theorem levyConcInterval_const_mul (X : Ω → ℝ) (P : Measure Ω) {c : ℝ} (hc : c ≠ 0) (L : ℝ) :
    levyConcInterval (fun ω ↦ c * X ω) P L = levyConcInterval X P (L / |c|) := by
  rw [levyConcInterval_eq_levyConc, levyConc_const_mul X P hc (L / 2),
    levyConcInterval_eq_levyConc, div_right_comm]

/-- Negating a random variable leaves `levyConcInterval` invariant. -/
theorem levyConcInterval_neg (X : Ω → ℝ) (P : Measure Ω) (L : ℝ) :
    levyConcInterval (fun ω ↦ -X ω) P L = levyConcInterval X P L := by
  simpa using levyConcInterval_const_mul X P (c := -1) (by norm_num) L

end LevyConcIntervalBasic

section LevyConcIntervalLawAndIndep

/-- Distribution invariance: almost everywhere measurable random variables with identical
pushforward laws have the same interval Lévy concentration at every scale `L`. -/
theorem levyConcInterval_congr_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y Q) (hmap : P.map X = Q.map Y) (L : ℝ) :
    levyConcInterval X P L = levyConcInterval Y Q L := by
  rw [← levyConcInterval_id_map hX, hmap, levyConcInterval_id_map hY]

/-- Identically distributed random variables have equal `levyConcInterval` at every scale `L`. -/
theorem IdentDistrib.levyConcInterval_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'} (h : IdentDistrib X Y P Q) (L : ℝ) :
    levyConcInterval X P L = levyConcInterval Y Q L :=
  levyConcInterval_congr_map h.aemeasurable_fst h.aemeasurable_snd h.map_eq L

/-- **Convolution contraction (`Measurable` form).** Adding an independent measurable real random
variable cannot increase `levyConcInterval`. -/
theorem IndepFun.levyConcInterval_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hind : IndepFun X Y P) (hX : Measurable X)
    (hY : Measurable Y) (L : ℝ) :
    levyConcInterval (fun ω ↦ X ω + Y ω) P L ≤ levyConcInterval X P L := by
  rw [levyConcInterval_eq_levyConc, levyConcInterval_eq_levyConc]
  exact levyConc_add_indep_le hX hY hind (L / 2)

/-- **Convolution contraction (`AEMeasurable` form).** Adding an independent almost everywhere
measurable real random variable cannot increase `levyConcInterval`. -/
theorem IndepFun.levyConcInterval_add_le₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hind : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (L : ℝ) :
    levyConcInterval (fun ω ↦ X ω + Y ω) P L ≤ levyConcInterval X P L := by
  have hadd : (fun ω ↦ X ω + Y ω) =ᵐ[P] fun ω ↦ hX.mk X ω + hY.mk Y ω :=
    hX.ae_eq_mk.add hY.ae_eq_mk
  rw [levyConcInterval_congr_ae hadd L, levyConcInterval_congr_ae hX.ae_eq_mk L]
  exact (hind.congr hX.ae_eq_mk hY.ae_eq_mk).levyConcInterval_add_le
    hX.measurable_mk hY.measurable_mk L

/-- **Subset-sum contraction (`Measurable` form).** For a mutually independent family `X` on a
probability space and finite index sets `t ⊆ s`, summing over `s` has `levyConcInterval` at most
that of summing over `t`. -/
theorem iIndepFun.levyConcInterval_sum_subset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    {t s : Finset ι} (hts : t ⊆ s) (hX : ∀ i ∈ s, Measurable (X i)) (L : ℝ) :
    levyConcInterval (fun ω ↦ ∑ i ∈ s, X i ω) P L ≤
      levyConcInterval (fun ω ↦ ∑ i ∈ t, X i ω) P L := by
  classical
  let Y : ι → Ω → ℝ := fun i ω ↦ if i ∈ s then X i ω else 0
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by
    by_cases hi : i ∈ s <;> [simpa [Y, hi] using hX i hi; simp [Y, hi]]
  have hY_indep : iIndepFun Y P :=
    (h_indep.comp (fun i (x : ℝ) ↦ if i ∈ s then x else 0)
      fun i ↦ by split_ifs <;> fun_prop).congr fun i ↦ ae_of_all P fun _ ↦ rfl
  have htuple := hY_indep.indepFun_finset t (s \ t) disjoint_sdiff_self_right hY_meas
  have hc := htuple.comp (φ := fun f : t → ℝ ↦ ∑ i : t, f i)
    (ψ := fun f : ↑(s \ t) → ℝ ↦ ∑ i : ↑(s \ t), f i) (by fun_prop) (by fun_prop)
  simp only [Function.comp_def, Finset.univ_eq_attach] at hc
  have hsum_t : (fun ω ↦ ∑ x ∈ t.attach, Y x.val ω) = fun ω ↦ ∑ i ∈ t, X i ω := by
    ext ω; rw [Finset.sum_attach t (fun i ↦ Y i ω)]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Y, hts hi]
  have hsum_sd : (fun ω ↦ ∑ x ∈ (s \ t).attach, Y x.val ω) = fun ω ↦ ∑ i ∈ s \ t, X i ω := by
    ext ω; rw [Finset.sum_attach (s \ t) (fun i ↦ Y i ω)]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Y, Finset.sdiff_subset hi]
  rw [hsum_t, hsum_sd] at hc
  have hsplit : (fun ω ↦ ∑ i ∈ s, X i ω) = fun ω ↦ (∑ i ∈ t, X i ω) + ∑ i ∈ s \ t, X i ω := by
    ext ω; rw [add_comm, Finset.sum_sdiff hts]
  rw [hsplit]
  exact hc.levyConcInterval_add_le (Finset.measurable_sum t fun i hi ↦ hX i (hts hi))
    (Finset.measurable_sum (s \ t) fun i hi ↦ hX i (Finset.sdiff_subset hi)) L

/-- **Subset-sum contraction (`AEMeasurable` form).** For a mutually independent family `X` on a
probability space and finite index sets `t ⊆ s`, summing over `s` has `levyConcInterval` at most
that of summing over `t`. -/
theorem iIndepFun.levyConcInterval_sum_subset_le₀ {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    {t s : Finset ι} (hts : t ⊆ s) (hX : ∀ i ∈ s, AEMeasurable (X i) P) (L : ℝ) :
    levyConcInterval (fun ω ↦ ∑ i ∈ s, X i ω) P L ≤
      levyConcInterval (fun ω ↦ ∑ i ∈ t, X i ω) P L := by
  classical
  let X' : ι → Ω → ℝ := fun i ↦ if hi : i ∈ s then (hX i hi).mk (X i) else X i
  have h_ae_s : ∀ i ∈ s, X i =ᵐ[P] X' i := fun i hi ↦ by simpa [X', hi] using (hX i hi).ae_eq_mk
  have h_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ by
    by_cases hi : i ∈ s <;> [exact h_ae_s i hi; simp [X', hi]]
  have hsum_ae (u : Finset ι) (hu : u ⊆ s) :
      (fun ω ↦ ∑ i ∈ u, X i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ u, X' i ω :=
    ((ae_ball_iff u.countable_toSet).mpr fun i hi ↦ h_ae_s i (hu hi)).mono
      fun _ hω ↦ Finset.sum_congr rfl hω
  rw [levyConcInterval_congr_ae (hsum_ae s Finset.Subset.rfl) L,
    levyConcInterval_congr_ae (hsum_ae t hts) L]
  exact (h_indep.congr h_ae).levyConcInterval_sum_subset_le hts
    (fun i hi ↦ by simpa [X', hi] using (hX i hi).measurable_mk) L

end LevyConcIntervalLawAndIndep

/-! ### 2. Esseen Fourier reduction and symmetrized phase increments -/

section FourierSymmetrization

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ ↦ C) (by simp) hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hC x)

private lemma one_sub_norm_charFun_sq_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
  nlinarith [norm_charFun_le_one (μ := μ) t, norm_nonneg (charFun μ t)]

/-- **Esseen Fourier bound for `levyConcInterval`.** For any measurable real random variable `W` on
a probability space `(Ω, P)` and scale `L > 0`, `levyConcInterval W P L` is bounded by `8 L / π`
times the integral of `‖charFun (P.map W) t‖` over `[-π / L, π / L]`. -/
theorem levyConcInterval_le_integral_norm_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {L : ℝ} (hL : 0 < L) :
    levyConcInterval W P L ≤
      8 * L / Real.pi * ∫ t in (-Real.pi / L)..(Real.pi / L), ‖charFun (P.map W) t‖ := by
  have hstep1 : levyConcInterval W P L ≤ levyConc W P (2 * L) := by
    rw [levyConcInterval_eq_levyConc]; exact levyConc_mono W P (by linarith)
  have h2L : 0 < 2 * L := by positivity
  have hesseen := levyConc_le_integral_charFun (P := P) hW h2L
  let g : ℝ → ℝ := fun t ↦ ‖charFun (P.map W) t‖
  have hchar_eq (θ : ℝ) :
      ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (W ω : ℂ)) ∂P‖ =
        g (2 * Real.pi * θ) := by
    dsimp [g]; rw [charFun_apply_real, integral_map hW.aemeasurable (by fun_prop)]
    exact congrArg norm (integral_congr_ae (ae_of_all P fun _ ↦
      congrArg Complex.exp (by push_cast; ring)))
  have hint_eq : (∫ θ in Set.Icc (-(2 * L)⁻¹) (2 * L)⁻¹,
        ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (W ω : ℂ)) ∂P‖) =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi / L)..(Real.pi / L), g t := by
    simp_rw [hchar_eq]; rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr h2L])]
    have hchg := intervalIntegral.integral_comp_mul_left (a := -(2 * L)⁻¹) (b := (2 * L)⁻¹)
      (c := 2 * Real.pi) g Real.two_pi_pos.ne'
    simp only [smul_eq_mul] at hchg
    rw [hchg, show 2 * Real.pi * -(2 * L)⁻¹ = -Real.pi / L by field_simp [hL.ne'],
      show 2 * Real.pi * (2 * L)⁻¹ = Real.pi / L by field_simp [hL.ne']]
  refine hstep1.trans (hesseen.trans_eq ?_); rw [hint_eq]; dsimp [g]; field_simp [Real.pi_pos.ne']

private lemma le_exp_neg_one_sub_sq_div_two {x : ℝ} : x ≤ Real.exp (-(1 - x ^ 2) / 2) := by
  have hexp2 : Real.exp (-(1 - x ^ 2) / 2) ^ 2 = Real.exp (-(1 - x ^ 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : x ^ 2 ≤ Real.exp (-(1 - x ^ 2) / 2) ^ 2 := by
    rw [hexp2]; linarith [Real.add_one_le_exp (-(1 - x ^ 2))]
  exact (abs_le_of_sq_le_sq' hsq (Real.exp_nonneg _)).2

private lemma one_sub_norm_charFun_sq_eq_integral_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) :
    1 - ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, (1 - Real.cos (t * (p.1 - p.2))) ∂(μ.prod μ) := by
  have hcexp : charFun μ t = ∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ := by
    rw [charFun_apply_real]; exact integral_congr_ae (ae_of_all μ fun _ ↦ by push_cast; rfl)
  have hint_cexp : Integrable (fun x : ℝ ↦ Complex.exp (↑(t * x) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all μ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
    rw [hcexp]; change Complex.reCLM _ = _; rw [← Complex.reCLM.integral_comp_comm hint_cexp]
    exact integral_congr_ae (ae_of_all μ fun x ↦ Complex.exp_ofReal_mul_I_re (t * x))
  have him : (charFun μ t).im = ∫ x, Real.sin (t * x) ∂μ := by
    rw [hcexp]; change Complex.imCLM _ = _; rw [← Complex.imCLM.integral_comp_comm hint_cexp]
    exact integral_congr_ae (ae_of_all μ fun x ↦ Complex.exp_ofReal_mul_I_im (t * x))
  have hint_cc : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * p.1) * Real.cos (t * p.2)) (μ.prod μ) :=
    integrable_of_bounded (by fun_prop) 1 fun _ ↦ by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hint_ss : Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * p.1) * Real.sin (t * p.2)) (μ.prod μ) :=
    integrable_of_bounded (by fun_prop) 1 fun _ ↦ by
      rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hnorm_sq : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hre, him, sq,
      ← integral_prod_mul (f := fun x ↦ Real.cos (t * x)) (g := fun y ↦ Real.cos (t * y)), sq,
      ← integral_prod_mul (f := fun x ↦ Real.sin (t * x)) (g := fun y ↦ Real.sin (t * y)),
      ← integral_add hint_cc hint_ss]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [mul_sub, Real.cos_sub])
  have hint_cos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
    integrable_of_bounded (by fun_prop) 1 fun _ ↦ Real.abs_cos_le_one _
  have h1 : (1 : ℝ) = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μ.prod μ) := by simp
  rw [hnorm_sq]; conv_lhs => rw [h1]
  rw [← integral_sub (integrable_const (1 : ℝ)) hint_cos]

/-- **Symmetrized tail-mass lower bound.** For any almost everywhere measurable `X : Ω → ℝ` on a
probability space `(Ω, P)` and scale `r : ℝ`, `(P.map X).prod (P.map X)` assigns mass at least
`1 - levyConcInterval X P r` to `{p : ℝ × ℝ | r / 2 < |p.1 - p.2|}`. -/
theorem one_sub_levyConcInterval_le_prod_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (r : ℝ) :
    1 - levyConcInterval X P r ≤
      ((P.map X).prod (P.map X)).real {p : ℝ × ℝ | r / 2 < |p.1 - p.2|} := by
  let μ : Measure ℝ := P.map X
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hcont : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2| := by fun_prop
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ r / 2}
  have hB : MeasurableSet B := (isClosed_le hcont continuous_const).measurableSet
  have hsec (y : ℝ) : μ {x : ℝ | |x - y| ≤ r / 2} ≤ ENNReal.ofReal (levyConcInterval X P r) := by
    have h1 := measureReal_abs_sub_le_levyConcInterval (id : ℝ → ℝ) μ y (r / 2)
    rw [mul_div_cancel₀ r two_ne_zero, levyConcInterval_id_map hX] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal h1
  have hprod_le : (μ.prod μ) B ≤ ENNReal.ofReal (levyConcInterval X P r) := by
    rw [Measure.prod_apply_symm hB]; exact (lintegral_mono hsec).trans_eq (by simp)
  have hreal_B : (μ.prod μ).real B ≤ levyConcInterval X P r := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal (levyConcInterval_nonneg X P r))
  have hcompl_eq : Bᶜ = {p : ℝ × ℝ | r / 2 < |p.1 - p.2|} := by ext p; simp [B, not_le]
  rw [← hcompl_eq, measureReal_compl hB, probReal_univ]; linarith

end FourierSymmetrization

/-! ### 3. Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality -/

section KolmogorovRogozinEngine

/-- Universal constant `16 * √2 * π` in the multi-scale Kolmogorov–Rogozin–Kesten–Petrov
anti-concentration inequality. -/
def kolmogorovRogozinConst : ℝ := 16 * Real.sqrt 2 * Real.pi

/-- Definitional expansion of `ProbabilityTheory.kolmogorovRogozinConst`. -/
theorem kolmogorovRogozinConst_def : kolmogorovRogozinConst = 16 * Real.sqrt 2 * Real.pi := by rfl

/-- `kolmogorovRogozinConst` is strictly positive. -/
theorem kolmogorovRogozinConst_pos : 0 < kolmogorovRogozinConst := by
  rw [kolmogorovRogozinConst_def]; positivity

private lemma two_div_pi_sq_mul_sq_le_one_sub_cos {u : ℝ} (hu : |u| ≤ Real.pi) :
    2 / Real.pi ^ 2 * u ^ 2 ≤ 1 - Real.cos u := by
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    rw [mul_div_cancel₀ u two_ne_zero] at h1; linarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hv_le : |u / 2| ≤ Real.pi / 2 := by rw [abs_le] at hu ⊢; constructor <;> linarith
  have hsin_abs : |Real.sin (u / 2)| = Real.sin |u / 2| := by
    rcases le_total 0 (u / 2) with h | h
    · have hpi : u / 2 ≤ Real.pi := by linarith [(abs_of_nonneg h) ▸ hv_le, Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi)]
    · have hpi : -(u / 2) ≤ Real.pi := by linarith [(abs_of_nonpos h) ▸ hv_le, Real.pi_pos]
      have hsin_le : Real.sin (u / 2) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hpi
        rwa [Real.sin_neg, Left.nonneg_neg_iff] at this
      rw [abs_of_nonpos h, abs_of_nonpos hsin_le, Real.sin_neg]
  have hjordan : 2 / Real.pi * |u / 2| ≤ |Real.sin (u / 2)| := by
    rw [hsin_abs]; exact Real.mul_le_sin (abs_nonneg _) hv_le
  have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
  rw [sq_abs, mul_pow, sq_abs] at hsq; rw [hcos]
  linarith [show 2 * ((2 / Real.pi) ^ 2 * (u / 2) ^ 2) = 2 / Real.pi ^ 2 * u ^ 2 by ring]

private lemma exp_neg_le_inv_one_add {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) ≤ (1 + v)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp v])

private lemma integral_inv_one_add_mul_sq_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in (-a)..a, (1 + (c * t) ^ 2)⁻¹ ≤ Real.pi / c := by
  have hchg := intervalIntegral.integral_comp_mul_left (a := -a) (b := a) (c := c)
    (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) hc.ne'
  simp only [smul_eq_mul, mul_neg] at hchg
  rw [hchg, integral_inv_one_add_sq, Real.arctan_neg, sub_neg_eq_add, ← two_mul]
  have harctan : 2 * Real.arctan (c * a) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (c * a)]
  exact (mul_le_mul_of_nonneg_left harctan (inv_nonneg.mpr hc.le)).trans_eq (by ring)

private lemma integrable_one_sub_cos_prod {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ 1 - Real.cos (t * (p.1 - p.2))) ν :=
  integrable_of_bounded (by fun_prop) 2 fun p ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (t * (p.1 - p.2))]

private lemma intervalIntegrable_exp_psi (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 ≤ c) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / c)) volume a b :=
  intervalIntegrable_of_bounded (by fun_prop) 1 (fun t ↦ by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (one_sub_norm_charFun_sq_nonneg μ t)) hc)) a b

private lemma intervalIntegral_exp_psi_case_short {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L r q D : ℝ} (hL : 0 < L) (hr : 0 < r) (hq : 0 < q) (hD : 0 < D)
    (hA₁ : q / 2 ≤ (μ.prod μ).real {p : ℝ × ℝ | r / 2 < |p.1 - p.2| ∧ |p.1 - p.2| ≤ L}) :
    ∫ t in (-Real.pi / L)..(Real.pi / L),
        Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * (r ^ 2 * q / D))) ≤
      2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  have hcont_diff : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2| := by fun_prop
  let A₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | r / 2 < |p.1 - p.2| ∧ |p.1 - p.2| ≤ L}
  have hA₁_meas : MeasurableSet A₁ := (isOpen_lt continuous_const hcont_diff).measurableSet.inter
    (isClosed_le hcont_diff continuous_const).measurableSet
  set α : ℝ := r ^ 2 * q / D; have hα : 0 < α := by positivity
  set c : ℝ := Real.sqrt D / (2 * Real.sqrt 2 * Real.pi); have hc : 0 < c := by positivity
  have hpt : ∀ t ∈ Set.Icc (-Real.pi / L) (Real.pi / L),
      Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α)) ≤ (1 + (c * t) ^ 2)⁻¹ := by
    intro t ht
    have htabs : |t| ≤ Real.pi / L := abs_le.mpr
      ⟨by linarith [ht.1, show -Real.pi / L = -(Real.pi / L) by ring], ht.2⟩
    have hint := integrable_one_sub_cos_prod (ν := ν) t
    have hpsi_ge : r ^ 2 * q * t ^ 2 / (4 * Real.pi ^ 2) ≤ 1 - ‖charFun μ t‖ ^ 2 := by
      rw [one_sub_norm_charFun_sq_eq_integral_prod μ t]
      have h1 : ∫ _ in A₁, (t ^ 2 * r ^ 2 / (2 * Real.pi ^ 2)) ∂ν ≤
          ∫ p in A₁, (1 - Real.cos (t * (p.1 - p.2))) ∂ν := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν A₁))
          hint.integrableOn hA₁_meas fun p hp ↦ ?_
        have hu : |t * (p.1 - p.2)| ≤ Real.pi := by
          rw [abs_mul]; exact (mul_le_mul htabs hp.2 (abs_nonneg _) (by positivity)).trans_eq
            (div_mul_cancel₀ Real.pi hL.ne')
        have hdiff_sq : (r / 2) ^ 2 ≤ (p.1 - p.2) ^ 2 := by
          rw [← sq_abs (p.1 - p.2)]; exact pow_le_pow_left₀ (by positivity) hp.1.le 2
        have hmul_sq : t ^ 2 * r ^ 2 / (2 * Real.pi ^ 2) ≤
            2 / Real.pi ^ 2 * (t * (p.1 - p.2)) ^ 2 := by
          calc t ^ 2 * r ^ 2 / (2 * Real.pi ^ 2)
              = 2 / Real.pi ^ 2 * (t ^ 2 * (r / 2) ^ 2) := by ring
            _ ≤ 2 / Real.pi ^ 2 * (t ^ 2 * (p.1 - p.2) ^ 2) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg t)) (by positivity)
            _ = 2 / Real.pi ^ 2 * (t * (p.1 - p.2)) ^ 2 := by ring
        exact hmul_sq.trans (two_div_pi_sq_mul_sq_le_one_sub_cos hu)
      rw [setIntegral_const] at h1
      have h2 := setIntegral_le_integral hint
        (ae_of_all ν fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)) (s := A₁)
      have h3 : r ^ 2 * q * t ^ 2 / (4 * Real.pi ^ 2) ≤
          ν.real A₁ * (t ^ 2 * r ^ 2 / (2 * Real.pi ^ 2)) :=
        (by ring : r ^ 2 * q * t ^ 2 / (4 * Real.pi ^ 2) =
          (q / 2) * (t ^ 2 * r ^ 2 / (2 * Real.pi ^ 2))).trans_le
          (mul_le_mul_of_nonneg_right hA₁ (by positivity))
      exact h3.trans (h1.trans h2)
    have hdiv : (c * t) ^ 2 ≤ (1 - ‖charFun μ t‖ ^ 2) / (2 * α) := by
      have hc2 : (c * t) ^ 2 = (r ^ 2 * q * t ^ 2 / (4 * Real.pi ^ 2)) / (2 * α) := by
        dsimp [c, α]; field_simp [Real.pi_pos.ne', hr.ne', hq.ne', hD.ne']
        rw [Real.sq_sqrt hD.le, Real.sq_sqrt zero_le_two]; ring
      exact hc2 ▸ div_le_div_of_nonneg_right hpsi_ge (by positivity)
    calc Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α))
        = Real.exp (-((1 - ‖charFun μ t‖ ^ 2) / (2 * α))) := by congr 1; ring
      _ ≤ Real.exp (-(c * t) ^ 2) := Real.exp_le_exp.mpr (neg_le_neg hdiv)
      _ ≤ (1 + (c * t) ^ 2)⁻¹ := exp_neg_le_inv_one_add (sq_nonneg _)
  have hab : -Real.pi / L ≤ Real.pi / L := by rw [neg_div]; linarith [div_pos Real.pi_pos hL]
  have hint_rhs : IntervalIntegrable (fun t ↦ (1 + (c * t) ^ 2)⁻¹) volume
      (-Real.pi / L) (Real.pi / L) :=
    Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity) _ _
  refine (intervalIntegral.integral_mono_on hab
    (intervalIntegrable_exp_psi μ (by positivity) _ _) hint_rhs hpt).trans ?_
  rw [show -Real.pi / L = -(Real.pi / L) by ring]
  refine (integral_inv_one_add_mul_sq_le (Real.pi / L) hc).trans_eq ?_
  dsimp [c]; field_simp [(Real.sqrt_pos.mpr hD).ne', Real.pi_pos.ne']

private lemma intervalIntegral_periodic_exp_one_sub_cos_le {L D Δ : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hΔ : L < Δ) :
    ∫ t in (-Real.pi / L)..(Real.pi / L),
        Real.exp (-(D / (4 * L ^ 2)) * (1 - Real.cos (Δ * t))) ≤
      2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
  have hΔ_pos : 0 < Δ := hL.trans hΔ
  set κ : ℝ := D / (4 * L ^ 2); have hκ : 0 < κ := by positivity
  let h : ℝ → ℝ := fun u ↦ Real.exp (-κ * (1 - Real.cos u))
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hh_per : Function.Periodic h (2 * Real.pi) := fun u ↦ by dsimp [h]; rw [Real.cos_add_two_pi]
  have hchg := intervalIntegral.integral_comp_mul_left (a := -Real.pi / L) (b := Real.pi / L)
    (c := Δ) h hΔ_pos.ne'
  simp only [smul_eq_mul] at hchg
  rw [show Δ * (-Real.pi / L) = -(Δ / L * Real.pi) by ring,
    show Δ * (Real.pi / L) = Δ / L * Real.pi by ring] at hchg
  let N : ℕ := ⌊Δ / L⌋₊ + 1
  have hN_ge : Δ / L ≤ (N : ℝ) := by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hN_le : (N : ℝ) ≤ 2 * (Δ / L) := by
    have h1 : 1 < Δ / L := (one_lt_div hL).mpr hΔ
    have hfl : (⌊Δ / L⌋₊ : ℝ) ≤ Δ / L := Nat.floor_le (by positivity)
    dsimp [N]; push_cast; linarith
  have hΔL_pos : 0 < Δ / L * Real.pi := by positivity
  have hext : ∫ u in (-(Δ / L * Real.pi))..(Δ / L * Real.pi), h u ≤
      ∫ u in (-(N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), h u :=
    intervalIntegral.integral_mono_interval (by nlinarith [Real.pi_pos]) (by linarith)
      (by nlinarith [Real.pi_pos]) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (hh_cont.intervalIntegrable _ _)
  have hper_eq : ∫ u in (-(N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), h u =
      (N : ℝ) * ∫ u in (-Real.pi)..Real.pi, h u := by
    have hend : (N : ℝ) * Real.pi = -(N : ℝ) * Real.pi + (N : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul, Int.cast_natCast]; ring
    rw [hend, hh_per.intervalIntegral_add_zsmul_eq (N : ℤ) (-(N : ℝ) * Real.pi)
      (fun a b ↦ hh_cont.intervalIntegrable a b), zsmul_eq_mul, Int.cast_natCast,
      hh_per.intervalIntegral_add_eq (-(N : ℝ) * Real.pi) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set c₂ : ℝ := Real.sqrt D / (Real.sqrt 2 * Real.pi * L); have hc₂ : 0 < c₂ := by positivity
  have hone_period : ∫ u in (-Real.pi)..Real.pi, h u ≤
      Real.sqrt 2 * Real.pi ^ 2 * L / Real.sqrt D := by
    have hpt : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, h u ≤ (1 + (c₂ * u) ^ 2)⁻¹ := by
      intro u hu
      have hcos_lb := two_div_pi_sq_mul_sq_le_one_sub_cos (abs_le.mpr hu)
      have hc₂_sq : (c₂ * u) ^ 2 = κ * (2 / Real.pi ^ 2 * u ^ 2) := by
        dsimp [c₂, κ]; field_simp [Real.pi_pos.ne', hL.ne']
        rw [Real.sq_sqrt hD.le, Real.sq_sqrt zero_le_two]; ring
      have hle : (c₂ * u) ^ 2 ≤ κ * (1 - Real.cos u) :=
        hc₂_sq ▸ mul_le_mul_of_nonneg_left hcos_lb hκ.le
      dsimp [h]
      calc Real.exp (-κ * (1 - Real.cos u))
          = Real.exp (-(κ * (1 - Real.cos u))) := by congr 1; ring
        _ ≤ Real.exp (-(c₂ * u) ^ 2) := Real.exp_le_exp.mpr (neg_le_neg hle)
        _ ≤ (1 + (c₂ * u) ^ 2)⁻¹ := exp_neg_le_inv_one_add (sq_nonneg _)
    have hint_rhs : IntervalIntegrable (fun u ↦ (1 + (c₂ * u) ^ 2)⁻¹) volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity) _ _
    refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hh_cont.intervalIntegrable _ _) hint_rhs hpt).trans ?_
    refine (integral_inv_one_add_mul_sq_le Real.pi hc₂).trans_eq ?_
    dsimp [c₂]; field_simp [(Real.sqrt_pos.mpr hD).ne', Real.pi_pos.ne', hL.ne']
  have hI_nonneg : 0 ≤ ∫ u in (-Real.pi)..Real.pi, h u :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ Real.exp_nonneg _
  have hratio : Δ⁻¹ * (N : ℝ) ≤ 2 / L :=
    (mul_le_mul_of_nonneg_left hN_le (inv_nonneg.mpr hΔ_pos.le)).trans_eq
      (by field_simp [hΔ_pos.ne'])
  change ∫ t in (-Real.pi / L)..(Real.pi / L), h (Δ * t) ≤ _; rw [hchg]
  calc Δ⁻¹ * ∫ u in (-(Δ / L * Real.pi))..(Δ / L * Real.pi), h u
      ≤ Δ⁻¹ * ((N : ℝ) * ∫ u in (-Real.pi)..Real.pi, h u) :=
        mul_le_mul_of_nonneg_left (hext.trans_eq hper_eq) (inv_nonneg.mpr hΔ_pos.le)
    _ = (Δ⁻¹ * (N : ℝ)) * ∫ u in (-Real.pi)..Real.pi, h u := by ring
    _ ≤ (2 / L) * (Real.sqrt 2 * Real.pi ^ 2 * L / Real.sqrt D) :=
        mul_le_mul hratio hone_period hI_nonneg (by positivity)
    _ = 2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by field_simp [hL.ne']

private lemma intervalIntegral_exp_psi_case_long {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L r q D : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ L) (hq : 0 < q) (hD : 0 < D)
    (hA₂ : q / 2 ≤ (μ.prod μ).real {p : ℝ × ℝ | L < |p.1 - p.2|}) :
    ∫ t in (-Real.pi / L)..(Real.pi / L),
        Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * (r ^ 2 * q / D))) ≤
      2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  have hcont_diff : Continuous fun p : ℝ × ℝ ↦ |p.1 - p.2| := by fun_prop
  let A₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | L < |p.1 - p.2|}
  have hA₂_meas : MeasurableSet A₂ := (isOpen_lt continuous_const hcont_diff).measurableSet
  set m₂ : ℝ := ν.real A₂; have hm₂ : 0 < m₂ := lt_of_lt_of_le (half_pos hq) hA₂
  have hνA₂_ne_zero : ν A₂ ≠ 0 := fun h0 ↦ by simp [m₂, measureReal_def, h0] at hm₂
  let ν₂ : Measure (ℝ × ℝ) := (ν A₂)⁻¹ • ν.restrict A₂
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    ⟨by simp [ν₂, ENNReal.inv_mul_cancel hνA₂_ne_zero (measure_ne_top ν A₂)]⟩
  set α : ℝ := r ^ 2 * q / D; have hα : 0 < α := by positivity
  set κ : ℝ := D / (4 * L ^ 2); have hκ : 0 < κ := by positivity
  have h2α_le : 2 * α ≤ m₂ / κ := by
    have hr2 : r ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hr.le hrL 2
    have hnum : 2 * (r ^ 2 * q) ≤ 4 * L ^ 2 * m₂ := by nlinarith
    dsimp [α, κ]
    calc 2 * (r ^ 2 * q / D) = (2 * (r ^ 2 * q)) / D := by ring
      _ ≤ (4 * L ^ 2 * m₂) / D := div_le_div_of_nonneg_right hnum hD.le
      _ = m₂ / (D / (4 * L ^ 2)) := by field_simp [hL.ne', hD.ne']
  let K : ℝ → ℝ × ℝ → ℝ := fun t p ↦ Real.exp (-κ * (1 - Real.cos (t * (p.1 - p.2))))
  have hjensen : ∀ t : ℝ, Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α)) ≤ ∫ p, K t p ∂ν₂ := by
    intro t
    have hpsi_ge : ∫ p in A₂, (1 - Real.cos (t * (p.1 - p.2))) ∂ν ≤ 1 - ‖charFun μ t‖ ^ 2 := by
      rw [one_sub_norm_charFun_sq_eq_integral_prod μ t]
      exact setIntegral_le_integral (integrable_one_sub_cos_prod t)
        (ae_of_all ν fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _))
    have hset_nonneg : 0 ≤ ∫ p in A₂, (1 - Real.cos (t * (p.1 - p.2))) ∂ν :=
      integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
    have hν₂_int_eq : ∫ p, (1 - Real.cos (t * (p.1 - p.2))) ∂ν₂ =
        m₂⁻¹ * ∫ p in A₂, (1 - Real.cos (t * (p.1 - p.2))) ∂ν := by
      dsimp [ν₂, m₂]; rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hquot : κ * ∫ p, (1 - Real.cos (t * (p.1 - p.2))) ∂ν₂ ≤
        (1 - ‖charFun μ t‖ ^ 2) / (2 * α) := by
      rw [hν₂_int_eq, show κ * (m₂⁻¹ * ∫ p in A₂, (1 - Real.cos (t * (p.1 - p.2))) ∂ν) =
          (∫ p in A₂, (1 - Real.cos (t * (p.1 - p.2))) ∂ν) / (m₂ / κ) by
        field_simp [hm₂.ne', hκ.ne']]
      exact (div_le_div_of_nonneg_left hset_nonneg (by positivity) h2α_le).trans
        (div_le_div_of_nonneg_right hpsi_ge (by positivity))
    have hexp_le : Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α)) ≤
        Real.exp (-κ * ∫ p, (1 - Real.cos (t * (p.1 - p.2))) ∂ν₂) := by
      rw [show -(1 - ‖charFun μ t‖ ^ 2) / (2 * α) = -((1 - ‖charFun μ t‖ ^ 2) / (2 * α)) by ring,
        show -κ * ∫ p, (1 - Real.cos (t * (p.1 - p.2))) ∂ν₂ =
          -(κ * ∫ p, (1 - Real.cos (t * (p.1 - p.2))) ∂ν₂) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hquot)
    have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (-κ * u)) :=
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-κ))
    have hg_int : Integrable (K t) ν₂ :=
      integrable_of_bounded (by dsimp [K]; fun_prop) 1 fun _ ↦ by
        dsimp [K]; rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr (Real.cos_le_one _)))
    exact hexp_le.trans (hconv.map_integral_le (Continuous.continuousOn (by fun_prop))
      isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) (integrable_one_sub_cos_prod t) hg_int)
  let a : ℝ := Real.pi / L; have ha : -a ≤ a := by dsimp [a]; linarith [div_pos Real.pi_pos hL]
  let μ_t : Measure ℝ := volume.restrict (Set.Ioc (-a) a)
  have : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hK_int : Integrable (uncurry K) (μ_t.prod ν₂) :=
    integrable_of_bounded (by dsimp [uncurry, K]; fun_prop) 1 fun _ ↦ by
      dsimp [uncurry, K]; rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr (Real.cos_le_one _)))
  have hint_lhs : Integrable (fun t ↦ Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α))) μ_t :=
    (intervalIntegrable_exp_psi μ (by positivity) (-a) a).1
  have hstep1 : (∫ t in (-a)..a, Real.exp (-(1 - ‖charFun μ t‖ ^ 2) / (2 * α))) ≤
      ∫ p, (∫ t in (-a)..a, K t p) ∂ν₂ := by
    simp_rw [intervalIntegral.integral_of_le ha]
    exact (integral_mono hint_lhs hK_int.integral_prod_left hjensen).trans_eq
      (integral_integral_swap hK_int)
  have hae_A₂ : ∀ᵐ p ∂ν₂, p ∈ A₂ := by
    rw [ae_iff]; change ν₂ A₂ᶜ = 0; simp [ν₂, Measure.restrict_apply hA₂_meas.compl]
  have hinner_ae : ∀ᵐ p ∂ν₂,
      (∫ t in (-a)..a, K t p) ≤ 2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
    filter_upwards [hae_A₂] with p hp
    have hcos_abs (t : ℝ) : Real.cos (t * (p.1 - p.2)) = Real.cos (|p.1 - p.2| * t) := by
      rcases le_total 0 (p.1 - p.2) with h | h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_nonpos h, show -((p.1 - p.2)) * t = -(t * (p.1 - p.2)) by ring, Real.cos_neg]
    have hcongr : (fun t ↦ K t p) =
        fun t ↦ Real.exp (-(D / (4 * L ^ 2)) * (1 - Real.cos (|p.1 - p.2| * t))) := by
      ext t; dsimp [K, κ]; rw [hcos_abs]
    rw [hcongr]; simpa [a, neg_div] using intervalIntegral_periodic_exp_one_sub_cos_le hL hD hp
  have hint_inner : Integrable (fun p ↦ ∫ t in (-a)..a, K t p) ν₂ := by
    simp_rw [intervalIntegral.integral_of_le ha]; exact hK_int.integral_prod_right
  have hstep2 : ∫ p, (∫ t in (-a)..a, K t p) ∂ν₂ ≤ 2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D :=
    (integral_mono_ae hint_inner (integrable_const _) hinner_ae).trans_eq (by simp)
  simpa [a, neg_div] using hstep1.trans hstep2

end KolmogorovRogozinEngine

section KolmogorovRogozinTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (multiplicative `Finset` form).**
For mutually independent measurable real random variables `(X j)_{j ∈ s}` on `(Ω, P)`, global scale
`L > 0`, and local scales `0 < l j ≤ L` (`j ∈ s`), unconditionally
`levyConcInterval (∑ j ∈ s, X j) P L * √(∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j)))`
is bounded by `kolmogorovRogozinConst * L`. -/
theorem iIndepFun.levyConcInterval_sum_mul_sqrt_le [IsProbabilityMeasure P] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι) (hX : ∀ j ∈ s, Measurable (X j))
    {L : ℝ} (hL : 0 < L) {l : ι → ℝ} (hl : ∀ j ∈ s, 0 < l j ∧ l j ≤ L) :
    levyConcInterval (fun ω ↦ ∑ j ∈ s, X j ω) P L *
        Real.sqrt (∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ≤
      kolmogorovRogozinConst * L := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ j ∈ s, X j ω
  have hW_meas : Measurable W := Finset.measurable_sum s hX
  let q : ι → ℝ := fun j ↦ 1 - levyConcInterval (X j) P (l j)
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ sub_nonneg.mpr (levyConcInterval_le_one (X j) P (l j))
  set D : ℝ := ∑ j ∈ s, l j ^ 2 * q j
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hq_nonneg j)
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
  · rw [← hD0, Real.sqrt_zero, mul_zero]; exact mul_nonneg kolmogorovRogozinConst_pos.le hL.le
  · let μ : ι → Measure ℝ := fun j ↦ P.map (X j)
    let ψ : ι → ℝ → ℝ := fun j t ↦ 1 - ‖charFun (μ j) t‖ ^ 2
    let sPos : Finset ι := s.filter fun j ↦ 0 < q j
    have hsPos_sub : sPos ⊆ s := Finset.filter_subset _ s
    have hD_eq : ∑ j ∈ sPos, l j ^ 2 * q j = D := by
      refine Finset.sum_subset hsPos_sub fun j hj hnot ↦ ?_
      simp only [sPos, Finset.mem_filter, hj, true_and, not_lt] at hnot
      simp [le_antisymm hnot (hq_nonneg j)]
    let α : ι → ℝ := fun j ↦ l j ^ 2 * q j / D
    have hα_pos : ∀ j ∈ sPos, 0 < α j := fun j hj ↦ by
      have hj_mem := Finset.mem_filter.mp hj
      exact div_pos (mul_pos (sq_pos_of_pos (hl j hj_mem.1).1) hj_mem.2) hD_pos
    have hα_sum : ∑ j ∈ sPos, α j = 1 := by
      dsimp [α]; rw [← Finset.sum_div, hD_eq, div_self hD_pos.ne']
    have hchar_prod : ∀ t : ℝ, charFun (P.map W) t = ∏ j ∈ s, charFun (μ j) t := by
      have hfn := (h_indep.restrict s).charFun_map_fun_finsetSum_eq_prod
        (fun j hj ↦ (hX j hj).aemeasurable)
      intro t; simpa [W, μ, Finset.prod_apply] using congr_fun hfn t
    have hψ_nonneg : ∀ j ∈ s, ∀ t : ℝ, 0 ≤ ψ j t := fun j hj t ↦ by
      have : IsProbabilityMeasure (μ j) :=
        (Measure.isProbabilityMeasure_map_iff (hX j hj).aemeasurable).mpr inferInstance
      exact one_sub_norm_charFun_sq_nonneg (μ j) t
    have hmod_le : ∀ t : ℝ, ‖charFun (P.map W) t‖ ≤
        ∑ j ∈ sPos, α j * Real.exp (-ψ j t / (2 * α j)) := by
      intro t; rw [hchar_prod t, norm_prod]
      have hprod_le : ∏ j ∈ s, ‖charFun (μ j) t‖ ≤ ∏ j ∈ s, Real.exp (-ψ j t / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ by
          simpa [ψ, neg_div] using le_exp_neg_one_sub_sq_div_two
      rw [← Real.exp_sum] at hprod_le
      have hsum_psi : ∑ j ∈ sPos, ψ j t ≤ ∑ j ∈ s, ψ j t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsPos_sub fun j hj _ ↦ hψ_nonneg j hj t
      have hexp_sPos : Real.exp (∑ j ∈ s, -ψ j t / 2) ≤
          Real.exp (∑ j ∈ sPos, α j * (-ψ j t / (2 * α j))) := by
        refine Real.exp_le_exp.mpr ?_
        have hlhs : (∑ j ∈ s, -ψ j t / 2) = -(1 / 2) * ∑ j ∈ s, ψ j t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hrhs : (∑ j ∈ sPos, α j * (-ψ j t / (2 * α j))) = -(1 / 2) * ∑ j ∈ sPos, ψ j t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by field_simp [(hα_pos j hj).ne']
        rw [hlhs, hrhs]; linarith
      have hconv := convexOn_exp.map_sum_le (t := sPos) (w := α) (p := fun j ↦ -ψ j t / (2 * α j))
        (fun j hj ↦ (hα_pos j hj).le) hα_sum (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul] at hconv; exact hprod_le.trans (hexp_sPos.trans hconv)
    have hint_term : ∀ j ∈ sPos, IntervalIntegrable
        (fun t ↦ α j * Real.exp (-ψ j t / (2 * α j))) volume (-Real.pi / L) (Real.pi / L) := by
      intro j hj
      have : IsProbabilityMeasure (μ j) :=
        (Measure.isProbabilityMeasure_map_iff (hX j (hsPos_sub hj)).aemeasurable).mpr inferInstance
      exact (intervalIntegrable_exp_psi (μ j) (by positivity [hα_pos j hj]) _ _).const_mul (α j)
    have hint_W : IntervalIntegrable (fun t ↦ ‖charFun (P.map W) t‖) volume
        (-Real.pi / L) (Real.pi / L) := by
      have : IsProbabilityMeasure (P.map W) :=
        (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
      exact intervalIntegrable_charFun.norm
    have hab : -Real.pi / L ≤ Real.pi / L := by rw [neg_div]; linarith [div_pos Real.pi_pos hL]
    have hint_sum : IntervalIntegrable
        (fun t ↦ ∑ j ∈ sPos, α j * Real.exp (-ψ j t / (2 * α j))) volume
        (-Real.pi / L) (Real.pi / L) := by
      have hfn : (fun t ↦ ∑ j ∈ sPos, α j * Real.exp (-ψ j t / (2 * α j))) =
          ∑ j ∈ sPos, fun t ↦ α j * Real.exp (-ψ j t / (2 * α j)) := by ext t; simp
      rw [hfn]; exact IntervalIntegrable.sum sPos hint_term
    have hint_le : (∫ t in (-Real.pi / L)..(Real.pi / L), ‖charFun (P.map W) t‖) ≤
        ∑ j ∈ sPos, α j * ∫ t in (-Real.pi / L)..(Real.pi / L),
          Real.exp (-ψ j t / (2 * α j)) := by
      refine (intervalIntegral.integral_mono_on hab hint_W hint_sum fun t _ ↦ hmod_le t).trans_eq ?_
      rw [intervalIntegral.integral_finsetSum hint_term]
      exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    have hterm_le : ∀ j ∈ sPos, (∫ t in (-Real.pi / L)..(Real.pi / L),
        Real.exp (-ψ j t / (2 * α j))) ≤ 2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
      intro j hj; obtain ⟨hj_s, hqj_pos⟩ := Finset.mem_filter.mp hj
      have hlj := hl j hj_s
      have : IsProbabilityMeasure (μ j) :=
        (Measure.isProbabilityMeasure_map_iff (hX j hj_s).aemeasurable).mpr inferInstance
      let νj : Measure (ℝ × ℝ) := (μ j).prod (μ j)
      let A₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | l j / 2 < |p.1 - p.2| ∧ |p.1 - p.2| ≤ L}
      let A₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | L < |p.1 - p.2|}
      have htail :=
        one_sub_levyConcInterval_le_prod_measureReal_gt (P := P) (hX j hj_s).aemeasurable (l j)
      have hsub : {p : ℝ × ℝ | l j / 2 < |p.1 - p.2|} ⊆ A₁ ∪ A₂ := fun p hp ↦
        (le_or_gt |p.1 - p.2| L).imp (fun h ↦ ⟨hp, h⟩) id
      have hsum_A : q j ≤ νj.real A₁ + νj.real A₂ :=
        htail.trans ((measureReal_mono hsub).trans (measureReal_union_le A₁ A₂))
      rcases le_total (q j / 2) (νj.real A₁) with hA₁ | hA₁_lt
      · exact intervalIntegral_exp_psi_case_short hL hlj.1 hqj_pos hD_pos hA₁
      · exact intervalIntegral_exp_psi_case_long hL hlj.1 hlj.2 hqj_pos hD_pos (by linarith)
    have htotal_int : (∫ t in (-Real.pi / L)..(Real.pi / L), ‖charFun (P.map W) t‖) ≤
        2 * Real.sqrt 2 * Real.pi ^ 2 / Real.sqrt D := by
      refine hint_le.trans ((Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hterm_le j hj) (hα_pos j hj).le).trans_eq ?_)
      rw [← Finset.sum_mul, hα_sum, one_mul]
    have hdiv_bound : levyConcInterval W P L ≤ kolmogorovRogozinConst * L / Real.sqrt D := by
      refine (levyConcInterval_le_integral_norm_charFun hW_meas hL).trans ?_
      refine (mul_le_mul_of_nonneg_left htotal_int (by positivity)).trans_eq ?_
      rw [kolmogorovRogozinConst_def]
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne']; ring
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hD_pos)).mp hdiv_bound

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (negative-half-power `Finset`
form).** Whenever `0 < ∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))`,
`levyConcInterval (∑ j ∈ s, X j) P L` is bounded by `kolmogorovRogozinConst * L` times that
dispersion to the power `-(1 / 2)`. -/
theorem iIndepFun.levyConcInterval_sum_le_rpow_neg_half [IsProbabilityMeasure P] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι) (hX : ∀ j ∈ s, Measurable (X j))
    {L : ℝ} (hL : 0 < L) {l : ι → ℝ} (hl : ∀ j ∈ s, 0 < l j ∧ l j ≤ L)
    (hpos : 0 < ∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) :
    levyConcInterval (fun ω ↦ ∑ j ∈ s, X j ω) P L ≤ kolmogorovRogozinConst * L *
      (∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ^ (-(1 / 2 : ℝ)) := by
  have hmul := h_indep.levyConcInterval_sum_mul_sqrt_le s hX hL hl
  refine ((le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr hmul).trans_eq ?_
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (multiplicative `Fintype` form).** -/
theorem iIndepFun.levyConcInterval_fintype_sum_mul_sqrt_le [IsProbabilityMeasure P] {ι : Type*}
    [Fintype ι] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ j, Measurable (X j)) {L : ℝ}
    (hL : 0 < L) {l : ι → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ L) :
    levyConcInterval (fun ω ↦ ∑ j, X j ω) P L *
      Real.sqrt (∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ≤
        kolmogorovRogozinConst * L :=
  h_indep.levyConcInterval_sum_mul_sqrt_le Finset.univ (fun j _ ↦ hX j) hL (fun j _ ↦ hl j)

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (negative-half-power `Fintype`
form).** -/
theorem iIndepFun.levyConcInterval_fintype_sum_le_rpow_neg_half [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ j, Measurable (X j))
    {L : ℝ} (hL : 0 < L) {l : ι → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ L)
    (hpos : 0 < ∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) :
    levyConcInterval (fun ω ↦ ∑ j, X j ω) P L ≤ kolmogorovRogozinConst * L *
      (∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ^ (-(1 / 2 : ℝ)) :=
  h_indep.levyConcInterval_sum_le_rpow_neg_half Finset.univ (fun j _ ↦ hX j) hL
    (fun j _ ↦ hl j) hpos

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (multiplicative `Fin M` form).** -/
theorem iIndepFun.levyConcInterval_fin_sum_mul_sqrt_le [IsProbabilityMeasure P] {M : ℕ}
    {X : Fin M → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ j, Measurable (X j)) {L : ℝ} (hL : 0 < L)
    {l : Fin M → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ L) :
    levyConcInterval (fun ω ↦ ∑ j, X j ω) P L *
      Real.sqrt (∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ≤
        kolmogorovRogozinConst * L :=
  h_indep.levyConcInterval_fintype_sum_mul_sqrt_le hX hL hl

/-- **Multi-scale Kolmogorov–Rogozin–Kesten–Petrov inequality (negative-half-power `Fin M`
form).** -/
theorem iIndepFun.levyConcInterval_fin_sum_le_rpow_neg_half [IsProbabilityMeasure P] {M : ℕ}
    {X : Fin M → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ j, Measurable (X j)) {L : ℝ} (hL : 0 < L)
    {l : Fin M → ℝ} (hl : ∀ j, 0 < l j ∧ l j ≤ L)
    (hpos : 0 < ∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) :
    levyConcInterval (fun ω ↦ ∑ j, X j ω) P L ≤ kolmogorovRogozinConst * L *
      (∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ^ (-(1 / 2 : ℝ)) :=
  h_indep.levyConcInterval_fintype_sum_le_rpow_neg_half hX hL hl hpos

/-- **Single-scale Kolmogorov–Rogozin inequality (multiplicative form).** Setting every local scale
equal to `L > 0` cancels `L`, yielding unconditionally
`levyConcInterval (∑ j ∈ s, X j) P L * √(∑ j ∈ s, (1 - levyConcInterval (X j) P L)) ≤
kolmogorovRogozinConst`. -/
theorem iIndepFun.levyConcInterval_sum_mul_sqrt_one_sub_le [IsProbabilityMeasure P] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι) (hX : ∀ j ∈ s, Measurable (X j))
    {L : ℝ} (hL : 0 < L) : levyConcInterval (fun ω ↦ ∑ j ∈ s, X j ω) P L *
      Real.sqrt (∑ j ∈ s, (1 - levyConcInterval (X j) P L)) ≤ kolmogorovRogozinConst := by
  have hmul := h_indep.levyConcInterval_sum_mul_sqrt_le s hX hL (l := fun _ ↦ L)
    (fun _ _ ↦ ⟨hL, le_rfl⟩)
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le] at hmul
  exact le_of_mul_le_mul_right (by linarith) hL

/-- **Single-scale Kolmogorov–Rogozin inequality (negative-half-power form).** When `L > 0` and
`0 < ∑ j ∈ s, (1 - levyConcInterval (X j) P L)`, `levyConcInterval (∑ j ∈ s, X j) P L` is bounded
by `kolmogorovRogozinConst * (∑ j ∈ s, (1 - levyConcInterval (X j) P L)) ^ (-(1 / 2))`. -/
theorem iIndepFun.levyConcInterval_sum_le_one_sub_rpow_neg_half [IsProbabilityMeasure P]
    {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ j ∈ s, Measurable (X j)) {L : ℝ} (hL : 0 < L)
    (hpos : 0 < ∑ j ∈ s, (1 - levyConcInterval (X j) P L)) :
    levyConcInterval (fun ω ↦ ∑ j ∈ s, X j ω) P L ≤
      kolmogorovRogozinConst * (∑ j ∈ s, (1 - levyConcInterval (X j) P L)) ^ (-(1 / 2 : ℝ)) := by
  have hmul := h_indep.levyConcInterval_sum_mul_sqrt_one_sub_le s hX hL
  refine ((le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr hmul).trans_eq ?_
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]

end KolmogorovRogozinTheorems

section KolmogorovRogozinExistential

universe u v in
/-- **Existential universal-constant Kolmogorov–Rogozin–Kesten–Petrov theorem (universe-polymorphic
`Finset` form).** There exists an absolute constant `A > 0` uniformly bounding
`levyConcInterval (∑ j ∈ s, X j) P L` across all probability spaces, index types, mutually
independent families, and scales `0 < l j ≤ L` with positive dispersion. -/
theorem exists_kolmogorov_rogozin_petrov :
    ∃ A > 0, ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ),
      iIndepFun X P → (∀ j ∈ s, Measurable (X j)) → ∀ {L : ℝ}, 0 < L →
      ∀ (l : ι → ℝ), (∀ j ∈ s, 0 < l j ∧ l j ≤ L) →
      0 < ∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j)) →
      levyConcInterval (fun ω ↦ ∑ j ∈ s, X j ω) P L ≤
        A * L * (∑ j ∈ s, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨kolmogorovRogozinConst, kolmogorovRogozinConst_pos, ?_⟩
  intro Ω ι _ P _ s X h_indep hX L hL l hl hpos
  exact h_indep.levyConcInterval_sum_le_rpow_neg_half s hX hL hl hpos

universe u in
/-- **Existential universal-constant Kolmogorov–Rogozin–Kesten–Petrov theorem (`Fin M` form).**
There exists an absolute constant `A > 0` uniformly bounding `levyConcInterval (∑ j, X j) P L` for
every probability space `(Ω, P)`, `M : ℕ`, mutually independent `X : Fin M → Ω → ℝ`, `L > 0`, and
scales `0 < l j ≤ L` with positive dispersion. -/
theorem exists_kolmogorov_rogozin_petrov_fin :
    ∃ A > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : ℕ) (X : Fin M → Ω → ℝ),
      iIndepFun X P → (∀ j, Measurable (X j)) → ∀ {L : ℝ}, 0 < L →
      ∀ (l : Fin M → ℝ), (∀ j, 0 < l j ∧ l j ≤ L) →
      0 < ∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j)) →
      levyConcInterval (fun ω ↦ ∑ j, X j ω) P L ≤
        A * L * (∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨kolmogorovRogozinConst, kolmogorovRogozinConst_pos, ?_⟩
  intro Ω _ P _ M X h_indep hX L hL l hl hpos
  exact h_indep.levyConcInterval_fin_sum_le_rpow_neg_half hX hL hl hpos

end KolmogorovRogozinExistential

/-! ### 4. Intended-domain non-vacuity and zero-dispersion sharpness witnesses -/

section Witnesses

private lemma iIndepFun_fin2_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 2 → Ω → ℝ} (h : IndepFun (X 0) (X 1) P) : iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = insert 0 {1} := by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
    rw [hS, Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    exact h.measure_inter_preimage_eq_mul (sets 0) (sets 1) (hsets 0 h0) (hsets 1 h1)
  · have hS : S = {0} := by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
    rw [hS, Finset.set_biInter_singleton, Finset.prod_singleton]
  · have hS : S = {1} := by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
    rw [hS, Finset.set_biInter_singleton, Finset.prod_singleton]
  · have hS : S = ∅ := by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
    rw [hS]; simp

private def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩; simp only [fairCoinMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairCoinMeasure]

private lemma levyConcInterval_rademacher_fairCoin :
    levyConcInterval (fun b : Bool ↦ if b then (1 : ℝ) else -1) fairCoinMeasure 1 = 1 / 2 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  apply le_antisymm
  · refine levyConcInterval_le_of_forall fun a ↦ ?_
    by_cases h1 : (1 : ℝ) ∈ Set.Icc a (a + 1)
    · have hm1 : (-1 : ℝ) ∉ Set.Icc a (a + 1) := fun hm1 ↦ by
        simp only [Set.mem_Icc] at h1 hm1; linarith
      have hsub : {b : Bool | f b ∈ Set.Icc a (a + 1)} ⊆ {true} := fun b hb ↦ by
        cases b <;> [exact False.elim (hm1 hb); rfl]
      exact (measureReal_mono hsub).trans_eq (by simp [measureReal_def, fairCoinMeasure_singleton])
    · have hsub : {b : Bool | f b ∈ Set.Icc a (a + 1)} ⊆ {false} := fun b hb ↦ by
        cases b <;> [rfl; exact False.elim (h1 hb)]
      exact (measureReal_mono hsub).trans_eq (by simp [measureReal_def, fairCoinMeasure_singleton])
  · have hle := measureReal_mem_Icc_le_levyConcInterval f fairCoinMeasure 1 1
    have hset : {b : Bool | f b ∈ Set.Icc (1 : ℝ) (1 + 1)} = {true} := by
      ext b; cases b <;> simp [f]
    rw [hset] at hle; simpa [measureReal_def, fairCoinMeasure_singleton] using hle

/-- **Intended-domain non-vacuity witness on `Bool × Bool`.** Two independent uniform Rademacher
random variables `X 0, X 1 : Bool × Bool → ℝ` under the uniform product measure `P` at scales
`L = 1` and `l = fun _ ↦ 1` satisfy `levyConcInterval (X j) P 1 = 1 / 2`, positive dispersion
`D = 1 > 0`, `levyConcInterval (X 0 + X 1) P 1 = 1 / 2`, and the Kolmogorov–Rogozin–Petrov
bound. -/
theorem kolmogorovRogozin_rademacher_fin2_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P) (X : Fin 2 → Bool × Bool → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, levyConcInterval (X j) P 1 = 1 / 2) ∧
      ∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1) = 1 ∧
      levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 = 1 / 2 ∧
      levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 ≤ kolmogorovRogozinConst * 1 *
        (∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1)) ^ (-(1 / 2 : ℝ)) := by
  let P : Measure (Bool × Bool) := fairCoinMeasure.prod fairCoinMeasure
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → Bool × Bool → ℝ := ![fun ω ↦ r ω.1, fun ω ↦ r ω.2]
  have hr_meas : Measurable r := measurable_of_countable r
  have hX_meas : ∀ j, Measurable (X j) :=
    Fin.forall_fin_two.mpr ⟨hr_meas.comp measurable_fst, hr_meas.comp measurable_snd⟩
  have h_indep : iIndepFun X P := iIndepFun_fin2_of_indepFun (indepFun_prod hr_meas hr_meas)
  have hmap0 : P.map (X 0) = fairCoinMeasure.map r := by
    change (fairCoinMeasure.prod fairCoinMeasure).map (r ∘ Prod.fst) = _
    rw [← Measure.map_map hr_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap1 : P.map (X 1) = fairCoinMeasure.map r := by
    change (fairCoinMeasure.prod fairCoinMeasure).map (r ∘ Prod.snd) = _
    rw [← Measure.map_map hr_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hlevy_j : ∀ j : Fin 2, levyConcInterval (X j) P 1 = 1 / 2 := Fin.forall_fin_two.mpr
    ⟨(levyConcInterval_congr_map (hX_meas 0).aemeasurable hr_meas.aemeasurable hmap0 1).trans
      levyConcInterval_rademacher_fairCoin,
     (levyConcInterval_congr_map (hX_meas 1).aemeasurable hr_meas.aemeasurable hmap1 1).trans
      levyConcInterval_rademacher_fairCoin⟩
  have hD : ∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1) = 1 := by
    rw [Fin.sum_univ_two, hlevy_j 0, hlevy_j 1]; norm_num
  have hpair_real (b1 b2 : Bool) : P.real {(b1, b2)} = 1 / 4 := by
    rw [show ({(b1, b2)} : Set (Bool × Bool)) = ({b1} : Set Bool) ×ˢ {b2} by ext ⟨a, b⟩; simp,
      measureReal_def, Measure.prod_prod, fairCoinMeasure_singleton, fairCoinMeasure_singleton]
    norm_num [ENNReal.toReal_mul]
  have hW : levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 = 1 / 2 := by
    apply le_antisymm
    · simpa [hlevy_j 0] using h_indep.levyConcInterval_sum_subset_le (t := {0}) (s := Finset.univ)
        (Finset.subset_univ _) (fun j _ ↦ hX_meas j) 1
    · have hle := measureReal_mem_Icc_le_levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 0 1
      have hset : {ω : Bool × Bool | (∑ j : Fin 2, X j ω) ∈ Set.Icc (0 : ℝ) (0 + 1)} =
          {(true, false)} ∪ {(false, true)} := by
        ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [X, r, Fin.sum_univ_two]
      have hdisj : Disjoint ({(true, false)} : Set (Bool × Bool)) {(false, true)} := by simp
      rw [hset, measureReal_union hdisj (MeasurableSet.singleton _),
        hpair_real true false, hpair_real false true] at hle; linarith
  refine ⟨P, inferInstance, X, h_indep, hX_meas, hlevy_j, hD, hW, ?_⟩
  exact h_indep.levyConcInterval_fin_sum_le_rpow_neg_half hX_meas one_pos
    (fun _ ↦ ⟨one_pos, le_rfl⟩) (by rw [hD]; exact one_pos)

/-- **Zero-dispersion sharpness witness.** For identically zero random variables `X j = 0` on a
probability space, all independence, measurability, and scale hypotheses (`L = 1`, `l j = 1`) hold,
yet the dispersion `∑ j, l j ^ 2 * (1 - levyConcInterval (X j) P (l j))` vanishes while
`levyConcInterval (∑ j, X j) P L = 1`, refuting any unguarded `A * L * D ^ (-1/2)` bound without
`0 < D`. -/
theorem kolmogorovRogozin_zero_dispersion_sharpness_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P) (X : Fin 2 → Bool × Bool → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧
      ∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1) = 0 ∧
      levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 = 1 ∧
      ∀ A : ℝ, ¬ (levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 ≤ A * 1 *
        (∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1)) ^ (-(1 / 2 : ℝ))) := by
  let P : Measure (Bool × Bool) := Measure.dirac (false, false)
  let X : Fin 2 → Bool × Bool → ℝ := fun _ _ ↦ 0
  have hX_meas : ∀ j, Measurable (X j) := fun _ ↦ measurable_const
  have h_indep : iIndepFun X P := iIndepFun_fin2_of_indepFun (indepFun_const_left 0 (X 1))
  have hlevy_const : ∀ Y : Bool × Bool → ℝ, (∀ ω, Y ω = 0) → levyConcInterval Y P 1 = 1 := by
    intro Y hY; apply le_antisymm (levyConcInterval_le_one Y P 1)
    have hle := measureReal_mem_Icc_le_levyConcInterval Y P 0 1
    have hset : {ω : Bool × Bool | Y ω ∈ Set.Icc (0 : ℝ) (0 + 1)} = Set.univ := by
      ext ω; simp [hY ω]
    rwa [hset, probReal_univ] at hle
  have hD : ∑ j : Fin 2, (1 : ℝ) ^ 2 * (1 - levyConcInterval (X j) P 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlevy_const (X j) (fun _ ↦ rfl)]; ring
  have hW : levyConcInterval (fun ω ↦ ∑ j : Fin 2, X j ω) P 1 = 1 :=
    hlevy_const _ fun _ ↦ by simp [X]
  refine ⟨P, inferInstance, X, h_indep, hX_meas, hD, hW, fun A hbad ↦ ?_⟩
  rw [hW, hD, Real.zero_rpow (by norm_num), mul_zero] at hbad; linarith

end Witnesses

end ProbabilityTheory
