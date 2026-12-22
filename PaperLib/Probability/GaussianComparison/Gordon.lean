module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.GaussianComparison.FiniteGordon
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Bilinear Matrix Gordon Min-Max Comparison and Sharpness Witnesses

This module lifts finite-index Gaussian min-max comparison
(`PaperLib.Probability.GaussianComparison.FiniteGordon`) to bilinear matrix forms
`gordonPrimalVal` and `gordonAuxVal` on finite and arbitrary nonempty compact subsets of
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`, and records 1-dimensional sharpness
witnesses for both the factor `2` in tail comparisons and the radius remainder in expectation
comparisons.

## Main declarations

* `ProbabilityTheory.gordonPrimalKernel`, `ProbabilityTheory.gordonAuxKernel`,
  `ProbabilityTheory.gordonMinMax`, `ProbabilityTheory.gordonPrimalVal`,
  `ProbabilityTheory.gordonAuxVal`: primal and auxiliary bilinear Gaussian min-max kernels and
  programs on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.
* `ProbabilityTheory.gordon_finset_measureReal_lt_le`,
  `ProbabilityTheory.gordon_finset_measureReal_le_le`,
  `ProbabilityTheory.gordon_finset_integral_le`,
  `ProbabilityTheory.gordon_finset_integral_le_of_const_norm`: bilinear matrix Gordon comparisons
  on finite subsets.
* `ProbabilityTheory.gordon_compact_measureReal_lt_le`,
  `ProbabilityTheory.gordon_compact_measureReal_le_le`,
  `ProbabilityTheory.gordon_compact_integral_le`,
  `ProbabilityTheory.gordon_compact_integral_le_of_const_norm`: bilinear matrix Gordon comparisons
  on arbitrary nonempty compact sets via $\delta$-net approximation.
* `ProbabilityTheory.gordon_one_one_expectation_witness`,
  `ProbabilityTheory.gordon_prob_factor_one_sharp_witness`: $1 \times 1$ sharpness witnesses.

## References

* Mihailo Stojnic, *Exact objectives of random linear programs and mean widths of random
  polyhedrons*, arXiv:2403.03637 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Bilinear matrix Gordon kernels, min-max programs, and compact comparison -/

section MatrixGordon

/-- Primal bilinear Gordon kernel `(x, y) ↦ ⟪y, G *ᵥ x⟫ + ψ x y`. -/
def gordonPrimalKernel {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫ + ψ x y

/-- Definitional formula for `ProbabilityTheory.gordonPrimalKernel`. -/
theorem gordonPrimalKernel_def {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonPrimalKernel ψ G x y = ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫ + ψ x y := rfl

@[simp, grind =]
theorem gordonPrimalKernel_zero_matrix {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonPrimalKernel ψ 0 x y = ψ x y := by
  simp [gordonPrimalKernel_def]

@[simp, grind =]
theorem gordonPrimalKernel_zero_left {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    gordonPrimalKernel ψ G 0 y = ψ 0 y := by
  simp [gordonPrimalKernel_def]

@[simp, grind =]
theorem gordonPrimalKernel_zero_right {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gordonPrimalKernel ψ G x 0 = ψ x 0 := by
  simp [gordonPrimalKernel_def]

/-- Auxiliary separable Gordon kernel `(x, y) ↦ ‖x‖ * ⟪y, g⟫ + ‖y‖ * ⟪x, h⟫ + ψ x y`. -/
def gordonAuxKernel {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ * ⟪y, WithLp.toLp 2 g⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 h⟫ + ψ x y

/-- Definitional formula for `ProbabilityTheory.gordonAuxKernel`. -/
theorem gordonAuxKernel_def {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonAuxKernel ψ g h x y =
      ‖x‖ * ⟪y, WithLp.toLp 2 g⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 h⟫ + ψ x y := rfl

@[simp, grind =]
theorem gordonAuxKernel_zero_zero {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonAuxKernel ψ 0 0 x y = ψ x y := by
  simp [gordonAuxKernel_def]

@[simp, grind =]
theorem gordonAuxKernel_zero_left {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    gordonAuxKernel ψ g h 0 y = ψ 0 y := by
  simp [gordonAuxKernel_def]

@[simp, grind =]
theorem gordonAuxKernel_zero_right {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gordonAuxKernel ψ g h x 0 = ψ x 0 := by
  simp [gordonAuxKernel_def]

/-- Min-max value `⨅ x : S_x, ⨆ y : S_y, L x y`. -/
def gordonMinMax {α β : Type*} (S_x : Set α) (S_y : Set β) (L : α → β → ℝ) : ℝ :=
  ⨅ x : S_x, ⨆ y : S_y, L x y

/-- Definitional formula for `ProbabilityTheory.gordonMinMax`. -/
theorem gordonMinMax_def {α β : Type*} (S_x : Set α) (S_y : Set β) (L : α → β → ℝ) :
    gordonMinMax S_x S_y L = ⨅ x : S_x, ⨆ y : S_y, L x y := rfl

@[simp, grind =]
theorem gordonMinMax_singleton {α β : Type*} (x₀ : α) (y₀ : β) (L : α → β → ℝ) :
    gordonMinMax ({x₀} : Set α) ({y₀} : Set β) L = L x₀ y₀ := by
  simp [gordonMinMax_def]

/-- Primal matrix Gordon min-max value `Φ(G)`. -/
def gordonPrimalVal {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  gordonMinMax S_x S_y (gordonPrimalKernel ψ G)

/-- Definitional formula for `ProbabilityTheory.gordonPrimalVal`. -/
theorem gordonPrimalVal_def {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    gordonPrimalVal S_x S_y ψ G = gordonMinMax S_x S_y (gordonPrimalKernel ψ G) := rfl

@[simp, grind =]
theorem gordonPrimalVal_singleton {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    gordonPrimalVal ({x₀} : Set _) ({y₀} : Set _) ψ G = gordonPrimalKernel ψ G x₀ y₀ := by
  simp [gordonPrimalVal_def]

/-- Auxiliary separable Gordon min-max value `φ(g, h)`. -/
def gordonAuxVal {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ) : ℝ :=
  gordonMinMax S_x S_y (gordonAuxKernel ψ g h)

/-- Definitional formula for `ProbabilityTheory.gordonAuxVal`. -/
theorem gordonAuxVal_def {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ) :
    gordonAuxVal S_x S_y ψ g h = gordonMinMax S_x S_y (gordonAuxKernel ψ g h) := rfl

@[simp, grind =]
theorem gordonAuxVal_singleton {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ) :
    gordonAuxVal ({x₀} : Set _) ({y₀} : Set _) ψ g h = gordonAuxKernel ψ g h x₀ y₀ := by
  simp [gordonAuxVal_def]

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma continuous_inf_sup_linear {I J ι : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (ψ : I → J → ℝ) :
    Continuous (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ ↦
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦
      (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)).add
        continuous_const

private lemma integrable_inf_sup_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (ψ : I → J → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_abs_linear_pi_gaussianReal (C i j)).add (integrable_const |ψ i j|)).mono'
    (continuous_inf_sup_linear C ψ).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ (∑ a : ι, C i₀ j a * g a) + ψ i₀ j)
  rw [hi₀, hj₀]
  exact (abs_add_le _ _).trans <|
    (Finset.single_le_sum (f := fun j ↦ |∑ a : ι, C i₀ j a * g a| + |ψ i₀ j|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j₀)).trans <|
    Finset.single_le_sum (f := fun i ↦ ∑ j : J, (|∑ a : ι, C i j a * g a| + |ψ i j|))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i₀)

private lemma tendsto_measureReal_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : ℕ → Set Ω) (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_anti : Antitone S) (T : Set Ω) (hT : (⋂ k : ℕ, S k) = T) :
    Tendsto (fun k : ℕ ↦ μ.real (S k)) atTop (𝓝 (μ.real T)) := by
  rw [← hT]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ k : ℕ, S k))).comp
    (MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top μ (S 0)⟩)

private lemma tendsto_measureReal_Iic_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ μ.real {u | f u < c + 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (μ.real {u | f u ≤ c})) := by
  refine tendsto_measureReal_antitone μ (fun k ↦ {u | f u < c + 1 / ((k : ℝ) + 1)})
    (fun k ↦ hf measurableSet_Iio) (fun k l hkl u hu ↦ ?_) _ ?_
  · simp only [Set.mem_ofPred_eq] at hu ⊢
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hkl']
  · have hlim : Tendsto (fun k : ℕ ↦ c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      simpa [one_div] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ (h k).le, ?_⟩
    intro h k
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma gordonPrimalKernel_eq_sum {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonPrimalKernel ψ G x y =
      (∑ p : Fin m × Fin n, (y p.1 * x p.2) * G p.1 p.2) + ψ x y := by
  rw [gordonPrimalKernel_def]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma gordonAuxKernel_eq_sum {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    gordonAuxKernel ψ g h x y =
      (∑ s : Fin m ⊕ Fin n,
        (Sum.elim (fun i ↦ ‖x‖ * y i) (fun j ↦ ‖y‖ * x j)) s * Sum.elim g h s) + ψ x y := by
  rw [gordonAuxKernel_def, Fintype.sum_sum_type]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · change ‖x‖ * (g i * y i) = ‖x‖ * y i * g i; ring
  · change ‖y‖ * (h j * x j) = ‖y‖ * x j * h j; ring

private lemma gordonMinMax_finset_eq_inf'_sup' {α β : Type*}
    {U : Finset α} (hU : U.Nonempty) {V : Finset β} (hV : V.Nonempty) (L : α → β → ℝ) :
    gordonMinMax (U : Set α) (V : Set β) L =
      U.inf' hU fun x ↦ V.sup' hV fun y ↦ L x y := by
  have : Nonempty (U : Set α) := hU.to_subtype; have : Nonempty (V : Set β) := hV.to_subtype
  rw [gordonMinMax_def]
  have hsup (x : α) : (⨆ y : (V : Set β), L x y.val) = V.sup' hV fun y ↦ L x y :=
    le_antisymm (ciSup_le fun y ↦ Finset.le_sup' (fun y ↦ L x y) (Finset.mem_coe.mp y.property))
      (Finset.sup'_le _ _ fun y hy ↦
        le_ciSup (Finite.bddAbove_range (fun y : (V : Set β) ↦ L x y.val))
          ⟨y, Finset.mem_coe.mpr hy⟩)
  simp_rw [hsup]
  exact le_antisymm
    (Finset.le_inf' _ _ fun x hx ↦
      ciInf_le (Finite.bddBelow_range _) (⟨x, Finset.mem_coe.mpr hx⟩ : (U : Set α)))
    (le_ciInf fun x ↦ Finset.inf'_le (fun x ↦ V.sup' hV fun y ↦ L x y)
        (Finset.mem_coe.mp x.property))

private lemma bdd_of_abs_le {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSy : S_y.Nonempty) {L : α → β → ℝ} {M : ℝ}
    (hM : ∀ x ∈ S_x, ∀ y ∈ S_y, |L x y| ≤ M) :
    (∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ L x y)) ∧
      BddBelow (Set.range fun x : S_x ↦ ⨆ y : S_y, L x y) := by
  have hb : ∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ L x y) := fun x hx ↦
    ⟨M, Set.forall_mem_range.mpr fun y ↦ (abs_le.mp (hM x hx y.val y.property)).2⟩
  obtain ⟨y₀, hy₀⟩ := hSy
  refine ⟨hb, ⟨-M, Set.forall_mem_range.mpr fun x ↦ ?_⟩⟩
  exact (abs_le.mp (hM x.val x.property y₀ hy₀)).1.trans (le_ciSup (hb x.val x.property) ⟨y₀, hy₀⟩)

private lemma abs_gordonMinMax_le_of_abs_le {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSx : S_x.Nonempty) (hSy : S_y.Nonempty) {L : α → β → ℝ} {M : ℝ}
    (hM : ∀ x ∈ S_x, ∀ y ∈ S_y, |L x y| ≤ M) :
    |gordonMinMax S_x S_y L| ≤ M := by
  have : Nonempty S_x := hSx.to_subtype; have : Nonempty S_y := hSy.to_subtype
  obtain ⟨hb, hl⟩ := bdd_of_abs_le hSy hM
  obtain ⟨x₀, hx₀⟩ := hSx; obtain ⟨y₀, hy₀⟩ := hSy
  refine abs_le.mpr ⟨le_ciInf fun x ↦ ?_, (ciInf_le hl ⟨x₀, hx₀⟩).trans (ciSup_le fun y ↦ ?_)⟩
  · exact (abs_le.mp (hM x.val x.property y₀ hy₀)).1.trans (le_ciSup
      (hb x.val x.property) ⟨y₀, hy₀⟩)
  · exact (abs_le.mp (hM x₀ hx₀ y.val y.property)).2

private lemma abs_gordonMinMax_sub_le {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSx : S_x.Nonempty) (hSy : S_y.Nonempty) {L₁ L₂ : α → β → ℝ}
    {M₁ M₂ δ : ℝ} (hM1 : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₁ x y| ≤ M₁)
    (hM2 : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₂ x y| ≤ M₂)
    (hδ : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₁ x y - L₂ x y| ≤ δ) :
    |gordonMinMax S_x S_y L₁ - gordonMinMax S_x S_y L₂| ≤ δ := by
  have : Nonempty S_x := hSx.to_subtype; have : Nonempty S_y := hSy.to_subtype
  obtain ⟨hb1, hl1⟩ := bdd_of_abs_le hSy hM1; obtain ⟨hb2, hl2⟩ := bdd_of_abs_le hSy hM2
  have hle : ∀ {A B : α → β → ℝ},
      (∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ B x y)) →
      BddBelow (Set.range fun x : S_x ↦ ⨆ y : S_y, A x y) →
      (∀ x ∈ S_x, ∀ y ∈ S_y, A x y ≤ B x y + δ) →
      gordonMinMax S_x S_y A - gordonMinMax S_x S_y B ≤ δ := by
    intro A B hB hlA hAB
    have hlow : gordonMinMax S_x S_y A - δ ≤ gordonMinMax S_x S_y B :=
      le_ciInf fun x ↦ sub_le_iff_le_add.mpr <| (ciInf_le hlA x).trans <|
        ciSup_le fun y ↦ (hAB x.val x.property y.val y.property).trans <| by
          have := le_ciSup (hB x.val x.property) y; linarith
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hb2 hl1 fun x hx y hy ↦ ?_, hle hb1 hl2 fun x hx y hy ↦ ?_⟩
  · linarith [(abs_le.mp (hδ x hx y hy)).2]
  · linarith [(abs_le.mp (hδ x hx y hy)).1]

private lemma exists_finset_net_isCompact {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsCompact S) (hS_ne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset E, U.Nonempty ∧ (U : Set E) ⊆ S ∧ ∀ x ∈ S, ∃ u ∈ U, dist x u < δ := by
  obtain ⟨t, htS, ht_fin, hcov⟩ := hS.elim_finite_subcover_image
    (fun (_ : E) _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hδ))
  refine ⟨ht_fin.toFinset, ?_, by simpa using htS, fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hS_ne; obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (hcov hx₀)
    exact ⟨u, ht_fin.mem_toFinset.mpr hu⟩
  · obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨u, ht_fin.mem_toFinset.mpr hu, Metric.mem_ball.mp hxu⟩

private lemma abs_gordonMinMax_finset_sub_le {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β]
    {S_x : Set α} {S_y : Set β} (hSx_ne : S_x.Nonempty) (hSy_ne : S_y.Nonempty)
    {U : Finset α} (hU : U.Nonempty) (hUS : (U : Set α) ⊆ S_x)
    {V : Finset β} (hV : V.Nonempty) (hVS : (V : Set β) ⊆ S_y)
    {L : α → β → ℝ} (hb : ∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ L x y))
    (hl : BddBelow (Set.range fun x : S_x ↦ ⨆ y : S_y, L x y))
    {δ ε : ℝ} (hUx : ∀ x ∈ S_x, ∃ u ∈ U, dist x u < δ)
    (hVy : ∀ y ∈ S_y, ∃ v ∈ V, dist y v < δ)
    (hL : ∀ x₁ ∈ S_x, ∀ x₂ ∈ S_x, ∀ y₁ ∈ S_y, ∀ y₂ ∈ S_y,
      dist x₁ x₂ < δ → dist y₁ y₂ < δ → |L x₁ y₁ - L x₂ y₂| ≤ ε) :
    |gordonMinMax (U : Set α) (V : Set β) L - gordonMinMax S_x S_y L| ≤ ε := by
  have : Nonempty S_x := hSx_ne.to_subtype; have : Nonempty S_y := hSy_ne.to_subtype
  have : Nonempty (U : Set α) := hU.to_subtype; have : Nonempty (V : Set β) := hV.to_subtype
  obtain ⟨x₀, hx₀⟩ := hSx_ne; obtain ⟨u₀, _, hxu₀⟩ := hUx x₀ hx₀
  have hδ_pos : 0 < δ := dist_nonneg.trans_lt hxu₀
  have hsup (x : α) (hx : x ∈ S_x) :
      (⨆ v : (V : Set β), L x v.val) ≤ (⨆ y : S_y, L x y.val) ∧
      (⨆ y : S_y, L x y.val) ≤ (⨆ v : (V : Set β), L x v.val) + ε := by
    refine ⟨ciSup_le fun v ↦ le_ciSup (hb x hx) ⟨v.val, hVS v.property⟩, ciSup_le fun y ↦ ?_⟩
    obtain ⟨v, hv, hyv⟩ := hVy y.val y.property
    have hd := (abs_le.mp (hL x hx x hx y.val y.property v (hVS hv) (by simpa using hδ_pos) hyv)).2
    have hlv : L x v ≤ ⨆ v' : (V : Set β), L x v'.val :=
      le_ciSup (Finite.bddAbove_range (fun v' : (V : Set β) ↦ L x v'.val))
        ⟨v, Finset.mem_coe.mpr hv⟩
    linarith
  have h1 : gordonMinMax (U : Set α) (V : Set β) L - gordonMinMax S_x S_y L ≤ ε := by
    have hlow : gordonMinMax (U : Set α) (V : Set β) L - ε ≤ gordonMinMax S_x S_y L :=
      le_ciInf fun x ↦ sub_le_iff_le_add.mpr <| by
        obtain ⟨u, hu, hxu⟩ := hUx x.val x.property
        have hu_le : gordonMinMax (U : Set α) (V : Set β) L ≤ ⨆ v : (V : Set β), L u v.val :=
          ciInf_le (Finite.bddBelow_range _) (⟨u, Finset.mem_coe.mpr hu⟩ : (U : Set α))
        have hV_le : (⨆ v : (V : Set β), L u v.val) ≤ (⨆ v : (V : Set β), L x.val v.val) + ε :=
          ciSup_le fun v ↦ by
            have hd := (abs_le.mp (hL u (hUS hu) x.val x.property v.val (hVS v.property) v.val
                (hVS v.property)
              (by rwa [dist_comm]) (by simpa using hδ_pos))).2
            have hlv : L x.val v.val ≤ ⨆ v' : (V : Set β), L x.val v'.val :=
              le_ciSup (Finite.bddAbove_range (fun v' : (V : Set β) ↦ L x.val v'.val)) v
            linarith
        have := (hsup x.val x.property).1; linarith
    linarith
  have h2 : gordonMinMax S_x S_y L - gordonMinMax (U : Set α) (V : Set β) L ≤ ε := by
    have hlow : gordonMinMax S_x S_y L - ε ≤ gordonMinMax (U : Set α) (V : Set β) L :=
      le_ciInf fun u ↦ sub_le_iff_le_add.mpr <| by
        have hS_le : gordonMinMax S_x S_y L ≤ ⨆ y : S_y, L u.val y.val :=
            ciInf_le hl ⟨u.val, hUS u.property⟩
        have := (hsup u.val (hUS u.property)).2; linarith
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private lemma tendsto_gordonMinMax_finset {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {S_x : Set E₁} {S_y : Set E₂}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    (U : ℕ → Finset E₁) (hU_ne : ∀ k, (U k).Nonempty) (hUS : ∀ k, (U k : Set E₁) ⊆ S_x)
    (hU_net : ∀ k, ∀ x ∈ S_x, ∃ u ∈ U k, dist x u < 1 / ((k : ℝ) + 1))
    (V : ℕ → Finset E₂) (hV_ne : ∀ k, (V k).Nonempty) (hVS : ∀ k, (V k : Set E₂) ⊆ S_y)
    (hV_net : ∀ k, ∀ y ∈ S_y, ∃ v ∈ V k, dist y v < 1 / ((k : ℝ) + 1))
    {L : E₁ → E₂ → ℝ} (hL : ContinuousOn (Function.uncurry L) (S_x ×ˢ S_y)) :
    Tendsto (fun k ↦ gordonMinMax (U k : Set E₁) (V k : Set E₂) L) atTop
      (𝓝 (gordonMinMax S_x S_y L)) := by
  obtain ⟨M, hM⟩ := (hSx.prod hSy).exists_bound_of_continuousOn hL
  obtain ⟨hb, hl⟩ := bdd_of_abs_le hSy_ne (M := M) fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using hM (x, y) ⟨hx, hy⟩
  have huc := Metric.uniformContinuousOn_iff.mp
    ((hSx.prod hSy).uniformContinuousOn_of_continuous hL)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_lt : 1 / ((k : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK
  refine (abs_gordonMinMax_finset_sub_le hSx_ne hSy_ne (hU_ne k) (hUS k) (hV_ne k) (hVS k)
    hb hl (fun x hx ↦ let ⟨u, hu, h⟩ := hU_net k x hx; ⟨u, hu, h.trans hk_lt⟩)
    (fun y hy ↦ let ⟨v, hv, h⟩ := hV_net k y hy; ⟨v, hv, h.trans hk_lt⟩)
    fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hdx hdy ↦ ?_).trans_lt (half_lt_self hε)
  exact (hδ (x₁, y₁) ⟨hx₁, hy₁⟩ (x₂, y₂) ⟨hx₂, hy₂⟩
    (by simpa [Prod.dist_eq] using max_lt hdx hdy)).le

private lemma compact_primal_bounds {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSy : IsCompact S_y)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    ∃ R_x R_y M : ℝ, 0 ≤ R_x ∧ 0 ≤ R_y ∧ 0 ≤ M ∧
      S_x ⊆ Metric.closedBall 0 R_x ∧ S_y ⊆ Metric.closedBall 0 R_y ∧
      ∀ x ∈ S_x, ∀ y ∈ S_y, |ψ x y| ≤ M := by
  obtain ⟨R_x', hRx'⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y', hRy'⟩ := hSy.isBounded.subset_closedBall 0
  obtain ⟨M', hM'⟩ := (hSx.prod hSy).exists_bound_of_continuousOn hψ
  refine ⟨max R_x' 0, max R_y' 0, max M' 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    hRx'.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)),
    hRy'.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)), fun x hx y hy ↦ ?_⟩
  have h := hM' (x, y) ⟨hx, hy⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)

private lemma abs_primalKernel_sub_le {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {R_x R_y : ℝ} (hRy : 0 ≤ R_y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R_y)
    (G₁ G₂ : Matrix (Fin m) (Fin n) ℝ) :
    |gordonPrimalKernel ψ G₁ x y - gordonPrimalKernel ψ G₂ x y| ≤
      ∑ i : Fin m, ∑ j : Fin n, (R_y * R_x) * |G₁ i j - G₂ i j| := by
  rw [gordonPrimalKernel_eq_sum, gordonPrimalKernel_eq_sum]
  have hsub : ((∑ p : Fin m × Fin n, y p.1 * x p.2 * G₁ p.1 p.2) + ψ x y) -
      ((∑ p : Fin m × Fin n, y p.1 * x p.2 * G₂ p.1 p.2) + ψ x y) =
      ∑ i : Fin m, ∑ j : Fin n, (y i * x j) * (G₁ i j - G₂ i j) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul, abs_mul]
  have hxj := (Real.norm_eq_abs (x j) ▸ PiLp.norm_apply_le x j).trans
    (by simpa [dist_zero_right] using hx)
  have hyi := (Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i).trans
    (by simpa [dist_zero_right] using hy)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hyi hxj (abs_nonneg _) hRy) (abs_nonneg _)

private lemma abs_sum_mul_eucl_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    {R : ℝ} (hv : ‖v‖ ≤ R) :
    |∑ i : Fin d, v i * u i| ≤ R * ∑ i : Fin d, |u i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs (v i) ▸ PiLp.norm_apply_le v i).trans hv) (abs_nonneg _)

private lemma abs_auxKernel_sub_le {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R_y)
    (g₁ g₂ : Fin m → ℝ) (h₁ h₂ : Fin n → ℝ) :
    |gordonAuxKernel ψ g₁ h₁ x y - gordonAuxKernel ψ g₂ h₂ x y| ≤
      (R_x * R_y) * ((∑ i : Fin m, |g₁ i - g₂ i|) + ∑ j : Fin n, |h₁ j - h₂ j|) := by
  have hx' : ‖x‖ ≤ R_x := by simpa [dist_zero_right] using hx
  have hy' : ‖y‖ ≤ R_y := by simpa [dist_zero_right] using hy
  rw [gordonAuxKernel_def, gordonAuxKernel_def]
  have hsub : (‖x‖ * ⟪y, WithLp.toLp 2 g₁⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 h₁⟫ + ψ x y) -
      (‖x‖ * ⟪y, WithLp.toLp 2 g₂⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 h₂⟫ + ψ x y) =
      ‖x‖ * ∑ i : Fin m, y i * (g₁ i - g₂ i) + ‖y‖ * ∑ j : Fin n, x j * (h₁ j - h₂ j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Finset.mul_sum, mul_sub]
    simp_rw [mul_comm (g₁ _), mul_comm (g₂ _), mul_comm (h₁ _), mul_comm (h₂ _)]
    simp only [Finset.sum_sub_distrib]; ring
  rw [hsub, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
    calc ‖x‖ * |∑ i : Fin m, y i * (g₁ i - g₂ i)|
        ≤ ‖x‖ * (R_y * ∑ i : Fin m, |g₁ i - g₂ i|) :=
          mul_le_mul_of_nonneg_left (abs_sum_mul_eucl_le y _ hy') (norm_nonneg x)
      _ ≤ (R_x * R_y) * ∑ i : Fin m, |g₁ i - g₂ i| := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' hRy)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (norm_nonneg y)]
    calc ‖y‖ * |∑ j : Fin n, x j * (h₁ j - h₂ j)|
        ≤ ‖y‖ * (R_x * ∑ j : Fin n, |h₁ j - h₂ j|) :=
          mul_le_mul_of_nonneg_left (abs_sum_mul_eucl_le x _ hx') (norm_nonneg y)
      _ ≤ (R_x * R_y) * ∑ j : Fin n, |h₁ j - h₂ j| := by
          rw [← mul_assoc, mul_comm ‖y‖ R_x]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hRx)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma primal_abs_bound {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {R_x R_y M : ℝ} (hRy : 0 ≤ R_y)
    (hSxR : S_x ⊆ Metric.closedBall 0 R_x) (hSyR : S_y ⊆ Metric.closedBall 0 R_y)
    (hψM : ∀ x ∈ S_x, ∀ y ∈ S_y, |ψ x y| ≤ M) (G : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S_x) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ S_y) :
    |gordonPrimalKernel ψ G x y| ≤ (∑ i : Fin m, ∑ j : Fin n, (R_y * R_x) * |G i j|) + M := by
  have hd := abs_primalKernel_sub_le ψ hRy (hSxR hx) (hSyR hy) G 0
  simp only [Matrix.zero_apply, sub_zero] at hd
  calc |gordonPrimalKernel ψ G x y|
      = |(gordonPrimalKernel ψ G x y - gordonPrimalKernel ψ 0 x y) + ψ x y| := by simp
    _ ≤ |gordonPrimalKernel ψ G x y - gordonPrimalKernel ψ 0 x y| + |ψ x y| := abs_add_le _ _
    _ ≤ _ := add_le_add hd (hψM x hx y hy)

private lemma aux_abs_bound {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {R_x R_y M : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (hSxR : S_x ⊆ Metric.closedBall 0 R_x) (hSyR : S_y ⊆ Metric.closedBall 0 R_y)
    (hψM : ∀ x ∈ S_x, ∀ y ∈ S_y, |ψ x y| ≤ M) (g : Fin m → ℝ) (h : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S_x) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ S_y) :
    |gordonAuxKernel ψ g h x y| ≤
      (R_x * R_y) * ((∑ i : Fin m, |g i|) + ∑ j : Fin n, |h j|) + M := by
  have hd := abs_auxKernel_sub_le ψ hRx hRy (hSxR hx) (hSyR hy) g 0 h 0
  simp only [Pi.zero_apply, sub_zero] at hd
  calc |gordonAuxKernel ψ g h x y|
      = |(gordonAuxKernel ψ g h x y - gordonAuxKernel ψ 0 0 x y) + ψ x y| := by simp
    _ ≤ |gordonAuxKernel ψ g h x y - gordonAuxKernel ψ 0 0 x y| + |ψ x y| := abs_add_le _ _
    _ ≤ _ := add_le_add hd (hψM x hx y hy)

private lemma continuous_gordonPrimalVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty) (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Continuous (gordonPrimalVal S_x S_y ψ) := by
  obtain ⟨R_x, R_y, M, _, hRy, _, hSxR, hSyR, hψM⟩ := compact_primal_bounds hSx hSy hψ
  refine continuous_iff_continuousAt.mpr fun G₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      ∑ i : Fin m, ∑ j : Fin n, (R_y * R_x) * |G i j - G₀ i j|) := by fun_prop
  refine ((hcont.tendsto G₀).eventually (by simpa using gt_mem_nhds hε)).mono fun G hG ↦ ?_
  rw [Real.dist_eq, gordonPrimalVal_def, gordonPrimalVal_def]
  exact (abs_gordonMinMax_sub_le hSx_ne hSy_ne
    (fun _ hx _ hy ↦ primal_abs_bound hRy hSxR hSyR hψM G hx hy)
    (fun _ hx _ hy ↦ primal_abs_bound hRy hSxR hSyR hψM G₀ hx hy)
    (fun _ hx _ hy ↦ abs_primalKernel_sub_le ψ hRy (hSxR hx) (hSyR hy) G G₀)).trans_lt hG

private lemma continuous_gordonAuxVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty) (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2) := by
  obtain ⟨R_x, R_y, M, hRx, hRy, _, hSxR, hSyR, hψM⟩ := compact_primal_bounds hSx hSy hψ
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      (R_x * R_y) * ((∑ i : Fin m, |p.1 i - p₀.1 i|) + ∑ j : Fin n, |p.2 j - p₀.2 j|)) := by
    fun_prop
  refine ((hcont.tendsto p₀).eventually (by simpa using gt_mem_nhds hε)).mono fun p hp ↦ ?_
  change |gordonAuxVal S_x S_y ψ p.1 p.2 - gordonAuxVal S_x S_y ψ p₀.1 p₀.2| < ε
  rw [gordonAuxVal_def, gordonAuxVal_def]
  exact (abs_gordonMinMax_sub_le hSx_ne hSy_ne
    (fun _ hx _ hy ↦ aux_abs_bound hRx hRy hSxR hSyR hψM p.1 p.2 hx hy)
    (fun _ hx _ hy ↦ aux_abs_bound hRx hRy hSxR hSyR hψM p₀.1 p₀.2 hx hy)
    (fun _ hx _ hy ↦
      abs_auxKernel_sub_le ψ hRx hRy (hSxR hx) (hSyR hy) p.1 p₀.1 p.2 p₀.2)).trans_lt hp

private lemma integrable_primal_dom {m n : ℕ} (R_x R_y M : ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      (∑ i : Fin m, ∑ j : Fin n, (R_y * R_x) * |G i j|) + M)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ ?_).add (integrable_const M)
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
  exact ((hmp.integrable_comp (integrable_abs_eval_pi_gaussianReal (i, j)).aestronglyMeasurable).mpr
    (integrable_abs_eval_pi_gaussianReal (i, j))).const_mul (R_y * R_x)

private lemma integrable_aux_dom {m n : ℕ} (R_x R_y M : ℝ) :
    Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      (R_x * R_y) * ((∑ i : Fin m, |p.1 i|) + ∑ j : Fin n, |p.2 j|) + M)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  have h1 := integrable_finsetSum Finset.univ fun i : Fin m ↦ fun _ ↦
    (integrable_abs_eval_pi_gaussianReal i).comp_fst
      (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have h2 := integrable_finsetSum Finset.univ fun j : Fin n ↦ fun _ ↦
    (integrable_abs_eval_pi_gaussianReal j).comp_snd
      (μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
  exact ((h1.add h2).const_mul (R_x * R_y)).add (integrable_const M)

private lemma measurePreserving_matrixProd (m n : ℕ) :
    MeasurePreserving
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ ↦
        Sum.elim (fun p : Fin m × Fin n ↦ q.1 p.1 p.2) (fun _ : Unit ↦ q.2))
      ((TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1))
      (Measure.pi fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1) := by
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n
  have h2 := MeasurePreserving.symm _ (measurePreserving_piUnique (fun _ : Unit ↦ gaussianReal 0 1))
  have h3 := MeasurePreserving.symm _
    (measurePreserving_sumPiEquivProdPi (fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1))
  convert h3.comp (h1.prod h2) using 1; funext ⟨G, z⟩ s; cases s <;> rfl

private lemma measurePreserving_vecProd (m n : ℕ) :
    MeasurePreserving (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Sum.elim p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) := by
  convert MeasurePreserving.symm _
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)) using 1
  funext ⟨g, h⟩ s; cases s <;> rfl

private lemma gordon_finset_cov {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} {V : Finset (EuclideanSpace ℝ (Fin m))} :
    let A : U → V → (Fin m × Fin n) ⊕ Unit → ℝ :=
      fun x y ↦ Sum.elim (fun p ↦ y.val p.1 * x.val p.2) (fun _ ↦ ‖x.val‖ * ‖y.val‖)
    let B : U → V → Fin m ⊕ Fin n → ℝ :=
      fun x y ↦ Sum.elim (fun i ↦ ‖x.val‖ * y.val i) (fun j ↦ ‖y.val‖ * x.val j)
    (∀ x y, ∑ a, A x y a ^ 2 = ∑ b, B x y b ^ 2) ∧
    (∀ x y y', ∑ a, A x y a * A x y' a ≤ ∑ b, B x y b * B x y' b) ∧
    (∀ x x', x ≠ x' → ∀ y y', ∑ a, A x y a * A x' y' a ≥ ∑ b, B x y b * B x' y' b) := by
  intro A B
  have hprod_eq (x x' : U) (y y' : V) :
      (∑ a, A x y a * A x' y' a) - (∑ b, B x y b * B x' y' b) =
      (‖x.val‖ * ‖x'.val‖ - ⟪x.val, x'.val⟫) * (‖y.val‖ * ‖y'.val‖ - ⟪y.val, y'.val⟫) := by
    simp only [A, B, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    have hxy : ∑ p : Fin m × Fin n, (y.val p.1 * x.val p.2) * (y'.val p.1 * x'.val p.2) =
        ⟪y.val, y'.val⟫ * ⟪x.val, x'.val⟫ := by
      rw [Fintype.sum_prod_type]
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hvec' : ∀ {d : ℕ} (c₁ c₂ : ℝ) (u v : EuclideanSpace ℝ (Fin d)),
        ∑ i : Fin d, (c₁ * u i) * (c₂ * v i) = c₁ * c₂ * ⟪u, v⟫ := fun c₁ c₂ u v ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hxy, hvec' ‖x.val‖ ‖x'.val‖ y.val y'.val, hvec' ‖y.val‖ ‖y'.val‖ x.val x'.val]; ring
  refine ⟨fun x y ↦ ?_, fun x y y' ↦ ?_, fun x x' _ y y' ↦ ?_⟩
  · have h := hprod_eq x x y y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, ← sq, sub_self, zero_mul]
      at h
    exact sub_eq_zero.mp (by simpa only [sq] using h)
  · have h := hprod_eq x x y y'
    rw [real_inner_self_eq_norm_sq, ← sq, sub_self, zero_mul] at h
    exact (sub_eq_zero.mp h).le
  · exact sub_nonneg.mp (hprod_eq x x' y y' ▸ mul_nonneg
      (sub_nonneg.mpr (real_inner_le_norm x.val x'.val)) (sub_nonneg.mpr
          (real_inner_le_norm y.val y'.val)))

private lemma gaussianReal_zero_one_Iic_zero :
    (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    ← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero]
  norm_num

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hf)]

private lemma inf'_sup'_mono {α β : Type*} {U : Finset α} (hU : U.Nonempty)
    {V : Finset β} (hV : V.Nonempty) {f g : α → β → ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ V, f x y ≤ g x y) :
    (U.inf' hU fun x ↦ V.sup' hV fun y ↦ f x y) ≤
      U.inf' hU fun x ↦ V.sup' hV fun y ↦ g x y :=
  Finset.le_inf' _ _ fun x hx ↦ (Finset.inf'_le (fun x ↦ V.sup' hV fun y ↦ f x y) hx).trans
    (Finset.sup'_le _ _ fun y hy ↦ (h x hx y hy).trans (Finset.le_sup' (fun y ↦ g x y) hy))

private lemma inf'_sup'_add_const {α β : Type*} {U : Finset α} (hU : U.Nonempty)
    {V : Finset β} (hV : V.Nonempty) (f : α → β → ℝ) (c : ℝ) :
    (U.inf' hU fun x ↦ V.sup' hV fun y ↦ f x y + c) =
      (U.inf' hU fun x ↦ V.sup' hV fun y ↦ f x y) + c := by
  have hsup (x : α) : (V.sup' hV fun y ↦ f x y + c) = (V.sup' hV fun y ↦ f x y) + c :=
    le_antisymm
      (Finset.sup'_le _ _ fun y hy ↦ add_le_add (Finset.le_sup' (fun y ↦ f x y) hy) le_rfl)
      (add_le_of_le_sub_right (Finset.sup'_le _ _ fun y hy ↦
        le_sub_iff_add_le.mpr (Finset.le_sup' (fun y ↦ f x y + c) hy)))
  simp_rw [hsup]
  exact le_antisymm
    (sub_le_iff_le_add.mp (Finset.le_inf' _ _ fun x hx ↦
      sub_le_iff_le_add.mpr (Finset.inf'_le (fun x ↦ (V.sup' hV fun y ↦ f x y) + c) hx)))
    (Finset.le_inf' _ _ fun x hx ↦
      add_le_add (Finset.inf'_le (fun x ↦ V.sup' hV fun y ↦ f x y) hx) le_rfl)

private lemma finset_inf_sup_eq_univ {α β : Type*}
    {U : Finset α} (hU : U.Nonempty) {V : Finset β} (hV : V.Nonempty) (f : α → β → ℝ) :
    let : Nonempty U := hU.to_subtype; let : Nonempty V := hV.to_subtype
    (U.inf' hU fun x ↦ V.sup' hV fun y ↦ f x y) =
      Finset.univ.inf' Finset.univ_nonempty fun x : U ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ f x.val y.val := by
  have : Nonempty U := hU.to_subtype; have : Nonempty V := hV.to_subtype
  have hsup (x : α) : (V.sup' hV fun y ↦ f x y) =
      Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ f x y.val :=
    le_antisymm
      (Finset.sup'_le _ _ fun y hy ↦ Finset.le_sup' (fun y : V ↦ f x y.val)
          (Finset.mem_univ ⟨y, hy⟩))
      (Finset.sup'_le _ _ fun y _ ↦ Finset.le_sup' (fun y ↦ f x y) y.property)
  exact le_antisymm
    (Finset.le_inf' _ _ fun x _ ↦
      (Finset.inf'_le (fun x ↦ V.sup' hV fun y ↦ f x y) x.property).trans_eq (hsup x.val))
    (Finset.le_inf' _ _ fun x hx ↦ (Finset.inf'_le (fun x : U ↦ Finset.univ.sup'
      Finset.univ_nonempty fun y : V ↦ f x.val y.val) (Finset.mem_univ ⟨x, hx⟩)).trans_eq
          (hsup x).symm)

private lemma gordon_finset_lift {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    let μM := (TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1)
    let μV := (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    let M₁ : Matrix (Fin m) (Fin n) ℝ × ℝ → ℝ := fun q ↦
      gordonMinMax (U : Set _) (V : Set _) fun x y ↦ gordonPrimalKernel ψ q.1 x y + ‖x‖ * ‖y‖ * q.2
    (∀ c : ℝ, μM.real {q | M₁ q < c} ≤
        μV.real {p | gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 < c}) ∧
    (∀ c : ℝ, μM.real {q | M₁ q ≤ c} ≤
        μV.real {p | gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 ≤ c}) ∧
    (Integrable M₁ μM ∧ Integrable (fun p ↦ gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) μV ∧
      ∫ p, gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 ∂μV ≤ ∫ q, M₁ q ∂μM) := by
  intro μM μV M₁
  have : Nonempty U := hU.to_subtype; have : Nonempty V := hV.to_subtype
  let A : U → V → (Fin m × Fin n) ⊕ Unit → ℝ :=
    fun x y ↦ Sum.elim (fun p ↦ y.val p.1 * x.val p.2) (fun _ ↦ ‖x.val‖ * ‖y.val‖)
  let B : U → V → Fin m ⊕ Fin n → ℝ :=
    fun x y ↦ Sum.elim (fun i ↦ ‖x.val‖ * y.val i) (fun j ↦ ‖y.val‖ * x.val j)
  let ψ' : U → V → ℝ := fun x y ↦ ψ x.val y.val
  obtain ⟨hdiag, hsame, hdiff⟩ := gordon_finset_cov (U := U) (V := V)
  have hmp₁ := measurePreserving_matrixProd m n; have hmp₂ := measurePreserving_vecProd m n
  let toPi₁ : Matrix (Fin m) (Fin n) ℝ × ℝ → ((Fin m × Fin n) ⊕ Unit → ℝ) :=
    fun q ↦ Sum.elim (fun p ↦ q.1 p.1 p.2) (fun _ ↦ q.2)
  let toPi₂ : (Fin m → ℝ) × (Fin n → ℝ) → (Fin m ⊕ Fin n → ℝ) := fun p ↦ Sum.elim p.1 p.2
  let X₁ : ((Fin m × Fin n) ⊕ Unit → ℝ) → ℝ := fun w ↦
    Finset.univ.inf' Finset.univ_nonempty fun x : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ (∑ a, A x y a * w a) + ψ' x y
  let Y₁ : (Fin m ⊕ Fin n → ℝ) → ℝ := fun w ↦
    Finset.univ.inf' Finset.univ_nonempty fun x : U ↦
      Finset.univ.sup' Finset.univ_nonempty fun y : V ↦ (∑ b, B x y b * w b) + ψ' x y
  have hM₁_pt (q : Matrix (Fin m) (Fin n) ℝ × ℝ) : M₁ q = X₁ (toPi₁ q) := by
    dsimp only [M₁]; rw [gordonMinMax_finset_eq_inf'_sup' hU hV, finset_inf_sup_eq_univ hU hV]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun x ↦
      congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun y ↦ ?_))
    simp only [A, ψ', toPi₁, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, gordonPrimalKernel_eq_sum]; ring
  have hφ_pt (p : (Fin m → ℝ) × (Fin n → ℝ)) :
      gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 = Y₁ (toPi₂ p) := by
    rw [gordonAuxVal_def, gordonMinMax_finset_eq_inf'_sup' hU hV, finset_inf_sup_eq_univ hU hV]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun x ↦
      congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun y ↦ ?_))
    exact gordonAuxKernel_eq_sum ψ p.1 p.2 x.val y.val
  have hM₁_eq : M₁ = fun q ↦ X₁ (toPi₁ q) := funext hM₁_pt
  have hφ_eq :
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) =
      fun p ↦ Y₁ (toPi₂ p) := funext hφ_pt
  have hX₁_int := integrable_inf_sup_linear_pi_gaussianReal A ψ'
  have hY₁_int := integrable_inf_sup_linear_pi_gaussianReal B ψ'
  have hM₁_int : Integrable M₁ μM :=
    hM₁_eq ▸ (hmp₁.integrable_comp hX₁_int.aestronglyMeasurable).mpr hX₁_int
  have hφ_int : Integrable (fun p ↦ gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) μV :=
    hφ_eq ▸ (hmp₂.integrable_comp hY₁_int.aestronglyMeasurable).mpr hY₁_int
  have hpre₁ {s : Set ℝ} (hs : MeasurableSet s) :
      μM.real (M₁ ⁻¹' s) =
        (Measure.pi fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1).real (X₁ ⁻¹' s) := by
    rw [show M₁ ⁻¹' s = toPi₁ ⁻¹' (X₁ ⁻¹' s) from by ext q; simp [hM₁_pt q]]
    exact hmp₁.measureReal_preimage
      ((continuous_inf_sup_linear A ψ').measurable hs).nullMeasurableSet
  have hpre₂ {s : Set ℝ} (hs : MeasurableSet s) :
      μV.real ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) ⁻¹' s) =
        (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1).real (Y₁ ⁻¹' s) := by
    rw [show (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) ⁻¹' s =
        toPi₂ ⁻¹' (Y₁ ⁻¹' s) from by ext p; simp [hφ_pt p]]
    exact hmp₂.measureReal_preimage
      ((continuous_inf_sup_linear B ψ').measurable hs).nullMeasurableSet
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, hM₁_int, hφ_int, ?_⟩
  · change μM.real (M₁ ⁻¹' Set.Iio c) ≤
        μV.real ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) ⁻¹' Set.Iio c)
    rw [hpre₁ measurableSet_Iio, hpre₂ measurableSet_Iio]
    exact gordon_minmax_measureReal_lt_le A B ψ' hdiag hsame hdiff c
  · change μM.real (M₁ ⁻¹' Set.Iic c) ≤
        μV.real ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) ⁻¹' Set.Iic c)
    rw [hpre₁ measurableSet_Iic, hpre₂ measurableSet_Iic]
    exact gordon_minmax_measureReal_le_le A B ψ' hdiag hsame hdiff c
  · have h1 : ∫ q, M₁ q ∂μM =
        ∫ w, X₁ w ∂(Measure.pi fun _ : (Fin m × Fin n) ⊕ Unit ↦ gaussianReal 0 1) :=
      (integral_congr_ae (ae_of_all _ hM₁_pt)).trans
        (integral_comp_measurePreserving hmp₁ hX₁_int.aestronglyMeasurable)
    have h2 : ∫ p, gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 ∂μV =
        ∫ w, Y₁ w ∂(Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) :=
      (integral_congr_ae (ae_of_all _ hφ_pt)).trans
        (integral_comp_measurePreserving hmp₂ hY₁_int.aestronglyMeasurable)
    rw [h1, h2]; exact gordon_minmax_integral_le A B ψ' hdiag hsame hdiff

private lemma gordon_finset_tail_Iic {m n : ℕ}
    (S : Set (Matrix (Fin m) (Fin n) ℝ)) (T : Set (Matrix (Fin m) (Fin n) ℝ × ℝ))
    (hsub : S ×ˢ Set.Iic (0 : ℝ) ⊆ T) :
    (TauCeti.Probability.stdGaussianMatrix m n).real S ≤
      2 * ((TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1)).real T := by
  have hreal : (TauCeti.Probability.stdGaussianMatrix m n).real S *
      (gaussianReal 0 1).real (Set.Iic 0) ≤
      ((TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1)).real T := by
    have h1 := measureReal_mono
      (μ := (TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1)) hsub
    simpa [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul] using h1
  rw [gaussianReal_zero_one_Iic_zero] at hreal; linarith

private lemma gordonMinMax_add_mul_le_of_nonpos {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} (hU : U.Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin m))} (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) {z : ℝ} (hz : z ≤ 0) :
    gordonMinMax (U : Set _) (V : Set _) (fun x y ↦ gordonPrimalKernel ψ G x y + ‖x‖ * ‖y‖ * z) ≤
      gordonPrimalVal (U : Set _) (V : Set _) ψ G := by
  rw [gordonMinMax_finset_eq_inf'_sup' hU hV, gordonPrimalVal_def,
    gordonMinMax_finset_eq_inf'_sup' hU hV]
  exact inf'_sup'_mono hU hV fun x _ y _ ↦ add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hz)

/-- **Matrix Gordon comparison on finite sets (strict lower tail form).** -/
theorem gordon_finset_measureReal_lt_le {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | gordonPrimalVal (U : Set _) (V : Set _) ψ G < c} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 < c} :=
  (gordon_finset_tail_Iic _ _ fun q hq ↦
    (gordonMinMax_add_mul_le_of_nonpos hU hV ψ q.1 hq.2).trans_lt hq.1).trans
    (mul_le_mul_of_nonneg_left ((gordon_finset_lift U hU V hV ψ).1 c) two_pos.le)

/-- **Matrix Gordon comparison on finite sets (closed lower tail form).** -/
theorem gordon_finset_measureReal_le_le {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | gordonPrimalVal (U : Set _) (V : Set _) ψ G ≤ c} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2 ≤ c} :=
  (gordon_finset_tail_Iic _ _ fun q hq ↦
    (gordonMinMax_add_mul_le_of_nonpos hU hV ψ q.1 hq.2).trans hq.1).trans
    (mul_le_mul_of_nonneg_left ((gordon_finset_lift U hU V hV ψ).2.1 c) two_pos.le)

private lemma integral_abs_gaussianReal_zero_one :
    ∫ z : ℝ, |z| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
  have h := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 1
  simp only [sub_zero, pow_one, NNReal.coe_one, mul_one, Nat.cast_one] at h
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := by rw [Real.sqrt_eq_rpow]
  have hg : Real.Gamma (((1 : ℝ) + 1) / 2) = 1 := by norm_num
  rw [h, h2, hg, mul_one, ← Real.sqrt_div (by positivity)]

private lemma continuous_gordonPrimalVal_finset {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} (hU : U.Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin m))} (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    Continuous (gordonPrimalVal (U : Set _) (V : Set _) ψ) := by
  have heq : gordonPrimalVal (U : Set _) (V : Set _) ψ = fun G ↦
      U.inf' hU fun x ↦ V.sup' hV fun y ↦ gordonPrimalKernel ψ G x y := by
    ext G; rw [gordonPrimalVal_def, gordonMinMax_finset_eq_inf'_sup' hU hV]
  rw [heq]
  refine Continuous.finset_inf'_apply hU fun x _ ↦
    Continuous.finset_sup'_apply hV fun y _ ↦ ?_
  simp_rw [gordonPrimalKernel_eq_sum]; fun_prop

private lemma continuous_gordonAuxVal_finset {m n : ℕ}
    {U : Finset (EuclideanSpace ℝ (Fin n))} (hU : U.Nonempty)
    {V : Finset (EuclideanSpace ℝ (Fin m))} (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) := by
  have heq : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2) = fun p ↦
      U.inf' hU fun x ↦ V.sup' hV fun y ↦ gordonAuxKernel ψ p.1 p.2 x y := by
    ext p; rw [gordonAuxVal_def, gordonMinMax_finset_eq_inf'_sup' hU hV]
  rw [heq]
  refine Continuous.finset_inf'_apply hU fun x _ ↦
    Continuous.finset_sup'_apply hV fun y _ ↦ ?_
  simp_rw [gordonAuxKernel_def, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial]
  fun_prop

private lemma integrable_gordonPrimalVal_finset {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    Integrable (gordonPrimalVal (U : Set _) (V : Set _) ψ)
      (TauCeti.Probability.stdGaussianMatrix m n) := by
  have ⟨y₀, hy₀⟩ := hV
  let R_x : ℝ := U.sup' hU fun x ↦ ‖x‖
  let R_y : ℝ := V.sup' hV fun y ↦ ‖y‖
  let M : ℝ := (U ×ˢ V).sup' (hU.product hV) fun p ↦ |ψ p.1 p.2|
  have hRy : 0 ≤ R_y := (norm_nonneg y₀).trans (Finset.le_sup' (fun y ↦ ‖y‖) hy₀)
  have hSxR : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R_x := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (fun x ↦ ‖x‖) (Finset.mem_coe.mp hx)
  have hSyR : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall 0 R_y := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (fun y ↦ ‖y‖) (Finset.mem_coe.mp hy)
  have hψM : ∀ x ∈ (U : Set _), ∀ y ∈ (V : Set _), |ψ x y| ≤ M := fun x hx y hy ↦ by
    have hmem : (x, y) ∈ U ×ˢ V :=
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩
    exact Finset.le_sup' (fun p : _ × _ ↦ |ψ p.1 p.2|) (b := (x, y)) hmem
  refine (integrable_primal_dom R_x R_y M).mono'
    (continuous_gordonPrimalVal_finset hU hV ψ).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, gordonPrimalVal_def]
  exact abs_gordonMinMax_le_of_abs_le hU hV fun x hx y hy ↦
    primal_abs_bound hRy hSxR hSyR hψM G hx hy

private lemma gordon_finset_integral_le_of_bound {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {k : ℝ} {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    (hpt_norm : ∀ x ∈ U, ∀ y ∈ V, ∀ z : ℝ, ‖x‖ * ‖y‖ * z ≤ k * f z) :
    ∫ p, gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      (∫ G, gordonPrimalVal (U : Set _) (V : Set _) ψ G
          ∂(TauCeti.Probability.stdGaussianMatrix m n)) +
        k * ∫ z : ℝ, f z ∂(gaussianReal 0 1) := by
  obtain ⟨_, _, hM₁_int, _, hlift⟩ := gordon_finset_lift U hU V hV ψ
  have hΦ_int := integrable_gordonPrimalVal_finset U hU V hV ψ
  have h1_int := hΦ_int.comp_fst (ν := gaussianReal 0 1)
  have h2_int := (hf.comp_snd (μ := TauCeti.Probability.stdGaussianMatrix m n)).const_mul k
  have hpt (q : Matrix (Fin m) (Fin n) ℝ × ℝ) :
      gordonMinMax (U : Set _) (V : Set _)
        (fun x y ↦ gordonPrimalKernel ψ q.1 x y + ‖x‖ * ‖y‖ * q.2) ≤
      gordonPrimalVal (U : Set _) (V : Set _) ψ q.1 + k * f q.2 := by
    rw [gordonMinMax_finset_eq_inf'_sup' hU hV, gordonPrimalVal_def,
      gordonMinMax_finset_eq_inf'_sup' hU hV, ← inf'_sup'_add_const hU hV]
    exact inf'_sup'_mono hU hV fun x hx y hy ↦ add_le_add le_rfl (hpt_norm x hx y hy q.2)
  have hint_add : ∫ q : Matrix (Fin m) (Fin n) ℝ × ℝ,
      (gordonPrimalVal (U : Set _) (V : Set _) ψ q.1 + k * f q.2)
      ∂((TauCeti.Probability.stdGaussianMatrix m n).prod (gaussianReal 0 1)) =
      (∫ G, gordonPrimalVal (U : Set _) (V : Set _) ψ G
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) + k * ∫ z : ℝ, f z ∂(gaussianReal 0 1) := by
    rw [integral_add h1_int h2_int, integral_const_mul,
      integral_comp_measurePreserving measurePreserving_fst hΦ_int.aestronglyMeasurable,
      integral_comp_measurePreserving measurePreserving_snd hf.aestronglyMeasurable]
  exact hlift.trans ((integral_mono hM₁_int (h1_int.add h2_int) hpt).trans_eq hint_add)

/-- **Matrix Gordon comparison on finite sets (expectation form with radius remainder).** -/
theorem gordon_finset_integral_le {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {R_x R_y : ℝ}
    (hRx : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R_x)
    (hRy : (V : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall 0 R_y) :
    ∫ p, gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      (∫ G, gordonPrimalVal (U : Set _) (V : Set _) ψ G
          ∂(TauCeti.Probability.stdGaussianMatrix m n)) +
        R_x * R_y * √(2 / Real.pi) := by
  have h := gordon_finset_integral_le_of_bound U hU V hV ψ (k := R_x * R_y)
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1) fun x hx y hy z ↦ by
      have hnx : ‖x‖ ≤ R_x := by simpa [Metric.mem_closedBall, dist_zero_right] using hRx hx
      have hny : ‖y‖ ≤ R_y := by simpa [Metric.mem_closedBall, dist_zero_right] using hRy hy
      exact (mul_le_mul_of_nonneg_left (le_abs_self z)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hnx hny (norm_nonneg _) ((norm_nonneg _).trans hnx))
          (abs_nonneg _))
  rwa [integral_abs_gaussianReal_zero_one] at h

/-- **Matrix Gordon comparison on finite sets (constant-norm exact expectation form).** -/
theorem gordon_finset_integral_le_of_const_norm {m n : ℕ}
    (U : Finset (EuclideanSpace ℝ (Fin n))) (hU : U.Nonempty)
    (V : Finset (EuclideanSpace ℝ (Fin m))) (hV : V.Nonempty)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) {r_x r_y : ℝ}
    (hUx : ∀ x ∈ U, ‖x‖ = r_x) (hVy : ∀ y ∈ V, ‖y‖ = r_y) :
    ∫ p, gordonAuxVal (U : Set _) (V : Set _) ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      ∫ G, gordonPrimalVal (U : Set _) (V : Set _) ψ G
        ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  have h := gordon_finset_integral_le_of_bound U hU V hV ψ (k := r_x * r_y) (f := id)
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl)
    fun x hx y hy _ ↦ by rw [hUx x hx, hVy y hy]; rfl
  simpa [integral_id_gaussianReal] using h

private lemma measureReal_lt_le_of_tendsto {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (Φ_k : ℕ → Ω₁ → ℝ) (hΦ_k : ∀ k, Measurable (Φ_k k)) (Φ : Ω₁ → ℝ) (hΦ : Measurable Φ)
    (φ_k : ℕ → Ω₂ → ℝ) (hφ_k : ∀ k, Measurable (φ_k k)) (φ : Ω₂ → ℝ) (hφ : Measurable φ)
    (hlim₁ : ∀ x, Tendsto (fun k ↦ Φ_k k x) atTop (𝓝 (Φ x)))
    (hlim₂ : ∀ y, Tendsto (fun k ↦ φ_k k y) atTop (𝓝 (φ y)))
    (hle : ∀ k c', μ₁.real {x | Φ_k k x < c'} ≤ 2 * μ₂.real {y | φ_k k y < c'}) (c : ℝ) :
    μ₁.real {x | Φ x < c} ≤ 2 * μ₂.real {y | φ y < c} := by
  have hstep (r : ℕ) : μ₁.real {x | Φ x < c - 3 / (2 * ((r : ℝ) + 1))} ≤
      2 * μ₂.real {y | φ y < c} := by
    let δ : ℝ := 1 / (2 * ((r : ℝ) + 1)); have hδ : 0 < δ := by positivity
    let c' : ℝ := c - 2 * δ
    let E : ℕ → Set Ω₁ := fun N ↦ {x | Φ x < c' - δ} ∩ ⋂ k ∈ Set.Ici N, {x | |Φ_k k x - Φ x| < δ}
    let F : ℕ → Set Ω₂ := fun N ↦ {y | φ y ≤ c' + δ} ∪ ⋃ k ∈ Set.Ici N, {y | δ ≤ |φ_k k y - φ y|}
    have hE_meas (N : ℕ) : MeasurableSet (E N) :=
      (hΦ measurableSet_Iio).inter (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
        (continuous_abs.measurable.comp ((hΦ_k k).sub hΦ)) measurableSet_Iio)
    have hF_meas (N : ℕ) : MeasurableSet (F N) :=
      (hφ measurableSet_Iic).union (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
        (continuous_abs.measurable.comp ((hφ_k k).sub hφ)) measurableSet_Ici)
    have hE_mono : Monotone E := fun M N hMN x hx ↦
      ⟨hx.1, Set.mem_biInter fun k hk ↦ Set.mem_iInter₂.mp hx.2 k (hMN.trans hk)⟩
    have hF_anti : Antitone F := fun M N hMN y hy ↦ by
      rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨k, hk, hky⟩ := Set.mem_iUnion₂.mp hy
        exact Or.inr (Set.mem_biUnion (hMN.trans hk) hky)
    have hE_union : (⋃ N : ℕ, E N) = {x | Φ x < c' - δ} := by
      ext x; simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Ici,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, h, _⟩ ↦ h, fun hx ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim₁ x) δ hδ
      exact ⟨N, hx, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
    have hF_inter : (⋂ N : ℕ, F N) = {y | φ y ≤ c' + δ} := by
      ext y; simp only [Set.mem_iInter, F, Set.mem_union, Set.mem_iUnion, Set.mem_Ici,
        Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h _ ↦ Or.inl h⟩
      by_contra hnot
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim₂ y) δ hδ
      rcases h N with hy | ⟨k, hk, hky⟩
      · exact hnot hy
      · have := hN k hk; rw [Real.dist_eq] at this; linarith
    have hE_lim : Tendsto (fun N ↦ μ₁.real (E N)) atTop (𝓝 (μ₁.real {x | Φ x < c' - δ})) := by
      rw [← hE_union]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ₁ (⋃ N, E N))).comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hE_mono)
    have hF_lim : Tendsto (fun N ↦ μ₂.real (F N)) atTop (𝓝 (μ₂.real {y | φ y ≤ c' + δ})) :=
      tendsto_measureReal_antitone μ₂ F hF_meas hF_anti {y | φ y ≤ c' + δ} hF_inter
    have hN_le (N : ℕ) : μ₁.real (E N) ≤ 2 * μ₂.real (F N) := by
      have hsub₁ : E N ⊆ {x | Φ_k N x < c'} := fun x hx ↦ by
        have h1 : Φ x < c' - δ := hx.1
        have h2 : |Φ_k N x - Φ x| < δ := Set.mem_iInter₂.mp hx.2 N (Set.mem_Ici.mpr le_rfl)
        have h2' : Φ_k N x - Φ x < δ := (abs_lt.mp h2).2
        calc Φ_k N x = (Φ_k N x - Φ x) + Φ x := by ring
          _ < δ + (c' - δ) := add_lt_add h2' h1
          _ = c' := by ring
      have hsub₂ : {y | φ_k N y < c'} ⊆ F N := fun y hy ↦ by
        by_cases hy' : φ y ≤ c' + δ
        · exact Or.inl hy'
        · refine Or.inr (Set.mem_biUnion (Set.mem_Ici.mpr le_rfl) ?_)
          have hy'' : c' + δ < φ y := not_le.mp hy'
          have h1 : φ_k N y < c' := hy
          exact (by linarith : δ ≤ -(φ_k N y - φ y)).trans (neg_le_abs _)
      exact (measureReal_mono hsub₁).trans
        ((hle N c').trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub₂) two_pos.le))
    have hlim_le :=
      le_of_tendsto_of_tendsto hE_lim (hF_lim.const_mul 2) (Eventually.of_forall hN_le)
    have hc1 : c' - δ = c - 3 / (2 * ((r : ℝ) + 1)) := by dsimp [c', δ]; ring
    have hc2 : c' + δ < c := by dsimp [c', δ]; linarith
    rw [hc1] at hlim_le
    exact hlim_le.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono fun y (hy : φ y ≤ c' + δ) ↦ hy.trans_lt hc2) two_pos.le)
  let S : ℕ → Set Ω₁ := fun r ↦ {x | Φ x < c - 3 / (2 * ((r : ℝ) + 1))}
  have hS_mono : Monotone S := fun r₁ r₂ hr x hx ↦ by
    simp only [Set.mem_ofPred_eq, S] at hx ⊢
    have : (r₁ : ℝ) ≤ r₂ := by exact_mod_cast hr
    have hd : 3 / (2 * ((r₂ : ℝ) + 1)) ≤ 3 / (2 * ((r₁ : ℝ) + 1)) := by gcongr
    linarith
  have hS_union : (⋃ r : ℕ, S r) = {x | Φ x < c} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have : (0 : ℝ) ≤ 3 / (2 * ((r : ℝ) + 1)) := by positivity
      linarith
    · obtain ⟨r, hr⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < (c - Φ x) / 2)
      refine ⟨r, ?_⟩
      have hr' : 3 / (2 * ((r : ℝ) + 1)) = (3 / 2) * (1 / ((r : ℝ) + 1)) := by field_simp
      linarith
  have hlim : Tendsto (fun r ↦ μ₁.real (S r)) atTop (𝓝 (μ₁.real {x | Φ x < c})) := by
    rw [← hS_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ₁ (⋃ r, S r))).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hS_mono)
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

private lemma exists_compact_net_seq {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsCompact S) (hS_ne : S.Nonempty) :
    ∃ U : ℕ → Finset E, (∀ k, (U k).Nonempty) ∧ (∀ k, (U k : Set E) ⊆ S) ∧
      ∀ k, ∀ x ∈ S, ∃ u ∈ U k, dist x u < 1 / ((k : ℝ) + 1) := by
  have h : ∀ k : ℕ, ∃ U : Finset E, U.Nonempty ∧ (U : Set E) ⊆ S ∧
      ∀ x ∈ S, ∃ u ∈ U, dist x u < 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_finset_net_isCompact hS hS_ne (by positivity)
  exact ⟨fun k ↦ (h k).choose, fun k ↦ (h k).choose_spec.1,
    fun k ↦ (h k).choose_spec.2.1, fun k ↦ (h k).choose_spec.2.2⟩

private lemma continuous_primalBilinear {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) =
      fun q ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * q.1 j) * q.2 i := by
    ext q
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

private lemma continuous_auxBilinear {m n : ℕ} (g : Fin m → ℝ) (h : Fin n → ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) =
      fun q ↦ ‖q.1‖ * ∑ i : Fin m, g i * q.2 i + ‖q.2‖ * ∑ j : Fin n, h j * q.1 j := by
    ext q
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [heq]; fun_prop

private lemma gordon_compact_measureReal_lt_le_of_nets {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (U : ℕ → Finset (EuclideanSpace ℝ (Fin n)))
    (hU_ne : ∀ k, (U k).Nonempty) (hUS : ∀ k, (U k : Set _) ⊆ S_x)
    (hU_net : ∀ k, ∀ x ∈ S_x, ∃ u ∈ U k, dist x u < 1 / ((k : ℝ) + 1))
    (V : ℕ → Finset (EuclideanSpace ℝ (Fin m)))
    (hV_ne : ∀ k, (V k).Nonempty) (hVS : ∀ k, (V k : Set _) ⊆ S_y)
    (hV_net : ∀ k, ∀ y ∈ S_y, ∃ v ∈ V k, dist y v < 1 / ((k : ℝ) + 1)) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | gordonPrimalVal S_x S_y ψ G < c} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | gordonAuxVal S_x S_y ψ p.1 p.2 < c} := by
  let Φ_k : ℕ → Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun k ↦ gordonPrimalVal (U k : Set _) (V k : Set _) ψ
  let φ_k : ℕ → (Fin m → ℝ) × (Fin n → ℝ) → ℝ :=
    fun k p ↦ gordonAuxVal (U k : Set _) (V k : Set _) ψ p.1 p.2
  have hΦ_k : ∀ k, Measurable (Φ_k k) :=
    fun k ↦ (continuous_gordonPrimalVal_finset (hU_ne k) (hV_ne k) ψ).measurable
  have hφ_k : ∀ k, Measurable (φ_k k) :=
    fun k ↦ (continuous_gordonAuxVal_finset (hU_ne k) (hV_ne k) ψ).measurable
  have hΦ : Measurable (gordonPrimalVal S_x S_y ψ) :=
    (continuous_gordonPrimalVal hSx hSx_ne hSy hSy_ne hψ).measurable
  have hφ : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2) :=
    (continuous_gordonAuxVal hSx hSx_ne hSy hSy_ne hψ).measurable
  have hlim₁ (G : Matrix (Fin m) (Fin n) ℝ) :
      Tendsto (fun k ↦ Φ_k k G) atTop (𝓝 (gordonPrimalVal S_x S_y ψ G)) := by
    simpa only [Φ_k, gordonPrimalVal_def] using tendsto_gordonMinMax_finset hSx hSx_ne hSy hSy_ne
      U hU_ne hUS hU_net V hV_ne hVS hV_net (L := gordonPrimalKernel ψ G)
      ((continuous_primalBilinear G).continuousOn.add hψ)
  have hlim₂ (p : (Fin m → ℝ) × (Fin n → ℝ)) :
      Tendsto (fun k ↦ φ_k k p) atTop (𝓝 (gordonAuxVal S_x S_y ψ p.1 p.2)) := by
    simpa only [φ_k, gordonAuxVal_def] using tendsto_gordonMinMax_finset hSx hSx_ne hSy hSy_ne
      U hU_ne hUS hU_net V hV_ne hVS hV_net (L := gordonAuxKernel ψ p.1 p.2)
      ((continuous_auxBilinear p.1 p.2).continuousOn.add hψ)
  exact measureReal_lt_le_of_tendsto Φ_k hΦ_k (gordonPrimalVal S_x S_y ψ) hΦ
    φ_k hφ_k (fun p ↦ gordonAuxVal S_x S_y ψ p.1 p.2) hφ hlim₁ hlim₂
    (fun k c' ↦ gordon_finset_measureReal_lt_le (U k) (hU_ne k) (V k) (hV_ne k) ψ c') c

/-- **Matrix Gordon comparison on compact sets (strict lower tail form).** -/
theorem gordon_compact_measureReal_lt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | gordonPrimalVal S_x S_y ψ G < c} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | gordonAuxVal S_x S_y ψ p.1 p.2 < c} := by
  obtain ⟨U, hU_ne, hUS, hU_net⟩ := exists_compact_net_seq hSx hSx_ne
  obtain ⟨V, hV_ne, hVS, hV_net⟩ := exists_compact_net_seq hSy hSy_ne
  exact gordon_compact_measureReal_lt_le_of_nets hSx hSx_ne hSy hSy_ne hψ
    U hU_ne hUS hU_net V hV_ne hVS hV_net c

/-- **Matrix Gordon comparison on compact sets (closed lower tail form).** -/
theorem gordon_compact_measureReal_le_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | gordonPrimalVal S_x S_y ψ G ≤ c} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | gordonAuxVal S_x S_y ψ p.1 p.2 ≤ c} :=
  le_of_tendsto_of_tendsto
    (tendsto_measureReal_Iic_of_lt _
      (continuous_gordonPrimalVal hSx hSx_ne hSy hSy_ne hψ).measurable c)
    ((tendsto_measureReal_Iic_of_lt _
      (continuous_gordonAuxVal hSx hSx_ne hSy hSy_ne hψ).measurable c).const_mul 2)
    (Eventually.of_forall fun k ↦
      gordon_compact_measureReal_lt_le hSx hSx_ne hSy hSy_ne hψ (c + 1 / ((k : ℝ) + 1)))

private lemma tendsto_compact_integrals {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (U : ℕ → Finset (EuclideanSpace ℝ (Fin n)))
    (hU_ne : ∀ k, (U k).Nonempty) (hUS : ∀ k, (U k : Set _) ⊆ S_x)
    (hU_net : ∀ k, ∀ x ∈ S_x, ∃ u ∈ U k, dist x u < 1 / ((k : ℝ) + 1))
    (V : ℕ → Finset (EuclideanSpace ℝ (Fin m)))
    (hV_ne : ∀ k, (V k).Nonempty) (hVS : ∀ k, (V k : Set _) ⊆ S_y)
    (hV_net : ∀ k, ∀ y ∈ S_y, ∃ v ∈ V k, dist y v < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k ↦ ∫ G, gordonPrimalVal (U k : Set _) (V k : Set _) ψ G
        ∂(TauCeti.Probability.stdGaussianMatrix m n)) atTop
      (𝓝 (∫ G, gordonPrimalVal S_x S_y ψ G ∂(TauCeti.Probability.stdGaussianMatrix m n))) ∧
    Tendsto (fun k ↦ ∫ p, gordonAuxVal (U k : Set _) (V k : Set _) ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))) atTop
      (𝓝 (∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))) := by
  obtain ⟨R_x, R_y, M, hRx, hRy, _, hSxR, hSyR, hψM⟩ := compact_primal_bounds hSx hSy hψ
  refine ⟨?_, ?_⟩
  · refine tendsto_integral_of_dominated_convergence
      (fun G ↦ (∑ i : Fin m, ∑ j : Fin n, (R_y * R_x) * |G i j|) + M)
      (fun k ↦ (continuous_gordonPrimalVal_finset (hU_ne k) (hV_ne k) ψ).aestronglyMeasurable)
      (integrable_primal_dom R_x R_y M)
      (fun k ↦ ae_of_all _ fun G ↦ ?_) (ae_of_all _ fun G ↦ ?_)
    · rw [Real.norm_eq_abs, gordonPrimalVal_def]
      exact abs_gordonMinMax_le_of_abs_le (hU_ne k) (hV_ne k) fun x hx y hy ↦
        primal_abs_bound hRy hSxR hSyR hψM G (hUS k hx) (hVS k hy)
    · simpa only [gordonPrimalVal_def] using tendsto_gordonMinMax_finset hSx hSx_ne hSy hSy_ne
        U hU_ne hUS hU_net V hV_ne hVS hV_net (L := gordonPrimalKernel ψ G)
        ((continuous_primalBilinear G).continuousOn.add hψ)
  · refine tendsto_integral_of_dominated_convergence
      (fun p ↦ (R_x * R_y) * ((∑ i : Fin m, |p.1 i|) + ∑ j : Fin n, |p.2 j|) + M)
      (fun k ↦ (continuous_gordonAuxVal_finset (hU_ne k) (hV_ne k) ψ).aestronglyMeasurable)
      (integrable_aux_dom R_x R_y M)
      (fun k ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
    · rw [Real.norm_eq_abs, gordonAuxVal_def]
      exact abs_gordonMinMax_le_of_abs_le (hU_ne k) (hV_ne k) fun x hx y hy ↦
        aux_abs_bound hRx hRy hSxR hSyR hψM p.1 p.2 (hUS k hx) (hVS k hy)
    · simpa only [gordonAuxVal_def] using tendsto_gordonMinMax_finset hSx hSx_ne hSy hSy_ne
        U hU_ne hUS hU_net V hV_ne hVS hV_net (L := gordonAuxKernel ψ p.1 p.2)
        ((continuous_auxBilinear p.1 p.2).continuousOn.add hψ)

/-- **Matrix Gordon comparison on compact sets (expectation form with radius remainder).** -/
theorem gordon_compact_integral_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y) :
    ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      (∫ G, gordonPrimalVal S_x S_y ψ G ∂(TauCeti.Probability.stdGaussianMatrix m n)) +
        R_x * R_y * √(2 / Real.pi) := by
  obtain ⟨U, hU_ne, hUS, hU_net⟩ := exists_compact_net_seq hSx hSx_ne
  obtain ⟨V, hV_ne, hVS, hV_net⟩ := exists_compact_net_seq hSy hSy_ne
  have hlim := tendsto_compact_integrals hSx hSx_ne hSy hSy_ne hψ U hU_ne hUS hU_net
    V hV_ne hVS hV_net
  exact le_of_tendsto_of_tendsto hlim.2 (hlim.1.add_const _)
    (Eventually.of_forall fun k ↦ gordon_finset_integral_le (U k) (hU_ne k) (V k) (hV_ne k) ψ
      ((hUS k).trans hRx) ((hVS k).trans hRy))

/-- **Matrix Gordon comparison on compact sets (constant-norm exact expectation form).** -/
theorem gordon_compact_integral_le_of_const_norm {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) {r_x r_y : ℝ}
    (hUx : ∀ x ∈ S_x, ‖x‖ = r_x) (hVy : ∀ y ∈ S_y, ‖y‖ = r_y) :
    ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      ∫ G, gordonPrimalVal S_x S_y ψ G ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  obtain ⟨U, hU_ne, hUS, hU_net⟩ := exists_compact_net_seq hSx hSx_ne
  obtain ⟨V, hV_ne, hVS, hV_net⟩ := exists_compact_net_seq hSy hSy_ne
  have hlim := tendsto_compact_integrals hSx hSx_ne hSy hSy_ne hψ U hU_ne hUS hU_net
    V hV_ne hVS hV_net
  exact le_of_tendsto_of_tendsto hlim.2 hlim.1 (Eventually.of_forall fun k ↦
    gordon_finset_integral_le_of_const_norm (U k) (hU_ne k) (V k) (hV_ne k) ψ
      (fun x hx ↦ hUx x (hUS k hx)) (fun y hy ↦ hVy y (hVS k hy)))

end MatrixGordon

/-! ### Sharpness witnesses -/

section Witnesses

private lemma integral_max_zero_gaussianReal :
    ∫ z : ℝ, max z 0 ∂(gaussianReal 0 1) = 1 / √(2 * Real.pi) := by
  have heq : (fun z : ℝ ↦ max z 0) = fun z ↦ (1 / 2 : ℝ) * (|z| + z) := funext fun z ↦ by
    rcases le_total z 0 with hz | hz
    · simp [hz, abs_of_nonpos hz]
    · simp [hz, abs_of_nonneg hz]; ring
  have hid_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  rw [heq, integral_const_mul, integral_add (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
      hid_int, integral_abs_gaussianReal_zero_one, integral_id_gaussianReal, add_zero]
  rw [Real.sqrt_div two_pos.le, Real.sqrt_mul two_pos.le]
  have h2 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp; rw [Real.sq_sqrt two_pos.le]

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))]

private lemma measurePreserving_entry00 :
    MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (TauCeti.Probability.stdGaussianMatrix 1 1) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 1)

private lemma measurePreserving_sum_div_sqrt_two :
    MeasurePreserving (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0 + p.2 0) / √2)
      ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) (gaussianReal 0 1) := by
  have h1 := (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1)).prod
    (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1))
  have h2 := measurePreserving_fst.comp
    (TauCeti.Probability.measurePreserving_reflection_gaussianReal (Real.pi / 4))
  convert h2.comp h1 using 1
  funext ⟨g, h⟩
  simp only [Function.comp_apply, Prod.map_apply, MeasurableEquiv.piUnique_apply,
    Fin.default_eq_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp; rw [Real.sq_sqrt two_pos.le]

/-- Sharpness witness for the radius remainder in `gordon_compact_integral_le` (`m = n = 1`). -/
theorem gordon_one_one_expectation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let S_x : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    let S_y : Set (EuclideanSpace ℝ (Fin 1)) := {0, e₀}
    let Φ := gordonPrimalVal S_x S_y (fun _ _ ↦ 0)
    let φ := fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2
    IsCompact S_x ∧ S_x.Nonempty ∧ IsCompact S_y ∧ S_y.Nonempty ∧
      S_x ⊆ Metric.closedBall 0 1 ∧ S_y ⊆ Metric.closedBall 0 1 ∧
      (∫ G, Φ G ∂(TauCeti.Probability.stdGaussianMatrix 1 1) = 1 / √(2 * Real.pi)) ∧
      (∫ p, φ p ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) = 1 / √Real.pi) ∧
      (∫ G, Φ G ∂(TauCeti.Probability.stdGaussianMatrix 1 1) <
        ∫ p, φ p ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1))) ∧
      (∫ p, φ p ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) ≤
        (∫ G, Φ G ∂(TauCeti.Probability.stdGaussianMatrix 1 1)) + 1 * 1 * √(2 / Real.pi)) := by
  intro e₀ S_x S_y Φ φ
  have hSx_c : IsCompact S_x := isCompact_singleton
  have hSy_c : IsCompact S_y := isCompact_singleton.insert 0
  have hSxR : S_x ⊆ Metric.closedBall 0 1 := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_zero_right,
      norm_single_zero_one]
  have hSyR : S_y ⊆ Metric.closedBall 0 1 := by
    rintro y (rfl | rfl)
    · simp
    · rw [Metric.mem_closedBall, dist_zero_right, norm_single_zero_one]
  have hU_coe : (({e₀} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) = S_x :=
    Finset.coe_singleton e₀
  have hV_coe : (({0, e₀} : Finset (EuclideanSpace ℝ (Fin 1))) : Set _) = S_y := by
    rw [Finset.coe_insert, Finset.coe_singleton]
  have hΦ_eq (G : Matrix (Fin 1) (Fin 1) ℝ) : Φ G = max (G 0 0) 0 := by
    dsimp only [Φ]
    rw [← hU_coe, ← hV_coe, gordonPrimalVal_def,
      gordonMinMax_finset_eq_inf'_sup' (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _)]
    simp [gordonPrimalKernel_eq_sum, Fintype.sum_prod_type, e₀, sup_comm]
  have hφ_eq (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : φ p = √2 * max ((p.1 0 + p.2 0) / √2) 0 := by
    dsimp only [φ]
    rw [← hU_coe, ← hV_coe, gordonAuxVal_def,
      gordonMinMax_finset_eq_inf'_sup' (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _)]
    have hmax_eq : max (p.1 0 + p.2 0) 0 = √2 * max ((p.1 0 + p.2 0) / √2) 0 := by
      rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2),
        mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos), mul_zero]
    rw [← hmax_eq]
    simp [gordonAuxKernel_def, PiLp.inner_apply, e₀, sup_comm]
  have hmax_cont : Continuous (fun z : ℝ ↦ max z 0) := by fun_prop
  have hIΦ : ∫ G, Φ G ∂(TauCeti.Probability.stdGaussianMatrix 1 1) = 1 / √(2 * Real.pi) := by
    simp_rw [hΦ_eq]
    exact (integral_comp_measurePreserving measurePreserving_entry00
      hmax_cont.aestronglyMeasurable).trans integral_max_zero_gaussianReal
  have hIφ : ∫ p, φ p ∂((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) = 1 / √Real.pi := by
    simp_rw [hφ_eq, integral_const_mul]
    rw [integral_comp_measurePreserving measurePreserving_sum_div_sqrt_two
        hmax_cont.aestronglyMeasurable,
      integral_max_zero_gaussianReal, Real.sqrt_mul two_pos.le]
    have h2 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    field_simp
  have hlt : 1 / √(2 * Real.pi) < 1 / √Real.pi := by
    refine one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr Real.pi_pos) ?_
    rw [Real.sqrt_mul two_pos.le]
    exact lt_mul_of_one_lt_left (Real.sqrt_pos.mpr Real.pi_pos)
      ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  refine ⟨hSx_c, ⟨e₀, rfl⟩, hSy_c, ⟨0, Or.inl rfl⟩, hSxR, hSyR, hIΦ, hIφ, ?_, ?_⟩
  · linarith
  · exact gordon_compact_integral_le hSx_c ⟨e₀, rfl⟩ hSy_c ⟨0, Or.inl rfl⟩
      continuousOn_const hSxR hSyR

/-- Sharpness witness for the factor `2` in `gordon_compact_measureReal_lt_le` (`m = n = 1`). -/
theorem gordon_prob_factor_one_sharp_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let S_x : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    let S_y : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    (∀ x ∈ S_x, ‖x‖ = 1) ∧ (∀ y ∈ S_y, ‖y‖ = 1) ∧
      ((TauCeti.Probability.stdGaussianMatrix 1 1).real
          {G | gordonPrimalVal S_x S_y (fun _ _ ↦ 0) G < 1} = 1 - gaussianQ 1) ∧
      (((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real
          {p | gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2 < 1} = 1 - gaussianQ (1 / √2)) ∧
      (((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real
          {p | gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2 < 1} <
        (TauCeti.Probability.stdGaussianMatrix 1 1).real
          {G | gordonPrimalVal S_x S_y (fun _ _ ↦ 0) G < 1}) ∧
      ((TauCeti.Probability.stdGaussianMatrix 1 1).real
          {G | gordonPrimalVal S_x S_y (fun _ _ ↦ 0) G < 1} ≤
        2 * ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real
          {p | gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2 < 1}) := by
  intro e₀ S_x S_y
  have hnorm : ∀ x ∈ S_x, ‖x‖ = 1 := fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ norm_single_zero_one
  have hΦ_eq (G : Matrix (Fin 1) (Fin 1) ℝ) : gordonPrimalVal S_x S_y (fun _ _ ↦ 0) G = G 0 0 := by
    simp [S_x, S_y, gordonPrimalKernel_eq_sum, Fintype.sum_prod_type, e₀]
  have hφ_eq (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
      gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2 = p.1 0 + p.2 0 := by
    simp [S_x, S_y, gordonAuxKernel_def, PiLp.inner_apply, e₀]
  have hIio (x : ℝ) : (gaussianReal 0 1).real (Set.Iio x) = 1 - gaussianQ x := by
    have hmap : ((gaussianReal 0 1).map (fun z : ℝ ↦ -z)).real (Set.Iio x) =
        (gaussianReal 0 1).real (Set.Iio x) := by
      rw [IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp)]
    rw [← hmap, Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hpre : (fun z : ℝ ↦ -z) ⁻¹' Set.Iio x = Set.Ioi (-x) := by ext z; simp
    rw [hpre, ← Measure.real_def, ← gaussianQ_eq_measureReal_Ioi, gaussianQ_neg]
  have hP1 : (TauCeti.Probability.stdGaussianMatrix 1 1).real
      {G | gordonPrimalVal S_x S_y (fun _ _ ↦ 0) G < 1} = 1 - gaussianQ 1 := by
    simp_rw [hΦ_eq]
    have hpre : {G : Matrix (Fin 1) (Fin 1) ℝ | G 0 0 < 1} =
        (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) ⁻¹' Set.Iio 1 := rfl
    rw [hpre,
      measurePreserving_entry00.measureReal_preimage measurableSet_Iio.nullMeasurableSet, hIio]
  have hP2 : ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real
      {p | gordonAuxVal S_x S_y (fun _ _ ↦ 0) p.1 p.2 < 1} = 1 - gaussianQ (1 / √2) := by
    simp_rw [hφ_eq]
    have hpre : {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.1 0 + p.2 0 < 1} =
        (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0 + p.2 0) / √2) ⁻¹' Set.Iio (1 / √2) := by
      ext p; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
      exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr two_pos)).symm
    rw [hpre,
      measurePreserving_sum_div_sqrt_two.measureReal_preimage measurableSet_Iio.nullMeasurableSet,
      hIio]
  have hstrict : 1 - gaussianQ (1 / √2) < 1 - gaussianQ 1 := by
    have hlt : 1 / √2 < (1 : ℝ) := (div_lt_one (Real.sqrt_pos.mpr two_pos)).mpr
      ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
    linarith [strictAnti_gaussianQ hlt]
  refine ⟨hnorm, hnorm, hP1, hP2, hP2.symm ▸ hP1.symm ▸ hstrict, ?_⟩
  exact gordon_compact_measureReal_lt_le isCompact_singleton ⟨e₀, rfl⟩
    isCompact_singleton ⟨e₀, rfl⟩ continuousOn_const 1

end Witnesses

end ProbabilityTheory

end
