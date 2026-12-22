module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Assouad Spectrum, Upper Assouad Spectrum, and Quasi-Assouad Dimension: Foundations

Defines `Metric.assouadSpectrum`, `Metric.upperAssouadSpectrum`, `Metric.quasiAssouadDim`,
`Metric.assouadPhaseTransition`, and `Metric.HasThreeParameterAssouadSpectrum` on pseudometric
spaces, establishing monotonicity, finite-set vanishing, the Hausdorff--box--spectrum--Assouad
hierarchy, internal and open-ball equivalences, closure/union/bi-Lipschitz invariance, and exact
evaluations and non-vacuity witnesses on $[0, 1]$ and $\mathbb{R}$.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

private lemma nnreal_rpow_pos {x : ℝ≥0} (hx : 0 < x) (p : ℝ) : 0 < x ^ p := by
  rw [← NNReal.coe_pos, NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hx p

private lemma rpow_inv_le_self {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {R : ℝ≥0}
    (hR0 : 0 < R) (hR1 : R ≤ 1) : R ^ θ⁻¹ ≤ R := by
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
  simpa using Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1
    ((one_le_inv₀ hθ.1).mpr hθ.2.le)

private lemma pos_of_pos_le_rpow_inv {θ : ℝ} (hθ : 0 < θ) {r R : ℝ≥0}
    (hr0 : 0 < r) (hrR : r ≤ R ^ θ⁻¹) : 0 < R :=
  pos_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; rw [NNReal.zero_rpow (inv_ne_zero hθ.ne')] at hrR; exact (hr0.trans_le hrR).false

private lemma scale_div_mul_rpow (a C R r s : ℝ≥0) :
    C * ((a * R) / r) ^ (s : ℝ) = (a ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) := by
  rw [mul_div_assoc, NNReal.mul_rpow]; ring

private lemma finset_biUnion_sup_of_union {α ι : Type*} (f : Set α → ℝ≥0∞) (h0 : f ∅ = 0)
    (hu : ∀ A B, f (A ∪ B) = max (f A) (f B)) (F : Finset ι) (S : ι → Set α) :
    f (⋃ i ∈ F, S i) = F.sup fun i ↦ f (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [h0]
  | @insert a F ha ih => rw [Finset.set_biUnion_insert, Finset.sup_insert, hu, ih]

/-! ### Definitions and Foundational API -/

section Definitions
variable {X : Type*} [PseudoMetricSpace X]

/-- $(C, \theta, s)$-Assouad spectrum scaling of a bounded subset $A \subseteq X$. -/
def HasAssouadSpectrumScaling (C : ℝ≥0) (θ : ℝ) (s : ℝ≥0) (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
    (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
      ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))

/-- The Assouad spectrum $\dim_{\mathrm{A}}^\theta(A) \in [0, \infty]$ at parameter $\theta$. -/
noncomputable def assouadSpectrum (θ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasAssouadSpectrumScaling C θ s A), (s : ℝ≥0∞)

/-- $(C, \theta, s)$-upper Assouad spectrum scaling of a bounded subset $A \subseteq X$. -/
def HasUpperAssouadSpectrumScaling (C : ℝ≥0) (θ : ℝ) (s : ℝ≥0) (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ 1 →
    (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))

/-- The upper Assouad spectrum $\overline{\dim}_{\mathrm{A}}^\theta(A) \in [0, \infty]$. -/
noncomputable def upperAssouadSpectrum (θ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasUpperAssouadSpectrumScaling C θ s A), (s : ℝ≥0∞)

/-- The quasi-Assouad dimension $\dim_{\mathrm{qA}}(A) = \sup_{\theta \in (0, 1)}
\overline{\dim}_{\mathrm{A}}^\theta(A)$. -/
noncomputable def quasiAssouadDim (A : Set X) : ℝ≥0∞ :=
  ⨆ θ ∈ Ioo (0 : ℝ) 1, upperAssouadSpectrum θ A

/-- The Assouad phase transition $\theta_A \in [0, 1]$ of $A \subseteq X$. -/
noncomputable def assouadPhaseTransition (A : Set X) : ℝ :=
  sInf (insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | assouadSpectrum θ A = quasiAssouadDim A})

/-- The three-parameter Assouad spectrum property of $A \subseteq X$. -/
def HasThreeParameterAssouadSpectrum (A : Set X) : Prop :=
  upperBoxDim A = quasiAssouadDim A ∨
    (∀ θ ∈ Ioo (0 : ℝ) 1, (assouadSpectrum θ A).toReal =
      min ((upperBoxDim A).toReal +
        ((1 - assouadPhaseTransition A) * θ / ((1 - θ) * assouadPhaseTransition A)) *
          ((quasiAssouadDim A).toReal - (upperBoxDim A).toReal))
        (quasiAssouadDim A).toReal)

section BasicAPI
variable {C C' : ℝ≥0} {θ : ℝ} {s : ℝ≥0} {A : Set X}

theorem hasAssouadSpectrumScaling_def :
    HasAssouadSpectrumScaling C θ s A =
      (Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
        (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))) := rfl

@[simp, grind =] theorem hasAssouadSpectrumScaling_iff :
    HasAssouadSpectrumScaling C θ s A ↔
      Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
        (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ)) := Iff.rfl

theorem assouadSpectrum_def (θ : ℝ) (A : Set X) :
    assouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasAssouadSpectrumScaling C θ s A), (s : ℝ≥0∞) := rfl

theorem assouadSpectrum_le_of_hasAssouadSpectrumScaling (h : HasAssouadSpectrumScaling C θ s A) :
    assouadSpectrum θ A ≤ s := iInf₂_le s ⟨C, h⟩

theorem le_assouadSpectrum_iff {t : ℝ≥0∞} :
    t ≤ assouadSpectrum θ A ↔ ∀ s C : ℝ≥0, HasAssouadSpectrumScaling C θ s A → t ≤ s := by
  simp only [assouadSpectrum, le_iInf_iff, exists_imp]

theorem exists_hasAssouadSpectrumScaling_of_assouadSpectrum_lt {t : ℝ≥0∞}
    (ht : assouadSpectrum θ A < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ ∃ C : ℝ≥0, HasAssouadSpectrumScaling C θ s A := by
  simp only [assouadSpectrum, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hCs, hst⟩; exact ⟨s, hst, hCs⟩

theorem HasAssouadSpectrumScaling.mono_const (h : HasAssouadSpectrumScaling C θ s A)
    (hC : C ≤ C') : HasAssouadSpectrumScaling C' θ s A :=
  ⟨h.1, fun _ hx _ hR0 hR1 ↦
    (h.2 hx hR0 hR1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hC zero_le))⟩

theorem HasAssouadSpectrumScaling.mono_exp {s₁ s₂ : ℝ≥0} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hs : s₁ ≤ s₂)
    (h : HasAssouadSpectrumScaling C θ s₁ A) : HasAssouadSpectrumScaling C θ s₂ A :=
  ⟨h.1, fun _ hx _ hR0 hR1 ↦ (h.2 hx hR0 hR1).trans (ENNReal.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow_of_exponent_le
      ((one_le_div (nnreal_rpow_pos hR0 _)).mpr (rpow_inv_le_self hθ hR0 hR1)) hs) zero_le))⟩

theorem hasUpperAssouadSpectrumScaling_def :
    HasUpperAssouadSpectrumScaling C θ s A =
      (Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ 1 →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))) := rfl

@[simp, grind =] theorem hasUpperAssouadSpectrumScaling_iff :
    HasUpperAssouadSpectrumScaling C θ s A ↔
      Bornology.IsBounded A ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ 1 →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ)) := Iff.rfl

theorem upperAssouadSpectrum_def (θ : ℝ) (A : Set X) :
    upperAssouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasUpperAssouadSpectrumScaling C θ s A), (s : ℝ≥0∞) := rfl

theorem upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling
    (h : HasUpperAssouadSpectrumScaling C θ s A) : upperAssouadSpectrum θ A ≤ s := iInf₂_le s ⟨C, h⟩

theorem le_upperAssouadSpectrum_iff {t : ℝ≥0∞} :
    t ≤ upperAssouadSpectrum θ A ↔
      ∀ s C : ℝ≥0, HasUpperAssouadSpectrumScaling C θ s A → t ≤ s := by
  simp only [upperAssouadSpectrum, le_iInf_iff, exists_imp]

theorem exists_hasUpperAssouadSpectrumScaling_of_upperAssouadSpectrum_lt {t : ℝ≥0∞}
    (ht : upperAssouadSpectrum θ A < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ ∃ C : ℝ≥0, HasUpperAssouadSpectrumScaling C θ s A := by
  simp only [upperAssouadSpectrum, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hCs, hst⟩; exact ⟨s, hst, hCs⟩

theorem HasUpperAssouadSpectrumScaling.mono_const (h : HasUpperAssouadSpectrumScaling C θ s A)
    (hC : C ≤ C') : HasUpperAssouadSpectrumScaling C' θ s A :=
  ⟨h.1, fun _ hx _ _ hr0 hrR hR1 ↦
    (h.2 hx hr0 hrR hR1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hC zero_le))⟩

theorem HasUpperAssouadSpectrumScaling.mono_exp {s₁ s₂ : ℝ≥0} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hs : s₁ ≤ s₂) (h : HasUpperAssouadSpectrumScaling C θ s₁ A) :
    HasUpperAssouadSpectrumScaling C θ s₂ A :=
  ⟨h.1, fun _ hx _ _ hr0 hrR hR1 ↦ (h.2 hx hr0 hrR hR1).trans (ENNReal.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow_of_exponent_le
      ((one_le_div hr0).mpr (hrR.trans (rpow_inv_le_self hθ
        (pos_of_pos_le_rpow_inv hθ.1 hr0 hrR) hR1))) hs) zero_le))⟩

theorem quasiAssouadDim_def (A : Set X) :
    quasiAssouadDim A = ⨆ θ ∈ Ioo (0 : ℝ) 1, upperAssouadSpectrum θ A := rfl

theorem upperAssouadSpectrum_le_quasiAssouadDim {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    upperAssouadSpectrum θ A ≤ quasiAssouadDim A :=
  le_iSup₂ (f := fun (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1) ↦ upperAssouadSpectrum θ A) θ hθ

theorem quasiAssouadDim_le_iff {t : ℝ≥0∞} {A : Set X} :
    quasiAssouadDim A ≤ t ↔ ∀ θ ∈ Ioo (0 : ℝ) 1, upperAssouadSpectrum θ A ≤ t := iSup₂_le_iff

theorem lt_quasiAssouadDim_iff {t : ℝ≥0∞} {A : Set X} :
    t < quasiAssouadDim A ↔ ∃ θ ∈ Ioo (0 : ℝ) 1, t < upperAssouadSpectrum θ A := by
  simp only [quasiAssouadDim, lt_iSup_iff, exists_prop]

theorem assouadPhaseTransition_def (A : Set X) :
    assouadPhaseTransition A =
      sInf (insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | assouadSpectrum θ A = quasiAssouadDim A}) := rfl

/-- The Assouad phase transition lies in $[0, 1]$. -/
theorem assouadPhaseTransition_mem_Icc (A : Set X) :
    assouadPhaseTransition A ∈ Icc (0 : ℝ) 1 := by
  have hlb : ∀ θ ∈ insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | assouadSpectrum θ A = quasiAssouadDim A},
      (0 : ℝ) ≤ θ := by rintro θ (rfl | ⟨hθ, _⟩); exacts [zero_le_one, hθ.1.le]
  exact ⟨le_csInf ⟨1, mem_insert 1 _⟩ hlb, csInf_le ⟨0, hlb⟩ (mem_insert 1 _)⟩

theorem hasThreeParameterAssouadSpectrum_def (A : Set X) :
    HasThreeParameterAssouadSpectrum A =
      (upperBoxDim A = quasiAssouadDim A ∨
        (∀ θ ∈ Ioo (0 : ℝ) 1, (assouadSpectrum θ A).toReal =
          min ((upperBoxDim A).toReal +
            ((1 - assouadPhaseTransition A) * θ / ((1 - θ) * assouadPhaseTransition A)) *
              ((quasiAssouadDim A).toReal - (upperBoxDim A).toReal))
            (quasiAssouadDim A).toReal)) := rfl

@[grind =] theorem hasThreeParameterAssouadSpectrum_iff (A : Set X) :
    HasThreeParameterAssouadSpectrum A ↔
      upperBoxDim A = quasiAssouadDim A ∨
        (∀ θ ∈ Ioo (0 : ℝ) 1, (assouadSpectrum θ A).toReal =
          min ((upperBoxDim A).toReal +
            ((1 - assouadPhaseTransition A) * θ / ((1 - θ) * assouadPhaseTransition A)) *
              ((quasiAssouadDim A).toReal - (upperBoxDim A).toReal))
            (quasiAssouadDim A).toReal) := Iff.rfl

theorem assouadSpectrum_eq_top_of_not_isBounded (hA : ¬ Bornology.IsBounded A) (θ : ℝ) :
    assouadSpectrum θ A = ⊤ := by
  simp only [assouadSpectrum, iInf_eq_top]; rintro s ⟨C, hC⟩; exact (hA hC.1).elim

theorem upperAssouadSpectrum_eq_top_of_not_isBounded (hA : ¬ Bornology.IsBounded A) (θ : ℝ) :
    upperAssouadSpectrum θ A = ⊤ := by
  simp only [upperAssouadSpectrum, iInf_eq_top]; rintro s ⟨C, hC⟩; exact (hA hC.1).elim

theorem quasiAssouadDim_eq_top_of_not_isBounded (hA : ¬ Bornology.IsBounded A) :
    quasiAssouadDim A = ⊤ :=
  top_unique <| (upperAssouadSpectrum_eq_top_of_not_isBounded hA (1 / 2)).symm.trans_le
    (upperAssouadSpectrum_le_quasiAssouadDim (by norm_num) A)

end BasicAPI
end Definitions

/-! ### Monotonicity, Finite Sets, Parameter Monotonicity, and Dimension Hierarchy -/

section MonotonicityAndHierarchy
variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {C s : ℝ≥0} {θ : ℝ}

theorem HasAssouadSpectrumScaling.mono_set (h : HasAssouadSpectrumScaling C θ s B)
    (hAB : A ⊆ B) : HasAssouadSpectrumScaling C θ s A :=
  ⟨h.1.subset hAB, fun _ hx _ hR0 hR1 ↦ (ENat.toENNReal_mono (externalCoveringNumber_mono_set
    (inter_subset_inter_left _ hAB))).trans (h.2 (hAB hx) hR0 hR1)⟩

@[gcongr] theorem assouadSpectrum_mono (θ : ℝ) (hAB : A ⊆ B) :
    assouadSpectrum θ A ≤ assouadSpectrum θ B :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadSpectrum_le_of_hasAssouadSpectrumScaling (hC.mono_set hAB)

theorem HasUpperAssouadSpectrumScaling.mono_set (h : HasUpperAssouadSpectrumScaling C θ s B)
    (hAB : A ⊆ B) : HasUpperAssouadSpectrumScaling C θ s A :=
  ⟨h.1.subset hAB, fun _ hx _ _ hr0 hrR hR1 ↦ (ENat.toENNReal_mono (externalCoveringNumber_mono_set
    (inter_subset_inter_left _ hAB))).trans (h.2 (hAB hx) hr0 hrR hR1)⟩

@[gcongr] theorem upperAssouadSpectrum_mono (θ : ℝ) (hAB : A ⊆ B) :
    upperAssouadSpectrum θ A ≤ upperAssouadSpectrum θ B :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦
    upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling (hC.mono_set hAB)

@[gcongr] theorem quasiAssouadDim_mono (hAB : A ⊆ B) : quasiAssouadDim A ≤ quasiAssouadDim B :=
  iSup₂_le fun θ hθ ↦
    (upperAssouadSpectrum_mono θ hAB).trans (upperAssouadSpectrum_le_quasiAssouadDim hθ B)

/-- Every finite subset $A \subseteq X$ has upper Assouad spectrum $0$. -/
theorem _root_.Set.Finite.upperAssouadSpectrum_eq_zero (hA : A.Finite) (θ : ℝ) :
    upperAssouadSpectrum θ A = 0 := by
  refine le_antisymm ?_ zero_le
  suffices h0 : HasUpperAssouadSpectrumScaling hA.toFinset.card θ 0 A from by
    simpa only [ENNReal.coe_zero] using upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling h0
  exact ⟨hA.isBounded, fun _ _ _ _ _ _ _ ↦ by
    simpa only [NNReal.coe_zero, NNReal.rpow_zero, mul_one, ENNReal.coe_natCast,
      ENat.toENNReal_le_natCast] using (externalCoveringNumber_le_encard_self _).trans
        ((encard_le_encard inter_subset_left).trans_eq hA.encard_eq_coe_toFinset_card)⟩

theorem HasUpperAssouadSpectrumScaling.hasAssouadSpectrumScaling
    (h : HasUpperAssouadSpectrumScaling C θ s A) : HasAssouadSpectrumScaling C θ s A :=
  ⟨h.1, fun _ hx _ hR0 hR1 ↦ h.2 hx (nnreal_rpow_pos hR0 _) le_rfl hR1⟩

/-- For every $\theta \in \mathbb{R}$ and $A \subseteq X$,
$\dim_{\mathrm{A}}^\theta(A) \le \overline{\dim}_{\mathrm{A}}^\theta(A)$. -/
theorem assouadSpectrum_le_upperAssouadSpectrum (θ : ℝ) (A : Set X) :
    assouadSpectrum θ A ≤ upperAssouadSpectrum θ A :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦
    assouadSpectrum_le_of_hasAssouadSpectrumScaling hC.hasAssouadSpectrumScaling

theorem _root_.Set.Finite.assouadSpectrum_eq_zero (hA : A.Finite) (θ : ℝ) :
    assouadSpectrum θ A = 0 :=
  le_antisymm ((assouadSpectrum_le_upperAssouadSpectrum θ A).trans_eq
    (hA.upperAssouadSpectrum_eq_zero θ)) zero_le

@[simp] theorem assouadSpectrum_empty (θ : ℝ) : assouadSpectrum θ (∅ : Set X) = 0 :=
  finite_empty.assouadSpectrum_eq_zero θ

@[simp] theorem assouadSpectrum_singleton (θ : ℝ) (x : X) :
    assouadSpectrum θ ({x} : Set X) = 0 := (finite_singleton x).assouadSpectrum_eq_zero θ

@[simp] theorem upperAssouadSpectrum_empty (θ : ℝ) : upperAssouadSpectrum θ (∅ : Set X) = 0 :=
  finite_empty.upperAssouadSpectrum_eq_zero θ

@[simp] theorem upperAssouadSpectrum_singleton (θ : ℝ) (x : X) :
    upperAssouadSpectrum θ ({x} : Set X) = 0 := (finite_singleton x).upperAssouadSpectrum_eq_zero θ

theorem _root_.Set.Finite.quasiAssouadDim_eq_zero (hA : A.Finite) : quasiAssouadDim A = 0 :=
  le_antisymm (quasiAssouadDim_le_iff.mpr fun θ _ ↦ (hA.upperAssouadSpectrum_eq_zero θ).le) zero_le

@[simp] theorem quasiAssouadDim_empty : quasiAssouadDim (∅ : Set X) = 0 :=
  finite_empty.quasiAssouadDim_eq_zero

@[simp] theorem quasiAssouadDim_singleton (x : X) : quasiAssouadDim ({x} : Set X) = 0 :=
  (finite_singleton x).quasiAssouadDim_eq_zero

theorem _root_.Set.Finite.assouadPhaseTransition_eq_zero (hA : A.Finite) :
    assouadPhaseTransition A = 0 := by
  have hS : insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | assouadSpectrum θ A = quasiAssouadDim A} =
      Ioc (0 : ℝ) 1 := by
    ext θ; simp [hA.assouadSpectrum_eq_zero, hA.quasiAssouadDim_eq_zero]; grind
  rw [assouadPhaseTransition, hS, csInf_Ioc zero_lt_one]

theorem _root_.Set.Finite.hasThreeParameterAssouadSpectrum (hA : A.Finite) :
    HasThreeParameterAssouadSpectrum A :=
  Or.inl (hA.upperBoxDim_eq_zero.trans hA.quasiAssouadDim_eq_zero.symm)

theorem HasUpperAssouadSpectrumScaling.anti_theta {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (h : HasUpperAssouadSpectrumScaling C θ₂ s A) : HasUpperAssouadSpectrumScaling C θ₁ s A := by
  refine ⟨h.1, fun _ hx _ R hr0 hrR hR1 ↦ h.2 hx hr0 (hrR.trans ?_) hR1⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr (pos_of_pos_le_rpow_inv hθ₁ hr0 hrR))
    hR1 (inv_anti₀ hθ₁ hθ₁₂)

/-- The upper Assouad spectrum is monotone nondecreasing on $(0, 1)$. -/
theorem upperAssouadSpectrum_monoOn (A : Set X) :
    MonotoneOn (fun θ ↦ upperAssouadSpectrum θ A) (Ioo 0 1) := fun _ hθ₁ _ _ hθ₁₂ ↦
  le_iInf₂ fun _ ⟨_, hC⟩ ↦
    upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling (hC.anti_theta hθ₁.1 hθ₁₂)

theorem IsAssouadHomogeneous.hasUpperAssouadSpectrumScaling (hA : Bornology.IsBounded A)
    (h : IsAssouadHomogeneous C s A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasUpperAssouadSpectrumScaling C θ s A :=
  ⟨hA, fun _ hx _ _ hr0 hrR hR1 ↦
    h hx hr0 (hrR.trans (rpow_inv_le_self hθ (pos_of_pos_le_rpow_inv hθ.1 hr0 hrR) hR1))⟩

/-- For every bounded subset $A \subseteq X$, $\dim_{\mathrm{qA}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem _root_.Bornology.IsBounded.quasiAssouadDim_le_assouadDim (hA : Bornology.IsBounded A) :
    quasiAssouadDim A ≤ assouadDim A :=
  quasiAssouadDim_le_iff.mpr fun _ hθ ↦ le_iInf₂ fun _ ⟨_, hC⟩ ↦
    upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling
      (hC.hasUpperAssouadSpectrumScaling hA hθ)

end MonotonicityAndHierarchy

/-! ### Covering Number and Doubling Helpers -/

section CoveringHelpers
variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_set_encard_eq_externalCoveringNumber {ε : ℝ≥0} {A : Set X}
    (h : externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set X, C.Finite ∧ IsCover ε A C ∧ C.encard = externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
    not_infinite] at h
  obtain ⟨C', hC'_cov, hC'_fin⟩ := h
  have : Nonempty { s : Set X // IsCover ε A s } := ⟨C', hC'_cov⟩
  obtain ⟨C, hC⟩ :=
    ENat.exists_eq_iInf (fun C : { s : Set X // IsCover ε A s } ↦ (C : Set X).encard)
  refine ⟨C, Set.encard_lt_top_iff.mp ?_, C.property, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩
  simpa only [hC, iInf_lt_top, encard_lt_top_iff, Subtype.exists, exists_prop] using
    ⟨C', hC'_cov, hC'_fin⟩

private lemma externalCoveringNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    externalCoveringNumber ε (A ∪ B) ≤
      externalCoveringNumber ε A + externalCoveringNumber ε B := by
  by_cases hA : externalCoveringNumber ε A = ⊤; · simp [hA]
  by_cases hB : externalCoveringNumber ε B = ⊤; · simp [hB]
  obtain ⟨C₁, _, hC₁, hc₁⟩ := exists_set_encard_eq_externalCoveringNumber hA
  obtain ⟨C₂, _, hC₂, hc₂⟩ := exists_set_encard_eq_externalCoveringNumber hB
  have hcov : IsCover ε (A ∪ B) (C₁ ∪ C₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC₁ hC₂ ⊢
    rintro x (hx | hx)
    · rcases mem_iUnion₂.mp (hC₁ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inl hy, hxy⟩
    · rcases mem_iUnion₂.mp (hC₂ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inr hy, hxy⟩
  exact hcov.externalCoveringNumber_le_encard.trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

private lemma totallyBounded_externalCoveringNumber_lt_top {A : Set X} (hA : TotallyBounded A)
    {r : ℝ≥0} (hr : 0 < r) : externalCoveringNumber r A < ⊤ := by
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hA r (NNReal.coe_pos.mpr hr)
  exact (isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦
    let ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    mem_iUnion₂.mpr ⟨y, hy, ball_subset_closedBall hxy⟩).externalCoveringNumber_le_encard.trans_lt
      (Set.encard_lt_top_iff.mpr ht_fin)

private lemma totallyBounded_coveringNumber_lt_top {A : Set X} (hA : TotallyBounded A)
    {r : ℝ≥0} (hr : 0 < r) : coveringNumber r A < ⊤ :=
  ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2) A).trans_eq'
    (by rw [mul_div_cancel₀ r two_ne_zero])).trans_lt
    (totallyBounded_externalCoveringNumber_lt_top hA (half_pos hr))

private lemma externalCoveringNumber_mul_le_of_isDoublingWith {N : ℕ} (hN : IsDoublingWith N X)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ (S : Set X) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (c * r) S ≤ (K : ℕ∞) * externalCoveringNumber r S := by
  let M : ℕ := max N 1; have hM : IsDoublingWith M X := hN.mono (le_max_left N 1)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((c : ℝ)⁻¹) one_lt_two
  have hK_pos : 0 < M ^ k := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) k
  refine ⟨M ^ k, hK_pos, fun S {r} hr ↦ ?_⟩
  by_cases htop : externalCoveringNumber r S = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hK_pos.ne')]; exact le_top
  obtain ⟨D, hD_fin, hD_cov, hD_card⟩ := exists_set_encard_eq_externalCoveringNumber htop
  classical
  choose T hT_card hT_cov using fun y : X ↦ hM.exists_finset_cover_pow k y (NNReal.coe_pos.mpr hr)
  let F : Finset X := hD_fin.toFinset.biUnion T
  have hrad : (r : ℝ) / (2 : ℝ) ^ k ≤ ((c * r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, div_eq_mul_inv, mul_comm (r : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ r.coe_nonneg
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith [(inv_lt_iff_one_lt_mul₀ (show (0 : ℝ) < c from hc)).mp hk]
  have hF_cov : IsCover (c * r) S (F : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢; intro z hzS
    rcases mem_iUnion₂.mp (hD_cov hzS) with ⟨y, hyD, hzy⟩
    rcases mem_iUnion₂.mp (hT_cov y hzy) with ⟨w, hwT, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨y, hD_fin.mem_toFinset.mpr hyD, hwT⟩), closedBall_subset_closedBall hrad hzw⟩
  have hF_card : F.card ≤ M ^ k * hD_fin.toFinset.card := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun y _ ↦ hT_card y).trans_eq (by simp [mul_comm])
  exact (hF_cov.externalCoveringNumber_le_encard.trans_eq
    (Set.encard_coe_eq_coe_finsetCard F)).trans ((Nat.cast_le.mpr hF_card).trans_eq (by
      push_cast; rw [← hD_fin.encard_eq_coe_toFinset_card, hD_card]))

private lemma externalCoveringNumber_biUnion_le {ι : Type*} (r : ℝ≥0) (F : Finset ι)
    (S : ι → Set X) :
    externalCoveringNumber r (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, externalCoveringNumber r (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (externalCoveringNumber_union_le r _ _).trans (add_le_add le_rfl ih)

private lemma toENNReal_finset_sum {ι : Type*} (F : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ F, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ F, (f i : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]

private lemma mul_div_rpow_inv_le {L : ℝ≥0} (hL : 1 ≤ L) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {R : ℝ≥0} (hR0 : 0 < R) : (L * R) / (L * R) ^ θ⁻¹ ≤ R / R ^ θ⁻¹ := by
  rw [← NNReal.coe_le_coe]; push_cast
  have hLpow : (L : ℝ) ≤ (L : ℝ) ^ θ⁻¹ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL)
      ((one_le_inv₀ hθ.1).mpr hθ.2.le)
  rw [Real.mul_rpow L.coe_nonneg R.coe_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hLpow (by positivity : 0 ≤ (R : ℝ) * (R : ℝ) ^ θ⁻¹); linarith

private lemma mul_assouadSpectrumScaling_bound {Z : Type*} [PseudoMetricSpace Z]
    {T : Set Z} {S : Set X} {C₀ s L R : ℝ≥0} {θ : ℝ} {K : ℕ} {x₀ : X}
    (hL : 1 ≤ L) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R) (hLR1 : L * R ≤ 1)
    (hx₀ : x₀ ∈ S) (hS : HasAssouadSpectrumScaling C₀ θ s S)
    (hcov : externalCoveringNumber (R ^ θ⁻¹) T ≤
      (K : ℕ∞) * externalCoveringNumber ((L * R) ^ θ⁻¹) (S ∩ closedBall x₀ (L * R))) :
    (externalCoveringNumber (R ^ θ⁻¹) T : ℝ≥0∞) ≤ ↑((K : ℝ≥0) * C₀ * (R / R ^ θ⁻¹) ^ (s : ℝ)) := by
  have h1 := ((by simpa using ENat.toENNReal_mono hcov :
    (externalCoveringNumber (R ^ θ⁻¹) T : ℝ≥0∞) ≤ (K : ℝ≥0∞) * _)).trans
    (mul_le_mul_of_nonneg_left (hS.2 hx₀ (mul_pos (zero_lt_one.trans_le hL) hR0) hLR1) zero_le)
  refine h1.trans ?_; rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_assoc]
  exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (NNReal.rpow_le_rpow (mul_div_rpow_inv_le hL hθ hR0) s.coe_nonneg) zero_le) zero_le)

private lemma toENNReal_le_coe_mul_rpow_of_le {a : ℕ∞} {M C' q s : ℝ≥0}
    (ha : (a : ℝ≥0∞) ≤ M) (hM : M ≤ C') (hq : 1 ≤ q) : (a : ℝ≥0∞) ≤ ↑(C' * q ^ (s : ℝ)) :=
  ha.trans (ENNReal.coe_le_coe.mpr ((hM.trans_eq (mul_one _).symm).trans
    (mul_le_mul_of_nonneg_left (NNReal.one_le_rpow hq s.coe_nonneg) zero_le)))

private lemma enat_toNat_eq_of_lt_top {a : ℕ∞} (ha : a < ⊤) :
    ((a.toNat : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) := by lift a to ℕ using ha.ne; simp

private lemma hasAssouadSpectrumScaling_of_le_cutoff {A : Set X} {C s δ : ℝ≥0} {θ : ℝ}
    (hAbdd : Bornology.IsBounded A) (htb : TotallyBounded A) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ0 : 0 < δ)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ δ →
      (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
        ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))) :
    ∃ C' : ℝ≥0, HasAssouadSpectrumScaling C' θ s A := by
  let M₀ : ℝ≥0 := (externalCoveringNumber (δ ^ θ⁻¹) A).toNat
  have hM0 := enat_toNat_eq_of_lt_top
    (totallyBounded_externalCoveringNumber_lt_top htb (nnreal_rpow_pos hδ0 θ⁻¹))
  refine ⟨max M₀ C, hAbdd, fun x hx R hR0 hR1 ↦ ?_⟩
  by_cases hRδ : R ≤ δ
  · exact (h hx hR0 hRδ).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_right M₀ C) zero_le))
  · exact toENNReal_le_coe_mul_rpow_of_le ((ENat.toENNReal_mono ((externalCoveringNumber_anti
        (NNReal.rpow_le_rpow (le_of_not_ge hRδ) (inv_nonneg.mpr hθ.1.le))).trans
        (externalCoveringNumber_mono_set inter_subset_left))).trans hM0.symm.le)
      (le_max_left M₀ C) ((one_le_div (nnreal_rpow_pos hR0 θ⁻¹)).mpr (rpow_inv_le_self hθ hR0 hR1))

private lemma hasUpperAssouadSpectrumScaling_of_le_cutoff {A : Set X} {C s δ : ℝ≥0} {θ : ℝ}
    (hAbdd : Bornology.IsBounded A) (htb : TotallyBounded A) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ0 : 0 < δ)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ δ →
      (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))) :
    ∃ C' : ℝ≥0, HasUpperAssouadSpectrumScaling C' θ s A := by
  obtain ⟨D, hDA, hD_fin, hD_cov, -⟩ :=
    exists_set_encard_eq_coveringNumber (totallyBounded_coveringNumber_lt_top htb hδ0).ne
  rw [isCover_iff_subset_iUnion_closedBall] at hD_cov
  let F : Finset X := hD_fin.toFinset
  let M₀ : ℝ≥0 := (externalCoveringNumber (δ ^ θ⁻¹) A).toNat
  have hM0 := enat_toNat_eq_of_lt_top
    (totallyBounded_externalCoveringNumber_lt_top htb (nnreal_rpow_pos hδ0 θ⁻¹))
  let C' : ℝ≥0 := max M₀ ((max F.card 1 : ℕ) * C)
  refine ⟨C', hAbdd, fun x hx r R hr0 hrR hR1 ↦ ?_⟩
  by_cases hRδ : R ≤ δ
  · exact (h hx hr0 hrR hRδ).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left zero_le (by exact_mod_cast le_max_right F.card 1)).trans
        (le_max_right M₀ _)) zero_le))
  push Not at hRδ
  by_cases hr_big : δ ^ θ⁻¹ < r
  · exact toENNReal_le_coe_mul_rpow_of_le ((ENat.toENNReal_mono ((externalCoveringNumber_anti
        hr_big.le).trans (externalCoveringNumber_mono_set inter_subset_left))).trans hM0.symm.le)
      (le_max_left M₀ _)
      ((one_le_div hr0).mpr (hrR.trans (rpow_inv_le_self hθ (hδ0.trans hRδ) hR1)))
  have hsub_u : A ∩ closedBall x (R : ℝ) ⊆ ⋃ a ∈ F, A ∩ closedBall a (δ : ℝ) :=
    fun z ⟨hzA, _⟩ ↦ let ⟨a, haD, hza⟩ := mem_iUnion₂.mp (hD_cov hzA)
      mem_iUnion₂.mpr ⟨a, hD_fin.mem_toFinset.mpr haD, hzA, hza⟩
  have hcov_u : (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤
      ∑ _a ∈ F, ↑(C * (δ / r) ^ (s : ℝ)) := by
    refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub_u).trans
      (externalCoveringNumber_biUnion_le r F _))).trans ?_
    rw [toENNReal_finset_sum]
    exact Finset.sum_le_sum fun a haF ↦
      h (hDA (hD_fin.mem_toFinset.mp haF)) hr0 (not_lt.mp hr_big) le_rfl
  have hF_le : (F.card : ℝ≥0) * (C * (δ / r) ^ (s : ℝ)) ≤ C' * (R / r) ^ (s : ℝ) :=
    (mul_le_mul (Nat.cast_le.mpr (le_max_left F.card 1) : (F.card : ℝ≥0) ≤ (max F.card 1 : ℕ))
      (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow
        (div_le_div_of_nonneg_right hRδ.le zero_le) s.coe_nonneg) zero_le) zero_le zero_le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right M₀ _) zero_le)
  exact hcov_u.trans <| by
    simpa [Finset.sum_const, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      ENNReal.coe_le_coe.mpr hF_le

end CoveringHelpers

/-! ### Box--Spectrum and Hausdorff Comparisons -/

section BoxComparison
variable {X : Type*} [PseudoMetricSpace X]

private lemma externalCoveringNumber_le_step_of_hasAssouadSpectrumScaling {A : Set X}
    {C s : ℝ≥0} {θ : ℝ} (hA : TotallyBounded A) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hC : HasAssouadSpectrumScaling C θ s A) {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (externalCoveringNumber r A : ℝ≥0∞) ≤
      (externalCoveringNumber (r ^ θ / 2) A : ℝ≥0∞) * ↑(C * (r ^ θ / r) ^ (s : ℝ)) := by
  let R : ℝ≥0 := r ^ θ; have hR0 : 0 < R := nnreal_rpow_pos hr0 θ
  have hR_inv : R ^ θ⁻¹ = r := by
    dsimp [R]; rw [← NNReal.rpow_mul, mul_inv_cancel₀ hθ.1.ne', NNReal.rpow_one]
  obtain ⟨D, hDA, hD_fin, hD_cov, hD_card⟩ :=
    exists_set_encard_eq_coveringNumber (totallyBounded_coveringNumber_lt_top hA hR0).ne
  have hA_sub : A ⊆ ⋃ x ∈ hD_fin.toFinset, A ∩ closedBall x (R : ℝ) := fun z hzA ↦
    let ⟨x, hxD, hzx⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hD_cov hzA)
    mem_iUnion₂.mpr ⟨x, hD_fin.mem_toFinset.mpr hxD, hzA, hzx⟩
  have hsum : (externalCoveringNumber r A : ℝ≥0∞) ≤
      (hD_fin.toFinset.card : ℝ≥0∞) * ↑(C * (R / r) ^ (s : ℝ)) := by
    refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hA_sub).trans
      (externalCoveringNumber_biUnion_le r hD_fin.toFinset _))).trans ?_
    rw [toENNReal_finset_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ (↑(C * (R / r) ^ (s : ℝ)) : ℝ≥0∞))
      fun x hx ↦ ?_).trans_eq (by simp)
    have hbd := hC.2 (hDA (hD_fin.mem_toFinset.mp hx)) hR0 (NNReal.rpow_le_one hr1 hθ.1.le)
    rwa [hR_inv] at hbd
  rw [show (hD_fin.toFinset.card : ℝ≥0∞) = (coveringNumber R A : ℝ≥0∞) by
    simpa [hD_card] using congrArg ENat.toENNReal hD_fin.encard_eq_coe_toFinset_card.symm] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (ENat.toENNReal_mono
    ((coveringNumber_two_mul_le_externalCoveringNumber (R / 2) A).trans_eq'
      (by rw [mul_div_cancel₀ R two_ne_zero]))) zero_le)

private noncomputable def iterScale (θ : ℝ) (r : ℝ≥0) : ℕ → ℝ≥0
  | 0 => r | k + 1 => iterScale θ r k ^ θ / 2

private lemma iterScale_pos {θ : ℝ} {r : ℝ≥0} (hr0 : 0 < r) : ∀ k : ℕ, 0 < iterScale θ r k
  | 0 => hr0 | k + 1 => div_pos (nnreal_rpow_pos (iterScale_pos hr0 k) θ) zero_lt_two

private lemma iterScale_le_one {θ : ℝ} (hθ : 0 ≤ θ) {r : ℝ≥0} (hr1 : r ≤ 1) :
    ∀ k : ℕ, iterScale θ r k ≤ 1
  | 0 => hr1
  | k + 1 => (NNReal.half_le_self _).trans (NNReal.rpow_le_one (iterScale_le_one hθ hr1 k) hθ)

private lemma iterScale_lower_bound {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {r : ℝ≥0} (hr0 : 0 < r)
    (k : ℕ) : (2 : ℝ≥0) ^ (-(1 - θ)⁻¹) * r ^ (θ ^ k) ≤ iterScale θ r k := by
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, θ ^ j ≤ (1 - θ)⁻¹ := fun n ↦ by
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hθ.2), geom_sum_mul_neg]
    linarith [pow_nonneg hθ.1.le n]
  suffices h : ∀ n : ℕ, (2 : ℝ≥0) ^ (-(∑ j ∈ Finset.range n, θ ^ j)) * r ^ (θ ^ n) ≤
      iterScale θ r n from le_trans (mul_le_mul_of_nonneg_right (by
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (hsum k))) zero_le) (h k)
  intro n; induction n with
  | zero => simp [iterScale]
  | succ n ih =>
    refine le_trans ?_ (div_le_div_of_nonneg_right (NNReal.rpow_le_rpow ih hθ.1.le) zero_le)
    rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      pow_succ, Real.rpow_mul (by positivity), ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add zero_lt_two,
      Finset.sum_range_succ']
    simp [Finset.sum_mul, ← pow_succ]; ring_nf

private lemma externalCoveringNumber_le_iterScale {A : Set X} {C s : ℝ≥0} {θ : ℝ}
    (hA : TotallyBounded A) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hC : HasAssouadSpectrumScaling C θ s A)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    (externalCoveringNumber r A : ℝ≥0∞) ≤
      (externalCoveringNumber (iterScale θ r k) A : ℝ≥0∞) *
        ↑((C * (2 : ℝ≥0) ^ (s : ℝ)) ^ k * (iterScale θ r k / r) ^ (s : ℝ)) := by
  induction k with
  | zero => simp [iterScale, div_self hr0.ne']
  | succ k ih =>
    have hrk0 : 0 < iterScale θ r k := iterScale_pos hr0 k
    have hstep := externalCoveringNumber_le_step_of_hasAssouadSpectrumScaling hA hθ hC hrk0
      (iterScale_le_one hθ.1.le hr1 k)
    have hnext : iterScale θ r k ^ θ = 2 * iterScale θ r (k + 1) := by
      dsimp [iterScale]; ext; push_cast; ring
    have hdiv : (2 * iterScale θ r (k + 1) / iterScale θ r k) * (iterScale θ r k / r) =
        2 * (iterScale θ r (k + 1) / r) := by
      ext; push_cast; field_simp [(NNReal.coe_pos.mpr hrk0).ne']
    have hprod : (C * (iterScale θ r k ^ θ / iterScale θ r k) ^ (s : ℝ)) *
          ((C * (2 : ℝ≥0) ^ (s : ℝ)) ^ k * (iterScale θ r k / r) ^ (s : ℝ)) =
        (C * (2 : ℝ≥0) ^ (s : ℝ)) ^ (k + 1) * (iterScale θ r (k + 1) / r) ^ (s : ℝ) := by
      rw [hnext]
      calc _ = C * (C * (2 : ℝ≥0) ^ (s : ℝ)) ^ k *
            ((2 * iterScale θ r (k + 1) / iterScale θ r k) ^ (s : ℝ) *
              (iterScale θ r k / r) ^ (s : ℝ)) := by ring
        _ = _ := by rw [← NNReal.mul_rpow, hdiv, NNReal.mul_rpow, pow_succ']; ring
    exact ih.trans <| (mul_le_mul_of_nonneg_right hstep zero_le).trans_eq <| by
      rw [mul_assoc, ← ENNReal.coe_mul, hprod]; rfl

/-- For any totally bounded subset $A \subseteq X$ and $\theta \in (0, 1)$,
$\overline{\dim}_{\mathrm{B}}(A) \le \dim_{\mathrm{A}}^\theta(A)$. -/
theorem _root_.TotallyBounded.upperBoxDim_le_assouadSpectrum {A : Set X} (hA : TotallyBounded A)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : upperBoxDim A ≤ assouadSpectrum θ A := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ0 _ ↦ ?_
  let B : ℝ≥0 := max (C * (2 : ℝ≥0) ^ (s : ℝ)) 1
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_max_right (C * (2 : ℝ≥0) ^ (s : ℝ)) 1
  have hlim_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * Real.log (B : ℝ) / (θ⁻¹) ^ m) atTop
      (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_inv₀ hθ.1).mpr hθ.2)
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (θ⁻¹) ^ m) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (inv_nonneg.mpr hθ.1.le))
          (inv_lt_one_of_one_lt₀ ((one_lt_inv₀ hθ.1).mpr hθ.2))
    exact (show Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 1 / (θ⁻¹) ^ m + 1 / (θ⁻¹) ^ m) * Real.log (B : ℝ))
      atTop (𝓝 0) by simpa using (h1.add h0).mul_const (Real.log (B : ℝ))).congr
        fun m ↦ by simp only [pow_one]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_zero.eventually
    (eventually_lt_nhds (mul_pos hδ0 (Real.log_pos one_lt_two))))
  let f : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) * Real.log (B : ℝ) - (δ : ℝ) * Real.log 2 * (θ⁻¹) ^ j
  let K₀ : ℝ := max 0 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f)
  have hK₀_bd : ∀ m : ℕ,
      ((m : ℝ) + 1) * Real.log (B : ℝ) ≤ (δ : ℝ) * Real.log 2 * (θ⁻¹) ^ m + K₀ := fun m ↦ by
    by_cases hm : m < N + 1
    · linarith [(Finset.le_sup' f (Finset.mem_range.mpr hm)).trans (le_max_right 0 _)]
    · exact ((div_lt_iff₀ (pow_pos (inv_pos.mpr hθ.1) m)).mp (hN m (by omega))).le.trans
        (le_add_of_nonneg_right (le_max_left 0 _))
  let η : ℝ≥0 := (2 : ℝ≥0) ^ (-(1 - θ)⁻¹) / 2
  let M₀ : ℕ := (externalCoveringNumber η A).toNat
  have hM₀_eq : (M₀ : ℝ≥0∞) = (externalCoveringNumber η A : ℝ≥0∞) := by
    simpa [M₀] using enat_toNat_eq_of_lt_top (totallyBounded_externalCoveringNumber_lt_top hA
      (half_pos (nnreal_rpow_pos zero_lt_two (-(1 - θ)⁻¹))))
  let C_exp : ℝ≥0 := Real.toNNReal (Real.exp K₀)
  let C' : ℝ≥0 := M₀ * C_exp * (2 : ℝ≥0) ^ ((s : ℝ) + (δ : ℝ))
  suffices hbox : HasBoxScaling C' (s + δ) A by
    simpa [ENNReal.coe_add] using upperBoxDim_le_of_hasBoxScaling hbox
  refine ⟨hC.1, fun ε hε0 hε1 ↦ ?_⟩
  let r : ℝ≥0 := ε / 2; have hr0 : 0 < r := half_pos hε0
  have hr1 : r ≤ 1 := (NNReal.half_le_self ε).trans hε1
  have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ≤ (r : ℝ) ^ (θ ^ k) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.exp (Real.log (r : ℝ) * θ ^ k)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2)
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((h1.congr fun k ↦
      (Real.rpow_def_of_pos (NNReal.coe_pos.mpr hr0) _).symm).eventually
        (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨k, hk k le_rfl⟩
  classical
  let k : ℕ := Nat.find hex_k
  have hBk_le : (B : ℝ) ^ k ≤ Real.exp K₀ * ((r⁻¹ : ℝ≥0) : ℝ) ^ (δ : ℝ) := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (le_max_left 0 _))
        (Real.one_le_rpow (by exact_mod_cast (one_le_inv₀ hr0).mpr hr1) δ.coe_nonneg)
    · have hk_min : (r : ℝ) ^ (θ ^ (k - 1)) < 1 / 2 :=
        not_le.mp (Nat.find_min hex_k (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one))
      have hlog_lt : θ ^ (k - 1) * Real.log (r : ℝ) < -Real.log 2 := by
        have h := Real.log_lt_log (Real.rpow_pos_of_pos hr0 _) hk_min
        rwa [Real.log_rpow hr0, one_div, Real.log_inv] at h
      have hlog_inv : Real.log 2 * (θ⁻¹) ^ (k - 1) < Real.log ((r⁻¹ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_inv, Real.log_inv, inv_pow, ← div_eq_mul_inv]
        exact (div_lt_iff₀' (pow_pos hθ.1 (k - 1))).mpr (by linarith)
      have hlin : (k : ℝ) * Real.log (B : ℝ) ≤ (δ : ℝ) * Real.log ((r⁻¹ : ℝ≥0) : ℝ) + K₀ := by
        have hbd := hK₀_bd (k - 1)
        rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hbd
        linarith [mul_le_mul_of_nonneg_left hlog_inv.le δ.coe_nonneg]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hB1), mul_comm _ (k : ℝ)]
      refine (Real.exp_le_exp.mpr hlin).trans_eq ?_
      rw [Real.exp_add, mul_comm _ (Real.exp K₀),
        Real.rpow_def_of_pos (NNReal.coe_pos.mpr (inv_pos.mpr hr0)), mul_comm (δ : ℝ)]
  have hext_rk : (externalCoveringNumber (iterScale θ r k) A : ℝ≥0∞) ≤ M₀ := by
    have h1 : (2⁻¹ : ℝ≥0) ≤ r ^ (θ ^ k) := by
      simpa [one_div] using (show (1 / 2 : ℝ≥0) ≤ r ^ (θ ^ k) by exact_mod_cast Nat.find_spec hex_k)
    rw [hM₀_eq]; exact ENat.toENNReal_mono (externalCoveringNumber_anti
      (((mul_le_mul_of_nonneg_left h1 zero_le).trans_eq'
        (by dsimp [η]; rw [div_eq_mul_inv])).trans (iterScale_lower_bound hθ hr0 k)))
  have htail : (C * (2 : ℝ≥0) ^ (s : ℝ)) ^ k * (iterScale θ r k / r) ^ (s : ℝ) ≤
      C_exp * (r⁻¹) ^ ((s : ℝ) + (δ : ℝ)) := by
    rw [← NNReal.coe_le_coe]; push_cast
    have hrk_div : ((iterScale θ r k : ℝ) / (r : ℝ)) ^ (s : ℝ) ≤ ((r : ℝ)⁻¹) ^ (s : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by
        rw [div_eq_mul_inv]; simpa using mul_le_mul_of_nonneg_right
          (by exact_mod_cast iterScale_le_one hθ.1.le hr1 k : (iterScale θ r k : ℝ) ≤ 1)
          (inv_nonneg.mpr r.coe_nonneg)) s.coe_nonneg
    calc _ ≤ (B : ℝ) ^ k * ((r : ℝ)⁻¹) ^ (s : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast le_max_left (C * (2 : ℝ≥0) ^ (s : ℝ)) 1) k)
            hrk_div (by positivity) (by positivity)
      _ ≤ ((C_exp : ℝ) * ((r : ℝ)⁻¹) ^ (δ : ℝ)) * ((r : ℝ)⁻¹) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_right (hBk_le.trans (by
            simpa only [NNReal.coe_inv] using
              mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (by positivity))) (by positivity)
      _ = (C_exp : ℝ) * ((r : ℝ)⁻¹) ^ ((s : ℝ) + (δ : ℝ)) := by
          rw [mul_assoc (C_exp : ℝ), ← Real.rpow_add (inv_pos.mpr (NNReal.coe_pos.mpr hr0)),
            add_comm (s : ℝ) (δ : ℝ)]
  refine ((ENat.toENNReal_mono ((coveringNumber_two_mul_le_externalCoveringNumber r A).trans_eq'
    (by rw [mul_div_cancel₀ ε two_ne_zero]))).trans
    (externalCoveringNumber_le_iterScale hA hθ hC hr0 hr1 k)).trans ?_
  refine (mul_le_mul' hext_rk (ENNReal.coe_le_coe.mpr htail)).trans_eq ?_
  have hr_inv : (r⁻¹ : ℝ≥0) ^ ((s : ℝ) + (δ : ℝ)) =
      (2 : ℝ≥0) ^ ((s : ℝ) + (δ : ℝ)) * ε⁻¹ ^ ((s : ℝ) + (δ : ℝ)) := by
    dsimp [r]; rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]
  dsimp [C']; rw [hr_inv]; push_cast; ring

theorem _root_.Bornology.IsBounded.upperBoxDim_le_assouadSpectrum [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperBoxDim A ≤ assouadSpectrum θ A :=
  (Metric.IsBounded.totallyBounded_of_isDoubling hA).upperBoxDim_le_assouadSpectrum hθ

theorem _root_.TotallyBounded.dimH_le_assouadSpectrum {Y : Type*} [MetricSpace Y] {A : Set Y}
    (hA : TotallyBounded A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    dimH A ≤ assouadSpectrum θ A :=
  ((dimH_le_lowerBoxDim A).trans (lowerBoxDim_le_upperBoxDim A)).trans
    (hA.upperBoxDim_le_assouadSpectrum hθ)

theorem _root_.Bornology.IsBounded.dimH_le_assouadSpectrum {Y : Type*} [MetricSpace Y]
    [IsDoubling Y] {A : Set Y} (hA : Bornology.IsBounded A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    dimH A ≤ assouadSpectrum θ A :=
  ((dimH_le_lowerBoxDim A).trans (lowerBoxDim_le_upperBoxDim A)).trans
    (hA.upperBoxDim_le_assouadSpectrum hθ)

end BoxComparison

/-! ### Internal Covering-Number and Open-Ball Equivalences -/

section Equivalences
variable {X : Type*} [PseudoMetricSpace X]

private lemma two_mul_le_one_of_le_half {R : ℝ≥0} (h : R ≤ 1 / 2) : 2 * R ≤ 1 := by
  rw [← NNReal.coe_le_coe] at h ⊢; push_cast at h ⊢; linarith

private lemma rpow_inv_le_two_mul {θ : ℝ} (hθ : 0 < θ) (R : ℝ≥0) : R ^ θ⁻¹ ≤ (2 * R) ^ θ⁻¹ :=
  NNReal.rpow_le_rpow (by rw [← NNReal.coe_le_coe]; push_cast; linarith [R.coe_nonneg])
    (inv_nonneg.mpr hθ.le)

/-- Equivalence with internal covering numbers for `Metric.upperAssouadSpectrum`. -/
theorem upperAssouadSpectrum_eq_iInf_coveringNumber (θ : ℝ) (A : Set X) :
    upperAssouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, Bornology.IsBounded A ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ 1 →
          (coveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun s ⟨C, hAbdd, hC⟩ ↦
      upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling ⟨hAbdd, fun _ hx _ _ hr0 hrR hR1 ↦
        (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans
          (hC hx hr0 hrR hR1)⟩)
    (le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨(2 : ℝ≥0) ^ (s : ℝ) * C, hC.1,
      fun x hx r R hr0 hrR hR1 ↦ ?_⟩ le_rfl)
  exact (ENat.toENNReal_mono ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2)
    (A ∩ closedBall x R)).trans_eq' (by rw [mul_div_cancel₀ r two_ne_zero]))).trans
    ((hC.2 hx (half_pos hr0) ((NNReal.half_le_self r).trans hrR) hR1).trans_eq
      (congrArg ENNReal.ofNNReal (by
        rw [div_div_eq_mul_div, mul_comm R 2]; exact scale_div_mul_rpow 2 C R r s)))

/-- Equivalence with internal covering numbers for `Metric.assouadSpectrum` in doubling spaces. -/
theorem assouadSpectrum_eq_iInf_coveringNumber [IsDoubling X] (θ : ℝ) (A : Set X) :
    assouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, Bornology.IsBounded A ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
          (coveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
            ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun s ⟨C, hAbdd, hC⟩ ↦
      assouadSpectrum_le_of_hasAssouadSpectrumScaling ⟨hAbdd, fun _ hx _ hR0 hR1 ↦
        (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _)).trans
          (hC hx hR0 hR1)⟩) ?_
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  obtain ⟨K, _, hK⟩ :=
    externalCoveringNumber_mul_le_of_isDoublingWith hN (c := (1 / 2 : ℝ≥0)) (by norm_num)
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨(K : ℝ≥0) * C, hC.1, fun x hx R hR0 hR1 ↦ ?_⟩
    le_rfl
  have hcov : coveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) ≤
      (K : ℕ∞) * externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) :=
    ((coveringNumber_two_mul_le_externalCoveringNumber (R ^ θ⁻¹ / 2) _).trans_eq'
      (by rw [mul_div_cancel₀ _ two_ne_zero])).trans
      ((hK _ (nnreal_rpow_pos hR0 θ⁻¹)).trans_eq' (by congr 1; ext; push_cast; ring))
  exact ((by simpa using ENat.toENNReal_mono hcov :
    (coveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤ (K : ℝ≥0∞) * _)).trans
    ((mul_le_mul_of_nonneg_left (hC.2 hx hR0 hR1) zero_le).trans_eq
      (by rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_assoc]))

/-- Equivalence with open balls for `Metric.upperAssouadSpectrum` in doubling spaces. -/
theorem upperAssouadSpectrum_eq_iInf_ball [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (A : Set X) :
    upperAssouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, Bornology.IsBounded A ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r ≤ R ^ θ⁻¹ → R ≤ 1 →
          (externalCoveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤ ↑(C * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le s ⟨C, hC.1, fun _ hx _ _ hr0 hrR hR1 ↦
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right A ball_subset_closedBall))).trans (hC.2 hx hr0 hrR hR1)⟩)
  refine le_iInf₂ fun s ⟨C, hAbdd, hC⟩ ↦ ?_
  obtain ⟨C', hC'⟩ := hasUpperAssouadSpectrumScaling_of_le_cutoff (C := (2 : ℝ≥0) ^ (s : ℝ) * C)
      (δ := (1 / 2 : ℝ≥0)) hAbdd (Metric.IsBounded.totallyBounded_of_isDoubling hAbdd) hθ
      (by norm_num) fun x hx r R hr0 hrR hR2 ↦ by
    have hR_pos : (0 : ℝ) < R := pos_of_pos_le_rpow_inv hθ.1 hr0 hrR
    have hsub : A ∩ closedBall x (R : ℝ) ⊆ A ∩ ball x ((2 * R : ℝ≥0) : ℝ) :=
      inter_subset_inter_right A (closedBall_subset_ball (by push_cast; linarith))
    exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans
      ((hC hx hr0 (hrR.trans (rpow_inv_le_two_mul hθ.1 R)) (two_mul_le_one_of_le_half hR2)).trans_eq
        (congrArg ENNReal.ofNNReal (scale_div_mul_rpow 2 C R r s)))
  exact upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hC'

/-- Equivalence with open balls for `Metric.assouadSpectrum` in doubling spaces. -/
theorem assouadSpectrum_eq_iInf_ball [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    assouadSpectrum θ A =
      ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, Bornology.IsBounded A ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
          (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞) ≤
            ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))),
        (s : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le s ⟨C, hC.1, fun _ hx _ hR0 hR1 ↦
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right A ball_subset_closedBall))).trans (hC.2 hx hR0 hR1)⟩)
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  let c : ℝ≥0 := (2 : ℝ≥0) ^ (-θ⁻¹)
  obtain ⟨K, _, hK⟩ := externalCoveringNumber_mul_le_of_isDoublingWith hN
    (c := c) (nnreal_rpow_pos zero_lt_two (-θ⁻¹))
  refine le_iInf₂ fun s ⟨C, hAbdd, hC⟩ ↦ ?_
  obtain ⟨C', hC'⟩ := hasAssouadSpectrumScaling_of_le_cutoff (C := (K : ℝ≥0) * C)
      (δ := (1 / 2 : ℝ≥0)) hAbdd (Metric.IsBounded.totallyBounded_of_isDoubling hAbdd) hθ
      (by norm_num) fun x hx R hR0 hR2 ↦ by
    have h2R0 : 0 < 2 * R := mul_pos zero_lt_two hR0
    have hc_mul : c * (2 * R) ^ θ⁻¹ = R ^ θ⁻¹ := by
      dsimp [c]; rw [NNReal.mul_rpow, ← mul_assoc, ← NNReal.rpow_add two_ne_zero,
        neg_add_cancel, NNReal.rpow_zero, one_mul]
    have hsub : A ∩ closedBall x (R : ℝ) ⊆ A ∩ ball x ((2 * R : ℝ≥0) : ℝ) :=
      inter_subset_inter_right A
        (closedBall_subset_ball (by have : (0 : ℝ) < R := hR0; push_cast; linarith))
    have hcov_K := ((externalCoveringNumber_mono_set hsub).trans_eq
      (congrArg (fun r ↦ externalCoveringNumber r _) hc_mul.symm)).trans
      (hK _ (nnreal_rpow_pos h2R0 θ⁻¹))
    refine ((by simpa using ENat.toENNReal_mono hcov_K :
      (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤ (K : ℝ≥0∞) * _)).trans
      ((mul_le_mul_of_nonneg_left (hC hx h2R0 (two_mul_le_one_of_le_half hR2)) zero_le).trans ?_)
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_assoc]
    exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (NNReal.rpow_le_rpow (mul_div_rpow_inv_le one_le_two hθ hR0) s.coe_nonneg) zero_le) zero_le)
  exact assouadSpectrum_le_of_hasAssouadSpectrumScaling hC'

end Equivalences

/-! ### Closure Invariance, Finite Union Stability, and Bi-Lipschitz Invariance -/

section ClosureUnionAndBiLipschitz
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma externalCoveringNumber_closure_inter_closedBall_le {A : Set X} {x : X}
    {r R : ℝ≥0} (hr0 : 0 < r) (hR0 : 0 < R) (hrR : r ≤ R) (hx : x ∈ _root_.closure A) :
    ∃ x₀ ∈ A, externalCoveringNumber r (_root_.closure A ∩ closedBall x R) ≤
      externalCoveringNumber (r / 2) (A ∩ closedBall x₀ (2 * R)) := by
  obtain ⟨x₀, hx₀A, hx_dist⟩ := Metric.mem_closure_iff.mp hx ((R : ℝ) / 2) (half_pos hR0)
  refine ⟨x₀, hx₀A, le_iInf₂ fun D hD_cov ↦ IsCover.externalCoveringNumber_le_encard ?_⟩
  rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢; intro z ⟨hz_cl, hzx⟩
  obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hz_cl ((r : ℝ) / 2) (half_pos hr0)
  have hrR' : (r : ℝ) ≤ R := NNReal.coe_le_coe.mpr hrR
  have ha_ball : a ∈ A ∩ closedBall x₀ ((2 * R : ℝ≥0) : ℝ) := ⟨haA, mem_closedBall.mpr <| by
    rw [mem_closedBall] at hzx; rw [dist_comm] at hza; rw [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [dist_triangle a z x, dist_triangle a x x₀]⟩
  rcases mem_iUnion₂.mp (hD_cov ha_ball) with ⟨y, hyD, hay⟩
  rw [mem_closedBall] at hay; push_cast at hay
  exact mem_iUnion₂.mpr ⟨y, hyD, mem_closedBall.mpr (by linarith [dist_triangle z a y])⟩

private lemma hasUpperAssouadSpectrumScaling_closure [IsDoubling X] {A : Set X} {C s : ℝ≥0}
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (h : HasUpperAssouadSpectrumScaling C θ s A) :
    ∃ C' : ℝ≥0, HasUpperAssouadSpectrumScaling C' θ s (_root_.closure A) := by
  refine hasUpperAssouadSpectrumScaling_of_le_cutoff (C := (4 : ℝ≥0) ^ (s : ℝ) * C)
    (δ := (1 / 3 : ℝ≥0)) h.1.closure (Metric.IsBounded.totallyBounded_of_isDoubling h.1.closure)
    hθ (by norm_num) fun x hx r R hr0 hrR hR3 ↦ ?_
  have hR_pos : 0 < R := pos_of_pos_le_rpow_inv hθ.1 hr0 hrR
  have hR2 : R ≤ 1 / 2 := hR3.trans (by rw [← NNReal.coe_le_coe]; norm_num)
  obtain ⟨x₀, hx₀A, hcov_le⟩ := externalCoveringNumber_closure_inter_closedBall_le hr0 hR_pos
    (hrR.trans (rpow_inv_le_self hθ hR_pos (hR2.trans (by rw [← NNReal.coe_le_coe]; norm_num)))) hx
  have hscale : C * ((2 * R) / (r / 2)) ^ (s : ℝ) = ((4 : ℝ≥0) ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) :=
    (by congr 2; ext; push_cast; ring : C * ((2 * R) / (r / 2)) ^ (s : ℝ) =
      C * ((4 * R) / r) ^ (s : ℝ)).trans (scale_div_mul_rpow 4 C R r s)
  exact (ENat.toENNReal_mono hcov_le).trans
    ((h.2 hx₀A (half_pos hr0) ((NNReal.half_le_self r).trans
      (hrR.trans (rpow_inv_le_two_mul hθ.1 R))) (two_mul_le_one_of_le_half hR2)).trans_eq
        (congrArg ENNReal.ofNNReal hscale))

private lemma hasAssouadSpectrumScaling_closure [IsDoubling X] {A : Set X} {C s : ℝ≥0} {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (h : HasAssouadSpectrumScaling C θ s A) :
    ∃ C' : ℝ≥0, HasAssouadSpectrumScaling C' θ s (_root_.closure A) := by
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  let c : ℝ≥0 := (2 : ℝ≥0) ^ (-1 - θ⁻¹)
  obtain ⟨K, _, hK⟩ := externalCoveringNumber_mul_le_of_isDoublingWith hN
    (c := c) (nnreal_rpow_pos zero_lt_two (-1 - θ⁻¹))
  refine hasAssouadSpectrumScaling_of_le_cutoff (C := (K : ℝ≥0) * C) (δ := (1 / 3 : ℝ≥0))
    h.1.closure (Metric.IsBounded.totallyBounded_of_isDoubling h.1.closure) hθ (by norm_num)
    fun x hx R hR0 hR3 ↦ ?_
  have hR2 : R ≤ 1 / 2 := hR3.trans (by rw [← NNReal.coe_le_coe]; norm_num)
  obtain ⟨x₀, hx₀A, hcov_le⟩ := externalCoveringNumber_closure_inter_closedBall_le
    (nnreal_rpow_pos hR0 θ⁻¹) hR0
    (rpow_inv_le_self hθ hR0 (hR2.trans (by rw [← NNReal.coe_le_coe]; norm_num))) hx
  have hc_mul : c * (2 * R) ^ θ⁻¹ = R ^ θ⁻¹ / 2 := by
    dsimp [c]; rw [NNReal.mul_rpow, ← mul_assoc, ← NNReal.rpow_add two_ne_zero,
      show (-1 - θ⁻¹) + θ⁻¹ = (-1 : ℝ) by ring, NNReal.rpow_neg_one, inv_mul_eq_div]
  exact mul_assouadSpectrumScaling_bound one_le_two hθ hR0 (two_mul_le_one_of_le_half hR2) hx₀A h <|
    (hcov_le.trans_eq (congrArg (fun r ↦ externalCoveringNumber r _) hc_mul.symm)).trans
      (hK (A ∩ closedBall x₀ (2 * R)) (nnreal_rpow_pos (mul_pos zero_lt_two hR0) θ⁻¹))

/-- Closure invariance of `Metric.upperAssouadSpectrum` in doubling spaces. -/
theorem upperAssouadSpectrum_closure [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    upperAssouadSpectrum θ (closure A) = upperAssouadSpectrum θ A :=
  le_antisymm (le_iInf₂ fun _ ⟨_, hC⟩ ↦ upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling
    (hasUpperAssouadSpectrumScaling_closure hθ hC).choose_spec)
    (upperAssouadSpectrum_mono θ subset_closure)

/-- Closure invariance of `Metric.assouadSpectrum` in doubling spaces. -/
theorem assouadSpectrum_closure [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    assouadSpectrum θ (closure A) = assouadSpectrum θ A :=
  le_antisymm (le_iInf₂ fun _ ⟨_, hC⟩ ↦ assouadSpectrum_le_of_hasAssouadSpectrumScaling
    (hasAssouadSpectrumScaling_closure hθ hC).choose_spec) (assouadSpectrum_mono θ subset_closure)

theorem quasiAssouadDim_closure [IsDoubling X] (A : Set X) :
    quasiAssouadDim (closure A) = quasiAssouadDim A :=
  iSup_congr fun _ ↦ iSup_congr fun hθ ↦ upperAssouadSpectrum_closure hθ A

theorem assouadPhaseTransition_closure [IsDoubling X] (A : Set X) :
    assouadPhaseTransition (closure A) = assouadPhaseTransition A := by
  dsimp [assouadPhaseTransition]; congr 1; congr 1; ext θ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hθ; rw [assouadSpectrum_closure hθ, quasiAssouadDim_closure]

theorem hasThreeParameterAssouadSpectrum_closure_iff [IsDoubling X] (A : Set X) :
    HasThreeParameterAssouadSpectrum (closure A) ↔ HasThreeParameterAssouadSpectrum A := by
  simp only [HasThreeParameterAssouadSpectrum, upperBoxDim_closure, quasiAssouadDim_closure,
    assouadPhaseTransition_closure]
  exact or_congr_right (forall₂_congr fun θ hθ ↦ by rw [assouadSpectrum_closure hθ])

private lemma inter_closedBall_subset_two_mul {S : Set X} {x x₀ : X} {R : ℝ≥0}
    (hx₀ : x₀ ∈ S ∩ closedBall x (R : ℝ)) :
    S ∩ closedBall x (R : ℝ) ⊆ S ∩ closedBall x₀ ((2 * R : ℝ≥0) : ℝ) :=
  fun z ⟨hzS, hzx⟩ ↦ ⟨hzS, mem_closedBall.mpr (by
    rw [mem_closedBall] at hzx; have hx₀b := mem_closedBall.mp hx₀.2; rw [dist_comm] at hx₀b
    rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith [dist_triangle z x x₀])⟩

/-- Finite union stability of `Metric.upperAssouadSpectrum` in doubling spaces. -/
theorem upperAssouadSpectrum_union [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A B : Set X) :
    upperAssouadSpectrum θ (A ∪ B) =
      max (upperAssouadSpectrum θ A) (upperAssouadSpectrum θ B) := by
  refine le_antisymm ?_ (max_le (upperAssouadSpectrum_mono θ subset_union_left)
    (upperAssouadSpectrum_mono θ subset_union_right))
  by_contra! hlt
  obtain ⟨s₁, hs₁, C₁, h₁⟩ := exists_hasUpperAssouadSpectrumScaling_of_upperAssouadSpectrum_lt
    (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨s₂, hs₂, C₂, h₂⟩ := exists_hasUpperAssouadSpectrumScaling_of_upperAssouadSpectrum_lt
    (lt_of_le_of_lt (le_max_right _ _) hlt)
  let s := max s₁ s₂
  obtain ⟨C', hC'⟩ := hasUpperAssouadSpectrumScaling_of_le_cutoff
      (C := (2 : ℝ≥0) ^ (s : ℝ) * (C₁ + C₂)) (δ := (1 / 2 : ℝ≥0))
      (h₁.1.union h₂.1) (Metric.IsBounded.totallyBounded_of_isDoubling (h₁.1.union h₂.1))
      hθ (by norm_num) fun x _ r R hr0 hrR hR2 ↦ by
    have hpiece : ∀ {S : Set X} {C₀ : ℝ≥0}, HasUpperAssouadSpectrumScaling C₀ θ s S →
        (externalCoveringNumber r (S ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑((2 : ℝ≥0) ^ (s : ℝ) * C₀ * (R / r) ^ (s : ℝ)) := fun {S C₀} hS ↦ by
      by_cases hne : (S ∩ closedBall x (R : ℝ)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set
          (inter_closedBall_subset_two_mul hx₀))).trans
          ((hS.2 hx₀.1 hr0 (hrR.trans (rpow_inv_le_two_mul hθ.1 R))
            (two_mul_le_one_of_le_half hR2)).trans_eq
              (congrArg ENNReal.ofNNReal (scale_div_mul_rpow 2 C₀ R r s)))
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    rw [union_inter_distrib_right]
    refine ((ENat.toENNReal_mono (externalCoveringNumber_union_le r _ _)).trans_eq
      (ENat.toENNReal_add _ _)).trans ((add_le_add (hpiece (h₁.mono_exp hθ (le_max_left s₁ s₂)))
        (hpiece (h₂.mono_exp hθ (le_max_right s₁ s₂)))).trans_eq ?_)
    rw [← ENNReal.coe_add]; congr 1; ring
  exact absurd ((upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hC').trans_lt
    (by simpa [s] using max_lt hs₁ hs₂)) (lt_irrefl _)

/-- Finite union stability of `Metric.assouadSpectrum` in doubling spaces. -/
theorem assouadSpectrum_union [IsDoubling X] {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A B : Set X) :
    assouadSpectrum θ (A ∪ B) = max (assouadSpectrum θ A) (assouadSpectrum θ B) := by
  refine le_antisymm ?_ (max_le (assouadSpectrum_mono θ subset_union_left)
    (assouadSpectrum_mono θ subset_union_right))
  by_contra! hlt
  obtain ⟨s₁, hs₁, C₁, h₁⟩ := exists_hasAssouadSpectrumScaling_of_assouadSpectrum_lt
    (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨s₂, hs₂, C₂, h₂⟩ := exists_hasAssouadSpectrumScaling_of_assouadSpectrum_lt
    (lt_of_le_of_lt (le_max_right _ _) hlt)
  obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
  let c : ℝ≥0 := (2 : ℝ≥0) ^ (-θ⁻¹)
  obtain ⟨K, _, hK⟩ := externalCoveringNumber_mul_le_of_isDoublingWith hN
    (c := c) (nnreal_rpow_pos zero_lt_two (-θ⁻¹))
  let s := max s₁ s₂
  obtain ⟨C', hC'⟩ := hasAssouadSpectrumScaling_of_le_cutoff
      (C := (K : ℝ≥0) * (C₁ + C₂)) (δ := (1 / 2 : ℝ≥0))
      (h₁.1.union h₂.1) (Metric.IsBounded.totallyBounded_of_isDoubling (h₁.1.union h₂.1))
      hθ (by norm_num) fun x _ R hR0 hR2 ↦ by
    have hc_mul : c * (2 * R) ^ θ⁻¹ = R ^ θ⁻¹ := by
      dsimp [c]; rw [NNReal.mul_rpow, ← mul_assoc, ← NNReal.rpow_add two_ne_zero,
        neg_add_cancel, NNReal.rpow_zero, one_mul]
    have hpiece : ∀ {S : Set X} {C₀ : ℝ≥0}, HasAssouadSpectrumScaling C₀ θ s S →
        (externalCoveringNumber (R ^ θ⁻¹) (S ∩ closedBall x R) : ℝ≥0∞) ≤
          ↑((K : ℝ≥0) * C₀ * (R / R ^ θ⁻¹) ^ (s : ℝ)) := fun {S C₀} hS ↦ by
      by_cases hne : (S ∩ closedBall x (R : ℝ)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        exact mul_assouadSpectrumScaling_bound one_le_two hθ hR0 (two_mul_le_one_of_le_half hR2)
          hx₀.1 hS <| ((externalCoveringNumber_mono_set (inter_closedBall_subset_two_mul hx₀))
            |>.trans_eq (congrArg (fun r ↦ externalCoveringNumber r _) hc_mul.symm)).trans
            (hK (S ∩ closedBall x₀ (2 * R)) (nnreal_rpow_pos (mul_pos zero_lt_two hR0) θ⁻¹))
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    rw [union_inter_distrib_right]
    refine ((ENat.toENNReal_mono (externalCoveringNumber_union_le _ _ _)).trans_eq
      (ENat.toENNReal_add _ _)).trans ((add_le_add (hpiece (h₁.mono_exp hθ (le_max_left s₁ s₂)))
        (hpiece (h₂.mono_exp hθ (le_max_right s₁ s₂)))).trans_eq ?_)
    rw [← ENNReal.coe_add]; congr 1; ring
  exact absurd ((assouadSpectrum_le_of_hasAssouadSpectrumScaling hC').trans_lt
    (by simpa [s] using max_lt hs₁ hs₂)) (lt_irrefl _)

theorem quasiAssouadDim_union [IsDoubling X] (A B : Set X) :
    quasiAssouadDim (A ∪ B) = max (quasiAssouadDim A) (quasiAssouadDim B) :=
  le_antisymm (iSup₂_le fun _ hθ ↦ (upperAssouadSpectrum_union hθ A B).trans_le
    (max_le_max (upperAssouadSpectrum_le_quasiAssouadDim hθ A)
      (upperAssouadSpectrum_le_quasiAssouadDim hθ B)))
    (max_le (quasiAssouadDim_mono subset_union_left) (quasiAssouadDim_mono subset_union_right))

theorem upperAssouadSpectrum_finset_biUnion [IsDoubling X] {ι : Type*} (F : Finset ι)
    (S : ι → Set X) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (⋃ i ∈ F, S i) = F.sup fun i ↦ upperAssouadSpectrum θ (S i) :=
  finset_biUnion_sup_of_union _ (upperAssouadSpectrum_empty θ) (upperAssouadSpectrum_union hθ) F S

theorem assouadSpectrum_finset_biUnion [IsDoubling X] {ι : Type*} (F : Finset ι)
    (S : ι → Set X) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ (⋃ i ∈ F, S i) = F.sup fun i ↦ assouadSpectrum θ (S i) :=
  finset_biUnion_sup_of_union _ (assouadSpectrum_empty θ) (assouadSpectrum_union hθ) F S

theorem quasiAssouadDim_finset_biUnion [IsDoubling X] {ι : Type*} (F : Finset ι) (S : ι → Set X) :
    quasiAssouadDim (⋃ i ∈ F, S i) = F.sup fun i ↦ quasiAssouadDim (S i) :=
  finset_biUnion_sup_of_union _ quasiAssouadDim_empty quasiAssouadDim_union F S

private lemma upperAssouadSpectrum_eq_zero_of_forall_dist_eq_zero {Z : Type*}
    [PseudoMetricSpace Z] {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) (θ : ℝ) :
    upperAssouadSpectrum θ S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hS : HasUpperAssouadSpectrumScaling 1 θ 0 S from by
    simpa only [ENNReal.coe_zero] using upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hS
  refine ⟨Metric.isBounded_iff.mpr ⟨0, fun x hx y hy ↦ (h0 x hx y hy).le⟩, fun x _ r R _ _ _ ↦ ?_⟩
  have hed : ediam (S ∩ closedBall x (R : ℝ)) ≤ r :=
    (ediam_le fun a ha b hb ↦ by rw [edist_dist, h0 a ha.1 b hb.1, ENNReal.ofReal_zero]).trans
      zero_le
  simpa using ENat.toENNReal_mono
    ((externalCoveringNumber_le_coveringNumber _ _).trans (coveringNumber_le_one_of_ediam_le hed))

private lemma isBounded_image_iff_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) : Bornology.IsBounded (f '' A) ↔ Bornology.IsBounded A := by
  have hdist := biLipschitzOnWith_iff_dist.mp hf; rw [Metric.isBounded_iff, Metric.isBounded_iff]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨K₁ * max D 0, fun x hx y hy ↦ (hdist x hx y hy).1.trans
    (mul_le_mul_of_nonneg_left ((hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
      (le_max_left D 0)) K₁.coe_nonneg)⟩, fun ⟨D, hD⟩ ↦ ⟨K₂ * max D 0, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hdist x hx y hy).2.trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K₂.coe_nonneg)

private lemma totallyBounded_image_of_lipschitzOnWith {L : ℝ≥0} (hL : 0 < L) {f : X → Y}
    {A : Set X} (hA : TotallyBounded A) (hf : LipschitzOnWith L f A) : TotallyBounded (f '' A) :=
  Metric.totallyBounded_iff.mpr fun ε hε ↦ by
    obtain ⟨t, htA, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hA (ε / L) (div_pos hε (NNReal.coe_pos.mpr hL))
    refine ⟨f '' t, ht_fin.image f, ?_⟩; rintro _ ⟨a, haA, rfl⟩
    rcases mem_iUnion₂.mp (ht_cov haA) with ⟨x, hxt, hax⟩
    exact mem_iUnion₂.mpr ⟨f x, mem_image_of_mem f hxt, mem_ball.mpr <|
      (hf.dist_le_mul a haA x (htA hxt)).trans_lt
        ((mul_lt_mul_of_pos_left (mem_ball.mp hax) (NNReal.coe_pos.mpr hL)).trans_eq
          (mul_div_cancel₀ ε (NNReal.coe_pos.mpr hL).ne'))⟩

private lemma externalCoveringNumber_image_closedBall_le {L₁ L₂ r R : ℝ≥0} (hL₂ : 0 < L₂)
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith L₁ L₂ f A) {x : X} (hxA : x ∈ A) :
    externalCoveringNumber r (f '' A ∩ closedBall (f x) R) ≤
      externalCoveringNumber (r / (2 * L₂)) (A ∩ closedBall x (L₁ * R : ℝ≥0)) := by
  have hsub : f '' A ∩ closedBall (f x) (R : ℝ) ⊆ f '' (A ∩ closedBall x (L₁ * R : ℝ≥0)) := by
    rintro _ ⟨⟨a, haA, rfl⟩, hfa⟩
    refine ⟨a, ⟨haA, mem_closedBall.mpr ?_⟩, rfl⟩
    rw [NNReal.coe_mul]
    exact ((biLipschitzOnWith_iff_dist.mp hf) a haA x hxA).1.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hfa) L₁.coe_nonneg)
  have hcov := coveringNumber_image_le_of_lipschitzOnWith (ε := 2 * (r / (2 * L₂)))
    (hf.lipschitzOnWith.mono (inter_subset_left (t := closedBall x ((L₁ * R : ℝ≥0) : ℝ))))
  rw [← mul_assoc, mul_comm L₂ 2, mul_div_cancel₀ r (mul_pos zero_lt_two hL₂).ne'] at hcov
  exact (externalCoveringNumber_mono_set hsub).trans <|
    (externalCoveringNumber_le_coveringNumber _ _).trans <|
      hcov.trans (coveringNumber_two_mul_le_externalCoveringNumber (r / (2 * L₂)) _)

private lemma externalCoveringNumber_closedBall_le_image {L₁ L₂ r R : ℝ≥0} (hL₁ : 0 < L₁)
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith L₁ L₂ f A) {x : X} (hxA : x ∈ A) :
    externalCoveringNumber r (A ∩ closedBall x R) ≤
      externalCoveringNumber (r / (2 * L₁)) (f '' A ∩ closedBall (f x) (L₂ * R : ℝ≥0)) := by
  have hsub : f '' (A ∩ closedBall x (R : ℝ)) ⊆ f '' A ∩ closedBall (f x) (L₂ * R : ℝ≥0) := by
    rintro _ ⟨a, ⟨haA, hax⟩, rfl⟩
    refine ⟨mem_image_of_mem f haA, mem_closedBall.mpr ?_⟩
    rw [NNReal.coe_mul]
    exact ((biLipschitzOnWith_iff_dist.mp hf) a haA x hxA).2.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hax) L₂.coe_nonneg)
  have hcov := coveringNumber_le_image_of_antilipschitzOnWith (ε := 2 * (r / (2 * L₁)))
    (hf.antilipschitzOnWith.mono (inter_subset_left (t := closedBall x (R : ℝ))))
  rw [← mul_assoc, mul_comm L₁ 2, mul_div_cancel₀ r (mul_pos zero_lt_two hL₁).ne'] at hcov
  exact (externalCoveringNumber_le_coveringNumber _ _).trans <|
    hcov.trans <| (coveringNumber_two_mul_le_externalCoveringNumber (r / (2 * L₁)) _).trans
      (externalCoveringNumber_mono_set hsub)

private lemma upperAssouadSpectrum_le_of_cover_transfer {Z W : Type*} [PseudoMetricSpace Z]
    [PseudoMetricSpace W] {S : Set Z} {T : Set W} {L₁ L₂ : ℝ≥0} {θ : ℝ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hSbdd : Bornology.IsBounded S) (hStb : TotallyBounded S)
    (htransfer : ∀ z ∈ S, ∃ w ∈ T, ∀ r R : ℝ≥0,
      externalCoveringNumber r (S ∩ closedBall z R) ≤
        externalCoveringNumber (r / (2 * L₂)) (T ∩ closedBall w (L₁ * R : ℝ≥0))) :
    upperAssouadSpectrum θ S ≤ upperAssouadSpectrum θ T := by
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  obtain ⟨C', hC'⟩ := hasUpperAssouadSpectrumScaling_of_le_cutoff
      (C := (2 * L₁ * L₂) ^ (s : ℝ) * C) (s := s) (δ := L₁⁻¹) hSbdd hStb hθ
      (inv_pos.mpr hL₁_pos) fun z hz r R hr0 hrR hRδ ↦ by
    obtain ⟨w, hwT, hcov⟩ := htransfer z hz
    have hLR1 : L₁ * R ≤ 1 :=
      (mul_le_mul_of_nonneg_left hRδ zero_le).trans_eq (mul_inv_cancel₀ hL₁_pos.ne')
    have h1L₂ : 1 ≤ 2 * L₂ := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith [show (1 : ℝ) ≤ L₂ from hL₂]
    have hr'1 : r / (2 * L₂) ≤ (L₁ * R) ^ θ⁻¹ := (div_le_self zero_le h1L₂).trans
      (hrR.trans (NNReal.rpow_le_rpow (le_mul_of_one_le_left zero_le hL₁)
        (inv_nonneg.mpr hθ.1.le)))
    have hscale : C * ((L₁ * R) / (r / (2 * L₂))) ^ (s : ℝ) =
        ((2 * L₁ * L₂) ^ (s : ℝ) * C) * (R / r) ^ (s : ℝ) :=
      (by congr 2; rw [div_div_eq_mul_div]; congr 1; ring :
        C * ((L₁ * R) / (r / (2 * L₂))) ^ (s : ℝ) =
          C * (((2 * L₁ * L₂) * R) / r) ^ (s : ℝ)).trans
        (scale_div_mul_rpow (2 * L₁ * L₂) C R r s)
    exact (ENat.toENNReal_mono (hcov r R)).trans
      ((hC.2 hwT (div_pos hr0 (mul_pos zero_lt_two (zero_lt_one.trans_le hL₂))) hr'1 hLR1).trans_eq
        (congrArg ENNReal.ofNNReal hscale))
  exact upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hC'

/-- Bi-Lipschitz invariance of `Metric.upperAssouadSpectrum` in doubling spaces. -/
theorem _root_.BiLipschitzOnWith.upperAssouadSpectrum_image [IsDoubling X] {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (f '' A) = upperAssouadSpectrum θ A := by
  by_cases hK : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hf0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK
    rw [upperAssouadSpectrum_eq_zero_of_forall_dist_eq_zero hf0,
      upperAssouadSpectrum_eq_zero_of_forall_dist_eq_zero hA0]
  by_cases hAbdd : Bornology.IsBounded A
  · have hfAbdd := (isBounded_image_iff_of_biLipschitzOnWith hf).mpr hAbdd
    let L₁ : ℝ≥0 := max K₁ 1; let L₂ : ℝ≥0 := max K₂ 1
    have hL₁_ge : 1 ≤ L₁ := le_max_right K₁ 1; have hL₂_ge : 1 ≤ L₂ := le_max_right K₂ 1
    have hfL := hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
    have htbA := Metric.IsBounded.totallyBounded_of_isDoubling hAbdd
    have htbfA := totallyBounded_image_of_lipschitzOnWith (zero_lt_one.trans_le hL₂_ge) htbA
      hfL.lipschitzOnWith
    refine le_antisymm ?_ (upperAssouadSpectrum_le_of_cover_transfer hL₂_ge hL₁_ge hθ hAbdd htbA
        fun x hxA ↦ ⟨f x, mem_image_of_mem f hxA, fun _ _ ↦
          externalCoveringNumber_closedBall_le_image (zero_lt_one.trans_le hL₁_ge) hfL hxA⟩)
    refine upperAssouadSpectrum_le_of_cover_transfer hL₁_ge hL₂_ge hθ hfAbdd htbfA ?_
    rintro _ ⟨x, hxA, rfl⟩
    exact ⟨x, hxA, fun _ _ ↦
      externalCoveringNumber_image_closedBall_le (zero_lt_one.trans_le hL₂_ge) hfL hxA⟩
  · rw [upperAssouadSpectrum_eq_top_of_not_isBounded
      (mt (isBounded_image_iff_of_biLipschitzOnWith hf).mp hAbdd),
      upperAssouadSpectrum_eq_top_of_not_isBounded hAbdd]

/-- Bi-Lipschitz invariance of `Metric.assouadSpectrum` in doubling spaces. -/
theorem _root_.BiLipschitzOnWith.assouadSpectrum_image [IsDoubling X] {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ (f '' A) = assouadSpectrum θ A := by
  by_cases hK : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hf0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK
    exact le_antisymm ((assouadSpectrum_le_upperAssouadSpectrum θ _).trans_eq
      (upperAssouadSpectrum_eq_zero_of_forall_dist_eq_zero hf0 θ)) zero_le |>.trans
      (le_antisymm ((assouadSpectrum_le_upperAssouadSpectrum θ _).trans_eq
        (upperAssouadSpectrum_eq_zero_of_forall_dist_eq_zero hA0 θ)) zero_le).symm
  by_cases hAbdd : Bornology.IsBounded A
  · have hfAbdd := (isBounded_image_iff_of_biLipschitzOnWith hf).mpr hAbdd
    let L₁ : ℝ≥0 := max K₁ 1; let L₂ : ℝ≥0 := max K₂ 1
    have hL₁_ge : 1 ≤ L₁ := le_max_right K₁ 1; have hL₂_ge : 1 ≤ L₂ := le_max_right K₂ 1
    have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁_ge
    have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂_ge
    have hfL := hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
    have htbA := Metric.IsBounded.totallyBounded_of_isDoubling hAbdd
    have htbfA := totallyBounded_image_of_lipschitzOnWith hL₂_pos htbA hfL.lipschitzOnWith
    obtain ⟨N, hN⟩ := IsDoubling.exists_isDoublingWith (X := X)
    refine le_antisymm ?_ ?_
    · have hL₁θ_pos : 0 < L₁ ^ θ⁻¹ := nnreal_rpow_pos hL₁_pos θ⁻¹
      let c : ℝ≥0 := (2 * L₂ * L₁ ^ θ⁻¹)⁻¹
      obtain ⟨K, _, hK_cov⟩ := externalCoveringNumber_mul_le_of_isDoublingWith hN
        (c := c) (inv_pos.mpr (mul_pos (mul_pos zero_lt_two hL₂_pos) hL₁θ_pos))
      refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
      obtain ⟨C', hC'⟩ := hasAssouadSpectrumScaling_of_le_cutoff (C := (K : ℝ≥0) * C) (s := s)
          (δ := L₁⁻¹) hfAbdd htbfA hθ (inv_pos.mpr hL₁_pos) fun y hy R hR0 hRδ ↦ by
        rcases hy with ⟨x, hxA, rfl⟩
        have hLR1 : L₁ * R ≤ 1 :=
          (mul_le_mul_of_nonneg_left hRδ zero_le).trans_eq (mul_inv_cancel₀ hL₁_pos.ne')
        have hc_eq : c * (L₁ * R) ^ θ⁻¹ = R ^ θ⁻¹ / (2 * L₂) := by
          dsimp [c]; rw [NNReal.mul_rpow, mul_inv, mul_assoc (2 * L₂)⁻¹,
            inv_mul_cancel_left₀ hL₁θ_pos.ne', inv_mul_eq_div]
        have hcov_f := externalCoveringNumber_image_closedBall_le (r := R ^ θ⁻¹) (R := R)
          hL₂_pos hfL hxA
        rw [← hc_eq] at hcov_f
        exact mul_assouadSpectrumScaling_bound hL₁_ge hθ hR0 hLR1 hxA hC <|
          hcov_f.trans (hK_cov (A ∩ closedBall x (L₁ * R : ℝ≥0))
            (nnreal_rpow_pos (mul_pos hL₁_pos hR0) θ⁻¹))
      exact assouadSpectrum_le_of_hasAssouadSpectrumScaling hC'
    · let M₀ : ℕ := max N 2; let s₀ : ℝ≥0 := Real.toNNReal (Real.log M₀ / Real.log 2)
      have hhom : IsAssouadHomogeneous (M₀ : ℝ≥0) s₀ (univ : Set X) := hN.isAssouadHomogeneous_univ
      let c : ℝ≥0 := (L₂ * (2 * L₁) ^ θ)⁻¹
      have h2L₁_ge : 1 ≤ 2 * L₁ := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith [show (1 : ℝ) ≤ L₁ from hL₁_ge]
      have hc_pos : 0 < c :=
        inv_pos.mpr (mul_pos hL₂_pos (nnreal_rpow_pos (zero_lt_one.trans_le h2L₁_ge) θ))
      have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hL₂_ge
        (NNReal.one_le_rpow h2L₁_ge hθ.1.le))
      have hL₂c : L₂ * c = (2 * L₁) ^ (-θ) := by
        dsimp [c]
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hL₂_pos.ne', one_mul, ← NNReal.rpow_neg]
      refine le_iInf₂ fun s ⟨C, hC⟩ ↦ assouadSpectrum_le_of_hasAssouadSpectrumScaling
        (C := (M₀ : ℝ≥0) * (2 / c) ^ (s₀ : ℝ) * (C * ((2 * L₁) ^ (1 - θ)) ^ (s : ℝ)))
        ⟨hAbdd, fun x _ R hR0 hR1 ↦ ?_⟩
      let R₀ : ℝ≥0 := c * R; let R₁ : ℝ≥0 := L₂ * R₀
      have hR₀_pos : 0 < R₀ := mul_pos hc_pos hR0
      have hR₁_eq : R₁ = (2 * L₁) ^ (-θ) * R := by dsimp [R₁, R₀]; rw [← mul_assoc, hL₂c]
      have hR₁_le1 : R₁ ≤ 1 := hR₁_eq ▸ (mul_le_of_le_one_left zero_le (by
        rw [NNReal.rpow_neg]; exact inv_le_one_of_one_le₀
          (NNReal.one_le_rpow h2L₁_ge hθ.1.le))).trans hR1
      have hR₁_inv : R ^ θ⁻¹ / (2 * L₁) = R₁ ^ θ⁻¹ := by
        rw [hR₁_eq, NNReal.mul_rpow, ← NNReal.rpow_mul, neg_mul, mul_inv_cancel₀ hθ.1.ne',
          NNReal.rpow_neg_one, inv_mul_eq_div]
      obtain ⟨D, hD_sub, hD_fin, hD_cov, hD_card⟩ := exists_set_encard_eq_coveringNumber
        (totallyBounded_coveringNumber_lt_top (htbA.subset inter_subset_left) hR₀_pos).ne
      have hD_le : (hD_fin.toFinset.card : ℝ≥0∞) ≤ ↑((M₀ : ℝ≥0) * (2 / c) ^ (s₀ : ℝ)) := by
        have hhom_x := hhom (mem_univ x) (half_pos hR₀_pos)
          ((NNReal.half_le_self R₀).trans (mul_le_of_le_one_left zero_le hc_le1))
        rw [show R / (R₀ / 2) = 2 / c by
          dsimp [R₀]
          rw [div_div_eq_mul_div, mul_comm R 2, mul_div_mul_right 2 c hR0.ne']] at hhom_x
        rw [show (hD_fin.toFinset.card : ℝ≥0∞) = (coveringNumber R₀ (A ∩ closedBall x R) : ℝ≥0∞) by
          simpa [hD_card] using congrArg ENat.toENNReal hD_fin.encard_eq_coe_toFinset_card.symm]
        exact (ENat.toENNReal_mono (((coveringNumber_two_mul_le_externalCoveringNumber (R₀ / 2)
          (A ∩ closedBall x R)).trans_eq' (by rw [mul_div_cancel₀ R₀ two_ne_zero])).trans
          (externalCoveringNumber_mono_set (inter_subset_inter_left _ (subset_univ A))))).trans
            hhom_x
      have hsub_D : A ∩ closedBall x (R : ℝ) ⊆ ⋃ a ∈ hD_fin.toFinset, A ∩ closedBall a R₀ :=
        fun z hz ↦ let ⟨a, haD, hza⟩ :=
          mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hD_cov hz)
        mem_iUnion₂.mpr ⟨a, hD_fin.mem_toFinset.mpr haD, hz.1, hza⟩
      have hdiv_eq : R₁ / R₁ ^ θ⁻¹ = (2 * L₁) ^ (1 - θ) * (R / R ^ θ⁻¹) := by
        rw [← hR₁_inv, hR₁_eq, div_div_eq_mul_div, mul_comm _ (2 * L₁), ← mul_assoc,
          ← NNReal.rpow_one_add' (by linarith [hθ.2]), show 1 + -θ = 1 - θ by ring, mul_div_assoc]
      let B : ℝ≥0 := C * ((2 * L₁) ^ (1 - θ)) ^ (s : ℝ) * (R / R ^ θ⁻¹) ^ (s : ℝ)
      have hsum : (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤
          (hD_fin.toFinset.card : ℝ≥0∞) * ↑B := by
        refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub_D).trans
          (externalCoveringNumber_biUnion_le _ hD_fin.toFinset _))).trans ?_
        rw [toENNReal_finset_sum]
        refine (Finset.sum_le_sum (g := fun _ ↦ (↑B : ℝ≥0∞)) fun a ha ↦ ?_).trans_eq (by simp)
        have haA : a ∈ A := (hD_sub (hD_fin.mem_toFinset.mp ha)).1
        have hcov_a :=
          externalCoveringNumber_closedBall_le_image (r := R ^ θ⁻¹) (R := R₀) hL₁_pos hfL haA
        rw [hR₁_inv] at hcov_a
        exact (ENat.toENNReal_mono hcov_a).trans
          ((hC.2 (mem_image_of_mem f haA) (mul_pos hL₂_pos hR₀_pos) hR₁_le1).trans_eq
            (by dsimp [B]; rw [hdiv_eq, NNReal.mul_rpow]; push_cast; ring))
      exact hsum.trans ((mul_le_mul_of_nonneg_right hD_le zero_le).trans_eq (by dsimp [B]; ring))
  · rw [assouadSpectrum_eq_top_of_not_isBounded
      (mt (isBounded_image_iff_of_biLipschitzOnWith hf).mp hAbdd),
      assouadSpectrum_eq_top_of_not_isBounded hAbdd]

/-- Bi-Lipschitz invariance of `Metric.quasiAssouadDim` in doubling spaces. -/
theorem _root_.BiLipschitzOnWith.quasiAssouadDim_image [IsDoubling X] {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) :
    quasiAssouadDim (f '' A) = quasiAssouadDim A :=
  iSup_congr fun _ ↦ iSup_congr fun hθ ↦ hf.upperAssouadSpectrum_image hθ

theorem _root_.BiLipschitzOnWith.assouadPhaseTransition_image [IsDoubling X] {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) :
    assouadPhaseTransition (f '' A) = assouadPhaseTransition A := by
  dsimp [assouadPhaseTransition]; congr 1; congr 1; ext θ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hθ; rw [hf.assouadSpectrum_image hθ, hf.quasiAssouadDim_image]

theorem _root_.BiLipschitzOnWith.hasThreeParameterAssouadSpectrum_image_iff [IsDoubling X]
    {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A) :
    HasThreeParameterAssouadSpectrum (f '' A) ↔ HasThreeParameterAssouadSpectrum A := by
  simp only [HasThreeParameterAssouadSpectrum, hf.upperBoxDim_image, hf.quasiAssouadDim_image,
    hf.assouadPhaseTransition_image]
  exact or_congr_right (forall₂_congr fun θ hθ ↦ by rw [hf.assouadSpectrum_image hθ])

end ClosureUnionAndBiLipschitz

/-! ### Exact Evaluations on `[0, 1]` and Non-Vacuity Witnesses -/

section Witnesses

private lemma not_isBounded_univ_real : ¬ Bornology.IsBounded (univ : Set ℝ) := fun h ↦ by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h
  have h1 := hC (mem_univ (0 : ℝ)) (mem_univ (max C 0 + 1))
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith [le_max_right C 0])] at h1
  linarith [le_max_left C 0]

/-- The Assouad spectrum of $[0, 1] \subseteq \mathbb{R}$ equals $1$ for $\theta \in (0, 1)$. -/
theorem assouadSpectrum_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm (((assouadSpectrum_le_upperAssouadSpectrum θ _).trans
      (upperAssouadSpectrum_le_quasiAssouadDim hθ _)).trans
      ((Metric.isBounded_Icc (0 : ℝ) 1).quasiAssouadDim_le_assouadDim.trans_eq
        assouadDim_Icc_zero_one))
    (upperBoxDim_Icc_zero_one ▸
      (Metric.isBounded_Icc (0 : ℝ) 1).upperBoxDim_le_assouadSpectrum hθ)

theorem upperAssouadSpectrum_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm ((upperAssouadSpectrum_le_quasiAssouadDim hθ _).trans
      ((Metric.isBounded_Icc (0 : ℝ) 1).quasiAssouadDim_le_assouadDim.trans_eq
        assouadDim_Icc_zero_one))
    ((assouadSpectrum_Icc_zero_one hθ).symm.trans_le (assouadSpectrum_le_upperAssouadSpectrum θ _))

theorem quasiAssouadDim_Icc_zero_one : quasiAssouadDim (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm ((Metric.isBounded_Icc (0 : ℝ) 1).quasiAssouadDim_le_assouadDim.trans_eq
      assouadDim_Icc_zero_one)
    ((upperAssouadSpectrum_Icc_zero_one (θ := 1 / 2) (by norm_num)).symm.trans_le
      (upperAssouadSpectrum_le_quasiAssouadDim (by norm_num) _))

theorem assouadPhaseTransition_Icc_zero_one : assouadPhaseTransition (Icc (0 : ℝ) 1) = 0 := by
  have hS : insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 |
      assouadSpectrum θ (Icc (0 : ℝ) 1) = quasiAssouadDim (Icc (0 : ℝ) 1)} = Ioc (0 : ℝ) 1 := by
    ext θ; constructor
    · rintro (rfl | ⟨hθ, _⟩); exacts [⟨zero_lt_one, le_rfl⟩, ⟨hθ.1, hθ.2.le⟩]
    · rintro ⟨h0, h1⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h0, hlt⟩,
          (assouadSpectrum_Icc_zero_one ⟨h0, hlt⟩).trans quasiAssouadDim_Icc_zero_one.symm⟩
  rw [assouadPhaseTransition, hS, csInf_Ioc zero_lt_one]

theorem hasThreeParameterAssouadSpectrum_Icc_zero_one :
    HasThreeParameterAssouadSpectrum (Icc (0 : ℝ) 1) :=
  Or.inl (upperBoxDim_Icc_zero_one.trans quasiAssouadDim_Icc_zero_one.symm)

theorem exists_hasUpperAssouadSpectrumScaling {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ A : Set ℝ, HasUpperAssouadSpectrumScaling 2 θ 1 A :=
  ⟨Icc 0 1, (isAssouadHomogeneous_two_one_univ_real.mono_set (subset_univ _))
    |>.hasUpperAssouadSpectrumScaling (Metric.isBounded_Icc 0 1) hθ⟩

theorem exists_not_hasUpperAssouadSpectrumScaling (C s : ℝ≥0) (θ : ℝ) :
    ∃ A : Set ℝ, ¬ HasUpperAssouadSpectrumScaling C θ s A :=
  ⟨univ, fun h ↦ not_isBounded_univ_real h.1⟩

theorem exists_hasAssouadSpectrumScaling {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ A : Set ℝ, HasAssouadSpectrumScaling 2 θ 1 A :=
  let ⟨A, hA⟩ := exists_hasUpperAssouadSpectrumScaling hθ; ⟨A, hA.hasAssouadSpectrumScaling⟩

theorem exists_not_hasAssouadSpectrumScaling (C s : ℝ≥0) (θ : ℝ) :
    ∃ A : Set ℝ, ¬ HasAssouadSpectrumScaling C θ s A :=
  ⟨univ, fun h ↦ not_isBounded_univ_real h.1⟩

end Witnesses

end Metric

end
