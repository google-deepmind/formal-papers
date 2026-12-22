module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.Independence
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.MeasureTheory.Measure.BooleanPartition
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Completely Random Measures and Lévy–Itô Jump-Integral Representations

Kingman's completely random measures on arbitrary measurable spaces, restriction-independence and
Laplace-functional factorization equivalences, permanence calculus, diffuse separation witness, and
the Lévy–Itô jump-integral construction with its Lévy–Khintchine Laplace functional and `L²` moment
formulas.

## Main declarations

- `ProbabilityTheory.IsCompletelyRandomMeasure`, `MeasureTheory.Measure.levyItoJumpMeasure`:
  completely random measures and Lévy–Itô jump-integral measures.
- `ProbabilityTheory.isCompletelyRandomMeasure_tfae`,
  `ProbabilityTheory.IsCompletelyRandomMeasure.iIndepFun_restrict`: restriction-independence and
  Laplace-factorization characterizations.
- `ProbabilityTheory.IsCompletelyRandomMeasure.map`,
  `ProbabilityTheory.IsCompletelyRandomMeasure.withDensity`,
  `ProbabilityTheory.iIndepFun.isCompletelyRandomMeasure_sum`: permanence calculus.
- `ProbabilityTheory.not_isCompletelyRandomMeasure_uniformScaledInterval`,
  `ProbabilityTheory.exists_isCompletelyRandomMeasure_real`: separation and positive witnesses.
- `TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_levyItoJumpMeasure`,
  `TauCeti.Probability.IsPoissonRandomMeasure.covariance_integral_levyItoJumpMeasure`:
  Lévy–Khintchine Laplace functional and `L²` moments of Lévy–Itô jump-integral random measures.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory
section CompletelyRandomDef
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {ξ : Ω → Measure X}

/-- A random measure `ξ : Ω → Measure X` is a **completely random measure** under `P` if `P` is a
probability measure, `ξ` is Giry-measurable, and for every `n : ℕ` and pairwise disjoint family
`A : Fin n → Set X` of measurable sets, the `ℝ≥0∞`-valued evaluation random variables
`ω ↦ ξ ω (A i)` are mutually independent under `P`. -/
def IsCompletelyRandomMeasure (P : Measure Ω) (ξ : Ω → Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable ξ ∧
    ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
      iIndepFun (fun i ω ↦ ξ ω (A i)) P

/-- Defining characterization of `ProbabilityTheory.IsCompletelyRandomMeasure`. -/
theorem isCompletelyRandomMeasure_def (P : Measure Ω) (ξ : Ω → Measure X) :
    IsCompletelyRandomMeasure P ξ ↔ IsProbabilityMeasure P ∧ Measurable ξ ∧
      ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
        iIndepFun (fun i ω ↦ ξ ω (A i)) P := (Iff.rfl)

/-- Logical characterization of `ProbabilityTheory.IsCompletelyRandomMeasure`. -/
@[simp, grind =] theorem isCompletelyRandomMeasure_iff :
    IsCompletelyRandomMeasure P ξ ↔ IsProbabilityMeasure P ∧ Measurable ξ ∧
      ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
        iIndepFun (fun i ω ↦ ξ ω (A i)) P := (Iff.rfl)

/-- The underlying sample measure of a completely random measure is a probability measure. -/
theorem IsCompletelyRandomMeasure.isProbabilityMeasure (h : IsCompletelyRandomMeasure P ξ) :
    IsProbabilityMeasure P := (isCompletelyRandomMeasure_iff.mp h).1

/-- A completely random measure is Giry-measurable. -/
@[fun_prop] theorem IsCompletelyRandomMeasure.measurable (h : IsCompletelyRandomMeasure P ξ) :
    Measurable ξ := (isCompletelyRandomMeasure_iff.mp h).2.1

/-- Evaluations of a completely random measure on finite disjoint sets are mutually independent. -/
theorem IsCompletelyRandomMeasure.iIndepFun (h : IsCompletelyRandomMeasure P ξ) {n : ℕ}
    {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ ξ ω (A i)) P :=
  (isCompletelyRandomMeasure_iff.mp h).2.2 n A hA hd

/-- Evaluations of a completely random measure on two disjoint measurable sets are independent. -/
theorem IsCompletelyRandomMeasure.indepFun (h : IsCompletelyRandomMeasure P ξ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    IndepFun (fun ω ↦ ξ ω A) (fun ω ↦ ξ ω B) P := by
  refine (h.iIndepFun (A := ![A, B]) (fun i ↦ by fin_cases i <;> assumption) fun i j hij ↦ ?_)
    |>.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  exacts [hd, hd.symm]
end CompletelyRandomDef
end ProbabilityTheory
namespace MeasureTheory.Measure
section LevyItoJumpMeasure
variable {X : Type*} [MeasurableSpace X]

/-- Fixed-weight density multiplication `μ ↦ μ.withDensity w` is Giry-measurable. -/
@[fun_prop] theorem measurable_withDensity_const {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun μ : Measure X ↦ μ.withDensity w :=
  measurable_of_measurable_coe _ fun A hA ↦ by
    simpa only [withDensity_apply _ hA, lintegral_indicator hA] using
      measurable_lintegral (hw.indicator hA)

/-- Restriction `μ ↦ μ.restrict S` to a fixed measurable set `S` is Giry-measurable. -/
@[fun_prop] theorem measurable_restrict_const {S : Set X} (hS : MeasurableSet S) :
    Measurable fun μ : Measure X ↦ μ.restrict S :=
  measurable_of_measurable_coe _ fun _ hA ↦ by
    simpa only [Measure.restrict_apply hA] using measurable_coe (hA.inter hS)

/-- The **Lévy–Itô jump-integral measure** `μ₀ + (M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst`
combining deterministic drift `μ₀ : Measure X` with jump-weighted location projection of `M`. -/
def levyItoJumpMeasure (μ₀ : Measure X) (M : Measure (X × ℝ≥0)) : Measure X :=
  μ₀ + (M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst

/-- Defining equation for `MeasureTheory.Measure.levyItoJumpMeasure`. -/
theorem levyItoJumpMeasure_def (μ₀ : Measure X) (M : Measure (X × ℝ≥0)) :
    levyItoJumpMeasure μ₀ M = μ₀ + (M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst := (rfl)

/-- Evaluation of `levyItoJumpMeasure μ₀ M` on a measurable set `A`. -/
@[simp, grind =] theorem levyItoJumpMeasure_apply (μ₀ : Measure X) (M : Measure (X × ℝ≥0))
    {A : Set X} (hA : MeasurableSet A) :
    levyItoJumpMeasure μ₀ M A = μ₀ A + ∫⁻ p in A ×ˢ univ, (p.2 : ℝ≥0∞) ∂M := by
  have hpre : Prod.fst ⁻¹' A = (A ×ˢ (univ : Set ℝ≥0)) := by ext; simp
  rw [levyItoJumpMeasure_def, add_apply, map_apply measurable_fst hA,
    withDensity_apply _ (measurable_fst hA), hpre]

/-- With zero jump measure, `levyItoJumpMeasure μ₀ 0` reduces to the drift `μ₀`. -/
@[simp, grind =] theorem levyItoJumpMeasure_zero_right (μ₀ : Measure X) :
    levyItoJumpMeasure μ₀ 0 = μ₀ := by simp [levyItoJumpMeasure_def]

/-- With zero drift, `levyItoJumpMeasure 0 M` reduces to the jump-weighted projection of `M`. -/
@[simp, grind =] theorem levyItoJumpMeasure_zero_left (M : Measure (X × ℝ≥0)) :
    levyItoJumpMeasure 0 M = (M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst := by
  simp [levyItoJumpMeasure_def]

/-- Lebesgue integration of measurable `f : X → ℝ≥0∞` against `levyItoJumpMeasure μ₀ M`. -/
theorem lintegral_levyItoJumpMeasure (μ₀ : Measure X) (M : Measure (X × ℝ≥0)) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂levyItoJumpMeasure μ₀ M = (∫⁻ x, f x ∂μ₀) + ∫⁻ p, (p.2 : ℝ≥0∞) * f p.1 ∂M := by
  have hd := lintegral_withDensity_eq_lintegral_mul M
    (f := fun p : X × ℝ≥0 ↦ (p.2 : ℝ≥0∞)) (by fun_prop) (hf.comp measurable_fst)
  simp only [Pi.mul_apply, Function.comp_apply] at hd
  rw [levyItoJumpMeasure_def, lintegral_add_measure, lintegral_map hf measurable_fst, hd]

/-- The Lévy–Itô jump-integral functional `M ↦ levyItoJumpMeasure μ₀ M` is Giry-measurable. -/
@[fun_prop] theorem measurable_levyItoJumpMeasure (μ₀ : Measure X) :
    Measurable (levyItoJumpMeasure μ₀) :=
  measurable_const.add ((measurable_map Prod.fst measurable_fst).comp
    (measurable_withDensity_const (measurable_coe_nnreal_ennreal.comp measurable_snd)))
end LevyItoJumpMeasure
end MeasureTheory.Measure
namespace ProbabilityTheory
section TFAE
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {ξ : Ω → Measure X}

private lemma iIndepFun_curry {ι : Type*} {κ : ι → Type*} {𝓧 : (i : ι) → κ i → Type*}
    [∀ i j, MeasurableSpace (𝓧 i j)] {Y : (i : ι) → (j : κ i) → Ω → 𝓧 i j}
    (mY : ∀ i j, Measurable (Y i j))
    (h : iIndepFun (fun (p : (i : ι) × κ i) ω ↦ Y p.1 p.2 ω) P) :
    iIndepFun (fun i ω j ↦ Y i j ω) P := by
  let := h.isProbabilityMeasure
  have heq : (fun ω i j ↦ Y i j ω) = (MeasurableEquiv.piCurry 𝓧) ∘ (fun ω p ↦ Y p.1 p.2 ω) := by
    ext; simp [Sigma.curry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), heq,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mp h,
    Measure.infinitePi_map_piCurry (fun i j ↦ P.map (Y i j))]
  congrm Measure.infinitePi fun i ↦ ?_
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).mp
    (ProbabilityTheory.iIndepFun.precomp (g := Sigma.mk i) sigma_mk_injective h)).symm

/-- For a completely random measure `ξ`, the restricted random measures `ω ↦ (ξ ω).restrict (A i)`
on any finite pairwise disjoint measurable family are mutually independent. -/
theorem IsCompletelyRandomMeasure.iIndepFun_restrict_fin
    (h : IsCompletelyRandomMeasure P ξ) {n : ℕ} {A : Fin n → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ (ξ ω).restrict (A i)) P := by
  classical
  have hm (i : Fin n) : Measurable fun ω ↦ (ξ ω).restrict (A i) :=
    (Measure.measurable_restrict_const (hA i)).comp h.measurable
  rw [iIndepFun_measure_iff fun i ↦ (hm i).aemeasurable]
  intro I J
  let idx := Σ k : I, (J k → Bool)
  let e := Fintype.equivFin idx
  let c (k : I) : X → (J k → Bool) := fun x B ↦ decide (x ∈ B.val.val)
  have hc (k : I) : Measurable (c k) := TauCeti.measurable_pi_decide_mem fun B ↦ B.val.property
  let atom : idx → Set X := fun p ↦ A p.1.val ∩ c p.1 ⁻¹' {p.2}
  have hatom_m (p : idx) : MeasurableSet (atom p) :=
    (hA p.1.val).inter (hc p.1 (measurableSet_singleton p.2))
  have hatom_p : Pairwise (Disjoint on atom) := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hpq; dsimp [Function.onFun, atom]
    by_cases hk : k₁ = k₂
    · subst hk
      exact (pairwise_disjoint_fiber (c k₁) fun hb ↦ hpq (congrArg _ hb)).mono
        inter_subset_right inter_subset_right
    · exact (hd (Subtype.coe_ne_coe.mpr hk)).mono inter_subset_left inter_subset_left
  have hind_idx : ProbabilityTheory.iIndepFun (fun p : idx ↦ fun ω ↦ ξ ω (atom p)) P :=
    ProbabilityTheory.iIndepFun.of_precomp (f := fun p : idx ↦ fun ω ↦ ξ ω (atom p))
      e.symm.surjective <|
      h.iIndepFun (fun u ↦ hatom_m (e.symm u)) fun _ _ huv ↦ hatom_p (e.symm.injective.ne huv)
  have hind_blocks :=
    iIndepFun_curry (fun k b ↦ (Measure.measurable_coe (hatom_m ⟨k, b⟩)).comp h.measurable) hind_idx
  let Φ (k : I) (v : (J k → Bool) → ℝ≥0∞) (B : J k) : ℝ≥0∞ :=
    ∑ b ∈ Finset.univ.filter (fun b : J k → Bool ↦ b B = true), v b
  refine (hind_blocks.comp Φ fun _ ↦ Measurable.of_eval fun _ ↦
    Finset.measurable_fun_sum _ fun b _ ↦ measurable_pi_apply b).congr
    fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  funext B; dsimp [Φ, atom, c]
  rw [((ξ ω).restrict (A k.val)).apply_eq_sum_mem_partition (fun D : J k ↦ D.val.property) B]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Measure.restrict_apply (hc k (measurableSet_singleton b)), inter_comm]

/-- Restrictions of a completely random measure to any pairwise disjoint measurable family indexed
by an arbitrary type `ι` are mutually independent. -/
theorem IsCompletelyRandomMeasure.iIndepFun_restrict
    (h : IsCompletelyRandomMeasure P ξ) {ι : Type*} {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ (ξ ω).restrict (A i)) P := by
  classical
  refine iIndepFun_iff_finset.mpr fun I ↦ ?_
  let e := Fintype.equivFin I
  exact ProbabilityTheory.iIndepFun.of_precomp
    (f := I.restrict fun i ω ↦ (ξ ω).restrict (A i)) e.symm.surjective <|
    h.iIndepFun_restrict_fin (A := fun j ↦ A (e.symm j)) (fun j ↦ hA (e.symm j)) fun _ _ hij ↦
      hd (Subtype.coe_ne_coe.mpr (e.symm.injective.ne hij))

/-- For a completely random measure `ξ`, the restrictions `ω ↦ (ξ ω).restrict A` and
`ω ↦ (ξ ω).restrict B` to any two disjoint measurable sets `A` and `B` are independent. -/
theorem IsCompletelyRandomMeasure.indepFun_restrict
    (h : IsCompletelyRandomMeasure P ξ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) :
    IndepFun (fun ω ↦ (ξ ω).restrict A) (fun ω ↦ (ξ ω).restrict B) P := by
  refine (h.iIndepFun_restrict_fin (A := ![A, B]) (fun i ↦ by fin_cases i <;> assumption)
    fun i j hij ↦ ?_).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  exacts [hd, hd.symm]

private lemma laplaceFunctional_sum_indicator_of_iIndepFun_restrict
    (hξ : Measurable ξ) {n : ℕ} {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hind : iIndepFun (fun i ω ↦ (ξ ω).restrict (A i)) P)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    P.laplaceFunctional ξ (fun x ↦ ∑ i, (A i).indicator (f i) x) =
      ∏ i, P.laplaceFunctional ξ ((A i).indicator (f i)) := by
  have hpt (ω : Ω) :
      (ENNReal.expNeg (∫⁻ x, (∑ i, (A i).indicator (f i) x) ∂ξ ω) : ℝ≥0∞) =
        ∏ i, (ENNReal.expNeg (∫⁻ x, f i x ∂(ξ ω).restrict (A i)) : ℝ≥0∞) := by
    rw [lintegral_finsetSum _ fun i _ ↦ (hf i).indicator (hA i),
      ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [lintegral_indicator (hA i)]
  have hind_fac : iIndepFun
      (fun i ω ↦ (ENNReal.expNeg (∫⁻ x, f i x ∂(ξ ω).restrict (A i)) : ℝ≥0∞)) P :=
    hind.comp (fun i μ ↦ (ENNReal.expNeg (∫⁻ x, f i x ∂μ) : ℝ≥0∞)) fun i ↦
      Measure.measurable_expNeg_lintegral measurable_id (hf i)
  rw [Measure.laplaceFunctional_def]; simp_rw [hpt]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_fac fun i ↦
    Measure.measurable_expNeg_lintegral
      ((Measure.measurable_restrict_const (hA i)).comp hξ) (hf i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Measure.laplaceFunctional_def, P.laplaceFunctional_restrict ξ (hA i) (f i)]

/-- The Laplace functional of a completely random measure factors over finite sums of measurable
functions supported on pairwise disjoint measurable sets. -/
theorem IsCompletelyRandomMeasure.laplaceFunctional_sum_indicator
    (h : IsCompletelyRandomMeasure P ξ) {n : ℕ} {A : Fin n → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    P.laplaceFunctional ξ (fun x ↦ ∑ i, (A i).indicator (f i) x) =
      ∏ i, P.laplaceFunctional ξ ((A i).indicator (f i)) :=
  laplaceFunctional_sum_indicator_of_iIndepFun_restrict h.measurable hA
    (h.iIndepFun_restrict_fin hA hd) hf

/-- A measurable random measure on a probability space whose Laplace functional factors over finite
sums of disjointly supported measurable functions is completely random. -/
theorem isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator
    [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (hL : ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
      Pairwise (Disjoint on A) → ∀ f : Fin n → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
        P.laplaceFunctional ξ (fun x ↦ ∑ i, (A i).indicator (f i) x) =
          ∏ i, P.laplaceFunctional ξ ((A i).indicator (f i))) :
    IsCompletelyRandomMeasure P ξ := by
  refine isCompletelyRandomMeasure_iff.mpr ⟨inferInstance, hξ, fun n A hA hd ↦ ?_⟩
  let Z : Fin n → Ω → ℝ≥0∞ := fun i ω ↦ ξ ω (A i)
  have hZ (i : Fin n) : Measurable (Z i) := (Measure.measurable_coe (hA i)).comp hξ
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hZ i).aemeasurable]
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun c ↦ ?_
  rw [lintegral_map (by fun_prop) (measurable_pi_iff.mpr hZ),
    ← P.laplaceFunctional_sum_indicator_natCast ξ hA c,
    hL n A hA hd (fun i _ ↦ (c i : ℝ≥0∞)) fun _ ↦ measurable_const]
  have hm_i (i : Fin n) : Measurable fun t : ℝ≥0∞ ↦ EReal.exp (-(t : EReal)) ^ c i := by fun_prop
  have hmarg (i : Fin n) :
      P.laplaceFunctional ξ ((A i).indicator fun _ ↦ (c i : ℝ≥0∞)) =
        ∫⁻ t, EReal.exp (-(t : EReal)) ^ c i ∂P.map (Z i) := by
    rw [P.laplaceFunctional_indicator_const ξ (hA i) (c i : ℝ≥0∞), lintegral_map (hm_i i) (hZ i)]
    exact lintegral_congr fun _ ↦ by
      rw [ENNReal.coe_expNeg, EReal.coe_ennreal_mul, ENNReal.toEReal_natCast, ← mul_neg,
        EReal.exp_nmul]
  simp_rw [hmarg]; symm
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_pi (μ := fun i ↦ P.map (Z i))
      (X := fun i (t : ℝ≥0∞) ↦ EReal.exp (-(t : EReal)) ^ c i) fun i ↦ (hm_i i).aemeasurable)
    fun i ↦ (hm_i i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval (fun j ↦ P.map (Z j)) i).lintegral_comp (hm_i i)

/-- **Three-way equivalence for completely random measures** between scalar evaluation independence,
restriction independence, and Laplace-functional factorization on disjoint measurable sets. -/
theorem isCompletelyRandomMeasure_tfae [IsProbabilityMeasure P] (hξ : Measurable ξ) :
    List.TFAE
      [IsCompletelyRandomMeasure P ξ,
       ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
         ProbabilityTheory.iIndepFun (fun i ω ↦ (ξ ω).restrict (A i)) P,
       ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
         ∀ f : Fin n → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
           P.laplaceFunctional ξ (fun x ↦ ∑ i, (A i).indicator (f i) x) =
             ∏ i, P.laplaceFunctional ξ ((A i).indicator (f i))] := by
  tfae_have 1 → 2 := fun h _ _ hA hd ↦ h.iIndepFun_restrict_fin hA hd
  tfae_have 2 → 3 := fun h n A hA hd f hf ↦
    laplaceFunctional_sum_indicator_of_iIndepFun_restrict hξ hA (h n A hA hd) hf
  tfae_have 3 → 1 := isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator hξ
  tfae_finish
end TFAE
section Permanence
variable {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {Q : Measure Ω'} {ξ η : Ω → Measure X}

/-- Every deterministic measure `μ : Measure X` is completely random on any probability space. -/
theorem isCompletelyRandomMeasure_const [IsProbabilityMeasure P] (μ : Measure X) :
    IsCompletelyRandomMeasure P (fun _ ↦ μ) :=
  isCompletelyRandomMeasure_iff.mpr ⟨inferInstance, measurable_const, fun _ A _ _ ↦
    TauCeti.Probability.iIndepFun_of_ae_eq_const_outside_subsingleton (s := ∅)
      subsingleton_empty fun i _ ↦ ⟨μ (A i), Filter.EventuallyEq.rfl⟩⟩

/-- Every random single-atom measure `ω ↦ W ω • Measure.dirac x₀` with measurable weight
`W : Ω → ℝ≥0∞` is a completely random measure on any probability space. -/
theorem isCompletelyRandomMeasure_smul_dirac [IsProbabilityMeasure P]
    {W : Ω → ℝ≥0∞} (hW : Measurable W) (x₀ : X) :
    IsCompletelyRandomMeasure P (fun ω ↦ W ω • Measure.dirac x₀) :=
  isCompletelyRandomMeasure_iff.mpr ⟨inferInstance, hW.smul_measure (Measure.dirac x₀),
    fun n A hA hd ↦ TauCeti.Probability.iIndepFun_of_ae_eq_const_outside_subsingleton
      (s := {i : Fin n | x₀ ∈ A i}) (fun _ hi _ hj ↦ by
        by_contra hij; exact Set.disjoint_left.mp (hd hij) hi hj)
      fun i hi ↦ ⟨0, Filter.Eventually.of_forall fun _ ↦ by
        simp [Measure.dirac_apply' x₀ (hA i), show x₀ ∉ A i from hi]⟩⟩

/-- Complete randomness is invariant under equality in law between measurable random measures. -/
theorem IsCompletelyRandomMeasure.of_identDistrib
    (h : IsCompletelyRandomMeasure P ξ) {ξ' : Ω' → Measure X}
    (hξ' : Measurable ξ') (hlaw : IdentDistrib ξ ξ' P Q) :
    IsCompletelyRandomMeasure Q ξ' := by
  let := h.isProbabilityMeasure
  let : IsProbabilityMeasure Q :=
    (hlaw.hasLaw (hasLaw_map h.measurable.aemeasurable)).isProbabilityMeasure
  refine isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator hξ' fun _ A hA hd f hf ↦ ?_
  rw [← hlaw.laplaceFunctional_eq (Finset.measurable_fun_sum _ fun i _ ↦ (hf i).indicator (hA i)),
    h.laplaceFunctional_sum_indicator hA hd hf]
  exact Finset.prod_congr rfl fun i _ ↦ hlaw.laplaceFunctional_eq ((hf i).indicator (hA i))

/-- Modifying a completely random measure on a `P`-null set preserves complete randomness. -/
theorem IsCompletelyRandomMeasure.congr (h : IsCompletelyRandomMeasure P ξ) (hη : Measurable η)
    (hξη : ξ =ᵐ[P] η) : IsCompletelyRandomMeasure P η :=
  h.of_identDistrib hη (.of_ae_eq h.measurable.aemeasurable hξη)

/-- Pushforward of a completely random measure along a measurable map is completely random. -/
theorem IsCompletelyRandomMeasure.map
    (h : IsCompletelyRandomMeasure P ξ) {q : X → Y} (hq : Measurable q) :
    IsCompletelyRandomMeasure P (fun ω ↦ (ξ ω).map q) := by
  refine isCompletelyRandomMeasure_iff.mpr
    ⟨h.isProbabilityMeasure, (Measure.measurable_map q hq).comp h.measurable, fun _ B hB hd ↦ ?_⟩
  simpa only [Measure.map_apply hq (hB _)] using
    h.iIndepFun (A := fun i ↦ q ⁻¹' B i) (fun i ↦ hq (hB i)) fun _ _ hij ↦ (hd hij).preimage q

/-- Density weighting of a completely random measure by measurable `w` is completely random. -/
theorem IsCompletelyRandomMeasure.withDensity
    (h : IsCompletelyRandomMeasure P ξ) {w : X → ℝ≥0∞} (hw : Measurable w) :
    IsCompletelyRandomMeasure P (fun ω ↦ (ξ ω).withDensity w) := by
  refine isCompletelyRandomMeasure_iff.mpr
    ⟨h.isProbabilityMeasure, (Measure.measurable_withDensity_const hw).comp h.measurable,
      fun _ A hA hd ↦ ?_⟩
  refine ((h.iIndepFun_restrict_fin hA hd).comp (fun _ (μ : Measure X) ↦ ∫⁻ x, w x ∂μ)
    fun _ ↦ Measure.measurable_lintegral hw).congr fun i ↦ Filter.Eventually.of_forall fun _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [withDensity_apply _ (hA i)]

/-- Restriction of a completely random measure to a measurable set `S` is completely random. -/
theorem IsCompletelyRandomMeasure.restrict
    (h : IsCompletelyRandomMeasure P ξ) {S : Set X} (hS : MeasurableSet S) :
    IsCompletelyRandomMeasure P (fun ω ↦ (ξ ω).restrict S) := by
  have heq : (fun ω ↦ (ξ ω).restrict S) = fun ω ↦ (ξ ω).withDensity (S.indicator 1) := by
    ext ω A hA; rw [← withDensity_indicator_one hS]
  rw [heq]; exact h.withDensity (measurable_one.indicator hS)

/-- The sum of two independent completely random measures is a completely random measure. -/
theorem IndepFun.isCompletelyRandomMeasure_add
    (hind : IndepFun ξ η P) (hξ : IsCompletelyRandomMeasure P ξ)
    (hη : IsCompletelyRandomMeasure P η) :
    IsCompletelyRandomMeasure P (fun ω ↦ ξ ω + η ω) := by
  let := hξ.isProbabilityMeasure
  refine isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator
    (hξ.measurable.add hη.measurable) fun _ A hA hd f hf ↦ ?_
  rw [hind.laplaceFunctional_add hξ.measurable hη.measurable
      (Finset.measurable_fun_sum _ fun i _ ↦ (hf i).indicator (hA i)),
    hξ.laplaceFunctional_sum_indicator hA hd hf,
    hη.laplaceFunctional_sum_indicator hA hd hf, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (hind.laplaceFunctional_add hξ.measurable hη.measurable ((hf i).indicator (hA i))).symm

/-- Countable independent superposition of completely random measures is completely random. -/
theorem iIndepFun.isCompletelyRandomMeasure_sum
    {ι : Type*} [Countable ι] {ζ : ι → Ω → Measure X} [IsProbabilityMeasure P]
    (hind : iIndepFun ζ P) (hζ : ∀ i, IsCompletelyRandomMeasure P (ζ i)) :
    IsCompletelyRandomMeasure P (fun ω ↦ Measure.sum fun i ↦ ζ i ω) := by
  have hm_all : ∀ i, Measurable (ζ i) := fun i ↦ (hζ i).measurable
  refine isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator
    (Measure.measurable_sum.comp (measurable_pi_iff.mpr hm_all)) fun n A hA hd f hf ↦ ?_
  have hfin_crm (s : Finset ι) : IsCompletelyRandomMeasure P (fun ω ↦ ∑ i ∈ s, ζ i ω) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isCompletelyRandomMeasure_const (P := P) (0 : Measure X)
    | insert j s hj ih =>
      have hind_js : IndepFun (ζ j) (fun ω ↦ ∑ i ∈ s, ζ i ω) P :=
        ((hind.indepFun_finset {j} s (Finset.disjoint_singleton_left.mpr hj) hm_all).comp
          (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).congr
          Filter.EventuallyEq.rfl
          (Filter.Eventually.of_forall fun ω ↦ Finset.sum_attach s fun i ↦ ζ i ω)
      simpa only [Finset.sum_insert hj] using hind_js.isCompletelyRandomMeasure_add (hζ j) ih
  have hlim_lhs := P.tendsto_laplaceFunctional_finset_sum hm_all
    (f := fun x ↦ ∑ k, (A k).indicator (f k) x)
    (Finset.measurable_fun_sum Finset.univ fun k _ ↦ (hf k).indicator (hA k))
  simp_rw [(hfin_crm _).laplaceFunctional_sum_indicator hA hd hf] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs <| ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    (fun k _ ↦ P.tendsto_laplaceFunctional_finset_sum hm_all ((hf k).indicator (hA k)))
    fun _ _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((P.laplaceFunctional_le _ _).trans_eq measure_univ)
end Permanence
/-- Every Poisson random measure of arbitrary intensity `Λ` is a completely random measure. -/
theorem _root_.TauCeti.Probability.IsPoissonRandomMeasure.isCompletelyRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    IsCompletelyRandomMeasure P N :=
  isCompletelyRandomMeasure_iff.mpr ⟨h.isProbabilityMeasure, h.measurable,
    fun _ _ hA hd ↦ h.iIndepFun_eval hA hd⟩

section SeparationWitnesses
/-- Diffuse random-scaling witness on `ℝ`: scale `volume.restrict (Icc 0 3)` by `1` or `2`. -/
def uniformScaledIntervalMeasure (b : Bool) : Measure ℝ :=
  (if b then (1 : ℝ≥0∞) else 2) • (volume : Measure ℝ).restrict (Icc 0 3)

/-- Defining equation for `ProbabilityTheory.uniformScaledIntervalMeasure`. -/
theorem uniformScaledIntervalMeasure_def (b : Bool) : uniformScaledIntervalMeasure b =
    (if b then (1 : ℝ≥0∞) else 2) • (volume : Measure ℝ).restrict (Icc 0 3) := (rfl)

/-- Set evaluation formula for `uniformScaledIntervalMeasure`. -/
@[simp, grind =]
theorem uniformScaledIntervalMeasure_apply (b : Bool) (A : Set ℝ) :
    uniformScaledIntervalMeasure b A =
      (if b then (1 : ℝ≥0∞) else 2) * ((volume : Measure ℝ).restrict (Icc 0 3)) A := by
  rw [uniformScaledIntervalMeasure_def, smul_apply, smul_eq_mul]

/-- `uniformScaledIntervalMeasure` is Giry-measurable on `Bool`. -/
@[fun_prop] theorem measurable_uniformScaledIntervalMeasure :
    Measurable uniformScaledIntervalMeasure := Measurable.of_discrete

/-- Under `uniformOn univ`, `uniformScaledIntervalMeasure` has mean `(3 / 2) • volume|_[0, 3]`. -/
theorem bind_uniformScaledIntervalMeasure :
    (uniformOn (univ : Set Bool)).bind uniformScaledIntervalMeasure =
      (3 / 2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Icc 0 3) := by
  ext A hA
  have hprob (b : Bool) : (uniformOn (univ : Set Bool)) {b} = 1 / 2 := by rw [uniformOn_univ]; simp
  rw [Measure.bind_apply hA measurable_uniformScaledIntervalMeasure.aemeasurable, lintegral_fintype]
  simp only [uniformScaledIntervalMeasure_def, smul_apply, smul_eq_mul, Fintype.univ_bool,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte, one_mul, hprob]
  have hnum : (1 : ℝ≥0∞) / 2 + 2 * (1 / 2) = 3 / 2 := by
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    simpa using (show ((1 / 2 + 1 : ℝ≥0) : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by congr 1; norm_num)
  calc _ = ((1 : ℝ≥0∞) / 2 + 2 * (1 / 2)) * ((volume : Measure ℝ).restrict (Icc 0 3)) A := by ring
    _ = _ := by rw [hnum]

/-- `uniformScaledIntervalMeasure` is measurable with finite diffuse intensity, yet is **not** a
completely random measure under `uniformOn univ` because `[0, 1]` and `[2, 3]` are coupled. -/
theorem not_isCompletelyRandomMeasure_uniformScaledInterval :
    ¬ IsCompletelyRandomMeasure (uniformOn (univ : Set Bool)) uniformScaledIntervalMeasure := by
  intro hcrm
  have hind := hcrm.indepFun (A := Icc (0 : ℝ) 1) (B := Icc 2 3) measurableSet_Icc measurableSet_Icc
    (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1])
  have hvol1 : ((volume : Measure ℝ).restrict (Icc 0 3)) (Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right
      (by norm_num)), Real.volume_Icc]; norm_num
  have hvol2 : ((volume : Measure ℝ).restrict (Icc 0 3)) (Icc 2 3) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_left
      (by norm_num)), Real.volume_Icc]; norm_num
  have hpre1 : (fun b ↦ uniformScaledIntervalMeasure b (Icc 0 1)) ⁻¹' {(1 : ℝ≥0∞)} = {true} := by
    ext b; cases b <;> simp [uniformScaledIntervalMeasure_def, smul_apply, hvol1]
  have hpre2 : (fun b ↦ uniformScaledIntervalMeasure b (Icc 2 3)) ⁻¹' {(1 : ℝ≥0∞)} = {true} := by
    ext b; cases b <;> simp [uniformScaledIntervalMeasure_def, smul_apply, hvol2]
  have heq := hind.measure_inter_preimage_eq_mul {(1 : ℝ≥0∞)} {(1 : ℝ≥0∞)}
    (measurableSet_singleton 1) (measurableSet_singleton 1)
  have hhalf : (uniformOn (univ : Set Bool)) {true} = 1 / 2 := by rw [uniformOn_univ]; simp
  rw [hpre1, hpre2, inter_self, hhalf] at heq
  have hReal := congrArg ENNReal.toReal heq
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hReal

/-- Positive non-degenerate witness on `ℝ`: the unit-rate Poisson law on `ℝ` is completely random
with void probability on `[0, 1]` strictly between `0` and `1`. -/
theorem exists_isCompletelyRandomMeasure_real :
    ∃ (P : Measure (Measure ℝ)), IsCompletelyRandomMeasure P id ∧
      0 < P {μ | μ (Icc (0 : ℝ) 1) = 0} ∧ P {μ | μ (Icc (0 : ℝ) 1) = 0} < 1 := by
  obtain ⟨P, hpois, hpos, hlt⟩ := TauCeti.Probability.exists_poisson_voidProb_pos_lt_one_real
  rw [Measure.voidProb_def] at hpos hlt
  exact ⟨P, hpois.isCompletelyRandomMeasure, hpos, hlt⟩
end SeparationWitnesses
end ProbabilityTheory
namespace TauCeti.Probability
section PoissonCampbellCovariance
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {N : Ω → Measure Z} {Λ : Measure Z}

private lemma lintegral_sq_simpleFunc_poisson
    (h : IsPoissonRandomMeasure P N Λ) (φ : SimpleFunc Z ℝ≥0∞) :
    ∫⁻ ω, (∫⁻ z, φ z ∂N ω) ^ 2 ∂P = (∫⁻ z, φ z ∂Λ) ^ 2 + ∫⁻ z, φ z ^ 2 ∂Λ := by
  classical
  have hsq_po (r : ℝ≥0) : ∫⁻ n : ℕ, ((n : ℝ≥0∞) ^ 2) ∂poissonMeasure r = r + (r : ℝ≥0∞) ^ 2 := by
    have hd := lintegral_withDensity_eq_lintegral_mul (poissonMeasure r)
      (f := fun n : ℕ ↦ (n : ℝ≥0∞)) Measurable.of_discrete
      (g := fun n : ℕ ↦ (n : ℝ≥0∞)) Measurable.of_discrete
    simp only [Pi.mul_apply, ← sq] at hd
    rw [← hd, withDensity_natCast_poissonMeasure, lintegral_smul_measure,
      lintegral_map Measurable.of_discrete Measurable.of_discrete,
      show (fun x : ℕ ↦ ((x.succ : ℕ) : ℝ≥0∞)) = fun x : ℕ ↦ (x : ℝ≥0∞) + 1 by ext; simp,
      lintegral_add_right _ measurable_const, lintegral_natCast_poissonMeasure]
    simp [smul_eq_mul, mul_add, sq, add_comm]
  have hsq_ev {A : Set Z} (hA : MeasurableSet A) : ∫⁻ ω, (N ω A) ^ 2 ∂P = Λ A + (Λ A) ^ 2 := by
    by_cases hfin : Λ A < ∞
    · rw [(h.hasLaw hA hfin).lintegral_comp (f := fun y : ℝ≥0∞ ↦ y ^ 2) (by fun_prop),
        lintegral_map (by fun_prop) Measurable.of_discrete, hsq_po, ENNReal.coe_toNNReal hfin.ne]
    · let := h.isProbabilityMeasure
      have htop := top_unique (not_lt.mp hfin)
      rw [htop, lintegral_congr_ae ((h.ae_eq_top hA htop).mono fun _ hω ↦ by simp [hω, sq] :
        (fun ω ↦ (N ω A) ^ 2) =ᵐ[P] fun _ ↦ ∞)]; simp [sq]
  have hφ (μ : Measure Z) : (∫⁻ z, φ z ∂μ) ^ 2 =
      ∑ a ∈ φ.range, ∑ b ∈ φ.range, (a * b) * (μ (φ ⁻¹' {a}) * μ (φ ⁻¹' {b})) := by
    rw [sq, φ.lintegral_eq_lintegral, SimpleFunc.lintegral, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hφ (N _)]
  have hm_ev (a : ℝ≥0∞) : Measurable fun ω ↦ N ω (φ ⁻¹' {a}) :=
    (Measure.measurable_coe (φ.measurableSet_preimage _)).comp h.measurable
  have hm_mul (a b : ℝ≥0∞) : Measurable fun ω ↦ N ω (φ ⁻¹' {a}) * N ω (φ ⁻¹' {b}) :=
    (hm_ev a).mul (hm_ev b)
  rw [lintegral_finsetSum φ.range fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
    (hm_mul a b).const_mul _]
  have hterm (a : ℝ≥0∞) (ha : a ∈ φ.range) :
      (∫⁻ ω, ∑ b ∈ φ.range, (a * b) * (N ω (φ ⁻¹' {a}) * N ω (φ ⁻¹' {b})) ∂P) =
        (∑ b ∈ φ.range, (a * b) * (Λ (φ ⁻¹' {a}) * Λ (φ ⁻¹' {b}))) + a ^ 2 * Λ (φ ⁻¹' {a}) := by
    rw [lintegral_finsetSum φ.range fun b _ ↦ (hm_mul a b).const_mul _]
    have hinner (b : ℝ≥0∞) : (∫⁻ ω, (a * b) * (N ω (φ ⁻¹' {a}) * N ω (φ ⁻¹' {b})) ∂P) =
        (a * b) * (Λ (φ ⁻¹' {a}) * Λ (φ ⁻¹' {b})) + if b = a then a ^ 2 * Λ (φ ⁻¹' {a}) else 0 := by
      rw [lintegral_const_mul _ (hm_mul a b)]
      by_cases hba : b = a
      · subst hba; simp only [← sq, hsq_ev (φ.measurableSet_preimage _), ↓reduceIte, mul_add]
        rw [add_comm (b ^ 2 * Λ (φ ⁻¹' {b}))]
      · have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm_ev a) (hm_ev b)
          (h.isCompletelyRandomMeasure.indepFun (φ.measurableSet_preimage {a})
            (φ.measurableSet_preimage {b}) ((Set.disjoint_singleton.mpr (Ne.symm hba)).preimage φ))
        have hev (c : ℝ≥0∞) : ∫⁻ ω, N ω (φ ⁻¹' {c}) ∂P = Λ (φ ⁻¹' {c}) := by
          rw [← Measure.bind_apply (φ.measurableSet_preimage {c}) h.measurable.aemeasurable,
            h.bind_eq]
        simp only [Pi.mul_apply, hev] at hmul
        simp [hba, hmul]
    simp_rw [hinner, Finset.sum_add_distrib]; congr 1; simp [ha]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← hφ Λ]; congr 1
  have hmap := (φ.map (· ^ 2)).lintegral_eq_lintegral Λ
  simp only [SimpleFunc.map_apply] at hmap; rw [hmap, SimpleFunc.map_lintegral]

private lemma lintegral_sq_lintegral_poisson
    (h : IsPoissonRandomMeasure P N Λ) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ z, f z ∂N ω) ^ 2 ∂P = (∫⁻ z, f z ∂Λ) ^ 2 + ∫⁻ z, f z ^ 2 ∂Λ := by
  have hiSup_sq {a : ℕ → ℝ≥0∞} (ha : Monotone a) : (⨆ n, a n ^ 2) = (⨆ n, a n) ^ 2 :=
    le_antisymm (iSup_le fun n ↦ pow_le_pow_left (le_iSup a n) 2) <| by
      rw [sq, ENNReal.iSup_mul]; refine iSup_le fun i ↦ ?_
      rw [ENNReal.mul_iSup]; exact iSup_le fun j ↦ le_iSup_of_le (max i j) <| by
        simpa only [sq] using mul_le_mul' (ha (le_max_left i j)) (ha (le_max_right i j))
  have hiSup_add {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
      (⨆ n, a n + b n) = (⨆ n, a n) + (⨆ n, b n) :=
    le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup a n) (le_iSup b n)) <| by
      rw [ENNReal.iSup_add]; refine iSup_le fun i ↦ ?_
      rw [ENNReal.add_iSup]; exact iSup_le fun j ↦ le_iSup_of_le (max i j)
        (add_le_add (ha (le_max_left i j)) (hb (le_max_right i j)))
  let fn (n : ℕ) := SimpleFunc.eapprox f n
  have hfn_m (n : ℕ) : Measurable (fn n) := (fn n).measurable
  have hf_sup := SimpleFunc.iSup_eapprox_apply hf
  have hfn_mono := SimpleFunc.monotone_eapprox f
  have hlint (μ : Measure Z) : (⨆ n, ∫⁻ z, fn n z ∂μ) = ∫⁻ z, f z ∂μ := by
    rw [← lintegral_iSup hfn_m hfn_mono]; exact lintegral_congr hf_sup
  have hlhs : ∫⁻ ω, (∫⁻ z, f z ∂N ω) ^ 2 ∂P = ⨆ n, ∫⁻ ω, (∫⁻ z, fn n z ∂N ω) ^ 2 ∂P := by
    have hpt (ω : Ω) : (∫⁻ z, f z ∂N ω) ^ 2 = ⨆ n, (∫⁻ z, fn n z ∂N ω) ^ 2 := by
      rw [← hlint (N ω), ← hiSup_sq fun _ _ hij ↦ lintegral_mono (hfn_mono hij)]
    simp_rw [hpt]
    exact lintegral_iSup (f := fun n ω ↦ (∫⁻ z, fn n z ∂N ω) ^ 2)
      (fun n ↦ ((Measure.measurable_lintegral (hfn_m n)).comp h.measurable).pow_const 2)
      fun _ _ hij _ ↦ pow_le_pow_left (lintegral_mono (hfn_mono hij)) 2
  rw [hlhs]; simp_rw [lintegral_sq_simpleFunc_poisson h (fn _)]
  rw [hiSup_add (fun _ _ hij ↦ pow_le_pow_left (lintegral_mono (hfn_mono hij)) 2)
      (fun _ _ hij ↦ lintegral_mono fun z ↦ pow_le_pow_left (hfn_mono hij z) 2),
    hiSup_sq fun _ _ hij ↦ lintegral_mono (hfn_mono hij), hlint Λ,
    ← lintegral_iSup (f := fun n z ↦ fn n z ^ 2) (fun n ↦ (hfn_m n).pow_const 2)
      fun _ _ hij z ↦ pow_le_pow_left (hfn_mono hij z) 2]
  congr 1; exact lintegral_congr fun z ↦ by rw [hiSup_sq fun _ _ hij ↦ hfn_mono hij z, hf_sup]

private lemma moments_nonneg_poisson
    (hp : IsPoissonRandomMeasure P N Λ) {u : Z → ℝ} (hu : Measurable u)
    (hu0 : ∀ z, 0 ≤ u z) (hui : Integrable u Λ) :
    (Integrable (fun ω ↦ ∫ z, u z ∂N ω) P ∧ ∫ ω, (∫ z, u z ∂N ω) ∂P = ∫ z, u z ∂Λ) ∧
      (Integrable (fun z ↦ u z ^ 2) Λ → MemLp (fun ω ↦ ∫ z, u z ∂N ω) 2 P ∧
        Var[fun ω ↦ ∫ z, u z ∂N ω; P] = ∫ z, u z ^ 2 ∂Λ) := by
  let := hp.isProbabilityMeasure
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, ENNReal.ofReal (u z) ∂N ω
  have hF_m : Measurable F := (Measure.measurable_lintegral hu.ennreal_ofReal).comp hp.measurable
  have ofReal_lt {w : Z → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hwi : Integrable w Λ) :
      ∫⁻ z, ENNReal.ofReal (w z) ∂Λ < ∞ := by
    have heq (z : Z) : ENNReal.ofReal (w z) = ‖w z‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hw0 z)]
    simpa only [heq] using (show ∫⁻ z, ‖w z‖ₑ ∂Λ < ∞ from hwi.2)
  have hu_lt := ofReal_lt hu0 hui
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    simpa only [F, hp.lintegral_lintegral_eq hu.ennreal_ofReal] using hu_lt
  have hpt (ω : Ω) : ∫ z, u z ∂N ω = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable
  have hU_m : Measurable fun ω ↦ ∫ z, u z ∂N ω := by simp_rw [hpt]; exact hF_m.ennreal_toReal
  have h1 : Integrable (fun ω ↦ ∫ z, u z ∂N ω) P ∧ ∫ ω, (∫ z, u z ∂N ω) ∂P = ∫ z, u z ∂Λ := by
    simp_rw [hpt]; refine ⟨integrable_toReal_of_lintegral_ne_top hF_m.aemeasurable hF_lt.ne, ?_⟩
    rw [integral_toReal hF_m.aemeasurable (MeasureTheory.ae_lt_top hF_m hF_lt.ne),
      hp.lintegral_lintegral_eq hu.ennreal_ofReal,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]
  refine ⟨h1, fun hu2 ↦ ?_⟩
  have hu2_lt := ofReal_lt (fun _ ↦ sq_nonneg _) hu2
  have hsq_eq := lintegral_sq_lintegral_poisson hp hu.ennreal_ofReal
  rw [show (∫⁻ z, ENNReal.ofReal (u z) ^ 2 ∂Λ) = ∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂Λ from
    lintegral_congr fun z ↦ (ENNReal.ofReal_pow (hu0 z) 2).symm] at hsq_eq
  have hF2_lt : ∫⁻ ω, F ω ^ 2 ∂P < ∞ :=
    hsq_eq ▸ ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hu_lt, hu2_lt⟩
  have hsq_ae : (fun ω ↦ (∫ z, u z ∂N ω) ^ 2) =ᵐ[P] fun ω ↦ (F ω ^ 2).toReal := by
    filter_upwards [MeasureTheory.ae_lt_top hF_m hF_lt.ne] with _ _
    rw [hpt, sq, sq, ENNReal.toReal_mul]
  have hm2 : MemLp (fun ω ↦ ∫ z, u z ∂N ω) 2 P :=
    (memLp_two_iff_integrable_sq hU_m.aestronglyMeasurable).mpr <|
      (integrable_toReal_of_lintegral_ne_top (hF_m.pow_const 2).aemeasurable hF2_lt.ne).congr
        hsq_ae.symm
  refine ⟨hm2, ?_⟩
  rw [variance_eq_sub hm2]
  have hmean2 : ∫ ω, (∫ z, u z ∂N ω) ^ 2 ∂P = (∫ z, u z ∂Λ) ^ 2 + ∫ z, u z ^ 2 ∂Λ := by
    rw [integral_congr_ae hsq_ae,
      integral_toReal (hF_m.pow_const 2).aemeasurable
        (MeasureTheory.ae_lt_top (hF_m.pow_const 2) hF2_lt.ne),
      hsq_eq, ENNReal.toReal_add (ENNReal.pow_lt_top hu_lt).ne hu2_lt.ne, ENNReal.toReal_pow,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hu.pow_const 2).aestronglyMeasurable]
  change (∫ ω, (∫ z, u z ∂N ω) ^ 2 ∂P) - (∫ ω, (∫ z, u z ∂N ω) ∂P) ^ 2 = _
  rw [hmean2, h1.2]; ring

private lemma memLp_two_and_var_poisson
    (hp : IsPoissonRandomMeasure P N Λ) {f : Z → ℝ} (hf : Measurable f)
    (hfi : Integrable f Λ) (hf2 : Integrable (fun z ↦ f z ^ 2) Λ) :
    MemLp (fun ω ↦ ∫ z, f z ∂N ω) 2 P ∧
      Var[fun ω ↦ ∫ z, f z ∂N ω; P] = ∫ z, f z ^ 2 ∂Λ := by
  let := hp.isProbabilityMeasure
  let fP : Z → ℝ := fun z ↦ max (f z) 0; let fN : Z → ℝ := fun z ↦ max (-f z) 0
  have hfP_m : Measurable fP := hf.max measurable_const
  have hfN_m : Measurable fN := hf.neg.max measurable_const
  have hmax_sq {g : Z → ℝ} (hg : Measurable g) (hg2 : Integrable (fun z ↦ g z ^ 2) Λ) :
      Integrable (fun z ↦ max (g z) 0 ^ 2) Λ := by
    refine hg2.mono' ((hg.max measurable_const).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz : 0 ≤ g z
    · simp [max_eq_left hz]
    · push Not at hz; simp [max_eq_right hz.le, sq_nonneg]
  have hfP2 : Integrable (fun z ↦ fP z ^ 2) Λ := hmax_sq hf hf2
  have hfN2 : Integrable (fun z ↦ fN z ^ 2) Λ := hmax_sq hf.neg (by simpa using hf2)
  have hP := (moments_nonneg_poisson hp hfP_m (fun _ ↦ le_max_right _ _) hfi.pos_part).2 hfP2
  have hN := (moments_nonneg_poisson hp hfN_m (fun _ ↦ le_max_right _ _) hfi.neg_part).2 hfN2
  have hae : (fun ω ↦ ∫ z, f z ∂N ω) =ᵐ[P] fun ω ↦ (∫ z, fP z ∂N ω) - ∫ z, fN z ∂N ω := by
    filter_upwards [hp.ae_integrable hfP_m hfi.pos_part,
      hp.ae_integrable hfN_m hfi.neg_part] with _ h1 h2
    rw [← integral_sub h1 h2]; congr 1 with z
    exact (max_zero_sub_max_neg_zero_eq_self (f z)).symm
  have hind : IndepFun (fun ω ↦ ∫ z, fP z ∂N ω) (fun ω ↦ ∫ z, fN z ∂N ω) P := by
    let S : Set Z := {z | 0 < f z}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hf
    refine ((hp.isCompletelyRandomMeasure.indepFun_restrict hS hS.compl disjoint_compl_right).comp
      (Measure.measurable_lintegral hfP_m.ennreal_ofReal).ennreal_toReal
      (Measure.measurable_lintegral hfN_m.ennreal_ofReal).ennreal_toReal).congr
      (Filter.Eventually.of_forall fun _ ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ ?_)
    · dsimp only [Function.comp_apply]
      rw [← integral_eq_lintegral_of_nonneg_ae (f := fP) (ae_of_all _ fun _ ↦ le_max_right _ _)
        hfP_m.aestronglyMeasurable, ← integral_indicator hS]
      congr 1 with z
      by_cases hz : 0 < f z <;> [simp [S, fP, hz, hz.le]; (push Not at hz; simp [S, fP, hz])]
    · dsimp only [Function.comp_apply]
      rw [← integral_eq_lintegral_of_nonneg_ae (f := fN) (ae_of_all _ fun _ ↦ le_max_right _ _)
        hfN_m.aestronglyMeasurable, ← integral_indicator hS.compl]
      congr 1 with z
      by_cases hz : 0 < f z
      · simp [S, fN, hz, show -f z ≤ 0 by linarith]
      · push Not at hz; simp [S, fN, not_lt.mpr hz, show 0 ≤ -f z by linarith]
  refine ⟨(hP.1.sub hN.1).ae_eq hae.symm, ?_⟩
  rw [variance_congr hae, variance_fun_sub hP.1 hN.1, hind.covariance_eq_zero hP.1 hN.1,
    hP.2, hN.2, mul_zero, sub_zero, ← integral_add hfP2 hfN2]
  congr 1 with z
  by_cases hz : 0 ≤ f z
  · simp [fP, fN, max_eq_left hz, max_eq_right (show -f z ≤ 0 by linarith)]
  · push Not at hz; simp [fP, fN, max_eq_right hz.le, max_eq_left (show 0 ≤ -f z by linarith)]

private lemma cov_poisson
    (hp : IsPoissonRandomMeasure P N Λ) {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ) (hgi : Integrable g Λ)
    (hf2 : Integrable (fun z ↦ f z ^ 2) Λ) (hg2 : Integrable (fun z ↦ g z ^ 2) Λ) :
    cov[fun ω ↦ ∫ z, f z ∂N ω, fun ω ↦ ∫ z, g z ∂N ω; P] = ∫ z, f z * g z ∂Λ := by
  let := hp.isProbabilityMeasure
  have hfg_int : Integrable (fun z ↦ f z * g z) Λ := by
    refine (hf2.add hg2).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z),
      mul_nonneg (abs_nonneg (f z)) (abs_nonneg (g z))]
  have heq : (fun z ↦ (f z + g z) ^ 2) = fun z ↦ (f z ^ 2 + g z ^ 2) + 2 * (f z * g z) := by
    ext; ring
  have hfg2 : Integrable (fun z ↦ f z ^ 2 + g z ^ 2) Λ := hf2.add hg2
  have hF := memLp_two_and_var_poisson hp hf hfi hf2
  have hG := memLp_two_and_var_poisson hp hg hgi hg2
  have hvar := (memLp_two_and_var_poisson hp (f := fun z ↦ f z + g z)
    (hf.add hg) (hfi.add hgi) (by rw [heq]; exact hfg2.add (hfg_int.const_mul 2))).2
  have hae : (fun ω ↦ ∫ z, (f z + g z) ∂N ω) =ᵐ[P] fun ω ↦ (∫ z, f z ∂N ω) + ∫ z, g z ∂N ω := by
    filter_upwards [hp.ae_integrable hf hfi, hp.ae_integrable hg hgi] with _ h1 h2
    exact integral_add h1 h2
  rw [variance_congr hae, variance_fun_add hF.1 hG.1, hF.2, hG.2,
    heq, integral_add hfg2 (hfg_int.const_mul 2), integral_add hf2 hg2, integral_const_mul] at hvar
  linarith [hvar]
end PoissonCampbellCovariance
section LevyItoKhintchine
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure (X × ℝ≥0)} {ν : Measure (X × ℝ≥0)}

/-- **Lévy–Itô complete randomness.** Given drift `μ₀ : Measure X` and a Poisson random measure `N`
on `X × ℝ≥0`, `ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω)` is completely random under `P`. -/
theorem IsPoissonRandomMeasure.isCompletelyRandomMeasure_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) (μ₀ : Measure X) :
    IsCompletelyRandomMeasure P (fun ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω)) := by
  let := hN.isProbabilityMeasure
  exact (indepFun_const_left μ₀ _).isCompletelyRandomMeasure_add (isCompletelyRandomMeasure_const _)
    ((hN.isCompletelyRandomMeasure.withDensity
      (measurable_coe_nnreal_ennreal.comp measurable_snd)).map measurable_fst)

/-- **Expected intensity of a Lévy–Itô jump-integral random measure** with Poisson jump measure `N`
of intensity `ν` and drift `μ₀`. -/
theorem IsPoissonRandomMeasure.bind_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) (μ₀ : Measure X) :
    P.bind (fun ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω)) =
      Measure.levyItoJumpMeasure μ₀ ν := by
  let := hN.isProbabilityMeasure
  ext A hA
  have hm : Measurable fun ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω) :=
    (Measure.measurable_levyItoJumpMeasure μ₀).comp hN.measurable
  rw [Measure.bind_apply hA hm.aemeasurable]
  simp_rw [Measure.levyItoJumpMeasure_apply μ₀ _ hA,
    ← lintegral_indicator (hA.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ≥0)))]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    hN.lintegral_lintegral_eq (f := (A ×ˢ univ).indicator fun p : X × ℝ≥0 ↦ (p.2 : ℝ≥0∞))
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).indicator (hA.prod .univ))]

/-- **Lévy–Khintchine Laplace functional formula** for `ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω)` at
any measurable test function `f : X → ℝ≥0∞` and arbitrary Poisson intensity `ν`. -/
theorem IsPoissonRandomMeasure.laplaceFunctional_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) (μ₀ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional (fun ω ↦ Measure.levyItoJumpMeasure μ₀ (N ω)) f =
      (ENNReal.expNeg ((∫⁻ x, f x ∂μ₀) +
        ∫⁻ p, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞)) ∂ν) : ℝ≥0∞) := by
  have hF : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ≥0∞) * f p.1 :=
    (measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf.comp measurable_fst)
  rw [Measure.laplaceFunctional_def]; simp_rw [Measure.lintegral_levyItoJumpMeasure μ₀ _ hf,
    ENNReal.expNeg_add, ENNReal.coe_mul]
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral hN.measurable hF),
    ← Measure.laplaceFunctional_def, hN.laplaceFunctional_eq_expNeg hF,
    ← ENNReal.coe_mul, ← ENNReal.expNeg_add]

private lemma integrable_and_integral_levyIto_jump
    (M : Measure (X × ℝ≥0)) {φ : X → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) M) :
    Integrable φ ((M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst) ∧
      ∫ x, φ x ∂((M.withDensity fun p ↦ (p.2 : ℝ≥0∞)).map Prod.fst) =
        ∫ p, (p.2 : ℝ) * φ p.1 ∂M := by
  have hm_snd : Measurable fun p : X × ℝ≥0 ↦ p.2 := measurable_snd
  have hint_wd : Integrable (φ ∘ Prod.fst) (M.withDensity fun p ↦ (p.2 : ℝ≥0∞)) := by
    rw [integrable_withDensity_iff_integrable_smul hm_snd]
    simpa only [NNReal.smul_def, smul_eq_mul, Function.comp_apply] using hint
  refine ⟨(integrable_map_measure hφ.aestronglyMeasurable measurable_fst.aemeasurable).mpr
    hint_wd, ?_⟩
  rw [integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hm_snd]
  simp only [NNReal.smul_def, smul_eq_mul]

/-- Almost-sure pathwise `L¹` integrability against a Lévy–Itô jump-integral random measure. -/
theorem IsPoissonRandomMeasure.ae_integrable_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ : X → ℝ} (hφ : Measurable φ)
    (hφ_μ₀ : Integrable φ μ₀) (hφ_ν : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν) :
    ∀ᵐ ω ∂P, Integrable φ (Measure.levyItoJumpMeasure μ₀ (N ω)) := by
  filter_upwards [hN.ae_integrable
    ((NNReal.continuous_coe.measurable.comp measurable_snd).mul (hφ.comp measurable_fst)) hφ_ν]
    with ω hω
  exact hφ_μ₀.add_measure (integrable_and_integral_levyIto_jump (N ω) hφ hω).1

private lemma ae_integral_levyItoJumpMeasure_eq
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ : X → ℝ} (hφ : Measurable φ)
    (hφ_μ₀ : Integrable φ μ₀) (hφ_ν : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν) :
    (fun ω ↦ ∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω)) =ᵐ[P]
      fun ω ↦ (∫ x, φ x ∂μ₀) + ∫ p, (p.2 : ℝ) * φ p.1 ∂N ω := by
  filter_upwards [hN.ae_integrable
    ((NNReal.continuous_coe.measurable.comp measurable_snd).mul (hφ.comp measurable_fst)) hφ_ν]
    with ω hω
  have hj := integrable_and_integral_levyIto_jump (N ω) hφ hω
  rw [Measure.levyItoJumpMeasure_def, integral_add_measure hφ_μ₀ hj.1, hj.2]

/-- **`L²(P)` membership of linear functionals of a Lévy–Itô jump-integral random measure.** -/
theorem IsPoissonRandomMeasure.memLp_two_integral_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ : X → ℝ} (hφ : Measurable φ)
    (hφ_μ₀ : Integrable φ μ₀) (hφ_ν1 : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν)
    (hφ_ν2 : MemLp (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) 2 ν) :
    MemLp (fun ω ↦ ∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω)) 2 P := by
  let := hN.isProbabilityMeasure
  have hΦ_m : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1 :=
    (NNReal.continuous_coe.measurable.comp measurable_snd).mul (hφ.comp measurable_fst)
  exact ((memLp_const (∫ x, φ x ∂μ₀)).add (memLp_two_and_var_poisson hN hΦ_m hφ_ν1
    ((memLp_two_iff_integrable_sq hΦ_m.aestronglyMeasurable).mp hφ_ν2)).1).ae_eq
    (ae_integral_levyItoJumpMeasure_eq hN hφ hφ_μ₀ hφ_ν1).symm

/-- **First-moment formula for a Lévy–Itô jump-integral random measure.** -/
theorem IsPoissonRandomMeasure.integral_integral_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ : X → ℝ} (hφ : Measurable φ)
    (hφ_μ₀ : Integrable φ μ₀) (hφ_ν : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν) :
    ∫ ω, (∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω)) ∂P =
      (∫ x, φ x ∂μ₀) + ∫ p, (p.2 : ℝ) * φ p.1 ∂ν := by
  let := hN.isProbabilityMeasure
  have hΦ_m : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1 :=
    (NNReal.continuous_coe.measurable.comp measurable_snd).mul (hφ.comp measurable_fst)
  rw [integral_congr_ae (ae_integral_levyItoJumpMeasure_eq hN hφ hφ_μ₀ hφ_ν),
    integral_add (integrable_const _) (hN.integrable_integral hΦ_m hφ_ν),
    integral_const, probReal_univ, one_smul, hN.integral_integral_eq hΦ_m hφ_ν]

/-- **Covariance formula for linear functionals of a Lévy–Itô jump-integral random measure.** -/
theorem IsPoissonRandomMeasure.covariance_integral_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ ψ : X → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (hφ_μ₀ : Integrable φ μ₀) (hψ_μ₀ : Integrable ψ μ₀)
    (hφ_ν1 : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν)
    (hψ_ν1 : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * ψ p.1) ν)
    (hφ_ν2 : MemLp (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) 2 ν)
    (hψ_ν2 : MemLp (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * ψ p.1) 2 ν) :
    cov[fun ω ↦ ∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω),
        fun ω ↦ ∫ x, ψ x ∂Measure.levyItoJumpMeasure μ₀ (N ω); P] =
      ∫ p, (p.2 : ℝ) ^ 2 * φ p.1 * ψ p.1 ∂ν := by
  let := hN.isProbabilityMeasure
  have hΦ_m : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1 :=
    (NNReal.continuous_coe.measurable.comp measurable_snd).mul (hφ.comp measurable_fst)
  have hΨ_m : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * ψ p.1 :=
    (NNReal.continuous_coe.measurable.comp measurable_snd).mul (hψ.comp measurable_fst)
  have hae :
      (fun ω ↦ (∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω) -
          ((∫ x, φ x ∂μ₀) + ∫ p, (p.2 : ℝ) * φ p.1 ∂ν)) *
        (∫ x, ψ x ∂Measure.levyItoJumpMeasure μ₀ (N ω) -
          ((∫ x, ψ x ∂μ₀) + ∫ p, (p.2 : ℝ) * ψ p.1 ∂ν))) =ᵐ[P]
      fun ω ↦ (∫ p, (p.2 : ℝ) * φ p.1 ∂N ω - ∫ p, (p.2 : ℝ) * φ p.1 ∂ν) *
        (∫ p, (p.2 : ℝ) * ψ p.1 ∂N ω - ∫ p, (p.2 : ℝ) * ψ p.1 ∂ν) := by
    filter_upwards [ae_integral_levyItoJumpMeasure_eq hN hφ hφ_μ₀ hφ_ν1,
      ae_integral_levyItoJumpMeasure_eq hN hψ hψ_μ₀ hψ_ν1] with _ hω1 hω2
    rw [hω1, hω2]; ring
  rw [ProbabilityTheory.covariance, hN.integral_integral_levyItoJumpMeasure hφ hφ_μ₀ hφ_ν1,
    hN.integral_integral_levyItoJumpMeasure hψ hψ_μ₀ hψ_ν1, integral_congr_ae hae,
    ← hN.integral_integral_eq hΦ_m hφ_ν1,
    ← hN.integral_integral_eq hΨ_m hψ_ν1, ← ProbabilityTheory.covariance,
    cov_poisson hN hΦ_m hΨ_m hφ_ν1 hψ_ν1
      ((memLp_two_iff_integrable_sq hΦ_m.aestronglyMeasurable).mp hφ_ν2)
      ((memLp_two_iff_integrable_sq hΨ_m.aestronglyMeasurable).mp hψ_ν2)]
  congr 1 with p; ring

/-- **Variance formula for linear functionals of a Lévy–Itô jump-integral random measure.** -/
theorem IsPoissonRandomMeasure.variance_integral_levyItoJumpMeasure
    (hN : IsPoissonRandomMeasure P N ν) {μ₀ : Measure X} {φ : X → ℝ} (hφ : Measurable φ)
    (hφ_μ₀ : Integrable φ μ₀) (hφ_ν1 : Integrable (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) ν)
    (hφ_ν2 : MemLp (fun p : X × ℝ≥0 ↦ (p.2 : ℝ) * φ p.1) 2 ν) :
    Var[fun ω ↦ ∫ x, φ x ∂Measure.levyItoJumpMeasure μ₀ (N ω); P] =
      ∫ p, (p.2 : ℝ) ^ 2 * φ p.1 ^ 2 ∂ν := by
  have hm2 := hN.memLp_two_integral_levyItoJumpMeasure hφ hφ_μ₀ hφ_ν1 hφ_ν2
  rw [← covariance_self hm2.aemeasurable,
    hN.covariance_integral_levyItoJumpMeasure hφ hφ hφ_μ₀ hφ_μ₀ hφ_ν1 hφ_ν1 hφ_ν2 hφ_ν2]
  congr 1 with p; ring
end LevyItoKhintchine
end TauCeti.Probability
