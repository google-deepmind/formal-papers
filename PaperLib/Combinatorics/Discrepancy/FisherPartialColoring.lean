module

public import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Online Partial Coloring and Iterated Full Coloring

This module formalizes the online Fisher partial-coloring interface and its iterated full-coloring
consequence (Smirnov and Vershynin, 2026, *Discrepancy and Fisher information*):

1. **Product Rademacher measure on sign units (`Discrepancy.rademacherUnitsMeasure`,
   `Discrepancy.rademacherUnitsPi`)**: uniform Rademacher probability measure on
   $\mathbb{Z}^\times = \{-1, 1\}$ and its $m$-fold product $\mu_{\mathrm{Rad}}^{\otimes [m]}$ on
   $\mathrm{Fin}\,m \to \mathbb{Z}^\times$, pushing forward along unit coercion to
   `TauCeti.Probability.rademacherMeasure` and `Discrepancy.rademacherPiFin`.
2. **Online Fisher partial coloring (`Discrepancy.OnlineFisherPartialColoring`)**: the named
   domain proposition asserting that for every vector sequence $v : \mathrm{Fin}\,m \to
   \mathbb{R}^D$ and threshold $T > 0$, there exists a Markov kernel $\kappa$ from
   $\mathrm{Fin}\,m \to \mathbb{Z}^\times$ to $\mathrm{Finset}\,(\mathrm{Fin}\,m)$ keeping all
   accepted prefix sums within $[-T, T]^D$ almost surely while discarding each coordinate $i$ with
   joint probability at most $(\pi / T)\lVert v_i \rVert_2$, together with unconditional proofs in
   the four degenerate regimes $m = 0$, $D = 0$, $v = 0$, and $T \le \pi \lVert v_i \rVert_2$.
3. **Iterated full coloring (`Discrepancy.fullColoringLogConst`,
   `Discrepancy.exists_fullColoring_kernel`)**: assuming `Discrepancy.OnlineFisherPartialColoring`,
   iterating partial coloring at threshold $2\pi$ on the discarded set halves the residual size
   deterministically at each stage and produces a full-coloring Markov kernel with discrepancy at
   most $T + C_{\mathrm{fc}} \log(2m)$ ($C_{\mathrm{fc}} = 2\pi / \log 2$) and coordinate sign-flip
   probability at most $\pi / T$ when $\lVert v_i \rVert_2 \le 1$, plus the unconditional $m = 0$
   case.

## Main declarations

* `Discrepancy.rademacherUnitsMeasure`, `Discrepancy.rademacherUnitsPi`: uniform Rademacher
  probability measure on $\mathbb{Z}^\times$ and $\mathrm{Fin}\,m \to \mathbb{Z}^\times$.
* `Discrepancy.OnlineFisherPartialColoring`, `Discrepancy.onlineFisherPartialColoring_def`,
  `Discrepancy.onlineFisherPartialColoring_iff`,
  `Discrepancy.onlineFisherPartialColoring_zero_left`,
  `Discrepancy.onlineFisherPartialColoring_zero_right`,
  `Discrepancy.onlineFisherPartialColoring_zero_vec`,
  `Discrepancy.onlineFisherPartialColoring_of_le_pi_mul_norm`: online Fisher partial-coloring
  predicate and unconditional base cases.
* `Discrepancy.fullColoringLogConst`, `Discrepancy.fullColoringLogConst_pos`,
  `Discrepancy.exists_fullColoring_kernel_zero`, `Discrepancy.exists_fullColoring_kernel`:
  full-coloring constant $2\pi / \log 2$ and Markov kernel construction.

## References

* Gleb Smirnov, Roman Vershynin, *Random sets are close to low-discrepancy sets*,
  arXiv:2607.12263 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Discrepancy

/-! ### Section 1: Discrete Measurability and Rademacher Measure on Sign Units -/

-- The group of integer units $\mathbb{Z}^\times = \{-1, 1\}$ carries the discrete measurable
-- space structure locally within this module.
local instance instDiscreteMeasurableSpaceUnitsInt : DiscreteMeasurableSpace ℤˣ where
  forall_measurableSet s := ⟨Units.val '' s, trivial, Set.preimage_image_eq s Units.val_injective⟩

-- Every finite sign-unit configuration space $\mathrm{Fin}\,m \to \mathbb{Z}^\times$ carries the
-- discrete measurable space structure locally within this module.
local instance instDiscreteMeasurableSpacePiUnitsInt (m : ℕ) :
    DiscreteMeasurableSpace (Fin m → ℤˣ) where
  forall_measurableSet s := by
    have hs : s = ⋃ ε ∈ s, ({ε} : Set (Fin m → ℤˣ)) := by ext ε; simp
    rw [hs]; exact s.toFinite.measurableSet_biUnion fun ε _ ↦ measurableSet_singleton ε

section RademacherUnits

/-- The Rademacher probability measure on $\mathbb{Z}^\times$, assigning mass $1/2$ to each of
$1$ and $-1$. -/
noncomputable def rademacherUnitsMeasure : Measure ℤˣ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤˣ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤˣ)

/-- Explicit definitional formula for `Discrepancy.rademacherUnitsMeasure`. -/
theorem rademacherUnitsMeasure_def :
    rademacherUnitsMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤˣ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤˣ) :=
  rfl

/-- `Discrepancy.rademacherUnitsMeasure` is a probability measure on $\mathbb{Z}^\times$. -/
instance instIsProbabilityMeasureRademacherUnitsMeasure :
    IsProbabilityMeasure rademacherUnitsMeasure where
  measure_univ := by
    rw [rademacherUnitsMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

/-- Every singleton $\{u\} \subseteq \mathbb{Z}^\times$ has mass $1/2$ under
`Discrepancy.rademacherUnitsMeasure`. -/
@[simp]
theorem rademacherUnitsMeasure_singleton (u : ℤˣ) :
    rademacherUnitsMeasure {u} = 1 / 2 := by
  rw [rademacherUnitsMeasure_def]
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Every singleton $\{u\} \subseteq \mathbb{Z}^\times$ has real probability $1/2$ under
`Discrepancy.rademacherUnitsMeasure`. -/
@[simp]
theorem rademacherUnitsMeasure_real_singleton (u : ℤˣ) :
    rademacherUnitsMeasure.real {u} = 1 / 2 := by
  simp [measureReal_def]

/-- Pushing `Discrepancy.rademacherUnitsMeasure` forward along the canonical coercion
$u \mapsto (u : \mathbb{R})$ yields `TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherUnitsMeasure_map_coe_eq_rademacherMeasure :
    rademacherUnitsMeasure.map (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) =
      TauCeti.Probability.rademacherMeasure := by
  ext s hs
  rw [rademacherUnitsMeasure_def, TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_apply Measurable.of_discrete hs,
    add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (Measurable.of_discrete hs),
    Measure.dirac_apply' _ (Measurable.of_discrete hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simp only [smul_eq_mul]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s <;> simp [h1, hm1, add_comm]

/-- The $m$-fold product Rademacher probability measure on $\mathrm{Fin}\,m \to \mathbb{Z}^\times$.
-/
noncomputable def rademacherUnitsPi (m : ℕ) : Measure (Fin m → ℤˣ) :=
  Measure.pi (fun _ : Fin m ↦ rademacherUnitsMeasure)

/-- Explicit definitional formula for `Discrepancy.rademacherUnitsPi`. -/
theorem rademacherUnitsPi_def (m : ℕ) :
    rademacherUnitsPi m = Measure.pi (fun _ : Fin m ↦ rademacherUnitsMeasure) :=
  rfl

/-- `Discrepancy.rademacherUnitsPi` is a probability measure for every $m \in \mathbb{N}$. -/
instance instIsProbabilityMeasureRademacherUnitsPi (m : ℕ) :
    IsProbabilityMeasure (rademacherUnitsPi m) := by
  rw [rademacherUnitsPi_def]; infer_instance

/-- Every sign configuration $\varepsilon \in \mathrm{Fin}\,m \to \mathbb{Z}^\times$ has mass
$(1/2)^m$ under `Discrepancy.rademacherUnitsPi`. -/
@[simp]
theorem rademacherUnitsPi_singleton {m : ℕ} (ε : Fin m → ℤˣ) :
    rademacherUnitsPi m {ε} = (1 / 2 : ℝ≥0∞) ^ m := by
  rw [rademacherUnitsPi_def, Measure.pi_singleton]; simp

/-- Every sign configuration $\varepsilon \in \mathrm{Fin}\,m \to \mathbb{Z}^\times$ has real
probability $(1/2)^m$ under `Discrepancy.rademacherUnitsPi`. -/
@[simp]
theorem rademacherUnitsPi_real_singleton {m : ℕ} (ε : Fin m → ℤˣ) :
    (rademacherUnitsPi m).real {ε} = (1 / 2 : ℝ) ^ m := by
  simp [measureReal_def]

/-- Under `Discrepancy.rademacherUnitsPi`, each coordinate $\varepsilon_i$ equals a prescribed sign
$u \in \mathbb{Z}^\times$ with probability $1/2$. -/
theorem rademacherUnitsPi_real_eval_eq {m : ℕ} (i : Fin m) (u : ℤˣ) :
    (rademacherUnitsPi m).real {ε : Fin m → ℤˣ | ε i = u} = 1 / 2 := by
  have hmp : MeasurePreserving (Function.eval i) (rademacherUnitsPi m) rademacherUnitsMeasure :=
    measurePreserving_eval (fun _ : Fin m ↦ rademacherUnitsMeasure) i
  have hpre : {ε : Fin m → ℤˣ | ε i = u} = (Function.eval i) ⁻¹' ({u} : Set ℤˣ) := rfl
  rw [hpre, hmp.measureReal_preimage (measurableSet_singleton u).nullMeasurableSet,
    rademacherUnitsMeasure_real_singleton]

/-- Pushing `Discrepancy.rademacherUnitsPi` forward coordinatewise along
$u \mapsto (u : \mathbb{R})$ recovers `Discrepancy.rademacherPiFin`. -/
theorem rademacherUnitsPi_map_coe_eq_rademacherPiFin (m : ℕ) :
    (rademacherUnitsPi m).map (fun (ε : Fin m → ℤˣ) (i : Fin m) ↦ ((ε i : ℤ) : ℝ)) =
      rademacherPiFin m := by
  rw [rademacherUnitsPi_def]
  change (Measure.pi fun _ : Fin m ↦ rademacherUnitsMeasure).map _ = rademacherPi (Fin m)
  rw [rademacherPi_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre :
      (fun (ε : Fin m → ℤˣ) (i : Fin m) ↦ ((ε i : ℤ) : ℝ)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin m ↦ (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) ⁻¹' s i) := by
    ext ε; simp
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← rademacherUnitsMeasure_map_coe_eq_rademacherMeasure,
    Measure.map_apply Measurable.of_discrete (hs i)]

end RademacherUnits

/-! ### Section 2: Finite-Space Kernel Composition-Product Helpers -/

section FiniteKernelHelpers

private lemma compProd_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  classical
  rw [Measure.compProd_apply (measurableSet_singleton (a, b))]
  have hpre : ∀ x : α, Prod.mk x ⁻¹' {(a, b)} = if x = a then ({b} : Set β) else ∅ := by
    intro x; ext y; by_cases hxa : x = a <;> simp [hxa]
  simp_rw [hpre]
  have hfn : (fun x : α ↦ κ x (if x = a then ({b} : Set β) else ∅)) =
      Set.indicator {a} (fun x ↦ κ x {b}) := by
    ext x; by_cases hxa : x = a <;> simp [hxa]
  rw [hfn, lintegral_indicator (measurableSet_singleton a), lintegral_singleton, mul_comm]

private lemma compProd_real_singleton_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ).real {(a, b)} = μ.real {a} * (κ a).real {b} := by
  simp [measureReal_def, compProd_singleton_apply, ENNReal.toReal_mul]

private lemma measureReal_eq_sum_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α)
    [DecidablePred (· ∈ S)] :
    μ.real S = ∑ x ∈ Finset.univ.filter (· ∈ S), μ.real {x} := by
  let F : Finset α := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ x ∈ F, ({x} : Set α) := by ext y; simp [F]
  change μ.real S = ∑ x ∈ F, μ.real {x}
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)]

private lemma compProd_real_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (E : Set (α × β)) [DecidablePred (· ∈ E)] :
    (μ ⊗ₘ κ).real E =
      ∑ p ∈ Finset.univ.filter (· ∈ E), μ.real {p.1} * (κ p.1).real {p.2} := by
  rw [measureReal_eq_sum_filter (μ ⊗ₘ κ) E]
  exact Finset.sum_congr rfl fun p _ ↦ compProd_real_singleton_apply μ κ p.1 p.2

private lemma ae_pointwise_of_real_singleton_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {P : α → Prop}
    (hae : ∀ᵐ x ∂μ, P x) {x : α} (hx : 0 < μ.real {x}) : P x := by
  by_contra hPx
  have hnull : μ {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hPx) (ae_iff.mp hae)
  simp [measureReal_def, hnull] at hx

end FiniteKernelHelpers

/-! ### Section 3: Online Fisher Partial-Coloring Predicate and Base Cases -/

section OnlineFisherPredicate

/-- The online Fisher partial-coloring assertion: for any $m, D \in \mathbb{N}$, any vectors
$v_0, \dots, v_{m-1} \in \mathbb{R}^D$, and any threshold $T > 0$, there exists a Markov kernel
$\kappa$ taking independent Rademacher signs $\varepsilon \in \{-1, 1\}^m$ to an accepted subset
$A \subseteq \mathrm{Fin}\,m$ such that all accepted prefix sums satisfy
$\max_{r \le m} \lVert \sum_{i \in A,\, i < r} \varepsilon_i v_i \rVert_\infty \le T$ almost surely
and each coordinate $i$ is discarded with probability at most $(\pi / T)\lVert v_i \rVert_2$
(Smirnov and Vershynin, 2026, *Discrepancy and Fisher information*). -/
def OnlineFisherPartialColoring : Prop :=
  ∀ (m D : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin D)) (T : ℝ), 0 < T →
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ m, ∀ j : Fin D,
          |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
      (∀ i : Fin m,
        (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖)

/-- Explicit definitional formula for `Discrepancy.OnlineFisherPartialColoring`. -/
theorem onlineFisherPartialColoring_def :
    OnlineFisherPartialColoring =
      (∀ (m D : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin D)) (T : ℝ), 0 < T →
        ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
          ProbabilityTheory.IsMarkovKernel κ ∧
          (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
            ∀ r ≤ m, ∀ j : Fin D,
              |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
          (∀ i : Fin m,
            (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖)) :=
  rfl

/-- Logical equivalence characterization of `Discrepancy.OnlineFisherPartialColoring`. -/
@[simp, grind =]
theorem onlineFisherPartialColoring_iff :
    OnlineFisherPartialColoring ↔
      ∀ (m D : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin D)) (T : ℝ), 0 < T →
        ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
          ProbabilityTheory.IsMarkovKernel κ ∧
          (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
            ∀ r ≤ m, ∀ j : Fin D,
              |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
          (∀ i : Fin m,
            (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖) :=
  Iff.rfl

/-- Unconditional $m = 0$ base case of online Fisher partial coloring: on zero vectors, the
deterministic empty-set kernel satisfies all bounds for every $T > 0$. -/
theorem onlineFisherPartialColoring_zero_left (D : ℕ) (v : Fin 0 → EuclideanSpace ℝ (Fin D))
    {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin 0 → ℤˣ) (Finset (Fin 0))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin 0 → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ 0, ∀ j : Fin D,
          |∑ i ∈ A.filter (fun i : Fin 0 ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
      (∀ i : Fin 0,
        (rademacherUnitsPi 0 ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖) := by
  refine ⟨Kernel.deterministic (fun _ ↦ (∅ : Finset (Fin 0))) Measurable.of_discrete,
    inferInstance, ?_, fun i ↦ Fin.elim0 i⟩
  intro _
  refine Filter.Eventually.of_forall fun _ r hr _ ↦ ?_
  have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
  subst hr0
  simp [hT.le]

/-- Unconditional $D = 0$ base case of online Fisher partial coloring: in ambient dimension $0$, the
deterministic full-set kernel accepts all vectors with zero discard probability. -/
theorem onlineFisherPartialColoring_zero_right (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin 0))
    {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ m, ∀ j : Fin 0,
          |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
      (∀ i : Fin m,
        (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖) := by
  classical
  let κ : Kernel (Fin m → ℤˣ) (Finset (Fin m)) :=
    Kernel.deterministic (fun _ ↦ (Finset.univ : Finset (Fin m))) Measurable.of_discrete
  refine ⟨κ, inferInstance, fun _ ↦ Filter.Eventually.of_forall fun _ _ _ j ↦ Fin.elim0 j, ?_⟩
  intro i
  have hzero : (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} = 0 := by
    rw [compProd_real_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hp2 : p.2 ≠ Finset.univ := fun h ↦ hp (h ▸ Finset.mem_univ i)
    dsimp only [κ]
    rw [Kernel.deterministic_apply]
    simp only [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hp2.symm),
      ENNReal.toReal_zero, mul_zero]
  rw [hzero]
  exact mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (norm_nonneg _)

/-- Unconditional zero-vector base case of online Fisher partial coloring: when $v = 0$, accepting
all vectors keeps every prefix sum equal to $0 \le T$ with zero discard probability. -/
theorem onlineFisherPartialColoring_zero_vec (m D : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ m, ∀ j : Fin D,
          |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r),
            ((ε i : ℤ) : ℝ) * (0 : Fin m → EuclideanSpace ℝ (Fin D)) i j| ≤ T) ∧
      (∀ i : Fin m,
        (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤
          Real.pi / T * ‖(0 : Fin m → EuclideanSpace ℝ (Fin D)) i‖) := by
  classical
  let κ : Kernel (Fin m → ℤˣ) (Finset (Fin m)) :=
    Kernel.deterministic (fun _ ↦ (Finset.univ : Finset (Fin m))) Measurable.of_discrete
  refine ⟨κ, inferInstance, fun _ ↦ Filter.Eventually.of_forall fun _ _ _ _ ↦ by simp [hT.le], ?_⟩
  intro i
  have hzero : (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} = 0 := by
    rw [compProd_real_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hp2 : p.2 ≠ Finset.univ := fun h ↦ hp (h ▸ Finset.mem_univ i)
    dsimp only [κ]
    rw [Kernel.deterministic_apply]
    simp only [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hp2.symm),
      ENNReal.toReal_zero, mul_zero]
  rw [hzero]
  simp

/-- Unconditional large-norm base case of online Fisher partial coloring: whenever
$T \le \pi \lVert v_i \rVert_2$ for every $i$, discarding all vectors gives empty prefix sums
$0 \le T$ and discard probability $1 \le (\pi / T)\lVert v_i \rVert_2$. -/
theorem onlineFisherPartialColoring_of_le_pi_mul_norm {m D : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin D)) {T : ℝ} (hT : 0 < T)
    (hv : ∀ i : Fin m, T ≤ Real.pi * ‖v i‖) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ m, ∀ j : Fin D,
          |∑ i ∈ A.filter (fun i : Fin m ↦ i.val < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
      (∀ i : Fin m,
        (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖) := by
  let κ : Kernel (Fin m → ℤˣ) (Finset (Fin m)) :=
    Kernel.deterministic (fun _ ↦ (∅ : Finset (Fin m))) Measurable.of_discrete
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro _
    rw [Kernel.deterministic_apply, ae_dirac_iff MeasurableSet.of_discrete]
    intro _ _ _; simp [hT.le]
  · intro i
    have hle1 : (rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h1le : 1 ≤ Real.pi / T * ‖v i‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT, one_mul]; exact hv i
    exact hle1.trans h1le

end OnlineFisherPredicate

/-! ### Section 4: Iterated Full Coloring -/

section FullColoring

/-- The logarithmic constant $C_{\mathrm{fc}} = 2\pi / \log 2$ appearing in the iterated
full-coloring discrepancy bound $T + C_{\mathrm{fc}} \log(2m)$. -/
noncomputable def fullColoringLogConst : ℝ :=
  2 * Real.pi / Real.log 2

/-- Explicit definitional formula for `Discrepancy.fullColoringLogConst`. -/
theorem fullColoringLogConst_def :
    fullColoringLogConst = 2 * Real.pi / Real.log 2 :=
  rfl

/-- `Discrepancy.fullColoringLogConst` is strictly positive. -/
theorem fullColoringLogConst_pos : 0 < fullColoringLogConst := by
  rw [fullColoringLogConst_def]
  exact div_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos one_lt_two)

/-- Unconditional $m = 0$ base case of full coloring: on zero vectors, the identity kernel gives
zero sum and zero flip probability without assuming `Discrepancy.OnlineFisherPartialColoring`. -/
theorem exists_fullColoring_kernel_zero {D : ℕ} (v : Fin 0 → EuclideanSpace ℝ (Fin D))
    {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin 0 → ℤˣ) (Fin 0 → ℤˣ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin 0 → ℤˣ, ∀ᵐ ε' ∂(κ ε),
        ∀ j : Fin D,
          |∑ i : Fin 0, ((ε' i : ℤ) : ℝ) * v i j| ≤
            T + fullColoringLogConst * Real.log (2 * (0 : ℕ))) ∧
      (∀ i : Fin 0,
        (rademacherUnitsPi 0 ⊗ₘ κ).real {p | p.2 i ≠ p.1 i} ≤ Real.pi / T) := by
  refine ⟨Kernel.id, inferInstance, ?_, fun i ↦ Fin.elim0 i⟩
  intro _
  refine Filter.Eventually.of_forall fun _ _ ↦ ?_
  simp [hT.le]

private lemma exists_deterministic_halving_step (hfisher : OnlineFisherPartialColoring)
    {m D : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1)
    (U : Finset (Fin m)) (hU : 1 ≤ U.card) :
    ∃ (A : Finset (Fin m)) (η : Fin m → ℤˣ),
      A ⊆ U ∧
      2 * (U \ A).card ≤ U.card ∧
      ∀ j : Fin D, |∑ i ∈ A, ((η i : ℤ) : ℝ) * v i j| ≤ 2 * Real.pi := by
  classical
  let u : ℕ := U.card
  let e : Fin u ≃o U := U.orderIsoOfFin rfl
  let w : Fin u → EuclideanSpace ℝ (Fin D) := fun idx ↦ v (e idx).val
  obtain ⟨κ₀, _, hae₀, hdisc₀⟩ := hfisher u D w (2 * Real.pi) (mul_pos two_pos Real.pi_pos)
  let ν : Measure ((Fin u → ℤˣ) × Finset (Fin u)) := rademacherUnitsPi u ⊗ₘ κ₀
  have hdisc_half : ∀ idx : Fin u, ν.real {p | idx ∉ p.2} ≤ 1 / 2 := by
    intro idx
    have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    have h2 : Real.pi / (2 * Real.pi) * ‖w idx‖ ≤ 1 / 2 := by
      rw [hdiv]; nlinarith [hv (e idx).val, norm_nonneg (w idx)]
    exact (hdisc₀ idx).trans h2
  have hexp :
      ∑ p : (Fin u → ℤˣ) × Finset (Fin u),
        ν.real {p} * (((Finset.univ \ p.2).card : ℝ)) ≤ (u : ℝ) / 2 := by
    have hcard_sum : ∀ B : Finset (Fin u),
        (((Finset.univ \ B).card : ℝ)) = ∑ idx : Fin u, if idx ∉ B then (1 : ℝ) else 0 := by
      intro B
      have hfilt : Finset.univ \ B = Finset.univ.filter (fun idx : Fin u ↦ idx ∉ B) := by
        ext idx; simp
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by split_ifs <;> simp
    calc
      ∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p} * (((Finset.univ \ p.2).card : ℝ))
        = ∑ p : (Fin u → ℤˣ) × Finset (Fin u),
            ∑ idx : Fin u, if idx ∉ p.2 then ν.real {p} else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hcard_sum p.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs <;> ring
      _ = ∑ idx : Fin u,
            ∑ p : (Fin u → ℤˣ) × Finset (Fin u), if idx ∉ p.2 then ν.real {p} else 0 :=
          Finset.sum_comm
      _ = ∑ idx : Fin u, ν.real {p | idx ∉ p.2} := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [measureReal_eq_sum_filter ν {p | idx ∉ p.2}, ← Finset.sum_filter]; rfl
      _ ≤ ∑ _idx : Fin u, (1 / 2 : ℝ) := Finset.sum_le_sum fun idx _ ↦ hdisc_half idx
      _ = (u : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexists_p :
      ∃ p : (Fin u → ℤˣ) × Finset (Fin u),
        0 < ν.real {p} ∧ 2 * (Finset.univ \ p.2).card ≤ u := by
    by_contra! hall
    have hgt : (u : ℝ) / 2 <
        ∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p} * (((Finset.univ \ p.2).card : ℝ)) := by
      have hterm : ∀ p ∈ (Finset.univ : Finset ((Fin u → ℤˣ) × Finset (Fin u))),
          ν.real {p} * (((u : ℝ) + 1) / 2) ≤ ν.real {p} * (((Finset.univ \ p.2).card : ℝ)) := by
        intro p _
        rcases (measureReal_nonneg (μ := ν) (s := {p})).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hnat : u + 1 ≤ 2 * (Finset.univ \ p.2).card := Nat.succ_le_of_lt (hall p hpos)
          have hreal : ((u : ℝ) + 1) / 2 ≤ ((Finset.univ \ p.2).card : ℝ) := by
            have hcast : (u : ℝ) + 1 ≤ 2 * ((Finset.univ \ p.2).card : ℝ) := by exact_mod_cast hnat
            linarith
          exact mul_le_mul_of_nonneg_left hreal hpos.le
      have hsum1 : ∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p} = 1 := by
        have h := measureReal_eq_sum_filter ν Set.univ
        simp only [Set.mem_univ, Finset.filter_true, measureReal_def, measure_univ,
          ENNReal.toReal_one] at h
        exact h.symm
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hU
      calc
        (u : ℝ) / 2 < 1 * (((u : ℝ) + 1) / 2) := by linarith
        _ = (∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p}) * (((u : ℝ) + 1) / 2) := by rw [hsum1]
        _ = ∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p} * (((u : ℝ) + 1) / 2) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ p : (Fin u → ℤˣ) × Finset (Fin u), ν.real {p} * (((Finset.univ \ p.2).card : ℝ)) :=
            Finset.sum_le_sum hterm
    exact not_lt_of_ge hexp hgt
  obtain ⟨⟨η₀, B⟩, hp_pos, hB_half⟩ := hexists_p
  dsimp only at hB_half
  rw [compProd_real_singleton_apply] at hp_pos
  have hκ_pos : 0 < (κ₀ η₀).real {B} := by
    by_contra hle
    have h0 : (κ₀ η₀).real {B} = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    simp [h0] at hp_pos
  have hgood := ae_pointwise_of_real_singleton_pos (hae₀ η₀) hκ_pos
  let A : Finset (Fin m) := B.map ⟨fun idx : Fin u ↦ (e idx).val, fun a b hab ↦
    e.injective (Subtype.ext hab)⟩
  let η : Fin m → ℤˣ := fun i ↦ if hi : i ∈ U then η₀ (e.symm ⟨i, hi⟩) else 1
  have hsub : A ⊆ U := by
    intro i hi; rcases Finset.mem_map.mp hi with ⟨idx, _, rfl⟩; exact (e idx).property
  refine ⟨A, η, hsub, ?_, ?_⟩
  · have hcardA : A.card = B.card := Finset.card_map _
    have hcard_diff1 : (U \ A).card = u - B.card := by
      rw [Finset.card_sdiff_of_subset hsub, hcardA]
    have hcard_diff2 : (Finset.univ \ B).card = u - B.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
    omega
  · intro j
    have hsum_eq :
        ∑ i ∈ A, ((η i : ℤ) : ℝ) * v i j =
          ∑ idx ∈ B.filter (fun idx : Fin u ↦ idx.val < u), ((η₀ idx : ℤ) : ℝ) * w idx j := by
      have hfilt_eq : B.filter (fun idx : Fin u ↦ idx.val < u) = B := by ext idx; simp
      rw [hfilt_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hiU : (e idx).val ∈ U := (e idx).property
      change ((η (e idx).val : ℤ) : ℝ) * v (e idx).val j = ((η₀ idx : ℤ) : ℝ) * w idx j
      simp [η, hiU, w]
    rw [hsum_eq]
    exact hgood u le_rfl j

private lemma exists_deterministic_residual_coloring (hfisher : OnlineFisherPartialColoring)
    {m D : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1)
    (U : Finset (Fin m)) :
    ∃ (σ : Fin m → ℤˣ),
      ∀ j : Fin D,
        |∑ i ∈ U, ((σ i : ℤ) : ℝ) * v i j| ≤
          fullColoringLogConst * Real.log (2 * (m : ℝ)) := by
  classical
  have hsteps :
      ∀ (k : ℕ) (W : Finset (Fin m)), W.card = k →
        ∃ (L : ℕ) (σ : Fin m → ℤˣ),
          (k = 0 ∧ L = 0 ∨ 1 ≤ k ∧ 1 ≤ L ∧ 2 ^ (L - 1) ≤ k) ∧
          ∀ j : Fin D, |∑ i ∈ W, ((σ i : ℤ) : ℝ) * v i j| ≤ (L : ℝ) * (2 * Real.pi) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro W hW
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hW0 : W = ∅ := Finset.card_eq_zero.mp hW
        subst hW0
        exact ⟨0, fun _ ↦ 1, Or.inl ⟨rfl, rfl⟩, fun _ ↦ by simp⟩
      · obtain ⟨A, η, hAU, hhalf, hA_bound⟩ :=
          exists_deterministic_halving_step hfisher hv W (hW ▸ hk)
        let W' : Finset (Fin m) := W \ A
        have hW'_lt : W'.card < k := by have h2 : 2 * W'.card ≤ k := hW ▸ hhalf; omega
        obtain ⟨L', σ', hL'_cond, hW'_bound⟩ := ih W'.card hW'_lt W' rfl
        let σ : Fin m → ℤˣ := fun i ↦ if i ∈ A then η i else σ' i
        refine ⟨L' + 1, σ, Or.inr ⟨hk, Nat.succ_pos L', ?_⟩, ?_⟩
        · rcases hL'_cond with ⟨_, rfl⟩ | ⟨_, hL'1, hpow⟩
          · exact hk
          · have h2 : 2 * W'.card ≤ k := hW ▸ hhalf
            have hpow' : 2 ^ L' ≤ 2 * W'.card := by
              have hsplit : L' = (L' - 1) + 1 := (Nat.sub_add_cancel hL'1).symm
              rw [hsplit, pow_succ']
              exact Nat.mul_le_mul_left 2 hpow
            exact hpow'.trans h2
        · intro j
          rw [(Finset.union_sdiff_of_subset hAU).symm, Finset.sum_union Finset.disjoint_sdiff]
          have hsumA : ∑ i ∈ A, ((σ i : ℤ) : ℝ) * v i j = ∑ i ∈ A, ((η i : ℤ) : ℝ) * v i j :=
            Finset.sum_congr rfl fun i hi ↦ by simp [σ, hi]
          have hsumW' : ∑ i ∈ W', ((σ i : ℤ) : ℝ) * v i j = ∑ i ∈ W', ((σ' i : ℤ) : ℝ) * v i j :=
            Finset.sum_congr rfl fun i hi ↦ by simp [σ, (Finset.mem_sdiff.mp hi).2]
          rw [hsumA, hsumW', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact (abs_add_le _ _).trans (by linarith [hA_bound j, hW'_bound j])
  obtain ⟨L, σ, hL_cond, hU_bound⟩ := hsteps U.card U rfl
  refine ⟨σ, fun j ↦ (hU_bound j).trans ?_⟩
  rcases hL_cond with ⟨_, rfl⟩ | ⟨hU1, hL1, hpow⟩
  · simp only [Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      exact mul_nonneg fullColoringLogConst_pos.le (Real.log_nonneg (by linarith))
  · have hU_le_m : U.card ≤ m := (Finset.card_le_univ U).trans_eq (Fintype.card_fin m)
    have hm1 : 1 ≤ m := hU1.trans hU_le_m
    have hpow_m : 2 ^ (L - 1) ≤ m := hpow.trans hU_le_m
    have hlog_pow : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have hcast : ((2 : ℝ) ^ (L - 1)) ≤ (m : ℝ) := by exact_mod_cast hpow_m
      have h1 : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (pow_pos two_pos _) hcast
      rwa [Real.log_pow] at h1
    have hL_le : (L : ℝ) ≤ Real.log (2 * (m : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      have hL_cast : (L : ℝ) = ((L - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hL1, Nat.cast_one]; ring
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [hL_cast, add_mul, one_mul, Real.log_mul two_ne_zero hm_pos.ne', add_comm]
      linarith
    calc
      (L : ℝ) * (2 * Real.pi)
        ≤ (Real.log (2 * (m : ℝ)) / Real.log 2) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hL_le (mul_nonneg two_pos.le Real.pi_pos.le)
      _ = fullColoringLogConst * Real.log (2 * (m : ℝ)) := by rw [fullColoringLogConst_def]; ring

/-- Iterated full coloring: assuming `Discrepancy.OnlineFisherPartialColoring`, for every
vector sequence $v : \mathrm{Fin}\,m \to \mathbb{R}^D$ with $\lVert v_i \rVert_2 \le 1$ and every
$T > 0$, there exists a Markov kernel $\kappa$ from $\mathrm{Fin}\,m \to \mathbb{Z}^\times$ to
$\mathrm{Fin}\,m \to \mathbb{Z}^\times$ producing full sign vectors $\varepsilon'$ satisfying
$\lVert \sum_{i=0}^{m-1} \varepsilon'_i v_i \rVert_\infty \le T + C_{\mathrm{fc}} \log(2m)$ almost
surely and $\mathbb{P}(\varepsilon'_i \ne \varepsilon_i) \le \pi / T$ for each coordinate $i$. -/
theorem exists_fullColoring_kernel (hfisher : OnlineFisherPartialColoring)
    {m D : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin D)} (hv : ∀ i : Fin m, ‖v i‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Fin m → ℤˣ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ ε' ∂(κ ε),
        ∀ j : Fin D,
          |∑ i : Fin m, ((ε' i : ℤ) : ℝ) * v i j| ≤
            T + fullColoringLogConst * Real.log (2 * (m : ℝ))) ∧
      (∀ i : Fin m,
        (rademacherUnitsPi m ⊗ₘ κ).real {p | p.2 i ≠ p.1 i} ≤ Real.pi / T) := by
  classical
  obtain ⟨κ₁, _, hae₁, hdisc₁⟩ := hfisher m D v T hT
  choose σ hσ using fun U : Finset (Fin m) ↦ exists_deterministic_residual_coloring hfisher hv U
  let patch : (Fin m → ℤˣ) → Finset (Fin m) → (Fin m → ℤˣ) := fun ε A i ↦
    if i ∈ A then ε i else σ (Finset.univ \ A) i
  let κ : Kernel (Fin m → ℤˣ) (Fin m → ℤˣ) :=
    { toFun := fun ε ↦ (κ₁ ε).map (patch ε)
      measurable' := Measurable.of_discrete }
  have : IsMarkovKernel κ := ⟨fun ε ↦ by
    have : AEMeasurable (patch ε) (κ₁ ε) := Measurable.of_discrete.aemeasurable
    change IsProbabilityMeasure ((κ₁ ε).map (patch ε))
    infer_instance⟩
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro ε
    change ∀ᵐ ε' ∂((κ₁ ε).map (patch ε)), _
    rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
    filter_upwards [hae₁ ε] with A hA j
    have hsplit :
        ∑ i : Fin m, ((patch ε A i : ℤ) : ℝ) * v i j =
          (∑ i ∈ A, ((ε i : ℤ) : ℝ) * v i j) +
            (∑ i ∈ Finset.univ \ A, ((σ (Finset.univ \ A) i : ℤ) : ℝ) * v i j) := by
      conv_lhs =>
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ A),
          Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [patch, hi]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [patch, (Finset.mem_sdiff.mp hi).2]
    have hA_full : |∑ i ∈ A, ((ε i : ℤ) : ℝ) * v i j| ≤ T := by
      have hfilt : A.filter (fun i : Fin m ↦ i.val < m) = A := by ext i; simp
      simpa [hfilt] using hA m le_rfl j
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hA_full (hσ (Finset.univ \ A) j))
  · intro i
    have hle_disc :
        (rademacherUnitsPi m ⊗ₘ κ).real {p | p.2 i ≠ p.1 i} ≤
          (rademacherUnitsPi m ⊗ₘ κ₁).real {p | i ∉ p.2} := by
      rw [compProd_real_eq_sum, compProd_real_eq_sum]
      let filtP : Finset ((Fin m → ℤˣ) × (Fin m → ℤˣ)) :=
        Finset.univ.filter (fun p : (Fin m → ℤˣ) × (Fin m → ℤˣ) ↦ p.2 i ≠ p.1 i)
      let filtA : (Fin m → ℤˣ) × (Fin m → ℤˣ) → Finset (Finset (Fin m)) := fun p ↦
        Finset.univ.filter (fun A : Finset (Fin m) ↦ i ∉ A ∧ patch p.1 A = p.2)
      let S_rhs : Finset ((Fin m → ℤˣ) × Finset (Fin m)) :=
        Finset.univ.filter (fun q : (Fin m → ℤˣ) × Finset (Fin m) ↦ i ∉ q.2)
      change ∑ p ∈ filtP, (rademacherUnitsPi m).real {p.1} * (κ p.1).real {p.2} ≤
        ∑ q ∈ S_rhs, (rademacherUnitsPi m).real {q.1} * (κ₁ q.1).real {q.2}
      have hterm :
          ∀ p ∈ filtP,
            (rademacherUnitsPi m).real {p.1} * (κ p.1).real {p.2} ≤
              ∑ A ∈ filtA p, (rademacherUnitsPi m).real {p.1} * (κ₁ p.1).real {A} := by
        intro p hp
        have hp_ne : p.2 i ≠ p.1 i := (Finset.mem_filter.mp hp).2
        have hκ_eq :
            (κ p.1).real {p.2} = ∑ A ∈ filtA p, (κ₁ p.1).real {A} := by
          have hpre : (patch p.1) ⁻¹' {p.2} = (filtA p : Set (Finset (Fin m))) := by
            ext A
            simp only [filtA, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun hA ↦ ⟨fun hiA ↦ hp_ne ?_, hA⟩, fun h ↦ h.2⟩
            rw [← hA]; simp [patch, hiA]
          change ((κ₁ p.1).map (patch p.1)).real {p.2} = _
          rw [measureReal_def,
            Measure.map_apply Measurable.of_discrete (measurableSet_singleton p.2),
            hpre, ← measureReal_def, measureReal_eq_sum_filter]
          congr 1
          ext A
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hκ_eq, Finset.mul_sum]
      calc
        ∑ p ∈ filtP, (rademacherUnitsPi m).real {p.1} * (κ p.1).real {p.2}
          ≤ ∑ p ∈ filtP, ∑ A ∈ filtA p, (rademacherUnitsPi m).real {p.1} * (κ₁ p.1).real {A} :=
            Finset.sum_le_sum hterm
        _ = ∑ x ∈ filtP.sigma filtA,
              (rademacherUnitsPi m).real {x.1.1} * (κ₁ x.1.1).real {x.2} :=
            Finset.sum_sigma' _ _ _
        _ ≤ ∑ q ∈ S_rhs, (rademacherUnitsPi m).real {q.1} * (κ₁ q.1).real {q.2} := by
            refine Finset.sum_le_sum_of_injOn (fun x ↦ (x.1.1, x.2)) ?_ ?_ (fun _ _ ↦ le_rfl)
              (fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
            · intro ⟨p₁, A₁⟩ hp₁ ⟨p₂, A₂⟩ hp₂ hpair
              dsimp only at hpair
              simp only [filtP, filtA, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
                Finset.mem_univ, true_and] at hp₁ hp₂
              obtain ⟨hp1_eq, hA_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpair
              have hp2_eq : p₁.2 = p₂.2 := by
                rw [← hp₁.2.2, ← hp₂.2.2, hp1_eq, hA_eq]
              have hp_eq : p₁ = p₂ := Prod.ext hp1_eq hp2_eq
              subst hp_eq
              subst hA_eq
              rfl
            · intro q hq
              obtain ⟨⟨p, A⟩, hpA, rfl⟩ := Finset.mem_image.mp hq
              simp only [filtP, filtA, S_rhs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hpA ⊢
              exact hpA.2.1
    have h2 : Real.pi / T * ‖v i‖ ≤ Real.pi / T := by
      nlinarith [hv i, norm_nonneg (v i), div_pos Real.pi_pos hT]
    exact hle_disc.trans ((hdisc₁ i).trans h2)

end FullColoring

end Discrepancy
